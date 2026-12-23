/-
The blocks of an equivalence of products.
-/
import Canon.Lemmas.FloerLinks.Webster.Assembly
import Canon.Lemmas.FloerLinks.Webster.DerivedTensorExact
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects

/-!
# Crossings are equivalences block by block

If a product of functors is an equivalence and no factor category is empty, each factor is an
equivalence.  So derived tensoring with the bimodule of a positive crossing is an equivalence on
each block, where the functors of positive crossings are equivalences.

## Main definitions

* `FloerLinks.Webster.insertFactor`: a factor inside a product, at fixed objects of the others.

## Main results

* `FloerLinks.Webster.isEquivalence_of_pi`
* `FloerLinks.Webster.isEquivalence_crossing_block`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Pi

open scoped Classical

variable {J : Type*} {𝒜 ℬ : J → Type*} [∀ j, Category (𝒜 j)] [∀ j, Category (ℬ j)]

/-- The factor at `i` inside the product, at the objects `c` in the others. -/
def insertFactor (c : ∀ j, 𝒜 j) (i : J) : 𝒜 i ⥤ ∀ j, 𝒜 j :=
  Functor.pi' fun j => if h : j = i then h ▸ 𝟭 _ else (Functor.const _).obj (c j)

/-- Read at `i` it is the identity. -/
def insertFactorEval (c : ∀ j, 𝒜 j) (i : J) : insertFactor c i ⋙ Pi.eval _ i ≅ 𝟭 _ :=
  eqToIso (by rw [insertFactor, Functor.pi'_eval, dif_pos rfl])

/-- A product of functors carries one insertion to the other. -/
theorem nonempty_insertFactor_comp_pi_iso (F : ∀ j, 𝒜 j ⥤ ℬ j) (c : ∀ j, 𝒜 j) (i : J) :
    Nonempty (insertFactor c i ⋙ Functor.pi F ≅
      F i ⋙ insertFactor (fun j => (F j).obj (c j)) i) :=
  ⟨NatIso.pi' fun j =>
    Functor.associator _ _ _ ≪≫ eqToIso (by
      change insertFactor c i ⋙ Pi.eval _ j ⋙ F j =
        (F i ⋙ insertFactor (fun j => (F j).obj (c j)) i) ⋙ Pi.eval _ j
      rw [← Functor.assoc, Functor.assoc (F i), insertFactor, Functor.pi'_eval, insertFactor,
        Functor.pi'_eval]
      by_cases h : j = i
      · subst h
        rw [dif_pos rfl, dif_pos rfl]
        rfl
      · rw [dif_neg h, dif_neg h]
        exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by simp))⟩

omit [∀ j, Category (𝒜 j)] [∀ j, Category (ℬ j)] in
/-- Regrouping a composite of seven maps around the middle one. -/
private theorem conj_regroup {𝒞 : Type*} [Category 𝒞] {A B B' B'' C'' C' C E : 𝒞} (a : A ⟶ B)
    (u : B ⟶ B') (p : B' ⟶ B'') (m : B'' ⟶ C'') (q : C'' ⟶ C') (v : C' ⟶ C) (b : C ⟶ E) :
    a ≫ (u ≫ (p ≫ m ≫ q) ≫ v) ≫ b = (a ≫ u ≫ p) ≫ m ≫ q ≫ v ≫ b := by
  simp only [Category.assoc]

omit [∀ j, Category (𝒜 j)] [∀ j, Category (ℬ j)] in
/-- Conjugating back and forth changes nothing. -/
private theorem conj_cancel {𝒞 : Type*} [Category 𝒞] {A A' B B' : 𝒞} (x : A' ≅ A) (y : B' ≅ B)
    (f : A' ⟶ B') : x.hom ≫ (x.inv ≫ f ≫ y.hom) ≫ y.inv = f := by
  simp

/-- **A factor of an equivalence of products is an equivalence.** -/
theorem isEquivalence_of_pi (F : ∀ j, 𝒜 j ⥤ ℬ j) [(Functor.pi F).IsEquivalence] (c : ∀ j, 𝒜 j)
    (i : J) : (F i).IsEquivalence := by
  obtain ⟨e⟩ := nonempty_insertFactor_comp_pi_iso F c i
  let s := insertFactorEval c i
  let t := insertFactorEval (fun j => (F j).obj (c j)) i
  let G := insertFactor (fun j => (F j).obj (c j)) i
  have : G.Faithful := Functor.Faithful.of_comp_iso t
  have : (insertFactor c i).Faithful := Functor.Faithful.of_comp_iso s
  have : (F i ⋙ G).Faithful := Functor.Faithful.of_iso e
  have : (F i).Faithful := Functor.Faithful.of_comp (F i) G
  let σ : F i ≅ F i := Functor.isoWhiskerRight s.symm (F i) ≪≫
    Functor.isoWhiskerRight e (Pi.eval _ i) ≪≫ Functor.isoWhiskerLeft (F i) t
  have : (F i).Full := ⟨fun {X Y} f => by
    obtain ⟨g, hg⟩ := (Functor.pi F).map_surjective
      (e.hom.app X ≫ G.map (σ.inv.app X ≫ f ≫ σ.hom.app Y) ≫ e.inv.app Y)
    refine ⟨s.inv.app X ≫ g i ≫ s.hom.app Y, ?_⟩
    have h : (F i).map (g i) = e.hom.app X i ≫ G.map (σ.inv.app X ≫ f ≫ σ.hom.app Y) i ≫
        e.inv.app Y i := congrArg (fun m => m i) hg
    have hX : G.map (σ.inv.app X ≫ f ≫ σ.hom.app Y) i = t.hom.app ((F i).obj X) ≫
        (σ.inv.app X ≫ f ≫ σ.hom.app Y) ≫ t.inv.app ((F i).obj Y) :=
      (NatIso.naturality_2 t _).symm
    refine ((F i).map_comp _ _).trans ((congrArg (_ ≫ ·) (((F i).map_comp _ _).trans
      (congrArg (· ≫ _) (h.trans
        (congrArg (fun m => e.hom.app X i ≫ m ≫ e.inv.app Y i) hX))))).trans ?_)
    refine (conj_regroup _ _ _ _ _ _ _).trans ?_
    exact (congrArg (σ.hom.app X ≫ ·) (congrArg ((σ.inv.app X ≫ f ≫ σ.hom.app Y) ≫ ·)
      (Category.assoc _ _ _).symm)).trans (conj_cancel (σ.app X) (σ.app Y) f)⟩
  have : (F i).EssSurj := ⟨fun Y => ⟨(Functor.pi F).objPreimage ((insertFactor
      (fun j => (F j).obj (c j)) i).obj Y) i,
    ⟨(Pi.eval _ i).mapIso ((Functor.pi F).objObjPreimageIso _) ≪≫ t.app Y⟩⟩⟩
  exact { }

end Pi

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

/-- **Derived tensoring with a crossing is an equivalence on each block.** -/
theorem isEquivalence_crossing_block (hequiv : HasCrossingEquivalences C k Q w D)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    {n : ℕ} (r : Fin n → (I → ℕ) × Bool) {lam : Fin n → I → ℕ} (hr : labels C w r = lam)
    (i : Fin (n - 1)) (ν : Multiset I)
    {K : ScaledDerivedCategory C Q D lam ν ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν}
    (hK : IsDerivedTensor (crossingBimodule C D Q lam i ν) K) : K.IsEquivalence := by
  classical
  subst hr
  have h := fun μ => haveI := finite_carrier_crossingBimodule Q C D (labels C w r) i μ
    exists_isDerivedTensor C Q D (hres _ μ) (crossingBimodule C D Q (labels C w r) i μ)
  choose L hL using h
  let M : ∀ μ, ScaledDerivedCategory C Q D (labels C w r) μ ⥤
      ScaledDerivedCategory C Q D (labels C w r ∘ ⇑(crossingPerm i)⁻¹) μ :=
    Function.update L ν K
  have hM : ∀ μ, IsDerivedTensor (crossingBimodule C D Q (labels C w r) i μ) (M μ) := fun μ => by
    by_cases hμ : μ = ν
    · subst hμ
      rwa [show M μ = K from Function.update_self _ _ _]
    · rw [show M μ = L μ from Function.update_of_ne hμ _ _]
      exact hL μ
  have hM' : (Functor.pi M).IsEquivalence :=
    hequiv r i (Functor.pi M) fun μ => ⟨M μ, hM μ, ⟨Iso.refl _⟩⟩
  have := @isEquivalence_of_pi _ _ _ _ _ M hM'
    (fun μ => (scaledQuasiIso C Q D (labels C w r) μ).Q.obj (zeroCplx C Q D (labels C w r) μ)) ν
  rwa [show M ν = K from Function.update_self _ _ _] at this

end FloerLinks.Webster

end
