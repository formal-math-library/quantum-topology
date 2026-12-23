/-
Base changes of linear Gray monoids reflect the centre.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.CentralEnd
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.BaseChanges
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Compare
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.CentralEnd

/-!
# Base changes reflect the centre

Let `X` be a multifusion 2-category over a symmetric multifusion category `E` with base changes to
multifusion 2-categories with centre `sVect` along all super fibre functors of `E`.  Then the centre
of `X` is `E`.

* `FurtherProofs.MultifusionClassification.HasBaseChanges.isEquivalence_lift`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat Limits

namespace FurtherProofs.MultifusionClassification

/-- An object is a summand of the sum of its multiples by objects of which the unit is one. -/
theorem sum_multiples {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {n : ℕ} {A : Fin n → C} {c : ∀ i, 𝟙_ C ⟶ A i} {r : ∀ i, A i ⟶ 𝟙_ C}
    (hr : ∑ i, c i ≫ r i = 𝟙 (𝟙_ C)) (b : C) :
    ∑ i, ((ρ_ b).inv ≫ b ◁ c i) ≫ b ◁ r i ≫ (ρ_ b).hom = 𝟙 b := by
  have h (i : Fin n) : ((ρ_ b).inv ≫ b ◁ c i) ≫ b ◁ r i ≫ (ρ_ b).hom =
      (ρ_ b).inv ≫ (tensorLeft b).map (c i ≫ r i) ≫ (ρ_ b).hom := by simp
  rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← Functor.map_sum, hr]
  simp

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] {X : CentralCat.{u, u} k (Fin 1) E}

/-- 2-morphisms agree if their images under the base changes along a covering do. -/
theorem eq_of_cover {n : ℕ} {t : Fin n → SuperFiberFunctor k E} {A : Fin n → E}
    {ε : ∀ i, (t i).functor.obj (A i) ⟶ 𝟙_ (SuperVec k).1} {c : ∀ i, 𝟙_ E ⟶ A i}
    {r : ∀ i, A i ⟶ 𝟙_ E} (hε : ∀ i, IsUniversalArrow (t i).functor (ε i))
    (hr : ∑ i, c i ≫ r i = 𝟙 (𝟙_ E)) {Y : Fin n → CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
    {Φ : ∀ i, X ⟶ restricted (t i).functor (Y i)} (hΦ : ∀ i, IsBaseChange (Φ i))
    {x y : X.toGrayCat.hom 0 0} {f g : x ⟶ y} {η η' : f ⟶ g}
    (h : ∀ i, (((Φ i).functor.fn 0 0).map x y).map η = (((Φ i).functor.fn 0 0).map x y).map η') :
    η = η' := by
  obtain ⟨c', r', h'⟩ := exists_sum_multiples_eq_id X hr g
  have h₁ (i : Fin n) : η ≫ c' i = η' ≫ c' i := by
    refine ((hΦ i).bijective f g (ε i) (hε i)).1 (congrArg (· ≫ _) ?_)
    rw [Functor.map_comp, h, Functor.map_comp]
  rw [← Category.comp_id η, ← Category.comp_id η', ← h', Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [reassoc_of% h₁ i]

/-- **Base changes reflect the centre.** -/
theorem HasBaseChanges.isEquivalence_lift [IsAlgClosed k] [CharZero k] [IsMultifusion k E]
    (h : HasBaseChanges X) (hX : X.toGrayCat.IsMultifusion) : X.central.lift.IsEquivalence := by
  obtain ⟨n, t, A, ε, c, r, hε, -, hr⟩ := exists_cover k E
  choose Y Φ hΦ using fun i => h (t i)
  have := SuperVec.isFusion k
  have : ∀ a b : (SuperVec k).1, Module.Finite k (a ⟶ b) := IsLocallyFinite.finite_hom
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsLocallyFinite.hasFiniteBiproducts k E
  have := isMultifusion_centralEnd hX
  let J := X.central.lift
  have : J.Additive := ⟨fun {_ _ _ _} => CentralEnd.hom_ext fun i => (X.central.linear i).1.map_add⟩
  have hJ (e b : E) : Function.Bijective (J.map : (e ⟶ b) → (J.obj e ⟶ J.obj b)) := by
    obtain ⟨b', ⟨_⟩⟩ := IsMultitensor.exists_rightDual k b
    exact map_bijective_of_sum_eq_id J (sum_multiples hr b) fun i =>
      (hΦ i).bijective_lift_map (Y i).isEquivalence_lift
        (fun e => bijective_map_evalAt (t i).functor (ε i) (hε i) e (W := b) (W' := b')) e
  have : J.Faithful := ⟨fun {_ _} => @(hJ _ _).1⟩
  have : J.Full := ⟨fun {_ _} => (hJ _ _).2⟩
  have : IsIdempotentComplete E := by
    let _ := IsLocallyFinite.toAbelian k E
    exact Idempotents.isIdempotentComplete_of_abelian E
  -- a central endomorphism is a subobject of a value
  refine { essSurj := ⟨fun z => ?_⟩ }
  choose s hs using fun i => (hΦ i).exists_hom_obj (Y i).isEquivalence_lift z
  choose a e he using fun i => exists_isUniversalArrow (k := k) (t i).functor (s i)
  choose m hm using fun i => hs i (a i) (e i) (he i)
  let f : z ⟶ J.obj (⨁ a) := ∑ i, m i ≫ J.map (biproduct.ι a i)
  have hf (i : Fin n) : f ≫ J.map (biproduct.π a i) = m i := by
    rw [Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Category.assoc, ← J.map_comp, biproduct.ι_π_self, J.map_id, Category.comp_id]
    · intro j _ hj
      rw [Category.assoc, ← J.map_comp, biproduct.ι_π_ne _ hj, J.map_zero, comp_zero]
    · exact fun h => (h (Finset.mem_univ i)).elim
  have : Mono f := ⟨fun {w} u v huv => CentralEnd.hom_ext fun j => by
    obtain rfl := Subsingleton.elim 0 j
    refine eq_of_cover hε hr hΦ fun i => Cells.cell_injective ?_
    let G := (Φ i).functor.endMap 0
    have h₁ : u ≫ m i = v ≫ m i := by rw [← hf i, ← Category.assoc, huv, Category.assoc]
    have h₂ (u : w ⟶ z) : G.map ((u ≫ m i).app 0) ≫ valueHom (Φ i) (e i) 0 =
        G.map (u.app 0) ≫ G.map ((m i).app 0) ≫ valueHom (Φ i) (e i) 0 :=
      (congrArg (· ≫ _) (G.map_comp _ _)).trans (Category.assoc _ _ _)
    have := hm i 0
    have h₃ : G.map (u.app 0) = G.map (v.app 0) :=
      (cancel_mono (G.map ((m i).app 0) ≫ valueHom (Φ i) (e i) 0)).1 (by rw [← h₂, h₁, h₂])
    exact (Cells.cell_endMap _ _).symm.trans ((congrArg Cells.cell h₃).trans
      (Cells.cell_endMap _ _))⟩
  obtain ⟨q, hq⟩ := exists_retraction k f
  exact J.essImage_of_retract ⟨f, q, hq⟩

end FurtherProofs.MultifusionClassification
