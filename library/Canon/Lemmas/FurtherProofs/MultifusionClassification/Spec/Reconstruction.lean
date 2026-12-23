/-
Tannaka duality for symmetric multifusion categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.ComponentPoint
import Canon.Lemmas.TensorCat.UnitComponentFamily

/-!
# Tannaka duality for symmetric multifusion categories

A symmetric multifusion category `E` over an algebraically closed field of characteristic zero is
the category of functors from the groupoid of its super fibre functors to super vector spaces in
which the parity acts by the parity. The groupoid has one component for each simple summand of the
unit.

## Main definition

* `FurtherProofs.MultifusionClassification.specValue`: the functor of an object.

## Main results

* `FurtherProofs.MultifusionClassification.eq_of_forall_map_eq`,
  `FurtherProofs.MultifusionClassification.exists_map_eq_app`: natural transformations between the
  functors of two objects come from unique morphisms.
* `FurtherProofs.MultifusionClassification.exists_specValue_iso`: every functor is that of an
  object.
-/

open CategoryTheory Limits MonoidalCategory TensorCat HigherFusion
open FurtherProofs.EmergentFermions

universe v u

namespace FurtherProofs.MultifusionClassification

variable {k : Type v} [Field k] {E : Type u} [Category.{v} E] [MonoidalCategory E]
  [SymmetricCategory E] [Preadditive E] [Linear k E]

variable (k) in
/-- The values of an object at the super fibre functors. -/
def specValue (X : E) : SuperFiberFunctor k E ⥤ (SuperVec k).1 where
  obj t := t.functor.obj X
  map f := f.iso.hom.app X

/-- The value of the unit at a super fibre functor is simple. -/
theorem simple_map_unit (t : SuperFiberFunctor k E) : Simple (t.functor.obj (𝟙_ E)) := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
  exact Simple.of_iso (Functor.Monoidal.εIso t.functor).symm

/-- An idempotent endomorphism of the unit is the identity or zero at a super fibre functor. -/
theorem map_eq_id_of_ne_zero (t : SuperFiberFunctor k E) {a : 𝟙_ E ⟶ 𝟙_ E} (ha : a ≫ a = a)
    (h : t.functor.map a ≠ 0) : t.functor.map a = 𝟙 _ := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := IsLocallyFinite.hasKernels k (SuperVec k).1
  have := simple_map_unit t
  have : IsIso (t.functor.map a) := isIso_of_hom_simple h
  rw [← cancel_epi (t.functor.map a), ← Functor.map_comp, ha, Category.comp_id]

variable [IsMultifusion k E] [IsAlgClosed k] [CharZero k]

variable (k E) in
/-- **The points of the spectrum**: one super fibre functor for each simple summand of the unit.
They represent the isomorphism classes, each of them is faithful on its component and zero on the
others, and identifies the objects of its component with the super vector spaces with an action of
its automorphisms in which the parity acts by the parity. -/
theorem exists_componentPoints : ∃ (n : ℕ) (c : Fin n → UnitComponent E)
    (t : Fin n → SuperFiberFunctor k E), (∀ t', ∃ i, Nonempty (t i ⟶ t')) ∧
      (∀ i j X, (t i).functor.map (ComponentCenter.act (c j).retract X) =
        if i = j then 𝟙 _ else 0) ∧
      (∀ i {X Y : E} (f : X ⟶ Y), (t i).functor.map f = 0 →
        ComponentCenter.act (c i).retract X ≫ f = 0) ∧
      (∀ X : E, ∑ i, ComponentCenter.act (c i).retract X = 𝟙 X) ∧
      ∀ i, ∃ (G : Type v) (_ : Group G) (g₀ : G) (a : Equivariantization (t i).functor G g₀
        fun V => (HigherFusion.parity k).toIdInvolution.app V),
          ∀ σ : t i ⟶ t i, ∃ g, ∀ X, σ.iso.hom.app X = a.act g X := by
  obtain ⟨n, c, horth, hsum, -⟩ := exists_fin_unitComponent k (C := E)
  have hc (i : Fin n) : Simple (c i).obj := (c i).simple_obj k
  choose t h1 h2 h3 h4 using fun i => exists_point k (c i).retract
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
  have h5 (i) : (c i).retract.r ≫ (c i).retract.i = (c i).idem := (c i).π_comp_ι
  have h6 (i) : (t i).functor.map (c i).idem = 𝟙 _ :=
    map_eq_id_of_ne_zero _ (c i).idem_comp_idem (h5 i ▸ h1 i)
  have h7 (i j) (h : i ≠ j) : (t i).functor.map (c j).idem = 0 := by
    have := (t i).linear.1
    rw [← Category.comp_id ((t i).functor.map (c j).idem), ← h6, ← Functor.map_comp,
      horth j i h.symm, Functor.map_zero]
  refine ⟨n, c, t, fun t' => ?_, fun i j X => ?_, h3, fun X => ?_, h4⟩
  · by_contra! h
    have h8 (i) : t'.functor.map (c i).idem = 0 := by
      by_contra h9
      exact (h i).false (h2 i t' (h5 i ▸ h9)).some
    have := t'.linear.1
    have h10 : t'.functor.map (𝟙 (𝟙_ E)) = 0 := by
      rw [← hsum, Functor.map_sum]
      exact Finset.sum_eq_zero fun i _ => h8 i
    have := simple_map_unit t'
    exact id_nonzero _ ((t'.functor.map_id (𝟙_ E)).symm.trans h10)
  · have := (t i).linear.1
    rw [ComponentCenter.act, Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      h5]
    split_ifs with h
    · subst h
      simp [h6]
    · simp [h7 i j h]
  · simp only [ComponentCenter.act, h5]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum, hsum]
    simp

/-- **The values of morphisms determine them.** -/
theorem eq_of_forall_map_eq {X Y : E} {f g : X ⟶ Y}
    (h : ∀ t : SuperFiberFunctor k E, t.functor.map f = t.functor.map g) : f = g := by
  obtain ⟨n, c, t, -, -, h3, h4, -⟩ := exists_componentPoints k E
  rw [← Category.id_comp f, ← Category.id_comp g, ← h4, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (t i).linear.1
  rw [← sub_eq_zero, ← Preadditive.comp_sub]
  exact h3 i _ (by rw [Functor.map_sub, h, sub_self])

/-- **Natural transformations between the values of objects come from morphisms.** -/
theorem exists_map_eq_app {X Y : E} (φ : specValue k X ⟶ specValue k Y) :
    ∃ f : X ⟶ Y, ∀ t : SuperFiberFunctor k E, t.functor.map f = φ.app t := by
  obtain ⟨n, c, t, h1, h2, -, -, h5⟩ := exists_componentPoints k E
  have h6 (i) : ∃ f : X ⟶ Y, (t i).functor.map f = φ.app (t i) := by
    obtain ⟨G, _, g₀, a, -⟩ := h5 i
    exact a.exists_map _ fun g => (φ.naturality
      ({ iso := a.iso g } : t i ⟶ t i)).symm
  choose f hf using h6
  refine ⟨∑ i, ComponentCenter.act (c i).retract X ≫ f i, fun t' => ?_⟩
  obtain ⟨i, ⟨σ⟩⟩ := h1 t'
  have := (t i).linear.1
  have h7 : (t i).functor.map (∑ j, ComponentCenter.act (c j).retract X ≫ f j) =
      (t i).functor.map (f i) := by simp [h2, ite_comp]
  refine (cancel_epi (σ.iso.hom.app X)).1 ((σ.iso.hom.naturality _).symm.trans ?_)
  rw [h7, hf]
  exact (φ.naturality σ).symm

/-- Functors on a groupoid are isomorphic if their restrictions to a set of representatives of the
isomorphism classes are. -/
theorem nonempty_iso_of_representatives {S C : Type*} [Groupoid S] [Category* C] {ι : Type*}
    (t : ι → S) (h : ∀ s, ∃ i, Nonempty (t i ⟶ s)) {A B : S ⥤ C}
    (e : ∀ i, A.obj (t i) ≅ B.obj (t i))
    (he : ∀ {i j} (σ : t i ⟶ t j), A.map σ ≫ (e j).hom = (e i).hom ≫ B.map σ) :
    Nonempty (A ≅ B) := by
  have : (inducedFunctor t).EssSurj := ⟨fun s => (h s).imp fun i ⟨σ⟩ =>
    ⟨(Groupoid.isoEquivHom _ _).symm σ⟩⟩
  have : (inducedFunctor t).IsEquivalence := { }
  exact ⟨((Functor.whiskeringLeft _ _ C).obj (inducedFunctor t)).preimageIso
    (NatIso.ofComponents e fun σ => he σ.hom)⟩

/-- **Functors on the spectrum** in which the parity acts by the parity are the values of
objects. -/
theorem exists_specValue_iso (V : SuperFiberFunctor k E ⥤ (SuperVec k).1)
    (hV : ∀ t, V.map (SuperFiberFunctor.parityAction.app t) =
      (HigherFusion.parity k).toIdInvolution.app (V.obj t)) :
    ∃ X : E, Nonempty (specValue k X ≅ V) := by
  obtain ⟨n, c, t, h1, h2, -, -, h5⟩ := exists_componentPoints k E
  have h6 (i) : ∃ (X : E) (e : (t i).functor.obj X ≅ V.obj (t i)),
      ∀ σ : t i ⟶ t i, σ.iso.hom.app X ≫ e.hom = e.hom ≫ V.map σ := by
    obtain ⟨G, _, g₀, a, ha⟩ := h5 i
    let σ (g : G) : t i ⟶ t i := { iso := a.iso g }
    have hσ {τ τ' : t i ⟶ t i} (h : ∀ X, τ.iso.hom.app X = τ'.iso.hom.app X) : τ = τ' :=
      SuperFiberFunctor.Hom.ext (Iso.ext (NatTrans.ext (funext h)))
    obtain ⟨X, e, he⟩ := a.exists_obj (V.obj (t i)) (fun g => V.map (σ g))
      ((congrArg V.map (hσ a.act_one)).trans (V.map_id _))
      (fun g h => (congrArg V.map (hσ (a.act_mul g h))).trans (V.map_comp _ _))
      ((congrArg V.map (hσ fun X => (a.act_parity X).trans
        ((Category.comp_id _).symm.trans (Category.id_comp _).symm))).trans (hV _))
    refine ⟨X, e, fun τ => ?_⟩
    obtain ⟨g, hg⟩ := ha τ
    rw [show τ = σ g from hσ hg]
    exact he g
  choose Z e he using h6
  have := IsLocallyFinite.hasFiniteBiproducts k E
  let Y (i) : E := Z i ⊗ (c i).obj
  let p (i) : (⨁ Y) ⟶ Z i := biproduct.π Y i ≫ ComponentCenter.incl (c i).retract (Z i)
  let s (i) : Z i ⟶ ⨁ Y := ComponentCenter.proj (c i).retract (Z i) ≫ biproduct.ι Y i
  have hp (i) : (t i).functor.map (s i) ≫ (t i).functor.map (p i) = 𝟙 _ := by
    rw [← Functor.map_comp]
    simp [s, p, ComponentCenter.proj_incl, h2]
  have hs (i) : (t i).functor.map (p i) ≫ (t i).functor.map (s i) = 𝟙 _ := by
    have := (t i).linear.1
    have h7 : ∑ j, p j ≫ ComponentCenter.act (c j).retract (Z j) ≫ s j = 𝟙 _ := by
      simp [p, s, biproduct.total]
    rw [← (t i).functor.map_id, ← h7]
    simp [h2, comp_ite, ite_comp]
  refine ⟨⨁ Y, nonempty_iso_of_representatives t h1 (fun i =>
    ⟨(t i).functor.map (p i), (t i).functor.map (s i), hs i, hp i⟩ ≪≫ e i) fun {i j} σ => ?_⟩
  have hij : i = j := by
    by_contra h
    have h7 := σ.iso.hom.naturality (ComponentCenter.act (c j).retract (𝟙_ E))
    rw [h2, h2, if_neg h, if_pos rfl, Limits.zero_comp, Category.comp_id] at h7
    have := simple_map_unit (t i)
    refine id_nonzero ((t i).functor.obj (𝟙_ E)) ?_
    rw [← σ.iso.hom_inv_id_app, ← h7, Limits.zero_comp]
  subst hij
  have h7 := σ.iso.hom.naturality (p i)
  change σ.iso.hom.app _ ≫ (t i).functor.map (p i) ≫ (e i).hom =
    ((t i).functor.map (p i) ≫ (e i).hom) ≫ V.map σ
  rw [← reassoc_of% h7, he, Category.assoc]

end FurtherProofs.MultifusionClassification
