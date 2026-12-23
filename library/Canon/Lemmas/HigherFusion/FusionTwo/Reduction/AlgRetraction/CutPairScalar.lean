/-
The compatible parts of a 1-morphism and of its adjoint against unit and counit.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.Cut
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.PairDetection
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares

/-!
# The compatible parts against unit and counit

Let `g : n.obj ⟶ m.obj` have a free image, with scalar endomorphisms of the identity of `m.obj`.
Then its idempotent `cut` is nonzero and absorbs every endomorphism up to a scalar, and this
passes to composites with compatible equivalences and along isomorphisms. When `g` has the same
adjoint on both sides, the compatible parts of the two then give a nonzero scalar between unit and
counit.

## Main definitions and results

* `HigherFusion.Reduction.IsCutSimple`: the property.
* `HigherFusion.Reduction.isCutSimple_of_free`, `HigherFusion.Reduction.IsCutSimple.comp`,
  `HigherFusion.Reduction.IsCutSimple.of_iso`: its sources.
* `HigherFusion.Reduction.IsCutSimple.pair_ne_zero`: the scalar is nonzero.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M)
  {a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} {μ : a ≫ a ⟶ a} {η : 𝟙 MC.tensorUnit.unit ⟶ a}
  (c₀ : 𝟙 MC.tensorUnit.unit ⟶ a ≫ a) (k : Type w₀) [Field k] [∀ p q : M, Preadditive (p ⟶ q)]
  [∀ p q : M, Linear k (p ⟶ q)] {p m n : (endMonad MC.toTensorAssociator μ η).Alg}

/-- The idempotent `cut` on `g` is nonzero and absorbs endomorphisms up to scalars. -/
structure IsCutSimple (g : n.obj ⟶ m.obj) : Prop where
  /-- It is nonzero. -/
  ne_zero : cut MC c₀ n m g ≠ 0
  /-- It absorbs. -/
  absorbs (x : g ⟶ g) : ∃ s : k, cut MC c₀ n m g ≫ x = s • cut MC c₀ n m g

variable {MC c₀ k}

omit [∀ p q : M, Linear k (p ⟶ q)] in
/-- A 1-morphism isomorphic to one with the property has it. -/
theorem IsCutSimple.of_iso [∀ p q : M, Linear k (p ⟶ q)] {g g' : n.obj ⟶ m.obj}
    (h : IsCutSimple MC c₀ k g) (φ : g ≅ g') : IsCutSimple MC c₀ k g' := by
  have hn : cut MC c₀ n m g' = φ.inv ≫ cut MC c₀ n m g ≫ φ.hom := by
    rw [cut_natural MC c₀ φ.hom, φ.inv_hom_id_assoc]
  refine ⟨fun h0 => h.ne_zero ?_, fun x => ?_⟩
  · rw [h0] at hn
    rw [← cancel_epi φ.inv, ← cancel_mono φ.hom, Category.assoc, ← hn]
    simp
  · obtain ⟨s, hs⟩ := h.absorbs (φ.hom ≫ x ≫ φ.inv)
    refine ⟨s, ?_⟩
    rw [hn, ← cancel_mono φ.inv]
    simp [hs]

variable [LocallyLinear k M]

/-- A composite with a compatible equivalence has the property. -/
theorem IsCutSimple.comp {g : n.obj ⟶ m.obj} (h : IsCutSimple MC c₀ k g) {E : p.obj ⟶ n.obj}
    (hE : (endMonad MC.toTensorAssociator μ η).Mem p n E) (he : IsEquivalence E) :
    IsCutSimple MC c₀ k (E ≫ g) := by
  refine ⟨fun h0 => h.ne_zero (he.whiskerLeft_injective ?_), fun x => ?_⟩
  · rw [LocallyLinear.whiskerLeft_zero (k := k)]
    exact (cut_comp_left MC c₀ hE g).symm.trans h0
  · obtain ⟨y, rfl⟩ := he.exists_whiskerLeft_eq x
    obtain ⟨s, hs⟩ := h.absorbs y
    exact ⟨s, by rw [cut_comp_left MC c₀ hE g, ← Bicategory.whiskerLeft_comp, hs,
      LocallyLinear.whiskerLeft_smul]⟩

variable (hlin : MC.IsLinear k)

omit [LocallyLinear k M] in
include hlin in
/-- Tensoring with the unit preserves scalar multiples. -/
theorem partialObj_map₂_smul {X Y : M} {f g : X ⟶ Y} (r : k) (x : f ⟶ g) :
    (partialObj MC.tensor MC.tensorUnit.unit).map₂ (r • x) =
      r • (partialObj MC.tensor MC.tensorUnit.unit).map₂ x := by
  have := additive_partialObj MC k hlin MC.tensorUnit.unit X Y
  have h := hlin.map₂_add_smul_left (0 : f ⟶ g) x (𝟙 (𝟙 MC.tensorUnit.unit)) r
  rw [zero_add] at h
  refine h.trans ?_
  have h0 : MC.tensor.map₂ (f := f ×ₘ 𝟙 MC.tensorUnit.unit) (g := g ×ₘ 𝟙 MC.tensorUnit.unit)
      ((0 : f ⟶ g) ×ₘ 𝟙 (𝟙 MC.tensorUnit.unit)) = 0 :=
    ((partialObj MC.tensor MC.tensorUnit.unit).mapFunctor X Y).map_zero f g
  exact (congrArg (· + _) h0).trans (zero_add _)

variable (hc₀ : IsCasimir μ η c₀)

include hlin hc₀ in
/-- **A 1-morphism with a free image has the property.** -/
theorem isCutSimple_of_free {g : n.obj ⟶ m.obj}
    {F : (partialObj MC.tensor MC.tensorUnit.unit).obj m.obj ⟶
      (partialObj MC.tensor MC.tensorUnit.unit).obj n.obj}
    {e : F ≫ (partialObj MC.tensor MC.tensorUnit.unit).map g ≅
      (endMonad MC.toTensorAssociator μ η).t.app m.obj}
    (he : (α_ F _ _).hom ≫
        F ◁ leftAct ((endMonad MC.toTensorAssociator μ η).t.naturality g) n.aug ≫ e.hom =
      e.hom ▷ _ ≫ (endMonad MC.toTensorAssociator μ η).mul m.obj)
    (hF : ∀ {x y : (partialObj MC.tensor MC.tensorUnit.unit).map g ⟶
      (partialObj MC.tensor MC.tensorUnit.unit).map g}, F ◁ x = F ◁ y → x = y)
    (hk : ∀ q : 𝟙 m.obj ⟶ 𝟙 m.obj, ∃ s : k, q = s • 𝟙 (𝟙 m.obj))
    (h1 : (𝟙 (𝟙 m.obj) : 𝟙 m.obj ⟶ 𝟙 m.obj) ≠ 0) :
    IsCutSimple MC c₀ k g := by
  let P := partialObj MC.tensor MC.tensorUnit.unit
  have hP : ∀ X Y : M, (P.mapFunctor X Y).Additive := fun X Y =>
    additive_partialObj MC k hlin MC.tensorUnit.unit X Y
  have hE := isEquivalence_partialObj_mapFunctor MC m.obj m.obj
  have h1' : (𝟙 (𝟙 (P.obj m.obj)) : 𝟙 (P.obj m.obj) ⟶ 𝟙 (P.obj m.obj)) ≠ 0 := fun h0 => h1 <| by
    refine (P.mapFunctor m.obj m.obj).map_injective ?_
    refine ((P.map₂_id _).trans ?_).trans ((P.mapFunctor m.obj m.obj).map_zero _ _).symm
    rw [← (P.mapId m.obj).hom_inv_id, ← Category.comp_id (P.mapId m.obj).hom, h0]
    simp
    rfl
  have hk' : ∀ q : 𝟙 (P.obj m.obj) ⟶ 𝟙 (P.obj m.obj), ∃ s : k, q = s • 𝟙 _ := fun q => by
    obtain ⟨q', hq'⟩ := (P.mapFunctor m.obj m.obj).map_surjective
      ((P.mapId m.obj).hom ≫ q ≫ (P.mapId m.obj).inv)
    obtain ⟨s, rfl⟩ := hk q'
    refine ⟨s, ?_⟩
    rw [← cancel_epi (P.mapId m.obj).hom, ← cancel_mono (P.mapId m.obj).inv, Category.assoc]
    refine hq'.symm.trans ?_
    change P.map₂ (s • 𝟙 (𝟙 m.obj)) = _
    rw [partialObj_map₂_smul hlin, P.map₂_id]
    simp
  have hπ := map₂_cut MC c₀ n m g
  refine ⟨fun h0 => projection_ne_zero_of_free (k := k) m.isAlgebra
    (isCasimir_endCasimir MC hc₀ m.obj) he h1' ?_, fun x => ?_⟩
  · refine hπ.symm.trans ?_
    rw [h0]
    exact (P.mapFunctor n.obj m.obj).map_zero _ _
  · obtain ⟨s, hs⟩ := projection_scalar_of_free m.isAlgebra (isCasimir_endCasimir MC hc₀ m.obj)
      he hF hk' (P.map₂ x)
      (projection_idem _ n.isAlgebra m.isAlgebra ((endMonad MC.toTensorAssociator μ η).natural g)
        (isCasimir_endCasimir MC hc₀ m.obj))
      (((endMonad MC.toTensorAssociator μ η).isNatural_map₂ x).projection _).symm
    refine ⟨s, partialObj_map₂_injective MC ?_⟩
    rw [PrelaxFunctor.map₂_comp, partialObj_map₂_smul hlin, hπ]
    exact hs

variable [∀ p q : M, IsIdempotentComplete (p ⟶ q)]

include hc₀ in
omit [∀ p q : M, Linear k (p ⟶ q)] [LocallyLinear k M] [∀ p q : M, Preadditive (p ⟶ q)] in
/-- A 2-morphism from an identity into a composite absorbs the idempotent on the first factor
after the one on the second. -/
theorem unit_cut_absorb {f : m.obj ⟶ n.obj} {g : n.obj ⟶ m.obj} (Γ : 𝟙 m.obj ⟶ f ≫ g) :
    Γ ≫ cut MC c₀ m n f ▷ g ≫ f ◁ cut MC c₀ n m g = Γ ≫ f ◁ cut MC c₀ n m g := by
  obtain ⟨H, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split g (cut MC c₀ n m g)
    (cut_idem MC hc₀ g)
  have hH := mem_of_cut MC hc₀ i q hiq hqi
  have h : (Γ ≫ f ◁ q) ≫ cut MC c₀ m n f ▷ H = Γ ≫ f ◁ q := by
    rw [← cut_comp_right MC c₀ f hH, ← cut_natural MC c₀ (Γ ≫ f ◁ q),
      cut_of_mem MC hc₀ (TransMonad.mem_id m), Category.id_comp]
  conv_lhs => rw [← hqi, Bicategory.whiskerLeft_comp, ← whisker_exchange_assoc, ← Category.assoc Γ,
    ← Category.assoc, h, Category.assoc, ← Bicategory.whiskerLeft_comp, hqi]

include hc₀ in
/-- **The compatible parts of `g` and of its two-sided adjoint, between unit and counit, give a
nonzero endomorphism of the identity.** -/
theorem IsCutSimple.pair_ne_zero {f : m.obj ⟶ n.obj} {g : n.obj ⟶ m.obj}
    (h : IsCutSimple MC c₀ k g) (adj₁ : Bicategory.Adjunction f g)
    (adj₂ : Bicategory.Adjunction g f) (hm : Linear.IsFiniteSemisimple k (m.obj ⟶ m.obj)) :
    adj₁.unit ≫ cut MC c₀ m n f ▷ g ≫ f ◁ cut MC c₀ n m g ≫ adj₂.counit ≠ 0 := by
  have h' := Reduction.pair_ne_zero adj₁ adj₂ hm h.ne_zero h.absorbs
  rwa [← reassoc_of% (unit_cut_absorb hc₀ adj₁.unit)] at h' 

end HigherFusion.Reduction
