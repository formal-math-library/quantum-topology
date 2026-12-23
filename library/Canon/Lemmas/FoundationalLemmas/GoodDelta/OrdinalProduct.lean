import Canon.InfinityCat.GoodMonoidal
import Canon.Lemmas.FoundationalLemmas.RelativeTensor.OrderedMonoid
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.MeetFamiliesGoodMonoidal
import Canon.Lemmas.InfinityCat.OrderedActionFunctor
import Canon.Lemmas.InfinityCat.OrderedMonoidBar
import Mathlib.Algebra.Order.Group.Opposite
import Mathlib.SetTheory.Ordinal.Family

/-!
# Preservation in one variable does not give goodness

The ordinals of the small universe with the ordinal product are an ordered monoid.  Its monoidal
infinity-category has the colimits of the small sifted shapes, the suprema, and the tensor product
with a fixed left factor preserves them, as the product is continuous in the right factor.  It is
not continuous in the left factor, `(sup n) * 2 ≠ sup (n * 2)`, so this monoidal
infinity-category is not good.  With the opposite product the two variables change places.

## Main results

* `FoundationalLemmas.GoodDelta.elementVal_tensor_app`: the tensor products of the monoidal
  infinity-category of an ordered monoid are its product.
* `FoundationalLemmas.GoodDelta.right_variable_and_not_isGoodMonoidal_ordinal`,
  `FoundationalLemmas.GoodDelta.left_variable_and_not_isGoodMonoidal_ordinal_op`: the examples.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.MonoidBar InfinityCat.OrderedAction

namespace FoundationalLemmas.GoodDelta

/-- The opposite of a monoid with a product monotone in the right factor is one with a product
monotone in the left factor. -/
instance mulLeftMono_mulOpposite {α : Type*} [Mul α] [Preorder α] [MulRightMono α] :
    MulLeftMono αᵐᵒᵖ :=
  ⟨fun a b c h => show b.unop * a.unop ≤ c.unop * a.unop from
    mul_le_mul_left (show b.unop ≤ c.unop from h) _⟩

/-- The opposite of a monoid with a product monotone in the left factor is one with a product
monotone in the right factor. -/
instance mulRightMono_mulOpposite {α : Type*} [Mul α] [Preorder α] [MulLeftMono α] :
    MulRightMono αᵐᵒᵖ :=
  ⟨fun a b c h => show a.unop * b.unop ≤ a.unop * c.unop from
    mul_le_mul_right (show b.unop ≤ c.unop from h) _⟩

section OrderedMonoid

variable (M : Type u) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The underlying infinity-category of the monoidal infinity-category of an ordered monoid. -/
abbrev orderedUnderlying : SSet.{u} :=
  deltaUnderlying 1 (orderedBarProj M)

/-- A chain in the elements over `[1]` is a chain in the monoid. -/
def nerveFibreIso :
    nerve (OrderedElements.Fibre (orderedBarFunctor M) (op (DeltaN.corolla.{u} 1))) ≅ nerve M where
  hom :=
    { app := fun _ => ↾fun σ =>
        { obj := fun i => (σ.obj i).val (0 : Fin 1)
          map := fun h => homOfLE ((σ.map h).down (0 : Fin 1)) } }
  inv :=
    { app := fun _ => ↾fun σ =>
        { obj := fun i => ⟨fun _ => σ.obj i⟩
          map := fun h => ⟨fun _ => leOfHom (σ.map h)⟩ } }
  hom_inv_id := nerve_hom_ext_of_isThin fun v => ComposableArrows.ext₀
    (OrderedElements.Fibre.ext
      (funext fun i => congrArg (v.obj 0).val (Subsingleton.elim (0 : Fin 1) i)))
  inv_hom_id := nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ rfl

/-- The underlying infinity-category of the monoidal infinity-category of an ordered monoid is
the nerve of the monoid. -/
noncomputable def underlyingIso : orderedUnderlying M ≅ nerve M :=
  (OrderedElements.fibreIso (orderedBarFunctor M) (op (DeltaN.corolla.{u} 1))).symm ≪≫
    nerveFibreIso M

variable {M}

/-- The element of the monoid of a vertex of the underlying infinity-category. -/
noncomputable def elementVal (v : (orderedUnderlying M) _⦋0⦌) : M :=
  nerveEquiv ((underlyingIso M).hom.app _ v)

theorem elementVal_eq (v : (orderedUnderlying M) _⦋0⦌) :
    elementVal v =
      fibreVal (F := orderedBarFunctor M) (b := op (DeltaN.corolla.{u} 1)) v (0 : Fin 1) :=
  rfl

/-- A tensor product of the monoidal infinity-category of an ordered monoid sends a pair of
vertices to the product of their elements. -/
theorem elementVal_tensor_app {T : orderedUnderlying M ⊗ orderedUnderlying M ⟶ orderedUnderlying M}
    (hT : IsMonoidalProduct (orderedBarProj M) T)
    (x : (orderedUnderlying M ⊗ orderedUnderlying M) _⦋0⦌) :
    elementVal (T.app _ x) = elementVal x.1 * elementVal x.2 := by
  obtain ⟨-, F₀, F₁, D, G, h₀, h₁, hD, -, hε, hT'⟩ := hT
  have hε₀ := hε.comp_right (fst _ _)
  simp only [Category.assoc, lift_fst, Category.id_comp] at hε₀
  have hε₁ := hε.comp_right (snd _ _)
  simp only [Category.assoc, lift_snd, Category.id_comp] at hε₁
  have hG₀ : G ≫ F₀ = fst _ _ := eq_of_areNaturallyEquivalent
    (F := orderedBarFunctor M) (b := op (DeltaN.corolla.{u} 1)) hε₀
  have hG₁ : G ≫ F₁ = snd _ _ := eq_of_areNaturallyEquivalent
    (F := orderedBarFunctor M) (b := op (DeltaN.corolla.{u} 1)) hε₁
  have hTD : G ≫ D = T := eq_of_areNaturallyEquivalent
    (F := orderedBarFunctor M) (b := op (DeltaN.corolla.{u} 1)) hT'
  let b₂ : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋2⦌)
  obtain ⟨w, hw⟩ : ∃ w, fibrePt (orderedBarFunctor M) b₂ w = G.app _ x :=
    ⟨_, fibrePt_fibreVal _⟩
  have hcell : ∀ (c : Fin 2) (F' : (fibre (orderedBarProj M) (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶
      orderedUnderlying M),
      IsAssociatedFunctor (orderedBarProj M) (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => c) F' →
      elementVal (F'.app _ (G.app _ x)) = (w : Fin 2 → M) c := fun c F' hF' => by
    rw [← hw, elementVal_eq]
    refine (congrArg (fun v => fibreVal (F := orderedBarFunctor M) v (0 : Fin 1))
      (app_fibrePt hF' w)).trans ?_
    refine (congrFun (fibreVal_fibrePt _) _).trans ?_
    exact orderedBarFunctor_map_cellHom (fun _ => ⦋2⦌) (fun _ => c) w 0
  have e₀ := hcell 0 F₀ h₀
  have e₁ := hcell 1 F₁ h₁
  have ed : elementVal (D.app _ (G.app _ x)) = (w : Fin 2 → M) 0 * (w : Fin 2 → M) 1 := by
    rw [← hw, elementVal_eq]
    refine (congrArg (fun v => fibreVal (F := orderedBarFunctor M) v (0 : Fin 1))
      (app_fibrePt hD w)).trans ?_
    refine (congrFun (fibreVal_fibrePt _) _).trans ?_
    exact RelativeTensor.segProd_two w
  have a₀ : F₀.app _ (G.app _ x) = x.1 := congrArg (fun φ => φ.app (op ⦋0⦌) x) hG₀
  have a₁ : F₁.app _ (G.app _ x) = x.2 := congrArg (fun φ => φ.app (op ⦋0⦌) x) hG₁
  rw [← hTD, ← a₀, ← a₁, e₀, e₁]
  exact ed

/-- A map of the underlying infinity-category that acts on the elements by a monotone map `g` is
the nerve of `g`. -/
theorem eq_of_elementVal_app {g : M → M} (hg : Monotone g)
    {F : orderedUnderlying M ⟶ orderedUnderlying M}
    (hF : ∀ v, elementVal (F.app _ v) = g (elementVal v)) :
    F = (underlyingIso M).hom ≫ nerveMap hg.functor ≫ (underlyingIso M).symm.hom := by
  rw [Iso.symm_hom, ← Category.assoc, Iso.eq_comp_inv]
  exact nerve_hom_ext_of_isThin fun v => nerveEquiv.injective (hF v)

/-- A tensor product with a fixed factor preserves the colimits of a nonempty shape when the
product with that factor carries least upper bounds to least upper bounds. -/
theorem preservesColimitsOfShape_of_elementVal_app {g : M → M} (hg : Monotone g)
    {F : orderedUnderlying M ⟶ orderedUnderlying M}
    (hF : ∀ v, elementVal (F.app _ v) = g (elementVal v)) {K : SSet.{u}} (hK : Nonempty (K _⦋0⦌))
    (hlub : ∀ (s : Set M) (x : M), IsLUB s x → s.Nonempty → IsLUB (g '' s) (g x)) :
    PreservesColimitsOfShape K F := by
  rw [eq_of_elementVal_app hg hF]
  refine ((preservesColimitsOfShape_nerveMap_iff g hg K).2 fun d x hx => ?_).iso_comp_iso _ _
  have := hlub _ x hx (Set.range_nonempty _)
  rwa [← Set.range_comp] at this

/-- An increasing sequence of pairs whose least upper bound is not sent by the product to a least
upper bound shows that no tensor product preserves the colimits of the shape of the natural
numbers. -/
theorem not_preservesColimitsOfShape_nerve_nat
    {T : orderedUnderlying M ⊗ orderedUnderlying M ⟶ orderedUnderlying M}
    (hT : IsMonoidalProduct (orderedBarProj M) T) {q : ULift.{u} ℕ → OrderPair M} (hq : Monotone q)
    {x : OrderPair M} (hx : IsLUB (Set.range q) x)
    (h : ¬ IsLUB (Set.range fun n => (q n).fst * (q n).snd) (x.fst * x.snd)) :
    ¬ PreservesColimitsOfShape (nerve (ULift.{u} ℕ)) T := by
  intro hp
  let E : orderedUnderlying M ⊗ orderedUnderlying M ≅ nerve (OrderPair M) :=
    (underlyingIso M ⊗ᵢ underlyingIso M) ≪≫ nerveProdOrderIso M
  have hm : Monotone fun y : OrderPair M => y.fst * y.snd := fun _ _ hy => mul_le_mul' hy.1 hy.2
  have hE : nerveMap hm.functor = E.symm.hom ≫ T ≫ (underlyingIso M).hom := by
    rw [Iso.symm_hom, Iso.eq_inv_comp]
    refine nerve_hom_ext_of_isThin fun v => nerveEquiv.injective ?_
    have hv : E.hom.app (op ⦋0⦌) v =
        nerveEquiv.symm (⟨elementVal v.1, elementVal v.2⟩ : OrderPair M) :=
      nerveProdOrderIso_hom_app M _
    refine Eq.trans ?_ (elementVal_tensor_app hT v).symm
    exact (congrArg nerveEquiv ((congrArg ((nerveMap hm.functor).app (op ⦋0⦌)) hv).trans
      (nerveMap_app_mk₀ hm.functor _))).trans (nerveEquiv.apply_symm_apply _)
  have hpres := hp.iso_comp_iso E.symm (underlyingIso M)
  rw [← hE, preservesColimitsOfShape_nerveMap_iff _ hm] at hpres
  have hr : ∀ {β : Type u} (g : ULift.{u} ℕ → β), Set.range (fun k : (nerve (ULift.{u} ℕ)) _⦋0⦌ =>
      g (nerveEquiv k)) = Set.range g := fun g => nerveEquiv.surjective.range_comp g
  have hpt : ∀ k, nerveEquiv ((nerveMap hq.functor).app (op ⦋0⦌) k) = q (nerveEquiv k) :=
    fun k => rfl
  have := hpres (nerveMap hq.functor) x (by simpa only [hpt, hr] using hx)
  simp only [hpt, hr fun n => (q n).fst * (q n).snd] at this
  exact h this

end OrderedMonoid

section Ordinal

open Ordinal

/-- The product with a fixed left factor carries the least upper bound of a nonempty set of
ordinals to the least upper bound of the image. -/
theorem isLUB_image_mul_left (a : Ordinal.{u}) {s : Set Ordinal.{u}} {x : Ordinal.{u}}
    (hx : IsLUB s x) (hs : s.Nonempty) : IsLUB ((a * ·) '' s) (a * x) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul]
    rw [hs.image_const]
    exact isLUB_singleton
  · exact (isNormal_mul_right (pos_iff_ne_zero.2 ha)).map_isLUB hx hs

/-- Twice a natural number is a natural number, so the supremum of these is `ω` and not `ω * 2`. -/
theorem not_isLUB_natCast_mul_two :
    ¬ IsLUB (Set.range fun n : ULift.{u + 1} ℕ => (n.down : Ordinal.{u}) * 2) (ω * 2) := by
  intro h
  have hle : ω * 2 ≤ (ω : Ordinal.{u}) := h.2 (by
    rintro _ ⟨n, rfl⟩
    exact_mod_cast (natCast_lt_omega0 (n.down * 2)).le)
  exact hle.not_gt (lt_mul_of_one_lt_right omega0_pos one_lt_two)

/-- The natural numbers have least upper bound `ω`. -/
theorem isLUB_range_natCast :
    IsLUB (Set.range fun n : ULift.{u + 1} ℕ => (n.down : Ordinal.{u})) ω :=
  ⟨by rintro _ ⟨n, rfl⟩; exact (natCast_lt_omega0 n.down).le,
    fun y hy => omega0_le.2 fun n => hy ⟨⟨n⟩, rfl⟩⟩

/-- The ordinals with the product: small sifted colimits exist, every tensor product preserves
them in the right variable for each fixed left factor, and it is not good. -/
theorem right_variable_and_not_isGoodMonoidal_ordinal :
    IsDeltaMonoidal 1 (orderedBarProj Ordinal.{u}) ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        HasColimitsOfShape K (orderedUnderlying Ordinal.{u}) ∧
          ∀ T, IsMonoidalProduct (orderedBarProj Ordinal.{u}) T →
            ∀ x, PreservesColimitsOfShape K (lift (SSet.const x) (𝟙 _) ≫ T)) ∧
      ¬ IsGoodMonoidal (orderedBarProj Ordinal.{u}) := by
  have hp := isDeltaMonoidal_orderedBarProj Ordinal.{u}
  refine ⟨hp, fun K hK hs => ⟨HasColimitsOfShape.of_iso (underlyingIso _).symm
    ((InfinityCat.hasColimitsOfShape_nerve_iff K).2 fun d => ?_), fun T hT x => ?_⟩, fun hg => ?_⟩
  · have := hK (op ⦋0⦌)
    exact ⟨_, isLUB_csSup' bddAbove_of_small⟩
  · refine preservesColimitsOfShape_of_elementVal_app (g := fun y => elementVal x * y)
      (fun _ _ h => mul_le_mul' le_rfl h) (fun v => ?_) hs.1
      fun _ _ h hne => isLUB_image_mul_left _ h hne
    refine (elementVal_tensor_app hT _).trans ?_
    exact congrArg (fun y => elementVal y * elementVal v) (InfinityCat.const_app_vertex x v)
  · obtain ⟨T, hT⟩ := hp.exists_isMonoidalProduct
    refine not_preservesColimitsOfShape_nerve_nat hT
      (q := fun n => (⟨(n.down : Ordinal.{u}), 2⟩ : OrderPair _))
      (fun _ _ h => ⟨Nat.cast_le.2 h, le_rfl⟩) (x := ⟨ω, 2⟩) ⟨?_, fun y hy => ?_⟩
      not_isLUB_natCast_mul_two
      ((hg.2 _ small_nerve_nat_obj (isSifted_nerve_of_semilatticeSup _)).2 T hT)
    · rintro _ ⟨n, rfl⟩
      exact ⟨isLUB_range_natCast.1 ⟨n, rfl⟩, le_rfl⟩
    · exact ⟨isLUB_range_natCast.2 (by rintro _ ⟨n, rfl⟩; exact (hy ⟨n, rfl⟩).1),
        (hy ⟨⟨0⟩, rfl⟩).2⟩

/-- The ordinals with the opposite product: small sifted colimits exist, every tensor product
preserves them in the left variable for each fixed right factor, and it is not good. -/
theorem left_variable_and_not_isGoodMonoidal_ordinal_op :
    IsDeltaMonoidal 1 (orderedBarProj (Ordinal.{u})ᵐᵒᵖ) ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        HasColimitsOfShape K (orderedUnderlying (Ordinal.{u})ᵐᵒᵖ) ∧
          ∀ T, IsMonoidalProduct (orderedBarProj (Ordinal.{u})ᵐᵒᵖ) T →
            ∀ x, PreservesColimitsOfShape K (lift (𝟙 _) (SSet.const x) ≫ T)) ∧
      ¬ IsGoodMonoidal (orderedBarProj (Ordinal.{u})ᵐᵒᵖ) := by
  have hp := isDeltaMonoidal_orderedBarProj (Ordinal.{u})ᵐᵒᵖ
  have tr : ∀ {s : Set (Ordinal.{u})ᵐᵒᵖ} {x : (Ordinal.{u})ᵐᵒᵖ},
      IsLUB (MulOpposite.unop '' s) x.unop ↔ IsLUB s x := fun {s x} =>
    ⟨fun h => ⟨fun y hy => h.1 ⟨y, hy, rfl⟩,
        fun y hy => h.2 (by rintro _ ⟨z, hz, rfl⟩; exact hy hz)⟩,
      fun h => ⟨by rintro _ ⟨z, hz, rfl⟩; exact h.1 hz,
        fun y hy => h.2 (show MulOpposite.op y ∈ upperBounds s from fun z hz => hy ⟨z, hz, rfl⟩)⟩⟩
  refine ⟨hp, fun K hK hs => ⟨HasColimitsOfShape.of_iso (underlyingIso _).symm
    ((InfinityCat.hasColimitsOfShape_nerve_iff K).2 fun d => ?_), fun T hT x => ?_⟩, fun hg => ?_⟩
  · have := hK (op ⦋0⦌)
    exact ⟨MulOpposite.op _, tr.1 (isLUB_csSup' bddAbove_of_small)⟩
  · refine preservesColimitsOfShape_of_elementVal_app (g := fun y => y * elementVal x)
      (fun _ _ h => mul_le_mul' h le_rfl) (fun v => ?_) hs.1 fun s y h hne => ?_
    · refine (elementVal_tensor_app hT _).trans ?_
      exact congrArg (fun y => elementVal v * elementVal y) (InfinityCat.const_app_vertex x v)
    · have := isLUB_image_mul_left (elementVal x).unop (tr.2 h) (hne.image _)
      refine tr.1 ?_
      rwa [Set.image_image] at this ⊢
  · obtain ⟨T, hT⟩ := hp.exists_isMonoidalProduct
    refine not_preservesColimitsOfShape_nerve_nat hT
      (q := fun n => (⟨MulOpposite.op 2, MulOpposite.op (n.down : Ordinal.{u})⟩ : OrderPair _))
      (fun _ _ h => ⟨le_rfl, MulOpposite.op_le_op.2 (Nat.cast_le.2 h)⟩)
      (x := ⟨MulOpposite.op 2, MulOpposite.op ω⟩) ⟨?_, fun y hy => ?_⟩
      (fun h => not_isLUB_natCast_mul_two ?_)
      ((hg.2 _ small_nerve_nat_obj (isSifted_nerve_of_semilatticeSup _)).2 T hT)
    · rintro _ ⟨n, rfl⟩
      exact ⟨le_rfl, isLUB_range_natCast.1 ⟨n, rfl⟩⟩
    · exact ⟨(hy ⟨⟨0⟩, rfl⟩).1,
        isLUB_range_natCast.2 (by rintro _ ⟨n, rfl⟩; exact (hy ⟨n, rfl⟩).2)⟩
    · have := tr.2 h
      rwa [← Set.range_comp] at this

end Ordinal

end FoundationalLemmas.GoodDelta
