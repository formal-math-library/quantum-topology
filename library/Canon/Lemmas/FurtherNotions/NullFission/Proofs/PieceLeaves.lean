/-
The leaves of the pieces of a cut null clasper are null.
-/
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionBeside
import Canon.Lemmas.FurtherNotions.NullFission.LeafLoops

/-!
# The leaves of the pieces of a cut clasper

The leaves of the pieces of a cut clasper are leaves of the clasper, moved near their cores, and new
leaves in the middle of the cut edges.  So they are null-homologous off a knot if the leaves of the
clasper are.

## Main results

* `FurtherNotions.NullFission.loopClass_eq_zero_of_mem_leaf_piece`
-/

open Set Filter Topology Metric TopologicalSpace Clasper Canon.Clasper FiniteTypeFoundations
open FurtherTheorems.LMOFunctor
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullFission

/-- A loop that factors through a contractible space has class zero. -/
theorem loopClass_eq_zero_of_factor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] {c : C(Circle, X)} (f : C(Y, X)) (a : C(Circle, Y))
    (h : ∀ z, c z = f (a z)) : loopClass ℤ c = 0 := by
  obtain rfl : c = f.comp a := ContinuousMap.ext h
  have : loopClass ℤ a = 0 := by
    rw [loopClass_int_eq_hurewicz, Subsingleton.elim (FundamentalGroup.fromPath _) 1]
    exact map_zero _
  rw [loopClass_comp, this, map_zero]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  {O : Opens M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set O} {diskLeaf : Fin nd → Set O}
  {node : Fin nn → Set O} {edge : Fin ne → Set O}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → O}

/-- The leaves of the pieces of a cut clasper are null. -/
theorem loopClass_eq_zero_of_mem_leaf_piece [IsManifold (𝓡 3) 1 M]
    (h : IsAtlas (o.restrictOpens O) ∅ leaf diskLeaf node edge ends twist χ) (hd : nd = 0)
    (hO : O ≤ K.complement)
    (hnull : ∀ l (g : C(Circle, K.complement)), (∀ z, (g z : M) ∈ Subtype.val '' leaf l) →
      loopClass ℤ g = 0)
    {k : Bool → Space → Space} (hk : IsEdgeCut k) (ha : (boxClasper h).IsAllowable) (u : Fin nn)
    (i : Fin 3) (g : C(Circle, K.complement))
    (hg : ∀ z, (g z : M) ∈ Subtype.val '' (Cutting.pieceClasper hk ha (boxNode h u)).leaf i) :
    loopClass ℤ g = 0 := by
  have hA := (isAtlas_pieceChart hk ha (boxNode h u)).map (o' := o) (γ' := ∅)
    (contMDiff_subtype_val (n := ∞)) Subtype.val_injective (o.restrictOpens_preserves O)
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; trivial) fun _ => Iff.rfl
  have hX : Subtype.val '' (Cutting.pieceClasper hk ha (boxNode h u)).leaf i ⊆ K.complement := by
    rintro _ ⟨x, -, rfl⟩
    exact hO x.2
  have hr : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by norm_num
  obtain ⟨c, hc⟩ := exists_leafLoop hA i hX hr
  refine loopClass_eq_zero_of_mem_leaf hA i hX hr hc ?_ hg
  set x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 := .inr (.inr (u, i)) with hx
  obtain ⟨y, hxy, he⟩ : ∃ y, x ≠ y ∧ (ends x).1 = (ends y).1 :=
    ⟨ends.symm ((ends x).1, !(ends x).2), fun e => by
      have := congrArg (fun y => (ends y).2) e
      simp at this, by simp⟩
  obtain ⟨t, ht⟩ : ∃ t : Bool, ∀ z : Circle, (c z : M) = (boxClasper h).pieceLeaf k (ends x)
      !₂[(z : ℂ).re, (if t then -(z : ℂ).im else (z : ℂ).im) / ModelBridge.breadth, 0] :=
    ⟨_, fun z => by
      have := pieceChart_core hk ha (boxNode h u) i (Circle.norm_coe z)
      rw [nodeEnd_boxNode] at this
      rw [hc, Complex.ofReal_one, one_mul]
      exact congrArg Subtype.val this⟩
  rcases y with l | d | b
  · refine hnull l c fun z => ?_
    have hz : ‖if t then (starRingEnd ℂ) (z : ℂ) else z‖ = 1 := by
      split
      · exact (RCLike.norm_conj _).trans (Circle.norm_coe z)
      · exact Circle.norm_coe z
    have hb := mem_backBody hz.ge (hz.le.trans (by norm_num))
    have e := pieceLeaf_of_leaf (K := k) h hxy he (ModelBridge.mapsTo_kindBack .leaf hb)
    have e' : ModelBridge.kindBack .leaf ((0 : ℝ), if t then (starRingEnd ℂ) (z : ℂ) else z) =
        !₂[(z : ℂ).re, (if t then -(z : ℂ).im else (z : ℂ).im) / ModelBridge.breadth, 0] :=
      (leafBack_circle hz).trans (by cases t <;> simp)
    have e'' := endMap_circle hz
    rw [← leafBack_circle hz] at e''
    rw [ht, ← e', e, h.2.2.1 l]
    refine mem_image_of_mem _ ⟨_, ?_, rfl⟩
    rw [show ModelBridge.endMap (ModelBridge.kindBack .leaf _) = _ from e'']
    exact mem_stdAnnulus_of_norm (by rw [hz]; norm_num)
  · exact (Fin.cast hd d).elim0
  · have hcut : (boxClasper h).IsCutEnd (ends x) := (isCutEnd_iff h hxy he).2 rfl
    have hcont : Continuous ((boxClasper h).pieceLeaf k (ends x)) := by
      have h1 := contMDiffOn_univ.1 ((boxClasper h).edgeChart_isPositiveEmbeddingOn (ends x).1).2.1
      have h2 := contMDiffOn_univ.1 (hk.isPositiveEmbeddingOn (ends x).2).2.1
      have h3 : Continuous (leafPlace (ends x).2) := by
        cases (ends x).2 <;> exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
          fin_cases j <;> simp [joinMap] <;> fun_prop)
      rw [show (boxClasper h).pieceLeaf k (ends x) = _ from if_pos hcut]
      exact h1.continuous.comp (h2.continuous.comp h3)
    refine loopClass_eq_zero_of_factor (Y := Space)
      ⟨fun p => ⟨(boxClasper h).pieceLeaf k (ends x) p, hO (Subtype.coe_prop _)⟩,
        (continuous_subtype_val.comp hcont).subtype_mk _⟩
      ⟨fun z => !₂[(z : ℂ).re, (if t then -(z : ℂ).im else (z : ℂ).im) / ModelBridge.breadth, 0],
        ?_⟩ fun z => Subtype.ext (ht z)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    cases t <;> fin_cases j <;> simp <;> fun_prop

end FurtherNotions.NullFission

end
