/-
Almost complex structures of a 2-handlebody with a given boundary class.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Boundary
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Model
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Proofs.Frames
import Canon.Lemmas.FurtherNotions.SpinSurface.HandleParts
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.DualExterior

/-!
# Complex structures on a 2-handlebody

Every class of fields without zeros of the boundary of a 2-handlebody is the restriction of the
class of an almost complex structure with one puncture: the structure given along the boundary
extends over the handles, since the positive complex structures of `ℝ³ × ℝ` form a simply connected
space, and then over the ball without its centre, by rays.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_restrictsTo`
-/

open Set Metric Function Topology
open FloerAnalysis FloerAnalysis.LoopSurgery
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {n : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {J : ∀ x : W, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

/-- The closed handle. -/
private abbrev bidisc : Set (ℂ × ℂ) := closedBall 0 1 ×ˢ closedBall 0 1

section Handles

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin n → ℂ × ℂ → W}

/-- A structure along the boundary extends over the handles. -/
theorem exists_structure_handles (hd : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hJ : IsAlmostComplexFamilyOn oW ((𝓡∂ 4).boundary W) fun _ => J) (s : Finset (Fin n)) :
    ∃ J' : ∀ x : W, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oW ((𝓡∂ 4).boundary W ∪ ⋃ i ∈ s, η i '' bidisc) (fun _ => J') ∧
        ∀ x ∈ (𝓡∂ 4).boundary W, J' x = J x := by
  have h := SpinSurface.isHandleMaps hd
  have := h.t2Space
  have hcl : IsClosed ((𝓡∂ 4).boundary W) := (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  induction s using Finset.induction_on with
  | empty => exact ⟨J, by simpa using hJ, fun _ _ => rfl⟩
  | insert i s hi ih =>
    obtain ⟨J₁, hJ₁, hJJ₁⟩ := ih
    set C := (𝓡∂ 4).boundary W ∪ ⋃ i ∈ s, η i '' bidisc with hC
    let f : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → W := fun q => η i (q.1, q.2)
    have hCc : IsClosed C := hcl.union <| s.finite_toSet.isClosed_biUnion fun k _ => by
      simpa using SpinSurface.isClosed_image_handle h k isClosed_univ
    have hf : Continuous f := (h.continuousOn_handle i).comp_continuous (by fun_prop)
      fun q => ⟨q.1.2, q.2.2⟩
    have hfi : Injective f := fun p q hpq => by
      have := h.injOn_handle i ⟨p.1.2, p.2.2⟩ ⟨q.1.2, q.2.2⟩ hpq
      exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))
    have hfC : ∀ q, q ∈ f ⁻¹' C ↔ ‖(q.2 : ℂ)‖ = 1 := fun q => by
      refine ⟨fun hq => ?_, fun hq => Or.inl ?_⟩
      · rcases hq with hq | hq
        · by_contra h1
          exact (𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (h.isInteriorPoint_handle i
            (mem_closedBall_zero_iff.1 q.1.2)
            (lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.2.2) h1)) hq
        · obtain ⟨k, hk, q', hq', he⟩ := mem_iUnion₂.1 hq
          exact (hi (((h.handle_eq_handle_iff hq' ⟨q.1.2, q.2.2⟩).1 he).1 ▸ hk)).elim
      · rw [SpinSurface.boundary_eq hd]
        exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨q.1.2, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩)
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    obtain ⟨A, hA⟩ := exists_isTubeReading oW hf
    obtain ⟨J₂, hJ₂, hJJ₂⟩ := exists_isAlmostComplexFamilyOn_union hCc hJ₁ hf hfi hA (P := ∅)
      (empty_disjoint _) fun γ hγ hγ' => by
        have hm : ∀ p : closedBall (0 : ℂ) 1 × Circle, (p.1, Circle.toClosedBall p.2) ∈ f ⁻¹' C :=
          fun p => (hfC _).2 p.2.norm_coe
        obtain ⟨Γ, hΓ, hΓs, hΓp, hΓγ⟩ := exists_handle_extension
          (γ := fun p => γ (p.1, Circle.toClosedBall p.2))
          (hγ.comp_continuous (by fun_prop) hm) (fun p => (hγ' _ (hm p)).1)
          fun p => (hγ' _ (hm p)).2
        refine ⟨Γ, hΓ.continuousOn, fun z _ => ⟨hΓs z, hΓp z⟩, fun z hz => ?_⟩
        exact hΓγ z.1 ⟨z.2, mem_sphere_zero_iff_norm.2 ((hfC z).1 hz)⟩
    refine ⟨J₂, ?_, fun x hx => (hJJ₂ x (Or.inl hx)).trans (hJJ₁ x hx)⟩
    have hr : range f = η i '' bidisc := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, rfl⟩
        exact ⟨_, ⟨q.1.2, q.2.2⟩, rfl⟩
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), rfl⟩
    rw [Finset.set_biUnion_insert, union_comm (η i '' bidisc), ← union_assoc, ← hC, ← hr]
    simpa only [image_empty, compl_empty, inter_univ] using hJ₂

/-- A structure along the boundary extends over a 2-handlebody without the centre of its ball. -/
theorem exists_structure_compl (hd : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hJ : IsAlmostComplexFamilyOn oW ((𝓡∂ 4).boundary W) fun _ => J) :
    (𝓡∂ 4).IsInteriorPoint (b 0) ∧
      ∃ J' : ∀ x : W, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
        IsAlmostComplexFamilyOn oW {b 0}ᶜ (fun _ => J') ∧ ∀ x ∈ (𝓡∂ 4).boundary W, J' x = J x := by
  have h := SpinSurface.isHandleMaps hd
  have := h.t2Space
  have hcl : IsClosed ((𝓡∂ 4).boundary W) := (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  obtain ⟨J₁, hJ₁, hJJ₁⟩ := exists_structure_handles hd hJ Finset.univ
  set C := (𝓡∂ 4).boundary W ∪ ⋃ i ∈ Finset.univ, η i '' bidisc with hC
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → W := fun x => b x
  have hCc : IsClosed C := hcl.union <| Finset.univ.finite_toSet.isClosed_biUnion fun k _ => by
    simpa using SpinSurface.isClosed_image_handle h k isClosed_univ
  have hf : Continuous f := h.continuousOn_ball.comp_continuous (by fun_prop) fun x => x.2
  have hfi : Injective f := fun x y hxy => Subtype.ext (h.injOn_ball x.2 y.2 hxy)
  have hfC : ∀ x, x ∈ f ⁻¹' C ↔ ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun x => by
    have hη : ∀ i, ∀ q ∈ bidisc, η i q = b x → ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      fun i q hq he => by
        rw [((h.ball_eq_handle_iff (mem_closedBall_zero_iff.1 x.2) hq).1 he.symm).2]
        exact mem_sphere_zero_iff_norm.1 (T i _).2
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases hx with hx | hx
      · rw [SpinSurface.boundary_eq hd] at hx
        rcases hx with ⟨y, -, hy⟩ | hx
        · rw [← h.injOn_ball (sphere_subset_closedBall y.2) x.2 hy]
          exact mem_sphere_zero_iff_norm.1 y.2
        · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hx
          exact hη i q ⟨hq.1, sphere_subset_closedBall hq.2⟩ he
      · obtain ⟨i, -, q, hq, he⟩ := mem_iUnion₂.1 hx
        exact hη i q hq he
    · by_cases hT : (⟨x, mem_sphere_zero_iff_norm.2 hx⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        T.exterior
      · left
        rw [SpinSurface.boundary_eq hd]
        exact Or.inl ⟨_, hT, rfl⟩
      · right
        obtain ⟨i, ⟨t, w⟩, hw, he⟩ := mem_iUnion.1 (not_not.1 hT)
        have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw.2).le
        refine mem_iUnion₂.2 ⟨i, Finset.mem_univ i, (Circle.exp t, w),
          ⟨mem_closedBall_zero_iff.2 (Circle.exp t).norm_coe.le, mem_closedBall_zero_iff.2 hw1⟩, ?_⟩
        rw [← h.ball_tube i t hw1, he]
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).contractibleSpace ⟨0, by simp⟩
  let c : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨0, by simp⟩
  obtain ⟨A, hA⟩ := exists_isTubeReading oW hf
  obtain ⟨J₂, hJ₂, hJJ₂⟩ := exists_isAlmostComplexFamilyOn_union hCc hJ₁ hf hfi hA (P := {c})
    (by simp [hfC, c]) fun γ hγ hγ' => by
      have h0 : ∀ x ∈ ({c}ᶜ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun x hx h0 => hx (Subtype.ext h0)
      let r : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x =>
        ⟨‖(x : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 4)), by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
          exact inv_mul_le_one⟩
      have hr : ContinuousOn r {c}ᶜ := IsInducing.subtypeVal.continuousOn_iff.2 <|
        (ContinuousOn.inv₀ (by fun_prop) fun x hx => norm_ne_zero_iff.2 (h0 x hx)).smul
          (by fun_prop)
      have hrC : ∀ x ∈ ({c}ᶜ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)), r x ∈ f ⁻¹' C :=
        fun x hx => (hfC _).2 (norm_smul_inv_norm (𝕜 := ℝ) (h0 x hx))
      refine ⟨fun x => γ (r x), hγ.comp hr hrC, fun x hx => hγ' _ (hrC x hx), fun x hx => ?_⟩
      have h1 : r x = x := Subtype.ext <| by simp [r, (hfC x).1 hx]
      exact congrArg γ h1
  have hu : C ∪ range f = univ := eq_univ_of_forall fun x => by
    rcases SpinSurface.exists_ball_or_handle hd x with ⟨y, hy, rfl⟩ | ⟨i, q, hq, rfl⟩
    · exact Or.inr ⟨⟨y, hy⟩, rfl⟩
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_univ i, q, hq, rfl⟩))
  rw [hu, univ_inter, image_singleton] at hJ₂
  refine ⟨(𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _ |>.2 fun hb => ?_, J₂, hJ₂,
    fun x hx => (hJJ₂ x (Or.inl hx)).trans (hJJ₁ x hx)⟩
  simpa [c] using (hfC c).1 (Or.inl hb)

end Handles

/-- **Every class of the boundary of a 2-handlebody is a restriction**: it is the class of the
positive normals of an almost complex structure with one puncture. -/
theorem exists_restrictsTo
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hW : Kirby.IsTwoHandlebody L W oW) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {j : M → W} (hj : o.IsBoundary j oW)
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (σ : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃ S : AlmostComplexPair oW, RestrictsTo (-o) j S.spinC σ := by
  obtain ⟨-, T, -, φ, b, η, hd⟩ := hW
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep σ
  have := (SpinSurface.isHandleMaps hd).compactSpace
  have := (SpinSurface.isHandleMaps hd).t2Space
  have hje : IsEmbedding j := hj.2.1
  have hjr : range j = (𝓡∂ 4).boundary W := hj.2.2.1
  have hjc : IsClosedEmbedding j :=
    ⟨hje, hjr ▸ (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)⟩
  have := hjc.compactSpace
  have := hje.t2Space
  obtain ⟨J, hJ, hn⟩ := exists_isPositiveNormal hj (isPositiveFrame_frameMap
    (InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace (-o)).some) hv
  obtain ⟨h0, J', hJ', hJJ'⟩ := exists_structure_compl hd (hjr ▸ hJ)
  classical
  let K : ∀ x : W, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := update J' (b 0) 0
  have hK : ∀ x ∈ ({b 0}ᶜ : Set W), K x = J' x := fun x hx => update_of_ne hx _ _
  have hKj : ∀ y, K (j y) = J (j y) := fun y => by
    have hy : j y ∈ (𝓡∂ 4).boundary W := hjr ▸ mem_range_self y
    refine (hK _ fun hb => ?_).trans (hJJ' _ hy)
    exact (𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 h0 (hb ▸ hy)
  refine ⟨⟨{b 0}, by simpa using h0, K, by simp [K], ?_⟩, ⟨hjs, hjc, hj.2.2.2.1, fun y =>
    hjr ▸ mem_range_self y⟩, _, rfl, v, hv, ?_, rfl⟩
  · simpa using isAlmostComplexFamilyOn_congr hJ' hK
  · intro y
    simpa only [hKj] using hn y

end FurtherNotions.QuadraticCorrection

end
