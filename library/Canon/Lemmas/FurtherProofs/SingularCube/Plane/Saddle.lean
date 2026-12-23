/-
Saddles between two circles of a curve in the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Remove

/-!
# Saddles between two circles of a curve in the plane

While a smooth function on the plane increases or decreases, two circles `a` and `b` of its zeros
can merge to one circle `c`.  If `b` does not meet the cell of `a`, then `a` can be removed by a
change in the opposite direction.  After that `b` can be removed as well in this way, or `c` can be
removed by a further change in the direction of the merger.

## Main results

* `FurtherProofs.SingularCube.IsPicture.areInOrder_of_saddle`
-/

open Set Filter Jordan
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- A bounded open set whose frontier lies on a Jordan curve and which has a point off the curve
contains the inside of the curve, and the point lies there. -/
theorem mem_inside_of_frontier_subset {C E : Set ℂ} (hC : IsJordanCurve C) (hE : IsOpen E)
    (hb : Bornology.IsBounded E) (h : frontier E ⊆ C) {x : ℂ} (hx : x ∈ E) (hxC : x ∉ C) :
    x ∈ inside C ∧ inside C ⊆ E := by
  have key : ∀ S : Set ℂ, IsPreconnected S → Disjoint S C → x ∈ S → S ⊆ E := fun S hS hSC hxS =>
    hS.subset_of_closure_inter_subset hE ⟨x, hxS, hx⟩ fun y hy => by
      by_contra hyE
      exact disjoint_left.1 hSC hy.2 (h ⟨hy.1, by rwa [hE.interior_eq]⟩)
  have hi : x ∈ inside C := (mem_inside_or_mem_outside hxC).resolve_right fun ho =>
    not_isBounded_outside hC.isCompact
      (hb.subset (key _ hC.isConnected_outside.isPreconnected (disjoint_outside C) ho))
  exact ⟨hi, key _ hC.isConnected_inside.isPreconnected (disjoint_inside C) hi⟩

/-- Let `f ≤ g` have the same zeros near a simple zero.  Where `f` is negative near it, so is
`g`. -/
theorem eventually_neg_imp_neg {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Continuous g)
    (hfg : f ≤ g) {p : ℂ} (hfp : fderiv ℝ f p ≠ 0) (hgp : fderiv ℝ g p ≠ 0) (hp : g p = 0)
    (h : ∀ᶠ z in 𝓝 p, f z = 0 ↔ g z = 0) : ∀ᶠ z in 𝓝 p, f z < 0 → g z < 0 := by
  obtain ⟨e, hpe, -, hef, -, -⟩ :=
    PlaneCurve.exists_chart isOpen_univ (mem_univ p) hf.contDiffOn hfp
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1
    ((e.open_target.eventually_mem (e.map_source hpe)).and
      ((e.continuousAt_symm (e.map_source hpe)).eventually (by rwa [e.left_inv hpe])))
  set S := e.symm '' (Metric.ball (e p) r ∩ {q | q.1 < 0})
  have hS : IsPreconnected S := ((convex_ball _ _).inter
    (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)).isPreconnected.image _
      (e.continuousOn_symm.mono fun q hq => (hB q hq.1).1)
  have hSf : ∀ z ∈ S, f z < 0 ∧ (f z = 0 ↔ g z = 0) := by
    rintro _ ⟨q, ⟨hq, hq0⟩, rfl⟩
    refine ⟨?_, (hB q hq).2⟩
    rw [← hef _ (e.map_target (hB q hq).1), e.right_inv (hB q hq).1]
    exact hq0
  have hV : ∀ᶠ z in 𝓝 p, f z < 0 → z ∈ S := by
    filter_upwards [e.open_source.eventually_mem hpe,
      (e.continuousAt hpe).eventually (Metric.ball_mem_nhds _ hr)] with z hz hzB hz0
    exact ⟨e z, ⟨hzB, (hef z hz).trans_lt hz0⟩, e.left_inv hz⟩
  have hne : (S ∩ {z | g z < 0}).Nonempty := by
    by_contra hcon
    refine hgp (IsLocalMin.fderiv_eq_zero (hV.mono fun z hz => ?_))
    rw [hp]
    by_contra hz0
    exact hcon ⟨z, hz ((hfg z).trans_lt (not_le.1 hz0)), not_le.1 hz0⟩
  have hSg := hS.subset_of_closure_inter_subset (isOpen_lt hg continuous_const) hne fun z hz =>
    (closure_lt_subset_le hg continuous_const hz.1).lt_of_ne fun h0 =>
      (hSf z hz.2).1.ne ((hSf z hz.2).2.2 h0)
  exact hV.mono fun z hz hz0 => hSg (hz hz0)

/-- Let `f ≤ g`, let `f` be negative inside a curve `a` of its zeros, and `g` as well near a point
of `a`.  If the zeros of `g` in the cell of `a` lie on one curve `c`, then the inside of `c` lies
inside `a`, and `g` has negative values there. -/
theorem inside_subset_inside {f g : ℂ → ℝ} (hg : Continuous g) (hfg : f ≤ g) {a c : Set ℂ}
    (ha : IsJordanCurve a) (hc : IsJordanCurve c) (haf : ∀ z ∈ a, f z = 0) (hcg : ∀ z ∈ c, g z = 0)
    (hi : ∀ z ∈ inside a, f z < 0) (hac : cell a ∩ g ⁻¹' {0} ⊆ c) {p : ℂ} (hp : p ∈ a)
    (hs : ∀ᶠ z in 𝓝 p, f z < 0 → g z < 0) : inside c ⊆ inside a ∧ ∃ z ∈ inside c, g z < 0 := by
  obtain ⟨x, hx, hxg⟩ := ((mem_closure_iff_frequently.1
    (ha.closure_inside.ge (Or.inr hp))).and_eventually hs).exists
  replace hxg := hxg (hi x hx)
  set E := connectedComponentIn {z | 0 ≤ g z}ᶜ x
  have hx0 : x ∈ {z | 0 ≤ g z}ᶜ := not_le.2 hxg
  have hEg : ∀ z ∈ E, g z < 0 := fun z hz => not_le.1 (connectedComponentIn_subset _ _ hz)
  have hcl : IsClosed {z | 0 ≤ g z} := isClosed_le continuous_const hg
  have hEa : E ⊆ inside a := isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    ha.isOpen_inside ⟨x, mem_connectedComponentIn hx0, hx⟩ fun y hy =>
      (ha.closure_inside.le hy.1).resolve_right fun hya =>
        ((hfg y).trans_lt (hEg y hy.2)).ne (haf y hya)
  obtain ⟨h1, h2⟩ := mem_inside_of_frontier_subset hc (isOpen_connectedComponentIn_compl hcl x)
    ((isBounded_inside ha.isCompact).subset hEa)
    (fun y hy => hac ⟨ha.closure_inside.le (closure_mono hEa hy.1),
      le_antisymm (closure_lt_subset_le hg continuous_const (closure_mono hEg hy.1))
        (frontier_connectedComponentIn_compl_subset hcl x hy)⟩)
    (mem_connectedComponentIn hx0) fun hxc => hxg.ne (hcg x hxc)
  exact ⟨h2.trans hEa, x, h1, hxg⟩

/-- The zeros of a function and of its negative are the same. -/
theorem preimage_neg_zero (f : ℂ → ℝ) : (-f) ⁻¹' {0} = f ⁻¹' {0} := by
  ext z
  simp

/-- The functions with the other sign. -/
theorem AreInOrder.neg {o : ℂ → ℝ} {Z₁ Z₂ Z₃ : Set ℂ} (h : AreInOrder o Z₁ Z₂ Z₃) :
    AreInOrder (-o) Z₁ Z₂ Z₃ := by
  obtain ⟨f₁, f₂, f₃, h₁, h₂, h₃, rfl, rfl, rfl, h⟩ := h
  refine ⟨-f₁, -f₂, -f₃, h₁.neg, h₂.neg, h₃.neg, preimage_neg_zero _, preimage_neg_zero _,
    preimage_neg_zero _, ?_⟩
  simp only [neg_le_neg_iff]
  exact h.symm.imp And.symm And.symm

/-- A circle with no other zeros in its cell can be removed. -/
theorem IsPicture.exists_remove_of_eq {o f : ℂ → ℝ} (hf : IsPicture o f) {C Z : Set ℂ}
    (hC : IsJordanCurve C) (hZ : IsClosed Z) (hCZ : Disjoint (cell C) Z) (h : f ⁻¹' {0} = Z ∪ C) :
    ∃ φ : ℂ → ℝ, IsPicture o (f + φ) ∧ (f + φ) ⁻¹' {0} = Z ∧ Disjoint (tsupport φ) Z ∧
      (φ ≤ 0 ∧ (∀ z ∈ inside C, 0 < f z) ∨ 0 ≤ φ ∧ ∀ z ∈ inside C, f z < 0) := by
  have hZC : f ⁻¹' {0} \ C = Z := by
    rw [h, union_sdiff_right, (hCZ.mono_left (subset_cell C)).symm.sdiff_eq_left]
  have hi : Disjoint (inside C) (f ⁻¹' {0}) := by
    rw [h]
    exact (hCZ.mono_left (inside_subset_cell C)).union_right (disjoint_inside C)
  rw [← hZC] at hZ hCZ ⊢
  exact hf.exists_remove ⟨hC, h ▸ subset_union_right, hZ⟩ hi hZ hCZ

/-- **A saddle between two circles** `a` and `b`, which merge to `c`.  If `b` does not meet the cell
of `a`, then the curves without `a`, with `a` and `b`, and with `c` are in order.  The curves with
`b` and with `c` are in order with the curve without these circles, one way or the other. -/
theorem IsPicture.areInOrder_of_saddle {o f g : ℂ → ℝ} (hf : IsPicture o f) (hg : IsPicture o g)
    (hfg : f ≤ g ∨ g ≤ f) {Z a b c : Set ℂ} (hZ : IsClosed Z) (ha : IsJordanCurve a)
    (hb : IsJordanCurve b) (hc : IsJordanCurve c) (hfZ : f ⁻¹' {0} = Z ∪ b ∪ a)
    (hgZ : g ⁻¹' {0} = Z ∪ c) (hab : Disjoint (cell a) b)
    (h0 : Disjoint (cell a ∪ cell b ∪ cell c) Z) {p q : ℂ} (hp : p ∈ a ∩ c) (hq : q ∈ b ∩ c)
    (hpf : ∀ᶠ z in 𝓝 p, f z = 0 ↔ g z = 0) (hqf : ∀ᶠ z in 𝓝 q, f z = 0 ↔ g z = 0) :
    AreInOrder o (Z ∪ b) (Z ∪ b ∪ a) (Z ∪ c) ∧
      (AreInOrder o Z (Z ∪ b) (Z ∪ c) ∨ AreInOrder o Z (Z ∪ c) (Z ∪ b)) := by
  wlog hle : f ≤ g generalizing o f g
  · have := this hf.neg hg.neg (hfg.symm.imp neg_le_neg neg_le_neg)
      ((preimage_neg_zero f).trans hfZ) ((preimage_neg_zero g).trans hgZ)
      (by simpa using hpf) (by simpa using hqf) (neg_le_neg (hfg.resolve_left hle))
    simpa using And.intro this.1.neg (this.2.imp AreInOrder.neg AreInOrder.neg)
  simp only [disjoint_union_left] at h0
  obtain ⟨⟨haZ, hbZ⟩, hcZ⟩ := h0
  have hf0 : ∀ z ∈ Z ∪ b ∪ a, f z = 0 := hfZ.ge
  have hg0 : ∀ z ∈ Z ∪ c, g z = 0 := hgZ.ge
  have hgc : ∀ z ∈ c, g z = 0 := fun z hz => hg0 z (Or.inr hz)
  -- the circle `a`
  obtain ⟨φ, hφ, hφ0, hφZ, hφa⟩ := hf.exists_remove_of_eq ha (hZ.union hb.isCompact.isClosed)
    (disjoint_union_right.2 ⟨haZ, hab⟩) hfZ
  replace hφa : φ ≤ 0 := (hφa.resolve_right fun ⟨_, hi⟩ => by
    obtain ⟨h, -⟩ := inside_subset_inside hg.contDiff.continuous hle ha hc
      (fun z hz => hf0 z (Or.inr hz)) hgc hi (fun z hz =>
        (hgZ.le hz.2).resolve_left fun hzZ => disjoint_left.1 haZ hz.1 hzZ) hp.1
      (eventually_neg_imp_neg hf.contDiff hg.contDiff.continuous hle
        (hf.fderiv_ne_zero (hf0 p (Or.inr hp.1))) (hg.fderiv_ne_zero (hgc p hp.2)) (hgc p hp.2) hpf)
    have hca := closure_mono h
    rw [← hc.cell_eq_closure, ← ha.cell_eq_closure] at hca
    exact disjoint_left.1 hab (hca (Or.inr hq.2)) hq.1).1
  have hφf : f + φ ≤ f := add_le_of_nonpos_right hφa
  refine ⟨⟨f + φ, f, g, hφ, hf, hg, hφ0, hfZ, hgZ, Or.inl ⟨hφf, hle⟩⟩, ?_⟩
  -- the circle `b`
  obtain ⟨ψ, hψ, hψ0, -, ⟨hψb, -⟩ | ⟨-, hib⟩⟩ := hφ.exists_remove_of_eq hb hZ hbZ hφ0
  · exact Or.inl ⟨f + φ + ψ, f + φ, g, hψ, hφ, hg, hψ0, hφ0, hgZ,
      Or.inl ⟨add_le_of_nonpos_right hψb, hφf.trans hle⟩⟩
  obtain ⟨χ, hχ, hχ0, -, ⟨-, hic⟩ | ⟨hχc, -⟩⟩ := hg.exists_remove_of_eq hc hZ hcZ hgZ
  · have hb0 : ∀ z ∈ b, (-(f + φ)) z = 0 := fun z hz => neg_eq_zero.2 (hφ0.ge (Or.inr hz))
    have hφq : φ =ᶠ[𝓝 q] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 (disjoint_right.1 hφZ (Or.inr hq.1))
    obtain ⟨-, z, hz, hz0⟩ := inside_subset_inside (f := -g) hφ.neg.contDiff.continuous
      (neg_le_neg (hφf.trans hle)) hc hb (fun z hz => neg_eq_zero.2 (hgc z hz)) hb0
      (fun z hz => neg_lt_zero.2 (hic z hz)) (fun z hz =>
        (hφ0.le (neg_eq_zero.1 hz.2)).resolve_left fun hzZ => disjoint_left.1 hcZ hz.1 hzZ) hq.2
      (eventually_neg_imp_neg hg.neg.contDiff hφ.neg.contDiff.continuous
        (neg_le_neg (hφf.trans hle)) (hg.neg.fderiv_ne_zero (neg_eq_zero.2 (hgc q hq.2)))
        (hφ.neg.fderiv_ne_zero (hb0 q hq.1)) (hb0 q hq.1) (by
          filter_upwards [hqf, hφq] with z h1 h2
          simp [h1, h2]))
    exact ((neg_lt_zero.1 hz0).trans (hib z hz)).false.elim
  · exact Or.inr ⟨g + χ, g, f + φ, hχ, hg, hφ, hχ0, hgZ, hφ0,
      Or.inr ⟨hφf.trans hle, le_add_of_nonneg_right hχc⟩⟩

end FurtherProofs.SingularCube
