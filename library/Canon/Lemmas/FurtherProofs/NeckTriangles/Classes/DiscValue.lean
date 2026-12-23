/-
The index of a class of discs from its domain and the angles of its ends.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.DiskIdentity
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.CurveValue

/-!
# The index of a disc from its domain

A Whitney disc may be taken constant on a quarter of its second arc, and is then a triangle of the
first family and twice the second.  So its index is read from the domain and from angles of its two
ends, between which the domain jumps, by the formula for triangles.

## Main results

* `FurtherProofs.NeckTriangles.four_mul_triangleIndex`: the index of a triangle.
* `FurtherProofs.NeckTriangles.four_mul_maslovIndex`: the index of a disc.
-/

open Set Metric Manifold3 FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Surgery FloerTheory.AbsoluteGrading HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b c : Fin d → Circle → S}
  {x y v : SymmetricProductSpace S d}

/-- There are no turns between a family and itself. -/
theorem turnTerm_self (ha : IsCurveFamily a) (V : S → ℂ) (p : S) : Index.turnTerm a a V p = 0 := by
  classical
  refine if_neg ?_
  rintro ⟨i, s, j, t, h₁, h₂, h⟩
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) (mem_range_self s) ⟨t, h₂.trans h₁.symm⟩
  rw [ha.injective i (h₁.trans h₂.symm)] at h
  simp [mul_comm] at h

/-- The ends of an edge between tuples of points of a set are in the set. -/
theorem mem_of_hasEdgeEnds {f : S → ℤ} {C W : Set S} {s e : Fin d → ℝ}
    (h : HasEdgeEnds f a C x y s e) (hx : ∀ p ∈ points x, p ∈ W) (hy : ∀ p ∈ points y, p ∈ W)
    (k : Fin d) : a k (Circle.exp (s k)) ∈ W ∧ a k (Circle.exp (e k)) ∈ W :=
  ⟨hx _ (h.start ▸ mem_points_mk.2 ⟨k, rfl⟩), hy _ (h.finish ▸ mem_points_mk.2 ⟨k, rfl⟩)⟩

/-- The last angles on a family are determined by the tuple there, the first ones and the jumps. -/
theorem eq_of_hasEdgeEnds {f : S → ℤ} {C : Set S} (ha : IsCurveFamily a)
    (hex : ∀ k, ∃ θ, a k (Circle.exp θ) ∉ C) {s e w : Fin d → ℝ} (h : HasEdgeEnds f a C x y s e)
    (hw : mk (fun k => a k (Circle.exp (w k))) = y)
    (hj : ∀ k θ, a k (Circle.exp θ) ∉ C →
      HasJump f (a k) θ (FloerAnalysis.crossCount θ (s k) (w k))) : w = e := by
  funext k
  obtain ⟨θ, hθ⟩ := hex k
  obtain ⟨m, hm⟩ := exists_int_of_mk_eq ha (h.finish.trans hw.symm) k
  have h1 := (hj k θ hθ).unique (h.jump k θ hθ)
  rw [← crossCount_add θ (s k) (e k), hm, DomainDetermines.crossCount_add_int_mul,
    add_eq_left] at h1
  rw [hm, h1]
  simp

variable [RiemannSurface S] [Nonempty S] [CompactSpace S] {I : IndexData S} {W : Set S} {z : S}

/-- **The index of a class of triangles** from its domain and the angles of its corners. -/
theorem four_mul_triangleIndex
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f : S → ℤ} {O : TriangleAngles d} (h : IsTriangleDomain ψ f O) (hI : IsIndexData I W z)
    (hA : IsSystemData I W z a) (hB : IsSystemData I W z b) (hC : IsSystemData I W z c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W) (hvW : ∀ p ∈ points v, p ∈ W)
    {μ : ℤ} (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) :
    ((4 * μ : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((∑ q ∈ I.zeros, I.sign q * f q : ℤ) : ℂ) * (2 * π * Complex.I) +
        curveValue I a b c f O := by
  have e := h.four_mul_shiftedIndex hI hA hB hC hab hbc hac hxW hyW hvW (F := μ - 2 * f z)
    ⟨μ, f z, hμ, (h.multiplicity z hA.basepoint_notMem hB.basepoint_notMem hC.basepoint_notMem
      _).2 rfl, rfl⟩
  unfold curveValue
  push_cast at e ⊢
  linear_combination e

/-- **The index of a class of discs** from its domain and the angles of its ends. -/
theorem four_mul_maslovIndex {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    {f : S → ℤ} {sA eA sB eB : Fin d → ℝ} (hf : IsDomain (range ∘ a) (range ∘ b) φ f)
    (hEA : HasEdgeEnds f a (circleSet b) x y sA eA)
    (hEB : HasEdgeEnds f b (circleSet a) y x sB eB) (hI : IsIndexData I W z)
    (hA : IsSystemData I W z a) (hB : IsSystemData I W z b) (hab : Crosses a b)
    (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) :
    ((4 * μ : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((∑ q ∈ I.zeros, I.sign q * f q : ℤ) : ℂ) * (2 * π * Complex.I) +
        curveValue I a b b f ⟨sA, eA, sB, sB, sB, eB⟩ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  have ha := hA.family
  have hb := hB.family
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨u, hu, hom, hconst⟩ := exists_homotopic_constant_quarter hu₀
  have hq : (Quot.mk _ ⟨u₀, hu₀⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) =
      Quot.mk _ ⟨u, hu⟩ := Quot.sound hom
  rw [hq] at hf hμ
  have htri : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (b k)) x y y u :=
    ⟨hu.1, fun e he => hconst e (by simp [he]) (by simp [he]) (by simp [he]), hu.2.1, hu.2.2.1,
      fun e hn hp _ => hu.2.2.2 e hn hp, fun e hn hp _ => hu.2.2.2 e hn hp⟩
  have hπ := Real.pi_pos
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices htri
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := b) htri
  obtain ⟨wa, hwa⟩ : ∃ w, IsBoundaryLift a u (-(π / 2)) (π / 2) w :=
    exists_isBoundaryLift ha (hedge 0 (by omega))
  obtain ⟨wb, hwb⟩ : ∃ w, IsBoundaryLift b u π (3 * π / 2) w :=
    exists_isBoundaryLift hb (hedge 2 (by omega))
  obtain ⟨va, hva, rfl⟩ := exists_lift_through ha hwa (left_mem_Icc.2 (by linarith))
    (hEA.start.trans ((congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hfx).symm)
  obtain ⟨vb, hvb, rfl⟩ := exists_lift_through hb hwb (left_mem_Icc.2 (by linarith))
    (hEB.start.trans ((congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy).symm)
  -- the constant quarter
  have hquarter : ∀ t ∈ Icc (π / 2) π, diskExtension u (Complex.exp (t * Complex.I)) = y := by
    intro t ht
    have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hn.le)]
    refine hconst ⟨_, mem_closedBall_zero_iff.2 hn.le⟩ hn ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
    · rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2
  have hvc : IsBoundaryLift b u (π / 2) π fun k _ => vb k π :=
    ⟨fun k => continuousOn_const, fun t ht => hEB.start.trans (hquarter t ht).symm⟩
  have hvb' : IsBoundaryLift b u (π / 2) (3 * π / 2) fun k t => vb k (max t π) := by
    refine ⟨fun k => (hvb.1 k).comp (by fun_prop) fun t ht =>
      ⟨le_max_right _ _, max_le ht.2 (by linarith)⟩, fun t ht => ?_⟩
    beta_reduce
    rcases le_total t π with h | h
    · rw [max_eq_right h]
      exact hvc.2 t ⟨ht.1, h⟩
    · rw [max_eq_left h]
      exact hvb.2 t ⟨h, ht.2⟩
  -- the windings and the last angles
  have hwind : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → HasWindingAt w u (f w) :=
    fun w h₁ h₂ => hasWindingAt_of_isDomain hu hf h₁ h₂
  have hfree : ∀ {g g' : Fin d → Circle → S}, IsCurveFamily g → IsCurveFamily g' →
      Crosses g g' → ∀ k, ∃ θ, g k (Circle.exp θ) ∉ circleSet g' := fun hg hg' h k => by
    obtain ⟨s, hs⟩ := FloerTheory.GradingAgreement.exists_not_mem_union hg hg' hg' h h k
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    exact ⟨θ, fun hm => hs (Or.inl hm)⟩
  obtain rfl := eq_of_hasEdgeEnds ha (hfree ha hb hab) hEA (w := fun k => va k (π / 2))
    ((hva.2 _ (right_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv))
    fun k θ hθ => hasJump_lower ha hb hu hva hwind k θ fun j hj => hθ (mem_iUnion.2 ⟨j, hj⟩)
  obtain rfl := eq_of_hasEdgeEnds hb (hfree hb ha (MOV.crosses_symm hab)) hEB
    (w := fun k => vb k (3 * π / 2))
    ((hvb.2 _ (right_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension u) exp_three_pi_div_two_mul_I).trans hfx))
    fun k θ hθ => by
      have h := hasJump_upper ha hb hu hvb' hwind k θ fun j hj => hθ (mem_iUnion.2 ⟨j, hj⟩)
      rwa [max_eq_right (by linarith), max_eq_left (by linarith)] at h
  -- the two windings and the index
  obtain ⟨FR, FH, sR, sH, nR, nH, ⟨hR, hRg, hFR, hnR⟩, hH, hHg, hFH, hnH⟩ :=
    exists_windings ha hb hI.field hA.field_ne_zero hB.field_ne_zero hu
  have hglue : IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
      (fun φ e => selfIncidence I.field φ.1 (diskExtension u e)) FR :=
    ⟨sR, fun φ e he h => hR φ e he h.1, fun φ ψ e he h h' => hRg φ ψ e he h.1 h'.1,
      fun φ e he h => hFR φ e he h.1⟩
  have hwind' : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, b k t ≠ w) →
      HasWindingAt w u (f w) := fun w h₁ h₂ _ =>
    hwind w (fun k ⟨t, e⟩ => h₁ k t e) fun k ⟨t, e⟩ => h₂ k t e
  have hzero : ∀ q ∈ I.zeros, HasWindingAt q u (f q) := fun q hq => by
    have := zeros_off_systems hI hA hB hB q hq
    simp only [mem_union, mem_iUnion, not_or, not_exists] at this
    exact hwind' q (fun k t e => this.1 k ⟨t, e⟩) (fun k t e => this.2.1 k ⟨t, e⟩)
      fun k t e => this.2.2 k ⟨t, e⟩
  obtain ⟨μ', hμ', -⟩ := ClassMaslov.exists_maslovIndex_family
    SymmetricProductSpace.contMDiff_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) ha hb
    (ContinuousMap.HomotopicWith.refl u hu)
  obtain rfl : μ = μ' := (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab
    _).unique hμ ⟨u, hu, rfl, hμ'⟩
  have eμ := maslovIndex_eq ha hb hab hI.field hA.im_ne_zero hB.im_ne_zero hu hμ'
    hEA.start hEA.finish hR hRg hFR hH hHg hFH hnR hnH
  have e₁ := selfIncidence_winding_eq hI.push ha hb hb hA.field_ne_zero hB.field_ne_zero
    hB.field_ne_zero htri (isSmallTime_of_systems hI hA hB hB) hxW hyW hyW hEA.start
    hva hvc hvb hwind' hglue hnR
  have e₂ := four_mul_winding_field_triangle ha hb hb hI.field hA.field_ne_zero hB.field_ne_zero
    hB.field_ne_zero hI.sect hI.zero_iff hI.sign (zeros_off_systems hI hA hB hB) htri hva hvc hvb
    hzero hH hHg hFH hnH
  rw [eμ]
  unfold curveValue edgeTurning edgeBoxes cornerTurns pushValues fieldRatio
  simp only [turnTerm_self hb, Finset.sum_const_zero]
  push_cast at e₁ e₂ ⊢
  linear_combination (4 : ℂ) * e₁ + e₂

end FurtherProofs.NeckTriangles

end
