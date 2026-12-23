/-
The triangles of a split triple are those of the piece with the thin triangles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleConfined
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleProduct

/-!
# The split triangle counts

A holomorphic triangle of a split triple in a class avoiding the test points, from a start with
the first two tuples of the thin triangles, keeps its points in the block, so it splits; its
further factor is then the product of the thin triangles and the first is a triangle of the piece
of the same index.  Conversely every such triangle of the piece gives one of the split triple.

## Main results

* `FloerTheory.BorderedUniqueness.IsTriangleBlock.exists_eq_glueTriangle`: the splitting.
* `FloerTheory.BorderedUniqueness.IsTriangleBlock.exists_glueTriangle_mem`: the converse.
* `FloerTheory.BorderedUniqueness.IsTriangleBlock.ncard_rigidTriangles`: the counts.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A piece of the circle that is a graph over an interval is connected. -/
theorem isPreconnected_circleGraph {σ l r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hl : -1 ≤ l) (hr : r ≤ 1) :
    IsPreconnected {z : closedBall (0 : ℂ) 1 |
      ‖(z : ℂ)‖ = 1 ∧ 0 ≤ σ * (z : ℂ).re ∧ (z : ℂ).im ∈ Icc l r} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have key : ((↑) : closedBall (0 : ℂ) 1 → ℂ) '' {z : closedBall (0 : ℂ) 1 |
      ‖(z : ℂ)‖ = 1 ∧ 0 ≤ σ * (z : ℂ).re ∧ (z : ℂ).im ∈ Icc l r} =
      (fun y : ℝ => ((σ * Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) '' Icc l r := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hre, him⟩, rfl⟩
      refine ⟨(w : ℂ).im, him, ?_⟩
      have h1 : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
        have := Complex.sq_norm (w : ℂ); rw [hw, Complex.normSq_apply] at this; linarith
      have h2 : Real.sqrt (1 - (w : ℂ).im ^ 2) = σ * (w : ℂ).re := by
        rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) hre]
        nlinarith
      apply Complex.ext <;> simp [h2, ← mul_assoc, hσ2]
    · rintro ⟨y, hy, rfl⟩
      have h0 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      set z : ℂ := ((σ * Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hre : z.re = σ * Real.sqrt (1 - y ^ 2) := by simp [z]
      have him : z.im = y := by simp [z]
      have hn : ‖z‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him, mul_pow, Real.sq_sqrt h0, pow_two σ, hσ2]
        simp
      refine ⟨⟨z, mem_closedBall_zero_iff.2 hn.le⟩, ⟨hn, ?_, ?_⟩, rfl⟩
      · rw [hre, ← mul_assoc, hσ2, one_mul]; exact Real.sqrt_nonneg _
      · rw [him]; exact hy
  rw [key]
  exact isPreconnected_Icc.image _ (by fun_prop)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d m : ℕ} {e : OpenPartialHomeomorph S S'} {U : Set S'}
  {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
  {A B C : Fin (d + m) → Circle → S'} {k : ℕ} {w : Fin k → S'}
  {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
  {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
  {xR yR vR : SymmetricProductSpace S d}

/-- The vertices of the thin triangles lie in their open set. -/
theorem IsThinTriangles.points_vertices {P : Set S'}
    (h : IsThinTriangles U P α β γ xL yL vL Ψ) :
    (∀ r ∈ points (SymmetricProductSpace.mk xL), r ∈ U) ∧
      (∀ r ∈ points (SymmetricProductSpace.mk yL), r ∈ U) ∧
        ∀ r ∈ points (SymmetricProductSpace.mk vL), r ∈ U := by
  obtain ⟨h1, h2, h3, -⟩ := h.isWhitneyTriangle_thinPart
  exact ⟨h1 ⟨-Complex.I, by simp⟩ rfl ▸ points_thinPart_subset h.mem _,
    h2 ⟨-1, by simp⟩ rfl ▸ points_thinPart_subset h.mem _,
    h3 ⟨Complex.I, by simp⟩ rfl ▸ points_thinPart_subset h.mem _⟩

variable (h : IsTriangleBlock e U a b c wR A B C w α β γ xL yL vL Ψ KR J)
include h

/-- **Splitting.**  A holomorphic triangle of the split triple in a class avoiding the test points
from the given starts is a triangle of the piece with the thin triangles; the class of that avoids
the test points of the piece and has the same indices. -/
theorem IsTriangleBlock.exists_eq_glueTriangle (hx : ∀ r ∈ points xR, r ∈ e.source)
    (hy : ∀ r ∈ points yR, r ∈ e.source) {v : SymmetricProductSpace S' (d + m)}
    {ψ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
      (gluePair e (xR, SymmetricProductSpace.mk xL))
      (gluePair e (yR, SymmetricProductSpace.mk yL)) v}
    (hψ : IsWFreeTriangle w ψ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + m))}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin (d + m) → ℂ) J ψ) :
    ∃ (vR : SymmetricProductSpace S d)
      (uR : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (φ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR),
      (∀ z, ∀ r ∈ points (uR z), r ∈ e.source) ∧
        v = gluePair e (vR, SymmetricProductSpace.mk vL) ∧ glueTriangle e Ψ uR = u ∧
        IsWFreeTriangle wR φ ∧ uR ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) KR φ ∧
        ∀ μ, IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ μ ↔
          IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) φ μ := by
  obtain ⟨hW, rfl, hsm, hhol⟩ := hu
  obtain ⟨hA, hB, hC, -⟩ := h.families
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  obtain ⟨hxL, hyL, -⟩ := h.thin.points_vertices
  -- the split
  have hin := h.confining.mem_of_triangle
    (fun j => ⟨(isCompact_range (hA.continuous j)).isClosed,
      (isCompact_range (hB.continuous j)).isClosed, (isCompact_range (hC.continuous j)).isClosed⟩)
    (dense_compl_iUnion_curves hA hB hC) hW hsm hhol hψ
  set zm : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩ with hzm
  set z₁ : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩ with hz₁
  set zp : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩ with hzp
  have hqx : (xR, SymmetricProductSpace.mk xL) ∈ blockPairs e U := ⟨hx, hxL⟩
  have hqy : (yR, SymmetricProductSpace.mk yL) ∈ blockPairs e U := ⟨hy, hyL⟩
  obtain ⟨u₁, u₂, hsplit⟩ :=
    exists_pairSplit h.isOpen h.disjointU u hin hqx (hW.1 zm rfl)
  have hm : ∀ z, (u₁ z, u₂ z) ∈ blockPairs e U := fun z => (hsplit z).1
  have hval : ∀ z, gluePair e (u₁ z, u₂ z) = u z := fun z => (hsplit z).2
  have hxv : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I →
      u₁ z = xR ∧ u₂ z = SymmetricProductSpace.mk xL := fun z hz => Prod.mk.injEq .. ▸
    injOn_gluePair h.disjointU (hm z) hqx ((hval z).trans (hW.1 z hz))
  have hyv : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -1 →
      u₁ z = yR ∧ u₂ z = SymmetricProductSpace.mk yL := fun z hz => Prod.mk.injEq .. ▸
    injOn_gluePair h.disjointU (hm z) hqy ((hval z).trans (hW.2.1 z hz))
  -- the arcs
  obtain ⟨Za, hZa⟩ := h.exists_lower
  obtain ⟨Zb, hZb⟩ := h.exists_middle
  obtain ⟨Zc, hZc⟩ := h.exists_upper
  obtain ⟨tx, ty, -, tα, tβ, tγ⟩ := h.thin.isWhitneyTriangle_thinPart
  obtain ⟨hα, hβ, hγ⟩ := h.thin.isCurveFamily
  have harc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (0 ≤ (z : ℂ).re → u₁ z ∈ torus (range ∘ a) ∧ u₂ z ∈ torus (range ∘ α)) ∧
      ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → u₁ z ∈ torus (range ∘ b) ∧ u₂ z ∈ torus (range ∘ β)) ∧
      ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → u₁ z ∈ torus (range ∘ c) ∧ u₂ z ∈ torus (range ∘ γ)) := by
    intro z hz
    have him := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans hz.le)
    refine ⟨fun hre => ?_, fun hre hi => ?_, fun hre hi => ?_⟩
    · exact hZa.mem_of_isPreconnected (isClosed_torus_of_isCompact fun i =>
          isCompact_range (hα.continuous i))
        (isPreconnected_circleGraph (Or.inl rfl) le_rfl le_rfl) u₂.continuous hm
        (fun t ht => (hval t).symm ▸ hW.2.2.2.1 t ht.1 (by simpa using ht.2.1))
        (z₀ := zm) ⟨by simp [zm], by simp [zm], by simp [zm]⟩
        ((hxv zm rfl).2 ▸ tx zm rfl ▸ tα zm (by simp [zm]) (by simp [zm]))
        ⟨hz, by simpa using hre, him⟩
    · exact hZb.mem_of_isPreconnected (isClosed_torus_of_isCompact fun i =>
          isCompact_range (hβ.continuous i))
        (isPreconnected_circleGraph (l := -1) (r := 0) (Or.inr rfl) le_rfl zero_le_one)
        u₂.continuous hm
        (fun t ht => (hval t).symm ▸ hW.2.2.2.2.1 t ht.1 (by simpa using ht.2.1) ht.2.2.2)
        (z₀ := zm) ⟨by simp [zm], by simp [zm], by simp [zm]⟩
        ((hxv zm rfl).2 ▸ tx zm rfl ▸ tβ zm (by simp [zm]) (by simp [zm]) (by simp [zm]))
        ⟨hz, by simpa using hre, him.1, hi⟩
    · exact hZc.mem_of_isPreconnected (isClosed_torus_of_isCompact fun i =>
          isCompact_range (hγ.continuous i))
        (isPreconnected_circleGraph (l := 0) (r := 1) (Or.inr rfl) (by norm_num) le_rfl)
        u₂.continuous hm
        (fun t ht => (hval t).symm ▸ hW.2.2.2.2.2 t ht.1 (by simpa using ht.2.1) ht.2.2.1)
        (z₀ := z₁) ⟨by simp [z₁], by simp [z₁], by simp [z₁]⟩
        ((hyv z₁ rfl).2 ▸ ty z₁ rfl ▸ tγ z₁ (by simp [z₁]) (by simp [z₁]) (by simp [z₁]))
        ⟨hz, by simpa using hre, hi, him.2⟩
  -- the test points are avoided
  have havoid : ∀ i z, w i ∉ points (u z) := fun i z =>
    Stab.notMem_points_of_triangle (Stab.mem_connectedComponentIn_self (h.confining.w_off i))
      (h.confining.standard_w i) hW hsm hhol ((hψ i 0).2 rfl) z
  -- the further factor
  have ht : u₂ = thinPart Ψ := by
    refine h.thin.eq_thinPart u₂ (u₂ zp) (h.isSplitTriple.isHolomorphic_right hm hval hsm hhol)
      ⟨fun z hz => (hxv z hz).2, fun z hz => (hyv z hz).2,
        fun z hz => congrArg u₂ (Subtype.ext hz), fun z hz hre => ((harc z hz).1 hre).2,
        fun z hz hre hi => ((harc z hz).2.1 hre hi).2,
        fun z hz hre hi => ((harc z hz).2.2 hre hi).2⟩
      fun z p hp => ⟨(hm z).2 p hp, ?_⟩
    rintro ⟨i, rfl⟩
    exact havoid i z (hval z ▸
      (mem_points_gluePair_iff h.disjointU (hm z) ((hm z).2 _ hp)).2 hp)
  have hglue : glueTriangle e Ψ u₁ = u := ContinuousMap.ext fun z => by
    rw [glueTriangle_apply fun z => (hm z).1, ← ht, hval]
  have hvL : u₂ zp = SymmetricProductSpace.mk vL :=
    ht ▸ h.thin.isWhitneyTriangle_thinPart.2.2.1 zp rfl
  obtain rfl : v = gluePair e (u₁ zp, SymmetricProductSpace.mk vL) := by
    rw [← hvL, hval, hW.2.2.1 zp rfl]
  -- the factor of the piece
  have hW₁ : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      xR yR (u₁ zp) u₁ :=
    ⟨fun z hz => (hxv z hz).1, fun z hz => (hyv z hz).1,
      fun z hz => congrArg u₁ (Subtype.ext hz), fun z hz hre => ((harc z hz).1 hre).1,
      fun z hz hre hi => ((harc z hz).2.1 hre hi).1, fun z hz hre hi => ((harc z hz).2.2 hre hi).1⟩
  obtain ⟨hs₁, he₁⟩ := h.isHolomorphic_left hm hval hsm hhol ht
  refine ⟨u₁ zp, u₁, Quot.mk _ ⟨u₁, hW₁⟩, fun z => (hm z).1, rfl, hglue, fun i n => ?_,
    ⟨hW₁, rfl, hs₁, he₁⟩, fun μ => ?_⟩
  · have hz := Stab.isTriangleMultiplicity_zero_of_notMem (p := wR i) hW₁ fun z hz => by
      obtain ⟨j, hj⟩ := h.w_source i ((hm z).1 _ hz)
      exact havoid j z (hj.symm ▸ hval z ▸
        (image_mem_points_gluePair_iff h.disjointU (hm z) ((hm z).1 _ hz)).2 hz)
    exact ⟨fun hn => isTriangleMultiplicity_unique (h.confiningR.w_off i) hn hz,
      fun he => he ▸ hz⟩
  · subst hglue
    exact h.isTriangleIndex_glueTriangle_iff (fun z => (hm z).1) hW₁ hW μ

/-- **The converse.**  A holomorphic triangle of the piece in a class avoiding its test points
gives, with the thin triangles, one of the split triple avoiding the test points, of the same
indices. -/
theorem IsTriangleBlock.exists_glueTriangle_mem
    {φ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR}
    (hφ : IsWFreeTriangle wR φ) {uR : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : uR ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) KR φ) :
    (∀ z, ∀ r ∈ points (uR z), r ∈ e.source) ∧
      ∃ ψ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
          (gluePair e (xR, SymmetricProductSpace.mk xL))
          (gluePair e (yR, SymmetricProductSpace.mk yL))
          (gluePair e (vR, SymmetricProductSpace.mk vL)),
        IsWFreeTriangle w ψ ∧ glueTriangle e Ψ uR ∈ triangleModuli 𝓘(ℝ, Fin (d + m) → ℂ) J ψ ∧
          ∀ μ, IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ μ ↔
            IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) φ μ := by
  obtain ⟨hW, rfl, hsm, hhol⟩ := hu
  obtain ⟨ha, hb, hc, -⟩ := h.familiesR
  have hs := h.confiningR.mem_of_triangle
    (fun j => ⟨(isCompact_range (ha.continuous j)).isClosed,
      (isCompact_range (hb.continuous j)).isClosed, (isCompact_range (hc.continuous j)).isClosed⟩)
    (dense_compl_iUnion_curves ha hb hc) hW hsm hhol hφ
  obtain ⟨tx, ty, tv, tα, tβ, tγ⟩ := h.thin.isWhitneyTriangle_thinPart
  obtain ⟨Za, hZa⟩ := h.exists_lower
  obtain ⟨Zb, hZb⟩ := h.exists_middle
  obtain ⟨Zc, hZc⟩ := h.exists_upper
  have hm : ∀ z, (uR z, thinPart Ψ z) ∈ blockPairs e U := fun z =>
    ⟨hs z, points_thinPart_subset h.thin.mem z⟩
  have hW' : IsWhitneyTriangle (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
      (gluePair e (xR, SymmetricProductSpace.mk xL))
      (gluePair e (yR, SymmetricProductSpace.mk yL))
      (gluePair e (vR, SymmetricProductSpace.mk vL)) (glueTriangle e Ψ uR) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_,
      fun z hz hre hi => ?_, fun z hz hre hi => ?_⟩ <;> rw [glueTriangle_apply hs]
    · rw [hW.1 z hz, tx z hz]
    · rw [hW.2.1 z hz, ty z hz]
    · rw [hW.2.2.1 z hz, tv z hz]
    · exact hZa.gluePair_mem (hm z) (hW.2.2.2.1 z hz hre) (tα z hz hre)
    · exact hZb.gluePair_mem (hm z) (hW.2.2.2.2.1 z hz hre hi) (tβ z hz hre hi)
    · exact hZc.gluePair_mem (hm z) (hW.2.2.2.2.2 z hz hre hi) (tγ z hz hre hi)
  obtain ⟨hs', he'⟩ := h.isHolomorphic_glueTriangle hs hsm hhol
  refine ⟨hs, Quot.mk _ ⟨_, hW'⟩, fun i n => ?_, ⟨hW', rfl, hs', he'⟩,
    fun μ => h.isTriangleIndex_glueTriangle_iff hs hW hW' μ⟩
  have hz := Stab.isTriangleMultiplicity_zero_of_notMem (p := w i) hW' fun z hz => by
    rw [glueTriangle_apply hs] at hz
    rcases mem_union_of_mem_points_gluePair (hm z) hz with ht | hU
    · obtain ⟨j, hj⟩ := h.w_target i ht
      rw [← e.right_inv ht, image_mem_points_gluePair_iff h.disjointU (hm z) (e.map_target ht),
        ← hj] at hz
      exact Stab.notMem_points_of_triangle
        (Stab.mem_connectedComponentIn_self (h.confiningR.w_off j)) (h.confiningR.standard_w j)
        hW hsm hhol ((hφ j 0).2 rfl) z hz
    · obtain ⟨o, ho⟩ := mem_points_mk.1 ((mem_points_gluePair_iff h.disjointU (hm z) hU).1 hz)
      exact h.thin.notMem o z ⟨i, ho.symm⟩
  exact ⟨fun hn => isTriangleMultiplicity_unique (h.confining.w_off i) hn hz, fun he => he ▸ hz⟩

/-- **The split counts.**  The rigid triangles of the split triple avoiding the test points are
those of the piece with the thin triangles, and as many. -/
theorem IsTriangleBlock.ncard_rigidTriangles (hx : ∀ r ∈ points xR, r ∈ e.source)
    (hy : ∀ r ∈ points yR, r ∈ e.source) (hv : ∀ r ∈ points vR, r ∈ e.source) :
    rigidTriangles (range ∘ A) (range ∘ B) (range ∘ C) w J
        (gluePair e (xR, SymmetricProductSpace.mk xL))
        (gluePair e (yR, SymmetricProductSpace.mk yL))
        (gluePair e (vR, SymmetricProductSpace.mk vL)) =
      glueTriangle e Ψ '' rigidTriangles (range ∘ a) (range ∘ b) (range ∘ c) wR KR xR yR vR ∧
    (rigidTriangles (range ∘ A) (range ∘ B) (range ∘ C) w J
        (gluePair e (xR, SymmetricProductSpace.mk xL))
        (gluePair e (yR, SymmetricProductSpace.mk yL))
        (gluePair e (vR, SymmetricProductSpace.mk vL))).ncard =
      (rigidTriangles (range ∘ a) (range ∘ b) (range ∘ c) wR KR xR yR vR).ncard := by
  have heq : rigidTriangles (range ∘ A) (range ∘ B) (range ∘ C) w J
        (gluePair e (xR, SymmetricProductSpace.mk xL))
        (gluePair e (yR, SymmetricProductSpace.mk yL))
        (gluePair e (vR, SymmetricProductSpace.mk vL)) =
      glueTriangle e Ψ '' rigidTriangles (range ∘ a) (range ∘ b) (range ∘ c) wR KR xR yR vR := by
    ext u
    constructor
    · rintro ⟨ψ, hψ, hind, hu⟩
      obtain ⟨vR', uR, φ, hs, hvv, hg, hφ, hmem, hiff⟩ := h.exists_eq_glueTriangle hx hy hψ hu
      have hvR' : ∀ r ∈ points vR', r ∈ e.source :=
        hmem.choose.2.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hs _
      obtain rfl : vR = vR' := congrArg Prod.fst (injOn_gluePair h.disjointU
        (show (vR, SymmetricProductSpace.mk vL) ∈ blockPairs e U from
          ⟨hv, h.thin.points_vertices.2.2⟩) ⟨hvR', h.thin.points_vertices.2.2⟩ hvv)
      exact ⟨uR, ⟨φ, hφ, fun μ => (hiff μ).symm.trans (hind μ), hmem⟩, hg⟩
    · rintro ⟨uR, ⟨φ, hφ, hind, hu⟩, rfl⟩
      obtain ⟨-, ψ, hψ, hmem, hiff⟩ := h.exists_glueTriangle_mem hφ hu
      exact ⟨ψ, hψ, fun μ => (hiff μ).trans (hind μ), hmem⟩
  refine ⟨heq, heq ▸ ((glueTriangle_injOn h.disjointU h.thin.mem).mono ?_).ncard_image⟩
  rintro uR ⟨φ, hφ, -, hu⟩
  exact (h.exists_glueTriangle_mem hφ hu).1

end FloerTheory.BorderedUniqueness

end
