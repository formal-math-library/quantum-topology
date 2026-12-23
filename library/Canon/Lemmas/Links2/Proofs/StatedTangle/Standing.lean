/-
Tangles of bands which stand vertically in a column.
-/
import Canon.Bridge.Proofs.Skein.Marked.BallColumn
import Canon.Lemmas.Links2.Proofs.StatedTangle.CommonCurves
import Canon.Lemmas.Skein.Wall.OffWall
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Column

/-!
# Tangles which stand in a column

Several tangles of bands run along each other outside the ball of a column, and inside the ball
their transversals stand vertically.  Then they are represented by framed curves which agree outside
the column and are vertically framed inside.

## Main definitions and results

* `Published2.Links.StatedTangle.columnBall`: the ball of a column.
* `Published2.Links.StatedTangle.exists_represents_standing`: the framed curves.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-! ### The ball of a column -/

section Ball

variable {U : TopologicalSpace.Opens F} {ψ : EuclideanSpace ℝ (Fin 2) → U} {r₀ r : ℝ}

/-- The ball of a column: the standard ball goes onto the part of the column over the closed
cube. -/
def columnBall (ψ : EuclideanSpace ℝ (Fin 2) → U) (r₀ r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    F × ℝ :=
  boxChart ψ r₀ r (cubeMap (1 / 3) p)

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- After the change of height the box of a column is a column. -/
theorem squashMap_boxChart_eq (hr : 0 < r) (h0 : 0 ≤ r₀ - 4 * r) (h1 : r₀ + 4 * r ≤ 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : |q 2| ≤ 1) :
    squashMap (boxChart ψ r₀ r q) =
      column ((Subtype.val ∘ ψ) ∘ Canon.Skein.planePoint) r₀ r q := by
  obtain ⟨a, b⟩ := abs_le.1 hq
  rw [boxChart_eq ψ r₀ r hq]
  exact Prod.ext rfl (sigmoid_log_div ⟨by nlinarith, by nlinarith⟩)

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The closed column lies over the ball. -/
theorem column_subset_columnBall (hr : 0 < r) (h0 : 0 ≤ r₀ - 4 * r) (h1 : r₀ + 4 * r ≤ 1) :
    column ((Subtype.val ∘ ψ) ∘ Canon.Skein.planePoint) r₀ r '' closedBox ⊆
      squashMap '' (columnBall ψ r₀ r '' standardBall) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, rfl⟩ : q ∈ cubeMap (1 / 3) '' standardBall := by
    rw [cubeMap_image_standardBall (by norm_num)]
    exact fun i => (hq i).trans (by norm_num)
  exact ⟨_, ⟨p, hp, rfl⟩, squashMap_boxChart_eq hr h0 h1 (hq 2)⟩

/-- **The framed points of standing transversals** are the vertically framed points of the
column. -/
theorem crossPoint_columnBall (hr : 0 < r) (h0 : 0 ≤ r₀ - 4 * r) (h1 : r₀ + 4 * r ≤ 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : |q 2| ≤ 1) :
    crossPoint (fun t => squashMap (columnBall ψ r₀ r !₂[q 0, q 1, q 2 + 32 * t])) =
      columnPoint (Subtype.val ∘ ψ) r₀ r (cubeMap (1 / 3) q) := by
  set m := cubeMap (1 / 3) q 2 with hm
  have hms : m = (q 2 - cubeShift (1 / 3) (q 0) (q 1)) / 32 := by
    rw [hm, cubeMap_two_apply, cubeHeight_of_le hq]
  have hm1 : |m| < 1 := by
    obtain ⟨a, b⟩ := abs_le.1 (abs_cubeShift_le (1 / 3) (q 0) (q 1))
    obtain ⟨a', b'⟩ := abs_le.1 hq
    rw [hms, abs_lt]
    constructor <;> linarith
  have c₁ : Continuous fun t : ℝ => (q 2 + 32 * t) * (q 2 + 32 * t) := by fun_prop
  have c₂ : Continuous fun t : ℝ => |m + t| := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (q 2 + 32 * t) * (q 2 + 32 * t) < 2 ∧ |m + t| < 1 := by
    refine (c₁.continuousAt.eventually_lt continuousAt_const ?_).and
      (c₂.continuousAt.eventually_lt continuousAt_const (by simpa using hm1))
    nlinarith [abs_mul_abs_self (q 2), abs_nonneg (q 2)]
  have he : (fun t => squashMap (columnBall ψ r₀ r !₂[q 0, q 1, q 2 + 32 * t])) =ᶠ[𝓝 0]
      fun t => (((ψ (Canon.Skein.planePoint (cubeMap (1 / 3) q)) : U) : F),
        (r₀ + r * m) + r * t) := by
    filter_upwards [hev] with t ⟨ht, ht'⟩
    have h2 : cubeMap (1 / 3) !₂[q 0, q 1, q 2 + 32 * t] 2 = m + t := by
      have hg : cubeGate (q 2 + 32 * t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [cubeMap_two_apply, cubeHeight, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hg, hms]
      ring
    rw [columnBall, squashMap_boxChart_eq hr h0 h1 (h2 ▸ ht'.le)]
    refine Prod.ext (congrArg (fun w => ((ψ w : U) : F)) ?_) ?_
    · ext i
      fin_cases i <;> simp [Canon.Skein.planePoint]
    · show r₀ + r * cubeMap (1 / 3) !₂[q 0, q 1, q 2 + 32 * t] 2 = _
      rw [h2]
      ring
  rw [crossPoint_congr he, crossPoint_vertical]
  rfl

end Ball

/-! ### Transversals of tangles which run along each other -/

section Run

variable [T2Space F] {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ} (h : IsBandSystem thickeningModel c a)
  (h' : IsBandSystem thickeningModel c' a') {K : Set (F × ℝ)} (hK : IsClosed K)
  (hKb : ∀ p ∈ K, p.1 ∉ (𝓡∂ 2).boundary F)
  (hrun : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ K →
    (core c' a' x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt c' a' c a x s)
include h h' hK hKb hrun

/-- Each end is an end of the other tangle, with the same transversal; it has the same state when
the ends with their states agree. -/
theorem exists_same_end (j' : Fin m') (b' : Bool) :
    ∃ j b, (∀ t ∈ Icc (-1 : ℝ) 1, a j (endTime b, t) = a' j' (endTime b', t)) ∧
      ∀ (σ : Fin m → Bool → ℤˣ) (σ' : Fin m' → Bool → ℤˣ), bandEnds a σ = bandEnds a' σ' →
        σ j b = σ' j' b' := by
  obtain ⟨j, b, v, η, -, hη, -, -, hall⟩ := exists_end_affine_of_runsAlongAt h h' hK hKb hrun j' b'
  have e : ∀ t ∈ Icc (-1 : ℝ) 1, a j (endTime b, t) = a' j' (endTime b', t) := fun t ht => by
    have := hall 0 ⟨le_rfl, hη.le⟩ t ht
    rw [mul_zero, sub_zero] at this
    cases b <;> cases b' <;> exact this.symm
  refine ⟨j, b, e, fun σ σ' hσ => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hmem : a' j' (endTime b', 0) ∈ bandEnds a σ (σ' j' b') := by
    rw [hσ]
    cases b'
    exacts [⟨j', 0, h0, .inl ⟨rfl, rfl⟩⟩, ⟨j', 0, h0, .inr ⟨rfl, rfl⟩⟩]
  have key : ∀ j₁ b₁, ∀ s ∈ Icc (-1 : ℝ) 1, a j₁ (endTime b₁, s) = a' j' (endTime b', 0) →
      j₁ = j ∧ b₁ = b := fun j₁ b₁ s hs e₁ => by
    obtain ⟨h1, h2⟩ := h.2.2.2.1 j₁ j _ ⟨endTime_mem_Icc b₁, hs⟩ _ ⟨endTime_mem_Icc b, h0⟩
      (e₁.trans (e 0 h0).symm)
    exact ⟨h1, endTime_injective (congrArg Prod.fst h2)⟩
  obtain ⟨j₁, s, hs, ⟨h1, e₁⟩ | ⟨h1, e₁⟩⟩ := hmem
  · obtain ⟨rfl, rfl⟩ := key j₁ false s hs e₁
    exact h1
  · obtain ⟨rfl, rfl⟩ := key j₁ true s hs e₁
    exact h1

/-- **Outside the compact set the transversals agree**, at the ends as well. -/
theorem exists_transversal_eq {x : Fin n' ⊕ Fin m'} {s : ℝ} (hs : s ∈ coreDom (n := n') (m := m') x)
    (hx : core c' a' x s ∉ K) : ∃ x₁, ∃ s₁ ∈ coreDom (n := n) (m := m) x₁, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a x₁ (s₁, t) = Sum.elim c' a' x (s, t) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  by_cases hb : (core c' a' x s).1 ∈ (𝓡∂ 2).boundary F
  · rcases x with i | j
    · refine absurd ?_ ((thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h'.1.2.2.2.2 i s 0 (by norm_num)))
      exact TangleStack.mem_boundary_prod_real_iff.2 hb
    · obtain ⟨b', rfl⟩ : ∃ b', endTime b' = s := by
        rcases (h'.2.2.2.2.1 j (s, 0) ⟨hs, h0⟩).1 (TangleStack.mem_boundary_prod_real_iff.2 hb) with
          rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      obtain ⟨j₁, b₁, e, -⟩ := exists_same_end h h' hK hKb hrun j b'
      exact ⟨.inr j₁, endTime b₁, endTime_mem_Icc b₁, e⟩
  · obtain ⟨x₁, s₁, hs₁, w, -, hev⟩ := hrun x s hs hx hb
    refine ⟨x₁, s₁, interior_subset hs₁, fun t ht => ?_⟩
    simpa using hev.self_of_nhds t ht

end Run

/-! ### The framed curves -/

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **Tangles which stand in a column** are represented by framed curves which agree outside the
column, ends and states included, and which are vertically framed in it.  The set `Q k` consists of
the middle points of the transversals of the tangle `k` in the ball. -/
theorem exists_represents_standing {ι : Type*} [Finite ι] (k₀ : ι) {U : TopologicalSpace.Opens F}
    {ψ : EuclideanSpace ℝ (Fin 2) → U} {r₀ r : ℝ} (hψ : IsPlaneChartMap (Subtype.val ∘ ψ))
    (hr : 0 < r) (h0 : 0 ≤ r₀ - 4 * r) (h1 : r₀ + 4 * r ≤ 1) (hc : Continuous (columnBall ψ r₀ r))
    {n m : ι → ℕ} {c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ}
    (h : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (c k) (a k))
    (σ : ∀ k, Fin (m k) → Bool → ℤˣ) (hends : ∀ k l, bandEnds (a k) (σ k) = bandEnds (a l) (σ l))
    {Q : ι → Set (EuclideanSpace ℝ (Fin 3))} (hQb : ∀ k, ∀ q ∈ Q k, q ∈ standardBall ∧ |q 2| ≤ 1)
    (hQ : ∀ k, ∀ q ∈ Q k, ∃ x, ∃ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (c k) (a k) x (s, t) = columnBall ψ r₀ r !₂[q 0, q 1, q 2 + t / 4])
    (hstand : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
      core (c k) (a k) x s ∈ columnBall ψ r₀ r '' standardBall → ∃ q ∈ Q k, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim (c k) (a k) x (s, t) = columnBall ψ r₀ r !₂[q 0, q 1, q 2 + t / 4])
    (hrun : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
      core (c k) (a k) x s ∉ columnBall ψ r₀ r '' standardBall →
      (core (c k) (a k) x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt (c k) (a k) (c l) (a l) x s) :
    ∃ (α : ι → Canon.Skein.StatedTangle F) (S : Set (FramedPoint F)) (E : Set ((F × ℝ) × ℤˣ)),
      Disjoint (Bundle.TotalSpace.proj '' S)
        (column ((Subtype.val ∘ ψ) ∘ Canon.Skein.planePoint) r₀ r '' closedBox) ∧
      ∀ k, Represents (α k) (StatedTangle.ofParam (h k) (σ k)) ∧
        (α k).support = S ∪ columnPoint (Subtype.val ∘ ψ) r₀ r '' (cubeMap (1 / 3) '' Q k) ∧
        (α k).statedEnds = E := by
  have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  set K : Set (F × ℝ) := columnBall ψ r₀ r '' standardBall with hKdef
  have hK : IsCompact K := isCompact_standardBall.image hc
  have hKb : ∀ p ∈ K, p.1 ∉ (𝓡∂ 2).boundary F := by
    rintro _ ⟨q, -, rfl⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hψ.isInteriorPoint _)
  obtain ⟨α, R, hR, hRK, hRn, hα⟩ := exists_commonCurves k₀ h hK hKb isClosed_empty
    (fun _ _ _ h => h.elim) (fun k => hrun k k₀) (w := 128) (by norm_num)
  rw [union_empty] at hRK hRn
  -- the framed point of a standing transversal
  have hstd : ∀ {k q} {τ : ℝ → F × ℝ}, q ∈ Q k →
      (∀ t ∈ Icc (-1 : ℝ) 1, τ t = columnBall ψ r₀ r !₂[q 0, q 1, q 2 + t / 4]) →
      R τ = columnPoint (Subtype.val ∘ ψ) r₀ r (cubeMap (1 / 3) q) := by
    intro k q τ hq hτ
    have h2 : (!₂[q 0, q 1, q 2 + 0 / 4] : EuclideanSpace ℝ (Fin 3)) = q := by
      ext i
      fin_cases i <;> simp
    rw [hR τ _ hτ, ← crossPoint_columnBall hr h0 h1 (hQb k q hq).2, hRK]
    · simp only [show ∀ t : ℝ, 128 * t / 4 = 32 * t from fun t => by ring]
    · exact ⟨q, (hQb k q hq).1, by rw [h2]⟩
  refine ⟨fun k => α k (σ k), {z | ∃ x, ∃ s ∈ coreDom (n := n k₀) (m := m k₀) x,
    core (c k₀) (a k₀) x s ∉ K ∧ z = R fun t => Sum.elim (c k₀) (a k₀) x (s, t)},
    {q | ∃ j b, q = (squashMap (a k₀ j (endTime b, 0)), σ k₀ j b)}, disjoint_left.2 ?_,
    fun k => ⟨(hα k (σ k)).1, ?_, ?_⟩⟩
  · rintro _ ⟨_, ⟨x, s, hs, hx, rfl⟩, rfl⟩ hmem
    rw [core_eq_elim] at hx
    exact hRn _ hx (column_subset_columnBall hr h0 h1 hmem)
  · rw [(hα k (σ k)).2.1]
    ext z
    constructor
    · rintro ⟨x, s, hs, rfl⟩
      by_cases hx : core (c k) (a k) x s ∈ K
      · obtain ⟨q, hq, hτ⟩ := hstand k x s hs hx
        exact .inr ⟨_, ⟨q, hq, rfl⟩, (hstd hq hτ).symm⟩
      · obtain ⟨x₁, s₁, hs₁, e⟩ := exists_transversal_eq (h k₀).1 (h k).1 hK.isClosed hKb
          (hrun k k₀) hs hx
        refine .inl ⟨x₁, s₁, hs₁, ?_, (hR _ _ e).symm⟩
        rwa [core_eq_elim, e 0 h0', ← core_eq_elim]
    · rintro (⟨x, s, hs, hx, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
      · obtain ⟨x₁, s₁, hs₁, e⟩ := exists_transversal_eq (h k).1 (h k₀).1 hK.isClosed hKb
          (hrun k₀ k) hs hx
        exact ⟨x₁, s₁, hs₁, (hR _ _ e).symm⟩
      · obtain ⟨x, s, hs, hτ⟩ := hQ k q hq
        exact ⟨x, s, hs, (hstd hq hτ).symm⟩
  · rw [(hα k (σ k)).2.2]
    ext q
    constructor
    · rintro ⟨j, b, rfl⟩
      obtain ⟨j₁, b₁, e, hσ⟩ := exists_same_end (h k₀).1 (h k).1 hK.isClosed hKb (hrun k k₀) j b
      exact ⟨j₁, b₁, by rw [e 0 h0', hσ _ _ (hends k₀ k)]⟩
    · rintro ⟨j, b, rfl⟩
      obtain ⟨j₁, b₁, e, hσ⟩ := exists_same_end (h k).1 (h k₀).1 hK.isClosed hKb (hrun k₀ k) j b
      exact ⟨j₁, b₁, by rw [e 0 h0', hσ _ _ (hends k k₀)]⟩

end Published2.Links.StatedTangle
