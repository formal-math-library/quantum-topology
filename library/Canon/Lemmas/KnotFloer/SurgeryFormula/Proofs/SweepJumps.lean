/-
The labels beside a cut of the second curve of a sweep.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleShearedRegion
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FractionalIdentity

/-!
# The labels beside a cut

In a band along the second curve a short segment across it at a cut meets no other circle, so the
difference of the multiplicities of a disc or a triangle at its ends is the jump at the cut.  By
the identity at the cut a triangle at a corner of residue `r` with the difference `D` of the
multiplicities at the basepoints determines this jump from its first generator and the number
`E = q (D + A v + a) + r` moved by `N` times the windows from that of the residue to the cut.  A
disc moves the jump of a class by its own.

## Main definitions

* `KnotFloer.SurgeryFormula.HasSweepJump`: the jump of a number at a generator.
* `KnotFloer.SurgeryFormula.sweepOffset`: the windows from a residue to the cut.

## Main results

* `KnotFloer.SurgeryFormula.sub_eq_of_hasJump_member`: the ends of the segment.
* `KnotFloer.SurgeryFormula.exists_segment`: short segments.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_jump_triangle`, `exists_jump_disc`: the
  labels.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)
open FloerAnalysis.Weighted (triangleExponent)
open FloerAnalysis.Degeneration (Gen exponent exponentOf_eq)

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- **The jump across a member of a family at a band.**  A segment across the band that meets the
curves only at its middle, on that member, finds the jump there at its ends. -/
theorem sub_eq_of_hasJump_member {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {fam : Fin d → Circle → S} (hfam : IsCurveFamily fam) {j : Fin d}
    {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    (hGc : ∀ y, fam j (Circle.exp y) = G (y, 0)) {O : Set S} (hO : IsClosed O) {f : S → ℤ}
    (hf : ∀ u ∈ (O ∪ circleSet fam)ᶜ, ∀ v ∈ connectedComponentIn (O ∪ circleSet fam)ᶜ u, f v = f u)
    {θ : ℝ} {n : ℤ} (hn : HasJump f (fam j) θ n) (h0 : G (θ, 0) ∉ O) {ρ : ℝ} (hρ : 0 < ρ)
    (hoff : ∀ t ∈ Icc (-ρ) ρ, t ≠ 0 → G (θ, t) ∉ O ∪ circleSet fam) :
    f (G (θ, ρ)) - f (G (θ, -ρ)) = n := by
  have hcl : ∀ k, IsClosed (range (fam k)) := fun k =>
    (isCompact_range (hfam.continuous k)).isClosed
  have hloc : ∀ᶠ y in 𝓝 (fam j (Circle.exp θ)), y ∈ O ∪ circleSet fam → y ∈ range (fam j) := by
    have h1 : fam j (Circle.exp θ) ∉ O ∪ ⋃ k ∈ ({j}ᶜ : Set (Fin d)), range (fam k) := by
      rintro (h | h)
      · exact h0 (hGc θ ▸ h)
      · obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 h
        exact (hfam.disjoint hk).le_bot ⟨hm, mem_range_self _⟩
    filter_upwards [(hO.union ((Set.toFinite _).isClosed_biUnion fun k _ => hcl k)).isOpen_compl
      |>.mem_nhds h1] with y hy hyC
    rcases hyC with h | h
    · exact absurd (Or.inl h) hy
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rcases eq_or_ne k j with rfl | hne
      · exact hk
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨k, hne, hk⟩)) hy
  have hd := hG.contMDiff.mdifferentiableAt (x := (θ, (0 : ℝ))) (by simp)
  have key := Plus.sub_eq_of_hasJump_coords (P := G) (hO.union (isClosed_iUnion_of_finite hcl)) hf
    (hfam.injective j) (hfam.contMDiff j) (hfam.velocity_ne_zero j) hn hloc
    (γ := fun y => (y, (0 : ℝ))) (v := (1, 0))
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) hGc hd
    (bandArea_self hd ▸ hG.bandArea_pos hpos (p := (θ, (0 : ℝ))) (by simp))
    (e := ((0 : ℝ), (1 : ℝ))) (by norm_num) hρ
    (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun t ht hne => by
      rw [show (θ, (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) = (θ, t) by simp]
      exact hoff t ht hne)
  simpa using key

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φ : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {δ : Circle → S}
  {Hb : Fin (t₀ + 1) → ℝ → ℝ} {M : Fin (t₀ + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
  {a : ℕ}

/-- *The jump of the number `E`* at a generator, at the cut after the window `i`: the jump of the
triangles from it of that number at the corners in the window. -/
def HasSweepJump (F : WindingFrame S (t₀ + 1)) (δ : Circle → S)
    (M : Fin (t₀ + 1) → ℝ × ℝ → ℝ) (Hw : ℝ → ℝ) (q : ℕ) (N : ℤ) (x₀ : ℝ) (i : ℤ)
    (x : SymmetricProductSpace S (t₀ + 1)) (E J : ℤ) : Prop :=
  ((E - N * (i + q) + q * N * J : ℤ) : ℝ) * (2 * π) + q * familySum F δ M Hw q N x₀ i x = 0

omit [RiemannSurface S] in
/-- A number has one jump. -/
theorem HasSweepJump.unique (hq : 0 < q) (hN : N ≠ 0) {x₀ : ℝ} {i : ℤ}
    {x : SymmetricProductSpace S (t₀ + 1)} {E J J' : ℤ}
    (h : HasSweepJump F δ M Hw q N x₀ i x E J) (h' : HasSweepJump F δ M Hw q N x₀ i x E J') :
    J = J' := by
  unfold HasSweepJump at h h'
  have e : ((E - N * (i + q) + q * N * J : ℤ) : ℝ) = ((E - N * (i + q) + q * N * J' : ℤ) : ℝ) :=
    mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have := Int.cast_injective e
  exact mul_left_cancel₀ (mul_ne_zero (Int.natCast_ne_zero.2 hq.ne') hN) (by linarith)

omit [RiemannSurface S] in
/-- A jump belongs to one number. -/
theorem HasSweepJump.eq {x₀ : ℝ} {i : ℤ} {x : SymmetricProductSpace S (t₀ + 1)} {E E' J : ℤ}
    (h : HasSweepJump F δ M Hw q N x₀ i x E J) (h' : HasSweepJump F δ M Hw q N x₀ i x E' J) :
    E = E' := by
  unfold HasSweepJump at h h'
  have e : ((E - N * (i + q) + q * N * J : ℤ) : ℝ) = ((E' - N * (i + q) + q * N * J : ℤ) : ℝ) :=
    mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have := Int.cast_injective e
  linarith

/-- The windows from that of the residue `r` on to the cut after the window `i`. -/
def sweepOffset (q : ℕ) (N i r : ℤ) : ℤ :=
  (i - strandWindow q N r) % q

/-- The windows back and forth from a cut add up to `q - 1`. -/
theorem sweepOffset_add (hq : 0 < q) (i r : ℤ) :
    sweepOffset q N i r + (strandWindow q N r - i - 1) % q = q - 1 := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  set k := (strandWindow q N r - i - 1) % (q : ℤ) with hk
  have h0 : 0 ≤ k := Int.emod_nonneg _ hqz.ne'
  have h1 : k < q := Int.emod_lt_of_pos _ hqz
  have e : i - strandWindow q N r =
      (q - 1 - k) + q * (-1 - (strandWindow q N r - i - 1) / q) := by
    rw [hk, Int.emod_def]
    ring
  rw [sweepOffset, e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

/-- The turns of a cut at a strand, by the windows between. -/
theorem mul_cutTurns (h : IsCoprime (q : ℤ) N) (i j : ℤ) :
    (q : ℤ) * cutTurns q N i j =
      N * (i + 1 + (strandWindow q N j - i - 1) % q) - j := by
  rw [cutTurns, Int.emod_def]
  linear_combination -(strandWindow_spec h j)

/-- **Short segments** across the curve at a point off the lower circles and the cores meet the
three families only at their middles. -/
theorem exists_segment {G : ℝ × ℝ → S} (hG : IsBand G) (hGδ : ∀ y, δ (Circle.exp y) = G (y, 0))
    {y : ℝ} (h0 : δ (Circle.exp y) ∉ circleSet F.lower)
    (h1 : δ (Circle.exp y) ∉ circleSet F.core)
    (h2 : ∀ t : ℝ, |t| < 1 → t ≠ 0 → G (y, t) ∉ circleSet (fractionalFamily F δ)) :
    ∃ ρ₀ > 0, ρ₀ < 1 ∧ ∀ t : ℝ, |t| ≤ ρ₀ → t ≠ 0 →
      G (y, t) ∉ circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ) := by
  have hO : IsClosed (circleSet F.lower ∪ circleSet F.core) :=
    (DomainBoundary.isClosed_curves F.isCurveFamily_lower).union
      (DomainBoundary.isClosed_curves F.isCurveFamily_core)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, G (y, t) ∈ (circleSet F.lower ∪ circleSet F.core)ᶜ :=
    ((hG.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).tendsto 0).eventually
      (hO.isOpen_compl.mem_nhds fun h => h.elim (fun h => h0 (by rwa [hGδ])) fun h => h1 (by
        rwa [hGδ]))
  obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min τ 1 / 2, by positivity, by linarith [min_le_right τ 1], fun t ht hne h => ?_⟩
  rcases h with h | h
  · refine hball (y := t) ?_ h
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith [min_le_left τ 1, abs_nonneg t]
  · exact h2 t (by linarith [min_le_right τ 1, abs_nonneg t]) hne h

variable [Nonempty S] (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L δ)
  {G : ℝ × ℝ → S} (hG : IsBand G) (hGδ : ∀ y, δ (Circle.exp y) = G (y, 0))

include D hG hGδ

variable (hmid : IsMiddleCluster F q a ε b L) {x₀ : ℝ}
  (hx₀ : x₀ ∈ Ioo a₀ (a₀ + 2 * π))
  (hM : F.IsBandLifts Hb M) (hHw : IsFractionalLift F a₀ δ₀ q N ε b L δ (M F.μ) R Hw)
  (hpos : IsPositiveAt G 0) {i : ℤ}
  (hcut : δ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower) {ρ : ℝ} (hρ : 0 < ρ)
  (hseg : ∀ t : ℝ, |t| ≤ ρ → t ≠ 0 → G (cutPosition x₀ q i, t) ∉
    circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ))
  {w : Fin 3 → S} (hw₁ : w 1 = G (cutPosition x₀ q i, -ρ))
  (hw₂ : w 2 = G (cutPosition x₀ q i, ρ))

include hM hHw hpos hcut hρ hseg hw₁ hw₂

/-- **The label of a disc of the second family is its jump**, and it moves the jumps of numbers. -/
theorem IsFractionalSystem.exists_jump_disc {x x' : Gen F.lower (fractionalFamily F δ)}
    (ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F δ)) x.1 x'.1)
    (hnn : ∀ r k, IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) (w r) ψ k →
      0 ≤ k) :
    ∃ J : ℤ, (exponent F.lower (fractionalFamily F δ) w ψ 2 : ℤ) -
        exponent F.lower (fractionalFamily F δ) w ψ 1 = J ∧
      ∀ E J', HasSweepJump F δ M Hw q N x₀ i x.1 E (J' + J) ↔
        HasSweepJump F δ M Hw q N x₀ i x'.1 E J' := by
  classical
  have hl := F.isCurveFamily_lower
  have hfam := D.isCurveFamily_family
  obtain ⟨f, hf⟩ := exists_isDomain ψ
  obtain ⟨s, s₁, s', t', -, -, -, -, -, hjb⟩ := exists_boundary_jumps hl hfam hf
  set y := cutPosition x₀ q i
  have hj : HasJump f δ y (crossCount y (s' F.μ) (t' F.μ)) := by
    have := hjb F.μ y fun l h => hcut (mem_iUnion.2 ⟨l, by rwa [fractionalFamily_self] at h⟩)
    rwa [fractionalFamily_self] at this
  set J := crossCount y (s' F.μ) (t' F.μ)
  have hoff : ∀ t ∈ Icc (-ρ) ρ, t ≠ 0 →
      G (y, t) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) :=
    fun t ht hne h => hseg t (abs_le.2 ⟨ht.1, ht.2⟩) hne (h.imp_left Or.inl)
  have hρ' : ∀ {t : ℝ}, t = ρ ∨ t = -ρ → t ∈ Icc (-ρ) ρ ∧ t ≠ 0 := by
    rintro t (rfl | rfl) <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have key : f (G (y, ρ)) - f (G (y, -ρ)) = J :=
    sub_eq_of_hasJump_member hfam (j := F.μ) hG hpos (by simpa [fractionalFamily_self] using hGδ)
      (DomainBoundary.isClosed_curves hl) (fun u hu v hv => hf.eq_of_mem_connectedComponentIn
        hl.isClosed_range hfam.isClosed_range hu hv)
      (by rwa [fractionalFamily_self]) (by rwa [← hGδ]) hρ hoff
  have hexp : ∀ r, w r ∈ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))ᶜ →
      (exponent F.lower (fractionalFamily F δ) w ψ r : ℤ) = f (w r) := fun r hr => by
    have h := hf (w r) hr
    rw [exponent, Degeneration.exponentOf, Finsupp.equivFunOnFinite_symm_apply_apply,
      show Classical.epsilon (IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ)
        (w r) ψ) = f (w r) from (h _).1 (Classical.epsilon_spec ⟨_, (h _).2 rfl⟩)]
    exact Int.toNat_of_nonneg (hnn r _ ((h _).2 rfl))
  refine ⟨J, ?_, fun E J' => ?_⟩
  · rw [hexp 2 (hw₂ ▸ hoff ρ (hρ' (Or.inl rfl)).1 (hρ' (Or.inl rfl)).2),
      hexp 1 (hw₁ ▸ hoff (-ρ) (hρ' (Or.inr rfl)).1 (hρ' (Or.inr rfl)).2), hw₁, hw₂, key]
  -- the change of the sum
  have hsum := disc_label_identity hl hfam hf F.map
    (Ha := fun _ _ => 0) (Hb := familyLifts F M Hw)
    (fun k => ⟨continuous_const, fun s => by rw [F.map_lower, Circle.exp_zero]⟩)
    (isCircleLift_familyLifts hM hHw.isLift) (na := fun _ => 0) (nb := familyDegree F N)
    (by simp) (familyLifts_add_two_pi hM hHw.degree) (fun _ => 0) (fun _ => y) 0 (fun _ => J)
    (fun k hk => absurd rfl hk)
    (fun k hk l => by
      rcases eq_or_ne k F.μ with rfl | hne
      · rw [fractionalFamily_self]
        exact fun h => hcut (mem_iUnion.2 ⟨l, h⟩)
      · exact absurd (if_neg hne) hk)
    (fun k hk => absurd rfl hk)
    (fun k hk => by
      rcases eq_or_ne k F.μ with rfl | hne
      · rwa [fractionalFamily_self]
      · exact absurd (if_neg hne) hk)
  have hzero : ∀ p, pointSum F.lower (fun k => cutLift (fun _ : ℝ => (0 : ℝ)) 0 0) p = 0 := by
    intro p
    simp [pointSum, cutLift]
  rw [hzero, hzero] at hsum
  change (0 : ℝ) - 0 + (familySum F δ M Hw q N x₀ i x.1 - familySum F δ M Hw q N x₀ i x'.1) + _ = 0
    at hsum
  simp only [familyDegree, Pi.zero_apply, mul_zero, zero_mul, ite_mul, Int.cast_ite, Int.cast_zero,
    zero_add, Int.cast_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  unfold HasSweepJump
  push_cast
  constructor <;> intro h
  · linear_combination h - (q : ℝ) * hsum
  · linear_combination h + (q : ℝ) * hsum

include hmid hx₀

/-- **The label of a triangle at a residue is the jump of its number**, moved by `N` times the
windows from that of the residue to the cut. -/
theorem IsFractionalSystem.exists_jump_triangle {x : Gen F.lower (fractionalFamily F δ)}
    {θ : Gen (fractionalFamily F δ) F.core} {r : ℤ} (hr : 0 ≤ r ∧ r < q)
    (hu : torusParam (fractionalFamily F δ) θ.1 F.μ = strandParam a₀ δ₀ q N (q * a + r) 0)
    {v : Gen F.lower F.core}
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F δ))
      (torus (range ∘ F.core)) x.1 θ.1 v.1)
    (hnn : ∀ s k, IsTriangleMultiplicity (w s) ψ k → 0 ≤ k) {iz iw : ℤ}
    (hz : IsTriangleMultiplicity F.zPoint ψ iz) (hw : IsTriangleMultiplicity F.wPoint ψ iw) :
    ∃ J : ℤ, (triangleExponent F.lower (fractionalFamily F δ) F.core w ψ 2 : ℤ) -
        triangleExponent F.lower (fractionalFamily F δ) F.core w ψ 1 = J ∧
      HasSweepJump F δ M Hw q N x₀ i x.1
        (q * (iz - iw + F.coreGrading Hb v.1 + a) + r + N * sweepOffset q N i r) J := by
  classical
  have hl := F.isCurveFamily_lower
  have hfam := D.isCurveFamily_family
  obtain ⟨f, hdom, hmult⟩ := Plus.exists_triangleDomain hl hfam F.isCurveFamily_core ψ
  have hg : HS.IsTriangleMultiplicities F.lower (fractionalFamily F δ) F.core ψ f :=
    fun p h1 h2 h3 => (hmult p (by simpa [circleSet] using h1) (by simpa [circleSet] using h2)
      (by simpa [circleSet] using h3) _).2 rfl
  obtain ⟨J, hJ, h⟩ := D.triangle_sum_identity hmid hx₀ hM hHw θ.2 hr hu v.2 hg hcut
  set y := cutPosition x₀ q i
  have hoff : ∀ t ∈ Icc (-ρ) ρ, t ≠ 0 →
      G (y, t) ∉ circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ) :=
    fun t ht hne => hseg t (abs_le.2 ⟨ht.1, ht.2⟩) hne
  have key : f (G (y, ρ)) - f (G (y, -ρ)) = J :=
    sub_eq_of_hasJump_member hfam (j := F.μ) hG hpos (by simpa [fractionalFamily_self] using hGδ)
      ((DomainBoundary.isClosed_curves hl).union
        (DomainBoundary.isClosed_curves F.isCurveFamily_core))
      (by rw [union_right_comm]; exact Plus.constant_of_isTriangleDomain hdom)
      (by rwa [fractionalFamily_self])
      (fun h => h.elim (fun h => hcut (by rwa [hGδ])) fun h => D.cut_notMem_core hx₀ i (by
        rwa [hGδ])) hρ hoff
  have hexp : ∀ s, w s ∉ circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ) →
      (triangleExponent F.lower (fractionalFamily F δ) F.core w ψ s : ℤ) = f (w s) := fun s hs => by
    have h := hmult (w s) (fun h => hs (Or.inl (Or.inl h))) (fun h => hs (Or.inr h))
      fun h => hs (Or.inl (Or.inr h))
    rw [triangleExponent, Degeneration.exponentOf, Finsupp.equivFunOnFinite_symm_apply_apply,
      show Classical.epsilon (fun k => IsTriangleMultiplicity (w s) ψ k) = f (w s) from
        (h _).1 (Classical.epsilon_spec ⟨_, (h _).2 rfl⟩)]
    exact Int.toNat_of_nonneg (hnn s _ ((h _).2 rfl))
  have hfree : ∀ {x : ℝ}, |x| ≤ 1 / 4 → ∀ j, F.s₀ ≠ L j x := fun hx j =>
    hmid.radius_ne D.strands.pos j hx
  have hval : ∀ {x : ℝ}, |x| ≤ 1 / 4 → x ≠ 0 → ∀ k,
      IsTriangleMultiplicity (F.band F.μ (F.s₀, x)) ψ k → k = f (F.band F.μ (F.s₀, x)) := by
    intro x hx h0 k hk
    have hp := D.point_notMem hx h0 (hfree hx)
    exact (hmult _ (fun h => hp (Or.inl (Or.inl h))) (fun h => hp (Or.inl (Or.inr h)))
      (fun h => hp (Or.inr h)) k).1 hk
  obtain rfl : iz = f F.zPoint := hval (by norm_num) (by norm_num) _ hz
  obtain rfl : iw = f F.wPoint := hval (by norm_num) (by norm_num) _ hw
  refine ⟨J, ?_, ?_⟩
  · rw [hexp 2 (hw₂ ▸ hoff ρ ⟨by linarith, le_rfl⟩ hρ.ne'),
      hexp 1 (hw₁ ▸ hoff (-ρ) ⟨le_rfl, by linarith⟩ (by linarith)), hw₁, hw₂, key]
  rw [show (q : ℤ) * a + r = r + (a : ℤ) * q by ring,
    cutTurns_add_mul D.strands.pos D.strands.coprime] at h
  have e := congrArg (fun z : ℤ => (z : ℝ)) (mul_cutTurns D.strands.coprime i r)
  have e' := congrArg (fun z : ℤ => (z : ℝ)) (sweepOffset_add (N := N) D.strands.pos i r)
  unfold HasSweepJump
  push_cast at h e e' ⊢
  linear_combination (q : ℝ) * h + (2 * π) * e + (N : ℝ) * (2 * π) * e'

end KnotFloer.SurgeryFormula

end
