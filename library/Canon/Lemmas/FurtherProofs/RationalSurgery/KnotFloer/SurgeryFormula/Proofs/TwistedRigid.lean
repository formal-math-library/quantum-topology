/-
No periodic domain of the lower circles, the second family and the cores lies outside a spiral.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.CutTriangleClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedClosure
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLevels

/-!
# No domain outside the triangles

Over a far picture a multi-periodic domain of the quadruple of a twisted system that is constant
on the regions of the lower circles, the second family and the cores and is non-negative outside
the triangles of a cut position vanishes.  It is zero at the far points, so the short paths of
the picture show that it does not jump along the lower circles, and the horizontal segment from
the radius of the longitude to above the slots, which the second curve crosses `q` times in one
direction, that it does not jump along that curve.  So it is zero outside the strips of the
bands.  In the band of a tunnel the translate and the core appear in opposite orders on two
fibres outside the triangle, so they have no coefficient either, and the cores alone do not
separate.

## Main results

* `FloerAnalysis.Isotopy.coeff_eq_zero_of_const`: no coefficient where a domain does not change.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.base_band_ne`: the basepoint misses the middle bands.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isRigidOutside`: no domain outside the triangles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy
  (IsBand CrossesSeparately otherCuts mem_bandStrip exists_cutFamily_of_circles)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy

open _root_.FloerAnalysis.Isotopy

variable {X κ ι : Type*} [TopologicalSpace X] [Fintype κ] [Fintype ι] {F : κ → CutFamily X ι}
  {φ : X → ℤ} {N : κ → ι → ℤ} {L : C(X, ℝ)}

/-- **No coefficient where the domain does not change.**  A cut has coefficient zero when near
one of its points, off the other families, the domain has one value. -/
theorem coeff_eq_zero_of_const (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x)
    {a : κ} {i : ι} {q : X} (hq : q ∈ (F a).curve i) {W : Set X} (hW : IsOpen W) (hqW : q ∈ W)
    (hWo : Disjoint W (otherCuts F a)) {v : ℤ} (hv : ∀ x ∈ W, x ∉ ⋃ a, (F a).union → φ x = v) :
    N a i = 0 := by
  classical
  set n' : κ → ι → ℤ := update N a 0
  refine (coeff_eq_of_multiLocalLift (n := N) (n' := n') hW (φ := φ) (E := L)
    (E' := fun x => v + ∑ l, (F l).combo (n' l) x) L.continuous.continuousOn ?_
    (fun x _ hx => (hL x hx).symm) (fun x hxW hx => by rw [hv x hxW hx]) hq hqW
    (disjoint_left.1 hWo hqW)).trans (by simp [n'])
  refine continuousOn_const.add (continuousOn_finsetSum _ fun l _ x hx =>
    ((F l).continuousAt_combo _ fun j hj => ?_).continuousWithinAt)
  rcases eq_or_ne l a with rfl | hl
  · simp [n']
  · exact absurd (mem_otherCuts.2 ⟨l, hl, (F l).mem_union.2 ⟨j, hj⟩⟩) (disjoint_left.1 hWo hx)

end FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)

include P

omit [TopologicalSpace Y] [ChartedSpace E3 Y] [RiemannSurface S] in
/-- **The basepoint misses the middle of every band.** -/
theorem base_band_ne (j : Fin (t + 1)) (r : ℝ × ℝ) (hr : |r.2| ≤ 1 / 2) : F.band j r ≠ p :=
  fun h => P.strip j r (hr.trans (by norm_num)) (Or.inl (h ▸ P.far.subset P.base_mem))

omit P

include D

omit [RiemannSurface S] in
/-- **The second family in the rectangle about a strand** at the height `-3 / 5`: only the
segment of the strand. -/
theorem second_rectangle {r : Fin q} {s θ : ℝ} (hs : |s - (b + c + ε * (r : ℕ))| < ε)
    (hθ : |θ + 3 / 5| < 1 / 20)
    (h : F.band F.μ (s, θ) ∈ circleSet (fractionalFamily F δ)) :
    s = b + c + ε * (r : ℕ) := by
  obtain ⟨hθ1, hθ2⟩ := abs_lt.1 hθ
  have hθ' : |θ| ≤ 3 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [fractionalFamily_self] at hu
    obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
      D.second.injective hθ').1 ⟨u, hu⟩
    rw [twistLevel, turnLevel_of_le (by linarith), twistDescent_of_le (by linarith), sub_zero]
      at hl
    have hr : slotLevel q ε (r : ℕ) = ε * (r : ℕ) := by
      rw [slotLevel, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast r.2),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)]
      simp
    have hd : |slotLevel q ε l - slotLevel q ε (r : ℕ)| < ε := by
      rw [hr]
      calc |slotLevel q ε l - ε * (r : ℕ)| = |s - (b + c + ε * (r : ℕ))| := by rw [hl]; ring_nf
        _ < ε := hs
    rcases lt_trichotomy l ((r : ℕ) : ℤ) with h' | h' | h'
    · linarith [slotLevel_add_le D.first.strands.pos D.width_pos D.width_le h', (abs_lt.1 hd).1]
    · rw [hl, h', hr]
    · linarith [slotLevel_add_le D.first.strands.pos D.width_pos D.width_le h', (abs_lt.1 hd).2]
  · obtain ⟨v, rfl⟩ := Circle.exp_surjective u
    rw [fractionalFamily_exp δ hj] at hu
    exact absurd (F.band_disjoint j F.μ _ _ ((translateHeight_spec.2.2 v).trans_lt (by norm_num))
      (hθ'.trans_lt (by norm_num)) hu) hj

omit [RiemannSurface S] in
/-- A point of a strand at the height `-3 / 5` is on none of the other families. -/
theorem strand_notMem (r : Fin q) {i : Fin 4} (hi : i ≠ 2) :
    F.band F.μ (b + c + ε * (r : ℕ), -(3 / 5)) ∉ circleSet (families F φ γ δ i) := by
  have hε := D.width_pos
  have hr0 : 0 ≤ ε * (r : ℕ) := mul_nonneg hε.le (Nat.cast_nonneg _)
  have hr1 : ε * (r : ℕ) < ε * q := mul_lt_mul_of_pos_left (by exact_mod_cast r.2) hε
  have hθ1 : |(-(3 / 5) : ℝ)| < 1 := by norm_num
  intro h
  fin_cases i
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    have := D.first.gap.level j _ (((F.isRadial F.μ).mem_iff j (_, _) hθ1).1 hj) 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (by linarith [D.radius_lt])] at this
    linarith [D.lt_gap, D.neg]
  · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    change shiftedFamily F φ γ j u = _ at hu
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [shiftedFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
        D.first.injective (show |(-(3 / 5) : ℝ)| ≤ 3 / 4 by norm_num)).1 ⟨u, hu⟩
      rw [turnLevel_of_le (by norm_num)] at hl
      obtain ⟨r', hr'⟩ := D.residue_of_slot (d := 0) ⟨D.neg.le, le_rfl⟩
        (x := b + c + ε * (r : ℕ)) (j := l) (by linarith) (by linarith [D.radius_lt])
        (by linarith [D.lt_half, D.neg])
      have hlt : |((r : ℕ) : ℝ) - (r' : ℕ)| < 1 := by
        refine lt_of_mul_lt_mul_left ?_ hε.le
        rw [mul_one, ← abs_of_pos hε, ← abs_mul, abs_of_pos hε,
          show ε * (((r : ℕ) : ℝ) - (r' : ℕ)) = -c by linarith, abs_of_pos (neg_pos.2 D.neg)]
        exact D.neg_lt
      have : |((r : ℕ) : ℤ) - (r' : ℕ)| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at this
      have : (r : ℕ) = (r' : ℕ) := by omega
      rw [this] at hr'
      linarith [D.neg]
    · obtain ⟨v, rfl⟩ := Circle.exp_surjective u
      rw [shiftedFamily_exp φ γ hj] at hu
      exact hj (F.band_disjoint j F.μ _ _ (((shiftHeight_spec φ).2.2 v).trans_lt (by norm_num))
        hθ1 hu)
  · exact hi rfl
  · exact F.band_notMem_core (p := (_, _)) hθ1 (by norm_num) h

variable [Nonempty S]

omit [Nonempty S] in
/-- The cuts of the four families meet pairwise in crossings. -/
theorem crossesSeparately {C' : Fin 4 → Isotopy.CutFamily S (Fin (t + 1))}
    (hC : ∀ i j, (C' i).curve j = range (families F φ γ δ i j))
    (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) : CrossesSeparately C' := by
  have : Nonempty S := ⟨p⟩
  have hu : ∀ i, (C' i).union = circleSet (families F φ γ δ i) := fun i => iUnion_congr (hC i)
  have hother : ∀ i, otherCuts C' i = ⋃ l ∈ {l | l ≠ i}, circleSet (families F φ γ δ l) :=
    fun i => by simp only [otherCuts, hu]
  intro i i' hne x hx
  rw [hu, hu] at hx
  refine ⟨?_, fun l hl hl' hxl => ?_⟩
  · rw [hu, hother]
    exact (D.quadruple p hp).exists_isCrossingChart i ⟨hx.1, mem_iUnion₂.2 ⟨i', hne.symm, hx.2⟩⟩
  · rw [hu] at hxl
    obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hx.1
    obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hx.2
    obtain ⟨c₃, h₃⟩ := mem_iUnion.1 hxl
    exact ((D.quadruple p hp).no_triple_point i i' l hne hl'.symm hl.symm c₁ c₂ c₃).le
      ⟨⟨h₁, h₂⟩, h₃⟩

omit [RiemannSurface S] [Nonempty S] in
/-- The second curve at the angle of a strand at the height `-3 / 5`. -/
theorem second_strand (r : Fin q) {s θ : ℝ} (hθ : θ ∈ Icc (-(3 / 4)) (-(1 / 2)))
    (hs : s = b + c + ε * (r : ℕ)) : F.band F.μ (s, θ) ∈ range δ := by
  refine (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame D.second.injective
    (abs_le.2 ⟨hθ.1, hθ.2.trans (by norm_num)⟩)).2 ⟨(r : ℕ), ?_⟩
  rw [hs, twistLevel, turnLevel_of_le (by linarith [hθ.2]),
    twistDescent_of_le (by linarith [hθ.2]), slotLevel,
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast r.2),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)]
  simp

omit [Nonempty S] in
/-- About a strand at the height `-3 / 5` a rectangle misses the other families and meets the
second one in the strand only. -/
theorem exists_rectangle (r : Fin q) : ∃ ρ > 0, ρ ≤ 1 / 20 ∧ ∀ x : ℝ × ℝ,
    |x.1 - (b + c + ε * (r : ℕ))| < ρ → |x.2 + 3 / 5| < ρ →
    (∀ i, i ≠ 2 → F.band F.μ x ∉ circleSet (families F φ γ δ i)) ∧
      (x.1 ≠ b + c + ε * (r : ℕ) → ∀ i, F.band F.μ x ∉ circleSet (families F φ γ δ i)) := by
  have hcont : Continuous (F.band F.μ) := (F.isBand F.μ).contMDiff.continuous
  have hev : ∀ᶠ x in 𝓝 (b + c + ε * (r : ℕ), (-(3 / 5) : ℝ)), ∀ i, i ≠ 2 →
      F.band F.μ x ∉ circleSet (families F φ γ δ i) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = 2
    · exact Eventually.of_forall fun x h => absurd hi h
    · filter_upwards [hcont.continuousAt.preimage_mem_nhds
        ((isClosed_familySet D.isCurveFamily i).isOpen_compl.mem_nhds (D.strand_notMem r hi))]
        with x hx _
      exact hx
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨min d (min ε (1 / 20)), lt_min hd (lt_min D.width_pos (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), fun x h1 h2 => ?_⟩
  have hx : x ∈ Metric.ball (b + c + ε * (r : ℕ), (-(3 / 5) : ℝ)) d := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_neg_eq_add, max_lt_iff]
    exact ⟨h1.trans_le (min_le_left _ _), h2.trans_le (min_le_left _ _)⟩
  refine ⟨hball hx, fun hne i hi => ?_⟩
  rcases eq_or_ne i 2 with rfl | hi2
  · exact hne (D.second_rectangle (h1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hi)
  · exact hball hx i hi2 hi

variable {f : S → ℤ}
  (hconst : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
    ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u)

include hconst in
/-- **One jump along the second curve** on the strands at the height `-3 / 5`. -/
theorem exists_jump_second (hp : ∀ i, p ∉ circleSet (families F φ γ δ i))
    (hf : (D.quadruple p hp).IsMultiPeriodicDomain f) :
    ∃ J : ℤ, ∀ r : Fin q, ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (b + c + ε * (r : ℕ) + τ, -(3 / 5))) -
      f (F.band F.μ (b + c + ε * (r : ℕ) - τ, -(3 / 5))) = J := by
  have hOcl : IsClosed (⋃ i ∈ {i : Fin 4 | i ≠ 2}, circleSet (families F φ γ δ i)) :=
    (Set.toFinite _).isClosed_biUnion fun i _ => isClosed_familySet D.isCurveFamily i
  have hδ : families F φ γ δ 2 F.μ = δ := fractionalFamily_self δ
  obtain ⟨J, hJ⟩ := exists_hasJump_of_isSplit (D.isCurveFamily 2) hOcl
    (by
      rw [inter_iUnion₂]
      exact (Set.toFinite _).biUnion fun i hi => (D.quadruple p hp).finite_inter (Ne.symm hi))
    (hf.isSplit 2) F.μ
  rw [hδ] at hJ
  refine ⟨J, fun r => ?_⟩
  have hs : twistLevel q n m a ε (b + c) (r : ℕ) (-(3 / 5)) = b + c + ε * (r : ℕ) := by
    rw [twistLevel, turnLevel_of_le (by norm_num), twistDescent_of_le (by norm_num), slotLevel,
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast r.2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)]
    simp
  have hpt : δ (strandParam a₀ δ₀ q (n + q * m) (r : ℕ) (-(3 / 5))) =
      F.band F.μ (b + c + ε * (r : ℕ), -(3 / 5)) := by
    rw [D.second.apply_strandParam _ (by norm_num), hs]
  have hjump : HasJump f δ
      ((a₀ + strandWindow q (n + q * m) (r : ℕ) * (2 * π) - δ₀ * -(3 / 5)) / q) J := by
    refine hJ _ fun hm => ?_
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 hm
    rw [show δ (Circle.exp _) = _ from hpt] at hm
    exact D.strand_notMem r hi hm
  obtain ⟨ρ, hρ, hρ20, hρU⟩ := D.exists_rectangle r
  have key := D.second.eventually_sub_eq (fam := fractionalFamily F δ) (D.isCurveFamily 2)
    (fractionalFamily_self δ) (isClosed_iUnion_of_finite fun i =>
      isClosed_familySet D.isCurveFamily i) hconst (j := (r : ℕ)) (θ := -(3 / 5))
    (by norm_num) hjump ?_
  · simpa [hs] using key
  · rw [hs]
    filter_upwards [(hOcl.isOpen_compl.mem_nhds (fun hm => by
        obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 hm
        exact D.strand_notMem r hi hm)),
      ((Set.toFinite {i | i ≠ F.μ}).isClosed_biUnion fun i _ =>
        (isCompact_range ((D.isCurveFamily 2).continuous i)).isClosed).isOpen_compl.mem_nhds
        (fun hm => by
          obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 hm
          exact disjoint_left.1 ((D.isCurveFamily 2).disjoint hi) hm
            ⟨_, (congrFun hδ _).trans hpt⟩)] with y hy hy' hyU
    obtain ⟨i, hyi⟩ := mem_iUnion.1 hyU
    rcases eq_or_ne i 2 with rfl | hi
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hyi
      rcases eq_or_ne j F.μ with rfl | hjμ
      · rwa [hδ] at hj
      · exact absurd (mem_iUnion₂.2 ⟨j, hjμ, hj⟩) hy'
    · exact absurd (mem_biUnion hi hyi) hy

variable {C' : Fin 4 → Isotopy.CutFamily S (Fin (t + 1))} {N : Fin 4 → Fin (t + 1) → ℤ}
  {Λ : C(S, ℝ)} (hC : ∀ i j, (C' i).curve j = range (families F φ γ δ i j))
  (hΛ : ∀ x ∉ ⋃ a, (C' a).union, Λ x = f x + ∑ a, (C' a).combo (N a) x)
  (hQ : ∀ u ∈ Q, f u = 0) (hN0 : ∀ j, N 0 j = 0) (hN1 : ∀ j, N 1 j = 0)

include P G hconst hC hΛ hQ hN0 hN1

omit [Nonempty S] in
/-- **No jump along the second curve**: the horizontal segment from the radius of the longitude
to above the slots crosses it `q` times in one direction. -/
theorem jump_second_eq_zero {J : ℤ}
    (hJ : ∀ r : Fin q, ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (b + c + ε * (r : ℕ) + τ, -(3 / 5))) -
      f (F.band F.μ (b + c + ε * (r : ℕ) - τ, -(3 / 5))) = J) : J = 0 := by
  have hall : (⋃ i, (C' i).union) = ⋃ i, circleSet (families F φ γ δ i) :=
    iUnion_congr fun i => iUnion_congr (hC i)
  have hcont : Continuous (F.band F.μ) := (F.isBand F.μ).contMDiff.continuous
  obtain ⟨g, hg, hgf⟩ := exists_continuousOn_lift hΛ
    (C := circleSet (fractionalFamily F δ) ∪ circleSet F.core) fun i j hN => by
      rw [hC]
      have hsub := subset_iUnion (fun j => range (families F φ γ δ i j)) j
      fin_cases i
      exacts [absurd (hN0 j) hN, absurd (hN1 j) hN, hsub.trans subset_union_left,
        hsub.trans subset_union_right]
  have hOc : IsClosed (circleSet (fractionalFamily F δ) ∪ circleSet F.core) :=
    (isClosed_familySet D.isCurveFamily 2).union (isClosed_familySet D.isCurveFamily 3)
  rw [hall] at hgf
  set U := ⋃ i, circleSet (families F φ γ δ i) with hU
  have hgU : ∀ u ∈ Uᶜ, ∀ v ∈ connectedComponentIn Uᶜ u, g v = g u := fun u hu v hv => by
    rw [hgf u hu, hgf v (connectedComponentIn_subset _ _ hv)]
    exact hconst u hu v hv
  have hπ := Real.pi_pos
  have hη := G.pos
  set top := (b + ε * q + min (F.s₀ + η) (F.s₀ + π)) / 2 with htop
  have ht1 : b + ε * q < top ∧ top < F.s₀ + η ∧ top < F.s₀ + π := by
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [min_le_left (F.s₀ + η) (F.s₀ + π), min_le_right (F.s₀ + η) (F.s₀ + π),
        lt_min D.lt_gap D.lt_half, htop]
  have hoffh : ∀ x, F.s₀ ≤ x → x < F.s₀ + η → x < F.s₀ + π → (∀ r : Fin q,
      x ≠ b + ε * (r : ℕ) ∧ x ≠ b + c + ε * (r : ℕ)) → F.band F.μ (x, -(3 / 5)) ∈ Uᶜ :=
    fun x h1 h2 h3 h hm => by
      obtain ⟨r, hr | hr⟩ := D.horizontal_cases h1 h2 h3 hm
      exacts [(h r).1 hr, (h r).2 hr]
  have hr' : ∀ r : Fin q, 0 ≤ ε * (r : ℕ) ∧ ε * (r : ℕ) < ε * q := fun r =>
    ⟨mul_nonneg D.width_pos.le (Nat.cast_nonneg _),
      mul_lt_mul_of_pos_left (by exact_mod_cast r.2) D.width_pos⟩
  have hqε : 0 < ε * q := mul_pos D.width_pos (Nat.cast_pos.2 D.first.strands.pos)
  have hθ : (-(3 / 5) : ℝ) ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)) := ⟨by norm_num, by norm_num⟩
  have hend : g (F.band F.μ (top, -(3 / 5))) = 0 ∧ g (F.band F.μ (F.s₀, -(3 / 5))) = 0 := by
    refine ⟨?_, ?_⟩
    · rw [hgf _ (hoffh top (by linarith [D.radius_lt, D.neg]) ht1.2.1 ht1.2.2 fun r =>
        ⟨by linarith [(hr' r).2], by linarith [(hr' r).2, D.neg]⟩)]
      exact D.band_top_eq_zero P G hconst hQ (Or.inl hθ) ht1.1 ht1.2.1 ht1.2.2
    · rw [hgf _ (hoffh F.s₀ le_rfl (by linarith) (by linarith) fun r =>
        ⟨by linarith [(hr' r).1, D.radius_lt, D.neg], by linarith [(hr' r).1, D.radius_lt]⟩)]
      exact D.band_radius_eq_zero P G hconst hQ (Or.inl hθ)
  have hsum := D.horizontal_sum (f := g) hgU ht1.1.le ht1.2.1 ht1.2.2 (Jγ := fun _ => 0)
    (Jδ := fun _ => J) (fun r => ?_) fun r => ?_
  · rw [hend.1, hend.2, Finset.sum_const_zero, zero_add, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.1 hsum.symm).resolve_left (by exact_mod_cast D.first.strands.pos.ne')
  · have hmem : F.band F.μ (b + ε * (r : ℕ), -(3 / 5)) ∈
        (circleSet (fractionalFamily F δ) ∪ circleSet F.core)ᶜ := by
      rintro (hm | hm)
      · obtain ⟨r', hr''⟩ : ∃ r' : Fin q, b + ε * (r : ℕ) = b + c + ε * (r' : ℕ) := by
          obtain ⟨j, u, hu'⟩ := mem_iUnion.1 hm
          rcases eq_or_ne j F.μ with rfl | hj
          · rw [fractionalFamily_self] at hu'
            obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
              D.second.injective (show |(-(3 / 5) : ℝ)| ≤ 3 / 4 by norm_num)).1 ⟨u, hu'⟩
            rw [twistLevel, turnLevel_of_le (by norm_num), twistDescent_of_le (by norm_num),
              sub_zero] at hl
            exact D.residue_of_slot (d := c) ⟨le_rfl, D.neg.le⟩ hl
              (by linarith [(hr' r).1, D.radius_lt, D.neg]) (by linarith [(hr' r).2, D.lt_half])
          · obtain ⟨v, rfl⟩ := Circle.exp_surjective u
            rw [fractionalFamily_exp δ hj] at hu'
            exact absurd (F.band_disjoint j F.μ _ _
              ((translateHeight_spec.2.2 v).trans_lt (by norm_num)) (by norm_num) hu') hj
        refine D.strand_notMem r' (i := 1) (by decide) (hr'' ▸ mem_iUnion.2 ⟨F.μ, ?_⟩)
        rw [show families F φ γ δ 1 F.μ = γ from shiftedFamily_self φ γ]
        refine (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
          D.first.injective (show |(-(3 / 5) : ℝ)| ≤ 3 / 4 by norm_num)).2 ⟨(r : ℕ), ?_⟩
        rw [turnLevel_of_le (by norm_num), slotLevel,
          Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast r.2),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)]
        simp
      · exact F.band_notMem_core (p := (_, _)) (by norm_num) (by norm_num) hm
    have hev := eventually_eq_of_continuousOn hOc.isOpen_compl hg hmem
    have hlim : ∀ s : ℝ, Tendsto (fun τ => F.band F.μ (b + ε * (r : ℕ) + s * τ, -(3 / 5)))
        (𝓝[>] 0) (𝓝 (F.band F.μ (b + ε * (r : ℕ), -(3 / 5)))) := fun s =>
      ((hcont.comp (by fun_prop)).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [(hlim 1).eventually hev, (hlim (-1)).eventually hev] with τ h1 h2
    rw [one_mul] at h1
    rw [neg_one_mul, ← sub_eq_add_neg] at h2
    rw [h1, h2, sub_self]
  · obtain ⟨ρ, hρ, -, hρU⟩ := D.exists_rectangle r
    filter_upwards [hJ r, Ioo_mem_nhdsGT hρ] with τ hτ hτ'
    have hoff : ∀ s : ℝ, |s - (b + c + ε * (r : ℕ))| = τ → F.band F.μ (s, -(3 / 5)) ∈ Uᶜ :=
      fun s hs hm => (mem_iUnion.1 hm).elim fun i hi =>
        (hρU (s, -(3 / 5)) (hs ▸ hτ'.2) (by simpa using hρ)).2
          (fun e => hτ'.1.ne' (by simp_all)) i hi
    rw [hgf _ (hoff _ (by simp [abs_of_pos hτ'.1])),
      hgf _ (hoff _ (by simp [abs_of_pos hτ'.1])), hτ]

omit [Nonempty S] in
/-- **No coefficient on the second curve.** -/
theorem coeff_second_eq_zero {J : ℤ} (hJ : ∀ r : Fin q, ∀ᶠ τ in 𝓝[>] 0,
      f (F.band F.μ (b + c + ε * (r : ℕ) + τ, -(3 / 5))) -
      f (F.band F.μ (b + c + ε * (r : ℕ) - τ, -(3 / 5))) = J) : N 2 F.μ = 0 := by
  obtain rfl := D.jump_second_eq_zero P G hconst hC hΛ hQ hN0 hN1 hJ
  have hu : ∀ i, (C' i).union = circleSet (families F φ γ δ i) := fun i => iUnion_congr (hC i)
  have hcont : Continuous (F.band F.μ) := (F.isBand F.μ).contMDiff.continuous
  set r : Fin q := ⟨0, D.first.strands.pos⟩
  set x₁ := b + c + ε * (r : ℕ) with hx₁
  obtain ⟨ρ, hρ, hρ20, hρU⟩ := D.exists_rectangle r
  obtain ⟨θs, hθs⟩ : ∃ θs : ℝ, θs = -(3 / 5) := ⟨_, rfl⟩
  rw [← hθs] at hJ
  set W₀ : Set (ℝ × ℝ) := Ioo (x₁ - ρ) (x₁ + ρ) ×ˢ Ioo (θs - ρ) (θs + ρ)
  have hW₀ : ∀ x ∈ W₀, |x.1 - x₁| < ρ ∧ |x.2 + 3 / 5| < ρ := fun x hx =>
    ⟨abs_lt.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      abs_lt.2 ⟨by linarith [hx.2.1, hθs], by linarith [hx.2.2, hθs]⟩⟩
  have hc₀ : (x₁, θs) ∈ W₀ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨τ, hτ, hτ'⟩ := ((hJ r).and (Ioo_mem_nhdsGT hρ)).exists
  have half : ∀ (A : Set ℝ), Convex ℝ A → A ⊆ Ioo (x₁ - ρ) (x₁ + ρ) →
      (∀ s ∈ A, s ≠ x₁) → ∀ s ∈ A, ∀ x ∈ W₀, x.1 ∈ A →
      f (F.band F.μ x) = f (F.band F.μ (s, θs)) := by
    intro A hA hAsub hAne s hs x hx hxA
    refine Plus.eq_of_isPreconnected hconst
      (((hA.prod (convex_Ioo (θs - ρ) (θs + ρ))).isPreconnected).image _ hcont.continuousOn) ?_
      ⟨x, ⟨hxA, hx.2⟩, rfl⟩ ⟨(s, _), ⟨hs, hc₀.2⟩, rfl⟩
    rintro _ ⟨y, hy, rfl⟩ hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    have hy' := hW₀ y ⟨hAsub hy.1, hy.2⟩
    exact (hρU y hy'.1 hy'.2).2 (hAne _ hy.1) i hi
  have hl := half (Ioo (x₁ - ρ) x₁) (convex_Ioo _ _) (Ioo_subset_Ioo le_rfl (by linarith))
    (fun s hs => hs.2.ne) (x₁ - τ) ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
  have hh := half (Ioo x₁ (x₁ + ρ)) (convex_Ioo _ _) (Ioo_subset_Ioo (by linarith) le_rfl)
    (fun s hs => hs.1.ne') (x₁ + τ) ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
  rw [sub_eq_zero] at hτ
  refine Isotopy.coeff_eq_zero_of_const hΛ (a := 2) (i := F.μ) (q := F.band F.μ (x₁, θs))
    ?_ (W := F.band F.μ '' W₀) ?_ ⟨_, hc₀, rfl⟩ ?_ (v := f (F.band F.μ (x₁ + τ, θs))) ?_
  · rw [hC, show families F φ γ δ 2 F.μ = δ from fractionalFamily_self δ]
    exact D.second_strand r ⟨by norm_num [hθs], by norm_num [hθs]⟩ rfl
  · exact (Isotopy.isBandSystem F.isBand F.band_disjoint).isOpen_image F.μ W₀
      (isOpen_Ioo.prod isOpen_Ioo) fun x hx => mem_bandStrip.2 (abs_lt.2
        ⟨by linarith [hx.2.1, hθs], by linarith [hx.2.2, hθs]⟩)
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hm
    obtain ⟨i, hi, hm⟩ := Isotopy.mem_otherCuts.1 hm
    rw [hu] at hm
    exact (hρU x (hW₀ x hx).1 (hW₀ x hx).2).1 i hi hm
  · rintro _ ⟨x, hx, rfl⟩ hxo
    have hne : x.1 ≠ x₁ := fun e => hxo (mem_iUnion.2 ⟨2, by
      rw [hu]
      refine mem_iUnion.2 ⟨F.μ, ?_⟩
      rw [show families F φ γ δ 2 F.μ = δ from fractionalFamily_self δ]
      exact D.second_strand r (s := x.1) (θ := x.2)
        ⟨by linarith [hx.2.1, hθs], by linarith [hx.2.2, hθs]⟩ e⟩)
    rcases hne.lt_or_gt with h | h
    · exact (hl x hx ⟨hx.1.1, h⟩).trans hτ.symm
    · exact hh x hx ⟨h, hx.1.2⟩

variable (hN2 : N 2 F.μ = 0)

include hN2

omit [RiemannSurface S] [Nonempty S] hconst in
/-- **Zero outside the strips of the bands.** -/
theorem eq_zero_off_strips {x : S} (hx : x ∉ ⋃ i, F.band i '' {x | |x.2| < 3 / 10})
    (hxo : x ∉ ⋃ a, (C' a).union) : f x = 0 := by
  have : T2Space S := F.isOfType.t2Space
  have hall : (⋃ i, (C' i).union) = ⋃ i, circleSet (families F φ γ δ i) :=
    iUnion_congr fun i => iUnion_congr (hC i)
  set B₀ : Set S := (⋃ i, F.band i '' {x | |x.2| < 3 / 10})ᶜ with hB₀
  have hB₀c : IsPreconnected B₀ := by
    have h := isPreconnected_diff_strips F.isBand F.band_disjoint (D := ∅)
      (fun _ _ _ => notMem_empty _) (a := 3 / 10) (by norm_num) (by norm_num) ?_
    · simpa [hB₀] using h
    · have e : circleSet F.core = ⋃ i, range fun s => F.band i (s, 0) := by
        refine iUnion_congr fun i => ?_
        rw [← Circle.exp_surjective.range_comp (F.core i)]
        exact congrArg range (funext fun s => F.core_exp i s)
      have := F.core_isPreconnected
      rw [show (circleSet fun j => graphCircle (F.band j) 0) = circleSet F.core from rfl, e] at this
      simpa [← compl_iUnion] using this
  obtain ⟨g, hg, hgf⟩ := exists_continuousOn_lift hΛ
    (C := ⋃ i, F.band i '' {x | |x.2| < 3 / 10}) fun i j hN => by
      rw [hC]
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, rfl⟩ := Circle.exp_surjective u
      refine mem_iUnion.2 ⟨j, ?_⟩
      fin_cases i
      · exact absurd (hN0 j) hN
      · exact absurd (hN1 j) hN
      · have hj : j ≠ F.μ := fun e => hN (by subst e; exact hN2)
        exact ⟨(v, translateHeight v), (translateHeight_spec.2.2 v).trans_lt (by norm_num),
          (fractionalFamily_exp δ hj v).symm⟩
      · exact ⟨(v, 0), by norm_num, (F.core_exp j v).symm⟩
  have hpB : p ∈ B₀ := fun hm => by
    obtain ⟨i, y, hy, he⟩ := mem_iUnion.1 hm
    exact base_band_ne P i y (le_trans (le_of_lt hy) (by norm_num)) he
  have hpU : p ∉ ⋃ i, (C' i).union := fun hm => by
    rw [hall] at hm
    exact (mem_iUnion.1 hm).elim fun i hi => D.base_notMem P G i hi
  rw [← hgf x hxo, hB₀c.constant hg hx hpB, hgf p hpU, hQ p P.base_mem]

variable {ρ : Fin (t + 1) → Circle} {Cv : ℝ → ℝ} {x₀ θ₀ : ℝ}
  (hP : F.IsCutPosition (fractionalFamily F δ) ρ Cv x₀ θ₀)

include hP

omit hconst in
/-- **No coefficient in the band of a tunnel.** -/
theorem coeff_tunnel_eq_zero {hp : ∀ i, p ∉ circleSet (families F φ γ δ i)}
    (hnn : ∀ u ∈ WindingFrame.cutOutside (M := D.quadruple p hp) F ρ Cv x₀ θ₀,
      u ∉ (⋃ a, (C' a).union : Set S) → 0 ≤ f u)
    {j : Fin (t + 1)} (hj : j ≠ F.μ) : N 2 j = 0 ∧ N 3 j = 0 := by
  have : T2Space S := F.isOfType.t2Space
  have hG' : IsBandSystem fun i (x : ℝ × ℝ) => F.band i (x.1, 1 / 2 * x.2) :=
    Isotopy.isBandSystem (fun i => isBand_scale (F.isBand i) (by norm_num) (by norm_num))
      fun i j x y hx hy h => F.band_disjoint i j _ _
        (abs_mul_lt (by norm_num) (by norm_num) hx) (abs_mul_lt (by norm_num) (by norm_num) hy) h
  obtain ⟨hℓ, hℓπ⟩ := hP.level_mem_of_ne hj
  set ℓ := F.cutLevel ρ x₀ j with hℓdef
  have hπ := Real.pi_pos
  obtain ⟨θ₁, θ₂, hθ₁, hθ₂, hn₁, hn₂, hsh⟩ : ∃ θ₁ θ₂, θ₁ ∈ Ioo 0 π ∧ θ₂ ∈ Ioo π (2 * π) ∧
      θ₁ ∉ uIcc ℓ π ∧ θ₂ ∉ uIcc ℓ π ∧ θ₂ = θ₁ + π := by
    rcases hℓπ.lt_or_gt with h | h
    · refine ⟨ℓ / 2, ℓ / 2 + π, ⟨by linarith [hℓ.1], by linarith⟩,
        ⟨by linarith [hℓ.1], by linarith⟩, ?_, ?_, rfl⟩ <;>
        rw [uIcc_of_le h.le] <;> rintro ⟨h1, h2⟩ <;> linarith [hℓ.1]
    · refine ⟨ℓ / 2, ℓ / 2 + π, ⟨by linarith [hℓ.1], by linarith [hℓ.2]⟩,
        ⟨by linarith [hℓ.1], by linarith [hℓ.2]⟩, ?_, ?_, rfl⟩ <;>
        rw [uIcc_of_ge h.le] <;> rintro ⟨h1, h2⟩ <;> linarith [hℓ.1, hℓ.2]
  have hhalf : translateHeight θ₂ = -translateHeight θ₁ := by
    rw [hsh, translateHeight, translateHeight, Real.sin_add_pi]
    ring
  have hne₁ : translateHeight θ₁ ≠ 0 :=
    div_ne_zero (Real.sin_pos_of_pos_of_lt_pi hθ₁.1 hθ₁.2).ne' (by norm_num)
  let fc : Fin 2 → ℝ → ℝ := ![fun s => 2 * translateHeight s, fun _ => 0]
  have hfb : ∀ k s, fc k s ∈ Ioo (-1 : ℝ) 1 := fun k s => by
    have h := translateHeight_spec.2.2 s
    rw [abs_le] at h
    fin_cases k
    · exact ⟨by simp only [fc]; norm_num; linarith, by simp only [fc]; norm_num; linarith⟩
    · exact ⟨by simp [fc], by simp [fc]⟩
  have hcl : IsClosed (⋃ i, F.band i '' {x : ℝ × ℝ | |x.2| ≤ 3 / 10}) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    have e : F.band i '' {x : ℝ × ℝ | |x.2| ≤ 3 / 10} =
        F.band i '' (Icc 0 (2 * π) ×ˢ Icc (-(3 / 10)) (3 / 10)) := by
      refine Subset.antisymm ?_ (image_mono fun x hx => abs_le.2 hx.2)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, ey⟩ := Periodic.exists_mem_Ico₀ (f := fun s => F.band i (s, x.2))
        (fun s => (F.isBand i).periodic s x.2) Real.two_pi_pos x.1
      exact ⟨(y, x.2), ⟨Ico_subset_Icc_self hy, abs_le.1 hx⟩, ey.symm⟩
    rw [e]
    exact ((isCompact_Icc.prod isCompact_Icc).image (F.isBand i).contMDiff.continuous).isClosed
  have hnear : ∀ e : ℝ, |e| = 9 / 10 → ∀ᶠ x in 𝓝 (F.band j (0, 1 / 2 * e)),
      x ∉ ⋃ i, (C' i).union → f x = 0 := by
    intro e he
    have he' : |1 / 2 * e| = 9 / 20 := by rw [abs_mul, he]; norm_num
    have hn : F.band j (0, 1 / 2 * e) ∈ (⋃ i, F.band i '' {x : ℝ × ℝ | |x.2| ≤ 3 / 10})ᶜ :=
      fun hm => by
        obtain ⟨i, x, hx, hxe⟩ := mem_iUnion.1 hm
        have hx1 : |x.2| < 1 := lt_of_le_of_lt hx (by norm_num)
        have hy1 : |1 / 2 * e| < 1 := by rw [he']; norm_num
        obtain rfl := F.band_disjoint i j x _ hx1 hy1 hxe
        have h2 : x.2 = 1 / 2 * e := ((F.isBand i).injective x (0, _) hx1 hy1 hxe).1
        rw [← h2] at he'
        change |x.2| ≤ 3 / 10 at hx
        linarith
    filter_upwards [hcl.isOpen_compl.mem_nhds hn] with x hx hxo
    refine D.eq_zero_off_strips P G hC hΛ hQ hN0 hN1 hN2 (fun hm => hx ?_) hxo
    obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, y, (show |y.2| < 3 / 10 from hy).le, e⟩
  have hfc : ∀ v k, F.band j (v, 1 / 2 * fc k v) = families F φ γ δ (![2, 3] k) j (Circle.exp v) :=
    fun v k => by
      fin_cases k
      · change _ = fractionalFamily F δ j _
        rw [fractionalFamily_exp δ hj]
        simp [fc]
      · change _ = F.core j _
        rw [F.core_exp]
        simp [fc]
  have key := HS.coeff_eq_zero_of_band hG' hΛ (l := j)
    (s := fun k : Fin 2 => (![2, 3] k, j))
    (fun k k' e => by have := congrArg Prod.fst e; fin_cases k <;> fin_cases k' <;> simp_all)
    (f := fc) (fun k => by
      fin_cases k
      exacts [continuous_const.mul translateHeight_spec.1.continuous, continuous_const])
    (fun k => by
      fin_cases k
      exacts [fun s => by simp [fc, translateHeight, Real.sin_add_two_pi], fun _ => rfl])
    hfb (fun k => ?_) (fun i i' hii => ?_) (lo := (0, -(9 / 10))) (hi := (0, 9 / 10))
    ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩
    (fun k => by fin_cases k <;> simp [fc, translateHeight])
    (fun k => by fin_cases k <;> simp [fc, translateHeight])
    (hnear _ (by norm_num)) (hnear _ (by norm_num)) (θ₀ := θ₁) (θ₁ := θ₂) ?_ ?_
    (fun s hs y hy _ => ?_)
  · exact ⟨key 0, key 1⟩
  · rw [hC]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨v, rfl⟩ := Circle.exp_surjective u
      exact ⟨v, hfc v k⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨Circle.exp v, (hfc v k).symm⟩
  · -- the other cuts of non-zero coefficient miss the band
    fin_cases i
    · exact Or.inl (hN0 i')
    · exact Or.inl (hN1 i')
    · rcases eq_or_ne i' j with rfl | hne
      · exact absurd ⟨0, rfl⟩ hii
      rcases eq_or_ne i' F.μ with rfl | hμ
      · exact Or.inl hN2
      refine Or.inr (disjoint_left.2 ?_)
      rw [hC]
      rintro _ ⟨u, rfl⟩ ⟨x, hx, e⟩
      obtain ⟨v, rfl⟩ := Circle.exp_surjective u
      change F.band j _ = fractionalFamily F δ i' _ at e
      rw [fractionalFamily_exp δ hμ] at e
      exact hne (F.band_disjoint j i' _ _ (abs_mul_lt (by norm_num) (by norm_num)
        (mem_bandStrip.1 hx)) ((translateHeight_spec.2.2 v).trans_lt (by norm_num)) e).symm
    · rcases eq_or_ne i' j with rfl | hne
      · exact absurd ⟨1, rfl⟩ hii
      refine Or.inr (disjoint_left.2 ?_)
      rw [hC]
      rintro _ ⟨u, rfl⟩ ⟨x, hx, e⟩
      obtain ⟨v, rfl⟩ := Circle.exp_surjective u
      change F.band j _ = F.core i' _ at e
      rw [F.core_exp] at e
      exact hne (F.band_disjoint j i' _ _ (abs_mul_lt (by norm_num) (by norm_num)
        (mem_bandStrip.1 hx)) (by simp) e).symm
  · intro k k' e
    fin_cases k <;> fin_cases k' <;> simp [fc, hne₁] at e ⊢
  · intro k k' e
    fin_cases k <;> fin_cases k' <;> simp [fc, hhalf] at e ⊢ <;> linarith
  · have hy1 : |y| < 1 := abs_lt.2 hy
    have hy2 : |1 / 2 * y| < 1 := abs_mul_lt (by norm_num) (by norm_num) hy1
    have hsn : s ∈ Ioo 0 (2 * π) ∧ s ∉ uIcc ℓ π := by
      rcases hs with rfl | rfl
      exacts [⟨⟨hθ₁.1, by linarith [hθ₁.2]⟩, hn₁⟩, ⟨⟨by linarith [hθ₂.1], hθ₂.2⟩, hn₂⟩]
    have hmem : F.band j (s, 1 / 2 * y) ∈
        WindingFrame.cutOutside (M := D.quadruple p hp) F ρ Cv x₀ θ₀ := by
      intro hm
      obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 hm
      obtain rfl := F.band_disjoint i j x _ (hP.abs_snd_lt hx) hy2 e
      obtain ⟨-, k, hk⟩ := (F.isBand i).injective x (s, _) (hP.abs_snd_lt hx) hy2 e
      replace hx : x ∈ Isotopy.graphTriangle translateHeight (F.cutLevel ρ x₀ i) :=
        (show F.cutRegion ρ Cv x₀ θ₀ i = _ from if_neg hj).le hx
      have hI := ordConnected_Ioo.uIcc_subset hℓ ⟨hπ, by linarith⟩ hx.1
      simp only at hk
      have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [hI.1, hsn.1.2]
      have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hI.2, hsn.1.1]
      have h1' : -1 < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      obtain rfl : k = 0 := by omega
      simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hk
      exact hsn.2 (hk ▸ hx.1)
    filter_upwards [(WindingFrame.IsCutPosition.isOpen_cutOutside
      (M := D.quadruple p hp) (j := 2) hP).mem_nhds hmem] with x hx hxo
    exact hnn x hx hxo

omit hconst hC hΛ hQ hN0 hN1 hN2

/-- **No domain outside the triangles.** -/
theorem isRigidOutside :
    WindingFrame.IsRigidOutside (M := D.quadruple p (D.base_notMem P G)) F ρ Cv x₀ θ₀ 0 2 3 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : T2Space S := F.isOfType.t2Space
  have : CompactSpace S := F.isOfType.compactSpace
  set hp := D.base_notMem P G
  set M := D.quadruple p hp
  intro f hf hreg hnn
  -- the cuts and the lift
  obtain ⟨G₀, hG₀, hpaths⟩ := P.paths
  have hfam : ∀ i, ∃ B : Isotopy.CutFamily S (Fin (t + 1)), ∀ j,
      B.curve j = range (families F φ γ δ i j) := fun i =>
    exists_cutFamily_of_circles (c := families F φ γ δ i) (M.curve_isSmoothEmbedding i)
      (M.curve_disjoint i)
  choose B hB using hfam
  set C' : Fin 4 → Isotopy.CutFamily S (Fin (t + 1)) := update B 0 G₀ with hC'
  have hC : ∀ i j, (C' i).curve j = range (families F φ γ δ i j) := fun i j => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hC', update_self]; exact hG₀ j
    · rw [hC', update_of_ne hi]; exact hB i j
  have hu : ∀ i, (C' i).union = circleSet (families F φ γ δ i) := fun i => iUnion_congr (hC i)
  have hall : (⋃ i, (C' i).union) = ⋃ i, circleSet (families F φ γ δ i) := iUnion_congr hu
  have hother : ∀ i, otherCuts C' i = ⋃ l ∈ {l | l ≠ i}, circleSet (families F φ γ δ l) :=
    fun i => by simp only [otherCuts, hu]
  have hX : CrossesSeparately C' := D.crossesSeparately hC hp
  obtain ⟨N, Λ, hΛ⟩ := Isotopy.exists_multiLift hX (b := range M.w) (φ := f) fun i => by
    rw [hu, hother]
    exact hf i
  have hconst : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u := by
    have e : (univ : Set S) \ ((⋃ j, range (M.curve 0 j)) ∪
        ⋃ i ∈ {i | i ≠ (0 : Fin 4)}, ⋃ j, range (M.curve i j)) =
        (⋃ i, circleSet (families F φ γ δ i))ᶜ := by
      rw [← compl_eq_univ_sdiff]
      refine congrArg compl (Subset.antisymm ?_ fun x hx => ?_)
      · exact union_subset (subset_iUnion (fun i => circleSet (families F φ γ δ i)) 0)
          (iUnion₂_subset fun i _ => subset_iUnion (fun i => circleSet (families F φ γ δ i)) i)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        rcases eq_or_ne i 0 with rfl | hne
        exacts [Or.inl hi, Or.inr (mem_biUnion hne hi)]
    exact e ▸ (hf 0).1
  -- zero at the far points
  have hout : ∀ u ∈ K, u ∈ WindingFrame.cutOutside (M := M) F ρ Cv x₀ θ₀ := fun u hu hm => by
    obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hm
    exact P.strip j r ((hP.abs_snd_le hr).trans (by norm_num)) (Or.inl hu)
  have hzU : ∀ u ∈ Q, u ∉ ⋃ i, circleSet (families F φ γ δ i) := fun u hu hm =>
    (mem_iUnion.1 hm).elim fun i hi => D.far_notMem P G hu i hi
  have hQ : ∀ u ∈ Q, f u = 0 := fun u hu => D.eq_zero_on_far P G hconst
    (fun v hv => hnn v (hout v (P.far.subset (P.subset hv))) (hzU v (P.subset hv)))
    (D.sum_eq_zero P G hf) hu
  -- no coefficient on the lower circles and on the first family
  have hN0 : ∀ j, N 0 j = 0 := fun j => by
    refine coeff_eq_zero_of_shortPaths hΛ 0 (Z := circleSet cs) (C := C) (fun u hu' => ?_) hQ ?_
      (by rw [hu, show C' 0 = G₀ from update_self ..]; exact hpaths j)
    · rw [hu, hother] at hu' ⊢
      exact (hf 0).1 u hu'
    · rw [hother]
      exact disjoint_iUnion₂_left.2 fun i hi =>
        (D.disjoint_compact P G hi).mono_right subset_union_right
  have hN1 : ∀ j, N 1 j = 0 := fun j => by
    obtain ⟨y₀, hy₀⟩ := ((C' 1).isConnected j).nonempty
    obtain ⟨y, -, hy, hyo⟩ :=
      Isotopy.exists_mem_curve_notMem_otherCuts hX isOpen_univ hy₀ (mem_univ _)
    set W := connectedComponentIn (otherCuts C' 1)ᶜ y
    have hWo : IsOpen W := (Isotopy.isClosed_otherCuts 1).isOpen_compl.connectedComponentIn
    have hyW : y ∈ W := mem_connectedComponentIn hyo
    obtain ⟨x, hxW, hx⟩ := (Isotopy.dense_compl_iUnion (F := C')).inter_open_nonempty W hWo
      ⟨y, hyW⟩
    refine Isotopy.coeff_eq_zero_of_const hΛ hy hWo hyW
      (disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw) (v := f x) fun w hw hwo => ?_
    refine hreg x (by rw [hall] at hx; exact hx) w (by rw [hall] at hwo; exact hwo) ?_
    have e : otherCuts C' 1 = circleSet (M.curve 0) ∪ circleSet (M.curve 2) ∪
        circleSet (M.curve 3) := by
      refine Subset.antisymm (fun v hv => ?_) ?_
      · obtain ⟨i, hi, hv⟩ := Isotopy.mem_otherCuts.1 hv
        rw [hu] at hv
        fin_cases i
        exacts [Or.inl (Or.inl hv), absurd rfl hi, Or.inl (Or.inr hv), Or.inr hv]
      · rw [hother]
        rintro v ((hv | hv) | hv)
        exacts [mem_biUnion (show (0 : Fin 4) ≠ 1 by decide) hv,
          mem_biUnion (show (2 : Fin 4) ≠ 1 by decide) hv,
          mem_biUnion (show (3 : Fin 4) ≠ 1 by decide) hv]
    rw [← e]
    exact (connectedComponentIn_eq hxW).le hw
  -- none on the second curve and in the tunnels
  obtain ⟨J, hJ⟩ := D.exists_jump_second hconst hp hf
  have hN2 := D.coeff_second_eq_zero P G hconst hC hΛ hQ hN0 hN1 hJ
  have htun : ∀ j, j ≠ F.μ → N 2 j = 0 ∧ N 3 j = 0 := fun j hj =>
    D.coeff_tunnel_eq_zero P G hC hΛ hQ hN0 hN1 hN2 hP
      (hp := hp) (fun u hu hu' => hnn u hu (by rw [hall] at hu'; exact hu')) hj
  -- everywhere
  obtain ⟨g, hg, hgf⟩ := exists_continuousOn_lift hΛ (C := circleSet F.core) fun i j hN => by
    rw [hC]
    fin_cases i
    · exact absurd (hN0 j) hN
    · exact absurd (hN1 j) hN
    · rcases eq_or_ne j F.μ with rfl | hj
      exacts [absurd hN2 hN, absurd (htun j hj).1 hN]
    · exact subset_iUnion (fun j => range (F.core j)) j
  rw [hall] at hgf
  intro x hx
  have hxc : x ∉ circleSet F.core := fun h => hx (mem_iUnion.2 ⟨3, h⟩)
  rw [← hgf x hx, F.core_isPreconnected.constant hg hxc
    (show p ∈ (circleSet F.core)ᶜ from fun h => hp 3 h), hgf p (hzU p P.base_mem),
    hQ p P.base_mem]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
