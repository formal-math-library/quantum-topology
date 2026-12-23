/-
Webs in a strip are isotopic to webs that consist of straight lines near the edges.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.StraightWeb

/-!
# Collars of webs in a strip

A web whose edges are straight near their ends on the walls consists near the two edges of the strip
of straight lines.

## Main results

* `FurtherTheory.CornerGeneration.exists_collar_side`: one edge of the strip.
* `FurtherTheory.CornerGeneration.exists_isCollared`: every web is isotopic to a collared one.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The line along which an edge with the end `b` runs near the edge `x₀` of the strip. -/
def endLine (x₀ y k : ℝ) (b : Bool) : Line :=
  ⟨y, k, decide (0 < endSign b * (1 - 2 * x₀))⟩

/-- The direction of an edge at an end is a sign. -/
theorem side_mul_self {x₀ : ℝ} (hx₀ : x₀ = 0 ∨ x₀ = 1) (b : Bool) :
    endSign b * (1 - 2 * x₀) * (endSign b * (1 - 2 * x₀)) = 1 := by
  have h1 := endSign_mul_self b
  rcases hx₀ with rfl | rfl <;> linear_combination h1

/-- The sign of the line of an end. -/
theorem sign_endLine {x₀ : ℝ} (hx₀ : x₀ = 0 ∨ x₀ = 1) (y k : ℝ) (b : Bool) :
    (endLine x₀ y k b).sign = endSign b * (1 - 2 * x₀) := by
  rcases hx₀ with rfl | rfl <;> cases b <;> simp [endLine, Line.sign, endSign] <;> norm_num

/-- Off the windows a straight web keeps away from the edge `x₀` of the strip. -/
theorem exists_le_abs_sub (h : IsStrip M X Y P) (hp : IsWebParam n c e) {x₀ : ℝ}
    (hx₀ : x₀ = 0 ∨ x₀ = 1) {ε : Fin nE × Bool → ℝ}
    (hε : ∀ x, X (endFrame e x).proj.1 = x₀ → 0 < ε x) :
    ∃ δ > 0, (∀ i t, δ ≤ |X (c i t).proj.1 - x₀|) ∧ ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ b, X (endFrame e (j, b)).proj.1 = x₀ → ε (j, b) ≤ |t - endTime b|) →
        δ ≤ |X (e j t).proj.1 - x₀| := by
  set T : Fin nE → Set ℝ := fun j => Icc 0 1 ∩ ⋂ b, ⋂ (_ : X (endFrame e (j, b)).proj.1 = x₀),
    {t : ℝ | ε (j, b) ≤ |t - endTime b|} with hT
  have hTc : ∀ j, IsCompact (T j) := fun j => isCompact_Icc.inter_right
    (isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  set Q : Set (S × ℝ) := (⋃ i, range fun t => (c i t).proj) ∪ ⋃ j, (fun t => (e j t).proj) '' T j
    with hQ
  have hQc : IsCompact Q := by
    refine (isCompact_iUnion fun i => ?_).union (isCompact_iUnion fun j =>
      (hTc j).image_of_continuousOn ((hp.2.1 j).1.1.continuousOn.mono inter_subset_left))
    have hper : Periodic (fun t => (c i t).proj) 1 := fun t =>
      congrArg Bundle.TotalSpace.proj ((hp.1 i).2.1 t)
    rw [← hper.image_Icc one_pos 0]
    exact isCompact_Icc.image_of_continuousOn ((hp.1 i).1.1.continuousOn.mono (subset_univ _))
  have hpos : ∀ p ∈ Q, 0 < |X p.1 - x₀| := by
    intro p hpQ
    rw [abs_pos, sub_ne_zero]
    intro hpx
    have hpb : p.1 ∈ (𝓡∂ 2).boundary S := (h.boundary_iff _).2 (hpx ▸ hx₀)
    have hdis : p.1 ∉ (𝓡∂ 2).interior S := fun h1 =>
      Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) h1 hpb
    rcases hpQ with h1 | h1
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h1
      exact hdis ((hp.1 i).2.2 t)
    · obtain ⟨j, t, ⟨ht, htT⟩, rfl⟩ := mem_iUnion.1 h1
      have h2 : t = 0 ∨ t = 1 := by
        by_contra h2
        push Not at h2
        exact hdis ((hp.2.1 j).2 t ⟨lt_of_le_of_ne ht.1 (Ne.symm h2.1), lt_of_le_of_ne ht.2 h2.2⟩)
      obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := by
        rcases h2 with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      have h3 := mem_iInter₂.1 htT b hpx
      rw [mem_ofPred_eq, sub_self, abs_zero] at h3
      exact absurd (hε (j, b) hpx) h3.not_gt
  obtain ⟨δ, hδ, hle⟩ := hQc.exists_forall_le' (f := fun p => |X p.1 - x₀|)
    (((h.contMDiff_fst.continuous.comp continuous_fst).sub continuous_const).abs.continuousOn) hpos
  exact ⟨δ, hδ, fun i t => hle _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)), fun j t ht htb =>
    hle _ (.inr (mem_iUnion.2 ⟨j, t, ⟨ht, mem_iInter₂.2 htb⟩, rfl⟩))⟩

/-- The oriented framed points of an edge near a straight end in coordinates. -/
theorem tangentPairMap_coord_of_isStraightEnd (h : IsStrip M X Y P)
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hF : IsFramedCurve F (Icc 0 1))
    {b : Bool} {y k ε : ℝ} (hs : IsStraightEnd X Y F b y k ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (htε : |t - endTime b| < ε) (α β γ : ℝ) :
    tangentPairMap (J' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (coord X Y) ⟨(F t).proj, α • curveVelocity F (Icc 0 1) t,
        β • (F t).2 + γ • curveVelocity F (Icc 0 1) t⟩ =
      ⟨(X (F t).proj.1, y, k),
        ((α * (derivWithin (edgeCoord X Y F) (Icc 0 1) t).1, 0, 0) : ℝ × ℝ × ℝ),
        ((γ * (derivWithin (edgeCoord X Y F) (Icc 0 1) t).1, 0, β) : ℝ × ℝ × ℝ)⟩ := by
  have hsd := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) t ht
  have hd := ((h.contDiffOn_edgeCoord hF).differentiableOn (by simp) t ht).hasDerivWithinAt
  have h2 : (derivWithin (edgeCoord X Y F) (Icc 0 1) t).2 = 0 := by
    have h3 : (fun r => (edgeCoord X Y F r).2) =ᶠ[𝓝[Icc 0 1] t] fun _ => (y, k) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt
        (continuous_id.sub continuous_const).abs continuous_const).mem_nhds htε)] with r hr hr'
      exact (hs r hr hr').1
    exact hsd.eq_deriv _ ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt _
      hd) ((hasDerivWithinAt_const t _ (y, k)).congr_of_eventuallyEq h3 (hs t ht htε).1)
  have hv : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (coord X Y) (F t).proj
      (curveVelocity F (Icc 0 1) t) =
      ((derivWithin (edgeCoord X Y F) (Icc 0 1) t).1, (0 : ℝ), (0 : ℝ)) :=
    (h.coordVector_curveVelocity hsd ht ((hF.1 t ht).mdifferentiableWithinAt (by simp))).trans
      (Prod.ext rfl h2)
  have hf : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (coord X Y) (F t).proj (F t).2 =
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := (hs t ht htε).2.1
  refine tangentPair_ext (Prod.ext rfl (hs t ht htε).1) ?_ ?_
  · rw [map_smul, hv]
    exact Prod.ext rfl (Prod.ext (mul_zero α) (mul_zero α))
  · rw [map_add, map_smul, map_smul, hv, hf]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show β * 0 + γ * _ = γ * _
      ring
    · show β * 0 + γ * 0 = (0 : ℝ)
      ring
    · show β * 1 + γ * 0 = β
      ring

/-- Near an edge of the strip a straight web consists of straight lines. -/
theorem exists_collar_side (h : IsStrip M X Y P) {W : FramedWeb (𝓡∂ 2) S n}
    {s : Fin nE → Bool → Fin n} (hW : IsDrawing W c e s) {y k ε : Fin nE × Bool → ℝ}
    (hs : ∀ x, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S →
      0 < ε x ∧ ε x ≤ 1 / 2 ∧ IsStraightEnd X Y (e x.1) x.2 (y x) (k x) (ε x))
    {x₀ : ℝ} (hx₀ : x₀ = 0 ∨ x₀ = 1) :
    ∃ δ > 0, (∀ p ∈ W.vertices, δ ≤ |X p.1 - x₀|) ∧
      ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), |X x.1.1 - x₀| < δ →
        (x ∈ W.frames ↔ x ∈ lineFrames X Y
          ((fun z => endLine x₀ (y z) (k z) z.2) '' {z | X (endFrame e z).proj.1 = x₀})) := by
  have hp := hW.1
  have hbd : ∀ z, X (endFrame e z).proj.1 = x₀ → (endFrame e z).proj.1 ∈ (𝓡∂ 2).boundary S :=
    fun z hz => (h.boundary_iff _).2 (hz ▸ hx₀)
  obtain ⟨δ, hδ, hδc, hδe⟩ := exists_le_abs_sub h hp hx₀ (ε := fun z => ε z / 2) fun z hz =>
    half_pos (hs z (hbd z hz)).1
  have hwin : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, |X (e j t).proj.1 - x₀| < δ →
      ∃ b, X (endFrame e (j, b)).proj.1 = x₀ ∧ |t - endTime b| < ε (j, b) / 2 := by
    intro j t ht h1
    by_contra h2
    push Not at h2
    exact absurd h1 (hδe j t ht h2).not_gt
  refine ⟨δ, hδ, fun p hpv => ?_, fun x hx => ⟨fun hxW => ?_, fun hxL => ?_⟩⟩
  · rw [hW.2.2.1] at hpv
    obtain ⟨hpi, z, rfl⟩ := hpv
    by_contra h1
    obtain ⟨b, hb, hbt⟩ := hwin z.1 (endTime z.2) (endTime_mem_Icc z.2) (not_le.1 h1)
    have h2 : z.2 = b := by
      by_contra h2
      have h3 := (hs _ (hbd _ hb)).2.1
      rw [abs_endTime_sub h2] at hbt
      linarith
    subst h2
    exact Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) hpi (hbd _ hb)
  · rw [hW.2.1] at hxW
    rcases hxW with h1 | h1 <;> obtain ⟨j, t, ht, α, β, γ, hα, hβ, rfl⟩ := mem_iUnion.1 h1
    · exact absurd hx (hδc j t).not_gt
    · obtain ⟨b, hb, hbt⟩ := hwin j t ht hx
      obtain ⟨hε, -, hst⟩ := hs _ (hbd _ hb)
      have htε : |t - endTime b| < ε (j, b) := by linarith
      refine ⟨_, ⟨(j, b), hb, rfl⟩, X (e j t).proj.1, α * (endSign b * (1 - 2 * x₀) *
        (derivWithin (edgeCoord X Y (e j)) (Icc 0 1) t).1), β,
        γ * (derivWithin (edgeCoord X Y (e j)) (Icc 0 1) t).1, mul_pos hα ?_, hβ,
        (tangentPairMap_coord_of_isStraightEnd h (hp.2.1 j).1 hst ht htε α β γ).trans
          (tangentPair_ext rfl ?_ rfl)⟩
      · have h2 := (hst t ht htε).2.2
        rwa [show X (e j (endTime b)).proj.1 = x₀ from hb] at h2
      · rw [sign_endLine hx₀]
        refine Prod.ext ?_ rfl
        show α * (derivWithin (edgeCoord X Y (e j)) (Icc 0 1) t).1 =
          endSign b * (1 - 2 * x₀) * (α * (endSign b * (1 - 2 * x₀) *
            (derivWithin (edgeCoord X Y (e j)) (Icc 0 1) t).1))
        linear_combination -(α * (derivWithin (edgeCoord X Y (e j)) (Icc 0 1) t).1) *
          side_mul_self hx₀ b
  · obtain ⟨_, ⟨z, hz, rfl⟩, r₀, r, β, γ, hr, hβ, heq⟩ := hxL
    have hF := (hp.2.1 z.1).1
    obtain ⟨hε, hε2, hst⟩ := hs z (hbd z hz)
    have hb := endTime_mem_Icc z.2
    have hx1 : coord X Y x.1 = (r₀, y z, k z) := congrArg Sigma.fst heq
    -- the time at which the edge passes the point
    obtain ⟨t, ht, htε, htx⟩ : ∃ t ∈ Icc (0 : ℝ) 1, |t - endTime z.2| < ε z ∧
        X (e z.1 t).proj.1 = r₀ := by
      set t₁ := endTime z.2 + endSign z.2 * (ε z / 2) with ht₁
      have hsub : uIcc (endTime z.2) t₁ ⊆ {t ∈ Icc (0 : ℝ) 1 | |t - endTime z.2| ≤ ε z / 2} := by
        intro t htt
        have h1 : t ∈ Icc (0 : ℝ) 1 ∧ endSign z.2 * (t - endTime z.2) ≤ ε z / 2 := by
          rcases hz2 : z.2 with _ | _ <;> rw [ht₁, hz2] at htt <;>
            rcases mem_uIcc.1 htt with h2 | h2 <;> simp only [endSign, endTime] at h2 ⊢ <;>
              refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [h2.1, h2.2]
        exact ⟨h1.1, (endSign_mul_sub z.2 h1.1).symm.trans_le h1.2⟩
      have h1 : |t₁ - endTime z.2| = ε z / 2 := by
        rw [← endSign_mul_sub z.2 (hsub right_mem_uIcc).1]
        linear_combination (ε z / 2) * endSign_mul_self z.2
      have h2 : δ ≤ |X (e z.1 t₁).proj.1 - x₀| := by
        refine hδe z.1 t₁ (hsub right_mem_uIcc).1 fun b hb' => ?_
        rcases eq_or_ne b z.2 with rfl | hbz
        · exact h1.ge
        · have h3 := abs_endTime_sub hbz
          have h4 := abs_sub_le (endTime b) t₁ (endTime z.2)
          rw [abs_sub_comm (endTime b) t₁] at h4
          have h5 := (hs (z.1, b) (hbd _ hb')).2.1
          linarith
      have h3 : r₀ ∈ uIcc (X (e z.1 (endTime z.2)).proj.1) (X (e z.1 t₁).proj.1) := by
        have h4 : X x.1.1 = r₀ := congrArg Prod.fst hx1
        obtain ⟨h5, h6⟩ := (h.mem_region x.1.1).1
        obtain ⟨h7, h8⟩ := (h.mem_region (e z.1 t₁).proj.1).1
        rw [show X (e z.1 (endTime z.2)).proj.1 = x₀ from hz, mem_uIcc, ← h4]
        dsimp only at h5 h6 h7 h8
        rcases hx₀ with rfl | rfl
        · rw [sub_zero, abs_of_nonneg h5] at hx
          rw [sub_zero, abs_of_nonneg h7] at h2
          exact .inl ⟨h5, hx.le.trans h2⟩
        · rw [abs_of_nonpos (sub_nonpos.2 h6)] at hx
          rw [abs_of_nonpos (sub_nonpos.2 h8)] at h2
          exact .inr ⟨by linarith, h6⟩
      obtain ⟨t, htt, ht⟩ := intermediate_value_uIcc
        ((h.contMDiff_fst.continuous.comp continuous_fst).comp_continuousOn
          (hF.1.continuousOn.mono fun t htt => (hsub htt).1)) h3
      exact ⟨t, (hsub htt).1, (hsub htt).2.trans_lt (half_lt_self hε), ht⟩
    have hpt : (e z.1 t).proj = x.1 := by
      rw [← h.spacePoint_coord (e z.1 t).proj, ← h.spacePoint_coord x.1, hx1]
      exact congrArg (spacePoint P) (Prod.ext htx (hst t ht htε).1)
    have hpos := (hst t ht htε).2.2
    rw [show X (e z.1 (endTime z.2)).proj.1 = x₀ from hz] at hpos
    set x' := (derivWithin (edgeCoord X Y (e z.1)) (Icc 0 1) t).1 with hx'
    have hx'0 : x' ≠ 0 := right_ne_zero_of_mul hpos.ne'
    rw [hW.2.1]
    refine .inr (mem_iUnion.2 ⟨z.1, t, ht, r / (endSign z.2 * (1 - 2 * x₀) * x'), β, γ / x',
      div_pos hr hpos, hβ, ?_⟩)
    obtain ⟨p, v, w⟩ := x
    change (e z.1 t).proj = p at hpt
    subst hpt
    refine tangentPairMap_injective (h.injective_mfderiv_coord _) (heq.trans ?_)
    rw [tangentPairMap_coord_of_isStraightEnd h hF hst ht htε, htx, sign_endLine hx₀, ← hx',
      div_mul_cancel₀ γ hx'0]
    refine tangentPair_ext rfl (Prod.ext ?_ rfl) rfl
    have h1 := side_mul_self hx₀ z.2
    have h2 : endSign z.2 * (1 - 2 * x₀) ≠ 0 := left_ne_zero_of_mul hpos.ne'
    show endSign z.2 * (1 - 2 * x₀) * r = r / (endSign z.2 * (1 - 2 * x₀) * x') * x'
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h2 hx'0)]
    linear_combination (r * x') * h1

/-- **Collars.**  Every web in a strip is isotopic to one that consists of straight lines near the
two edges. -/
theorem exists_isCollared (h : IsStrip M X Y P) (hM : IsClosed M) (W : FramedWeb (𝓡∂ 2) S n) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (δ : ℝ) (A A' : Set Line), 0 < δ ∧ W.Isotopic W' ∧
      IsCollared M X Y W' δ A A' := by
  obtain ⟨nC, nE, c, e, s, W', y, k, ε, hW', hiso, hs, hk⟩ :=
    exists_isotopic_straight h hM W
  obtain ⟨δ₀, hδ₀, hv₀, hf₀⟩ := exists_collar_side h hW' hs (x₀ := 0) (.inl rfl)
  obtain ⟨δ₁, hδ₁, hv₁, hf₁⟩ := exists_collar_side h hW' hs (x₀ := 1) (.inr rfl)
  have hbd : ∀ {x₀ : ℝ}, x₀ = 0 ∨ x₀ = 1 → ∀ z, X (endFrame e z).proj.1 = x₀ →
      (endFrame e z).proj.1 ∈ (𝓡∂ 2).boundary S := fun hx₀ z hz => (h.boundary_iff _).2 (hz ▸ hx₀)
  have hinj : ∀ {x₀ : ℝ}, x₀ = 0 ∨ x₀ = 1 → InjOn Line.height
      ((fun z => endLine x₀ (y z) (k z) z.2) '' {z | X (endFrame e z).proj.1 = x₀}) := by
    rintro x₀ hx₀ _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hzz'
    rw [hk (hbd hx₀ z hz) (hbd hx₀ z' hz') hzz']
  have h0 : ∀ z : S, |X z - 0| = X z := fun z => by
    rw [sub_zero, abs_of_nonneg (h.mem_region z).1.1]
  have h1 : ∀ z : S, |X z - 1| = 1 - X z := fun z => by
    rw [abs_of_nonpos (sub_nonpos.2 (h.mem_region z).1.2), neg_sub]
  refine ⟨W', min δ₀ δ₁, _, _, lt_min hδ₀ hδ₁, hiso, (toFinite _).image _, (toFinite _).image _,
    hinj (.inl rfl), hinj (.inr rfl), ?_, fun x hx => hf₀ x ?_, fun x hx => hf₁ x ?_,
    fun p hp => ⟨?_, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hε, -, hst⟩ := hs z (hbd (.inr rfl) z hz)
    have h2 := (hst (endTime z.2) (endTime_mem_Icc z.2) (by simpa using hε)).1
    have h3 : Y (endFrame e z).proj.1 = y z := congrArg Prod.fst h2
    show y z ∉ M
    rw [← h3]
    exact (h.mem_region (endFrame e z).proj.1).2 hz
  · rw [h0]
    exact hx.trans_le (min_le_left _ _)
  · rw [h1]
    linarith [min_le_right δ₀ δ₁]
  · have h2 := hv₀ p hp
    rw [h0] at h2
    exact (min_le_left _ _).trans h2
  · have h2 := hv₁ p hp
    rw [h1] at h2
    linarith [min_le_right δ₀ δ₁]

end FurtherTheory.CornerGeneration
