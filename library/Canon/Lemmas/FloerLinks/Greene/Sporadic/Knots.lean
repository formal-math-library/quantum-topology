/-
The twisted lines are primitive on both sides, which the surface off them carries.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Connect
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Parallel
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Sides
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Loops

/-!
# The two sides of a twisted line

A line twisted along the braid reads `line * twist ^ j` on each side.  With two loops off the
braid and the line, and the loop of a twisted parallel through their base, this makes it
primitive, and the surface off it carries the group of each side.

## Main results

* `FloerLinks.Greene.Sporadic.Model.IsLine.exists_twistedKnot`: the twisted knot and the four
  facts.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped Manifold Real

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid
open Knot.SphereTunnel (S3)

/-- On the first side a piece of a chart curve reads by its ends. -/
theorem readingOn_viewOne (z : C(ℝ, ↥chartDomain)) (s t : ℝ) :
    readingOn ((surfaceViewOne.comp chartSurface).comp z) s t =
      (angleWord (z s))⁻¹ * angleWord (z t) :=
  reading_viewOne (pathOn z s t)

/-- On the second side a piece of a chart curve reads its passes. -/
theorem readingOn_viewTwo (z : C(ℝ, ↥chartDomain)) (s t : ℝ) :
    readingOn ((surfaceViewTwo.comp chartSurface).comp z) s t = chartReading (pathOn z s t) :=
  rfl

namespace Model

variable {M : Model} {lam : ℝ}

/-- The translate of the line at its crossing is the braid there. -/
theorem IsLine.linePoint_crossing (h : M.IsLine) (hlam : |lam| ≤ M.slant)
    (hlam' : |lam| ≤ M.slant / 4) :
    h.linePoint hlam (2 + lam / M.slant) = M.braidTrack (2 + lam / M.slant) := by
  obtain ⟨hs, -, -⟩ := h.slant_spec
  have hd : |lam / M.slant| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; linarith
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hw : (3 : ℝ) ≤ M.turns := by exact_mod_cast h.turns_gt
  refine Subtype.ext ?_
  rw [M.braidTrack_val ⟨by linarith, by linarith⟩]
  show (M.lineAngle (2 + lam / M.slant) + lam, _) = _
  rw [h.lineAngle_crossing (by rw [add_sub_cancel_left]; linarith)]
  refine Prod.ext ?_ rfl
  field_simp
  ring

/-- The translate after two turns. -/
theorem IsLine.lineAngle_two (h : M.IsLine) : M.lineAngle 2 = M.toScale.angle (2 * M.step) := by
  rw [h.lineAngle_crossing (by norm_num), braidAngle_two M (by norm_num)]
  ring

/-- On the second side, back along the translate to its crossing and on along the braid reads
`1`. -/
theorem IsLine.chartReading_return (h : M.IsLine) (hlam : |lam| ≤ M.slant)
    (hlam' : |lam| ≤ M.slant / 4) (hneg : lam ≤ 0) :
    chartReading (pathOn (h.linePoint hlam) 2 (2 + lam / M.slant)) *
      chartReading (pathOn M.braidTrack (2 + lam / M.slant) 2) = 1 := by
  obtain ⟨hs, -, hm⟩ := h.slant_spec
  have hw : (3 : ℝ) ≤ M.turns := by exact_mod_cast h.turns_gt
  have e := h.linePoint_crossing hlam hlam'
  set T := 2 + lam / M.slant with hT
  have hT' : 1 ≤ T ∧ T ≤ 2 := by
    obtain ⟨l1, -⟩ := abs_le.1 hlam'
    have := div_nonpos_of_nonpos_of_nonneg hneg hs.le
    refine ⟨?_, by linarith⟩
    rw [hT, ← sub_nonneg, show 2 + lam / M.slant - 1 = (lam + M.slant) / M.slant by
      field_simp; ring]
    exact div_nonneg (by linarith) hs.le
  rw [show chartReading (pathOn M.braidTrack T 2) =
      chartReading ((pathOn M.braidTrack T 2).cast e rfl) from
    (reading_cast ((pathOn M.braidTrack T 2).map (outerMap.comp chartTwo).continuous)
      (congrArg _ e) rfl).symm, ← chartReading_trans,
    chartReading_below (i := 2) _ (fun u => ?_) (by simp [linePoint])
      (by rw [M.braidTrack_val ⟨by norm_num, by linarith⟩]; norm_num)]
  · obtain ⟨hs0, hstart⟩ := M.lineStrand_mem h.length_pos
    rw [Nat.cast_zero, h.start] at hstart
    rw [Nat.cast_zero] at hs0
    obtain ⟨hlo, -⟩ := h.inBand _ hs0
    set s := M.lineStrand 0
    have hmar := hm s hs0
    simp only [margin, le_min_iff] at hmar
    obtain ⟨l1, l2⟩ := abs_le.1 hlam'
    have ha : (h.linePoint hlam 2).1.1 ∈
        Icc (M.toScale.angle (s.bottom - s.width)) (M.toScale.angle (s.bottom + s.width)) := by
      show M.lineAngle 2 + lam ∈ _
      rw [h.lineAngle_two, hstart]
      constructor <;> linarith
    have hb : (M.braidTrack 2).1.1 ∈
        Icc (M.toScale.angle (s.bottom - s.width)) (M.toScale.angle (s.bottom + s.width)) := by
      rw [M.braidTrack_val ⟨by norm_num, by linarith⟩]
      show braidAngle M.turns M.lift M.period 2 ∈ _
      rw [braidAngle_two M (by norm_num), hstart]
      constructor <;> linarith
    obtain ⟨a1, a2⟩ := M.cos_of_inBand hlo ha
    obtain ⟨b1, b2⟩ := M.cos_of_inBand hlo hb
    by_cases hr : M.InRim (s.bottom - s.width)
    · rw [(passWord_outerRadius_rim (Or.inl (a1 hr)) _).2,
        (passWord_outerRadius_rim (Or.inl (b1 hr)) _).2, mul_inv_cancel]
    · rw [(passWord_outerRadius_centre (Or.inl (a2 hr)) _).2,
        (passWord_outerRadius_centre (Or.inl (b2 hr)) _).2, inv_one, one_mul]
  · have hx : ∀ v : unitInterval, (1 - (v : ℝ)) * 2 + v * T ∈ Icc (1 : ℝ) 2 ∧
        (1 - (v : ℝ)) * T + v * 2 ∈ Icc (1 : ℝ) 2 := fun v => by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [v.2.1, v.2.2]
    rw [Path.trans_apply]
    push_cast
    rw [show (2 : ℝ) - 1 = 1 by norm_num]
    split_ifs
    · rw [pathOn_apply]
      exact (hx _).1
    · rename_i hv
      rw [Path.cast_coe, pathOn_apply, M.braidTrack_val]
      · exact (hx ⟨2 * (u : ℝ) - 1, by linarith [not_le.1 hv], by linarith [u.2.2]⟩).2
      · obtain ⟨h1, h2⟩ := (hx ⟨2 * (u : ℝ) - 1, by linarith [not_le.1 hv], by linarith [u.2.2]⟩).2
        exact ⟨le_trans zero_le_one h1, h2.trans (by linarith)⟩

/-- A segment at two turns that is clear of the places of the line there misses it. -/
theorem IsLine.ne_of_isClear (h : M.IsLine) {p : ℤ}
    (hclear : ∀ i < M.line.length,
      M.toScale.IsClear (p - 1) (2 * M.step) (M.lineStrand i).bottom 0) {b : ℝ}
    (hb : b ∈ Ico (M.toScale.angle p) (M.toScale.angle (2 * M.step)))
    (hpos : 0 < holeFn b (2 : ℤ)) (x : ℝ) :
    surfacePoint b (2 : ℤ) ≠ surfacePoint (M.lineAngle x) x := by
  intro e
  obtain ⟨m, d, hb', hx⟩ := exists_periods_of_surfacePoint_eq hpos e
  have hL : (0 : ℤ) < M.line.length := by exact_mod_cast h.length_pos
  have hx' : x = ((2 - d : ℤ) : ℝ) := by push_cast at hx ⊢; linarith
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-d) hL.ne')
  have hrL : r < M.line.length := by
    have := Int.emod_lt_of_pos (-d) hL
    omega
  set q := (-d) / (M.line.length : ℤ)
  have hd : -d = r + q * M.line.length := by
    have := Int.emod_add_ediv_mul (-d) (M.line.length : ℤ)
    rw [hr] at this
    exact this.symm
  have hline : M.lineAngle x = M.toScale.angle (M.lineStrand r).bottom + 2 * π * q := by
    rw [hx', M.lineAngle_flat (i := 2 - d) (by simp), lineLevel, show 2 - d - 2 = -d by ring, hd,
      M.linePlace_add h.length_pos, (M.lineStrand_mem hrL).2, M.toScale.angle_add]
    have := congrArg (Int.cast : ℤ → ℝ) hd
    push_cast at this ⊢
    linear_combination M.slant * this.symm
  obtain ⟨h1, h2⟩ := hclear r hrL
  set k := (p - 1 - (M.lineStrand r).bottom - ((0 : ℕ) : ℤ)) / (M.size : ℤ)
  have e1 := M.toScale.strictMono_angle
    (show (M.lineStrand r).bottom + k * M.size < p by simp at h1; linarith)
  have e2 := M.toScale.strictMono_angle.monotone
    (show 2 * M.step ≤ (M.lineStrand r).bottom + (k + 1) * M.size by simp at h2; linarith)
  rw [M.toScale.angle_add] at e1 e2
  push_cast at e2
  exact Scale.ne_of_between (a := b) (b := M.toScale.angle (M.lineStrand r).bottom) (k := k)
    (by linarith [hb.1]) (by linarith [hb.2]) (q + m)
    (by rw [hb', hline]; push_cast; ring)

/-- **The twisted line with the facts of the two sides.** -/
theorem IsLine.exists_twistedKnot (h : M.IsLine) {p : ℤ} (hp : M.IsNode p)
    (hroom : p ≤ 2 * M.step - (M.lineStrand 0).width)
    (hseg : ∀ b ∈ Ico (M.toScale.angle p) (M.toScale.angle (2 * M.step)),
      0 < holeFn b (2 : ℤ) ∧ chartMap (b, ((2 : ℤ) : ℝ)) ∉ M.braid.carrier)
    (hclear : ∀ i < M.line.length,
      M.toScale.IsClear (p - 1) (2 * M.step) (M.lineStrand i).bottom 0)
    {inner outer : SporadicData} (hi : inner.IsGood) (ho : outer.IsGood)
    (hiline : inner.line = FreeGroup.of 1)
    (hitwist : inner.twist = FreeGroup.of 1 ^ longitudeTurns M.turns M.lift M.period *
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1)
    (holine : ∀ (lam : ℝ) (hlam : |lam| ≤ M.slant),
      chartReading (h.linePath hlam 2 (2 + M.line.length)) = outer.line)
    (hotwist : chartReading (pathOn M.braidTrack (2 : ℕ) M.turns) *
      chartReading (pathOn M.braidTrack 0 (2 : ℕ)) = outer.twist)
    (l₁ : M.HasOffLoop (M.node hp 2) inner.loop₁ outer.loop₁)
    (l₂ : M.HasOffLoop (M.node hp 2) inner.loop₂ outer.loop₂) (j : ℤ)
    (h0 : |(0 : ℝ)| ≤ M.slant) :
    ∃ (k : Knot.Link (𝓡 3) S3 1) (η : ℝ),
      IsThin M.turns M.lift M.period (fun t => h.lineKnot h0 0 t) 0 2
        (M.line.length / (2 * π)) (M.slant * (M.line.length / (2 * π))) η ∧
      (∀ t, k 0 t = twistCurve M.turns M.lift M.period (fun t => h.lineKnot h0 0 t) 0 2
        (M.line.length / (2 * π)) (M.slant * (M.line.length / (2 * π))) j η t) ∧
      (∀ t, k 0 t ∈ frontier sideOne) ∧
      (IsPrimitiveCurve sideOne k ∧
        ∃ (hsub : frontier sideOne \ k.carrier ⊆ sideOne) (x : ↥(frontier sideOne \ k.carrier)),
          Function.Surjective (FundamentalGroup.map (⟨Set.inclusion hsub,
            continuous_inclusion hsub⟩ : C(↥(frontier sideOne \ k.carrier), sideOne)) x)) ∧
      (IsPrimitiveCurve sideTwo k ∧
        ∃ (hsub : frontier sideTwo \ k.carrier ⊆ sideTwo) (x : ↥(frontier sideTwo \ k.carrier)),
          Function.Surjective (FundamentalGroup.map (⟨Set.inclusion hsub,
            continuous_inclusion hsub⟩ : C(↥(frontier sideTwo \ k.carrier), sideTwo)) x)) := by
  obtain ⟨hs, -, hm⟩ := h.slant_spec
  have hL : (0 : ℝ) < M.line.length := by exact_mod_cast h.length_pos
  have hw : (3 : ℝ) ≤ M.turns := by exact_mod_cast h.turns_gt
  have hπ := Real.pi_pos
  have h0' : |(0 : ℝ)| ≤ M.slant / 4 := by rw [abs_zero]; linarith
  set lam := -(M.slant / 4) with hlamdef
  have hlam : |lam| ≤ M.slant := by rw [hlamdef, abs_neg, abs_of_pos (by linarith)]; linarith
  have hlam' : |lam| ≤ M.slant / 4 := by rw [hlamdef, abs_neg, abs_of_pos (by linarith)]
  have cr0 : IsCrossing M.turns M.lift M.period (fun t => h.lineKnot h0 0 t) 0 2
      (M.line.length / (2 * π)) (M.slant * (M.line.length / (2 * π))) := by
    simpa using h.isCrossing_lineKnot h0 h0'
  have cr1 := h.isCrossing_lineKnot hlam hlam'
  -- the segment from the node to the parallel
  obtain ⟨hA1, hA2⟩ : M.toScale.angle p ≤ M.lineAngle 2 + lam ∧
      M.lineAngle 2 + lam < M.toScale.angle (2 * M.step) := by
    obtain ⟨hs0, hstart⟩ := M.lineStrand_mem h.length_pos
    rw [Nat.cast_zero, h.start] at hstart
    rw [Nat.cast_zero] at hs0
    have hmar := hm _ hs0
    simp only [margin, le_min_iff, ← hstart] at hmar
    have := M.toScale.strictMono_angle.monotone hroom
    rw [h.lineAngle_two, hlamdef]
    constructor <;> linarith
  have hsg : ∀ v : unitInterval, (1 - (v : ℝ)) * M.toScale.angle p + v * (M.lineAngle 2 + lam) ∈
      Ico (M.toScale.angle p) (M.toScale.angle (2 * M.step)) := fun v =>
    ⟨(combination_mem hA1 v).1, (combination_mem hA1 v).2.trans_lt hA2⟩
  let seg : Path (M.node hp 2) (h.linePoint hlam 2) :=
    { toFun := fun v => ⟨((1 - (v : ℝ)) * M.toScale.angle p + v * (M.lineAngle 2 + lam),
          ((2 : ℤ) : ℝ)), Or.inl (hseg _ (hsg v)).1⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [node])
      target' := Subtype.ext (by simp [linePoint]) }
  obtain ⟨γ₁, hγ₁, r₁, r₁'⟩ := l₁.exists_loop
  obtain ⟨γ₂, hγ₂, r₂, r₂'⟩ := l₂.exists_loop
  set t₁ := 2 * π * lam / (M.slant * M.line.length) with ht₁
  have ht₁' : -π < t₁ ∧ t₁ < 0 := by
    have h1 : (1 : ℝ) ≤ M.line.length := by exact_mod_cast h.length_pos
    have e : t₁ = -(π / (2 * M.line.length)) := by
      rw [ht₁, hlamdef]; field_simp; ring
    rw [e]
    have h2 : π / (2 * M.line.length) < π := div_lt_self hπ (by linarith)
    have h3 : 0 < π / (2 * M.line.length) := by positivity
    constructor <;> linarith
  let A : Set S3 := ((range fun u => (γ₁ u : S3)) ∪ range fun u => (γ₂ u : S3)) ∪
    ((range fun v => chartMap (seg v).1) ∪
      (fun t => h.lineKnot hlam 0 t) '' Icc 0 (t₁ + π))
  have hA : IsClosed A := IsCompact.isClosed <|
    ((isCompact_range (continuous_subtype_val.comp γ₁.continuous)).union
      (isCompact_range (continuous_subtype_val.comp γ₂.continuous))).union
    ((isCompact_range (chartMap.continuous.comp (continuous_subtype_val.comp seg.continuous))).union
      (isCompact_Icc.image ((h.lineKnot hlam).contMDiff 0).continuous))
  have hline : ∀ t, h.lineKnot h0 0 t ∉ A := by
    intro t
    have hon : M.OnLine (h.lineKnot h0 0 t) := by
      rw [h.lineKnot_apply]; exact (h.onLine_lineAngle _ h0).2
    rintro ((⟨u, e⟩ | ⟨u, e⟩) | (⟨v, e⟩ | ⟨s, -, e⟩))
    · exact (hγ₁ u).2 (by rw [show (γ₁ u : S3) = _ from e]; exact hon)
    · exact (hγ₂ u).2 (by rw [show (γ₂ u : S3) = _ from e]; exact hon)
    · rw [h.lineKnot_apply, add_zero] at e
      exact h.ne_of_isClear hclear (hsg v) (hseg _ (hsg v)).1 _ e
    · exact h.lineKnot_ne hlam h0 (by rw [hlamdef]; linarith) s t e
  have hbraid : ∀ T, lanePoint M.turns M.lift M.period (T, 0) ∉ A := by
    intro T
    have hon : lanePoint M.turns M.lift M.period (T, 0) ∈ M.braid.carrier := by
      rw [lanePoint_zero M.turns_pos M.period_pos]; exact mem_iUnion.2 ⟨0, _, rfl⟩
    rintro ((⟨u, e⟩ | ⟨u, e⟩) | (⟨v, e⟩ | ⟨s, hs', e⟩))
    · exact (hγ₁ u).1 (by rw [show (γ₁ u : S3) = _ from e]; exact hon)
    · exact (hγ₂ u).1 (by rw [show (γ₂ u : S3) = _ from e]; exact hon)
    · exact (hseg _ (hsg v)).2 (by rw [← e] at hon; exact hon)
    · rw [← e] at hon
      obtain ⟨q, hq⟩ := (h.lineKnot_mem_braid_iff hlam hlam').1 hon
      rw [← ht₁] at hq
      have h1 : (0 : ℝ) < q := pos_of_mul_pos_left (by linarith [hs'.1]) Real.two_pi_pos.le
      have h2 : (q : ℝ) < 1 := by
        by_contra hle
        nlinarith [hs'.2, not_lt.1 hle]
      have h1' : 0 < q := by exact_mod_cast h1
      have h2' : q < 1 := by exact_mod_cast h2
      omega
  obtain ⟨η₀, hη₀, hthin₀⟩ := cr0.exists_isThin M.turns_pos M.period_pos
  obtain ⟨η₁, hη₁, hthin₁⟩ := cr1.exists_isThin M.turns_pos M.period_pos
  obtain ⟨η₂, hη₂, hmiss⟩ :=
    cr0.eventually_twistCurve_notMem M.turns_pos M.period_pos hA hline hbraid
  set η := min η₀ (min η₁ η₂)
  have hη : 0 < η := lt_min hη₀ (lt_min hη₁ hη₂)
  have hT0 := hthin₀ η hη (min_le_left _ _)
  have hT1 := hthin₁ η hη ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨k, hk, hkF⟩ := hT0.exists_knot (j := j)
  have hmissA : ∀ y ∈ A, y ∉ k.carrier := by
    intro y hy hy'
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy'
    fin_cases i
    exact hmiss η hT0 ((min_le_right _ _).trans (min_le_right _ _)) j t (hk t ▸ hy)
  obtain ⟨γ₃, hγ₃, r₃⟩ := h.exists_parallelLoop hlam hlam' (by rw [hlamdef]; linarith) (j := j)
    hT1 seg
  have off₁ : ∀ u, (γ₁ u : S3) ∉ k.carrier := fun u => hmissA _ (Or.inl (Or.inl ⟨u, rfl⟩))
  have off₂ : ∀ u, (γ₂ u : S3) ∉ k.carrier := fun u => hmissA _ (Or.inl (Or.inr ⟨u, rfl⟩))
  have hdis : ∀ q : ℤ, (2 : ℝ) ≠ 2 + lam / M.slant + M.turns * q := by
    intro q e
    have e1 : (M.turns : ℝ) * q = 1 / 4 := by
      have : lam / M.slant = -(1 / 4) := by rw [hlamdef]; field_simp
      linarith
    have h1 : (0 : ℝ) < q :=
      pos_of_mul_pos_right (show (0 : ℝ) < M.turns * q by linarith) (by linarith)
    have h1' : (1 : ℝ) ≤ q := by
      have : (0 : ℤ) < q := by exact_mod_cast h1
      exact_mod_cast this
    nlinarith
  have off₃ : ∀ u, (γ₃ u : S3) ∉ k.carrier := by
    intro u
    rcases hγ₃ u with ⟨v, e⟩ | ⟨t, ht, e⟩ | ⟨t, e⟩
    · exact hmissA _ (Or.inr (Or.inl ⟨v, e.symm⟩))
    · exact hmissA _ (Or.inr (Or.inr ⟨t, ht, e.symm⟩))
    · intro hu
      obtain ⟨i, s, hs'⟩ := mem_iUnion.1 hu
      fin_cases i
      exact hT0.disjoint hT1 (fun s t => h.lineKnot_ne h0 hlam (by rw [hlamdef]; linarith) s t)
        hdis s t ((hk s).symm.trans (hs'.trans e))
  -- one side
  have side : ∀ {S : SporadicData}, S.IsGood → ∀ {H : Set S3}, IsSmoothHandlebody 2 H →
      frontier H = frontier sideOne → ∀ (φ : C(↥H, ↥twicePuncturedPlane))
        (g : C(↥(frontier sideOne), ↥twicePuncturedPlane)),
        (∀ (y : ↥(frontier sideOne)) (hy : (y : S3) ∈ H), φ ⟨y, hy⟩ = g y) →
      ∀ θ₀ : MulAut (FreeGroup (Fin 2)),
        readingOn ((g.comp chartSurface).comp (h.linePoint h0)) 2 (2 + M.line.length) *
          (readingOn ((g.comp chartSurface).comp M.braidTrack) 2 M.turns *
            readingOn ((g.comp chartSurface).comp M.braidTrack) 0 2) ^ j = θ₀ (S.knotWord j) →
      ∀ ψ : MulAut (FreeGroup (Fin 2)), reading (γ₁.map g.continuous) = ψ S.loop₁ →
        reading (γ₂.map g.continuous) = ψ S.loop₂ →
        reading (γ₃.map g.continuous) = ψ (S.knotWord j) →
      IsPrimitiveCurve H k ∧
        ∃ (hsub : frontier H \ k.carrier ⊆ H) (x : ↥(frontier H \ k.carrier)),
          Function.Surjective (FundamentalGroup.map
            (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H))
              x) := by
    intro S hS H hH hfr φ g hg θ₀ hθ₀ ψ g₁ g₂ g₃
    have hFH : frontier sideOne ⊆ H := hfr ▸ hH.isCompact.isClosed.frontier_subset
    let incl : C(↥(frontier sideOne), ↥H) := ⟨Set.inclusion hFH, continuous_inclusion hFH⟩
    have hφ : ∀ z : C(ℝ, ↥(frontier sideOne)), φ.comp (incl.comp z) = g.comp z :=
      fun z => ContinuousMap.ext fun t => hg (z t) _
    obtain ⟨θ, hθ⟩ := hT0.reading_curveLoop hFH φ (fun t => hFH (hkF t)) hk
      (incl.comp (h.lineCurve h0)) (incl.comp M.braidCurve) (h.lineCurve_eq h0) M.braidCurve_eq
    have er : ∀ (z : C(ℝ, ↥twicePuncturedPlane)) (s t : ℝ),
        reading (pathOn z s t) = readingOn z s t := fun _ _ _ => rfl
    rw [hφ, hφ, er, er, zero_add, h.readingOn_lineCurve h0 g] at hθ
    have pb : Function.Periodic (g.comp M.braidCurve) M.turns := fun T => congrArg g (Subtype.ext
      (by rw [M.braidCurve_eq, M.braidCurve_eq]; exact lanePoint_add_period M.turns_pos (T, 0)))
    have h1 := readingOn_shift pb 0 2 1
    rw [Int.cast_one, one_mul, zero_add] at h1
    rw [show M.lineTurns 0 = 2 by simp [lineTurns],
      show M.lineTurns (2 * π) = 2 + M.line.length by rw [lineTurns]; field_simp,
      ← readingOn_trans (g.comp M.braidCurve) 2 M.turns (2 + M.turns), h1,
      M.readingOn_braidCurve g (by norm_num) (by linarith) le_rfl,
      M.readingOn_braidCurve g le_rfl (by norm_num) (by linarith), hθ₀] at hθ
    have hsub : frontier H \ k.carrier ⊆ H :=
      sdiff_subset.trans hH.isCompact.isClosed.frontier_subset
    have hP : (chartSurface (M.node hp 2) : S3) ∈ frontier H \ k.carrier := by
      refine ⟨by rw [hfr]; exact (chartSurface _).2, ?_⟩
      have := off₁ 0
      rwa [γ₁.source] at this
    have lift : ∀ γ : Path (chartSurface (M.node hp 2)) (chartSurface (M.node hp 2)),
        (∀ u, (γ u : S3) ∉ k.carrier) →
        ∃ γ' : Path (⟨_, hP⟩ : ↥(frontier H \ k.carrier)) ⟨_, hP⟩,
          reading ((γ'.map (continuous_inclusion hsub)).map φ.continuous) =
            reading (γ.map g.continuous) := by
      intro γ hoff
      let γ' : Path (⟨_, hP⟩ : ↥(frontier H \ k.carrier)) ⟨_, hP⟩ :=
        { toFun := fun u => ⟨(γ u : S3), by rw [hfr]; exact (γ u).2, hoff u⟩
          continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
          source' := Subtype.ext (show (γ 0 : S3) = _ by rw [γ.source])
          target' := Subtype.ext (show (γ 1 : S3) = _ by rw [γ.target]) }
      have es := hg (chartSurface (M.node hp 2)) (hsub hP)
      refine ⟨γ', ?_⟩
      rw [← reading_cast (γ.map g.continuous) es es]
      exact congrArg reading (Path.ext (funext fun u => hg (γ u) _))
    refine hS.side hH φ (fun t => hFH (hkF t)) (θ * θ₀) hθ hsub ⟨_, hP⟩ 0 ψ fun w hw' => ?_
    rw [zpow_zero, one_mul] at hw'
    rcases hw' with rfl | rfl | rfl
    · obtain ⟨γ', e⟩ := lift γ₃ off₃
      exact ⟨γ', e.trans g₃⟩
    · obtain ⟨γ', e⟩ := lift γ₁ off₁
      exact ⟨γ', e.trans g₁⟩
    · obtain ⟨γ', e⟩ := lift γ₂ off₂
      exact ⟨γ', e.trans g₂⟩
  have hA0 : h.linePoint h0 2 = M.braidTrack 2 := by
    simpa using h.linePoint_crossing h0 h0'
  have hturn : ∀ {lam : ℝ} (hl : |lam| ≤ M.slant),
      angleWord (h.linePoint hl (2 + M.line.length)) =
        FreeGroup.of 1 * angleWord (h.linePoint hl 2) := fun {lam} hl => by
    rw [angleWord_add_turn (h.linePoint hl 2) (h.linePoint hl (2 + M.line.length)) 1 M.line.length,
      zpow_one]
    refine Prod.ext ?_ (by simp [linePoint])
    show M.lineAngle (2 + M.line.length) + lam = M.lineAngle 2 + lam + 2 * π * ((1 : ℤ) : ℝ)
    have := h.lineAngle_add 2 1
    push_cast at this ⊢
    rw [one_mul] at this
    linarith
  have hB : readingOn ((surfaceViewOne.comp chartSurface).comp M.braidTrack) 2 M.turns *
      readingOn ((surfaceViewOne.comp chartSurface).comp M.braidTrack) 0 2 =
      MulAut.conj (angleWord (M.braidTrack 2))⁻¹ inner.twist := by
    rw [readingOn_viewOne, readingOn_viewOne, M.angleWord_braidTrack_last,
      M.angleWord_braidTrack_zero, hitwist, MulAut.conj_apply]
    group
  have hB' : readingOn ((surfaceViewTwo.comp chartSurface).comp M.braidTrack) 2 M.turns *
      readingOn ((surfaceViewTwo.comp chartSurface).comp M.braidTrack) 0 2 = outer.twist := by
    rw [readingOn_viewTwo, readingOn_viewTwo, ← hotwist, Nat.cast_ofNat]
  refine ⟨k, η, hT0, hk, hkF,
    side hi isSmoothHandlebody_sideOne rfl sideOneMap surfaceViewOne (fun _ _ => rfl)
      (MulAut.conj (angleWord (M.braidTrack 2))⁻¹) ?_
      (MulAut.conj (angleWord (M.node hp 2))⁻¹) r₁ r₂ ?_,
    side ho isSmoothHandlebody_sideTwo frontier_sideTwo outerMap surfaceViewTwo (fun _ _ => rfl)
      1 ?_ 1 r₁' r₂' ?_⟩
  · rw [readingOn_viewOne, hturn, hA0, hB, SporadicData.knotWord, hiline, map_mul, map_zpow]
    simp only [MulAut.conj_apply]
    group
  · rw [r₃ surfaceViewOne, reading_viewOne seg, readingOn_viewOne, readingOn_viewOne,
      readingOn_viewOne, hturn, h.linePoint_crossing hlam hlam', hB, SporadicData.knotWord,
      hiline, ← map_zpow]
    simp only [MulAut.conj_apply]
    group
  · rw [readingOn_viewTwo, hB', SporadicData.knotWord, MulAut.one_apply, ← holine 0 h0]
    rfl
  · rw [r₃ surfaceViewTwo, reading_viewTwo seg,
      chartReading_above (i := 2) seg (fun v => by
        show ((2 : ℤ) : ℝ) ∈ _
        norm_num) (by simp [node]) (by simp [linePoint]),
      readingOn_viewTwo, readingOn_viewTwo, readingOn_viewTwo,
      h.chartReading_return hlam hlam' (by rw [hlamdef]; linarith), hB', map_one,
      MulAut.one_apply, MulAut.one_apply]
    show _ = outer.line * outer.twist ^ j
    rw [← holine lam hlam]
    rfl

end Model

end FloerLinks.Greene.Sporadic

end
