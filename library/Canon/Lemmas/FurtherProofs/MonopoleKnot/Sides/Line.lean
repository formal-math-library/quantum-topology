/-
Lines next to the sutured manifold along which the angle of a closure turns.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Turn

/-!
# Lines around a sutured manifold

In a closure the lines along which the angle turns pass by `M`.  Next to `M` the depth along such a
line is `W sin θ`, where `-2 θ` is the angle.  So a line enters `M` beyond `R₋` and leaves it beyond
`R₊`, and it touches the pieces of `M` over the sutures.

## Main results

* `MonopoleKnot.Sides.exists_isLine`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Complex (exp I)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- The saturated coordinate has the sign of the coordinate. -/
theorem sign_saturate (t : ℝ) : SignType.sign (Sutured.Profile.saturate t) = SignType.sign t := by
  rcases le_or_gt |t| (3 / 2) with h | h
  · rw [Sutured.Profile.saturate_of_abs_le h]
  rcases lt_abs.1 h with h | h
  · rw [sign_pos (a := t) (by linarith),
      sign_pos (by linarith [Sutured.Profile.three_halves_le_saturate h.le])]
  · rw [sign_neg (a := t) (by linarith), sign_neg (by
      linarith [Sutured.Profile.saturate_le_neg_three_halves (t := t) (by linarith)])]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M}

section Ends

variable {ε : ℝ} {P : Set M}

/-- The depth of an end is proportional to the sine of its parameter. -/
theorem exists_sideCoord_fst (hP : γ.IsSide ε P) (y : (𝓡∂ 3).boundary M) :
    ∃ W > 0, ∀ s, (sideCoord γ ε (s, y)).1 = W * Real.sin s := by
  by_cases h : ∃ i p, 0 < p.2 ∧ join γ ε i p = y
  · obtain ⟨i, p, hp, rfl⟩ := h
    exact ⟨width p.2, width_pos hp, fun s => by rw [sideCoord_join hP i hp]; rfl⟩
  · exact ⟨1, one_pos, fun s => by
      rw [sideCoord_far hP fun i p hp _ e => h ⟨i, p, hp, e⟩, one_mul]⟩

/-- Over a side the coordinate across the annuli has the sign of the side. -/
theorem sign_sideCoord_snd (K : BoundaryCollar M) (hP : γ.IsSide ε P)
    (hP' : ∀ y ∈ sideOpen γ P, SignType.sign (γ.boundaryCoordinate y) = SignType.sign ε)
    {y : (𝓡∂ 3).boundary M} (hy : y ∈ sideOpen γ P) {s : ℝ} (hs : s ∈ Ioo 0 (π / 2)) :
    SignType.sign (γ.boundaryCoordinate (sideCoord γ ε (s, y)).2) = SignType.sign ε := by
  obtain ⟨v, hv, hv0, -, hc⟩ := exists_sideMap_eq_lift K hP hy hs
  have hpos := (sideCoord_fst hP (y := y) (s := s) ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).1 hs.1
  rw [show sideCoord γ ε (s, y) = v from K.injOn_lift hpos.le hv0.le hv]
  rcases hc with ⟨i, z, t, ht, e, -⟩ | ⟨rfl, -⟩
  · rw [← e, γ.boundaryCoordinate_apply, sign_saturate]
    rcases mul_self_eq_one_iff.1 hP.sq_eq_one with rfl | rfl
    · rw [sign_pos (a := t) (by linarith), sign_pos one_pos]
    · rw [sign_neg (a := t) (by linarith), sign_neg (by norm_num)]
  · exact hP' y hy

end Ends

/-- On `R₊` the coordinate across the annuli is at least `1`, and on `R₋` at most `-1`. -/
theorem boundaryCoordinate_bounds (y : (𝓡∂ 3).boundary M) :
    ((y : M) ∈ γ.rPlus → 1 ≤ γ.boundaryCoordinate y) ∧
      ((y : M) ∈ γ.rMinus → γ.boundaryCoordinate y ≤ -1) := by
  by_cases h : ∃ (i : Fin γ.numAnnuli) (p : Circle × ℝ), γ.collarToBoundary i p = y
  · obtain ⟨i, p, rfl⟩ := h
    rw [γ.boundaryCoordinate_apply]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · rcases ((γ.mem_rPlus_iff i p).1 hy).eq_or_lt with h | h
      · rw [← h, Sutured.Profile.saturate_of_abs_le (by norm_num)]
      · exact (Sutured.Profile.one_lt_saturate_iff.2 h).le
    · rcases ((γ.mem_rMinus_iff i p).1 hy).eq_or_lt with h | h
      · rw [h, Sutured.Profile.saturate_of_abs_le (by norm_num)]
      · exact (Sutured.Profile.saturate_lt_neg_one_iff.2 h).le
  · rw [SuturedManifold.boundaryCoordinate, dif_neg h]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · rw [if_pos hy]
      exact one_le_two
    · rw [if_neg fun hy' => γ.disjoint_rPlus_rMinus.ne_of_mem hy' hy rfl]
      norm_num

variable {B : Bulk K γ d} {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} (S : Seam B E E' h)

/-- The line `κ` passes through the point at the depth `x` over `m`.  The depth along it is
`W sin (θ - t)`, and the angle is `2 (t - θ)`. -/
structure IsLine (x : ℝ) (m : (𝓡∂ 3).boundary M) (κ : ℝ → S.Y) (W θ : ℝ) : Prop where
  pos : 0 < W
  mem_Ioo : θ ∈ Ioo 0 π
  mul_sin : W * Real.sin θ = x
  contMDiffAt : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ κ 0
  apply_zero : κ 0 = S.jW (B.jA (K.lift (x, m)))
  eventually_exists : ∀ᶠ t in 𝓝 0, ∃ m', κ t = S.jW (B.jA (K.lift (W * Real.sin (θ - t), m')))
  eventually_turn : ∀ᶠ t in 𝓝 0, turn S (κ t) = exp ((2 * (t - θ) : ℝ) * I)
  sign_cos : SignType.sign (Real.cos θ) = SignType.sign (γ.boundaryCoordinate m)

/-- The angle at the point of a line. -/
theorem IsLine.im_turn {S : Seam B E E' h} {x : ℝ} {m : (𝓡∂ 3).boundary M} {κ : ℝ → S.Y}
    {W θ : ℝ} (hL : IsLine S x m κ W θ) :
    (turn S (κ 0)).im = -(2 * Real.sin θ * Real.cos θ) := by
  rw [hL.eventually_turn.self_of_nhds, Complex.exp_ofReal_mul_I_im,
    show 2 * (0 - θ) = -(2 * θ) by ring, Real.sin_neg, Real.sin_two_mul]

/-- Lines in the product piece. -/
theorem exists_isLine_of_jB {x : ℝ} (hx : 0 < x) {m : (𝓡∂ 3).boundary M}
    {q : Surface.standard g × ℝ} (hq : q ∈ d.slab) (e : B.jA (K.lift (x, m)) = B.jB q) :
    ∃ κ W θ, IsLine S x m κ W θ := by
  obtain ⟨i, ⟨z, r⟩, hr, hq1, hm⟩ := (B.eq_iff _ (K.lift_mem_interior hx) q hq).1 e
  obtain ⟨q, θ⟩ := q
  have hθ : θ ∈ Ioo 0 π := hq.2
  have hv := K.injOn_lift (x₂ := (x, m)) (elliptic_fst_pos hr.1 hθ).le hx.le hm
  obtain ⟨h1, h2⟩ := Prod.mk.inj hv
  have hev : ∀ᶠ t : ℝ in 𝓝 0, θ - t ∈ Ioo 0 π :=
    (continuous_const.sub continuous_id).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show θ - id 0 ∈ Ioo 0 π by rwa [id, sub_zero]))
  refine ⟨fun t => S.jW (B.jB (q, θ - t)), Real.sinh r, θ, Real.sinh_pos_iff.2 hr.1, hθ, h1, ?_,
    by rw [sub_zero, e], ?_, ?_, ?_⟩
  · refine ((B.isLocalDiffeomorphAt_jB (q, θ) hq).comp _ _
      (S.isLocalDiffeomorph_jW _)).contMDiffAt.comp_of_eq ?_ (by rw [sub_zero])
    exact contMDiffAt_const.prodMk (contDiff_const.sub contDiff_id).contMDiff.contMDiffAt
  · filter_upwards [hev] with t ht
    exact ⟨γ.collarToBoundary i (z, Real.cosh r * Real.cos (θ - t)), congrArg S.jW
      ((B.eq_iff _ (K.lift_mem_interior (elliptic_fst_pos hr.1 ht)) (q, θ - t)
        ⟨hq.1, ht⟩).2 ⟨i, (z, r), hr, hq1, rfl⟩).symm⟩
  · filter_upwards [hev] with t ht
    rw [turn_jB S (q := (q, θ - t)) ⟨hq.1, ht⟩]
    congr 3
    ring
  · rw [← h2, γ.boundaryCoordinate_apply, sign_saturate]
    change _ = SignType.sign (Real.cosh r * Real.cos θ)
    rw [sign_mul, sign_pos (Real.cosh_pos r), one_mul]

/-- Lines in an end. -/
theorem exists_isLine_of_endMap {ε : ℝ} {P : Set M} (hP : γ.IsSide ε P)
    (hP' : ∀ y ∈ sideOpen γ P, SignType.sign (γ.boundaryCoordinate y) = SignType.sign ε)
    (F : EndSurface γ ε P d) (hF : ∀ s ∈ Ioo 0 (π / 2), ∀ x,
      turn S (S.jW (endMap B F (s, x))) = exp ((-2 * angle ε s : ℝ) * I)) {x : ℝ} (hx : 0 < x)
    {m : (𝓡∂ 3).boundary M} {s : ℝ} (hs : s ∈ Ioo 0 (π / 2)) {a : F.S}
    (e : B.jA (K.lift (x, m)) = endMap B F (s, a)) : ∃ κ W θ, IsLine S x m κ W θ := by
  have hε := hP.sq_eq_one
  rcases F.cover a with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩
  swap
  · exact exists_isLine_of_jB S hx ⟨hq, angle_mem hε hs⟩ (e.trans (endMap_kB B F hP hq hs))
  have hpos : ∀ {s}, s ∈ Ioo 0 (π / 2) → 0 < (sideCoord γ ε (s, y)).1 := fun {s} hs =>
    (sideCoord_fst hP (y := y) (s := s) ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).1 hs.1
  have hsin : ∀ s, Real.sin (angle ε s) = Real.sin s := fun s => by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
  have hcos : ∀ s, Real.cos (angle ε s) = ε * Real.cos s := fun s => by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp
  have hang : ∀ t, angle ε (s - ε * t) = angle ε s - t := fun t => by
    simp only [angle]
    linear_combination -t * hε
  have hv : (x, m) = sideCoord γ ε (s, y) := K.injOn_lift (x₁ := (x, m)) hx.le (hpos hs).le
    (B.injOn_jA (K.lift_mem_interior hx) (sideMap_mem_interior K hP hy hs)
      (e.trans (endMap_kA B F hy s)))
  obtain ⟨W, hW, hWs⟩ := exists_sideCoord_fst hP y
  have hev : ∀ᶠ t : ℝ in 𝓝 0, s - ε * t ∈ Ioo 0 (π / 2) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show s - ε * id 0 ∈ Ioo 0 (π / 2) by rwa [id, mul_zero, sub_zero]))
  refine ⟨fun t => S.jW (endMap B F (s - ε * t, F.kA y)), W, angle ε s, hW, angle_mem hε hs, ?_, ?_,
    by rw [mul_zero, sub_zero, e], ?_, ?_, ?_⟩
  · rw [hsin, ← hWs, ← hv]
  · refine ((isLocalDiffeomorphAt_endMap B F hP hs (F.kA y)).comp _ _
      (S.isLocalDiffeomorph_jW _)).contMDiffAt.comp_of_eq ?_ (by rw [mul_zero, sub_zero])
    exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt.prodMk
      contMDiffAt_const
  · filter_upwards [hev] with t ht
    refine ⟨(sideCoord γ ε (s - ε * t, y)).2, congrArg S.jW ((endMap_kA B F hy _).trans ?_)⟩
    rw [← hang, hsin, ← hWs]
    rfl
  · filter_upwards [hev] with t ht
    rw [hF _ ht, hang]
    congr 3
    ring
  · have h1 := sign_sideCoord_snd K hP hP' hy hs
    rw [← hv] at h1
    rw [h1, hcos, sign_mul, sign_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos],
      hs.2⟩), mul_one]

/-- **Lines next to `M`.**  The points of the band and of the product piece in `M` are on lines. -/
theorem exists_isLine {x : ℝ} (hx : 0 < x) {m : (𝓡∂ 3).boundary M}
    (ho : S.jW (B.jA (K.lift (x, m))) ∈ outer S) : ∃ κ W θ, IsLine S x m κ W θ := by
  have hinj := S.isOpenEmbedding_jW.injective
  rcases ho with ⟨⟨u, a⟩, hu, e⟩ | ⟨q, hq, e⟩
  swap
  · exact exists_isLine_of_jB S hx hq (hinj e.symm)
  have hu' := mem_bandOpens.1 hu
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · refine exists_isLine_of_endMap S γ.isSide_rPlus (fun y hy => ?_) E (fun s hs a => ?_) hx
      (s := -u) ⟨neg_pos.2 h0, by linarith [hu'.1]⟩ (a := a) (hinj ?_)
    · rw [sign_pos (one_pos.trans_le ((boundaryCoordinate_bounds y).1 hy.1)), sign_pos one_pos]
    · rw [← S.jS_neg s hs, turn_jS S (mem_bandOpens.2 ⟨neg_lt_neg hs.2, by
        linarith [hs.1, Real.pi_pos]⟩), angle_one, mul_neg, neg_mul]
    · rw [← S.jS_neg (-u) ⟨neg_pos.2 h0, by linarith [hu'.1]⟩, neg_neg, e]
  · exact absurd e (S.jS_zero_ne _ _)
  · refine exists_isLine_of_endMap S γ.isSide_rMinus (fun y hy => ?_) E' (fun s hs a => ?_) hx
      (s := u) ⟨h0, hu'.2⟩ (a := h a) (hinj ?_)
    · rw [sign_neg (((boundaryCoordinate_bounds y).2 hy.1).trans_lt (by norm_num)),
        sign_neg (by norm_num)]
    · obtain ⟨a, rfl⟩ := h.surjective a
      refine (congrArg (turn S) (S.jS_pos s hs a).symm).trans ?_
      rw [turn_jS S (mem_bandOpens.2 ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩), angle_neg_one,
        show ((-2 * (π - s) : ℝ) : ℂ) * I = (2 * s : ℝ) * I - 2 * π * I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    · rw [← S.jS_pos u ⟨h0, hu'.2⟩, e]

end FurtherProofs.MonopoleKnot.Sides
