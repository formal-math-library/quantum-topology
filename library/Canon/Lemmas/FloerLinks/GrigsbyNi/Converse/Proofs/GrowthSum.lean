/-
The double curve sum of linear sheets is a linear sheet of thinner tubes.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthFade
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthReduced
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthSide
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.GeneralPosition
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SheetMul
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SideMap
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface

/-!
# Sums of linear sheets

Two linear sheets with independent slopes on every torus are put in general position and reduced
away from the edge; they are then reduced, as the second turns steadily along the first on every
torus.  Their resolution has the sum of the Euler bounds, and faded out inside the tubes it is
linear, with the sum of the slopes, in thinner tubes.

## Main results

* `FloerLinks.GrigsbyNi.IsLinearSheet.exists_add`
* `FloerLinks.GrigsbyNi.IsLinearSheet.exists_add_nsmul`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {m : ℕ} {L : Link (𝓡 3) SphereThree m}

/-- Tubes made thinner twice are made thinner once. -/
theorem tubeScale_scale (T : Tube L) {r q : ℝ} (hr : r ≠ 0) (hq : q ≠ 0) :
    (T.scale r hr).scale q hq = T.scale (r * q) (mul_ne_zero hr hq) := by
  have hext : ∀ {S S' : Tube L}, S.toFun = S'.toFun → S = S' := by
    rintro ⟨⟩ ⟨⟩ h
    cases h
    rfl
  refine hext (funext fun i => funext fun p => ?_)
  show T i (p.1, (r : ℂ) * ((q : ℂ) * p.2)) = T i (p.1, ((r * q : ℝ) : ℂ) * p.2)
  rw [Complex.ofReal_mul, mul_assoc]

/-- A turn that is one constant near the edge extends by it beyond the side. -/
theorem exists_extend_const {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h U : N → ℝ} (hh : Continuous h)
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (hc : IsConstNearEdge h U) :
    ∃ (C : ℝ) (V : N → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ V ∧ (∀ x, h x ≤ 0 → V x = C) ∧
      ∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, V y = U y := by
  classical
  obtain ⟨δ, hδ, C, hC⟩ := hc
  set V : N → ℝ := fun x => if 0 ≤ h x then U x else C
  have hnear : ∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, V y = U y := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hh).mem_nhds (show -δ < h x by linarith)] with y hy
    simp only [V]
    split_ifs with h0
    · rfl
    · exact (hC y (abs_lt.2 ⟨hy, by linarith⟩)).symm
  refine ⟨C, V, fun x => ?_, fun x hx => ?_, hnear⟩
  · rcases le_or_gt 0 (h x) with hx | hx
    · exact (hU x).congr_of_eventuallyEq (hnear x hx)
    · refine contMDiffAt_const.congr_of_eventuallyEq (f₁ := V) (f := fun _ => C) ?_
      filter_upwards [(isOpen_lt hh continuous_const).mem_nhds hx] with y hy
      exact if_neg (not_le.2 hy)
  · simp only [V]
    split_ifs with h0
    · exact hC x (by rw [le_antisymm hx h0, abs_zero]; exact hδ)
    · rfl

namespace IsLinearSheet

variable {T : Tube L} {φ ψ : SphereThree → ℂ} {c e c' e' : Fin m → ℤ} {a b : ℕ}

/-- Linear sheets with independent slopes, turned by constants near the edge and reduced inside,
are reduced. -/
theorem isReduced_turn (hφ : IsLinearSheet T φ c e a) (hψ : IsLinearSheet T ψ c' e' b)
    (hdet : ∀ i, c i * e' i ≠ c' i * e i) {P : Piece SphereThree}
    (hh : ∀ i z, ∀ w : ℂ, ‖w‖ < 2 → P.height (T.circleTube i (z, w)) = ‖w‖ ^ 2 - 1)
    (hfar : ∀ x, (∀ i, x ∉ T.circleTube i '' (univ ×ˢ ball 0 2)) → 1 ≤ P.height x)
    [SigmaCompactSpace L.complement] (hN : IsOrientableManifold 3 L.complement)
    {U V : L.complement → ℝ}
    (hU : IsConstNearEdge (fun x : L.complement => P.height (x : SphereThree)) U)
    (hV : IsConstNearEdge (fun x : L.complement => P.height (x : SphereThree)) V)
    (hc : IsCrossing (fun x : L.complement => P.height (x : SphereThree))
      (turn (fun x => φ (x : SphereThree)) U) (turn (fun x => ψ (x : SphereThree)) V))
    (hin : IsReducedInside (fun x : L.complement => P.height (x : SphereThree))
      (turn (fun x => φ (x : SphereThree)) U) (turn (fun x => ψ (x : SphereThree)) V)) :
    IsReduced (fun x : L.complement => P.height (x : SphereThree))
      (turn (fun x => φ (x : SphereThree)) U) (turn (fun x => ψ (x : SphereThree)) V) := by
  obtain ⟨δ, hδ, A, hA⟩ := hU
  obtain ⟨η, hη, B, hB⟩ := hV
  refine isReduced_of_lines hN hc (fun x hx h0 => ?_) hin
  obtain ⟨i, p, ⟨-, hp⟩, hxp⟩ : ∃ i, (x : SphereThree) ∈
      T.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ ({1} : Set ℝ)}) :=
    mem_iUnion.1 ((height_eq_zero_iff T hh hfar _).1 h0)
  have hp1 : ‖p.2‖ = 1 := hp
  have hp0 : p.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [hp1]; exact one_ne_zero)
  have hp2 : ‖p.2‖ < 2 := by rw [hp1]; norm_num
  set D : ℝ := c' i * e i - e' i * c i
  have hD : D ≠ 0 := by
    rw [sub_ne_zero, mul_comm (e' i : ℝ)]
    exact_mod_cast (hdet i).symm
  set v : ℝ × ℝ := (e i / D, -(c i / D))
  have hv : c i * v.1 + e i * v.2 = (0 : ℝ) ∧ c' i * v.1 + e' i * v.2 = (1 : ℝ) := by
    constructor
    · simp only [v]; ring
    · simp only [v]
      rw [mul_neg, ← sub_eq_add_neg, mul_div_assoc', mul_div_assoc', ← sub_div, div_self hD]
  have h0' : P.height (x : SphereThree) = 0 := h0
  have hγ : ∀ t, P.height (lineCurve T i v hp0 t : SphereThree) = 0 := fun t => by
    show P.height (T.circleTube i (lineMove v t p)) = 0
    rw [show lineMove v t p = ((lineMove v t p).1, (lineMove v t p).2) from rfl,
      hh i _ _ (by rwa [norm_lineMove]), norm_lineMove, hp1]
    norm_num
  refine ⟨lineCurve T i v hp0, ((contMDiff_lineMove T i v p).continuous).subtype_mk _,
    Subtype.ext (by simp [lineCurve, hxp]), fun t => ⟨⟨(hγ t).ge, ?_⟩, ?_⟩⟩
  · rw [show (1 : ℂ) = φ (x : SphereThree) * (Circle.exp (2 * π * U x) : ℂ) from hx.2.symm]
    show φ (T.circleTube i (lineMove v t p)) *
      (Circle.exp (2 * π * U (lineCurve T i v hp0 t)) : ℂ) = _
    rw [hA _ (by show |P.height _| < δ; rw [hγ, abs_zero]; exact hδ),
      hA x (by show |P.height _| < δ; rw [h0', abs_zero]; exact hδ),
      hφ.apply_lineMove i hp0 hp2, hxp, hv.1]
    simp
  · show ψ (T.circleTube i (lineMove v t p)) *
      (Circle.exp (2 * π * V (lineCurve T i v hp0 t)) : ℂ) =
        ψ (x : SphereThree) * (Circle.exp (2 * π * V x) : ℂ) * _
    rw [hB _ (by show |P.height _| < η; rw [hγ, abs_zero]; exact hη),
      hB x (by show |P.height _| < η; rw [h0', abs_zero]; exact hη),
      hψ.apply_lineMove i hp0 hp2, hxp, hv.2, one_mul]
    ring

/-- **The sum of two linear sheets.** If their slopes are independent on every torus, there is a
linear sheet of thinner tubes with the sum of the slopes and the sum of the Euler bounds. -/
theorem exists_add (hφ : IsLinearSheet T φ c e a) (hψ : IsLinearSheet T ψ c' e' b)
    (hdet : ∀ i, c i * e' i ≠ c' i * e i) :
    ∃ ρ, IsLinearSheet (T.scale (1 / 4) (by norm_num)) ρ (c + c') (e + e') (a + b) := by
  classical
  obtain ⟨P, hside, hh, hfar, -, -⟩ := Detection.exists_exteriorPiece T
  have : LocallyCompactSpace L.complement := (L.complement).isOpen.locallyCompactSpace
  have : SecondCountableTopology L.complement := TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace L.complement := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨x₀, hx₀⟩ := P.isConnected.nonempty
  have : Nonempty L.complement := ⟨⟨x₀, exterior_subset_complement T (hside.subset hx₀)⟩⟩
  have hN : IsOrientableManifold 3 L.complement :=
    Canon.isOrientableManifold_sphere.of_isOpenEmbedding
      (L.complement).isOpen.isOpenEmbedding_subtypeVal
  set h : L.complement → ℝ := fun x => P.height (x : SphereThree)
  set Φ : L.complement → ℂ := fun x => φ (x : SphereThree)
  set Ψ : L.complement → ℂ := fun x => ψ (x : SphereThree)
  have hΦ : IsSideSheet h Φ := hφ.isSideSheet hside hh hfar
  have hΨ : IsSideSheet h Ψ := hψ.isSideSheet hside hh hfar
  have hb₀ : ∀ {f : SphereThree → ℂ} {k : ℕ}, IsSideSheet h (fun x => f (x : SphereThree)) →
      EulerBound {x | x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ f x = 1} k →
      EulerBound (sheet h fun x => f (x : SphereThree)) k := fun {f k} hf hk =>
    eulerBound_of_val hf.isCompact_sheet (by rw [image_sheet_complement T hside]; exact hk)
  -- general position, then no pieces of positive weight
  obtain ⟨w₀, -, hcross, ⟨e₀⟩⟩ := hΦ.exists_isCrossing hΨ one_pos
  obtain ⟨U, V₀, hUs, hV₀s, hUc, hV₀c, hc, ha, hb, hr, hr'⟩ := exists_reducedInside hN hcross
    (hb₀ hΦ hφ.eulerBound) ((hb₀ hΨ hψ.eulerBound).of_homeomorph hΨ.isCompact_sheet e₀)
  set V : L.complement → ℝ := fun x => w₀ + V₀ x
  have hVs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ V := contMDiff_const.add hV₀s
  have hVc : IsConstNearEdge h V :=
    (show IsConstNearEdge h fun _ => w₀ from ⟨1, one_pos, w₀, fun _ _ => rfl⟩).add hV₀c
  rw [turn_turn] at hc hb hr hr'
  have hred := hφ.isReduced_turn hψ hdet hh hfar hN hUc hVc hc hr
  have hred' := hψ.isReduced_turn hφ (fun i => (hdet i).symm) hh hfar hN hVc hUc hc.symm hr'
  obtain ⟨ε, hε, hres⟩ := hred.exists_eulerBound_resolved hred' hN hc ha hb
  obtain ⟨w, hw0, hwlt⟩ := exists_between (lt_min hε (show (0 : ℝ) < 1 / 40 by norm_num))
  obtain ⟨hwε, hw40⟩ := lt_min_iff.1 hwlt
  have hwin : IsWindow w := ⟨hw0, hw40.le⟩
  obtain ⟨hsheet, hbound⟩ := hres w ⟨hw0, hwε⟩
  -- faded out in the tubes
  have hhc : Continuous h := hΦ.isCompactSide.contMDiff.continuous
  obtain ⟨A, U', hU', hU'0, hU'U⟩ := exists_extend_const hhc hUs hUc
  obtain ⟨B, V', hV', hV'0, hV'V⟩ := exists_extend_const hhc hVs hVc
  set μ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t + 3 / 2)
  have hμs : ContDiff ℝ ∞ μ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  set K : L.complement → ℝ := fun x =>
    U' x + V' x + resolvedTurn w (turn Φ U') (turn Ψ V') x
  set R : L.complement → ℂ := turn (fun x => Φ x * Ψ x) fun x => μ (h x) * K x
  have hΦn : ∀ x, ‖Φ x‖ = 1 := hΦ.norm_eq_one
  have hΨn : ∀ x, ‖Ψ x‖ = 1 := hΨ.norm_eq_one
  have hKs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ K := (hU'.add hV').add
    (contMDiff_resolvedTurn (contMDiff_turn hΦ.contMDiff hU') (contMDiff_turn hΨ.contMDiff hV'))
  have hRs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ R :=
    contMDiff_turn (contDiff_mul.contMDiff.comp (hΦ.contMDiff.prodMk_space hΨ.contMDiff))
      ((hμs.contMDiff.comp hΦ.isCompactSide.contMDiff).mul hKs)
  have hμ1 : ∀ {t : ℝ}, -(1 / 4) ≤ t → μ t = 1 := fun ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hRside : ∀ x, 0 ≤ h x → R =ᶠ[𝓝 x] resolved w (turn Φ U) (turn Ψ V) := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hhc).mem_nhds (show -(1 / 4) < h x by linarith),
      hU'U x hx, hV'V x hx] with y hy h1 h2
    have hKy : μ (h y) * K y = U y + V y + resolvedTurn w (turn Φ U) (turn Ψ V) y := by
      rw [hμ1 (show -(1 / 4) ≤ h y from le_of_lt hy), one_mul]
      simp only [K, resolvedTurn, turn, h1, h2]
    rw [resolved, turn_mul_turn, turn_turn]
    show turn _ _ y = turn _ _ y
    simp only [turn, hKy]
  set ρ : SphereThree → ℂ := fun x =>
    if hx : x ∈ (L.complement : Set SphereThree) then R ⟨x, hx⟩ else 1
  have hρR : ∀ x : L.complement, ρ (x : SphereThree) = R x := fun x => dif_pos x.2
  have hρs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (L.complement : Set SphereThree) := fun x hx => by
    refine ((contMDiffAt_subtype_iff (x := ⟨x, hx⟩)).1 ?_).contMDiffWithinAt
    exact (hRs ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall hρR)
  set κ : ℝ → ℝ := fun t => μ (t ^ 2 - 1)
  have htube : ∀ i, ∀ p : Circle × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ 1 → ρ (T.circleTube i p) =
      φ (T.circleTube i p) * ψ (T.circleTube i p) * (Circle.exp (2 * π * (κ ‖p.2‖ *
        fadeTurn w A B (φ (T.circleTube i p)) (ψ (T.circleTube i p)))) : ℂ) := fun i p hp hp1 => by
    set x : L.complement := ⟨_, circleTube_mem_complement T i hp⟩
    have hx : h x = ‖p.2‖ ^ 2 - 1 := hh i p.1 p.2 (by linarith)
    have hx0 : h x ≤ 0 := by rw [hx]; nlinarith [norm_nonneg p.2]
    rw [hρR x]
    show Φ x * Ψ x * (Circle.exp (2 * π * (μ (h x) * K x)) : ℂ) = _
    rw [hx]
    congr 5
    simp only [K, resolvedTurn, fadeTurn, turn, hU'0 x hx0, hV'0 x hx0, Φ, Ψ, x]
    ring
  have hρn : ∀ x ∈ (L.complement : Set SphereThree), ‖ρ x‖ = 1 := fun x hx => by
    rw [show ρ x = R ⟨x, hx⟩ from hρR ⟨x, hx⟩]
    simp only [R, turn, norm_mul, hΦn, hΨn, Circle.norm_coe, mul_one]
  have hκ : ∀ t, κ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- the lines along which both maps turn at unit speed
  have hD : ∀ i, (c i : ℝ) * e' i - c' i * e i ≠ 0 := fun i => by
    rw [sub_ne_zero]; exact_mod_cast hdet i
  set v : Fin m → ℝ × ℝ := fun i => (((e' i : ℝ) - e i) / ((c i : ℝ) * e' i - c' i * e i),
    ((c i : ℝ) - c' i) / ((c i : ℝ) * e' i - c' i * e i))
  have hv : ∀ i, c i * (v i).1 + e i * (v i).2 = (1 : ℝ) ∧
      c' i * (v i).1 + e' i * (v i).2 = (1 : ℝ) := fun i => by
    constructor <;> simp only [v] <;>
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq (hD i)] <;> ring
  have hline : ∀ i, ∀ p : Circle × ℂ, p.2 ≠ 0 → ‖p.2‖ < 2 → ∀ t,
      φ (T.circleTube i (lineMove (v i) t p)) =
          φ (T.circleTube i p) * (Circle.exp (2 * π * t) : ℂ) ∧
        ψ (T.circleTube i (lineMove (v i) t p)) =
          ψ (T.circleTube i p) * (Circle.exp (2 * π * t) : ℂ) := fun i p h0 h2 t => by
    rw [hφ.apply_lineMove i h0 h2, hψ.apply_lineMove i h0 h2, (hv i).1, (hv i).2, one_mul]
    exact ⟨rfl, rfl⟩
  have hS : {x | x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ ρ x = 1} =
      Subtype.val '' sheet h (resolved w (turn Φ U) (turn Ψ V)) := by
    rw [← image_sheet_complement T hside ρ]
    congr 1
    ext x
    refine and_congr_right fun hx => ?_
    show ρ (x : SphereThree) = 1 ↔ _
    rw [hρR, (hRside x hx).self_of_nhds]
  refine ⟨ρ, hρs, hρn, fun i θ z hz hz2 => ?_, fun x hx h1 => ?_, ?_⟩
  · -- linear in the thinner tubes
    set r : ℝ := 1 / 4
    have hn : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num [r])]
    have hr0 : (r : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (by norm_num [r])) hz
    have hlt : ‖(r : ℂ) * z‖ < 1 / 2 := by rw [hn]; simp only [r]; linarith
    have he : T.scale r (by norm_num [r]) i (θ, z) =
        T.circleTube i (Circle.exp θ, (r : ℂ) * z) := by
      rw [Tube.scale_apply, T.circleTube_exp]
    rw [he, htube i (Circle.exp θ, (r : ℂ) * z) hr0 (by linarith),
      show κ ‖(r : ℂ) * z‖ = 0 from Real.smoothTransition.zero_of_nonpos
        (by nlinarith [norm_nonneg ((r : ℂ) * z)]), zero_mul, mul_zero, Circle.exp_zero,
      Circle.coe_one, mul_one, T.circleTube_exp, hφ.linear i θ _ hr0 (by linarith),
      hψ.linear i θ _ hr0 (by linarith), hn, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (show r ≠ 0 by norm_num [r]))]
    have hz' : z / (‖z‖ : ℂ) ≠ 0 :=
      div_ne_zero hz (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))
    simp only [Pi.add_apply, Int.cast_add, add_mul, Circle.exp_add, Circle.coe_mul,
      zpow_add₀ hz']
    ring
  · -- regular
    rw [exterior_scale T (by norm_num) (by norm_num)] at hx
    rcases hx with hx | hx
    · set y : L.complement := ⟨x, exterior_subset_complement T hx⟩
      have hy0 : 0 ≤ h y := hside.symm.subset hx
      have hy : resolved w (turn Φ U) (turn Ψ V) y = 1 := by
        rw [← (hRside y hy0).self_of_nhds, ← hρR y]; exact h1
      have hat : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (ρ z).im) x :=
        (Complex.imCLM.contMDiff.contMDiffAt.comp _ (hρs.contMDiffAt
          ((L.complement).isOpen.mem_nhds y.2))).mdifferentiableAt (by simp)
      obtain ⟨u, hu⟩ := exists_vector_ne_zero (hsheet.regular y ⟨hy0, hy⟩)
      intro h0
      have h2 := mvfderiv_im_eq_nearTurn hsheet.contMDiff hsheet.norm_eq_one hy u
      have hev : (fun z : L.complement => (ρ (z : SphereThree)).im) =ᶠ[𝓝 y]
          fun z => (resolved w (turn Φ U) (turn Ψ V) z).im :=
        (hRside y hy0).mono fun z hz => by
          show (ρ (z : SphereThree)).im = _
          rw [hρR, hz]
      have h3 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (resolved w (turn Φ U) (turn Ψ V) z).im) y = 0 := by
        rw [← hev.mfderiv_eq]
        exact (mfderiv_complement (fun z => (ρ z).im) y hat).trans h0
      refine hu ((mul_eq_zero.1 (h2.symm.trans ?_)).resolve_left (by positivity))
      exact DFunLike.congr_fun h3 u
    · obtain ⟨i, p, ⟨-, hp, hp1⟩, rfl⟩ := mem_iUnion.1 hx
      have hp0 : p.2 ≠ 0 := norm_pos_iff.1 ((show (0 : ℝ) < 1 / 4 by norm_num).trans_le hp)
      have hp2 : ‖p.2‖ < 2 := by linarith
      set z := φ (T.circleTube i p)
      set y := ψ (T.circleTube i p)
      set μ₀ := κ ‖p.2‖
      have hmem := circleTube_mem_complement T i hp0
      have hzy : z * y * (Circle.exp (2 * π * (μ₀ * fadeTurn w A B z y)) : ℂ) = 1 :=
        (htube i p hp0 hp1).symm.trans h1
      set f : ℝ → ℝ := fun t => 2 * t + μ₀ * fadeTurn w A B (z * (Circle.exp (2 * π * t) : ℂ))
        (y * (Circle.exp (2 * π * t) : ℂ)) - μ₀ * fadeTurn w A B z y
      obtain ⟨hd, -, hpos⟩ := fade_rises hwin (hφ.norm_eq_one _ hmem) (hψ.norm_eq_one _ hmem)
        (hκ _) hzy (f := f) (fun _ => rfl) 0
      have hf0 : f 0 = 0 := by simp [f]
      have hγ : T.circleTube i (lineMove (v i) 0 p) = T.circleTube i p := by rw [lineMove_zero]
      rw [← hγ] at h1 ⊢
      refine mfderiv_im_ne_zero_of_curve (f := f) ?_
        ((contMDiff_lineMove T i (v i) p).mdifferentiableAt (by simp))
        (Eventually.of_forall fun t => ?_) hd.hasDerivAt (hpos hf0).ne' h1
      · rw [hγ]
        exact (Complex.imCLM.contMDiff.contMDiffAt.comp _ (hρs.contMDiffAt
          ((L.complement).isOpen.mem_nhds hmem))).mdifferentiableAt (by simp)
      · obtain ⟨e1, e2⟩ := hline i p hp0 hp2 t
        rw [htube i _ (norm_ne_zero_iff.1 (by rw [norm_lineMove]; exact norm_ne_zero_iff.2 hp0))
          (by rw [norm_lineMove]; exact hp1), e1, e2, norm_lineMove]
        simp only [f]
        generalize fadeTurn w A B (z * (Circle.exp (2 * π * t) : ℂ))
          (y * (Circle.exp (2 * π * t) : ℂ)) = Q
        conv_rhs => rw [← mul_one (Circle.exp _ : ℂ), ← hzy]
        rw [show 2 * t + μ₀ * Q - μ₀ * fadeTurn w A B z y =
          t + t + μ₀ * Q + -(μ₀ * fadeTurn w A B z y) by ring]
        simp only [mul_add, mul_neg, Circle.exp_add, Circle.exp_neg, Circle.coe_mul, Circle.coe_inv]
        field_simp [Circle.coe_ne_zero]
        simp only [z, y, μ₀]
        ring_nf
  · -- the layer slides to the torus
    obtain ⟨q, hqc, hq⟩ := exists_fade_crossing hwin A B
    set rad : ℝ × (Circle × ℂ) → ℝ := fun x => (1 - x.1) * ‖x.2.2‖ + x.1
    set pt : ℝ × (Circle × ℂ) → Circle × ℂ := fun x =>
      (x.2.1, ((rad x / ‖x.2.2‖ : ℝ) : ℂ) * x.2.2)
    set tm : Fin m → ℝ × (Circle × ℂ) → ℝ := fun i x =>
      q (κ ‖x.2.2‖, κ (rad x), φ (T.circleTube i x.2), ψ (T.circleTube i x.2))
    have hsheet' : ∀ i, ∀ p : Circle × ℂ, 1 / 4 ≤ ‖p.2‖ → ‖p.2‖ ≤ 1 →
        ρ (T.circleTube i p) = 1 → p.2 ≠ 0 ∧ ‖φ (T.circleTube i p)‖ = 1 ∧
          ‖ψ (T.circleTube i p)‖ = 1 ∧ φ (T.circleTube i p) * ψ (T.circleTube i p) *
            (Circle.exp (2 * π * (κ ‖p.2‖ * fadeTurn w A B (φ (T.circleTube i p))
              (ψ (T.circleTube i p)))) : ℂ) = 1 := fun i p hp hp1 h1 => by
      have hp0 : p.2 ≠ 0 := norm_pos_iff.1 ((show (0 : ℝ) < 1 / 4 by norm_num).trans_le hp)
      exact ⟨hp0, hφ.norm_eq_one _ (circleTube_mem_complement T i hp0),
        hψ.norm_eq_one _ (circleTube_mem_complement T i hp0), (htube i p hp0 hp1).symm.trans h1⟩
    have hrad : ∀ {s : ℝ} {p : Circle × ℂ}, s ∈ Icc (0 : ℝ) 1 → 1 / 4 ≤ ‖p.2‖ → ‖p.2‖ ≤ 1 →
        0 < rad (s, p) / ‖p.2‖ ∧ ‖(pt (s, p)).2‖ = rad (s, p) ∧ rad (s, p) ≤ 1 := by
      intro s p hs hp hp1
      have h4 : 1 / 4 ≤ rad (s, p) := by simp only [rad]; nlinarith [hs.1, hs.2]
      have h5 : 0 < rad (s, p) / ‖p.2‖ := div_pos (by linarith) (by linarith)
      refine ⟨h5, ?_, by simp only [rad]; nlinarith [hs.1, hs.2]⟩
      show ‖((rad (s, p) / ‖p.2‖ : ℝ) : ℂ) * p.2‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h5.le,
        div_mul_cancel₀ _ (show ‖p.2‖ ≠ 0 by linarith)]
    refine eulerBound_scale T (by norm_num) (by norm_num) hρs.continuousOn
      (mv := fun i x => lineMove (v i) (tm i x) (pt x)) (fun i => ?_)
      (fun i s hs p hp hp1 h1 => ?_) (fun i s hs p hp hp1 h1 h2 => ?_)
      (hS ▸ eulerBound_image_val hbound)
    · set S := Icc (0 : ℝ) 1 ×ˢ {p : Circle × ℂ | 1 / 4 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1 ∧
        ρ (T.circleTube i p) = 1}
      have hrc : ContinuousOn rad S := by fun_prop
      have hκc : Continuous κ := hμs.continuous.comp (by fun_prop)
      have hval : ∀ {f : SphereThree → ℂ}, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f
          (L.complement : Set SphereThree) → ContinuousOn (fun x => f (T.circleTube i x.2)) S :=
        fun hf => hf.continuousOn.comp
          ((T.isOpenEmbedding_circleTube i).continuous.comp continuous_snd).continuousOn
          fun x hx => circleTube_mem_complement T i (hsheet' i x.2 hx.2.1 hx.2.2.1 hx.2.2.2).1
      have htm : ContinuousOn (tm i) S := hqc.comp
        ((hκc.comp continuous_snd.snd.norm).continuousOn.prodMk ((hκc.comp_continuousOn hrc).prodMk
          ((hval hφ.contMDiffOn).prodMk (hval hψ.contMDiffOn))))
        fun x hx => by
          obtain ⟨-, h1, h2, h3⟩ := hsheet' i x.2 hx.2.1 hx.2.2.1 hx.2.2.2
          exact ⟨hκ _, h1, h2, h3⟩
      have hptc : ContinuousOn pt S := continuous_snd.fst.continuousOn.prodMk
        ((Complex.continuous_ofReal.comp_continuousOn (hrc.div
          continuous_snd.snd.norm.continuousOn fun x hx => by linarith [hx.2.1])).mul
          continuous_snd.snd.continuousOn)
      have hlm : Continuous fun x : ℝ × (Circle × ℂ) => lineMove (v i) x.1 x.2 := by
        unfold lineMove; fun_prop
      exact hlm.comp_continuousOn (htm.prodMk hptc)
    · obtain ⟨hp0, hz, hy, hzy⟩ := hsheet' i p hp hp1 h1
      obtain ⟨hpos, hn, hle⟩ := hrad hs hp hp1
      refine ⟨by rw [norm_lineMove, hn], ?_⟩
      have hpt0 : (pt (s, p)).2 ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') hp0
      obtain ⟨e1, e2⟩ := hline i (pt (s, p)) hpt0 (by rw [hn]; linarith) (tm i (s, p))
      have hr2 : rad (s, p) / ‖p.2‖ * ‖p.2‖ < 2 := by
        rw [div_mul_cancel₀ _ (show ‖p.2‖ ≠ 0 by linarith)]; linarith
      rw [htube i _ (norm_ne_zero_iff.1 (by rw [norm_lineMove]; exact norm_ne_zero_iff.2 hpt0))
        (by rw [norm_lineMove, hn]; exact hle), e1, e2, norm_lineMove, hn,
        show φ (T.circleTube i (pt (s, p))) = φ (T.circleTube i p) from
          hφ.apply_radial i hp0 (by linarith) hpos hr2,
        show ψ (T.circleTube i (pt (s, p))) = ψ (T.circleTube i p) from
          hψ.apply_radial i hp0 (by linarith) hpos hr2]
      exact (hq _ (κ (rad (s, p))) _ _ (hκ _) hz hy hzy).1
    · obtain ⟨hp0, hz, hy, hzy⟩ := hsheet' i p hp hp1 h1
      have hre : rad (s, p) = ‖p.2‖ := by
        rcases h2 with rfl | h2
        · simp [rad]
        · simp only [rad, h2]; ring
      have ht : tm i (s, p) = 0 := (hq _ (κ (rad (s, p))) _ _ (hκ _) hz hy hzy).2 (by rw [hre])
      show lineMove (v i) (tm i (s, p)) (pt (s, p)) = p
      rw [ht, lineMove_zero]
      simp only [pt, hre, div_self (show ‖p.2‖ ≠ 0 by linarith), Complex.ofReal_one, one_mul]

/-- **Repeated sums.** `j` sums with one linear sheet. -/
theorem exists_add_nsmul (hφ : IsLinearSheet T φ c e a) (hψ : IsLinearSheet T ψ c' e' b)
    (hdet : ∀ i, c i * e' i ≠ c' i * e i) (j : ℕ) :
    ∃ (r : ℝ) (hr : 0 < r), r ≤ 1 ∧
      ∃ ρ, IsLinearSheet (T.scale r hr.ne') ρ (c + j • c') (e + j • e') (a + j * b) := by
  induction j with
  | zero => exact ⟨1, one_pos, le_rfl, φ, by simpa using hφ.scale one_pos le_rfl⟩
  | succ j ih =>
    obtain ⟨r, hr, hr1, ρ, hρ⟩ := ih
    obtain ⟨σ, hσ⟩ := hρ.exists_add (hψ.scale hr hr1) fun i he => hdet i (by
      simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at he
      linear_combination he)
    rw [tubeScale_scale] at hσ
    refine ⟨r * (1 / 4), by positivity, by linarith, σ, ?_⟩
    convert hσ using 1 <;> first
      | (funext i; simp only [Pi.add_apply, Pi.smul_apply, succ_nsmul]; ring)
      | ring

end IsLinearSheet

end FloerLinks.GrigsbyNi

end
