/-
Crossings moved along the left walls to their places.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Normal
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Window

/-!
# The crossings in position

Crossings in normal form move along the left walls while their paths keep apart.  First their
abscissas are made distinct, then their phases small and distinct, then all go to the abscissa of
the window below the circle of the oval.  A margin of the first coordinate keeps the other points
over the rows off the small phases.

## Main definitions

* `HandleCalculus.Calculus.windowAbscissa`, `HandleCalculus.Calculus.IsWallPoint`,
  `HandleCalculus.Calculus.HasMargin`.

## Main results

* `HandleCalculus.Calculus.HasCrossings.exists_shifted`,
  `HandleCalculus.Calculus.HasCrossings.exists_positioned`.
-/

noncomputable section

open Set Metric Function Module Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d n : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
  {η θ : ℝ} {D : CrossingData k d n} {K K' : Fin d → ℝ × ℂ → Y.carrier}
  {e κ : Fin n → ℝ} {p : Fin n → ℝ × ℂ}

/-- The abscissa of the strands in the windows. -/
def windowAbscissa : ℝ := 9 / 20 * squashReal (-3)

/-- The abscissa of the windows lies beyond the holes, within the disc. -/
theorem windowAbscissa_mem : windowAbscissa ∈ Ioo (-(9 / 20) : ℝ) (-(81 / 200)) := by
  have h1 := squashReal_lt_of_le (show (-3 : ℝ) ≤ -(11 / 4) by norm_num)
  have h2 := (abs_lt.1 (abs_squashReal_lt_one (-3))).1
  constructor <;> rw [windowAbscissa] <;> linarith

/-- A place on the wall of a row, off the holes. -/
def IsWallPoint (k : ℕ) (l : Fin k) (w : ℂ) : Prop :=
  w ∈ levelDomain k ∧ w.im = rowHeight k l ∧ w.re ≤ -(1 / 8)

/-- The places on a wall form a segment. -/
theorem IsWallPoint.segment {l : Fin k} {w w' : ℂ} (hw : IsWallPoint k l w)
    (hw' : IsWallPoint k l w') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsWallPoint k l (w + u • (w' - w)) := by
  obtain ⟨hr0, hr⟩ := holeRadius_mem k
  have him : (w + u • (w' - w)).im = rowHeight k l := by
    simp [hw.2.1, hw'.2.1]
  have hre : (w + u • (w' - w)).re = (1 - u) * w.re + u * w'.re := by
    simp
    ring
  refine ⟨⟨?_, fun i => ?_⟩, him, ?_⟩
  · simpa using (convex_ball (0 : ℂ) (1 / 2)).add_smul_sub_mem
      (show w ∈ ball (0 : ℂ) (1 / 2) by simpa using hw.1.1) (by simpa using hw'.1.1) hu
  · obtain ⟨a, l', ha, hc⟩ := pairCentre_eq i
    have hsq : ∀ v : ℂ, ‖v - pairCentre k i‖ ^ 2 =
        (v.re - a) ^ 2 + (v.im - rowHeight k l') ^ 2 := fun v => by
      rw [Complex.sq_norm, Complex.normSq_apply, hc]
      simp [sq]
    rw [hsq, him, hre]
    by_cases hl : l = l'
    · subst hl
      have h1 := hw.1.2 i
      have h2 := hw'.1.2 i
      rw [hsq, hw.2.1, sub_self, zero_pow two_ne_zero, add_zero] at h1
      rw [hsq, hw'.2.1, sub_self, zero_pow two_ne_zero, add_zero] at h2
      have hb : ∀ x : ℝ, x ≤ -(1 / 8) → holeRadius k ^ 2 / 4 < (x - a) ^ 2 →
          x < a - holeRadius k / 2 := fun x hx hh => by
        rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · nlinarith
        · linarith
      have h3 := hb _ hw.2.2 h1
      have h4 := hb _ hw'.2.2 h2
      have h5 : (1 - u) * w.re + u * w'.re < a - holeRadius k / 2 := by
        rcases eq_or_lt_of_le hu.1 with h0 | h0
        · simpa [← h0] using h3
        · nlinarith [hu.2]
      nlinarith
    · have hg := rowGap_le_abs_sub hl
      have hgr : holeRadius k = rowGap k / 8 := rfl
      nlinarith [sq_abs (rowHeight k l - rowHeight k l'), (rowGap_mem k).1,
        sq_nonneg ((1 - u) * w.re + u * w'.re - a)]
  · rw [hre]
    nlinarith [hw.2.2, hw'.2.2, hu.1, hu.2]

/-- The middle of a window is at a place on its wall. -/
theorem HasCrossings.isWallPoint (hK : HasCrossings k A ψ β j η D K) (c : Fin n) :
    IsWallPoint k (D.row c) (D.point c 0).2 :=
  ⟨(hK.eq_point c 0 (zero_mem_windowBox hK.eta_pos)).1, hK.point_zero c⟩

/-- Over the rows the points other than the crossings keep a margin from the real axis. -/
def HasMargin (k : ℕ) (j : Y.carrier → E4) (θ : ℝ) (D : CrossingData k d n)
    (K : Fin d → ℝ × ℂ → Y.carrier) : Prop :=
  ∀ i s l, (secondCoord (j (K i (s, 0)))).im = rowHeight k l →
    θ * ‖firstCoord (j (K i (s, 0)))‖ < |(firstCoord (j (K i (s, 0)))).im| ∨
      ∃ c, ∃ z : ℤ, D.comp c = i ∧ D.row c = l ∧ s = D.mid c + z * (2 * π)

/-- **The margin.**  Crossings in normal form leave a margin. -/
theorem HasCrossings.exists_margin (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hκ : ∀ c, 0 < κ c) (he : ∀ c, e c = 1 ∨ e c = -1)
    (hpoint : ∀ c, D.point c = normalPoint (p c) (e c) (κ c)) :
    ∃ θ₀ > (0 : ℝ), HasMargin k j θ₀ D K := by
  have hη := hK.eta_pos
  obtain ⟨r, hr, hrη, hrκ⟩ : ∃ r > (0 : ℝ), r < η ∧ ∀ c, r * κ c < rowGap k := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, r * κ c < rowGap k := Filter.eventually_all.2 fun c => by
      filter_upwards [Ioo_mem_nhdsGT (div_pos (rowGap_mem k).1 (hκ c))] with r hr
      exact (lt_div_iff₀ (hκ c)).1 hr.2
    obtain ⟨r, hr1, hr2⟩ := (h1.and (Ioo_mem_nhdsGT hη)).exists
    exact ⟨r, hr2.1, hr2.2, hr1⟩
  set W : Windows d n :=
    { comp := D.comp, mid := D.mid, inner := fun _ => r, outer := fun _ => η
      inner_pos := fun _ => hr, inner_lt := fun _ => hrη
      separated := fun c c' z hc hz => hK.separated c c' z hc (by linarith) }
  set y : Fin d → ℝ → ℝ := fun i s => (secondCoord (j (K i (s, 0)))).im
  set q : Fin d → ℝ → ℂ := fun i s => firstCoord (j (K i (s, 0)))
  have hcore : ∀ i, Continuous fun s => j (K i (s, 0)) := fun i =>
    h.isLevelCopy.1.continuous.comp
      ((hK.isCores.contMDiff i).continuous.comp (continuous_id.prodMk continuous_const))
  have hy : ∀ i, Continuous (y i) := fun i => Complex.continuous_im.comp
    (Kirby.Straightening.contDiff_secondCoord.continuous.comp (hcore i))
  have hq : ∀ i, Continuous (q i) := fun i =>
    Kirby.Straightening.contDiff_firstCoord.continuous.comp (hcore i)
  -- the only rows in the windows are those of the middles
  have hin : ∀ c t (z : ℤ) l, |t| < r → y (D.comp c) (D.mid c + t + z * (2 * π)) = rowHeight k l →
      t = 0 ∧ D.row c = l := by
    intro c t z l ht hl
    have hbox : ((t, 0) : ℝ × ℂ) ∈ windowBox η := ⟨ht.trans hrη, by simpa using hη⟩
    have h1 := (hK.eq_point c _ hbox).2
    simp only [y, Cerf.apply_add_int (hK.isCores.periodic _)] at hl
    rw [h1, h.secondCoord_levelPoint (hK.eq_point c _ hbox).1] at hl
    have h0 : (p c).2.im = rowHeight k (D.row c) := by
      simpa [hpoint, normalPoint] using (hK.point_zero c).1
    simp only [hpoint, normalPoint, h0] at hl
    have habs : |e c * κ c * t| < rowGap k := by
      rw [abs_mul, abs_mul, abs_of_pos (hκ c), show |e c| = 1 by
        rcases he c with e' | e' <;> simp [e'],
        one_mul]
      nlinarith [hrκ c, abs_nonneg t, hκ c]
    have hrow : D.row c = l := by
      by_contra hne
      have := rowGap_le_abs_sub hne
      rw [show rowHeight k (D.row c) - rowHeight k l = -(e c * κ c * t) by linarith,
        abs_neg] at this
      linarith
    refine ⟨?_, hrow⟩
    subst hrow
    have : e c * κ c * t = 0 := by linarith
    rcases he c with e' | e' <;> simpa [e', (hκ c).ne'] using this
  have hpos : ∀ i, ∀ s ∈ Icc (0 : ℝ) (2 * π) ∩
      ({s | W.IsOutside i s} ∩ ⋃ l, {s | y i s = rowHeight k l}),
      0 < |(q i s).im| / ‖q i s‖ := fun i s hs => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hs.2.2
    refine div_pos (abs_pos.2 ?_) (norm_pos_iff.2 (hK.firstCoord_ne_zero i s))
    rcases hK.im_ne_zero i s l hl with h1 | ⟨c, z, hc, -, rfl⟩
    · exact h1
    · have := hs.2.1 c z hc
      simp only [W, show D.mid c + z * (2 * π) - D.mid c - z * (2 * π) = (0 : ℝ) by ring,
        abs_zero] at this
      linarith
  have hmin : ∀ i, ∀ᶠ θ' in 𝓝[>] (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) (2 * π) ∩ ({s | W.IsOutside i s} ∩ ⋃ l, {s | y i s = rowHeight k l}),
        θ' < |(q i s).im| / ‖q i s‖ := fun i => by
    have hS : IsCompact (Icc (0 : ℝ) (2 * π) ∩
        ({s | W.IsOutside i s} ∩ ⋃ l, {s | y i s = rowHeight k l})) :=
      isCompact_Icc.inter_right ((W.isClosed_isOutside i).inter
        (isClosed_iUnion_of_finite fun l => isClosed_eq (hy i) continuous_const))
    obtain ⟨μ, hμ, hμle⟩ := hS.exists_forall_le' (a := 0)
      ((Complex.continuous_im.comp (hq i)).abs.div (hq i).norm fun s =>
        norm_ne_zero_iff.2 (hK.firstCoord_ne_zero i s)).continuousOn (hpos i)
    filter_upwards [Ioo_mem_nhdsGT hμ] with θ' hθ' s hs
    exact hθ'.2.trans_le (hμle s hs)
  obtain ⟨θ₀, hθ₀, hθ0⟩ := ((Filter.eventually_all.2 hmin).and self_mem_nhdsWithin).exists
  refine ⟨θ₀, hθ0, fun i s l hl => ?_⟩
  rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | ho
  · obtain ⟨rfl, hrow⟩ := hin c t z l ht hl
    exact Or.inr ⟨c, z, rfl, hrow, by simp [W]⟩
  · obtain ⟨z, hz⟩ := Cerf.exists_add_int_mem_Icc s
    have eK : K i (s + z * (2 * π), 0) = K i (s, 0) :=
      Cerf.apply_add_int (hK.isCores.periodic i) z s 0
    have ho' : W.IsOutside i (s + z * (2 * π)) := fun c z' hc => by
      have := ho c (z' - z) hc
      rwa [show s + z * (2 * π) - W.mid c - z' * (2 * π) =
        s - W.mid c - ((z' - z : ℤ) : ℝ) * (2 * π) by push_cast; ring]
    have h1 := hθ₀ i (s + z * (2 * π)) ⟨hz, ho', mem_iUnion.2 ⟨l, by
      show (secondCoord (j (K i (s + z * (2 * π), 0)))).im = _
      rw [eK]
      exact hl⟩⟩
    simp only [q, eK] at h1
    exact Or.inl ((lt_div_iff₀ (norm_pos_iff.2 (hK.firstCoord_ne_zero i s))).1 h1)

/-- **Crossings move along the walls.** -/
theorem HasCrossings.exists_shifted (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hκ : ∀ c, 0 < κ c) (he : ∀ c, e c = 1 ∨ e c = -1)
    (hpoint : ∀ c, D.point c = normalPoint (p c) (e c) (κ c)) (p' : Fin n → ℝ × ℂ)
    (hp' : ∀ c, IsWallPoint k (D.row c) (p' c).2)
    (hapart : ∀ c c', c ≠ c' → D.row c = D.row c' → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ((p c).2 + u • ((p' c).2 - (p c).2)).re = ((p c').2 + v • ((p' c').2 - (p c').2)).re →
      ∀ z : ℤ, (p c).1 + u * ((p' c).1 - (p c).1) ≠
        (p c').1 + v * ((p' c').1 - (p c').1) + z * (2 * π)) :
    ∃ η' > (0 : ℝ), ∃ K',
      HasCrossings k A ψ β j η' { D with point := fun c => normalPoint (p' c) (e c) (κ c) } K' ∧
      (∀ θ, HasMargin k j θ D K →
        HasMargin k j θ { D with point := fun c => normalPoint (p' c) (e c) (κ c) } K') ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        IsLeftIsotopic k (pairCentre k) j (Cerf.shrink r K) (Cerf.shrink r K') := by
  set N : Fin n → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fun c =>
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      ((Complex.ofRealCLM.comp ((e c) • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) +
        ((e c * κ c) • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight Complex.I)
  have hN : ∀ c P q, normalPoint P (e c) (κ c) q = P + N c q := fun c P q => by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [N, normalPoint]
  set Δ := fun c => p' c - p c
  have hp : ∀ c, IsWallPoint k (D.row c) (p c).2 := fun c => by
    have := hK.isWallPoint c
    rwa [hpoint, hN, map_zero, add_zero] at this
  have hseg : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, IsWallPoint k (D.row c) (p c + u • Δ c).2 := fun c u hu =>
    (hp c).segment (hp' c) hu
  have hΔ : ∀ c, (Δ c).2.im = 0 := fun c => by
    show (p' c).2.im - (p c).2.im = 0
    rw [(hp c).2.1, (hp' c).2.1, sub_self]
  obtain ⟨C, -, hC⟩ := exists_windowCutoff_slope
  have hone : ∀ c, normalPoint (p' c) (e c) (κ c) = fun q => p c + (1 : ℝ) • Δ c + N c q := fun c =>
    funext fun q => by rw [hN, one_smul, add_sub_cancel]
  obtain ⟨η', hη', K', hK', hkeep, hg⟩ := hK.exists_deformed
    (γ := fun c u q => p c + u • Δ c + N c q) h
    (fun c => ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      ((N c).contDiff.comp contDiff_snd)).contDiffOn)
    (fun c q _ => by rw [hpoint, hN, zero_smul, add_zero])
    (fun c u hu => by simpa only [map_zero, add_zero] using ⟨(hseg c u hu).1, (hseg c u hu).2⟩)
    (fun c c' hc u hu v hv ee => by
      simp only [map_zero, add_zero] at ee
      obtain ⟨e2, z, e1⟩ := h.levelPoint_injective (hseg c u hu).1 (hseg c' v hv).1 ee
      have hrow : D.row c = D.row c' := by
        by_contra hne
        have := rowGap_le_abs_sub hne
        rw [← (hseg c u hu).2.1, ← (hseg c' v hv).2.1, e2, sub_self, abs_zero] at this
        linarith [(rowGap_mem k).1]
      exact hapart c c' hc hrow u hu v hv (congrArg Complex.re e2) z (by simpa [Δ] using e1))
    (by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ c u _ t ht
      obtain ⟨a, -, ha⟩ := hC ρ hρ t ht
      have hd : HasFDerivAt (fun q => p c + (u * Cerf.windowCutoff ρ q) • Δ c + N c q)
          ((u • a • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (Δ c) + N c) (t, 0) :=
        (((ha.const_mul u).smul_const (Δ c)).const_add (p c)).add (N c).hasFDerivAt
      rw [hd.fderiv]
      have him : ∀ q : ℝ × ℂ,
          (((u • a • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (Δ c) + N c) q).2.im
          = e c * κ c * q.1 := fun q => by simp [N, hΔ]
      have hne : e c * κ c ≠ 0 := by rcases he c with e' | e' <;> simp [e', (hκ c).ne']
      refine ⟨?_, by rw [him]; simpa using hne⟩
      have hi : Injective ((u • a • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (Δ c) + N c) :=
        (injective_iff_map_eq_zero _).2 fun q hq => by
          have ht0 : q.1 = 0 := by
            have := him q
            rw [hq] at this
            simpa [hne] using this
          have h1 := congrArg Prod.fst hq
          have h2 := congrArg (fun y : ℝ × ℂ => y.2.re) hq
          simp [N, ht0] at h1 h2
          refine Prod.ext ht0 (Complex.ext ?_ h1)
          rcases he c with e' | e' <;> simpa [e'] using h2
      exact ⟨hi, LinearMap.surjective_of_injective
        (f := ((u • a • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (Δ c) + N c).toLinearMap) hi⟩)
  refine ⟨η', hη', K', ?_, fun θ hθ i s l hl => ?_, hg⟩
  · simpa only [hone] using hK'
  · rcases hkeep i s l hl with e' | hc
    · rw [e'] at hl ⊢
      exact hθ i s l hl
    · exact Or.inr hc

/-- **The crossings in position.**  Crossings in normal form go to distinct small phases at the
abscissa of the windows, leaving a margin. -/
theorem HasCrossings.exists_positioned (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hκ : ∀ c, 0 < κ c) (he : ∀ c, e c = 1 ∨ e c = -1)
    (hpoint : ∀ c, D.point c = normalPoint (p c) (e c) (κ c)) :
    ∃ η' > (0 : ℝ), ∃ θ ∈ Ioc (0 : ℝ) (1 / 4), ∃ (phase : Fin n → ℝ)
      (K' : Fin d → ℝ × ℂ → Y.carrier),
      Injective phase ∧ (∀ c, |phase c| < θ) ∧
      HasCrossings k A ψ β j η' { D with
          point := fun c =>
            normalPoint (phase c, ⟨windowAbscissa, rowHeight k (D.row c)⟩) (e c) (κ c) } K' ∧
      HasMargin k j θ { D with
          point := fun c =>
            normalPoint (phase c, ⟨windowAbscissa, rowHeight k (D.row c)⟩) (e c) (κ c) } K' ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        IsLeftIsotopic k (pairCentre k) j (Cerf.shrink r K) (Cerf.shrink r K') := by
  have hp : ∀ c, IsWallPoint k (D.row c) (p c).2 := fun c => by
    simpa [hpoint, normalPoint] using hK.isWallPoint c
  set x : Fin n → ℝ := fun c => (p c).2.re
  set num : Fin n → ℝ := fun c => (c : ℝ) + 1
  have hnum : Injective num := fun c c' hc => by
    simp only [num, add_left_inj, Nat.cast_inj] at hc
    exact Fin.ext hc
  have hnum' : ∀ c, num c ∈ Icc (0 : ℝ) n := fun c =>
    ⟨by positivity, by simp only [num]; exact_mod_cast c.2⟩
  -- distinct abscissas
  have hδev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ c, IsWallPoint k (D.row c)
      ⟨x c - δ * num c, rowHeight k (D.row c)⟩) ∧ ∀ c c', x c ≠ x c' → δ * n < |x c - x c'| := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun c => ?_)
      (Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun c' =>
        Filter.eventually_imp_distrib_left.2 fun hx => ?_)
    · have hc : ContinuousAt (fun δ : ℝ => ((x c - δ * num c : ℝ) : ℂ) +
          (rowHeight k (D.row c) : ℂ) * Complex.I) 0 := by fun_prop
      have hev := hc.eventually_mem ((isOpen_levelDomain k).mem_nhds (by
        convert (hp c).1 using 1
        rw [← (hp c).2.1]
        apply Complex.ext <;> simp [x]))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with δ hδ hδ0
      refine ⟨by convert hδ using 1; apply Complex.ext <;> simp, rfl, ?_⟩
      show x c - δ * num c ≤ _
      nlinarith [(hp c).2.2, (hnum' c).1, show (0 : ℝ) < δ from hδ0]
    · have hc : ContinuousAt (fun δ : ℝ => δ * n) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hc.eventually_lt continuousAt_const
        (by simpa using abs_pos.2 (sub_ne_zero.2 hx)))
  obtain ⟨δ, ⟨hδw, hδx⟩, hδ⟩ := (hδev.and self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  set x₁ : Fin n → ℝ := fun c => x c - δ * num c
  set p₁ : Fin n → ℝ × ℂ := fun c => ((p c).1, ⟨x₁ c, rowHeight k (D.row c)⟩)
  have hmid : ∀ c c', D.row c = D.row c' → x c = x c' → ∀ z : ℤ,
      (p c).1 = (p c').1 + z * (2 * π) → c = c' := fun c c' hr hx z hz => by
    by_contra hne
    refine hK.middle_ne hne ?_
    have e2 : (p c).2 = (p c').2 := Complex.ext hx ((hp c).2.1.trans (hr ▸ (hp c').2.1.symm))
    have hper : Periodic (fun φ => levelPoint k A ψ β (φ, (p c').2)) (2 * π) := fun φ =>
      levelPoint_periodic φ _
    simp only [hpoint, normalPoint, Prod.fst_zero, Prod.snd_zero, Complex.zero_im, Complex.zero_re,
      mul_zero, add_zero, Complex.eta]
    rw [hz, e2]
    exact hper.int_mul z _
  have hx₁' : ∀ c c', D.row c = D.row c' → x₁ c = x₁ c' → c = c' := fun c c' _ ee => by
    simp only [x₁] at ee
    by_cases hx : x c = x c'
    · exact hnum (mul_left_cancel₀ hδ0.ne' (by linarith))
    · have h1 := hδx c c' hx
      rw [show x c - x c' = δ * (num c - num c') by linarith, abs_mul, abs_of_pos hδ0] at h1
      have h2 : |num c - num c'| ≤ n :=
        abs_le.2 ⟨by linarith [(hnum' c).1, (hnum' c').2], by linarith [(hnum' c).2, (hnum' c').1]⟩
      nlinarith [mul_le_mul_of_nonneg_left h2 hδ0.le]
  obtain ⟨η₁, -, K₁, hK₁, -, hg₁⟩ := hK.exists_shifted h hκ he hpoint p₁ (fun c => hδw c)
    fun c c' hc hr u hu v hv ex z ez => by
      simp only [p₁, x₁, sub_self, mul_zero, add_zero, Complex.add_re, Complex.smul_re,
        Complex.sub_re, smul_eq_mul] at ex ez
      refine hc (hmid c c' hr ?_ z ez)
      by_contra hx
      have h1 := hδx c c' hx
      have hu' : u * num c ∈ Icc (0 : ℝ) n := ⟨mul_nonneg hu.1 (hnum' c).1,
        (mul_le_of_le_one_left (hnum' c).1 hu.2).trans (hnum' c).2⟩
      have hv' : v * num c' ∈ Icc (0 : ℝ) n := ⟨mul_nonneg hv.1 (hnum' c').1,
        (mul_le_of_le_one_left (hnum' c').1 hv.2).trans (hnum' c').2⟩
      rw [show x c - x c' = δ * (u * num c - v * num c') by linear_combination ex,
        abs_mul, abs_of_pos hδ0] at h1
      have h2 : |u * num c - v * num c'| ≤ n :=
        abs_le.2 ⟨by linarith [hu'.1, hv'.2], by linarith [hu'.2, hv'.1]⟩
      nlinarith [mul_le_mul_of_nonneg_left h2 hδ0.le]
  have hX : ∀ c, IsWallPoint k (D.row c) ⟨windowAbscissa, rowHeight k (D.row c)⟩ := fun c => by
    refine ⟨⟨?_, fun i => ?_⟩, rfl, by linarith [windowAbscissa_mem.2]⟩
    · have h1 : |rowHeight k (D.row c)| ≤ 1 / 8 :=
        (abs_rowHeight_le _).trans (by linarith [(rowGap_mem k).1])
      have h2 := Complex.sq_norm (⟨windowAbscissa, rowHeight k (D.row c)⟩ : ℂ)
      rw [Complex.normSq_apply] at h2
      nlinarith [windowAbscissa_mem.1, windowAbscissa_mem.2, sq_abs (rowHeight k (D.row c)),
        abs_nonneg (rowHeight k (D.row c)),
        norm_nonneg (⟨windowAbscissa, rowHeight k (D.row c)⟩ : ℂ)]
    · obtain ⟨a, l', ha, hcen⟩ := pairCentre_eq i
      rw [Complex.sq_norm, Complex.normSq_apply, hcen]
      simp only [Complex.sub_re, Complex.sub_im]
      have hr' := holeRadius_mem k
      have hd : 1 / 8 < a - windowAbscissa := by
        rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith [windowAbscissa_mem.2]
      nlinarith [mul_self_nonneg (rowHeight k (D.row c) - rowHeight k l'), hr'.1, hr'.2]
  -- small distinct phases
  obtain ⟨θ₁, hθ₁, hmar₁⟩ := hK₁.exists_margin (e := e) (κ := κ) (p := p₁) h hκ he fun c => rfl
  set θ := min θ₁ (1 / 4)
  have hθ : 0 < θ := lt_min hθ₁ (by norm_num)
  have hmarθ : HasMargin k j θ { D with point := fun c => normalPoint (p₁ c) (e c) (κ c) } K₁ :=
    fun i s l hl => (hmar₁ i s l hl).imp_left fun hh =>
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans_lt hh
  set phase : Fin n → ℝ := fun c => θ / (n + 1) * num c
  have hph : ∀ c, 0 ≤ phase c ∧ phase c < θ := fun c => by
    have h1 := hnum' c
    refine ⟨mul_nonneg (by positivity) h1.1, ?_⟩
    simp only [phase]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [h1.2]
  have hphi : Injective phase := fun c c' hc => hnum (mul_left_cancel₀ (by positivity) hc)
  set p₂ : Fin n → ℝ × ℂ := fun c => (phase c, ⟨x₁ c, rowHeight k (D.row c)⟩)
  obtain ⟨η₂, -, K₂, hK₂, hmar₂, hg₂⟩ := hK₁.exists_shifted (e := e) (κ := κ) (p := p₁) h hκ he
    (fun c => rfl) p₂ (fun c => hδw c) fun c c' hc hr u _ v _ ex => by
      simp [p₁, p₂] at ex
      exact absurd (hx₁' c c' hr ex) hc
  obtain ⟨η₃, hη₃, K₃, hK₃, hmar₃, hg₃⟩ := hK₂.exists_shifted (e := e) (κ := κ) (p := p₂) h hκ he
    (fun c => rfl) (fun c => (phase c, ⟨windowAbscissa, rowHeight k (D.row c)⟩))
    hX
    fun c c' hc _ u _ v _ _ z ez => by
      simp only [p₂, sub_self, mul_zero, add_zero] at ez
      have hz : z = 0 := by
        have h1 := hph c
        have h2 := hph c'
        have hθ4 : θ ≤ 1 / 4 := min_le_right _ _
        have hlo : -1 < (z : ℝ) := by nlinarith [pi_gt_three]
        have hhi : (z : ℝ) < 1 := by nlinarith [pi_gt_three]
        have a1 : -1 < z := by exact_mod_cast hlo
        have a2 : z < 1 := by exact_mod_cast hhi
        omega
      subst hz
      exact hc (hphi (by simpa using ez))
  · refine ⟨η₃, hη₃, θ, ⟨hθ, min_le_right _ _⟩, phase, K₃, hphi,
      fun c => by rw [abs_of_nonneg (hph c).1]; exact (hph c).2, hK₃,
      hmar₃ θ (hmar₂ θ hmarθ), ?_⟩
    filter_upwards [hg₁, hg₂, hg₃] with r r1 r2 r3
    exact (r1.trans r2).trans r3

end HandleCalculus.Calculus

end
