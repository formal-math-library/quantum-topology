/-
Maps with embedded cores and coordinates at their crossings with the left walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Deform
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.LevelPoint
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Linearise

/-!
# Crossings with the left walls

The state of the straightening: maps with embedded cores on the left, off the axis, meeting the
left walls only at given parameters, with smooth coordinates of nonzero slope in a window about
each.  A family of coordinates whose middles move apart on the walls leads, cut down to a narrow
window, to a state with the last coordinates and germs isotopic on the left.

## Main definitions

* `HandleCalculus.Calculus.CrossingData`, `HandleCalculus.Calculus.HasCrossings`.

## Main results

* `HandleCalculus.Calculus.HasCrossings.exists_deformed`.
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d n : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}

/-- The parameters of the crossings, and coordinates about them. -/
structure CrossingData (k d n : ℕ) where
  /-- The tube of a crossing. -/
  comp : Fin n → Fin d
  /-- The parameter of a crossing. -/
  mid : Fin n → ℝ
  /-- The row of a crossing. -/
  row : Fin n → Fin k
  /-- The coordinates near a crossing. -/
  point : Fin n → ℝ × ℂ → ℝ × ℂ

/-- The square of half side `η` about the middle of a window. -/
def windowBox (η : ℝ) : Set (ℝ × ℂ) := {q | |q.1| < η ∧ ‖q.2‖ < η}

/-- The square is open. -/
theorem isOpen_windowBox (η : ℝ) : IsOpen (windowBox η) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- The cores cross the left walls exactly at the parameters of the data, in its coordinates. -/
structure HasCrossings (k : ℕ) (A : E4 ≃ₗᵢ[ℝ] E4) (ψ : SphereThree → Y.carrier) (β : ℝ → ℝ)
    (j : Y.carrier → E4) (η : ℝ) (D : CrossingData k d n)
    (K : Fin d → ℝ × ℂ → Y.carrier) : Prop where
  /-- The windows are not empty. -/
  eta_pos : 0 < η
  /-- The windows do not meet. -/
  separated : ∀ c c' (z : ℤ), D.comp c = D.comp c' →
    |D.mid c - D.mid c' - z * (2 * π)| < 2 * η → c = c' ∧ z = 0
  /-- The cores are embedded. -/
  isCores : Cerf.IsCores K
  /-- They lie on the left. -/
  mem_leftRegion : ∀ i s, K i (s, 0) ∈ leftRegion j (1 / 32)
  /-- They avoid the axis. -/
  firstCoord_ne_zero : ∀ i s, firstCoord (j (K i (s, 0))) ≠ 0
  /-- Over the rows they have no real first coordinate but at the crossings. -/
  im_ne_zero : ∀ i s l, (secondCoord (j (K i (s, 0)))).im = rowHeight k l →
    (firstCoord (j (K i (s, 0)))).im ≠ 0 ∨
      ∃ c, ∃ z : ℤ, D.comp c = i ∧ D.row c = l ∧ s = D.mid c + z * (2 * π)
  /-- They meet the left walls only at the crossings. -/
  notMem_leftWall : ∀ i s l, K i (s, 0) ∈ leftWall k j l →
    ∃ c, ∃ z : ℤ, D.comp c = i ∧ D.row c = l ∧ s = D.mid c + z * (2 * π)
  /-- The coordinates are smooth. -/
  contDiffOn_point : ∀ c, ContDiffOn ℝ ∞ (D.point c) (windowBox η)
  /-- They are coordinates of the maps. -/
  eq_point : ∀ c, ∀ q ∈ windowBox η, (D.point c q).2 ∈ levelDomain k ∧
    K (D.comp c) (D.mid c + q.1, q.2) = levelPoint k A ψ β (D.point c q)
  /-- The middle lies on the wall. -/
  point_zero : ∀ c, (D.point c 0).2.im = rowHeight k (D.row c) ∧ (D.point c 0).2.re ≤ -(1 / 8)
  /-- The crossing is transverse. -/
  slope_ne_zero : ∀ c, (fderiv ℝ (D.point c) 0 (1, 0)).2.im ≠ 0

/-- The cut-off of a window is one in the middle. -/
theorem windowCutoff_eq_one {η : ℝ} (hη : 0 < η) {q : ℝ × ℂ} (hq : q ∈ windowBox η) :
    Cerf.windowCutoff η q = 1 := by
  have h1 : |q.1 / η| ≤ 1 := by
    rw [abs_div, abs_of_pos hη, div_le_one hη]
    exact hq.1.le
  have h2 : |‖q.2‖ ^ 2 / η ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hq.2.le 2
  rw [Cerf.windowCutoff, Cerf.bump_eq_one h1, Cerf.bump_eq_one h2, one_mul]

/-- The cut-off of a window vanishes outside the double window. -/
theorem windowCutoff_eq_zero {η : ℝ} (hη : 0 < η) {q : ℝ × ℂ}
    (hq : 3 / 2 * η ≤ |q.1| ∨ 3 / 2 * η ≤ ‖q.2‖) : Cerf.windowCutoff η q = 0 := by
  rcases hq with h | h
  · have h1 : 3 / 2 ≤ |q.1 / η| := by
      rw [abs_div, abs_of_pos hη, le_div_iff₀ hη]
      exact h
    rw [Cerf.windowCutoff, Cerf.bump_eq_zero h1, zero_mul]
  · have h2 : 3 / 2 ≤ |‖q.2‖ ^ 2 / η ^ 2| := by
      rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    rw [Cerf.windowCutoff, Cerf.bump_eq_zero h2, mul_zero]

/-- The cut-off of a window is between zero and one. -/
theorem windowCutoff_mem (η : ℝ) (q : ℝ × ℂ) : Cerf.windowCutoff η q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Cerf.bump_mem_Icc _).1 (Cerf.bump_mem_Icc _).1,
    mul_le_one₀ (Cerf.bump_mem_Icc _).2 (Cerf.bump_mem_Icc _).1 (Cerf.bump_mem_Icc _).2⟩

/-- The cut-off of a window is smooth. -/
theorem contDiff_windowCutoff (η : ℝ) : ContDiff ℝ ∞ (Cerf.windowCutoff η) :=
  (Cerf.contDiff_bump.comp (contDiff_fst.div_const η)).mul
    (Cerf.contDiff_bump.comp (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const _))

/-- A function with derivative nowhere zero on an interval is one-to-one there. -/
theorem injOn_of_deriv_ne_zero {f : ℝ → ℝ} {η : ℝ}
    (hf : ∀ t, |t| ≤ η → ∃ v, v ≠ 0 ∧ HasDerivAt f v t) : InjOn f {t | |t| ≤ η} := by
  intro s hs t ht e
  rcases lt_trichotomy s t with h | h | h
  · have hI : ∀ x ∈ Icc s t, |x| ≤ η := fun x hx =>
      abs_le.2 ⟨(abs_le.1 hs).1.trans hx.1, hx.2.trans (abs_le.1 ht).2⟩
    obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero h
      (fun x hx => (hf x (hI x hx)).choose_spec.2.continuousAt.continuousWithinAt) e
      (f' := deriv f) fun x hx =>
        (hf x (hI x (Ioo_subset_Icc_self hx))).choose_spec.2.differentiableAt.hasDerivAt
    obtain ⟨v, hv, hd⟩ := hf x (hI x (Ioo_subset_Icc_self hx))
    exact absurd (hd.deriv ▸ hx0) hv
  · exact h
  · have hI : ∀ x ∈ Icc t s, |x| ≤ η := fun x hx =>
      abs_le.2 ⟨(abs_le.1 ht).1.trans hx.1, hx.2.trans (abs_le.1 hs).2⟩
    obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero h
      (fun x hx => (hf x (hI x hx)).choose_spec.2.continuousAt.continuousWithinAt) e.symm
      (f' := deriv f) fun x hx =>
        (hf x (hI x (Ioo_subset_Icc_self hx))).choose_spec.2.differentiableAt.hasDerivAt
    obtain ⟨v, hv, hd⟩ := hf x (hI x (Ioo_subset_Icc_self hx))
    exact absurd (hd.deriv ▸ hx0) hv

variable {η : ℝ} {D : CrossingData k d n} {K : Fin d → ℝ × ℂ → Y.carrier}
  {γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ}

/-- **Coordinates are deformed in narrow windows.** -/
theorem HasCrossings.exists_deformed (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hγ : ∀ c, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℂ => γ c p.1 p.2) (univ ×ˢ windowBox η))
    (hγ0 : ∀ c, ∀ q ∈ windowBox η, γ c 0 q = D.point c q)
    (hrow : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, (γ c u 0).2 ∈ levelDomain k ∧
      (γ c u 0).2.im = rowHeight k (D.row c) ∧ (γ c u 0).2.re ≤ -(1 / 8))
    (hne : ∀ c c', c ≠ c' → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      levelPoint k A ψ β (γ c u 0) ≠ levelPoint k A ψ β (γ c' v 0))
    (hd : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 2 * ρ →
      Bijective (fderiv ℝ (fun q => γ c (u * Cerf.windowCutoff ρ q) q) (t, 0)) ∧
        (fderiv ℝ (fun q => γ c (u * Cerf.windowCutoff ρ q) q) (t, 0) (1, 0)).2.im ≠ 0) :
    ∃ η' > (0 : ℝ), ∃ K', HasCrossings k A ψ β j η' { D with point := fun c => γ c 1 } K' ∧
      (∀ i s l, (secondCoord (j (K' i (s, 0)))).im = rowHeight k l → K' i (s, 0) = K i (s, 0) ∨
        ∃ c, ∃ z : ℤ, D.comp c = i ∧ D.row c = l ∧ s = D.mid c + z * (2 * π)) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        IsLeftIsotopic k (pairCentre k) j (Cerf.shrink r K) (Cerf.shrink r K') := by
  have hη := hK.eta_pos
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ windowBox η) := isOpen_univ.prod (isOpen_windowBox η)
  have hat : ∀ c (p : ℝ × ℝ × ℂ), p.2 ∈ windowBox η →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ => γ c p.1 p.2) p := fun c p hp =>
    (hγ c).contDiffAt (hopen.mem_nhds ⟨mem_univ _, hp⟩)
  have h0box : ∀ t, |t| < η → ((t, 0) : ℝ × ℂ) ∈ windowBox η := fun t ht =>
    ⟨ht, by simpa using hη⟩
  -- the middles of the pieces and their neighbourhood in the domain
  have hdom : ∀ c, ∀ᶠ q in 𝓝 (0 : ℝ × ℂ), ∀ u ∈ Icc (0 : ℝ) 1,
      (γ c u q).2 ∈ levelDomain k ∧ (γ c u q).2.re < -(1 / 16) ∧
        |(γ c u q).2.im - rowHeight k (D.row c)| < rowGap k := fun c =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => by
      have hc : ContinuousAt (fun z : (ℝ × ℂ) × ℝ => (γ c z.2 z.1).2) (0, u) :=
        (((hat c (u, 0) ⟨by simpa using hη, by simpa using hη⟩).continuousAt).comp_of_eq
          (f := fun z : (ℝ × ℂ) × ℝ => (z.2, z.1)) (x := ((0 : ℝ × ℂ), u)) (by fun_prop) rfl).snd
      exact hc.eventually_mem (((isOpen_levelDomain k).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const))).mem_nhds
            ⟨(hrow c u hu).1, show (γ c u 0).2.re < -(1 / 16) by linarith [(hrow c u hu).2.2],
              show |(γ c u 0).2.im - rowHeight k (D.row c)| < rowGap k by
                simp [(hrow c u hu).2.1, (rowGap_mem k).1]⟩)
  obtain ⟨R, hR, hRdom⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hdom)
  -- the slope of the given coordinates
  have hpt : ∀ c q, q ∈ windowBox η → ContDiffAt ℝ ∞ (D.point c) q := fun c q hq =>
    (hK.contDiffOn_point c).contDiffAt ((isOpen_windowBox η).mem_nhds hq)
  have hslope : ∀ c, ∀ᶠ t in 𝓝 (0 : ℝ), (fderiv ℝ (D.point c) (t, 0) (1, 0)).2.im ≠ 0 := fun c => by
    have hc : ContinuousAt (fun t : ℝ => (fderiv ℝ (D.point c) (t, 0) (1, 0)).2.im) 0 := by
      have h1 : ContinuousAt (fderiv ℝ (D.point c)) ((0 : ℝ), (0 : ℂ)) :=
        ((hpt c _ (h0box 0 (by simpa using hη))).fderiv_right (m := 0) (by simp)).continuousAt
      exact Complex.continuous_im.continuousAt.comp
        (((h1.comp_of_eq (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) (by fun_prop) rfl).clm_apply
          continuousAt_const).snd)
    exact hc.eventually_ne (hK.slope_ne_zero c)
  obtain ⟨R', hR', hRslope⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hslope)
  -- the curves of middles
  set g : Fin n → ℝ × ℝ → Y.carrier := fun c p => levelPoint k A ψ β (γ c p.1 (p.2, 0))
  have hg : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt (g c) (u, 0) := fun c u hu => by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => γ c p.1 (p.2, 0)) (u, 0) :=
      (hat c (u, 0) ⟨by simpa using hη, by simpa using hη⟩).continuousAt.comp_of_eq
        (x := (u, (0 : ℝ))) (f := fun p : ℝ × ℝ => (p.1, p.2, (0 : ℂ))) (by fun_prop) rfl
    exact ((h.contMDiffOn_levelPoint.contMDiffAt
      ((isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds (x := γ c u 0)
        ⟨mem_univ _, (hrow c u hu).1⟩)).continuousAt).comp_of_eq h1 rfl
  have hwall : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, g c (u, 0) ∈ leftWall k j (D.row c) := fun c u hu => by
    show _ ∧ _
    rw [show secondCoord (j (g c (u, 0))) = (γ c u 0).2 from
      h.secondCoord_levelPoint (p := γ c u 0) (hrow c u hu).1]
    exact ⟨(hrow c u hu).2.1, (hrow c u hu).2.2⟩
  set W₀ : ∀ a : ℝ, 0 < a → a < η → Windows d n := fun a ha ha' =>
    { comp := D.comp, mid := D.mid, inner := fun _ => a, outer := fun _ => η
      inner_pos := fun _ => ha, inner_lt := fun _ => ha'
      separated := fun c c' z hc hz => hK.separated c c' z hc (by linarith) }
  have hout : ∀ a ha ha', ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, (W₀ a ha ha').IsOutside i s →
      g c (u, 0) ≠ K i (s, 0) := fun a ha ha' c u hu i s hs e => by
    obtain ⟨c', z, hc', -, rfl⟩ := hK.notMem_leftWall i s (D.row c) (e ▸ hwall c u hu)
    have := hs c' z hc'
    simp only [W₀, add_sub_cancel_left, sub_self, abs_zero] at this
    linarith
  obtain ⟨η₁, hη₁, hsep₁⟩ := (W₀ (η / 2) (by linarith) (by linarith)).exists_width
    (fun i => (hK.isCores.contMDiff i).continuous) hK.isCores.periodic hg (hout _ _ _) hne
  obtain ⟨η₂, hη₂, hη₂₁, hη₂η, hη₂R, hη₂R'⟩ : ∃ b > (0 : ℝ),
      b ≤ η₁ ∧ b ≤ η / 2 ∧ b < R / 2 ∧ b < R' :=
    ⟨min (min η₁ (η / 2)) (min (R / 3) (R' / 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  obtain ⟨η₃, hη₃, hsep₂⟩ := (W₀ η₂ hη₂ (by linarith)).exists_width
    (fun i => (hK.isCores.contMDiff i).continuous) hK.isCores.periodic hg (hout _ _ _) hne
  obtain ⟨ρ, hdρ, hρ⟩ := (hd.and (Ioo_mem_nhdsGT
    (show 0 < min η₂ η₃ / 4 by positivity))).exists
  have hρ0 : 0 < ρ := hρ.1
  have hρ₂ : 4 * ρ < η₂ := by linarith [hρ.2, min_le_left η₂ η₃]
  have hρ₃ : 4 * ρ < η₃ := by linarith [hρ.2, min_le_right η₂ η₃]
  -- the cut coordinates
  set δ : ℝ → Fin n → ℝ × ℂ → ℝ × ℂ := fun u c q => γ c (u * Cerf.windowCutoff ρ q) q
  have hδ : ∀ c (p : ℝ × ℝ × ℂ), p.2 ∈ windowBox η →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ => δ p.1 c p.2) p := fun c p hp =>
    (hat c (p.1 * Cerf.windowCutoff ρ p.2, p.2) hp).comp (f := fun p : ℝ × ℝ × ℂ =>
        (p.1 * Cerf.windowCutoff ρ p.2, p.2)) p
      ((contDiffAt_fst.mul ((contDiff_windowCutoff ρ).contDiffAt.comp p contDiffAt_snd)).prodMk
        contDiffAt_snd)
  have hzero : ∀ u c q, q ∈ windowBox η → (3 / 2 * ρ ≤ |q.1| ∨ 3 / 2 * ρ ≤ ‖q.2‖) →
      δ u c q = D.point c q := fun u c q hq hfar => by
    simp only [δ, windowCutoff_eq_zero hρ0 hfar, mul_zero, hγ0 c q hq]
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ windowBox η, (δ u c q).2 ∈ levelDomain k := by
    intro u hu c q hq
    by_cases hfar : 3 / 2 * ρ ≤ |q.1| ∨ 3 / 2 * ρ ≤ ‖q.2‖
    · rw [hzero u c q hq hfar]
      exact (hK.eq_point c q hq).1
    · simp only [not_or, not_le] at hfar
      refine (hRdom (y := q) ?_ c _ ⟨mul_nonneg hu.1 (windowCutoff_mem ρ q).1,
        mul_le_one₀ hu.2 (windowCutoff_mem ρ q).1 (windowCutoff_mem ρ q).2⟩).1
      rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
      constructor <;> linarith
  set W : Windows d n :=
    { comp := D.comp, mid := D.mid, inner := fun _ => 2 * ρ, outer := fun _ => η
      inner_pos := fun _ => by linarith, inner_lt := fun _ => by linarith
      separated := fun c c' z hc hz => hK.separated c c' z hc (by linarith) }
  classical
  set G : ℝ → Fin n → ℝ × ℂ → Y.carrier := fun u c q =>
    if q ∈ windowBox η then levelPoint k A ψ β (δ (max 0 (min 1 u)) c q)
    else K (D.comp c) (D.mid c + q.1, q.2)
  set G' : ℝ → Fin n → ℝ × ℂ → Y.carrier := fun u => G (smoothTransition u)
  have hclamp : ∀ u, max 0 (min 1 (smoothTransition u)) = smoothTransition u := fun u => by
    rw [min_eq_right (smoothTransition.le_one u), max_eq_right (smoothTransition.nonneg u)]
  have hst : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hG : ∀ u c, ∀ q ∈ windowBox η,
      G' u c q = levelPoint k A ψ β (δ (smoothTransition u) c q) := fun u c q hq => by
    simp only [G', G, if_pos hq, hclamp]
  have hGfar : ∀ u c q, 3 / 2 * ρ ≤ |q.1| ∨ 3 / 2 * ρ ≤ ‖q.2‖ →
      G' u c q = K (D.comp c) (D.mid c + q.1, q.2) := fun u c q hfar => by
    by_cases hq : q ∈ windowBox η
    · rw [hG u c q hq, hzero _ c q hq hfar, (hK.eq_point c q hq).2]
    · simp only [G', G, if_neg hq]
  have hagree : ∀ u c t w, W.inner c ≤ |t| → |t| < W.outer c →
      G' u c (t, w) = K (W.comp c) (W.mid c + t, w) := fun u c t w ht _ =>
    hGfar u c (t, w) (Or.inl (by simp only [W] at ht; linarith))
  have hsm : ∀ c, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      (fun q : ℝ × ℝ × ℂ => G' q.1 c q.2) {q | |q.2.1| < W.outer c} := by
    intro c p hp
    by_cases hq : ‖p.2.2‖ < η
    · have hbox : p.2 ∈ windowBox η := ⟨hp, hq⟩
      have hnear : {q : ℝ × ℝ × ℂ | q.2 ∈ windowBox η} ∈ 𝓝 p :=
        ((isOpen_windowBox η).preimage continuous_snd).mem_nhds hbox
      refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.congr_of_eventuallyEq ?_
        (Filter.eventually_of_mem hnear fun q hq' => hG q.1 c q.2 hq'))
      have h1 := h.contMDiffOn_levelPoint.contMDiffAt
        ((isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds (x := δ (smoothTransition p.1) c p.2)
          ⟨mem_univ _, hmem _ (hst p.1) c _ hbox⟩)
      refine ContMDiffAt.comp (g := levelPoint k A ψ β)
        (f := fun q : ℝ × ℝ × ℂ => δ (smoothTransition q.1) c q.2) p h1 ?_
      have hq' := hδ c (smoothTransition p.1, p.2) hbox
      have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
          (fun q : ℝ × ℝ × ℂ => (smoothTransition q.1, q.2)) p :=
        (smoothTransition.contDiff.comp_contMDiff contMDiff_fst).contMDiffAt.prodMk_space
          ((contMDiff_fst.comp contMDiff_snd).prodMk_space
            (contMDiff_snd.comp contMDiff_snd)).contMDiffAt
      exact ContMDiffAt.prodMk
        (ContDiffAt.comp_contMDiffAt (g := fun q : ℝ × ℝ × ℂ => (δ q.1 c q.2).1)
          (f := fun q : ℝ × ℝ × ℂ => (smoothTransition q.1, q.2)) hq'.fst hin)
        (ContDiffAt.comp_contMDiffAt (g := fun q : ℝ × ℝ × ℂ => (δ q.1 c q.2).2)
          (f := fun q : ℝ × ℝ × ℂ => (smoothTransition q.1, q.2)) hq'.snd hin)
    · have hfar : {q : ℝ × ℝ × ℂ | 3 / 2 * ρ < ‖q.2.2‖} ∈ 𝓝 p :=
        (isOpen_lt continuous_const (continuous_snd.comp continuous_snd).norm).mem_nhds
          (show 3 / 2 * ρ < ‖p.2.2‖ by linarith)
      refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.congr_of_eventuallyEq ?_
        (Filter.eventually_of_mem hfar fun q hq' => hGfar q.1 c q.2 (Or.inr hq'.le)))
      exact ((hK.isCores.contMDiff _).comp ((contMDiff_const.add (contMDiff_fst.comp contMDiff_snd)
        ).prodMk (contMDiff_snd.comp contMDiff_snd))).contMDiffAt
  have hbij : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c t, |t| < W.outer c →
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G' u c) (t, 0)) := by
    intro u _ c t ht
    have hbox := h0box t ht
    have hev : G' u c =ᶠ[𝓝 (t, 0)] levelPoint k A ψ β ∘ δ (smoothTransition u) c :=
      Filter.eventually_of_mem ((isOpen_windowBox η).mem_nhds hbox) fun q hq => hG u c q hq
    have hδd : ContDiffAt ℝ ∞ (δ (smoothTransition u) c) (t, 0) :=
      (hδ c (smoothTransition u, (t, 0)) hbox).comp (t, (0 : ℂ))
        (contDiffAt_const.prodMk contDiffAt_id)
    have hlp := h.contMDiffOn_levelPoint.contMDiffAt
      ((isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds (x := δ (smoothTransition u) c (t, 0))
        ⟨mem_univ _, hmem _ (hst u) c _ hbox⟩)
    have hdm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (δ (smoothTransition u) c) (t, 0) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (hδd.differentiableAt (by simp)).mdifferentiableAt
    rw [hev.mfderiv_eq, mfderiv_comp _ (hlp.mdifferentiableAt (by simp)) hdm]
    refine (h.bijective_mfderiv_levelPoint (hmem _ (hst u) c _ hbox)).comp ?_
    rw [Cerf.mfderiv_prod_eq_fderiv]
    by_cases htρ : |t| ≤ 2 * ρ
    · exact (hdρ c _ (hst u) t htρ).1
    · have hev' : δ (smoothTransition u) c =ᶠ[𝓝 (t, 0)] D.point c :=
        Filter.eventually_of_mem (((isOpen_windowBox η).inter
          (isOpen_lt continuous_const continuous_fst.abs)).mem_nhds
            (x := ((t, 0) : ℝ × ℂ)) ⟨hbox, show 2 * ρ < |t| from not_le.1 htρ⟩)
          fun q hq => hzero _ c q hq.1 (Or.inl (by linarith [show 2 * ρ < |q.1| from hq.2]))
      rw [hev'.fderiv_eq]
      have hb := hK.isCores.mfderiv_bijective (D.comp c) (D.mid c + t)
      set S : ℝ × ℂ → ℝ × ℂ := fun q => q + (D.mid c, 0)
      have hS : S (t, 0) = (D.mid c + t, 0) := by simp [S, add_comm]
      have he : (K (D.comp c) ∘ S) =ᶠ[𝓝 (t, 0)] levelPoint k A ψ β ∘ D.point c :=
        Filter.eventually_of_mem ((isOpen_windowBox η).mem_nhds hbox) fun q hq => by
          show K (D.comp c) (q + (D.mid c, 0)) = _
          rw [show q + (D.mid c, (0 : ℂ)) = (D.mid c + q.1, q.2) from
            Prod.ext (add_comm _ _) (add_zero _)]
          exact (hK.eq_point c q hq).2
      have hb' : Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (K (D.comp c) ∘ S) (t, 0)) := by
        refine Cerf.bijective_mfderiv_comp_prod (hK.isCores.contMDiff _) (by fun_prop)
          (by rw [hS]; exact hb) ?_
        rw [fderiv_add_const, fderiv_fun_id]
        exact bijective_id
      have hpm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
          (D.point c) (t, 0) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact ((hpt c _ hbox).differentiableAt (by simp)).mdifferentiableAt
      have hlp' := h.contMDiffOn_levelPoint.contMDiffAt
        ((isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds (x := D.point c (t, 0))
          ⟨mem_univ _, (hK.eq_point c _ hbox).1⟩)
      rw [he.mfderiv_eq, mfderiv_comp _ (hlp'.mdifferentiableAt (by simp)) hpm] at hb'
      rw [← Cerf.mfderiv_prod_eq_fderiv]
      exact (Bijective.of_comp_iff' (h.bijective_mfderiv_levelPoint (hK.eq_point c _ hbox).1) _).1
        hb'
  -- the slope of the pieces
  have hmono : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c,
      InjOn (fun t : ℝ => (δ u c (t, 0)).2.im) {t | |t| ≤ η₂} := fun u hu c => by
    refine injOn_of_deriv_ne_zero fun t ht => ?_
    have hbox := h0box t (by linarith)
    have hδd : ContDiffAt ℝ ∞ (δ u c) (t, 0) :=
      (hδ c (u, (t, 0)) hbox).comp (t, (0 : ℂ)) (contDiffAt_const.prodMk contDiffAt_id)
    have hder : HasDerivAt (fun t : ℝ => (δ u c (t, 0)).2.im)
        (fderiv ℝ (δ u c) (t, 0) (1, 0)).2.im t :=
      ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt t
        ((hδd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))))
    refine ⟨_, ?_, hder⟩
    by_cases htρ : |t| ≤ 2 * ρ
    · exact (hdρ c u hu t htρ).2
    · have hev' : δ u c =ᶠ[𝓝 (t, 0)] D.point c :=
        Filter.eventually_of_mem (((isOpen_windowBox η).inter
          (isOpen_lt continuous_const continuous_fst.abs)).mem_nhds
            (x := ((t, 0) : ℝ × ℂ)) ⟨hbox, show 2 * ρ < |t| from not_le.1 htρ⟩)
          fun q hq => hzero _ c q hq.1 (Or.inl (by linarith [show 2 * ρ < |q.1| from hq.2]))
      rw [hev'.fderiv_eq]
      exact hRslope (y := t) (by rw [Real.dist_eq, sub_zero]; linarith) c
  have hu01 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q, u * Cerf.windowCutoff ρ q ∈ Icc (0 : ℝ) 1 := fun u hu q =>
    ⟨mul_nonneg hu.1 (windowCutoff_mem ρ q).1,
      mul_le_one₀ hu.2 (windowCutoff_mem ρ q).1 (windowCutoff_mem ρ q).2⟩
  have hcore : ∀ u c t, |t| < η → G' u c (t, 0) =
      g c (smoothTransition u * Cerf.windowCutoff ρ (t, 0), t) := fun u c t ht =>
    hG u c _ (h0box t ht)
  have hGG : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c c' t t', |t| < 2 * ρ → |t'| ≤ η₂ →
      G' u c (t, 0) = G' u c' (t', 0) → c = c' ∧ t = t' := by
    intro u _ c c' t t' ht ht' e
    rw [hcore u c t (by linarith), hcore u c' t' (by linarith)] at e
    by_cases hcc : c = c'
    · subst hcc
      refine ⟨rfl, hmono _ (hst u) c (by show |t| ≤ η₂; linarith) ht' ?_⟩
      have h1 := congrArg (fun y => (secondCoord (j y)).im) e
      simp only [g] at h1
      rwa [h.secondCoord_levelPoint (hmem _ (hst u) c (t, 0) (h0box t (by linarith))),
        h.secondCoord_levelPoint (hmem _ (hst u) c (t', 0) (h0box t' (by linarith)))] at h1
    · exact absurd e ((hsep₁ c _ (hu01 _ (hst u) _) t (by linarith)).2 c' hcc _
        (hu01 _ (hst u) _) t' (ht'.trans hη₂₁))
  have hGT : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c t i s, |t| < W.inner c → W.IsOutside i s →
      G' u c (t, 0) ≠ K i (s, 0) := by
    intro u hu c t i s ht hs e
    simp only [W] at ht
    rcases (W₀ η₂ hη₂ (by linarith)).exists_or_isOutside i s with
      ⟨c', t', z, rfl, ht', rfl⟩ | ho
    · have hsc := hs c' z rfl
      simp only [W₀] at ht'
      simp only [W, W₀, show D.mid c' + t' + z * (2 * π) - D.mid c' - z * (2 * π) = t' by ring]
        at hsc
      have e' : G' u c (t, 0) = G' u c' (t', 0) := by
        rw [hagree u c' t' 0 hsc (show |t'| < η by linarith)]
        simp only [W, W₀] at e ⊢
        rwa [Cerf.apply_add_int (hK.isCores.periodic _)] at e
      obtain ⟨rfl, rfl⟩ := hGG u hu c c' t t' ht ht'.le e'
      linarith
    · refine (hsep₂ c _ (hu01 _ (hst u) (t, 0)) t (by linarith)).1 i s ho ?_
      rw [← hcore u c t (by linarith)]
      exact e
  have hleft : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c t, |t| < W.inner c →
      G' u c (t, 0) ∈ leftRegion j (1 / 32) := by
    intro u _ c t ht
    simp only [W] at ht
    have hbox := h0box t (by linarith)
    rw [hG u c _ hbox]
    show (secondCoord (j (levelPoint k A ψ β _))).re < -(1 / 32)
    rw [h.secondCoord_levelPoint (hmem _ (hst u) c _ hbox)]
    linarith [(hRdom (y := ((t, 0) : ℝ × ℂ))
      (by
        rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, norm_zero]
        exact ⟨by linarith, hR⟩)
      c _ (hu01 _ (hst u) (t, 0))).2.1]
  obtain ⟨hall, hgerm⟩ := h.eventually_isLeftIsotopic_patch W hK.isCores hK.mem_leftRegion hsm
    hagree hbij (fun u hu c c' t t' ht ht' => hGG u hu c c' t t' ht
      (by simp only [W] at ht'; linarith)) hGT hleft
  have h0 : W.patch K (G' 0) = K := W.patch_eq_self hK.isCores.periodic fun c t w ht => by
    by_cases hq : ((t, w) : ℝ × ℂ) ∈ windowBox η
    · rw [hG 0 c _ hq, smoothTransition.zero]
      simp only [δ, zero_mul, hγ0 c _ hq]
      exact ((hK.eq_point c _ hq).2).symm
    · simp only [G', G, if_neg hq, W]
  rw [h0] at hgerm
  obtain ⟨hcores1, hleft1⟩ := hall 1 (right_mem_Icc.2 zero_le_one)
  set K' := W.patch K (G' 1)
  have hwin : ∀ c t w, |t| < η → ∀ z : ℤ,
      K' (D.comp c) (D.mid c + t + z * (2 * π), w) = G' 1 c (t, w) := fun c t w ht z =>
    W.patch_eq c z ht w
  have hcross : ∀ c t (z : ℤ), |t| < 2 * ρ → ∀ l,
      (secondCoord (j (K' (D.comp c) (D.mid c + t + z * (2 * π), 0)))).im = rowHeight k l →
      D.row c = l ∧ t = 0 := by
    intro c t z ht l hl
    have hbox := h0box t (by linarith)
    rw [hwin c t 0 (by linarith) z, hG 1 c _ hbox, smoothTransition.one,
      h.secondCoord_levelPoint (hmem 1 (right_mem_Icc.2 zero_le_one) c _ hbox)] at hl
    have h00 : (δ 1 c (0, 0)).2.im = rowHeight k (D.row c) :=
      (hrow c _ (hu01 1 (right_mem_Icc.2 zero_le_one) (0, 0))).2.1
    have hrl : D.row c = l := by
      by_contra hne'
      have hnear := (hRdom (y := ((t, 0) : ℝ × ℂ))
        (by
          rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, norm_zero]
          exact ⟨by linarith, hR⟩)
        c _ (hu01 1 (right_mem_Icc.2 zero_le_one) (t, 0))).2.2
      have hgap := rowGap_le_abs_sub hne'
      rw [abs_sub_comm, hl] at hnear
      linarith
    exact ⟨hrl, hmono 1 (right_mem_Icc.2 zero_le_one) c (show |t| ≤ η₂ by linarith)
      (by simp [hη₂.le]) (by simp only; rw [hl, h00, hrl])⟩
  have hsub : ∀ q ∈ windowBox ρ, q ∈ windowBox η := fun q hq =>
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  refine ⟨ρ, hρ0, K', ?_, fun i s l hl => ?_, hgerm⟩
  rotate_left
  · rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | ho
    · obtain ⟨hrl, rfl⟩ := hcross c t z ht l hl
      exact Or.inr ⟨c, z, rfl, hrl, by simp [W]⟩
    · exact Or.inl (W.patch_eq_of_isOutside (hagree 1) hK.isCores.periodic ho 0)
  constructor
  · exact hρ0
  · exact fun c c' z hc hz => hK.separated c c' z hc (by linarith)
  · exact hcores1
  · exact hleft1
  · intro i s
    rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | ho
    · simp only [W] at ht ⊢
      have hbox := h0box t (by linarith)
      rw [hwin c t 0 (by linarith) z, hG 1 c _ hbox, smoothTransition.one]
      obtain ⟨a, ha, e⟩ := h.firstCoord_levelPoint (hmem 1 (right_mem_Icc.2 zero_le_one) c _ hbox)
      rw [e]
      exact smul_ne_zero ha.ne' (Circle.coe_ne_zero _)
    · rw [show K' i (s, 0) = K i (s, 0) from
        W.patch_eq_of_isOutside (hagree 1) hK.isCores.periodic ho 0]
      exact hK.firstCoord_ne_zero i s
  · intro i s l hl
    rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | ho
    · obtain ⟨hrl, rfl⟩ := hcross c t z ht l hl
      exact Or.inr ⟨c, z, rfl, hrl, by simp [W]⟩
    · have e : K' i (s, 0) = K i (s, 0) :=
        W.patch_eq_of_isOutside (hagree 1) hK.isCores.periodic ho 0
      rw [e] at hl ⊢
      exact hK.im_ne_zero i s l hl
  · intro i s l hl
    rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | ho
    · obtain ⟨hrl, rfl⟩ := hcross c t z ht l hl.1
      exact ⟨c, z, rfl, hrl, by simp [W]⟩
    · have e : K' i (s, 0) = K i (s, 0) :=
        W.patch_eq_of_isOutside (hagree 1) hK.isCores.periodic ho 0
      rw [e] at hl
      exact hK.notMem_leftWall i s l hl
  · intro c
    refine ((hγ c).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq =>
      ⟨mem_univ _, hsub q hq⟩ : ContDiffOn ℝ ∞ (γ c 1) (windowBox ρ))
  · intro c q hq
    have hbox : q ∈ windowBox η := hsub q hq
    have h1 : δ 1 c q = γ c 1 q := by simp only [δ, windowCutoff_eq_one hρ0 hq, mul_one]
    have hm := hmem 1 (right_mem_Icc.2 zero_le_one) c q hbox
    rw [h1] at hm
    refine ⟨hm, ?_⟩
    have e := hwin c q.1 q.2 hbox.1 0
    rw [Int.cast_zero, zero_mul, add_zero, hG 1 c q hbox, smoothTransition.one, h1] at e
    exact e
  · exact fun c => (hrow c 1 (right_mem_Icc.2 zero_le_one)).2
  · intro c
    have h0' : ((0 : ℝ), (0 : ℂ)) ∈ windowBox ρ := ⟨by simpa using hρ0, by simpa using hρ0⟩
    have hev : γ c 1 =ᶠ[𝓝 (0 : ℝ × ℂ)] fun q => γ c (1 * Cerf.windowCutoff ρ q) q :=
      Filter.eventually_of_mem ((isOpen_windowBox ρ).mem_nhds h0') fun q hq => by
        simp [windowCutoff_eq_one hρ0 hq]
    show (fderiv ℝ (γ c 1) 0 (1, 0)).2.im ≠ 0
    rw [hev.fderiv_eq]
    exact (hdρ c 1 (right_mem_Icc.2 zero_le_one) 0 (by simp [hρ0.le])).2

end HandleCalculus.Calculus

end
