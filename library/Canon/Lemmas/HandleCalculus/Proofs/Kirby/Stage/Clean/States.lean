/-
Tubes whose strands run over graphs in the windows, with the ovals.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Strand
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Planar

/-!
# Tubes over graphs in the windows

The strands of tubes in normal form are replaced by strands over graphs which are straight at the
ends and keep away from the ovals.  The new tubes and the ovals together are tubes, and graphs
equal near the middle give isotopic tubes.

## Main definitions

* `HandleCalculus.Calculus.IsGraphs`: the admissible graphs.

## Main results

* `HandleCalculus.Calculus.IsWindowed.isTubes_state`: tubes over graphs with the ovals.
* `HandleCalculus.Calculus.IsWindowed.areStepRelated_state`: the isotopy between two of them.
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
  {ε θ : ℝ} {D : WindowData k d n} {T : Fin d → ℝ × ℂ → Y.carrier}

/-- Graphs which are straight at the ends, stay in the strip of width six, and are flat at the top
or the bottom near the middle. -/
structure IsGraphs (D : WindowData k d n) (f : Fin n → ℝ → ℝ) : Prop where
  /-- They are smooth. -/
  contDiff : ∀ c, ContDiff ℝ ∞ (f c)
  /-- They are straight at the ends. -/
  eq_line : ∀ c x, 29 / 2 ≤ |x| → f c x = D.line c x
  /-- They stay in the strip. -/
  abs_le : ∀ c x, |f c x| ≤ 3
  /-- Near the middle they are far from the oval. -/
  abs_eq : ∀ c x, |x| < 2 → |f c x| = 3

/-- The straight position is admissible. -/
theorem WindowData.isGraphs_line (D : WindowData k d n) : IsGraphs D D.line := by
  have h : ∀ c (x : ℝ), |D.line c x| = 3 := fun c x => by
    rcases D.sign_eq c with e | e <;> simp [WindowData.line, e]
  exact ⟨fun c => contDiff_const, fun c x _ => rfl, fun c x => (h c x).le, fun c x _ => h c x⟩

/-- The squeeze is short. -/
theorem abs_squeeze_lt (w : ℂ) : |(Cerf.squeeze w).re| < 2 ∧ |(Cerf.squeeze w).im| < 2 :=
  ⟨(Complex.abs_re_le_norm _).trans_lt (Cerf.norm_squeeze_lt w),
    (Complex.abs_im_le_norm _).trans_lt (Cerf.norm_squeeze_lt w)⟩

/-- A point of a strand over an admissible graph is far from the oval. -/
theorem IsGraphs.le_norm {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (c : Fin n) (x : ℝ) {a : ℝ}
    (ha : |a| < 1 / 4) : 2 ≤ ‖D.sign c • (⟨x, f c x + a⟩ : ℂ)‖ := by
  rw [norm_smul, Real.norm_eq_abs,
    show |D.sign c| = 1 by rcases D.sign_eq c with e | e <;> simp [e], one_mul]
  rcases lt_or_ge |x| 2 with hx | hx
  · have h1 := Complex.abs_im_le_norm (⟨x, f c x + a⟩ : ℂ)
    have h2 := abs_add_le (f c x + a) (-a)
    simp only [add_neg_cancel_right, abs_neg, hf.abs_eq c x hx] at h2
    dsimp only at h1
    linarith
  · exact hx.trans (Complex.abs_re_le_norm (⟨x, f c x + a⟩ : ℂ))

/-- The point of the chart of a strand. -/
theorem WindowData.piece_eq_boxPoint (D : WindowData k d n) (f : Fin n → ℝ → ℝ) (c : Fin n)
    (t : ℝ) (w : ℂ) :
    D.piece A ψ ε f c (t, w) = boxPoint k A ψ ε (D.row c)
      (D.phase c + ε * ((Cerf.squeeze w).im / 8),
        D.sign c • ⟨unsquashReal (t / D.scale c),
          f c (unsquashReal (t / D.scale c)) + (Cerf.squeeze w).re / 8⟩) :=
  rfl

/-- The point of the chart of an oval. -/
theorem ovalTube_eq_boxPoint (l : Fin k) (p : ℝ × ℂ) :
    ovalTube k A ψ ε l p = boxPoint k A ψ ε l
      (ε * (Cerf.planarTube p.1 (Cerf.squeeze p.2)).2,
        (Cerf.planarTube p.1 (Cerf.squeeze p.2)).1) :=
  rfl

/-- The oval is near the unit circle. -/
theorem norm_planarTube_squeeze_mem (p : ℝ × ℂ) :
    ‖(Cerf.planarTube p.1 (Cerf.squeeze p.2)).1‖ ∈ Ioo (3 / 4 : ℝ) (5 / 4) := by
  have h := abs_lt.1 (abs_squeeze_lt p.2).1
  simp only [Cerf.planarTube, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_pos (by linarith)]
  constructor <;> linarith

/-- Two systems of tubes which do not meet make one. -/
theorem isTubes_append {m₁ m₂ : ℕ} {T₁ : Fin m₁ → ℝ × ℂ → Y.carrier}
    {T₂ : Fin m₂ → ℝ × ℂ → Y.carrier} (h₁ : Cerf.IsTubes T₁) (h₂ : Cerf.IsTubes T₂)
    (hne : ∀ i j p q, T₁ i p ≠ T₂ j q) : Cerf.IsTubes (Fin.append T₁ T₂) where
  contMDiff := Fin.addCases (fun i => by simpa using h₁.contMDiff i)
    fun i => by simpa using h₂.contMDiff i
  periodic := Fin.addCases (fun i => by simpa using h₁.periodic i)
    fun i => by simpa using h₂.periodic i
  mfderiv_bijective := Fin.addCases
    (fun i => (Fin.append_left T₁ T₂ i).symm ▸ h₁.mfderiv_bijective i)
    fun i => (Fin.append_right T₁ T₂ i).symm ▸ h₂.mfderiv_bijective i
  injective i j s t w w' e := by
    induction i using Fin.addCases with
    | left a =>
      induction j using Fin.addCases with
      | left b =>
        simp only [Fin.append_left] at e
        obtain ⟨hab, hr⟩ := h₁.injective a b s t w w' e
        exact ⟨congrArg _ hab, hr⟩
      | right b =>
        simp only [Fin.append_left, Fin.append_right] at e
        exact absurd e (hne a b _ _)
    | right a =>
      induction j using Fin.addCases with
      | left b =>
        simp only [Fin.append_left, Fin.append_right] at e
        exact absurd e.symm (hne b a _ _)
      | right b =>
        simp only [Fin.append_right] at e
        obtain ⟨hab, hr⟩ := h₂.injective a b s t w w' e
        exact ⟨congrArg _ hab, hr⟩

namespace IsWindowed

variable (hW : IsWindowed k A j ψ ε θ D T)

include hW

/-- The phases near that of a window are small. -/
theorem abs_phase_add_le (c : Fin n) {a : ℝ} (ha : |a| ≤ 1) : |D.phase c + ε * a| ≤ θ := by
  refine (abs_add_le _ _).trans (le_trans ?_ (hW.phase_le c))
  rw [abs_mul, abs_of_pos hW.eps_mem.1]
  exact add_le_add_right (mul_le_of_le_one_right hW.eps_mem.1.le ha) _

/-- A strand over an admissible graph lies in the chart. -/
theorem piece_mem {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (c : Fin n) (x : ℝ) (w : ℂ) :
    ((D.phase c + ε * ((Cerf.squeeze w).im / 8),
        D.sign c • (⟨x, f c x + (Cerf.squeeze w).re / 8⟩ : ℂ)) : ℝ × ℂ) ∈ boxDomain ∧
      |D.phase c + ε * ((Cerf.squeeze w).im / 8)| ≤ θ := by
  obtain ⟨hr, hi⟩ := abs_squeeze_lt w
  refine ⟨⟨mem_univ _, ?_⟩, hW.abs_phase_add_le c (abs_le.2 ?_)⟩
  · show 1 / 2 < ‖_‖
    linarith [hf.le_norm c x (a := (Cerf.squeeze w).re / 8)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)]
  · have := abs_lt.1 hi
    constructor <;> linarith

/-- An oval lies in the chart. -/
theorem oval_mem (p : ℝ × ℂ) :
    ((ε * (Cerf.planarTube p.1 (Cerf.squeeze p.2)).2,
        (Cerf.planarTube p.1 (Cerf.squeeze p.2)).1) : ℝ × ℂ) ∈ boxDomain ∧
      |ε * (Cerf.planarTube p.1 (Cerf.squeeze p.2)).2| ≤ θ := by
  have hn := (norm_planarTube_squeeze_mem p).1
  refine ⟨⟨mem_univ _, show 1 / 2 < ‖_‖ by linarith⟩, le_trans ?_ hW.eps_le⟩
  rw [abs_mul, abs_of_pos hW.eps_mem.1]
  refine mul_le_of_le_one_right hW.eps_mem.1.le (abs_le.2 ?_)
  have := abs_lt.1 (abs_squeeze_lt p.2).2
  simp only [Cerf.planarTube]
  constructor <;> linarith

omit hW in
/-- A parameter in the inner window. -/
theorem lt_fifteen (c : Fin n) {t : ℝ} (ht : |t| < D.windows.inner c) :
    |t / D.scale c| < 1 ∧ |unsquashReal (t / D.scale c)| < 15 := by
  have hs := (D.scale_mem c).1
  have h1 : |t / D.scale c| < squashReal 15 := by
    rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs, mul_comm]
    exact ht
  have h2 : |t / D.scale c| < 1 :=
    h1.trans ((le_abs_self _).trans_lt (abs_squashReal_lt_one _))
  exact ⟨h2, (abs_unsquashReal_lt_iff h2).2 h1⟩

omit hW in
/-- A parameter at the end of a window. -/
theorem fifteen_le (c : Fin n) {t : ℝ} (ht : D.windows.inner c ≤ |t|)
    (ht' : |t| < D.windows.outer c) :
    |t / D.scale c| < 1 ∧ 15 ≤ |unsquashReal (t / D.scale c)| ∧
      |unsquashReal (t / D.scale c)| < 16 := by
  have hs := (D.scale_mem c).1
  have h1 : |t / D.scale c| < squashReal 16 := by
    rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs, mul_comm]
    exact ht'
  have h2 : |t / D.scale c| < 1 :=
    h1.trans ((le_abs_self _).trans_lt (abs_squashReal_lt_one _))
  refine ⟨h2, not_lt.1 fun hlt => ?_, (abs_unsquashReal_lt_iff h2).2 h1⟩
  have h3 := (abs_unsquashReal_lt_iff h2).1 hlt
  rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs, mul_comm] at h3
  exact not_lt.2 ht h3

/-- At the ends of the windows the new strands are the old tubes. -/
theorem piece_eq_tube {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (c : Fin n) (t : ℝ) (w : ℂ)
    (ht : D.windows.inner c ≤ |t|) (ht' : |t| < D.windows.outer c) :
    D.piece A ψ ε f c (t, w) = T (D.windows.comp c) (D.windows.mid c + t, w) := by
  obtain ⟨-, h15, -⟩ := fifteen_le c ht ht'
  refine Eq.trans ?_ (hW.eq_window c t w ht').symm
  rw [WindowData.piece_eq_boxPoint, WindowData.piece_eq_boxPoint,
    hf.eq_line c _ (by linarith)]

/-- A point of a tube outside the inner windows which is in the chart of a row at a small phase
lies at the end of the strand of a window of that row. -/
theorem exists_of_isOutside {i : Fin d} {s : ℝ} (hs : D.windows.IsOutside i s) {w : ℂ}
    {l : Fin k} {p : ℝ × ℂ} (hp : p ∈ boxDomain) (hφ : |p.1| ≤ θ) (hre : |p.2.re| < 16)
    (him : |p.2.im| < 16) (e : T i (s, w) = boxPoint k A ψ ε l p) :
    ∃ (c : Fin n) (z : ℤ) (x : ℝ), D.comp c = i ∧ D.row c = l ∧ 15 ≤ |x| ∧
      |s - D.mid c - z * (2 * π)| < D.windows.outer c ∧
      boxPoint k A ψ ε l p = boxPoint k A ψ ε l (D.phase c + ε * ((Cerf.squeeze w).im / 8),
        D.sign c • ⟨x, D.line c x + (Cerf.squeeze w).re / 8⟩) := by
  obtain ⟨c, z, hc, hl, hlt⟩ := hW.clear i s w l p.1 p.2 hφ hre him hp.2 e
  obtain ⟨-, h15, -⟩ := fifteen_le c (hs c z hc) hlt
  refine ⟨c, z, _, hc, hl, h15, hlt, e.symm.trans ?_⟩
  subst hc hl
  conv_lhs => rw [show s = D.mid c + (s - D.mid c - z * (2 * π)) + z * (2 * π) by ring]
  rw [Cerf.apply_add_int (hW.isTubes.periodic _), hW.eq_window c _ w hlt]
  rfl

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- Two strands over admissible graphs meet only in one point of one of them. -/
theorem piece_injective {f g : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (hg : IsGraphs D g)
    {c c' : Fin n} {x x' : ℝ} {w w' : ℂ}
    (e : boxPoint k A ψ ε (D.row c) (D.phase c + ε * ((Cerf.squeeze w).im / 8),
        D.sign c • ⟨x, f c x + (Cerf.squeeze w).re / 8⟩) =
      boxPoint k A ψ ε (D.row c') (D.phase c' + ε * ((Cerf.squeeze w').im / 8),
        D.sign c' • ⟨x', g c' x' + (Cerf.squeeze w').re / 8⟩)) :
    c = c' ∧ x = x' ∧ (f c x = g c' x' → w = w') := by
  obtain ⟨hl, hp⟩ := h.boxPoint_injective hW.eps_mem (hW.piece_mem hf c x w).1
    (hW.piece_mem hg c' x' w').1 ((hW.piece_mem hf c x w).2.trans hW.theta_le)
    ((hW.piece_mem hg c' x' w').2.trans hW.theta_le) e
  obtain ⟨hφ, hu⟩ := Prod.mk.inj hp
  obtain rfl : c = c' := by
    by_contra hne
    have h1 := hW.phase_apart c c' hl hne
    have h2 := abs_lt.1 (abs_squeeze_lt w).2
    have h3 := abs_lt.1 (abs_squeeze_lt w').2
    rw [show D.phase c - D.phase c' =
      ε * ((Cerf.squeeze w').im / 8 - (Cerf.squeeze w).im / 8) by linarith, abs_mul,
      abs_of_pos hW.eps_mem.1] at h1
    have h4 : |(Cerf.squeeze w').im / 8 - (Cerf.squeeze w).im / 8| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [hW.eps_mem.1]
  have hne : D.sign c ≠ 0 := by rcases D.sign_eq c with e | e <;> simp [e]
  obtain ⟨hx, hy⟩ := Complex.ext_iff.1 (smul_right_injective ℂ hne hu)
  refine ⟨rfl, hx, fun hfg => Cerf.injective_squeezeMix le_rfl zero_le_one (by norm_num) ?_⟩
  simp only at hy
  show Cerf.squeeze w = Cerf.squeeze w'
  exact Complex.ext (by linarith)
    (by linarith [mul_left_cancel₀ hW.eps_mem.1.ne' (add_left_cancel hφ)])

/-- Strands avoid the ovals. -/
theorem piece_ne_oval {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (c : Fin n) (x : ℝ) (w : ℂ)
    (l : Fin k) (p : ℝ × ℂ) :
    boxPoint k A ψ ε (D.row c) (D.phase c + ε * ((Cerf.squeeze w).im / 8),
        D.sign c • ⟨x, f c x + (Cerf.squeeze w).re / 8⟩) ≠ ovalTube k A ψ ε l p := fun e => by
  obtain ⟨-, hp⟩ := h.boxPoint_injective hW.eps_mem (hW.piece_mem hf c x w).1 (hW.oval_mem p).1
    ((hW.piece_mem hf c x w).2.trans hW.theta_le) ((hW.oval_mem p).2.trans hW.theta_le)
    (e.trans (ovalTube_eq_boxPoint l p))
  have h1 := hf.le_norm c x (a := (Cerf.squeeze w).re / 8) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [(abs_squeeze_lt w).1])
  rw [(Prod.mk.inj hp).2] at h1
  linarith [(norm_planarTube_squeeze_mem p).2]

/-- Outside the windows the tubes avoid the new strands. -/
theorem piece_ne_tube {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (c : Fin n) (t : ℝ) (i : Fin d)
    (s : ℝ) (ht : |t| < D.windows.inner c) (hs : D.windows.IsOutside i s) (w w' : ℂ) :
    D.piece A ψ ε f c (t, w) ≠ T i (s, w') := fun e => by
  obtain ⟨-, hx⟩ := lt_fifteen c ht
  rw [WindowData.piece_eq_boxPoint] at e
  obtain ⟨hr, hi⟩ := abs_squeeze_lt w
  obtain ⟨hm, hφ⟩ := hW.piece_mem hf c (unsquashReal (t / D.scale c)) w
  have hsg : |D.sign c| = 1 := by rcases D.sign_eq c with e | e <;> simp [e]
  obtain ⟨c', z, x, -, hl, h15, -, e'⟩ := hW.exists_of_isOutside hs hm hφ
    (by simpa [abs_mul, hsg] using hx.trans (by norm_num))
    (by
      simp only [Complex.smul_im, smul_eq_mul, abs_mul, hsg, one_mul]
      refine (abs_add_le _ _).trans_lt ?_
      have := hf.abs_le c (unsquashReal (t / D.scale c))
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith) e.symm
  rw [← hl] at e'
  conv_lhs at e' => rw [hl]
  obtain ⟨-, hxx, -⟩ := hW.piece_injective h hf D.isGraphs_line e'
  rw [hxx] at hx
  linarith

/-- A strand is a smooth chart of its window, also with the graph as a parameter. -/
theorem contMDiffOn_piece {F : ℝ → Fin n → ℝ → ℝ}
    (hF : ∀ u, IsGraphs D (F u)) (hFs : ∀ c, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 c q.2)
    (c : Fin n) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      (fun q : ℝ × ℝ × ℂ => D.piece A ψ ε (F q.1) c q.2) {q | |q.2.1| < D.windows.outer c} := by
  set G : ℝ × ℝ × ℂ → ℝ × ℂ := fun q =>
    (D.phase c + ε * ((Cerf.squeeze q.2.2).im / 8),
      D.sign c • ⟨unsquashReal (q.2.1 / D.scale c),
        F q.1 c (unsquashReal (q.2.1 / D.scale c)) + (Cerf.squeeze q.2.2).re / 8⟩)
  have hsq : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => Cerf.squeeze q.2.2 :=
    (Cerf.contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk
      (contDiff_snd.comp contDiff_snd)))
  have hG : ∀ q : ℝ × ℝ × ℂ, |q.2.1| < D.windows.outer c → ContDiffAt ℝ ∞ G q := fun q hq => by
    have hs := (D.scale_mem c).1
    have hv : |q.2.1 / D.scale c| < 1 := by
      rw [abs_div, abs_of_pos hs, div_lt_one hs]
      exact hq.trans_le (mul_le_of_le_one_right hs.le
        ((le_abs_self _).trans (abs_squashReal_lt_one 16).le))
    have hx : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => unsquashReal (q.2.1 / D.scale c)) q :=
      (contDiffAt_unsquashReal hv).comp q
        ((contDiff_fst.comp contDiff_snd).div_const (D.scale c)).contDiffAt
    have hy : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ =>
        F q.1 c (unsquashReal (q.2.1 / D.scale c)) + (Cerf.squeeze q.2.2).re / 8) q :=
      ((hFs c).contDiffAt.comp q (contDiffAt_fst.prodMk hx)).add
        ((Complex.reCLM.contDiff.comp hsq).div_const 8).contDiffAt
    exact (contDiffAt_const.add (contDiffAt_const.mul
      ((Complex.imCLM.contDiff.comp hsq).div_const 8).contDiffAt)).prodMk
      ((contDiffAt_const (c := D.sign c)).smul
        ((Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q
          (hx.prodMk hy)).congr_of_eventuallyEq (.of_forall fun q => by
            apply Complex.ext <;> simp)))
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
      fun q : ℝ × ℝ × ℂ => q :=
    contMDiff_fst.prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))
  have hGo : ContDiffOn ℝ ∞ G {q : ℝ × ℝ × ℂ | |q.2.1| < D.windows.outer c} := fun q hq =>
    (hG q hq).contDiffWithinAt
  have hGm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ G
      {q | |q.2.1| < D.windows.outer c} :=
    (hGo.fst.contMDiffOn.comp hι.contMDiffOn fun _ hq => hq).prodMk
      (hGo.snd.contMDiffOn.comp hι.contMDiffOn fun _ hq => hq)
  exact ((h.contMDiffOn_boxPoint hW.eps_mem (D.row c)).comp hGm
    fun q _ => (hW.piece_mem (hF q.1) c _ _).1).congr fun q _ => rfl

/-- In a window a strand has bijective differentials. -/
theorem bijective_mfderiv_piece {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (c : Fin n) (t : ℝ)
    (w : ℂ) (ht : |t| < D.windows.outer c) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (D.piece A ψ ε f c) (t, w) ∧
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (D.piece A ψ ε f c) (t, w)) := by
  have hs := (D.scale_mem c).1
  have hv : |t / D.scale c| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_one hs]
    exact ht.trans_le (mul_le_of_le_one_right hs.le
      ((le_abs_self _).trans (abs_squashReal_lt_one 16).le))
  set G : ℝ × ℂ → ℝ × ℂ := fun p =>
    (D.phase c + ε * ((Cerf.squeeze p.2).im / 8),
      D.sign c • ⟨unsquashReal (p.1 / D.scale c),
        f c (unsquashReal (p.1 / D.scale c)) + (Cerf.squeeze p.2).re / 8⟩)
  have hsq : ContDiff ℝ ∞ Cerf.squeeze :=
    Cerf.contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contDiff_id)
  have hu : ContDiffAt ℝ ∞ (fun r : ℝ => unsquashReal (r / D.scale c)) t :=
    (contDiffAt_unsquashReal hv).comp t (contDiff_id.div_const _).contDiffAt
  have hl : ∀ r, |r| < 1 → squashReal (unsquashReal r) = r := fun r => squashReal_unsquashReal
  obtain ⟨a, ha, hda⟩ : ∃ a : ℝ, a ≠ 0 ∧
      HasDerivAt (fun r : ℝ => unsquashReal (r / D.scale c)) a t := by
    refine ⟨_, fun h0 => ?_, (hu.differentiableAt (by simp)).hasDerivAt⟩
    have h1 := ((contDiff_squashReal.differentiable (by simp)
      (unsquashReal (t / D.scale c))).hasDerivAt.comp t
        (hu.differentiableAt (by simp)).hasDerivAt)
    rw [h0, mul_zero] at h1
    have h2 : HasDerivAt (fun r : ℝ => r / D.scale c) (1 / D.scale c) t :=
      (hasDerivAt_id t).div_const _
    have hnhds : ∀ᶠ r in 𝓝 t, |r / D.scale c| < 1 :=
      ((continuous_id.div_const _).abs.continuousAt (x := t)).eventually_lt continuousAt_const hv
    have h3 := h2.unique (h1.congr_of_eventuallyEq
      (hnhds.mono fun r hr => (hl _ hr).symm))
    exact one_div_ne_zero hs.ne' h3
  set Q := fderiv ℝ Cerf.squeeze w
  have hQ : HasFDerivAt Cerf.squeeze Q w := (hsq.differentiable (by simp) w).hasFDerivAt
  have hf' := ((hf.contDiff c).differentiable (by simp) (unsquashReal (t / D.scale c))).hasDerivAt
  have hX : HasFDerivAt (fun p : ℝ × ℂ => unsquashReal (p.1 / D.scale c))
      (a • ContinuousLinearMap.fst ℝ ℝ ℂ) (t, w) :=
    hda.comp_hasFDerivAt (f := Prod.fst) (t, w) hasFDerivAt_fst
  have hZ : HasFDerivAt (fun p : ℝ × ℂ => Cerf.squeeze p.2)
      (Q.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, w) :=
    hQ.comp (f := Prod.snd) (t, w) hasFDerivAt_snd
  have hG : HasFDerivAt G _ (t, w) :=
    ((((Complex.imCLM.hasFDerivAt.comp (t, w) hZ).mul_const (1 / 8 : ℝ)).const_mul ε).const_add
      (D.phase c)).congr_of_eventuallyEq (.of_forall fun p => by simp [div_eq_mul_inv]) |>.prodMk
    (((Complex.equivRealProdCLM.symm.hasFDerivAt.comp (t, w) (hX.prodMk
      ((hf'.comp_hasFDerivAt (t, w) hX).add
        ((Complex.reCLM.hasFDerivAt.comp (t, w) hZ).mul_const (1 / 8 : ℝ))))).const_smul
      (D.sign c)).congr_of_eventuallyEq (.of_forall fun p => by
        apply Complex.ext <;> simp [div_eq_mul_inv]))
  have hinj : Injective (fderiv ℝ G (t, w)) := by
    rw [hG.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv0
    have hne : D.sign c ≠ 0 := by rcases D.sign_eq c with e | e <;> simp [e]
    simp [hW.eps_mem.1.ne'] at h1
    simp [hne, Complex.ext_iff, ha] at h2
    obtain ⟨hv1, hv2⟩ := h2
    rw [hv1] at hv2
    simp at hv2
    have hQi : Injective Q := Cerf.injective_fderiv_squeezeMix le_rfl zero_le_one (by norm_num) w
    exact Prod.ext hv1 (hQi ((Complex.ext hv2 h1 : Q v.2 = 0).trans (map_zero Q).symm))
  obtain ⟨hm, -⟩ := hW.piece_mem hf c (unsquashReal (t / D.scale c)) w
  have hbox := ((h.contMDiffOn_boxPoint hW.eps_mem (D.row c)).contMDiffAt
    (isOpen_boxDomain.mem_nhds hm)).mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) G (t, w) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hG.differentiableAt.mdifferentiableAt
  have heq : D.piece A ψ ε f c = boxPoint k A ψ ε (D.row c) ∘ G := rfl
  refine ⟨heq ▸ hbox.comp (t, w) hGd, ?_⟩
  rw [heq, mfderiv_comp (t, w) hbox hGd, Cerf.mfderiv_prod_eq_fderiv]
  exact (h.bijective_mfderiv_boxPoint hW.eps_mem (D.row c) hm).comp
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ G (t, w)).toLinearMap)).1 hinj⟩

/-- The ovals are tubes. -/
theorem isTubes_oval : Cerf.IsTubes (ovalTube k A ψ ε) := by
  set G : ℝ × ℂ → ℝ × ℂ := fun p =>
    (ε * (Cerf.planarTube p.1 (Cerf.squeeze p.2)).2, (Cerf.planarTube p.1 (Cerf.squeeze p.2)).1)
  have hsq : ContDiff ℝ ∞ Cerf.squeeze :=
    Cerf.contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contDiff_id)
  have hQ : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, Cerf.squeeze p.2) :=
    contDiff_fst.prodMk (hsq.comp contDiff_snd)
  have hP : ContDiff ℝ ∞ fun p : ℝ × ℂ => Cerf.planarTube p.1 (Cerf.squeeze p.2) :=
    Cerf.contDiff_planarTube.comp hQ
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_const.mul (contDiff_snd.comp hP)).prodMk (contDiff_fst.comp hP)
  have hre : ∀ w, -8 < (Cerf.squeeze w).re := fun w => by
    linarith [(abs_lt.1 (abs_squeeze_lt w).1).1]
  have hinj : ∀ p, Injective (fderiv ℝ G p) := fun p => by
    set L := fderiv ℝ (fun q : ℝ × ℂ => Cerf.planarTube q.1 q.2) (p.1, Cerf.squeeze p.2)
    set Q := fderiv ℝ (fun q : ℝ × ℂ => (q.1, Cerf.squeeze q.2)) p
    have hc : HasFDerivAt (fun q : ℝ × ℂ => Cerf.planarTube q.1 (Cerf.squeeze q.2)) (L.comp Q) p :=
      ((Cerf.contDiff_planarTube.differentiable (by simp) _).hasFDerivAt).comp
        (g := fun q : ℝ × ℂ => Cerf.planarTube q.1 q.2) p
        (hQ.differentiable (by simp) p).hasFDerivAt
    have hd : HasFDerivAt G _ p :=
      (((hasFDerivAt_snd.comp p hc).const_mul ε).prodMk (hasFDerivAt_fst.comp p hc))
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    have hLQ : L (Q v) = 0 := Prod.ext h2 (by
      simpa [hW.eps_mem.1.ne'] using h1)
    have hQi : Injective Q := (Cerf.bijective_fderiv_normal hsq
      (Cerf.injective_fderiv_squeezeMix le_rfl zero_le_one (by norm_num)) p).1
    exact hQi ((Cerf.injective_fderiv_planarTube_of_re (hre p.2) (hLQ.trans (map_zero L).symm)
      ).trans (map_zero Q).symm)
  have hmem : ∀ p, G p ∈ boxDomain := fun p => (hW.oval_mem p).1
  have heq : ∀ l, ovalTube k A ψ ε l = boxPoint k A ψ ε l ∘ G := fun l => rfl
  refine ⟨fun l => ?_, fun l t w => ?_, fun l p => ?_, fun l l' s t w w' e => ?_⟩
  · exact heq l ▸ (h.contMDiffOn_boxPoint hW.eps_mem l).comp_contMDiff
      (Cerf.contMDiff_prod_of_contDiff hG) hmem
  · rw [ovalTube_eq_boxPoint, ovalTube_eq_boxPoint]
    simp [Cerf.planarTube]
  · rw [heq l, mfderiv_comp p
      (((h.contMDiffOn_boxPoint hW.eps_mem l).contMDiffAt
        (isOpen_boxDomain.mem_nhds (hmem p))).mdifferentiableAt (by simp))
      ((Cerf.contMDiff_prod_of_contDiff hG).mdifferentiable (by simp) p),
      Cerf.mfderiv_prod_eq_fderiv]
    exact (h.bijective_mfderiv_boxPoint hW.eps_mem l (hmem p)).comp ⟨hinj p,
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ G p).toLinearMap)).1 (hinj p)⟩
  · obtain ⟨hl, hp⟩ := h.boxPoint_injective hW.eps_mem (hmem (s, w)) (hmem (t, w'))
      ((hW.oval_mem (s, w)).2.trans hW.theta_le) ((hW.oval_mem (t, w')).2.trans hW.theta_le)
      (e : boxPoint k A ψ ε l (G (s, w)) = boxPoint k A ψ ε l' (G (t, w')))
    obtain ⟨h1, h2⟩ := Prod.mk.inj hp
    obtain ⟨hw, z, hz⟩ := Cerf.planarTube_eq_imp_of_re (hre w) (hre w')
      (Prod.ext h2 (mul_left_cancel₀ hW.eps_mem.1.ne' h1))
    exact ⟨hl, Cerf.injective_squeezeMix le_rfl zero_le_one (by norm_num) hw, z, hz⟩

/-- The tubes over admissible graphs are tubes. -/
theorem isTubes_patch {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) :
    Cerf.IsTubes (D.windows.patch T (D.piece A ψ ε f)) := by
  have hend := fun c t w h1 h2 => hW.piece_eq_tube hf c t w h1 h2
  have hs := D.windows.contMDiff_patch (K := fun _ => D.piece A ψ ε f) hW.isTubes.contMDiff
    hW.isTubes.periodic
    (hW.contMDiffOn_piece h (F := fun _ => f) (fun _ => hf)
      fun c => (hf.contDiff c).comp contDiff_snd)
    (fun _ => hend)
  refine ⟨fun i => ?_, fun i => D.windows.patch_periodic hend hW.isTubes.periodic i,
    fun i p => D.windows.bijective_mfderiv_patch hend hW.isTubes.periodic
      (fun c t ht => hW.bijective_mfderiv_piece h hf c t _ ht)
      (hW.isTubes.mfderiv_bijective i _),
    fun i l s t w w' e => D.windows.injective_patch (S := univ) hend hW.isTubes.periodic
      (fun i l s t w _ w' _ => hW.isTubes.injective i l s t w w') ?_
      (fun c t i s ht hs w _ w' _ => hW.piece_ne_tube h hf c t i s ht hs w w')
      i l s t w trivial w' trivial e⟩
  · exact (hs i).comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  · intro c c' t t' ht ht' w _ w' _ e
    obtain ⟨hv, -⟩ := lt_fifteen c ht
    obtain ⟨hv', -⟩ := lt_fifteen c' ht'
    rw [WindowData.piece_eq_boxPoint, WindowData.piece_eq_boxPoint] at e
    obtain ⟨rfl, hx, hw⟩ := hW.piece_injective h hf hf e
    have hx' := congrArg squashReal hx
    rw [squashReal_unsquashReal hv, squashReal_unsquashReal hv'] at hx'
    exact ⟨rfl, (div_left_inj' (D.scale_mem c).1.ne').1 hx', hw (by rw [hx])⟩

/-- The tubes over admissible graphs avoid the ovals. -/
theorem patch_ne_oval {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (i : Fin d) (l : Fin k)
    (p q : ℝ × ℂ) : D.windows.patch T (D.piece A ψ ε f) i p ≠ ovalTube k A ψ ε l q := by
  obtain ⟨s, w⟩ := p
  intro e
  rcases D.windows.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | hs
  · rw [D.windows.patch_eq c z (ht.trans (D.windows.inner_lt c)),
      WindowData.piece_eq_boxPoint] at e
    exact hW.piece_ne_oval h hf c _ w l q e
  · rw [D.windows.patch_eq_of_isOutside (fun c t w h1 h2 => hW.piece_eq_tube hf c t w h1 h2)
      hW.isTubes.periodic hs, ovalTube_eq_boxPoint] at e
    obtain ⟨hm, hφ⟩ := hW.oval_mem q
    have hn := (norm_planarTube_squeeze_mem q).2
    obtain ⟨c, z, x, -, hl, -, -, e'⟩ := hW.exists_of_isOutside hs hm hφ
      ((Complex.abs_re_le_norm _).trans_lt (by linarith))
      ((Complex.abs_im_le_norm _).trans_lt (by linarith)) e
    subst hl
    exact hW.piece_ne_oval h D.isGraphs_line c x w _ q
      (e'.symm.trans (ovalTube_eq_boxPoint _ _).symm)

/-- The tubes over admissible graphs and the ovals are tubes. -/
theorem isTubes_state {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) :
    Cerf.IsTubes (Fin.append (D.windows.patch T (D.piece A ψ ε f)) (ovalTube k A ψ ε)) :=
  isTubes_append (hW.isTubes_patch h hf) (hW.isTubes_oval h) (hW.patch_ne_oval h hf)

/-- The node of the tubes over admissible graphs and the ovals is regular. -/
theorem isRegular_state {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) :
    (tubeNode k (pairCentre k) j
      (Fin.append (D.windows.patch T (D.piece A ψ ε f)) (ovalTube k A ψ ε))).IsRegular :=
  ⟨(isRegular_cut h.cutData).contMDiff_cut, (isRegular_cut h.cutData).mfderiv_ne_zero,
    h.isLevelCopy.isTubeSystem (hW.isTubes_state h hf)⟩

/-- Graphs equal near the middle give tubes joined by an isotopy. -/
theorem areStepRelated_state {f g : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (hg : IsGraphs D g)
    (he : ∀ c x, |x| < 2 → f c x = g c x) :
    AreStepRelated
      (tubeNode k (pairCentre k) j
        (Fin.append (D.windows.patch T (D.piece A ψ ε f)) (ovalTube k A ψ ε)))
      (tubeNode k (pairCentre k) j
        (Fin.append (D.windows.patch T (D.piece A ψ ε g)) (ovalTube k A ψ ε))) := by
  set F : ℝ → Fin n → ℝ → ℝ := fun u c x =>
    f c x + smoothTransition u * (g c x - f c x)
  have hF : ∀ u, IsGraphs D (F u) := fun u => by
    refine ⟨fun c => (hf.contDiff c).add (contDiff_const.mul ((hg.contDiff c).sub (hf.contDiff c))),
      fun c x hx => ?_, fun c x => ?_, fun c x hx => ?_⟩
    · simp [F, hf.eq_line c x hx, hg.eq_line c x hx]
    · have h1 := abs_le.1 (hf.abs_le c x)
      have h2 := abs_le.1 (hg.abs_le c x)
      have h3 := smoothTransition.nonneg u
      have h4 := smoothTransition.le_one u
      exact abs_le.2 ⟨by simp only [F]; nlinarith, by simp only [F]; nlinarith⟩
    · simp [F, ← he c x hx, hf.abs_eq c x hx]
  have hFs : ∀ c, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 c q.2 := fun c =>
    ((hf.contDiff c).comp contDiff_snd).add ((smoothTransition.contDiff.comp contDiff_fst).mul
      (((hg.contDiff c).comp contDiff_snd).sub ((hf.contDiff c).comp contDiff_snd)))
  have hs := D.windows.contMDiff_patch (K := fun u => D.piece A ψ ε (F u)) hW.isTubes.contMDiff
    hW.isTubes.periodic (hW.contMDiffOn_piece h hF hFs)
    fun u c t w h1 h2 => hW.piece_eq_tube (hF u) c t w h1 h2
  have hall : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞ fun q : ℝ × ℝ × ℂ =>
      Fin.append (D.windows.patch T (D.piece A ψ ε (F q.1))) (ovalTube k A ψ ε) i q.2 := by
    refine Fin.addCases (fun i => ?_) fun l => ?_
    · simpa using hs i
    · simpa [comp_def] using ((hW.isTubes_oval h).contMDiff l).comp contMDiff_snd
  refine Relation.EqvGen.rel _ _
    ⟨hW.isRegular_state h hf, hW.isRegular_state h hg, Or.inl ⟨tubeNode_low_eq .., tubeNode_level_eq ..,
      Equiv.refl (Fin (d + k)),
      fun u i => j ∘ Fin.append (D.windows.patch T (D.piece A ψ ε (F u))) (ovalTube k A ψ ε) i,
      fun i => h.isLevelCopy.1.comp (hall i),
      fun u => h.isLevelCopy.isTubeSystem (hW.isTubes_state h (hF u)), ?_, fun i => ?_⟩⟩
  · have e0 : F 0 = f := by funext c x; simp [F, smoothTransition.zero]
    simp only [e0]
    rfl
  · have e1 : F 1 = g := by funext c x; simp [F, smoothTransition.one]
    simp only [e1]
    rfl


end IsWindowed

end HandleCalculus.Calculus

end
