/-
Vertical strands through a flat disk are drawn by a diagram.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Carried
import Canon.Lemmas.Kirby.EmbeddedTangle.Moved
import Canon.Lemmas.Kirby.EmbeddedTangle.StrandRow
import Canon.Lemmas.Kirby.EmbeddedTangle.TiltedDisk
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedPerturbation
import Canon.Lemmas.RibbonGraph.EmbeddedDisc
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnExists

/-!
# A dotted unknot in a row of vertical strands

Vertical strands, some of which pierce a flat round disk, are drawn by the diagram in which a dotted
unknot encircles these strands: the disk is tilted, and then the diagram is the given one up to
isotopy of the plane.

## Main results

* `Kirby.exists_draws_tiltedDisk`: vertical strands with a tilted disk are drawn by a diagram.
* `Kirby.isDrawable_row`: vertical strands with a flat disk are drawn by a diagram, up to an isotopy
  of the box.
-/

open Function Metric Set TangleB Manifold StatementNotions StatementNotions.KirbyDrawing
open RibbonGraphB (discCoords)
open scoped ContDiff

noncomputable section

namespace Kirby

variable {s t : ℝ}

/-- **A dotted unknot around some strands of a row** is drawn by a diagram. -/
theorem exists_draws_ring (u v w : List Bool) :
    ∃ (k l : ℕ) (D : KirbyDiagram k l) (a : ℕ) (K : KirbyTangle a 0 1)
      (L₁ L₂ L₃ : List (ℝ × Bool)) (s t : ℝ), Draws D K ∧ K.height = 1 ∧
        IsRow L₁ L₂ L₃ s t K.width ∧
          (L₁.map Prod.snd = u ∧ L₂.map Prod.snd = v ∧ L₃.map Prod.snd = w) ∧
          K.orientedCarrier = strandRays (L₁ ++ L₂ ++ L₃) 1 ∧
            K.disk 0 =
              tiltedDisk (fun x => (s + t) / 2 + (t - s) / 2 * x) (1 / 2) (1 / 2) (1 / 4) := by
  let I (w : List Bool) : KirbyTangle w.length 0 0 := .ofDisks (FramedTangleB.strands w)
    (fun i => i.elim0) (FramedTangleB.strands_isBlackboard w)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hI (w : List Bool) : Draws (KirbyDiagram.id w.length) (I w) := .id w rfl
  have h₁ := FramedTangleB.isTensor_tensor (I u).toFramedTangleB
    (KirbyTangle.ring v true).toFramedTangleB rfl
  have d₁ := KirbyTangle.range_disk_juxtapose h₁
  have D₁ := (hI u).tensor (.ring v true) h₁.1 d₁ (hasRegularProjection_of_isTensor
    (hasRegularProjection_of_draws (hI u)) (hasRegularProjection_of_draws (.ring v true)) h₁.1 d₁)
  have h₂ := FramedTangleB.isTensor_tensor (KirbyTangle.juxtapose h₁).toFramedTangleB
    (I w).toFramedTangleB rfl
  have d₂ := KirbyTangle.range_disk_juxtapose h₂
  have D₂ := D₁.tensor (hI w) h₂.1 d₂ (hasRegularProjection_of_isTensor
    (hasRegularProjection_of_draws D₁) (hasRegularProjection_of_draws (hI w)) h₂.1 d₂)
  have lu := le_max_left 1 (u.length : ℝ)
  have lv := le_max_left 1 (v.length : ℝ)
  have lw := le_max_left 1 (w.length : ℝ)
  set U : ℝ := max 1 (u.length : ℝ)
  set V : ℝ := max 1 (v.length : ℝ)
  set W : ℝ := max 1 (w.length : ℝ)
  have hw₁ : (KirbyTangle.juxtapose h₁).width = U + V := rfl
  have hw₂ : (KirbyTangle.juxtapose h₂).width = U + V + W := rfl
  refine ⟨_, _, _, _, KirbyTangle.juxtapose h₂, places 0 u, places U v, places (U + V) w,
    U + 1 / 4, U + V - 1 / 4, D₂, rfl, ?_,
    ⟨map_snd_places _ _, map_snd_places _ _, map_snd_places _ _⟩, ?_, ?_⟩
  · rw [hw₂]
    refine isRow_of_mem (pairwise_places _ _) (pairwise_places _ _) (pairwise_places _ _)
      (by linarith) (by linarith) (by linarith) (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_ <;>
    obtain ⟨h, h'⟩ := mem_places hp <;> constructor <;> linarith
  · have e₁ : (KirbyTangle.juxtapose h₁).orientedCarrier = _ := h₁.1.orientedCarrier_eq_union
    have e₂ : (KirbyTangle.juxtapose h₂).orientedCarrier = _ := h₂.1.orientedCarrier_eq_union
    have c₁ : (I u).orientedCarrier = strandRays (places 0 u) 1 := orientedCarrier_strands_eq u
    have c₂ : (KirbyTangle.ring v true).orientedCarrier = strandRays (places 0 v) 1 :=
      orientedCarrier_strands_eq v
    have c₃ : (I w).orientedCarrier = strandRays (places 0 w) 1 := orientedCarrier_strands_eq w
    rw [e₂, e₁, c₁, c₂, c₃, image_add_strandRays_places, image_add_strandRays_places,
      strandRays_append, strandRays_append, hw₁]
    simp only [add_zero]
    rfl
  · have h : (KirbyTangle.juxtapose h₂).disk 0 ∈ range (KirbyTangle.juxtapose h₂).disk := ⟨0, rfl⟩
    rw [d₂, d₁, range_eq_empty (I u).disk, range_eq_empty (I w).disk, image_empty, union_empty,
      empty_union] at h
    obtain ⟨_, ⟨i, rfl⟩, h⟩ := h
    rw [← h]
    funext z
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change V / 2 + (V / 2 - 1 / 4) * z.re + U = _
      simp only [tiltedDisk]
      ring
    · change z.im / 2 + 0 = _
      simp only [tiltedDisk]
      ring
    · change 1 / 2 + z.im / 4 + 0 = _
      simp only [tiltedDisk]
      ring

/-- A diffeomorphism of the line between two intervals is isotopic to an affine one. -/
theorem exists_isotopy_affine {f : ℝ → ℝ} (hf : IsIncrDiffeo f) {x r : ℝ} (hr : 0 < r)
    (hs : f s = x - r) (ht : f t = x + r) :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) ∧
      (φ 0 = fun y => f ((s + t) / 2 + (t - s) / 2 * y)) ∧ (φ 1 = fun y => x + r * y) ∧
        ∀ τ, (∀ y, 0 < deriv (φ τ) y) ∧ φ τ (-1) = x - r ∧ φ τ 1 = x + r := by
  have hst : s < t := hf.strictMono.lt_iff_lt.1 (by linarith)
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨fun τ y => (1 - Real.smoothTransition τ) * f ((s + t) / 2 + (t - s) / 2 * y) +
    Real.smoothTransition τ * (x + r * y), ?_, by simp, by simp, fun τ => ⟨fun y => ?_, ?_, ?_⟩⟩
  · exact ((contDiff_const.sub (hσ.comp contDiff_fst)).mul (hf.1.comp
      (contDiff_const.add (contDiff_const.mul contDiff_snd)))).add ((hσ.comp contDiff_fst).mul
        (contDiff_const.add (contDiff_const.mul contDiff_snd)))
  · have h₁ := (((hf.1.differentiable (by simp) ((s + t) / 2 + (t - s) / 2 * y)).hasDerivAt.comp y
      (((hasDerivAt_id y).const_mul ((t - s) / 2)).const_add ((s + t) / 2))).const_mul
        (1 - Real.smoothTransition τ)).add ((((hasDerivAt_id y).const_mul r).const_add x).const_mul
          (Real.smoothTransition τ))
    refine lt_of_lt_of_eq ?_ h₁.deriv.symm
    have h0 := Real.smoothTransition.nonneg τ
    have h1 := Real.smoothTransition.le_one τ
    have hd := mul_pos (hf.deriv_pos ((s + t) / 2 + (t - s) / 2 * y)) (half_pos (sub_pos.2 hst))
    simp only [mul_one]
    obtain h | h := h0.eq_or_lt
    · rw [← h]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) hd.le) (mul_pos h hr)
  · simp only [show (s + t) / 2 + (t - s) / 2 * -1 = s by ring, hs]
    ring
  · simp only [show (s + t) / 2 + (t - s) / 2 * 1 = t by ring, ht]
    ring

/-- A row of vertical strands with a tilted disk is moved by isotopies of the plane to all such rows
with the same directions. -/
theorem exists_isPlanarIsotopic_of_isRow {a : ℕ} {T : FramedTangleB a 0} (hb : T.IsBlackboard)
    {x r q : ℝ} (hr : r ∈ Ioo 0 1) (hx : r < x ∧ x + r < T.width) (hq : 0 < q)
    (hq' : q < T.height / 2) {L₁ L₂ L₃ L₁' L₂' L₃' : List (ℝ × Bool)}
    (hL : IsRow L₁ L₂ L₃ (x - r) (x + r) T.width)
    (hne : ∀ p ∈ L₁ ++ L₂ ++ L₃, p.1 ≠ x - r ∧ p.1 ≠ x + r)
    (hc : T.orientedCarrier = strandRays (L₁ ++ L₂ ++ L₃) T.height) {a' : ℕ}
    {K₀ : KirbyTangle a' 0 1} (hh₀ : K₀.height = 1) (hL' : IsRow L₁' L₂' L₃' s t K₀.width)
    (e₁ : L₁'.map Prod.snd = L₁.map Prod.snd) (e₂ : L₂'.map Prod.snd = L₂.map Prod.snd)
    (e₃ : L₃'.map Prod.snd = L₃.map Prod.snd)
    (hc₀ : K₀.orientedCarrier = strandRays (L₁' ++ L₂' ++ L₃') 1)
    (hd₀ : K₀.disk 0 =
      tiltedDisk (fun x => (s + t) / 2 + (t - s) / 2 * x) (1 / 2) (1 / 2) (1 / 4)) :
    ∃ (h : a' = a) (K : KirbyTangle a 0 1), (h ▸ K₀).IsPlanarIsotopic K ∧ K.toFramedTangleB = T ∧
      K.disk 0 = tiltedDisk (fun t => x + r * t) r (T.height / 2) q := by
  have hh := T.height_pos
  obtain ⟨f, hf, hf0, hfs, hft, hfW, hfL⟩ := hL.exists_isIncrDiffeo hL' e₁ e₂ e₃
  have hg := FramedTangleB.isIncrDiffeo_const_mul hh
  have hg0 : T.height * 0 = 0 := mul_zero _
  have hR := K₀.isRescaling_rescale hf hg hf0 hg0
  have hRw : (K₀.rescale hf hg hf0 hg0).width = T.width := hfW
  have hRh : (K₀.rescale hf hg hf0 hg0).height = T.height := by
    rw [show (K₀.rescale hf hg hf0 hg0).height = T.height * K₀.height from rfl, hh₀, mul_one]
  have hRc : (K₀.rescale hf hg hf0 hg0).orientedCarrier = T.orientedCarrier := by
    rw [hc, hfL, ← image_rescale_strandRays _ f hh, ← hc₀]
    exact orientedCarrier_rescale K₀.toTangleB hf hg hf0 hg0
  obtain ⟨rfl, -⟩ := eq_and_eq_of_carrier_eq hRw hRh (by
    rw [← image_fst_orientedCarrier, hRc, image_fst_orientedCarrier])
  have hRT := FramedTangleB.isReparam_of_isBlackboard (K₀.rescale hf hg hf0 hg0).isBlackboard hb
    (isReparam_of_orientedCarrier_eq hRw hRh hRc)
  -- the disk becomes round
  obtain ⟨φ, hφ, φ0, φ1, hφ'⟩ := exists_isotopy_affine hf hr.1 hfs hft
  have hφτ (τ : ℝ) : ContDiff ℝ ∞ (φ τ) := hφ.comp (contDiff_const.prodMk contDiff_id)
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let b (τ : ℝ) : ℝ := (1 - σ τ) * (1 / 2) + σ τ * r
  let k' (τ : ℝ) : ℝ := (1 - σ τ) * (T.height / 4) + σ τ * q
  have key {p q s m M : ℝ} (hp : p ∈ Ioo m M) (hq : q ∈ Ioo m M) (hs : s ∈ Icc (0 : ℝ) 1) :
      (1 - s) * p + s * q ∈ Ioo m M :=
    convex_Ioo m M hp hq (sub_nonneg.2 hs.2) hs.1 (by ring)
  have hσI (τ : ℝ) : σ τ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hb' (τ : ℝ) : b τ ∈ Ioo (0 : ℝ) 1 := key (by norm_num) hr (hσI τ)
  have hk' (τ : ℝ) : k' τ ∈ Ioo (0 : ℝ) (T.height / 2) :=
    key ⟨by linarith, by linarith⟩ ⟨hq, hq'⟩ (hσI τ)
  have hS (τ : ℝ) := areSpanningDisks_tiltedDisk hc (hφτ τ) (fun y _ => (hφ' τ).1 y)
    (by rw [(hφ' τ).2.1]; linarith) (by rw [(hφ' τ).2.2]; exact hx.2)
    (by rwa [(hφ' τ).2.1, (hφ' τ).2.2]) (hb' τ) (hk' τ).1.le (hk' τ).2 (by linarith [(hk' τ).2])
  let K (τ : ℝ) : KirbyTangle a' 0 1 := .ofDisks T _ hb (hS τ)
  have hK (τ : ℝ) : (K τ).HasRegularProjection := hasRegularProjection_of_tiltedDisk hc (hφτ τ)
    (fun y _ => (hφ' τ).1 y) (by rwa [(hφ' τ).2.1, (hφ' τ).2.2]) (hk' τ).1 rfl
  refine ⟨rfl, K 1, ⟨_, K, hR, FramedTangleB.isSmoothFamily_const T, fun i => ?_, hK, hRT, ?_,
    .refl _, rfl⟩, rfl, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => σ p.1 := hσ.comp contDiff_fst
    exact (hφ.comp (contDiff_fst.prodMk h1)).prodMk
      (((((contDiff_const.sub h3).mul contDiff_const).add (h3.mul contDiff_const)).mul h2).prodMk
        (contDiff_const.add
          ((((contDiff_const.sub h3).mul contDiff_const).add (h3.mul contDiff_const)).mul h2)))
  · refine congrArg range (funext fun i => funext fun w => ?_)
    have e : K₀.disk i = _ := (congrArg K₀.disk (Subsingleton.elim i 0)).trans hd₀
    change (f (K₀.disk i w).1, (K₀.disk i w).2.1, T.height * (K₀.disk i w).2.2) =
      tiltedDisk (φ 0) (b 0) (T.height / 2) (k' 0) w
    rw [e, φ0]
    simp only [tiltedDisk, b, k', σ, Real.smoothTransition.zero]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  · change tiltedDisk (φ 1) (b 1) (T.height / 2) (k' 1) = _
    simp only [φ1, b, k', σ, Real.smoothTransition.one]
    congr 1 <;> ring

/-- **Vertical strands with a tilted disk** are drawn by a diagram. -/
theorem exists_draws_tiltedDisk {a : ℕ} {T : FramedTangleB a 0}
    (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) (hb : T.IsBlackboard) {x r q : ℝ}
    (hr : r ∈ Ioo 0 1) (hx : r < x ∧ x + r < T.width) (hTx : ∀ p ∈ T.carrier, |p.1 - x| ≠ r)
    (hq : 0 < q) (hq' : q < T.height / 2) :
    ∃ (k l : ℕ) (D : KirbyDiagram k l) (K : KirbyTangle a 0 1), Draws D K ∧
      K.toFramedTangleB = T ∧ K.disk 0 = tiltedDisk (fun t => x + r * t) r (T.height / 2) q := by
  obtain ⟨L₁, L₂, L₃, hL, hne, hc⟩ := exists_isRow hT hr.1 hx hTx
  obtain ⟨k, l, D, a', K₀, L₁', L₂', L₃', s, t, hD, hh₀, hL', ⟨e₁, e₂, e₃⟩, hc₀, hd₀⟩ :=
    exists_draws_ring (L₁.map Prod.snd) (L₂.map Prod.snd) (L₃.map Prod.snd)
  obtain ⟨rfl, K, hK, h⟩ :=
    exists_isPlanarIsotopic_of_isRow hb hr hx hq hq' hL hne hc hh₀ hL' e₁ e₂ e₃ hc₀ hd₀
  exact ⟨k, l, D, K, hD.planarIsotopy hK, h⟩

/-! ### The tilt -/

/-- The half planes of vertical strands with the blackboard framing. -/
theorem halfPlanes_of_vertical {a : ℕ} {T : FramedTangleB a 0}
    (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) (hb : T.IsBlackboard) :
    halfPlanes T = {q | q.1 ∈ T.carrier ∧ q.2.1 = 0 ∧ q.2.2.1 < 0} := by
  obtain ⟨L, -, -, hc⟩ := exists_orientedCarrier_eq_strandRays hT
  rw [FramedTangleB.isBlackboard_iff_forall_mem_framing] at hb
  ext q
  constructor
  · rintro ⟨ν, v, hν, hv, s, r, hs, e⟩
    have h := T.image_fst_orientedCarrier.subset ⟨_, hv, rfl⟩
    rw [hc] at hv
    obtain ⟨p, -, -, -, -, h1, h2, -⟩ := hv
    refine ⟨h, ?_, ?_⟩ <;> rw [e, show ν = (0, -1, 0) from hb _ hν]
    · simp [show v.1 = 0 from h1]
    · simpa [show v.2.1 = 0 from h2] using hs
  · rintro ⟨h, h1, h2⟩
    obtain h | h := h
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
      have hj : (T.arc i t, deriv (T.arc i) t) ∈ T.jets := Or.inl ⟨i, t, ht, rfl⟩
      have hf : (T.arc i t, T.arcFrame i t) ∈ T.framing := Or.inl ⟨i, t, ht, rfl⟩
      obtain ⟨-, h3, h4⟩ := hT _ hj
      have hz : (deriv (T.arc i) t).2.2 ≠ 0 := fun hz =>
        T.arc_deriv_ne_zero i t ht (Prod.ext h3 (Prod.ext h4 hz))
      refine ⟨_, _, e ▸ hf, e ▸ T.jets_subset_orientedCarrier hj, -q.2.2.1,
        q.2.2.2 / (deriv (T.arc i) t).2.2, neg_pos.2 h2, ?_⟩
      rw [show T.arcFrame i t = (0, -1, 0) from hb _ hf]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [h1, show (deriv (T.arc i) t).1 = 0 from h3]
      · simp [show (deriv (T.arc i) t).2.1 = 0 from h4]
      · simp [hz]
    · obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim0

/-- A small tilt around the axis `y = z = 0` near a compact set. -/
theorem exists_tilt {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) {C : Set (ℝ × ℝ × ℝ)} (hC : IsCompact C)
    (hCO : C ⊆ O) : ∃ δ > (0 : ℝ), ∀ q ∈ Ioo 0 δ, ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      IsSupportedFamily O Θ ∧ (∀ p ∈ C, Θ 1 p = (p.1, p.2.1, p.2.2 + q * p.2.1)) ∧
        ∃ χ : ℝ × ℝ × ℝ → ℝ, ∀ p : ℝ × ℝ × ℝ, p.2.1 = 0 → ∀ v : ℝ × ℝ × ℝ,
          pushPair (Θ 1) (p, v) = (p, (v.1, v.2.1, v.2.2 + χ p * v.2.1)) := by
  obtain ⟨χ, hχ, -, hχ1, C', hC', hCO', hχ0⟩ := exists_contDiff_eq_one_near hC hO hCO
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_snd.fst
  obtain ⟨δ, hδ, h⟩ := exists_forall_isSupportedFamily_add (P := ℝ) (O := O)
    (G := fun q p => ((0, 0, q * (χ p * p.2.1)) : ℝ × ℝ × ℝ))
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_fst.mul
      ((hχ.comp contDiff_snd).mul (hy.comp contDiff_snd))))) (fun p => by simp) hC' hCO'
    fun q p hp => by simp [hχ0 p hp]
  refine ⟨δ, hδ, fun q hq => ⟨_, h (fun t => q * Real.smoothTransition t)
    (contDiff_const.mul Real.smoothTransition.contDiff) (by simp) fun t => ?_, fun p hp => ?_,
    fun p => q * χ p, fun p hp v => ?_⟩⟩
  · rw [Real.norm_of_nonneg (mul_nonneg hq.1.le (Real.smoothTransition.nonneg t))]
    exact (mul_le_of_le_one_right hq.1.le (Real.smoothTransition.le_one t)).trans_lt hq.2
  · simp only [Filter.Eventually.self_of_nhdsSet hχ1 p hp, Real.smoothTransition.one, mul_one,
      one_mul]
    exact Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)
  · have h1 := (hχ.differentiable (by simp) p).hasFDerivAt.mul
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) p).add ((hasFDerivAt_const (0 : ℝ) p).prodMk
      ((hasFDerivAt_const (0 : ℝ) p).prodMk (h1.const_mul q)))
    simp only [Real.smoothTransition.one, mul_one]
    refine Prod.ext (by simp [pushPair, hp]) ((congrArg (· v) h2.fderiv).trans ?_)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hp, mul_assoc]

/-- A shear in the direction of vertical strands keeps their velocities and their half planes. -/
theorem image_shear {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {χ : ℝ × ℝ × ℝ → ℝ}
    (hF : ∀ q ∈ S, F q = (q.1, (q.2.1, q.2.2.1, q.2.2.2 + χ q.1 * q.2.2.1)))
    (hS : ∀ q ∈ S, ∀ z, q.2.2.1 = 0 ∨ (q.1, (q.2.1, q.2.2.1, z)) ∈ S) : F '' S = S := by
  have h₀ : ∀ q ∈ S, q.2.2.1 = 0 → F q = q := fun q hq h => by
    rw [hF q hq, h, mul_zero, add_zero, ← h]
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨q, hq, rfl⟩
    obtain h | h := hS q hq (q.2.2.2 + χ q.1 * q.2.2.1)
    · rwa [h₀ q hq h]
    · rwa [hF q hq]
  · obtain h | h := hS q hq (q.2.2.2 - χ q.1 * q.2.2.1)
    · exact ⟨q, hq, h₀ q hq h⟩
    · exact ⟨_, h, by rw [hF _ h]; simp⟩

/-- **A flat disk in a row of vertical strands** is moved to a tilted disk by an isotopy. -/
theorem exists_isMoved_tiltedDisk {a : ℕ} {T : FramedTangleB a 0}
    (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) (hb : T.IsBlackboard) {x r : ℝ}
    (hr : r ∈ Ioo 0 1) (hx : r < x ∧ x + r < T.width) :
    ∃ q, 0 < q ∧ q < T.height / 2 ∧ ∀ K : KirbyTangle a 0 1, K.toFramedTangleB = T →
      K.disk 0 = tiltedDisk (fun t => x + r * t) r (T.height / 2) q →
        IsMoved T {(fun u => discCoords (T.height / 2, u)) '' closedBall (x : ℂ) r} T
          (range fun i => K.disk i '' closedBall 0 1) := by
  have hh := T.height_pos
  have hC : (fun u => discCoords (T.height / 2, u)) '' closedBall (x : ℂ) r =
      (fun w : ℂ => (x + r * w.re, r * w.im, T.height / 2)) '' closedBall 0 1 := by
    rw [← affinity_unitClosedBall hr.1.le, ← image_vadd, ← image_smul, image_image, image_image]
    simp [RibbonGraphB.discCoords_apply]
  rw [hC]
  set C := (fun w : ℂ => (x + r * w.re, r * w.im, T.height / 2)) '' closedBall 0 1
  have hCc : IsCompact C := (isCompact_closedBall _ _).image (by fun_prop)
  have hCO : C ⊆ openBox T.width T.height := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨r0, r1⟩ := hr
    obtain ⟨h1, h2⟩ := re_mem_Icc (mem_closedBall_zero_iff.1 hw)
    obtain ⟨h3, h4⟩ := im_mem_Icc (mem_closedBall_zero_iff.1 hw)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> nlinarith
  obtain ⟨δ, hδ, h⟩ := exists_tilt (isOpen_openBox _ _) hCc hCO
  obtain ⟨q, hq, hq'⟩ := exists_between (lt_min hδ (half_pos hh))
  obtain ⟨Θ, hΘ, hΘC, χ, hχ⟩ := h q ⟨hq, hq'.trans_le (min_le_left _ _)⟩
  refine ⟨q * r, mul_pos hq hr.1,
    (mul_lt_of_lt_one_right hq hr.2).trans (hq'.trans_le (min_le_right _ _)), ?_⟩
  rintro K rfl hK
  obtain ⟨L, -, -, hL⟩ := exists_orientedCarrier_eq_strandRays hT
  refine ⟨rfl, rfl, Θ, hΘ, image_shear (χ := χ) (fun p hp => ?_) fun p hp z => ?_,
    image_shear (χ := χ) (fun p hp => ?_) fun p hp z => ?_, ?_⟩
  · rw [hL] at hp
    obtain ⟨p', -, -, h, -⟩ := hp
    exact hχ _ h _
  · rw [hL] at hp
    obtain ⟨p', -, -, -, -, -, h, -⟩ := hp
    exact Or.inl h
  · rw [halfPlanes_of_vertical hT hb] at hp
    obtain ⟨p', hp', e⟩ := K.image_fst_orientedCarrier.superset hp.1
    rw [hL] at hp'
    obtain ⟨-, -, -, h, -⟩ := hp'
    exact hχ _ (e ▸ h) _
  · rw [halfPlanes_of_vertical hT hb] at hp ⊢
    exact Or.inr hp
  · rw [image_singleton, range_unique, show K.disk default = _ from hK, image_image]
    refine congrArg _ (image_congr fun w hw => ?_)
    rw [hΘC _ ⟨w, hw, rfl⟩]
    simp only [tiltedDisk, mul_assoc]

/-- **Vertical strands with a flat disk** are drawn by a diagram, up to an isotopy of the box. -/
theorem isDrawable_row {a : ℕ} {T : FramedTangleB a 0}
    (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) (hb : T.IsBlackboard) {x r : ℝ}
    (hr : r ∈ Ioo 0 1) (hx : r < x ∧ x + r < T.width) (hTx : ∀ p ∈ T.carrier, |p.1 - x| ≠ r) :
    IsDrawable T
      {(fun u => discCoords (T.height / 2, u)) '' closedBall (x : ℂ) r} := by
  obtain ⟨q, hq, hq', h⟩ := exists_isMoved_tiltedDisk hT hb hr hx
  obtain ⟨k, l, D, K, hD, rfl, hK⟩ := exists_draws_tiltedDisk hT hb hr hx hTx hq hq'
  exact ⟨k, l, D, _, _, _, K, hD, fun i => ⟨1, one_pos, fun t ht =>
    (hT _ (Or.inl ⟨i, t, by simpa using ht, rfl⟩)).2⟩, h K rfl hK⟩

end Kirby

end
