/-
The cobordisms of a triangle of surgeries as parts of a closed four-manifold.
-/
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.HandleForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Share

/-!
# The cobordisms of a triangle of surgeries

The closed four-manifold of a triangle of surgeries has a function to the circle.  Over the arc
about each cube root of one it is a cobordism between two of the three fillings: the product with
either filling, less its core over one half of the arc, with a handle.  The handle is the part of
the projective plane where one coordinate is longer than the others.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.around`: the arcs about the cube roots of one.
* `FurtherProofs.InstantonKnot.Circuit.bridge`: the cobordisms.
* `FurtherProofs.InstantonKnot.Circuit.side`: the cobordisms less the handles.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_isHandle`: the handles.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- The points of the circle which are nearer to one of the cube roots of one than to the others. -/
def around (l : Fin 3) : Set Circle :=
  {z | ∀ j ≠ l, ((z : ℂ) * conj (root j : ℂ)).re < ((z : ℂ) * conj (root l : ℂ)).re}

theorem isOpen_around (l : Fin 3) : IsOpen (around l) := by
  simp only [around, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) (by fun_prop)

/-- They are the levels of the points of the plane at which one coordinate is the longest. -/
theorem angle_mem_around_iff {l : Fin 3} {p : ProjectivePlane} (hp : imbalance p ≠ 0) :
    angle p ∈ around l ↔ ∀ j ≠ l, share j p < share l p := by
  have hN := norm_pos_iff.2 hp
  refine forall₂_congr fun j _ => ?_
  have h1 := gap_angle j 0 hp
  have h2 := gap_angle l 0 hp
  rw [gap] at h1 h2
  rw [← sub_lt_sub_iff_left (√(1 + 12 * ‖(tube 0 p).2‖ ^ 2)), h1, h2,
    div_lt_div_iff_of_pos_right (by positivity), mul_lt_mul_iff_right₀ three_pos,
    sq_lt_sq₀ (sub_nonneg.2 (share_le_one l p)) (sub_nonneg.2 (share_le_one j p)),
    sub_lt_sub_iff_left]

variable {i l : Fin 3} {z z₀ : Circle}

/-- Near a root of one, the arc of a line is the half of the nearer points. -/
theorem mem_arc_iff {i' : Fin 3} (hi : i ≠ l) (hi' : i' ≠ l) (h : i ≠ i') (hz : z ∈ around l) :
    z ∈ arc i ↔ ((z : ℂ) * conj (root i : ℂ)).re < ((z : ℂ) * conj (root i' : ℂ)).re := by
  have h1 := sum_re_mul_conj_root z
  have h2 := sum_sq_re_mul_conj_root z
  have h3 (f : Fin 3 → ℝ) : ∑ j, f j = f i + f i' + f l := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases i' <;> fin_cases l <;> simp_all <;> ring
  have h4 := hz i hi
  have h5 := hz i' hi'
  rw [h3, Circle.norm_coe] at h2
  rw [h3] at h1
  show _ < (-1 / 2 : ℝ) ↔ _
  generalize ((z : ℂ) * conj (root i : ℂ)).re = a at *
  generalize ((z : ℂ) * conj (root i' : ℂ)).re = b at *
  generalize ((z : ℂ) * conj (root l : ℂ)).re = c at *
  constructor
  · intro h6
    by_contra! h7
    nlinarith
  · intro h6
    by_contra! h7
    nlinarith

/-- The points on the segment from `w₀` to `w`. -/
def chord (w₀ w : ℂ) (t : ℝ) : ℂ :=
  ((1 - Real.smoothTransition t : ℝ) : ℂ) * w₀ + (Real.smoothTransition t : ℂ) * w

/-- The path from `z₀` to `z` beyond the segment. -/
def slide (z₀ z : Circle) (t : ℝ) : Circle := direction (chord z₀ z t)

theorem slide_zero (z₀ z : Circle) : slide z₀ z 0 = z₀ := by
  have h := direction_real_mul one_pos z₀
  simpa [slide, chord] using h

theorem slide_one (z₀ z : Circle) : slide z₀ z 1 = z := by
  have h := direction_real_mul one_pos z
  simpa [slide, chord] using h

theorem re_chord (z₀ z : Circle) (t : ℝ) (j : Fin 3) :
    (chord z₀ z t * conj (root j : ℂ)).re = (1 - Real.smoothTransition t) *
      ((z₀ : ℂ) * conj (root j : ℂ)).re + Real.smoothTransition t *
        ((z : ℂ) * conj (root j : ℂ)).re := by
  rw [chord, add_mul, Complex.add_re, mul_assoc, mul_assoc, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

theorem chord_lt (h₀ : ((z₀ : ℂ) * conj (root i : ℂ)).re < ((z₀ : ℂ) * conj (root l : ℂ)).re)
    (h : ((z : ℂ) * conj (root i : ℂ)).re < ((z : ℂ) * conj (root l : ℂ)).re) (t : ℝ) :
    (chord z₀ z t * conj (root i : ℂ)).re < (chord z₀ z t * conj (root l : ℂ)).re := by
  have h1 := convex_Ioi (0 : ℝ) (sub_pos.2 h₀) (sub_pos.2 h)
    (sub_nonneg.2 (Real.smoothTransition.le_one t)) (Real.smoothTransition.nonneg t)
    (sub_add_cancel 1 _)
  rw [mem_Ioi, smul_eq_mul, smul_eq_mul] at h1
  rw [re_chord, re_chord]
  linarith

theorem slide_lt (h₀ : ((z₀ : ℂ) * conj (root i : ℂ)).re < ((z₀ : ℂ) * conj (root l : ℂ)).re)
    (h : ((z : ℂ) * conj (root i : ℂ)).re < ((z : ℂ) * conj (root l : ℂ)).re) (t : ℝ) :
    ((slide z₀ z t : ℂ) * conj (root i : ℂ)).re < ((slide z₀ z t : ℂ) * conj (root l : ℂ)).re := by
  have h1 := chord_lt h₀ h t
  rw [← norm_mul_direction (chord z₀ z t), mul_assoc, mul_assoc, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at h1
  exact lt_of_mul_lt_mul_left h1 (norm_nonneg _)

theorem slide_mem_around (h₀ : z₀ ∈ around l) (h : z ∈ around l) (t : ℝ) :
    slide z₀ z t ∈ around l := fun j hj => slide_lt (h₀ j hj) (h j hj) t

theorem chord_ne_zero (h₀ : z₀ ∈ around l) (h : z ∈ around l) (t : ℝ) : chord z₀ z t ≠ 0 := by
  intro h0
  have hl : ∀ l : Fin 3, l + 1 ≠ l := by decide
  have h1 := chord_lt (h₀ _ (hl l)) (h _ (hl l)) t
  rw [h0, zero_mul, zero_mul] at h1
  exact lt_irrefl _ h1

theorem contDiff_chord (w₀ : ℂ) : ContDiff ℝ ∞ fun p : ℂ × ℝ => chord w₀ p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℂ × ℝ => Real.smoothTransition p.2 :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_snd
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub h)).mul contDiff_const).add
    ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_fst)

theorem contMDiffAt_slide (h₀ : z₀ ∈ around l) (h : z ∈ around l) (t : ℝ) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ (fun p : Circle × ℝ => slide z₀ p.1 p.2) (z, t) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) := contMDiff_coe_sphere
  have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ fun p : Circle × ℝ => ((p.1 : ℂ), p.2) :=
    (h1.comp contMDiff_fst).prodMk_space contMDiff_snd
  exact ContMDiffAt.comp (g := direction) (z, t) (contMDiffAt_direction (chord_ne_zero h₀ h t))
    ((contDiff_chord z₀).contMDiff.comp h2 (z, t))

/-- The path to a point over the arc of a line stays over the arc if it ends there. -/
theorem slide_mem_arc (hi : i ≠ l) (h₀ : z₀ ∈ arc i) (h₀' : z₀ ∈ around l) (h : z ∈ arc i)
    (h' : z ∈ around l) (t : ℝ) : slide z₀ z t ∈ arc i := by
  obtain ⟨i', h1, h2⟩ := (by decide : ∀ i l : Fin 3, i ≠ l → ∃ i', i' ≠ l ∧ i ≠ i') i l hi
  exact (mem_arc_iff hi h1 h2 (slide_mem_around h₀' h' t)).2
    (slide_lt ((mem_arc_iff hi h1 h2 h₀').1 h₀) ((mem_arc_iff hi h1 h2 h').1 h) t)

/-- The product of two open unit discs is diffeomorphic to that of two planes. -/
def bidisc : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) ∞ where
  toPartialEquiv := (OpenPartialHomeomorph.univUnitBall.prod
    OpenPartialHomeomorph.univUnitBall).toPartialEquiv
  open_source := (OpenPartialHomeomorph.univUnitBall.prod
    OpenPartialHomeomorph.univUnitBall).open_source
  open_target := (OpenPartialHomeomorph.univUnitBall.prod
    OpenPartialHomeomorph.univUnitBall).open_target
  contMDiffOn_toFun := (OpenPartialHomeomorph.contDiff_univUnitBall.prodMap
    OpenPartialHomeomorph.contDiff_univUnitBall).contMDiff.contMDiffOn
  contMDiffOn_invFun := (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.prodMap
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm).contMDiffOn

theorem share_chartInv_lt_iff (x : EuclideanSpace ℝ (Fin 4)) :
    share i (chartInv l x) < share l (chartInv l x) ↔ ‖vec l (toR4.symm x) i‖ < 1 := by
  rw [chartInv, share_mk_eq, share_mk_eq, div_lt_div_iff_of_pos_right (sum_norm_sq_pos _)]
  show _ < ‖vec l (toR4.symm x) l‖ ^ 2 ↔ _
  rw [vec_self, norm_one, sq_lt_sq₀ (norm_nonneg _) zero_le_one]

/-- The affine coordinates in any order. -/
theorem exists_vec_eq {i' : Fin 3} (hi : i ≠ l) (hi' : i' ≠ l) (h : i ≠ i') :
    ∃ σ : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ, ∀ w, vec l (σ w) i' = w.1 ∧ vec l (σ w) i = w.2 := by
  obtain ⟨j, rfl⟩ := (Fin.eq_self_or_eq_succAbove l i).resolve_left hi
  obtain ⟨j', rfl⟩ := (Fin.eq_self_or_eq_succAbove l i').resolve_left hi'
  have hj : j ≠ j' := fun hj => h (hj ▸ rfl)
  by_cases h0 : j' = 0
  · subst h0
    obtain rfl : j = 1 := by omega
    exact ⟨.refl ℝ _, fun w => ⟨vec_succAbove l w 0, vec_succAbove l w 1⟩⟩
  · obtain rfl : j' = 1 := by omega
    obtain rfl : j = 0 := by omega
    exact ⟨.prodComm ℝ ℂ ℂ, fun w => ⟨vec_succAbove l w.swap 1, vec_succAbove l w.swap 0⟩⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} (hτ : IsTube τ)

/-- The part of the closed manifold between the arcs of two lines. -/
def bridge (l : Fin 3) : TopologicalSpace.Opens (Circuit hτ) :=
  ⟨height hτ ⁻¹' around l, (isOpen_around l).preimage (contMDiff_height hτ).continuous⟩

instance [SecondCountableTopology Y] : SigmaCompactSpace (bridge hτ l) := by
  have : LocallyCompactSpace (bridge hτ l) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) _
  infer_instance

/-- The points of the part with coordinates about the line `i`. -/
def side (l i : Fin 3) : TopologicalSpace.Opens (bridge hτ l) :=
  ⟨Subtype.val ⁻¹' (range (outer hτ) ∪ height hτ ⁻¹' arc i),
    ((isLocalDiffeomorph_outer hτ).isOpen_range.union ((isOpen_arc i).preimage
      (contMDiff_height hτ).continuous)).preimage continuous_subtype_val⟩

theorem plane_mem_range_outer_or {p : planePart} :
    plane hτ p ∈ range (outer hτ) ∪ height hτ ⁻¹' arc i ↔
      (p : ProjectivePlane) ∈ (chart i).source := by
  constructor
  · rw [chart_source]
    rintro (⟨y, hy⟩ | hp)
    · have h := share_ne_zero_of_tube_ne_zero ((plane_eq_outer_iff hτ).1 hy.symm).1
      exact ⟨h _, h _, p.2⟩
    · exact ⟨(share_ne_zero_of_angle_mem p.2 hp).1, (share_ne_zero_of_angle_mem p.2 hp).2, p.2⟩
  · intro hp
    have h := (chart i).map_source hp
    rw [chart_target, chart_apply] at h
    refine h.imp (fun h => ?_) id
    have h0 : (tube 0 (p : ProjectivePlane)).2 ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_tube] at h ⊢
      exact h
    exact ⟨(angle p, ⟨_, hτ.tube_mem_exterior_iff.2 h0⟩),
      ((plane_eq_outer_iff hτ).2 ⟨h0, rfl, rfl⟩).symm⟩

theorem succ_eq_or : ∀ {i i' l : Fin 3}, i ≠ l → i' ≠ l → i ≠ i' →
    i + 1 = i' ∧ i + 2 = l ∨ i + 1 = l ∧ i + 2 = i' := by decide

/-- **The plane is a handle** of the part between two arcs. -/
theorem exists_isHandle {i' : Fin 3} (hi : i ≠ l) (hi' : i' ≠ l) (h : i ≠ i') :
    ∃ b : ℂ × ℂ → bridge hτ l, IsHandle (𝓡 4) (side hτ l i) b ∧
      ∃ p : Circle → planePart, (∀ a : Circle, (b (a, 0) : Circuit hτ) = plane hτ (p a)) ∧
        ((∀ a, tube i (p a) = (a, 0)) ∨ ∀ a, tube i (p a) = (a⁻¹, 0)) := by
  obtain ⟨σ, hσ⟩ := exists_vec_eq hi hi' h
  let P (q : ℂ × ℂ) : ProjectivePlane := chartInv l (toR4 (σ (bidisc q)))
  have hs (q : ℂ × ℂ) : q ∈ bidisc.source := ⟨trivial, trivial⟩
  have hball (q : ℂ × ℂ) : ‖(bidisc q).1‖ < 1 ∧ ‖(bidisc q).2‖ < 1 :=
    (bidisc.map_source (hs q)).imp mem_ball_zero_iff.1 mem_ball_zero_iff.1
  have hj (j : Fin 3) (hj : j ≠ l) : j = i ∨ j = i' := by omega
  have hlt (q : ℂ × ℂ) (j : Fin 3) (hjl : j ≠ l) : share j (P q) < share l (P q) := by
    rw [share_chartInv_lt_iff, toR4.symm_apply_apply]
    obtain rfl | rfl := hj j hjl
    · exact (hσ _).2 ▸ (hball q).2
    · exact (hσ _).1 ▸ (hball q).1
  have hP (q : ℂ × ℂ) : imbalance (P q) ≠ 0 := fun h0 =>
    (hlt q i hi).ne (share_eq_of_imbalance_eq_zero h0 i l)
  refine ⟨fun q => ⟨plane hτ ⟨P q, hP q⟩, (angle_mem_around_iff (hP q)).2 (hlt q)⟩,
    ⟨?_, fun q q' hq => ?_, fun x => ?_, fun q => ?_⟩, fun a => ⟨P (a, 0), hP _⟩,
    fun _ => rfl, ?_⟩
  · refine isLocalDiffeomorph_codRestrict_opens (fun q => ?_) _ _
    refine (isLocalDiffeomorph_codRestrict_opens (f := P) (fun q => ?_) planePart hP q).comp _ _
      (isLocalDiffeomorph_plane hτ _)
    exact ((bidisc.isLocalDiffeomorphAt _ _ _ (hs q)).comp _ _
      ((σ.trans toR4).toDiffeomorph.isLocalDiffeomorph _)).comp _ _
        (isLocalDiffeomorphAt_chart_symm (e := Kirby.ProjectivePlane.chart l)
          (IsManifold.subset_maximalAtlas (mem_range_self l)) (mem_univ _))
  · have h1 := congrArg (chartFun l) (congrArg Subtype.val
      (injective_plane hτ (congrArg Subtype.val hq)))
    rw [chartFun_chartInv, chartFun_chartInv] at h1
    exact bidisc.injOn (hs q) (hs q') (σ.injective (toR4.injective h1))
  · obtain ⟨p, hp⟩ | h1 := exists_plane_or_outer hτ x
    · have h1 := (angle_mem_around_iff p.2).1 (show height hτ (plane hτ p) ∈ around l from hp ▸ x.2)
      have h2 := chartInv_chartFun (mem_affine_of_share_ne_zero
        ((share_nonneg i p).trans_lt (h1 i hi)).ne')
      rw [← h2] at h1
      simp only [share_chartInv_lt_iff] at h1
      set w := σ.symm (toR4.symm (chartFun l p)) with hw
      have hw' : toR4.symm (chartFun l p) = σ w := (σ.apply_symm_apply _).symm
      rw [hw'] at h1
      have h3 : w ∈ bidisc.target := ⟨mem_ball_zero_iff.2 ((hσ w).1 ▸ h1 i' hi'),
        mem_ball_zero_iff.2 ((hσ w).2 ▸ h1 i hi)⟩
      refine Or.inr ⟨bidisc.symm w, Subtype.ext
        ((congrArg (plane hτ) (Subtype.ext ?_)).trans hp)⟩
      show chartInv l (toR4 (σ (bidisc (bidisc.symm w)))) = p
      rw [show bidisc (bidisc.symm w) = w from bidisc.right_inv h3, ← hw', toR4.apply_symm_apply,
        h2]
    · exact Or.inl (Or.inl h1)
  · refine (plane_mem_range_outer_or hτ).trans ?_
    rw [chart_source]
    have h1 : share l (P q) ≠ 0 := ((share_nonneg i _).trans_lt (hlt q i hi)).ne'
    have h2 : share i' (P q) ≠ 0 ↔ q.1 ≠ 0 := by
      refine share_mk_ne_zero_iff.trans ?_
      show vec l (toR4.symm (toR4 (σ (bidisc q)))) i' ≠ 0 ↔ _
      rw [toR4.symm_apply_apply, (hσ _).1]
      exact smul_ne_zero_iff_right (inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity)))
    obtain ⟨h4, h5⟩ | ⟨h4, h5⟩ := succ_eq_or hi hi' h
    · rw [h4, h5]
      exact ⟨fun h6 => h2.1 h6.1, fun h6 => ⟨h2.2 h6, h1, hP q⟩⟩
    · rw [h4, h5]
      exact ⟨fun h6 => h2.1 h6.2.1, fun h6 => ⟨h1, h2.2 h6, hP q⟩⟩
  · have h1 (j k : Fin 3) (a : Circle) : ∃ r : ℝ, 0 < r ∧ pairing (P (a, 0)) (j, k) =
        r * (vec l (σ (bidisc (a, 0))) j * conj (vec l (σ (bidisc (a, 0))) k)) := by
      refine ⟨_, inv_pos.2 (sum_norm_sq_pos ⟨_, vec_ne_zero l (σ (bidisc (a, 0)))⟩), ?_⟩
      have h2 : pairing (P (a, 0)) (j, k) = vec l (σ (bidisc (a, 0))) j *
          conj (vec l (σ (bidisc (a, 0))) k) / ∑ m, vec l (σ (bidisc (a, 0))) m *
            conj (vec l (σ (bidisc (a, 0))) m) := rfl
      rw [h2, div_eq_inv_mul]
      simp only [Complex.mul_conj']
      push_cast
      rfl
    have h2 (a : Circle) : ∃ r : ℝ, 0 < r ∧ vec l (σ (bidisc (a, 0))) i' = r * a := by
      refine ⟨(√(1 + ‖(a : ℂ)‖ ^ 2))⁻¹, by positivity, (hσ _).1⟩
    have h3 (a : Circle) : vec l (σ (bidisc (a, 0))) i = 0 :=
      (hσ _).2.trans OpenPartialHomeomorph.univUnitBall_apply_zero
    have h4 (a : Circle) (k : Fin 3) : pairing (P (a, 0)) (i, k) = 0 := by
      obtain ⟨r, -, hr⟩ := h1 i k a
      rw [hr, h3, zero_mul, mul_zero]
    refine (succ_eq_or hi hi' h).imp (fun h5 a => Prod.ext ?_ ?_) fun h5 a => Prod.ext ?_ ?_
    · obtain ⟨r, hr, hr'⟩ := h1 i' l a
      obtain ⟨c, hc, hc'⟩ := h2 a
      refine (congrArg direction ?_).trans (direction_real_mul (mul_pos hr hc) a)
      rw [h5.1, h5.2]
      refine hr'.trans ?_
      rw [hc', vec_self]
      simp [mul_assoc]
    · exact (congrArg (_ * ·) (h4 a _)).trans (mul_zero _)
    · obtain ⟨r, hr, hr'⟩ := h1 l i' a
      obtain ⟨c, hc, hc'⟩ := h2 a
      refine (congrArg direction ?_).trans (direction_real_mul (mul_pos hr hc) a⁻¹)
      rw [h5.1, h5.2]
      refine hr'.trans ?_
      rw [hc', vec_self, Circle.coe_inv_eq_conj]
      simp [mul_assoc]
    · exact (congrArg (_ * ·) (h4 a _)).trans (mul_zero _)

end FurtherProofs.InstantonKnot.Circuit
