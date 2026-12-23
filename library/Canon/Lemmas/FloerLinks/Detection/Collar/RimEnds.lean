/-
Lemmas only: how a map carried from one level acts at the closed faces.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.MixedMargin
import Canon.Lemmas.FloerLinks.Detection.Collar.Region
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The ends of the lines at the closed faces

Let a map below a level `b` be a function read at the ends of the lines of the field on one level
`c`.  A point of a closed face has an end on that level, within a quarter of the overlap and
closer than any movement that leaves a weighted face.  The
field does not change along the axes on which a point is next to a lattice plane, so the lines are
translated along them, and along such axes the differential of the map at the face is that of the
function at the end, on the tangent vector of the level got by subtracting a multiple of the field.

## Main results

* `FloerLinks.Lattice.fderiv_collarField_eq_zero_of_near`: the field does not change there.
* `FloerLinks.Lattice.fderiv_apply_eq_of_curve`: differentials of invariant maps along it.
* `FloerLinks.Lattice.exists_rimEnd`: the end of a point of a closed face.
-/

open Grid.Cubical Finset Set Filter
open scoped Topology ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {κ : ℝ} {v : Vertex} {o : Octant} {p : Plane}
  {z u : ℝ × ℝ × ℝ}

/-- The mixture does not change along the axes on which a point is next to a lattice plane. -/
theorem fderiv_mixedField_eq_zero_of_near (S : Set Vertex)
    (hu : ∀ s, pointCoord s u ≠ 0 → ∃ n : ℤ, |pointCoord s z - n| < 1 / 4) :
    fderiv ℝ (mixedField sheets S) z u = 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  have htend : Tendsto (fun t : ℝ => z + t • u) (𝓝 0) (𝓝 z) := by
    simpa using hl.continuousAt.tendsto
  have hcoord : ∀ s (t : ℝ), pointCoord s (z + t • u) = pointCoord s z + t * pointCoord s u :=
    fun s t => by cases s <;> rfl
  have hw : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c, vertexWeight c (z + t • u) = vertexWeight c z := by
    have key : ∀ s, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ℤ,
        cellWeight i (pointCoord s (z + t • u) + 1 / 2) = cellWeight i (pointCoord s z + 1 / 2) :=
      fun s => by
      by_cases h : pointCoord s u = 0
      · exact .of_forall fun t i => by rw [hcoord, h, mul_zero, add_zero]
      obtain ⟨n, hn⟩ := hu s h
      filter_upwards [(((contDiff_pointCoord s).continuous.tendsto z).comp htend).sub_const
        (n : ℝ) |>.abs.eventually (gt_mem_nhds hn)] with t ht i
      rw [Function.comp_apply] at ht
      obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
      obtain ⟨h₃, h₄⟩ := abs_lt.1 hn
      have hs : ∀ x : ℝ, (n : ℝ) - 1 / 4 < x → x < n + 1 / 4 → ∀ m : ℤ,
          step (x + 1 / 2 - m) = if m ≤ n then 1 else 0 := fun x hx hx' m => by
        split_ifs with hm
        · have : (m : ℝ) ≤ n := by exact_mod_cast hm
          exact step_of_ge (by linarith)
        · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast not_le.1 hm
          exact step_of_le (by linarith)
      have hc : ∀ x : ℝ, (n : ℝ) - 1 / 4 < x → x < n + 1 / 4 → cellWeight i (x + 1 / 2) =
          (if i ≤ n then (1 : ℝ) else 0) - if i + 1 ≤ n then 1 else 0 := fun x hx hx' => by
        rw [← hs x hx hx', ← hs x hx hx', cellWeight]
        push_cast
        ring_nf
      rw [hc _ (by linarith) (by linarith), hc _ (by linarith) (by linarith)]
    filter_upwards [(eventually_all_finset planes).2 fun s _ => key s] with t ht c
    simp only [vertexWeight, cubeWeight, pointCoord_add_halfStep]
    exact prod_congr rfl fun s hs => ht s hs _
  have hev : (fun t : ℝ => mixedField sheets S (z + t • u)) =ᶠ[𝓝 0]
      fun _ => mixedField sheets S z := by
    filter_upwards [hw, (htend.add_const halfStep).eventually
      (eventually_isNear (p := z + halfStep) (v := upperCorner z) (isNear_nearestVertex _))]
      with t ht hnear
    rw [mixedField_eq_sum hnear]
    simp only [ht]
    rfl
  have h := ((contDiff_mixedField sheets S).differentiable (by simp) z).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev)

/-- Nor does the field between the sheets. -/
theorem fderiv_collarField_eq_zero_of_near (hac : ∀ w, IsAcuteAt sheets w)
    (hz : z ∈ openCells sheets R)
    (hu : ∀ s, pointCoord s u ≠ 0 → ∃ n : ℤ, |pointCoord s z - n| < 1 / 4) :
    fderiv ℝ (collarField sheets) z u = 0 := by
  have h : collarField sheets =ᶠ[𝓝 z] mixedField sheets (cubesAt z) := by
    filter_upwards [eventually_cubesAt_subset z] with z' h'
    exact collarField_eq_mixedField hac hz.2 h'
  rw [h.fderiv_eq]
  exact fderiv_mixedField_eq_zero_of_near _ hu

/-- **Differentials of invariant maps along the field.**  Along a line of a field that does not
change in a direction, a map that kills the field has one derivative in that direction. -/
theorem fderiv_apply_eq_of_curve {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set E} (hO : IsOpen O) {φ : E → F} {W : E → E}
    (hφ : ContDiffOn ℝ ∞ φ O) (hW : ContDiffOn ℝ ∞ W O)
    (hinv : ∀ z ∈ O, fderiv ℝ φ z (W z) = 0) {γ : ℝ → E} {τ : ℝ} (hτ : 0 ≤ τ)
    (hγ : ∀ t ∈ Icc 0 τ, γ t ∈ O ∧ ∃ k : ℝ, HasDerivAt γ (k • W (γ t)) t) {u : E}
    (hu : ∀ t ∈ Icc 0 τ, fderiv ℝ W (γ t) u = 0) :
    fderiv ℝ φ (γ τ) u = fderiv ℝ φ (γ 0) u := by
  have hd : ∀ t ∈ Icc 0 τ, HasDerivAt (fun t => fderiv ℝ φ (γ t) u) 0 t := by
    intro t ht
    obtain ⟨hz, k, hk⟩ := hγ t ht
    have hφ₂ : ContDiffAt ℝ ∞ φ (γ t) := hφ.contDiffAt (hO.mem_nhds hz)
    have hD : DifferentiableAt ℝ (fderiv ℝ φ) (γ t) :=
      (hφ₂.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hW' : DifferentiableAt ℝ W (γ t) :=
      (hW.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have h0 : fderiv ℝ (fderiv ℝ φ) (γ t) u (W (γ t)) = 0 := by
      have he : (fun z => fderiv ℝ φ z (W z)) =ᶠ[𝓝 (γ t)] fun _ => 0 :=
        eventually_of_mem (hO.mem_nhds hz) hinv
      have h := congrArg (fun A => A u)
          ((hD.hasFDerivAt.clm_apply hW'.hasFDerivAt).fderiv.symm.trans
        he.fderiv_eq)
      simpa [hu t ht] using h
    have h₁ := (hD.hasFDerivAt.comp_hasDerivAt t hk).clm_apply (hasDerivAt_const t u)
    refine h₁.congr_deriv ?_
    rw [(hφ₂.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq (k • W (γ t)) u]
    simp [h0]
  exact constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) τ (Set.right_mem_Icc.2 hτ)

/-- The differential at a point below the level of a map onto a level along the lines of the
field, on the vectors along which the field does not change on the line. -/
theorem fderiv_levelMap_apply (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R)) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {r : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {b c : ℝ} (hc : c ≤ 15 / 16)
    (hr : ContDiffOn ℝ ∞ r (openCells sheets R))
    (hlev : ∀ x ∈ openCells sheets R, cellValue sheets κ x ≤ b → cellValue sheets κ (r x) = c)
    (hcurve : ∀ x ∈ openCells sheets R, cellValue sheets κ x ≤ b →
      ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = x ∧ γ τ = r x ∧
        ∀ t ∈ Icc 0 τ, γ t ∈ openCells sheets R ∧
          ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ openCells sheets R) (hxb : cellValue sheets κ x < b) {τ : ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ} (hτ : 0 ≤ τ) (hγ₀ : γ 0 = x) (hγτ : γ τ = r x)
    (hγ : ∀ t ∈ Icc 0 τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    {u : ℝ × ℝ × ℝ} (hu : ∀ t ∈ Icc 0 τ, fderiv ℝ (collarField sheets) (γ t) u = 0) :
    fderiv ℝ r x u = u - (fderiv ℝ (cellValue sheets κ) (r x) u /
      fderiv ℝ (cellValue sheets κ) (r x) (collarField sheets (r x))) •
        collarField sheets (r x) := by
  set U := openCells sheets R
  set f := cellValue sheets κ
  set W := collarField sheets
  have hUo : IsOpen U := isOpen_openCells sheets R
  have hfs : ContDiffOn ℝ ∞ f U := contDiffOn_cellValue hac hκ hκ₁
  -- a second map onto a higher level is invariant up to the first
  obtain ⟨ψ, r₂, -, -, hflat, -, hψlt, hr₂, -, h₂⟩ := exists_regionRetraction hac hfin hR hκ hκ₁
    (b := 31 / 32) (c₀ := 63 / 64) (by norm_num) (by norm_num)
  set O := U ∩ f ⁻¹' Iio (31 / 32)
  have hO : IsOpen O := hfs.continuousOn.isOpen_inter_preimage hUo isOpen_Iio
  have hinv : ∀ z ∈ O, fderiv ℝ r₂ z (W z) = 0 := fun z hz => by
    obtain ⟨-, -, -, -, h, -⟩ := h₂ z hz.1 (by linarith [show f z < 31 / 32 from hz.2])
    exact h (le_of_lt (show f z < 31 / 32 from hz.2))
  have hline : ∀ (σ : ℝ) (η : ℝ → ℝ × ℝ × ℝ), 0 ≤ σ → f (η σ) = c →
      (∀ t ∈ Icc 0 σ, η t ∈ U ∧ ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt η (k • W (η t)) t) →
      ∀ t ∈ Icc 0 σ, η t ∈ O ∧ ∃ k : ℝ, HasDerivAt η (k • W (η t)) t :=
    fun σ η hσ he hη t ht => by
    refine ⟨⟨(hη t ht).1, ?_⟩, (hη t ht).2.imp fun k hk => hk.2⟩
    have h := monotoneOn_cellValue_curve hac hκ hκ₁ hη ht (Set.right_mem_Icc.2 hσ) ht.2
    show f (η t) < 31 / 32
    linarith [show f (η t) ≤ c from he ▸ h]
  set q := r x
  have hq : f q = c := hlev x hx hxb.le
  have hqU : q ∈ U := hγτ ▸ (hγ τ (Set.right_mem_Icc.2 hτ)).1
  have hqO : q ∈ O := ⟨hqU, show f q < 31 / 32 by linarith⟩
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ U ∧ f z < b := (hUo.eventually_mem hx).and
    ((hfs.continuousOn.continuousAt (hUo.mem_nhds hx)).eventually (gt_mem_nhds hxb))
  have hcomp : ∀ᶠ z in 𝓝 x, r₂ (r z) = r₂ z := hnear.mono fun z hz => by
    obtain ⟨σ, η, hσ, hη₀, hησ, hη⟩ := hcurve z hz.1 hz.2.le
    have hl := hline σ η hσ (hησ ▸ hlev z hz.1 hz.2.le) hη
    have hd : ∀ t ∈ Icc 0 σ, HasDerivAt (fun t => r₂ (η t)) 0 t := fun t ht => by
      obtain ⟨hz, k, hk⟩ := hl t ht
      exact ((hr₂.differentiableOn (by simp)).differentiableAt
        (hUo.mem_nhds hz.1)).hasFDerivAt.comp_hasDerivAt t hk |>.congr_deriv
          (by rw [map_smul, hinv _ hz, smul_zero])
    have := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) σ (Set.right_mem_Icc.2 hσ)
    rwa [hη₀, hησ] at this
  have hrd : DifferentiableAt ℝ r x := (hr.differentiableOn (by simp)).differentiableAt
    (hUo.mem_nhds hx)
  have hr₂d : DifferentiableAt ℝ r₂ q := (hr₂.differentiableOn (by simp)).differentiableAt
    (hUo.mem_nhds hqU)
  have hsame : fderiv ℝ r₂ q u = fderiv ℝ r₂ x u := by
    have h := fderiv_apply_eq_of_curve hO (hr₂.mono inter_subset_left)
      ((contDiffOn_collarField hac R).mono inter_subset_left) hinv hτ
      (hline τ γ hτ (hγτ ▸ hq) hγ) hu
    rwa [hγ₀, hγτ] at h
  have hker : fderiv ℝ r₂ q (fderiv ℝ r x u - u) = 0 := by
    rw [map_sub, ← ContinuousLinearMap.comp_apply, ← fderiv_comp x hr₂d hrd, hsame,
      Filter.EventuallyEq.fderiv_eq (show (r₂ ∘ r) =ᶠ[𝓝 x] r₂ from hcomp), sub_self]
  -- the kernel at the end is the line of the field
  obtain ⟨h₂U, h₂v, h₂lt, htan, -, -⟩ := h₂ q hqU (by linarith [show f q < 31 / 32 from hqO.2])
  have hWq : 0 < fderiv ℝ f q (W q) :=
    fderiv_cellValue_collarField_pos hac hκ hκ₁ hqU (show f q < 1 by linarith)
  set T : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ := (fderiv ℝ r₂ q).toLinearMap
  set D : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ := (fderiv ℝ f (r₂ q)).toLinearMap
  have hD : Module.finrank ℝ (LinearMap.ker D) = 2 := by
    have hne : D ≠ 0 := fun e => by
      have h := fderiv_cellValue_collarField_pos hac hκ hκ₁ h₂U
        (show f (r₂ q) < 1 by linarith [show f (r₂ q) = ψ (f q) from h₂v])
      have := congrArg (fun A => A (W (r₂ q))) e
      simp only [LinearMap.zero_apply, D, ContinuousLinearMap.coe_coe] at this
      linarith
    have h := LinearMap.finrank_range_add_finrank_ker D
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, Module.finrank_self,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
    omega
  have hrange : LinearMap.ker D ≤ LinearMap.range T := fun w hw => by
    obtain ⟨w', -, hw'⟩ := htan w hw
    exact ⟨w', hw'⟩
  have hspan : LinearMap.ker T = Submodule.span ℝ {W q} := by
    refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hinv q hqO
    · have h := LinearMap.finrank_range_add_finrank_ker T
      have h' := Submodule.finrank_mono hrange
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
      rw [finrank_span_singleton (fun e => by simp [e] at hWq)]
      omega
  obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1
    (hspan ▸ (LinearMap.mem_ker.2 hker : fderiv ℝ r x u - u ∈ LinearMap.ker T))
  -- the image is tangent to the level
  have htang : fderiv ℝ f q (fderiv ℝ r x u) = 0 := by
    have hev : f ∘ r =ᶠ[𝓝 x] fun _ => c := hnear.mono fun z hz => hlev z hz.1 hz.2.le
    have h := congrArg (fun A => A u)
        ((fderiv_comp x ((hfs.differentiableOn (by simp)).differentiableAt
      (hUo.mem_nhds hqU)) hrd).symm.trans hev.fderiv_eq)
    simpa using h
  have hl' : fderiv ℝ r x u = u + l • W q := by rw [hl]; abel
  rw [hl', map_add, map_smul, smul_eq_mul] at htang
  rw [hl', sub_eq_add_neg, ← neg_smul, ← neg_div,
    show -fderiv ℝ f q u / fderiv ℝ f q (W q) = l by rw [div_eq_iff hWq.ne']; linarith]

/-- **The end of a point of a closed face.** -/
theorem exists_rimEnd (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R)) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1 / 16) {r : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {b c : ℝ} (hb : 7 / 8 < b)
    (hr : ContDiffOn ℝ ∞ r (openCells sheets R))
    (hlev : ∀ x ∈ openCells sheets R, cellValue sheets κ x ≤ b → cellValue sheets κ (r x) = c)
    (hcurve : ∀ x ∈ openCells sheets R, cellValue sheets κ x ≤ b →
      ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = x ∧ γ τ = r x ∧
        (∀ t ∈ Icc 0 τ, γ t ∈ openCells sheets R ∧
          ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) ∧
        b ≤ cellValue sheets κ (γ τ) ∧ cellValue sheets κ (γ τ) ≤ 15 / 16)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h G : ℝ × ℝ × ℝ → F}
    (hh : ∀ q ∈ openCells sheets R, cellValue sheets κ q = c → ContDiffAt ℝ ∞ h q)
    (hG : ContDiff ℝ ∞ G) {y : ℝ × ℝ × ℝ} (ho : octantCube v o ∈ R)
    (he : IsExposed sheets v o p) (hy : octantCube v o ∈ cubesAt y)
    (hp : pointCoord p y = normalCoord p v)
    (hEq : ∀ x ∈ openCells sheets R, octantCube v o ∈ cubesAt x → cellValue sheets κ x ≤ b →
      G x = h (r x)) :
    ∃ q ∈ openCells sheets R, cellValue sheets κ q = c ∧
      (∀ s, |pointCoord s q - pointCoord s y| ≤ κ / 4 ∧ ∀ ζ : ℝ, 0 ≤ ζ → ζ < 1 / 4 →
        1 - 1 / 128 < step ζ → |pointCoord s q - pointCoord s y| ≤ ζ * κ) ∧
      (∀ w a a', (∀ s, |pointCoord s y - normalCoord s w| ≤ 5 / 8) →
        octantCube w a = octantCube v o → octantCube w a' ∈ cubesAt q →
          SameSector sheets w a a') ∧
      G y = h q ∧ ∀ u, (∀ s, pointCoord s u ≠ 0 → ∃ n : ℤ, |pointCoord s y - n| < 1 / 8) →
        fderiv ℝ G y u = fderiv ℝ h q (u - (fderiv ℝ (cellValue sheets κ) q u /
          fderiv ℝ (cellValue sheets κ) q (collarField sheets q)) • collarField sheets q) := by
  classical
  have hκ1 : κ ≤ 1 := hκ₁.trans (by norm_num)
  set U := openCells sheets R
  set f := cellValue sheets κ
  set W := collarField sheets
  have hUo : IsOpen U := isOpen_openCells sheets R
  have hfs : ContDiffOn ℝ ∞ f U := contDiffOn_cellValue hac hκ hκ1
  -- the points towards the middle of the cube
  set cen : ℝ × ℝ × ℝ := (((octantCube v o).x + 1 / 2 : ℝ), ((octantCube v o).y + 1 / 2 : ℝ),
    ((octantCube v o).z + 1 / 2 : ℝ))
  set x : ℝ → ℝ × ℝ × ℝ := fun t => (1 - t) • y + t • cen with hx
  have hxc : Continuous x := by fun_prop
  have hx0 : x 0 = y := by simp [hx]
  have hev : ∀ {P : ℝ × ℝ × ℝ → Prop}, (∀ᶠ z in 𝓝 y, P z) → ∀ᶠ t in 𝓝[>] (0 : ℝ), P (x t) :=
    fun h => nhdsWithin_le_nhds (hxc.continuousAt.preimage_mem_nhds (by rwa [hx0]))
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ openCube (octantCube v o) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using toCentre_mem_openCube hy ht
  obtain ⟨v₁, o₁, hcube, he₁, -, hp₁, -, hnear⟩ :=
    exists_near_corner (neg := fun _ => true) he hy hp
  have hp₁' : pointCoord p y = normalCoord p v₁ := by rw [hp, hp₁]
  have hyU := notMem_openCells_of_face (R := R) hac he hy hp
  have hu₁ : IsNear v₁ y := fun s => (hnear s).trans_lt (by norm_num)
  obtain ⟨η, m, hη, -, hmargin⟩ := exists_faceMargin
  have hηκ : 0 < η * κ := mul_pos hη hκ
  -- near the face: below `b`, near the corner, the face weighted at a narrow overlap
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ openCube (octantCube v o) ∧ f (x t) < b ∧
      IsNear v₁ (x t) ∧ (∀ s, |pointCoord s (x t) - normalCoord s v₁| ≤ 5 / 8) ∧
      |pointCoord p (x t) - normalCoord p v₁| < η * κ / 4 := by
    have hlt : sectorFun sheets v₁ o₁ (magnify κ v₁ y) < b :=
      (sectorFun_magnify_le hac hR hκ hu₁ (hcube ▸ ho) hyU).trans_lt hb
    have h5 : ∀ᶠ z in 𝓝 y, ∀ s ∈ planes, |pointCoord s z - normalCoord s v₁| ≤ 5 / 8 :=
      (eventually_all_finset planes).2 fun s _ =>
        ((((contDiff_pointCoord s).continuous.sub continuous_const).abs.continuousAt.eventually
          (gt_mem_nhds ((hnear s).trans_lt (by norm_num : (1 : ℝ) / 2 < 5 / 8))))).mono
            fun z hz => hz.le
    have hp4 : ∀ᶠ z in 𝓝 y, |pointCoord p z - normalCoord p v₁| < η * κ / 4 :=
      ((contDiff_pointCoord p).continuous.sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by
          show |pointCoord p y - normalCoord p v₁| < η * κ / 4
          rw [hp₁', sub_self, abs_zero]
          positivity))
    filter_upwards [hmem, hev ((((contDiff_sectorFun.comp (contDiff_magnify κ v₁)).continuous
      |>.continuousAt.eventually (gt_mem_nhds hlt)).and (eventually_isNear hu₁)).and
        (h5.and hp4))] with t ht ht'
    refine ⟨ht, ?_, ht'.1.2, fun s => ht'.2.1 s (mem_planes s), ht'.2.2⟩
    have hc : octantCube v₁ o₁ ∈ cubesAt (x t) :=
      hcube.symm ▸ fun s => ⟨(ht s).1.le, (ht s).2.le⟩
    show cellValue sheets κ (x t) < b
    rw [cellValue_eq hac hκ hκ1 (openCube_subset_openCells ho ht) ht'.1.2 hc]
    exact ht'.1.1
  obtain ⟨ts, hts⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hts.eventually hgood)
  set xs : ℕ → ℝ × ℝ × ℝ := fun n => x (ts (n + N₀))
  have hts' : Tendsto (fun n => ts (n + N₀)) atTop (𝓝 0) :=
    (hts.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N₀)
  have hxs : Tendsto xs atTop (𝓝 y) := hx0 ▸ (hxc.tendsto 0).comp hts'
  have hg : ∀ n, xs n ∈ openCube (octantCube v o) ∧ f (xs n) < b ∧ IsNear v₁ (xs n) ∧
      (∀ s, |pointCoord s (xs n) - normalCoord s v₁| ≤ 5 / 8) ∧
      |pointCoord p (xs n) - normalCoord p v₁| < η * κ / 4 :=
    fun n => hN₀ _ (Nat.le_add_left _ _)
  have hU : ∀ n, xs n ∈ U := fun n => openCube_subset_openCells ho (hg n).1
  choose τ γ hτ hγ₀ hγτ hγ hlo hhi using fun n => hcurve _ (hU n) (hg n).2.1.le
  have hvc : ∀ n, f (r (xs n)) = c := fun n => hlev _ (hU n) (hg n).2.1.le
  have hcb : b ≤ c := by have := hlo 0; rwa [hγτ, hvc] at this
  have hc : c ≤ 15 / 16 := by have := hhi 0; rwa [hγτ, hvc] at this
  -- near the plane of the face its two sides are weighted
  have hweight : ∀ n, octantCube v₁ o₁ ∈ cubesAt (xs n) ∧ ∀ κ', 0 < κ' →
      |pointCoord p (xs n) - normalCoord p v₁| < κ' / 4 →
        0 < octantWeight v₁ o₁ (magnify κ' v₁ (xs n)) ∧
          0 < octantWeight v₁ (o₁.flip p) (magnify κ' v₁ (xs n)) := fun n => by
    obtain ⟨hin, -, -, -, -⟩ := hg n
    have hc₁ : octantCube v₁ o₁ ∈ cubesAt (xs n) :=
      hcube.symm ▸ fun s => ⟨(hin s).1.le, (hin s).2.le⟩
    refine ⟨hc₁, fun κ' hκ' hp4 => ?_⟩
    have hside : ∀ s, 0 ≤ sideSgn (o₁.side s) * (pointCoord s (xs n) - normalCoord s v₁) :=
      fun s => by
      have := hc₁ s
      rw [normalCoord_octantCube] at this
      cases hs : o₁.side s <;> simp only [hs, sideSgn, Bool.false_eq_true, if_false, if_true,
        Int.cast_sub, Int.cast_one, sub_zero, one_mul, neg_one_mul] at this ⊢ <;>
        linarith [this.1, this.2]
    have hw : ∀ a : Octant, (∀ s, s ≠ p → a.side s = o₁.side s) →
        0 < octantWeight v₁ a (magnify κ' v₁ (xs n)) := fun a ha =>
      octantWeight_pos_iff.2 fun s => sideWeight_pos_iff.2 <| by
        rw [pointCoord_magnify, mul_div, lt_div_iff₀ hκ']
        rcases eq_or_ne s p with rfl | hs
        · have h4 := abs_lt.1 hp4
          cases a.side s <;> simp only [sideSgn, Bool.false_eq_true, if_false, if_true, one_mul,
            neg_one_mul] <;> linarith
        · rw [ha s hs]
          linarith [hside s]
    exact ⟨hw o₁ fun _ _ => rfl, hw _ fun s hs => Octant.side_flip_of_ne _ hs⟩
  -- no coordinate moves more than a quarter of the overlap
  have hmove : ∀ n, ∀ t ∈ Icc 0 (τ n), ∀ s,
      |pointCoord s (γ n t) - pointCoord s (xs n)| ≤ κ / 4 := fun n => by
    obtain ⟨-, -, -, h5, hp4⟩ := hg n
    obtain ⟨hc₁, hw⟩ := hweight n
    obtain ⟨hw, hw'⟩ := hw _ hηκ hp4
    have h := (hmargin (v := v₁) (o₀ := o₁) (o := o₁) (p := p) hac hκ hκ₁ hηκ le_rfl (hτ n)
      (hγ n) (hhi n) (by simpa [hγ₀] using h5) (by rwa [hγ₀]) .refl he₁
      (by rwa [hγ₀]) (by rwa [hγ₀])).1
    rw [hγ₀] at h
    exact h
  set qs : ℕ → ℝ × ℝ × ℝ := fun n => r (xs n)
  have hqU : ∀ n, qs n ∈ U := fun n => by
    have := (hγ n (τ n) (Set.right_mem_Icc.2 (hτ n))).1
    rwa [hγτ] at this
  obtain ⟨q, hq, φ, hφ, hlim⟩ := (isCompact_band hac hfin hR hκ hκ1 (hb.trans_le hcb)
    (show c < 1 by linarith)).tendsto_subseq (x := qs) fun n =>
      ⟨hqU n, (hvc n).ge, (hvc n).le⟩
  obtain ⟨hqU', hq₁, hq₂⟩ := hq
  have hqc : f q = c := le_antisymm hq₂ hq₁
  have hxφ : Tendsto (xs ∘ φ) atTop (𝓝 y) := hxs.comp hφ.tendsto_atTop
  have hqy : ∀ s, |pointCoord s q - pointCoord s y| ≤ κ / 4 := fun s =>
    le_of_tendsto ((((contDiff_pointCoord s).continuous.tendsto q).comp hlim).sub
      (((contDiff_pointCoord s).continuous.tendsto y).comp hxφ)).abs <|
      .of_forall fun n => by
        have := hmove (φ n) _ (Set.right_mem_Icc.2 (hτ (φ n))) s
        rwa [hγτ] at this
  have hsharp : ∀ ζ : ℝ, 0 ≤ ζ → ζ < 1 / 4 → 1 - 1 / 128 < step ζ → ∀ s,
      |pointCoord s q - pointCoord s y| ≤ ζ * κ := fun ζ hζ hζ' hstep s => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set κ' := min (4 * ε) (2 * ((1 / 4 - ζ) * κ))
    have hκ' : 0 < κ' := lt_min (by linarith) (mul_pos two_pos (mul_pos (by linarith) hκ))
    refine le_of_tendsto ((((contDiff_pointCoord s).continuous.tendsto q).comp hlim).sub
      (((contDiff_pointCoord s).continuous.tendsto y).comp hxφ)).abs ?_
    filter_upwards [((((contDiff_pointCoord p).continuous.tendsto y).comp hxφ).sub_const
      (normalCoord p v₁ : ℝ)).abs.eventually (gt_mem_nhds (show
        |pointCoord p y - normalCoord p v₁| < κ' / 4 by
          rw [hp₁', sub_self, abs_zero]; positivity))] with n hn
    obtain ⟨hc₁, hw⟩ := hweight (φ n)
    obtain ⟨hw, hw'⟩ := hw κ' hκ' hn
    have hle : ζ * κ + κ' / 2 ≤ κ / 4 := by
      linarith [min_le_right (4 * ε) (2 * ((1 / 4 - ζ) * κ))]
    have h := (weighted_of_fieldLine (v := v₁) (o₀ := o₁) (o := o₁) (p := p) hac hκ hκ₁ hζ hstep
      hκ' hle (hτ _) (hγ _) (hhi _) (by simpa [hγ₀] using (hg (φ n)).2.2.2.1) (by rwa [hγ₀]) .refl
      he₁ (by rwa [hγ₀]) (by rwa [hγ₀])).1 _ (Set.right_mem_Icc.2 (hτ _)) s
    rw [hγ₀, hγτ] at h
    exact h.trans (by linarith [min_le_left (4 * ε) (2 * ((1 / 4 - ζ) * κ))])
  have hGx : ∀ n, G =ᶠ[𝓝 (xs n)] h ∘ r := fun n => by
    have hop : IsOpen (openCube (octantCube v o)) := by
      have e : openCube (octantCube v o) = ⋂ s ∈ planes, {z | (normalCoord s (octantCube v o) : ℝ) <
          pointCoord s z ∧ pointCoord s z < normalCoord s (octantCube v o) + 1} := by
        ext z; simp [openCube]
      rw [e]
      exact isOpen_biInter_finset fun s _ => (isOpen_lt continuous_const
        (contDiff_pointCoord s).continuous).inter
          (isOpen_lt (contDiff_pointCoord s).continuous continuous_const)
    filter_upwards [hop.mem_nhds (hg n).1,
      (hfs.continuousOn.continuousAt (hUo.mem_nhds (hU n))).eventually
        (gt_mem_nhds (hg n).2.1)] with z hz hzb
    exact hEq z (openCube_subset_openCells ho hz) (fun s => ⟨(hz s).1.le, (hz s).2.le⟩) hzb.le
  refine ⟨q, hqU', hqc, fun s => ⟨hqy s, fun ζ h h' h'' => hsharp ζ h h' h'' s⟩, fun w a a' hw hwa
      ha' => ?_, ?_, fun u hu => ?_⟩
  · -- the sector of the end
    have hev₁ : ∀ᶠ n in atTop, cubesAt (qs (φ n)) ⊆ cubesAt q ∧
        ∀ s ∈ planes, |pointCoord s (xs (φ n)) - normalCoord s w| < 11 / 16 :=
      (hlim.eventually (eventually_cubesAt_subset q)).and ((eventually_all_finset planes).2
        fun s _ => ((((contDiff_pointCoord s).continuous.tendsto y).comp hxφ).sub_const
          (normalCoord s w : ℝ)).abs.eventually
            (gt_mem_nhds ((hw s).trans_lt (by norm_num : (5 : ℝ) / 8 < 11 / 16))))
    obtain ⟨n, hn₁, hn₂⟩ := hev₁.exists
    have hnw : ∀ t ∈ Icc 0 (τ (φ n)), IsNear w (γ (φ n) t) := fun t ht s => by
      have := abs_sub_le (pointCoord s (γ (φ n) t)) (pointCoord s (xs (φ n))) (normalCoord s w : ℝ)
      linarith [hmove (φ n) t ht s, hn₂ s (mem_planes s)]
    obtain ⟨a₁, ha₁⟩ := exists_octantCube_mem (hnw _ (Set.right_mem_Icc.2 (hτ (φ n))))
    have hfirst : octantCube w a ∈ cubesAt (γ (φ n) 0) := by
      rw [hγ₀, hwa]
      exact fun s => ⟨((hg (φ n)).1 s).1.le, ((hg (φ n)).1 s).2.le⟩
    refine (sameSector_of_curve hac (hτ _) (hγ (φ n)) hnw hfirst ha₁).trans
      (sameSector_of_pairwise hac hqU'.2 ?_ ha')
    rw [hγτ] at ha₁
    exact hn₁ ha₁
  · refine tendsto_nhds_unique ((hG.continuous.tendsto y).comp hxφ)
      (((hh q hqU' hqc).continuousAt.tendsto.comp hlim).congr fun n => ?_)
    exact (hGx (φ n)).self_of_nhds.symm
  · have hdW : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (τ (φ n)), fderiv ℝ W (γ (φ n) t) u = 0 := by
      have : ∀ᶠ n in atTop, ∀ s ∈ planes, |pointCoord s (xs (φ n)) - pointCoord s y| < 1 / 16 :=
        (eventually_all_finset planes).2 fun s _ =>
          ((((contDiff_pointCoord s).continuous.tendsto y).comp hxφ).sub_const
            (pointCoord s y)).abs.eventually (gt_mem_nhds (by simp))
      filter_upwards [this] with n hn t ht
      refine fderiv_collarField_eq_zero_of_near hac (hγ (φ n) t ht).1 fun s hs => ?_
      obtain ⟨i, hi⟩ := hu s hs
      refine ⟨i, ?_⟩
      have := abs_sub_le (pointCoord s (γ (φ n) t)) (pointCoord s (xs (φ n))) (i : ℝ)
      have := abs_sub_le (pointCoord s (xs (φ n))) (pointCoord s y) (i : ℝ)
      linarith [hmove (φ n) t ht s, hn s (mem_planes s)]
    have hdG : Tendsto (fun n => fderiv ℝ G (xs (φ n)) u) atTop (𝓝 (fderiv ℝ G y u)) :=
      (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).tendsto y).comp hxφ
    have hWc : ContinuousAt W q :=
      (contDiffOn_collarField hac R).continuousOn.continuousAt (hUo.mem_nhds hqU')
    have hdf : ContinuousAt (fderiv ℝ f) q :=
      (hfs.continuousOn_fderiv_of_isOpen hUo (by simp)).continuousAt (hUo.mem_nhds hqU')
    have hpos : fderiv ℝ f q (W q) ≠ 0 :=
      (fderiv_cellValue_collarField_pos hac hκ hκ1 hqU' (show f q < 1 by linarith)).ne'
    have hF : ContinuousAt (fun z => fderiv ℝ h z
        (u - (fderiv ℝ f z u / fderiv ℝ f z (W z)) • W z)) q :=
      (((hh q hqU' hqc).fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply
        (continuousAt_const.sub (((hdf.clm_apply continuousAt_const).div
          (hdf.clm_apply hWc) hpos).smul hWc))
    refine tendsto_nhds_unique hdG ((hF.tendsto.comp hlim).congr' ?_)
    filter_upwards [hdW] with n hn
    simp only [Function.comp_apply]
    rw [(hGx (φ n)).fderiv_eq, fderiv_comp (xs (φ n)) ((hh _ (hqU _) (hvc _)).differentiableAt
        (by simp))
      ((hr.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds (hU _))),
      ContinuousLinearMap.comp_apply, fderiv_levelMap_apply hac hfin hR hκ hκ1 hc hr hlev
        (fun z hz hzb => by
          obtain ⟨σ, η', h₁, h₂, h₃, h₄, -⟩ := hcurve z hz hzb
          exact ⟨σ, η', h₁, h₂, h₃, h₄⟩)
        (hU _) (hg _).2.1 (hτ _) (hγ₀ _) (hγτ _) (hγ _) hn]

end FloerLinks.Lattice
