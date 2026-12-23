/-
Values on two resolutions of a crossing of a curve with the core of a tube.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FundamentalGroup.SegValue
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The two resolutions of a crossing

A short piece of curve, read in the coordinates of a tube, passes through the core with a
velocity that is not parallel to it.  Pushed to either side it misses the core, and the two values
of a homomorphism of the group of the link to a commutative group differ by the value on the
meridian.

These are auxiliary definitions for the proofs about surgery presentations; none of them is a
notion of a source.

## Main results

* `Knot.Tube.puncturedMap`: the coordinates of a tube off the core, in the complement.
* `Knot.Tube.segValue_resolution`: the two values differ by the meridian.
-/

noncomputable section

open Set FundamentalGroup
open scoped Manifold ContDiff Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

open Classical in
/-- The point with the given coordinates in a tube, in the complement of the link; the base point
on the core. -/
def puncturedMap (T : Tube L) (i : Fin n) (z : ℝ × ℂ) : L.complement :=
  if h : z.2 = 0 then T.basePoint i else ⟨T i z, T.mem_complement i z.1 h⟩

theorem coe_puncturedMap (T : Tube L) (i : Fin n) {z : ℝ × ℂ} (hz : z.2 ≠ 0) :
    (T.puncturedMap i z : M) = T i z := by
  rw [puncturedMap, dif_neg hz]

theorem continuousOn_puncturedMap (T : Tube L) (i : Fin n) :
    ContinuousOn (T.puncturedMap i) {z | z.2 ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.2 ?_
  exact ((T.continuous i).comp continuous_subtype_val).congr fun z =>
    (T.coe_puncturedMap i z.2).symm

variable {A : Type*} [CommGroup A]

/-- In a convex set the values add. -/
theorem segValue_mul_of_convex {S E : Type*} [TopologicalSpace S] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x₀ : S} {φ : FundamentalGroup S x₀ →* A} {η : ∀ y : S, Path x₀ y}
    {P : Set E} (hP : Convex ℝ P) {g : E → S} (hg : ContinuousOn g P) {c₁ c₂ c₃ : ℝ → E}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : ContinuousOn c₁ (uIcc a₁ b₁)) (m₁ : MapsTo c₁ (uIcc a₁ b₁) P)
    (h₂ : ContinuousOn c₂ (uIcc a₂ b₂)) (m₂ : MapsTo c₂ (uIcc a₂ b₂) P)
    (h₃ : ContinuousOn c₃ (uIcc a₃ b₃)) (m₃ : MapsTo c₃ (uIcc a₃ b₃) P)
    (e : c₁ b₁ = c₂ a₂) (e₀ : c₁ a₁ = c₃ a₃) (e₁ : c₂ b₂ = c₃ b₃) :
    segValue φ η (g ∘ c₁) a₁ b₁ * segValue φ η (g ∘ c₂) a₂ b₂ =
      segValue φ η (g ∘ c₃) a₃ b₃ := by
  have hx : c₁ a₁ ∈ P := m₁ left_mem_uIcc
  have hy : c₁ b₁ ∈ P := m₁ right_mem_uIcc
  have hz : c₂ b₂ ∈ P := m₂ right_mem_uIcc
  have := hP.contractibleSpace ⟨_, hx⟩
  let p : Path (⟨_, hx⟩ : ↥P) ⟨_, hy⟩ := PathConnectedSpace.somePath _ _
  let q : Path (⟨_, hy⟩ : ↥P) ⟨_, hz⟩ := PathConnectedSpace.somePath _ _
  rw [segValue_comp_eq_pathValue_map hP hg h₁ m₁ p rfl rfl,
    segValue_comp_eq_pathValue_map hP hg h₂ m₂ q e rfl,
    segValue_comp_eq_pathValue_map hP hg h₃ m₃ (p.trans q) e₀ e₁, Path.map_trans, pathValue_trans]

/-- The points on one side of the line `{z | (z / a).re = 0}`, with one of the two rays of it. -/
def sideSet (a : ℂ) (σ σ' : ℝ) : Set (ℝ × ℂ) :=
  {z | 0 < σ * (z.2 / a).re ∨ (z.2 / a).re = 0 ∧ 0 < σ' * (z.2 / a).im}

theorem convex_sideSet (a : ℂ) (σ σ' : ℝ) : Convex ℝ (sideSet a σ σ') := by
  intro x hx y hy u v hu hv huv
  rcases hu.eq_or_lt with rfl | hu
  · simpa [show v = 1 by linarith] using hy
  rcases hv.eq_or_lt with rfl | hv
  · simpa [show u = 1 by linarith] using hx
  have e : ((u • x + v • y).2 / a) = (u : ℂ) * (x.2 / a) + (v : ℂ) * (y.2 / a) := by
    simp [Complex.real_smul]
    ring
  simp only [sideSet, mem_ofPred_eq, e, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
  · left; nlinarith [mul_pos hu hx, mul_pos hv hy]
  · left; rw [hy]; nlinarith [mul_pos hu hx]
  · left; rw [hx]; nlinarith [mul_pos hv hy]
  · right; rw [hx, hy]; constructor
    · ring
    · nlinarith [mul_pos hu hx', mul_pos hv hy']

theorem sideSet_subset (a : ℂ) (σ σ' : ℝ) : sideSet a σ σ' ⊆ {z | z.2 ≠ 0} := by
  intro z hz h
  simp [sideSet, h] at hz

variable (T : Tube L) (i : Fin n) {φ : FundamentalGroup L.complement (T.basePoint i) →* A}
  {η : ∀ y : L.complement, Path (T.basePoint i) y}

/-- The value on a circle round the core is the value on the meridian. -/
theorem segValue_circle_eq (s₀ : ℝ) (c : ℂ) (hc : c ≠ 0) (t₀ : ℝ) :
    segValue φ η (T.puncturedMap i ∘ fun θ : ℝ => (s₀, c * Complex.exp (θ * Complex.I)))
      t₀ (t₀ + 2 * Real.pi) = φ (T.meridianClass i) := by
  have hg := T.continuousOn_puncturedMap i
  set G : ℝ × ℝ → L.complement := fun q => T.puncturedMap i
    (q.2 * s₀, Complex.exp ((q.2 : ℂ) * Complex.log c) * Complex.exp (q.1 * Complex.I))
  have hG : Continuous G := hg.comp_continuous (by fun_prop) fun q =>
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hper : ∀ θ : ℝ, Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := fun θ => by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [segValue_add_period_eq ?_ fun θ => by simp only [Function.comp_apply, hper]]
  swap
  · exact hg.comp_continuous (by fun_prop) fun θ => mul_ne_zero hc (Complex.exp_ne_zero _)
  have h1 := segValue_eq_of_homotopy_loop (φ := φ) (η := η) (G := G) (a := 0) (b := 2 * Real.pi)
    (c := 1) (d := 0) hG.continuousOn fun u _ => by
      simp only [G]
      rw [← hper 0, zero_add]
  have e : (T.puncturedMap i ∘ fun θ : ℝ => (s₀, c * Complex.exp (θ * Complex.I))) =
      fun t => G (t, 1) := funext fun t => by simp [G, Complex.exp_log hc]
  rw [e, h1]
  have h2 := segValue_comp (φ := φ) (η := η) (a := 0) (b := 1) ordConnected_univ
    (F := fun t => G (t, 0)) (hG.comp (continuous_id.prodMk continuous_const)).continuousOn
    (θ := fun t => 2 * Real.pi * t) (by fun_prop) (mapsTo_univ _ _)
  simp only [mul_zero, mul_one] at h2
  rw [← h2, segValue_eq (F := (fun t => G (t, 0)) ∘ fun t => 2 * Real.pi * t)
    ((hG.comp (continuous_id.prodMk continuous_const)).comp (by fun_prop)).continuousOn]
  rw [meridianClass, ← pathValue_loop φ η]
  refine pathValue_congr_fun φ η _ _ fun t => Subtype.ext ?_
  show (G (2 * Real.pi * (0 + (t : ℝ) * (1 - 0)), 0) : M) = _
  simp only [G]
  rw [T.coe_puncturedMap i (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))]
  simp [torusLoop]

/-- **The two resolutions differ by the meridian.**  The curve `u ↦ (τ u, w u)` passes through
the core at `u = 0` only and there from one side of the line `{z | (z / a).re = 0}` to the other;
pushed along `±a i` in the middle it gives two curves with the same ends. -/
theorem segValue_resolution {a : ℂ} (ha : a ≠ 0) {δ : ℝ} (hδ : 0 < δ) {τ ρ : ℝ → ℝ} {w : ℝ → ℂ}
    (hτ : ContinuousOn τ (Icc (-δ) δ)) (hρ : ContinuousOn ρ (Icc (-δ) δ))
    (hw : ContinuousOn w (Icc (-δ) δ)) (hρ0 : 0 < ρ 0) (hρl : ρ (-δ) = 0) (hρr : ρ δ = 0)
    (hw₀ : w 0 = 0) (hsign : ∀ u ∈ Icc (-δ) δ, u ≠ 0 → 0 < u * (w u / a).re) :
    segValue φ η (T.puncturedMap i ∘ fun u => (τ u, w u + (ρ u : ℂ) * (a * Complex.I))) (-δ) δ *
        φ (T.meridianClass i) =
      segValue φ η (T.puncturedMap i ∘ fun u => (τ u, w u - (ρ u : ℂ) * (a * Complex.I)))
        (-δ) δ := by
  have hg := T.continuousOn_puncturedMap i
  set zp : ℝ → ℝ × ℂ := fun u => (τ u, w u + (ρ u : ℂ) * (a * Complex.I)) with hzp
  set zm : ℝ → ℝ × ℂ := fun u => (τ u, w u - (ρ u : ℂ) * (a * Complex.I)) with hzm
  have hpc : ContinuousOn zp (Icc (-δ) δ) := by fun_prop
  have hmc : ContinuousOn zm (Icc (-δ) δ) := by fun_prop
  set m : ℝ → ℝ × ℂ := fun θ => (τ 0, a * (ρ 0 : ℂ) * Complex.exp (θ * Complex.I)) with hm
  have hmcont : Continuous m := by fun_prop
  have hdivp : ∀ u, (zp u).2 / a = w u / a + (ρ u : ℂ) * Complex.I := fun u => by
    simp only [hzp]
    field_simp
  have hdivm : ∀ u, (zm u).2 / a = w u / a - (ρ u : ℂ) * Complex.I := fun u => by
    simp only [hzm]
    field_simp
  have hdivc : ∀ θ : ℝ, (m θ).2 / a = (ρ 0 : ℂ) * Complex.exp (θ * Complex.I) := fun θ => by
    simp only [hm]
    field_simp
  -- the pushed curves on the two sides of the middle
  have hl : ∀ u ∈ Icc (-δ) 0, zp u ∈ sideSet a (-1) 1 ∧ zm u ∈ sideSet a (-1) (-1) := by
    intro u hu
    simp only [sideSet, mem_ofPred_eq, hdivp, hdivm]
    rcases hu.2.eq_or_lt with rfl | hu'
    · simp [hw₀, hρ0]
    · have := hsign u ⟨hu.1, hu.2.trans hδ.le⟩ hu'.ne
      constructor <;> left <;> simp <;> nlinarith
  have hr : ∀ u ∈ Icc 0 δ, zp u ∈ sideSet a 1 1 ∧ zm u ∈ sideSet a 1 (-1) := by
    intro u hu
    simp only [sideSet, mem_ofPred_eq, hdivp, hdivm]
    rcases hu.1.eq_or_lt with rfl | hu'
    · simp [hw₀, hρ0]
    · have := hsign u ⟨(neg_nonpos.2 hδ.le).trans hu.1, hu.2⟩ hu'.ne'
      constructor <;> left <;> simp <;> nlinarith
  -- the quarters of the circle
  have hcirc : ∀ {σ σ' l r : ℝ}, (∀ θ ∈ Icc l r, 0 < σ * Real.cos θ ∨
      Real.cos θ = 0 ∧ 0 < σ' * Real.sin θ) → MapsTo m (Icc l r) (sideSet a σ σ') := by
    intro σ σ' l r h θ hθ
    simp only [sideSet, mem_ofPred_eq, hdivc, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rcases h θ hθ with h' | ⟨h', h''⟩
    · left; nlinarith
    · right; exact ⟨by rw [h', mul_zero], by nlinarith⟩
  have hπ := Real.pi_pos
  have q1 : MapsTo m (Icc (Real.pi / 2) Real.pi) (sideSet a (-1) 1) := hcirc fun θ hθ => by
    rcases hθ.1.eq_or_lt with rfl | h
    · right; simp
    · left; linarith [Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [hθ.2])]
  have q2 : MapsTo m (Icc Real.pi (Real.pi + Real.pi / 2)) (sideSet a (-1) (-1)) :=
    hcirc fun θ hθ => by
    rcases hθ.2.eq_or_lt with rfl | h
    · right; simp [Real.cos_add, Real.sin_add]
    · left; linarith [Real.cos_neg_of_pi_div_two_lt_of_lt
        (show Real.pi / 2 < θ by linarith [hθ.1]) h]
  have q3 : MapsTo m (Icc (Real.pi + Real.pi / 2) (2 * Real.pi)) (sideSet a 1 (-1)) :=
    hcirc fun θ hθ => by
    rcases hθ.1.eq_or_lt with rfl | h
    · right; simp [Real.cos_add, Real.sin_add]
    · left
      rw [one_mul, ← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hθ.2]⟩
  have q4 : MapsTo m (Icc (2 * Real.pi) (2 * Real.pi + Real.pi / 2)) (sideSet a 1 1) :=
    hcirc fun θ hθ => by
    rcases hθ.2.eq_or_lt with rfl | h
    · right; simp [Real.cos_add, Real.sin_add]
    · left
      rw [one_mul, ← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith⟩
  have hend : ∀ u, ρ u = 0 → zp u = (τ u, w u) ∧ zm u = (τ u, w u) := fun u h => by
    simp [hzp, hzm, h]
  set A₀ : ℝ × ℂ := (τ (-δ), w (-δ))
  set B₀ : ℝ × ℂ := (τ δ, w δ)
  have hlineL : ∀ σ', MapsTo (AffineMap.lineMap (k := ℝ) A₀ (m Real.pi)) (uIcc 0 1)
      (sideSet a (-1) σ') := fun σ' t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    refine (convex_sideSet a (-1) σ').lineMap_mem (.inl ?_) (.inl ?_) ht
    · have := hsign (-δ) ⟨le_rfl, by linarith⟩ (by linarith)
      simp only [A₀]
      nlinarith
    · simp [hdivc, Complex.exp_pi_mul_I, hρ0]
  have hlineR : ∀ σ', MapsTo (AffineMap.lineMap (k := ℝ) (m (2 * Real.pi)) B₀) (uIcc 0 1)
      (sideSet a 1 σ') := fun σ' t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    refine (convex_sideSet a 1 σ').lineMap_mem (.inl ?_) (.inl ?_) ht
    · simp [hdivc, Complex.exp_two_pi_mul_I, hρ0]
    · have := hsign δ ⟨by linarith, le_rfl⟩ hδ.ne'
      simp only [B₀]
      nlinarith
  have hlc : ∀ x y : ℝ × ℂ, ContinuousOn (AffineMap.lineMap (k := ℝ) x y) (uIcc 0 1) :=
    fun x y => AffineMap.lineMap_continuous.continuousOn
  have hgs := fun σ σ' => hg.mono (sideSet_subset a σ σ')
  have e2 : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I :=
    Complex.exp_pi_div_two_mul_I
  have p1 : zp 0 = m (Real.pi / 2) := by
    simp [hzp, hm, hw₀, e2]
    ring
  have p2 : zm 0 = m (Real.pi + Real.pi / 2) := by
    simp [hzm, hm, hw₀, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, e2]
    ring
  have p4 : m (2 * Real.pi + Real.pi / 2) = m (Real.pi / 2) := by
    simp [hm, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have hI1 : Icc (-δ) 0 ⊆ Icc (-δ) δ := Icc_subset_Icc_right hδ.le
  have hI2 : Icc 0 δ ⊆ Icc (-δ) δ := Icc_subset_Icc_left (neg_nonpos.2 hδ.le)
  have u1 : uIcc (-δ) 0 = Icc (-δ) 0 := uIcc_of_le (neg_nonpos.2 hδ.le)
  have u2 : uIcc 0 δ = Icc 0 δ := uIcc_of_le hδ.le
  have L₁ := segValue_mul_of_convex (φ := φ) (η := η) (convex_sideSet a (-1) 1) (hgs _ _)
    (c₂ := m) (a₂ := Real.pi / 2) (b₂ := Real.pi) (hpc.mono (u1.trans_subset hI1))
    (fun u hu => (hl u (u1 ▸ hu)).1) hmcont.continuousOn
    (by rwa [uIcc_of_le (by linarith)]) (hlc _ _) (hlineL 1) p1
    ((hend _ hρl).1.trans (AffineMap.lineMap_apply_zero _ _).symm)
    (AffineMap.lineMap_apply_one _ _).symm
  have L₂ := segValue_mul_of_convex (φ := φ) (η := η) (convex_sideSet a (-1) (-1)) (hgs _ _)
    (c₂ := m) (a₂ := Real.pi + Real.pi / 2) (b₂ := Real.pi) (hmc.mono (u1.trans_subset hI1))
    (fun u hu => (hl u (u1 ▸ hu)).2) hmcont.continuousOn
    (by rwa [uIcc_of_ge (by linarith)]) (hlc _ _) (hlineL (-1)) p2
    ((hend _ hρl).2.trans (AffineMap.lineMap_apply_zero _ _).symm)
    (AffineMap.lineMap_apply_one _ _).symm
  have R₁ := segValue_mul_of_convex (φ := φ) (η := η) (convex_sideSet a 1 1) (hgs _ _)
    (c₁ := m) (a₁ := 2 * Real.pi) (b₁ := 2 * Real.pi + Real.pi / 2) hmcont.continuousOn
    (by rwa [uIcc_of_le (by linarith)]) (hpc.mono (u2.trans_subset hI2))
    (fun u hu => (hr u (u2 ▸ hu)).1) (hlc _ _) (hlineR 1) (p4.trans p1.symm)
    (AffineMap.lineMap_apply_zero _ _).symm
    ((hend _ hρr).1.trans (AffineMap.lineMap_apply_one _ _).symm)
  have R₂ := segValue_mul_of_convex (φ := φ) (η := η) (convex_sideSet a 1 (-1)) (hgs _ _)
    (c₁ := m) (a₁ := 2 * Real.pi) (b₁ := Real.pi + Real.pi / 2) hmcont.continuousOn
    (by rwa [uIcc_of_ge (by linarith)]) (hmc.mono (u2.trans_subset hI2))
    (fun u hu => (hr u (u2 ▸ hu)).2) (hlc _ _) (hlineR (-1)) p2.symm
    (AffineMap.lineMap_apply_zero _ _).symm
    ((hend _ hρr).2.trans (AffineMap.lineMap_apply_one _ _).symm)
  have hne : ∀ θ, (m θ).2 ≠ 0 := fun θ =>
    mul_ne_zero (mul_ne_zero ha (Complex.ofReal_ne_zero.2 hρ0.ne')) (Complex.exp_ne_zero _)
  have hgm : Continuous (T.puncturedMap i ∘ m) := hg.comp_continuous hmcont hne
  have hpn : MapsTo zp (Icc (-δ) δ) {z | z.2 ≠ 0} := fun u hu => (le_total u 0).elim
    (fun h => sideSet_subset _ _ _ (hl u ⟨hu.1, h⟩).1)
    fun h => sideSet_subset _ _ _ (hr u ⟨h, hu.2⟩).1
  have hmn : MapsTo zm (Icc (-δ) δ) {z | z.2 ≠ 0} := fun u hu => (le_total u 0).elim
    (fun h => sideSet_subset _ _ _ (hl u ⟨hu.1, h⟩).2)
    fun h => sideSet_subset _ _ _ (hr u ⟨h, hu.2⟩).2
  have mem0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  rw [← segValue_mul_segValue (φ := φ) (η := η) ordConnected_Icc (hg.comp hpc hpn)
      (left_mem_Icc.2 (by linarith)) mem0 (right_mem_Icc.2 (by linarith)),
    ← segValue_mul_segValue (φ := φ) (η := η) ordConnected_Icc (hg.comp hmc hmn)
      (left_mem_Icc.2 (by linarith)) mem0 (right_mem_Icc.2 (by linarith))]
  have chas := fun x y z : ℝ => segValue_mul_segValue (φ := φ) (η := η) ordConnected_univ
    hgm.continuousOn (mem_univ x) (mem_univ y) (mem_univ z)
  have hper := T.segValue_circle_eq i (φ := φ) (η := η) (τ 0) (a * (ρ 0 : ℂ))
    (mul_ne_zero ha (Complex.ofReal_ne_zero.2 hρ0.ne')) (Real.pi / 2)
  rw [← show T.puncturedMap i ∘ m = _ from rfl, add_comm (Real.pi / 2),
    ← chas _ (Real.pi + Real.pi / 2), ← chas _ Real.pi _, ← chas (Real.pi + Real.pi / 2)
    (2 * Real.pi)] at hper
  rw [segValue_symm _ Real.pi] at L₂
  rw [segValue_symm _ (Real.pi + Real.pi / 2)] at R₂
  rw [← hper]
  have hA := L₁.trans L₂.symm
  have hB := R₁.trans R₂.symm
  rw [eq_mul_inv_iff_mul_eq] at hA
  rw [eq_inv_mul_iff_mul_eq] at hB
  rw [← hA, ← hB]
  ac_rfl

end Knot.Tube

end
