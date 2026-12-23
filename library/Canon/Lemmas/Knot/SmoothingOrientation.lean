/-
The orientation of the smoothing of a crossing in standard position.
-/
import Canon.Lemmas.Knot.Cobordism.CylinderChart
import Canon.Lemmas.Knot.CommonArcs
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Transport
import Canon.Lemmas.Skein.Kauffman.SmoothingBands
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic

/-!
# The orientation of the smoothing of a crossing

Let the link `K` of `ℝ³` be the standard crossing in the standard ball of a chart
`Skein.KauffmanSphere.boxChart q₀ ε η`, its two strands being run through with the speeds `c₁`
(along the first axis) and `c₂` (along the second axis), and let `K'` be a link with the points
of `K` outside the box of the chart and one of the two standard smoothings inside: the
`0`-smoothing if `c₁ c₂ > 0`, the `∞`-smoothing if `c₁ c₂ < 0`.  Then the components of `K'` can
be directed so that `K'` has the direction of `K` at every common point outside the box.

The proof looks at the linear functional `v ↦ c₂ (τ v₀ + v₁)`, where `τ = ±1` is the sign of
`c₁ c₂`.  In the open box of the chart it is positive on the velocities of the two strands of
`K` and it does not vanish on the velocities of the smoothing, and outside the box `K'` runs
along `K`.  So on each component of `K'` the sign that compares its direction with that of `K`
(in the box through the functional, outside the box through `K` itself) is locally constant,
hence constant.

## Main results

* `Knot.Link.exists_reorient_of_functional`: let the points of a link outside a closed set be
  points of a second link.  If a continuous linear functional is positive on the velocities of the
  second link and nonzero on the velocities of the first in an open set containing the closed set,
  then the first link can be directed like the second at all their common points outside the
  closed set.
* `Knot.Link.exists_reorient_of_smoothing`: the smoothing that respects the directions of the
  two strands can be directed like the link outside the box, and off the inner column.
-/

open scoped Manifold ContDiff Topology

open Set Filter Skein Skein.KauffmanSphere

noncomputable section

namespace Knot

namespace Link

section Transport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}

/-- The component `k` of the link `K'` is directed like the link `K` up to the sign `σ` at the
parameter `u`: in the open set `U` the functional `ℓ` has the sign `σ` on its velocity, and at a
common point with `K` outside `B` its velocity is a multiple of the velocity of `K` by a factor
of the sign `σ`. -/
private def DirectedAt (K : Link 𝓘(ℝ, F) F n) (K' : Link 𝓘(ℝ, F) F m) (B U : Set F)
    (ℓ : F →L[ℝ] ℝ) (k : Fin m) (σ u : ℝ) : Prop :=
  (K' k u ∈ U → 0 < σ * ℓ (deriv (K' k) u)) ∧
    ∀ i s, K' k u = K i s → K i s ∉ B →
      ∃ r : ℝ, 0 < r ∧ deriv (K' k) u = (σ * r) • deriv (K i) s

variable {K : Link 𝓘(ℝ, F) F n} {K' : Link 𝓘(ℝ, F) F m} {B U : Set F} {ℓ : F →L[ℝ] ℝ}
  {k : Fin m} {σ u : ℝ}

/-- A component of `K'` tangent to `K` at a point, with the sign `σ`, is directed like `K` up to
the sign `σ` there. -/
private theorem directedAt_of_tangent (hpos : ∀ i s, K i s ∈ U → 0 < ℓ (deriv (K i) s))
    (hσ : σ = 1 ∨ σ = -1) {i : Fin n} {s c : ℝ} (hc : 0 < c) (he : K' k u = K i s)
    (hd : deriv (K' k) u = (σ * c) • deriv (K i) s) : DirectedAt K K' B U ℓ k σ u := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨fun hU => ?_, fun i' s' he' _ => ⟨c, hc, ?_⟩⟩
  · rw [he] at hU
    have h1 := hpos i s hU
    have h2 : σ * ℓ (deriv (K' k) u) = c * ℓ (deriv (K i) s) := by
      rw [hd, map_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc, hσ2, one_mul]
    rw [h2]
    exact mul_pos hc h1
  · rw [hd, K.deriv_eq_of_apply_eq (he.symm.trans he')]

/-- A component of `K'` on whose velocity, at a point of `U`, the functional has the sign `σ` is
directed like `K` up to the sign `σ` there. -/
private theorem directedAt_of_pos (hB : IsClosed B) (hsub : K'.carrier \ B ⊆ K.carrier)
    (hpos : ∀ i s, K i s ∈ U → 0 < ℓ (deriv (K i) s)) (hσ : σ = 1 ∨ σ = -1)
    (hU : K' k u ∈ U) (h : 0 < σ * ℓ (deriv (K' k) u)) : DirectedAt K K' B U ℓ k σ u := by
  refine ⟨fun _ => h, fun i s he hout => ?_⟩
  have hout' : K' k u ∉ B := he ▸ hout
  obtain ⟨i', σ', ρ, hσ', hρ, hrun⟩ :=
    exists_deriv_eq_smul_of_carrier_diff_subset K K' hB hsub hout'
  obtain ⟨s', c, hc, he', hd⟩ := hrun u (by simpa using hρ)
  have hd' : deriv (K' k) u = (σ' * c) • deriv (K i) s := by
    rw [hd, K.deriv_eq_of_apply_eq (he'.symm.trans he)]
  have h1 : 0 < ℓ (deriv (K i) s) := hpos i s (he ▸ hU)
  have h2 : σ * ℓ (deriv (K' k) u) = σ * σ' * (c * ℓ (deriv (K i) s)) := by
    rw [hd', map_smul, smul_eq_mul]
    ring
  rw [h2] at h
  have h3 : 0 < σ * σ' := pos_of_mul_pos_left h (mul_pos hc h1).le
  have h4 : σ' = σ := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · rfl
    · norm_num at h3
    · norm_num at h3
    · rfl
  exact ⟨c, hc, h4 ▸ hd'⟩

/-- At every parameter a component of `K'` is directed like `K` up to a sign. -/
private theorem directedAt_or (hB : IsClosed B) (hBU : B ⊆ U)
    (hsub : K'.carrier \ B ⊆ K.carrier) (hpos : ∀ i s, K i s ∈ U → 0 < ℓ (deriv (K i) s))
    (hne : ∀ k u, K' k u ∈ U → ℓ (deriv (K' k) u) ≠ 0) (k : Fin m) (u : ℝ) :
    DirectedAt K K' B U ℓ k 1 u ∨ DirectedAt K K' B U ℓ k (-1) u := by
  by_cases hU : K' k u ∈ U
  · rcases lt_or_gt_of_ne (hne k u hU) with h | h
    · exact Or.inr (directedAt_of_pos hB hsub hpos (Or.inr rfl) hU (by linarith))
    · exact Or.inl (directedAt_of_pos hB hsub hpos (Or.inl rfl) hU (by linarith))
  · obtain ⟨i, σ, ρ, hσ, hρ, hrun⟩ :=
      exists_deriv_eq_smul_of_carrier_diff_subset K K' hB hsub fun h => hU (hBU h)
    obtain ⟨s, c, hc, he, hd⟩ := hrun u (by simpa using hρ)
    rcases hσ with rfl | rfl
    · exact Or.inl (directedAt_of_tangent hpos (Or.inl rfl) hc he hd)
    · exact Or.inr (directedAt_of_tangent hpos (Or.inr rfl) hc he hd)

/-- A component of `K'` is not directed like `K` up to both signs at one parameter. -/
private theorem not_directedAt_both (hBU : B ⊆ U) (hsub : K'.carrier \ B ⊆ K.carrier)
    (h : DirectedAt K K' B U ℓ k 1 u) (h' : DirectedAt K K' B U ℓ k (-1) u) : False := by
  by_cases hU : K' k u ∈ U
  · have h1 := h.1 hU
    have h2 := h'.1 hU
    linarith
  · have hout : K' k u ∉ B := fun hb => hU (hBU hb)
    obtain ⟨i, s, he⟩ := mem_carrier.1 (hsub ⟨apply_mem_carrier K' k u, hout⟩)
    obtain ⟨r, hr, h1⟩ := h.2 i s he.symm (he ▸ hout)
    obtain ⟨r', hr', h2⟩ := h'.2 i s he.symm (he ▸ hout)
    have h3 : (1 * r - -1 * r') • deriv (K i) s = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact K.deriv_ne_zero i s h4

/-- Being directed like `K` up to the sign `σ` is an open condition on the parameter. -/
private theorem eventually_directedAt (hB : IsClosed B) (hU : IsOpen U) (hBU : B ⊆ U)
    (hsub : K'.carrier \ B ⊆ K.carrier) (hpos : ∀ i s, K i s ∈ U → 0 < ℓ (deriv (K i) s))
    (hσ : σ = 1 ∨ σ = -1) {u₀ : ℝ} (h : DirectedAt K K' B U ℓ k σ u₀) :
    ∀ᶠ u in 𝓝 u₀, DirectedAt K K' B U ℓ k σ u := by
  by_cases hu₀ : K' k u₀ ∈ U
  · have h1 : ∀ᶠ u in 𝓝 u₀, K' k u ∈ U :=
      (K'.contDiff k).continuous.continuousAt.eventually (hU.mem_nhds hu₀)
    have hcont : Continuous fun u => σ * ℓ (deriv (K' k) u) :=
      continuous_const.mul (ℓ.continuous.comp ((K'.contDiff k).continuous_deriv (by simp)))
    have h2 : ∀ᶠ u in 𝓝 u₀, 0 < σ * ℓ (deriv (K' k) u) :=
      hcont.continuousAt.eventually (lt_mem_nhds (h.1 hu₀))
    filter_upwards [h1, h2] with u hu1 hu2
    exact directedAt_of_pos hB hsub hpos hσ hu1 hu2
  · have hout : K' k u₀ ∉ B := fun hb => hu₀ (hBU hb)
    obtain ⟨i, σ', ρ, hσ', hρ, hrun⟩ :=
      exists_deriv_eq_smul_of_carrier_diff_subset K K' hB hsub hout
    obtain ⟨s₀, c₀, hc₀, he₀, hd₀⟩ := hrun u₀ (by simpa using hρ)
    obtain ⟨r, hr, hd⟩ := h.2 i s₀ he₀ (he₀ ▸ hout)
    have h3 : (σ * r - σ' * c₀) • deriv (K i) s₀ = 0 := by
      rw [sub_smul, ← hd, ← hd₀, sub_self]
    have h4 : σ * r - σ' * c₀ = 0 := by
      rcases smul_eq_zero.1 h3 with h5 | h5
      · exact h5
      · exact absurd h5 (K.deriv_ne_zero i s₀)
    have h5 : σ' = σ := by
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
      · rfl
      · exfalso
        linarith
      · exfalso
        linarith
      · rfl
    filter_upwards [Metric.ball_mem_nhds u₀ hρ] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    obtain ⟨s, c, hc, he, hd'⟩ := hrun u hu
    exact directedAt_of_tangent hpos hσ hc he (h5 ▸ hd')

/-- A component of `K'` is directed like `K` up to one sign at all its parameters. -/
private theorem forall_directedAt_or (hB : IsClosed B) (hU : IsOpen U) (hBU : B ⊆ U)
    (hsub : K'.carrier \ B ⊆ K.carrier) (hpos : ∀ i s, K i s ∈ U → 0 < ℓ (deriv (K i) s))
    (hne : ∀ k u, K' k u ∈ U → ℓ (deriv (K' k) u) ≠ 0) (k : Fin m) :
    (∀ u, DirectedAt K K' B U ℓ k 1 u) ∨ ∀ u, DirectedAt K K' B U ℓ k (-1) u := by
  by_contra hcon
  rw [not_or, not_forall, not_forall] at hcon
  obtain ⟨⟨u₁, hu₁⟩, u₂, hu₂⟩ := hcon
  have ho : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsOpen {u : ℝ | DirectedAt K K' B U ℓ k σ u} :=
    fun σ hσ => isOpen_iff_mem_nhds.2 fun u hu =>
      eventually_directedAt hB hU hBU hsub hpos hσ hu
  have hcover : (univ : Set ℝ) ⊆ {u : ℝ | DirectedAt K K' B U ℓ k 1 u} ∪
      {u : ℝ | DirectedAt K K' B U ℓ k (-1) u} := fun u _ =>
    directedAt_or hB hBU hsub hpos hne k u
  obtain ⟨u, -, h1, h2⟩ := isPreconnected_univ _ _ (ho 1 (Or.inl rfl)) (ho (-1) (Or.inr rfl))
    hcover
    ⟨u₂, mem_univ _, (directedAt_or hB hBU hsub hpos hne k u₂).resolve_right hu₂⟩
    ⟨u₁, mem_univ _, (directedAt_or hB hBU hsub hpos hne k u₁).resolve_left hu₁⟩
  exact not_directedAt_both hBU hsub h1 h2

/-- **Directing a link like another link.**  Let the points of the link `K'` outside the closed
set `B` be points of the link `K`, and let `ℓ` be a continuous linear functional which, in an
open set `U` containing `B`, is positive on the velocities of `K` and nonzero on the velocities
of `K'`.  Then some reversal `δ` of components of `K'` gives a link which, at every common point
with `K` outside `B`, has the direction of `K`. -/
theorem exists_reorient_of_functional {K : Link 𝓘(ℝ, F) F n} {K' : Link 𝓘(ℝ, F) F m}
    {B U : Set F} (hB : IsClosed B) (hU : IsOpen U) (hBU : B ⊆ U)
    (hsub : K'.carrier \ B ⊆ K.carrier) (ℓ : F →L[ℝ] ℝ)
    (hpos : ∀ i s, K i s ∈ U → 0 < ℓ (deriv (K i) s))
    (hne : ∀ k u, K' k u ∈ U → ℓ (deriv (K' k) u) ≠ 0) :
    ∃ δ : Fin m → Bool, ∀ k u i s, K'.reorient δ k u = K i s → K i s ∉ B →
      ∃ r : ℝ, 0 < r ∧ deriv (K'.reorient δ k) u = r • deriv (K i) s := by
  have hcomp : ∀ k : Fin m, ∃ b : Bool, ∀ u i s, K' k (flip b u) = K i s → K i s ∉ B →
      ∃ r : ℝ, 0 < r ∧ deriv (fun u => K' k (flip b u)) u = r • deriv (K i) s := by
    intro k
    rcases forall_directedAt_or hB hU hBU hsub hpos hne k with h | h
    · refine ⟨false, fun u i s he hout => ?_⟩
      obtain ⟨r, hr, hd⟩ := (h u).2 i s he hout
      exact ⟨r, hr, by rw [one_mul] at hd; exact hd⟩
    · refine ⟨true, fun u i s he hout => ?_⟩
      obtain ⟨r, hr, hd⟩ := (h (-u)).2 i s he hout
      refine ⟨r, hr, ?_⟩
      have h1 : deriv (fun u => K' k (flip true u)) u = -deriv (K' k) (-u) :=
        deriv_comp_neg (K' k) u
      rw [h1, hd, neg_one_mul, neg_smul, neg_neg]
  choose δ hδ using hcomp
  exact ⟨δ, fun k u i s he hout => hδ k u i s he hout⟩

end Transport

section Smoothing

variable {q₀ : EuclideanSpace ℝ (Fin 3)} {ε η : ℝ}

/-- If `|v| = smoothAbs w` near a point at which the derivative of `w` vanishes, then the
derivative of `v` vanishes there. -/
private theorem eq_zero_of_abs_eq_smoothAbs {v w : ℝ → ℝ} {u₀ v' : ℝ}
    (hv : HasDerivAt v v' u₀) (hw : HasDerivAt w 0 u₀)
    (h : ∀ᶠ u in 𝓝 u₀, |v u| = smoothAbs (w u)) : v' = 0 := by
  have hs : HasDerivAt (fun u => smoothAbs (w u)) (deriv smoothAbs (w u₀) * 0) u₀ :=
    ((contDiff_smoothAbs.differentiable (by simp)) (w u₀)).hasDerivAt.comp u₀ hw
  rw [mul_zero] at hs
  have h1 : HasDerivAt (fun u => v u * v u) (v' * v u₀ + v u₀ * v') u₀ := hv.mul hv
  have h2 : HasDerivAt (fun u => smoothAbs (w u) * smoothAbs (w u))
      (0 * smoothAbs (w u₀) + smoothAbs (w u₀) * 0) u₀ := hs.mul hs
  have h3 : (fun u => smoothAbs (w u) * smoothAbs (w u)) =ᶠ[𝓝 u₀] fun u => v u * v u :=
    h.mono fun u hu => by
      show smoothAbs (w u) * smoothAbs (w u) = v u * v u
      rw [← hu, abs_mul_abs_self]
  have h4 := (h1.congr_of_eventuallyEq h3).unique h2
  have h5 : |v u₀| = smoothAbs (w u₀) := h.self_of_nhds
  have h6 : v u₀ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h5
    linarith [one_le_smoothAbs (w u₀)]
  have h7 : v' * v u₀ = 0 := by linarith
  exact (mul_eq_zero.1 h7).resolve_right h6

/-- The coordinates of the velocity of a curve of `ℝ³` are the derivatives of its
coordinates. -/
private theorem hasDerivAt_coord {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hg : HasDerivAt g g' t) (j : Fin 3) :
    HasDerivAt (fun t => g t j) (g' j) t :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hg

/-- A coordinate of the velocity of a curve `g` of `ℝ³` at `a + c t`, from a formula for that
coordinate of `x ↦ g (a + c x)` near `t`. -/
private theorem mul_deriv_coord {g : ℝ → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g)
    {a c t : ℝ} (j : Fin 3) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' t)
    (h : ∀ᶠ x in 𝓝 t, g (a + c * x) j = f x) : c * deriv g (a + c * t) j = f' := by
  have h1 : HasDerivAt (fun x : ℝ => a + c * x) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add a
  have h2 : HasDerivAt g (deriv g (a + c * t)) (a + c * t) :=
    (hg.differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (fun x => g (a + c * x)) (c • deriv g (a + c * t)) t := h2.scomp t h1
  have h4 : HasDerivAt f ((c • deriv g (a + c * t)) j) t :=
    (hasDerivAt_coord h3 j).congr_of_eventuallyEq (h.mono fun x hx => hx.symm)
  have h5 := h4.unique hf
  simpa using h5

/-- The image of the open cube of half-side `3` under the chart `boxChart q₀ ε η`, in
coordinates. -/
private def openBox (q₀ : EuclideanSpace ℝ (Fin 3)) (ε η : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0 - q₀ 0| < 3 * ε ∧ |q 1 - q₀ 1| < 3 * ε ∧ |q 2 - q₀ 2| < 3 * η}

/-- The distance of a coordinate from the coordinate of `q₀` is continuous. -/
private theorem continuous_abs_coord_sub (q₀ : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q j - q₀ j| :=
  ((EuclideanSpace.proj j).continuous.sub continuous_const).abs

/-- The open box is open. -/
private theorem isOpen_openBox : IsOpen (openBox q₀ ε η) :=
  (isOpen_lt (continuous_abs_coord_sub q₀ 0) continuous_const).and
    ((isOpen_lt (continuous_abs_coord_sub q₀ 1) continuous_const).and
      (isOpen_lt (continuous_abs_coord_sub q₀ 2) continuous_const))

/-- The image of the box of a chart is closed. -/
private theorem isClosed_image_crossBox (hε : 0 < ε) (hη : 0 < η) :
    IsClosed (boxChart q₀ ε η '' crossBox) := by
  have h : boxChart q₀ ε η '' crossBox = {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧
      |q 1 - q₀ 1| ≤ 5 / 2 * ε ∧ |q 2 - q₀ 2| ≤ 5 / 2 * η} :=
    Set.ext fun q => mem_image_crossBox_iff hε hη
  rw [h]
  exact (isClosed_le (continuous_abs_coord_sub q₀ 0) continuous_const).and
    ((isClosed_le (continuous_abs_coord_sub q₀ 1) continuous_const).and
      (isClosed_le (continuous_abs_coord_sub q₀ 2) continuous_const))

/-- The image of the box of a chart lies in the open box. -/
private theorem image_crossBox_subset_openBox (hε : 0 < ε) (hη : 0 < η) :
    boxChart q₀ ε η '' crossBox ⊆ openBox q₀ ε η := by
  intro q hq
  obtain ⟨h0, h1, h2⟩ := (mem_image_crossBox_iff hε hη).1 hq
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A point of the open box is a point of the image of the standard ball. -/
private theorem mem_image_standardBall_of_mem_openBox (hε : 0 < ε) (hη : 0 < η)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ openBox q₀ ε η) :
    q ∈ boxChart q₀ ε η '' standardBall := by
  obtain ⟨h0, h1, h2⟩ := hq
  refine ⟨!₂[(q 0 - q₀ 0) / ε, (q 1 - q₀ 1) / ε, (q 2 - q₀ 2) / η], ?_, ?_⟩
  · intro k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_div, abs_of_pos hε]
      rw [div_le_iff₀ hε]
      exact h0.le
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, abs_div,
        abs_of_pos hε]
      rw [div_le_iff₀ hε]
      exact h1.le
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, abs_div, abs_of_pos hη]
      rw [div_le_iff₀ hη]
      exact h2.le
  · refine ext3 ?_ ?_ ?_
    · simp only [boxChart_apply_zero, Fin.isValue, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [boxChart_apply_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [boxChart_apply_two, Fin.isValue, Matrix.cons_val]
      field_simp
      ring

/-- The first two coordinates of a point of the chart in the open box. -/
private theorem abs_lt_of_boxChart_mem_openBox (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)}
    (h : boxChart q₀ ε η p ∈ openBox q₀ ε η) : |p 0| < 3 ∧ |p 1| < 3 := by
  obtain ⟨h0, h1, -⟩ := h
  simp only [boxChart_apply_zero, boxChart_apply_one, add_sub_cancel_left, abs_mul,
    abs_of_pos hε] at h0 h1
  exact ⟨by nlinarith, by nlinarith⟩

variable {n m : ℕ} {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A point of the link `K` in the open box is the image of a point of the standard crossing. -/
private theorem exists_crossArcs_of_mem_openBox (hε : 0 < ε) (hη : 0 < η)
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ K.carrier) (hU : q ∈ openBox q₀ ε η) :
    ∃ p ∈ crossArcs, |p 0| < 3 ∧ |p 1| < 3 ∧ boxChart q₀ ε η p = q := by
  have h1 : q ∈ K.carrier ∩ boxChart q₀ ε η '' standardBall :=
    ⟨hq, mem_image_standardBall_of_mem_openBox hε hη hU⟩
  rw [hK] at h1
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h1
  obtain ⟨h0, h1⟩ := abs_lt_of_boxChart_mem_openBox hε hU
  exact ⟨p, hp, h0, h1, rfl⟩

/-- A point of the link `K'` in the open box is the image of a point of the smoothing. -/
private theorem exists_arcs_of_mem_openBox (hε : 0 < ε) (hη : 0 < η)
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : C = zeroArcs ∨ C = inftyArcs)
    (hK' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (C ∩ crossBox))
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ K'.carrier) (hU : q ∈ openBox q₀ ε η) :
    ∃ p ∈ C, boxChart q₀ ε η p = q := by
  rw [hK'] at hq
  rcases hq with ⟨hqK, hqB⟩ | ⟨p, ⟨hp, -⟩, rfl⟩
  · obtain ⟨p, hp, -, -, rfl⟩ := exists_crossArcs_of_mem_openBox hε hη hK hqK hU
    have hpB : p ∉ crossBox := fun h => hqB (mem_image_of_mem _ h)
    exact ⟨p, (mem_arcs_iff_mem_crossArcs_of_notMem_crossBox hC hpB).2 hp, rfl⟩
  · exact ⟨p, hp, rfl⟩

/-- On the velocities of the standard crossing in the open box, the functional
`v ↦ c₂ (τ v₀ + v₁)` is positive, where `τ` is the sign of the product of the speeds of the two
strands. -/
private theorem functional_deriv_pos (hε : 0 < ε) (hη : 0 < η) {i₁ i₂ : Fin n}
    {a₁ c₁ a₂ c₂ : ℝ}
    (h₁ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₁ (a₁ + c₁ * t) = boxChart q₀ ε η !₂[t, 0, hill t])
    (h₂ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₂ (a₂ + c₂ * t) = boxChart q₀ ε η !₂[0, t, -hill t])
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    {τ : ℝ} (hc : 0 < τ * (c₁ * c₂)) {i : Fin n} {s : ℝ} (hU : K i s ∈ openBox q₀ ε η) :
    0 < c₂ * (τ * deriv (K i) s 0 + deriv (K i) s 1) := by
  have hc₁ : c₁ ≠ 0 := by
    rintro rfl
    simp at hc
  have hc₂ : c₂ ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨p, hp, hp0, hp1, hpe⟩ :=
    exists_crossArcs_of_mem_openBox hε hη hK (apply_mem_carrier K i s) hU
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ht : p 0 ∈ Ioo (-3 : ℝ) 3 := abs_lt.1 hp0
    have hpt : K i₁ (a₁ + c₁ * p 0) = K i s := by
      rw [h₁ _ (Ioo_subset_Icc_self ht), ← hpe]
      congr 1
      exact ext3 (by simp) (by simp [h1]) (by simp [h2])
    rw [← K.deriv_eq_of_apply_eq hpt]
    have hev : ∀ᶠ t in 𝓝 (p 0), t ∈ Icc (-3 : ℝ) 3 := Icc_mem_nhds ht.1 ht.2
    have e0 : c₁ * deriv (K i₁) (a₁ + c₁ * p 0) 0 = ε * 1 :=
      mul_deriv_coord (K.contDiff i₁) 0 (f := fun t => q₀ 0 + ε * t)
        (((hasDerivAt_id (p 0)).const_mul ε).const_add (q₀ 0))
        (hev.mono fun t ht => by rw [h₁ t ht]; simp)
    have e1 : c₁ * deriv (K i₁) (a₁ + c₁ * p 0) 1 = 0 :=
      mul_deriv_coord (K.contDiff i₁) 1 (f := fun _ => q₀ 1)
        (hasDerivAt_const (p 0) (q₀ 1)) (hev.mono fun t ht => by rw [h₁ t ht]; simp)
    have hD0 : deriv (K i₁) (a₁ + c₁ * p 0) 0 = ε / c₁ := by
      rw [eq_div_iff hc₁]
      linarith
    have hD1 : deriv (K i₁) (a₁ + c₁ * p 0) 1 = 0 := (mul_eq_zero.1 e1).resolve_left hc₁
    have h3 : c₂ * (τ * (ε / c₁) + 0) = τ * (c₁ * c₂) * (ε / c₁ ^ 2) := by
      field_simp
      ring
    rw [hD0, hD1, h3]
    exact mul_pos hc (div_pos hε (by positivity))
  · have ht : p 1 ∈ Ioo (-3 : ℝ) 3 := abs_lt.1 hp1
    have hpt : K i₂ (a₂ + c₂ * p 1) = K i s := by
      rw [h₂ _ (Ioo_subset_Icc_self ht), ← hpe]
      congr 1
      exact ext3 (by simp [h1]) (by simp) (by simp [h2])
    rw [← K.deriv_eq_of_apply_eq hpt]
    have hev : ∀ᶠ t in 𝓝 (p 1), t ∈ Icc (-3 : ℝ) 3 := Icc_mem_nhds ht.1 ht.2
    have e0 : c₂ * deriv (K i₂) (a₂ + c₂ * p 1) 0 = 0 :=
      mul_deriv_coord (K.contDiff i₂) 0 (f := fun _ => q₀ 0)
        (hasDerivAt_const (p 1) (q₀ 0)) (hev.mono fun t ht => by rw [h₂ t ht]; simp)
    have e1 : c₂ * deriv (K i₂) (a₂ + c₂ * p 1) 1 = ε * 1 :=
      mul_deriv_coord (K.contDiff i₂) 1 (f := fun t => q₀ 1 + ε * t)
        (((hasDerivAt_id (p 1)).const_mul ε).const_add (q₀ 1))
        (hev.mono fun t ht => by rw [h₂ t ht]; simp)
    have h3 : c₂ * (τ * deriv (K i₂) (a₂ + c₂ * p 1) 0 + deriv (K i₂) (a₂ + c₂ * p 1) 1) =
        ε := by
      have h4 : c₂ * (τ * deriv (K i₂) (a₂ + c₂ * p 1) 0 + deriv (K i₂) (a₂ + c₂ * p 1) 1) =
          τ * (c₂ * deriv (K i₂) (a₂ + c₂ * p 1) 0) +
            c₂ * deriv (K i₂) (a₂ + c₂ * p 1) 1 := by ring
      rw [h4, e0, e1]
      ring
    rw [h3]
    exact hε

/-- On the velocities of the smoothing in the open box, the functional `v ↦ c₂ (τ v₀ + v₁)` does
not vanish, where the smoothing is the set of the points `p` with `p₂ = 0` and
`|p₁ - τ p₀| = smoothAbs (τ p₀ + p₁)`. -/
private theorem functional_deriv_ne_zero (hε : 0 < ε) (hη : 0 < η)
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : C = zeroArcs ∨ C = inftyArcs)
    (hK' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (C ∩ crossBox))
    {τ c₂ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hc₂ : c₂ ≠ 0)
    (hCτ : ∀ p ∈ C, p 2 = 0 ∧ |p 1 - τ * p 0| = smoothAbs (τ * p 0 + p 1))
    {k : Fin m} {u₀ : ℝ} (hU : K' k u₀ ∈ openBox q₀ ε η) :
    c₂ * (τ * deriv (K' k) u₀ 0 + deriv (K' k) u₀ 1) ≠ 0 := by
  intro h0
  have hD : HasDerivAt (K' k) (deriv (K' k) u₀) u₀ :=
    ((K'.contDiff k).differentiable (by simp) _).hasDerivAt
  have hev : ∀ᶠ u in 𝓝 u₀, ∃ p ∈ C, boxChart q₀ ε η p = K' k u := by
    have h1 : ∀ᶠ u in 𝓝 u₀, K' k u ∈ openBox q₀ ε η :=
      (K'.contDiff k).continuous.continuousAt.eventually (isOpen_openBox.mem_nhds hU)
    exact h1.mono fun u hu =>
      exists_arcs_of_mem_openBox hε hη hK hC hK' (apply_mem_carrier K' k u) hu
  have hx : HasDerivAt (fun u => (K' k u 0 - q₀ 0) / ε) (deriv (K' k) u₀ 0 / ε) u₀ :=
    ((hasDerivAt_coord hD 0).sub_const _).div_const _
  have hy : HasDerivAt (fun u => (K' k u 1 - q₀ 1) / ε) (deriv (K' k) u₀ 1 / ε) u₀ :=
    ((hasDerivAt_coord hD 1).sub_const _).div_const _
  have hw0 : τ * (deriv (K' k) u₀ 0 / ε) + deriv (K' k) u₀ 1 / ε = 0 := by
    have h1 := (mul_eq_zero.1 h0).resolve_left hc₂
    field_simp
    linarith
  have hw : HasDerivAt (fun u => τ * ((K' k u 0 - q₀ 0) / ε) + (K' k u 1 - q₀ 1) / ε) 0 u₀ := by
    have h1 := (hx.const_mul τ).add hy
    rwa [hw0] at h1
  have hv : HasDerivAt (fun u => (K' k u 1 - q₀ 1) / ε - τ * ((K' k u 0 - q₀ 0) / ε))
      (deriv (K' k) u₀ 1 / ε - τ * (deriv (K' k) u₀ 0 / ε)) u₀ := hy.sub (hx.const_mul τ)
  have hevv : ∀ᶠ u in 𝓝 u₀, |(K' k u 1 - q₀ 1) / ε - τ * ((K' k u 0 - q₀ 0) / ε)| =
      smoothAbs (τ * ((K' k u 0 - q₀ 0) / ε) + (K' k u 1 - q₀ 1) / ε) := by
    refine hev.mono fun u hu => ?_
    obtain ⟨p, hp, hpe⟩ := hu
    have e0 : (K' k u 0 - q₀ 0) / ε = p 0 := by
      rw [← hpe, boxChart_apply_zero]
      field_simp
      ring
    have e1 : (K' k u 1 - q₀ 1) / ε = p 1 := by
      rw [← hpe, boxChart_apply_one]
      field_simp
      ring
    rw [e0, e1]
    exact (hCτ p hp).2
  have hv0 := eq_zero_of_abs_eq_smoothAbs hv hw hevv
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  have hD1 : deriv (K' k) u₀ 1 / ε = 0 := by linarith
  have hD0 : deriv (K' k) u₀ 0 / ε = 0 := by
    have h1 : τ * (deriv (K' k) u₀ 0 / ε) = 0 := by linarith
    exact (mul_eq_zero.1 h1).resolve_left hτ0
  have hz : HasDerivAt (fun u => K' k u 2) 0 u₀ :=
    (hasDerivAt_const u₀ (q₀ 2)).congr_of_eventuallyEq (hev.mono fun u hu => by
      obtain ⟨p, hp, hpe⟩ := hu
      show K' k u 2 = q₀ 2
      rw [← hpe, boxChart_apply_two, (hCτ p hp).1, mul_zero, add_zero])
  have hD2 : deriv (K' k) u₀ 2 = 0 := (hasDerivAt_coord hD 2).unique hz
  refine K'.deriv_ne_zero k u₀ (ext3 ?_ ?_ ?_)
  · simpa [hε.ne'] using hD0
  · simpa [hε.ne'] using hD1
  · simpa using hD2

/-- **The smoothing respecting the directions is a directed link.**  Let the link `K` of `ℝ³`
meet the image of the standard ball under the chart `boxChart q₀ ε η` in the image of the
standard crossing, its strand along the first axis being run through with the speed `c₁` and its
strand along the second axis with the speed `c₂`.  Let the link `K'` consist of the points of
`K` outside the image of the box and of the image of `C` inside, where `C` is the `0`-smoothing
if the two speeds have the same sign and the `∞`-smoothing if they have opposite signs.  Then
some reversal `δ` of components of `K'` gives a link which, at every common point with `K`
outside the image of the box or off the column over the inner square, has the direction of
`K`. -/
theorem exists_reorient_of_smoothing {n m : ℕ}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {q₀ : EuclideanSpace ℝ (Fin 3)} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {i₁ i₂ : Fin n} {a₁ c₁ a₂ c₂ : ℝ}
    (h₁ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₁ (a₁ + c₁ * t) = boxChart q₀ ε η !₂[t, 0, hill t])
    (h₂ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₂ (a₂ + c₂ * t) = boxChart q₀ ε η !₂[0, t, -hill t])
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : (C = zeroArcs ∧ 0 < c₁ * c₂) ∨ (C = inftyArcs ∧ c₁ * c₂ < 0))
    (hK' : K'.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (C ∩ crossBox)) :
    ∃ δ : Fin m → Bool, ∀ k u i s, K'.reorient δ k u = K i s →
      K i s ∉ boxChart q₀ ε η '' crossBox ∨ Diagram.vertProj (K i s) ∉ innerSquare q₀ ε →
        ∃ r : ℝ, 0 < r ∧ deriv (K'.reorient δ k) u = r • deriv (K i) s := by
  obtain ⟨τ, hτ, hc, hCτ, hCc⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * (c₁ * c₂) ∧
      (∀ p ∈ C, p 2 = 0 ∧ |p 1 - τ * p 0| = smoothAbs (τ * p 0 + p 1)) ∧
      (C = zeroArcs ∨ C = inftyArcs) := by
    rcases hC with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine ⟨1, Or.inl rfl, by linarith, fun p hp => ?_, Or.inl rfl⟩
      rw [one_mul]
      exact hp
    · refine ⟨-1, Or.inr rfl, by linarith, fun p hp => ⟨hp.1, ?_⟩, Or.inr rfl⟩
      have e1 : p 1 - -1 * p 0 = p 0 + p 1 := by ring
      have e2 : -1 * p 0 + p 1 = p 1 - p 0 := by ring
      rw [e1, e2]
      exact hp.2
  have hc₂ : c₂ ≠ 0 := by
    rintro rfl
    simp at hc
  have hsub : K'.carrier \
      (boxChart q₀ ε η '' crossBox ∩ Diagram.vertProj ⁻¹' innerSquare q₀ ε) ⊆ K.carrier := by
    rintro q ⟨hq, hqB⟩
    rw [hK'] at hq
    rcases hq with hq | ⟨p, hp, rfl⟩
    · exact hq.1
    · have h2 := two_lt_abs_of_vertProj_boxChart_notMem hε fun h =>
        hqB ⟨mem_image_of_mem _ hp.2, h⟩
      have h3 : boxChart q₀ ε η p ∈ K.carrier ∩ boxChart q₀ ε η '' standardBall := by
        rw [hK]
        exact ⟨p, ⟨(mem_smoothing_iff_mem_crossArcs hCc h2).1 hp.1,
          crossBox_subset_standardBall hp.2⟩, rfl⟩
      exact h3.1
  have hℓ : ∀ v : EuclideanSpace ℝ (Fin 3),
      (c₂ • (τ • EuclideanSpace.proj 0 + EuclideanSpace.proj 1) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = c₂ * (τ * v 0 + v 1) := fun v => by
    simp [mul_add]
  obtain ⟨δ, hδ⟩ := exists_reorient_of_functional
    ((isClosed_image_crossBox hε hη).inter
      ((isClosed_innerSquare q₀ ε).preimage Diagram.vertProjL.continuous)) isOpen_openBox
    (inter_subset_left.trans (image_crossBox_subset_openBox hε hη)) hsub
    (c₂ • (τ • EuclideanSpace.proj 0 + EuclideanSpace.proj 1))
    (fun i s hU => by
      rw [hℓ]
      exact functional_deriv_pos hε hη h₁ h₂ hK hc hU)
    fun k u hU => by
      rw [hℓ]
      exact functional_deriv_ne_zero hε hη hK hCc hK' hτ hc₂ hCτ hU
  exact ⟨δ, fun k u i s he hout => hδ k u i s he fun h => hout.elim (· h.1) (· h.2)⟩

end Smoothing

end Link

end Knot
