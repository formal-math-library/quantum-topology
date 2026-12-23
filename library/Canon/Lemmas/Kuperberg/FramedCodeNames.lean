/-
The numbers of a framed Heegaard diagram are determined by the framed diagram.
-/
import Canon.Lemmas.Kuperberg.FramedCodeUnique

/-!
# The numbers of a framed Heegaard diagram

The rotation and twist numbers of a framed Heegaard diagram depend only on the diagram and on the
framing at the points of the Heegaard surface. Two codes differ by the names of the crossings.

## Main result

* `Kuperberg.IsFramedHeegaardCode.exists_nameEquiv`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

/-- The angles of positively proportional plane vectors differ by integers. -/
private theorem exists_sub_eq_int {x y a a' r : ℝ} (hr : 0 < r) (h : IsAngle x y a)
    (h' : IsAngle (r * x) (r * y) a') : ∃ n : ℤ, a' - a = n := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  set c := Real.cos (2 * π * a)
  set s := Real.sin (2 * π * a)
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hx : x = (x * c + y * s) * c := by linear_combination s * h1 - x * hcs
  have hy : y = (x * c + y * s) * s := by linear_combination -c * h1 - y * hcs
  set ρ := x * c + y * s
  have hs : Real.sin (2 * π * a' - 2 * π * a) = 0 := by
    rw [Real.sin_sub]
    refine (mul_eq_zero.1 (?_ : r * ρ * _ = 0)).resolve_left (mul_pos hr h2).ne'
    linear_combination h3 - r * Real.sin (2 * π * a') * hx + r * Real.cos (2 * π * a') * hy
  have hc : 0 < Real.cos (2 * π * a' - 2 * π * a) := by
    rw [Real.cos_sub]
    refine (mul_pos_iff_of_pos_left (mul_pos hr h2)).1 (h4.trans_eq ?_)
    linear_combination r * Real.cos (2 * π * a') * hx + r * Real.sin (2 * π * a') * hy
  have h1 : Real.cos (2 * π * a' - 2 * π * a) = 1 := by
    have := Real.sin_sq_add_cos_sq (2 * π * a' - 2 * π * a)
    rw [hs] at this
    nlinarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
  exact ⟨n, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linear_combination -hn)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The rotation along a circle is determined by the framing along it, and the twist up to one
integer. The function of the surface may be replaced by another one with the same two sides. -/
private theorem rotation_eq {f f' : M → ℝ} {c : Circle → M} {σ σ' θ θ' ψ₀ ψ₀' : ℝ}
    {ϑ ψ ϑ' ψ' : ℝ → ℝ} (hc : IsCircleRotation F f c σ ϑ ψ θ ψ₀)
    (hc' : IsCircleRotation F' f' c σ' ϑ' ψ' θ' ψ₀') (hF : ∀ z, F' (c z) = F (c z))
    (hf : ∀ z, ∃ r : ℝ, 0 < r ∧
      ∀ i, frameGradient F' f' (c z) i = r * frameGradient F f (c z) i) :
    θ' = θ ∧ (∀ τ ∈ Ioo 0 (2 * π), ϑ' τ = ϑ τ) ∧
      ∃ k : ℤ, ψ₀' = ψ₀ + k ∧ ∀ τ ∈ Ioo 0 (2 * π), ψ' τ = ψ τ + k := by
  obtain ⟨-, hϑ, hψ, ha, hϑ0, hϑ1, hψ0, -⟩ := hc
  obtain ⟨-, hϑ', hψ', ha', hϑ0', hϑ1', hψ0', -⟩ := hc'
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hm : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hz : ∀ τ ∈ Ioo 0 (2 * π), (∃ n : ℤ, ϑ' τ - ϑ τ = n) ∧ ∃ n : ℤ, ψ' τ - ψ τ = n := by
    intro τ hτ
    obtain ⟨r, hr, hN⟩ := hf (Circle.exp τ)
    obtain ⟨a1, a2⟩ := ha' τ hτ
    have hv : frameVelocity F' c τ = frameVelocity F c τ := by
      unfold frameVelocity
      rw [hF]
    simp only [hN, hv, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr.le] at a1 a2
    exact ⟨exists_sub_eq_int hr (ha τ hτ).1 (by convert a1 using 1 <;> ring),
      exists_sub_eq_int hr (ha τ hτ).2 a2⟩
  -- the differences are constant, and the rotations start at `0`
  have key {u u' : ℝ → ℝ} {b b' : ℝ} (hu : ContinuousOn u (Ioo 0 (2 * π)))
      (hu' : ContinuousOn u' (Ioo 0 (2 * π))) (hi : ∀ τ ∈ Ioo 0 (2 * π), ∃ n : ℤ, u' τ - u τ = n)
      (h0 : Tendsto u (𝓝[>] 0) (𝓝 b)) (h0' : Tendsto u' (𝓝[>] 0) (𝓝 b')) :
      ∀ τ ∈ Ioo 0 (2 * π), u' τ = u τ + (b' - b) := by
    have hd : ∀ τ ∈ Ioo 0 (2 * π), u' τ - u τ = u' π - u π := fun τ hτ =>
      eq_of_continuousOn_of_forall_exists_intCast (hu'.sub hu) hi hτ hm
    have := tendsto_nhds_unique (h0'.sub h0) (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hπ] with τ hτ using (hd τ hτ).symm))
    intro τ hτ
    linarith [hd τ hτ]
  have hϑe := key hϑ hϑ' (fun τ hτ => (hz τ hτ).1) hϑ0 hϑ0'
  simp only [sub_zero, add_zero] at hϑe
  have hψe := key hψ hψ' (fun τ hτ => (hz τ hτ).2) hψ0 hψ0'
  obtain ⟨k, hk⟩ := (hz π hm).2
  have hk' : ψ₀' - ψ₀ = k := by linarith [hψe π hm]
  refine ⟨tendsto_nhds_unique (hϑ1'.congr' ?_) hϑ1, hϑe, k, by linarith, fun τ hτ => ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hπ] with τ hτ using hϑe τ hτ
  · rw [hψe τ hτ, hk']

variable [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {X Y : Type*} {lower upper : Fin g → ℝ × List X} {n t : X → ℤ}
  {lower' upper' : Fin g → ℝ × List Y} {n' t' : Y → ℤ}

/-- **The numbers are those of the framed diagram.** If two framings agree at the points of the
Heegaard surface, two codes of the diagram for them differ by the names of the crossings: the
circles have the same total rotations, and the crossings the same two integers. So the function of
the surface, the continuous choices of the angles and the charts do not enter the numbers. -/
theorem IsFramedHeegaardCode.exists_nameEquiv
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (h' : IsFramedHeegaardCode o F' H₁ H₂ α β lower' upper' n' t')
    (hF : ∀ p ∈ H₁ ∩ H₂, F' p = F p) :
    ∃ e : X ≃ Y, (∀ i, lower' i = ((lower i).1, (lower i).2.map e)) ∧
      (∀ j, upper' j = ((upper j).1, (upper j).2.map e)) ∧
      ∀ x, n' (e x) = n x ∧ t' (e x) = t x := by
  obtain ⟨-, hd, f, hf, h1, h2, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, hinj, hsurj, hlow, hup⟩, -⟩ := h
  obtain ⟨-, -, f', hf', h1', h2', hreg', ϑl', ψl', ϑu', ψu', ψl₀', ψu₀', hl', hu',
    ⟨ε', i', j', s', u', hx', hinj', hsurj', hlow', hup'⟩, -⟩ := h'
  have hst : ∀ x, s x ∈ Ioo 0 (2 * π) ∧ u x ∈ Ioo 0 (2 * π) := fun x =>
    ⟨(hx x).1.choose_spec.1.1, (hx x).1.choose_spec.2.1⟩
  have hst' : ∀ y, s' y ∈ Ioo 0 (2 * π) ∧ u' y ∈ Ioo 0 (2 * π) := fun y =>
    ⟨(hx' y).1.choose_spec.1.1, (hx' y).1.choose_spec.2.1⟩
  -- both lists of crossings are codes of the diagram
  have hε : Manifold3.IsHeegaardCode o H₁ H₂ α β (fun i => (lower i).2) (fun j => (upper j).2) ε :=
    ⟨hd, i, j, s, u, hst, fun x => (hx x).2.1, hinj, hsurj, hlow, hup⟩
  obtain ⟨e, hle, hue, -⟩ := hε.exists_equiv (ε' := ε') (lower' := fun i => (lower' i).2)
    (upper' := fun j => (upper' j).2)
    ⟨hd, i', j', s', u', hst', fun y => (hx' y).2.1, hinj', hsurj', hlow', hup'⟩
  -- the circles and the angles of the crossings are the same
  have hB := crossing_data_eq (i := fun x => i' (e x)) (j := fun x => j' (e x))
    (s := fun x => s' (e x)) (u := fun x => u' (e x)) hd hst (fun x => (hx x).2.1.eq) hsurj hlow
    (fun j₁ => (hup j₁).2)
    (fun i₁ => by
      have a := (hlow' i₁).1
      rw [hle i₁] at a
      exact (List.pairwise_map (R := fun y y' : Y => s' y < s' y')).1 a)
    (fun x => by
      obtain ⟨⟨p, ⟨a3, a4⟩, ⟨a5, a6⟩⟩, -⟩ := hx' (e x)
      have a1 : e x ∈ (lower' (i' (e x))).2 := ((hlow' _).2 _).2 rfl
      have a2 : e x ∈ (upper' (j' (e x))).2 := ((hup' _).2 _).2 rfl
      rw [hle] at a1
      rw [hue] at a2
      exact ⟨(List.mem_map_of_injective e.injective).1 a1,
        (List.mem_map_of_injective e.injective).1 a2, a3, a5, a4.trans a6.symm⟩)
  -- the two functions have positively proportional differentials on the surface
  have hr : ∀ q ∈ H₁ ∩ H₂, ∃ r : ℝ, 0 < r ∧
      ∀ k, frameGradient F' f' q k = r * frameGradient F f q k := by
    intro q hq
    have hq0 : f q = 0 := by
      rw [h1, h2] at hq
      exact le_antisymm hq.1 hq.2
    have hq0' : f' q = 0 := by
      rw [h1', h2'] at hq
      exact le_antisymm hq.1 hq.2
    have hne {G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {w : M → ℝ}
        (hw : ∃ i, frameGradient G w q i ≠ 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w q ≠ 0 := fun h0 => by
      obtain ⟨k, hk⟩ := hw
      exact hk (by rw [frameGradient, h0]; rfl)
    obtain ⟨r, hr, er⟩ := exists_pos_smul_of_hasMFDerivAt
      (hf.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
      (hf'.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt (h1.symm.trans h1')
      (h2.symm.trans h2') hq0 (hne (hreg q hq0)) (hne (hreg' q hq0'))
    refine ⟨r, hr, fun k => ?_⟩
    unfold frameGradient
    rw [er, hF q hq]
    rfl
  have hL := fun i₁ => rotation_eq (hl i₁).1 (hl' i₁).1
    (fun z => hF _ (hd.lower_subset i₁ (mem_range_self z)))
    fun z => hr _ (hd.lower_subset i₁ (mem_range_self z))
  have hU := fun j₁ => rotation_eq (hu j₁).1 (hu' j₁).1
    (fun z => hF _ (hd.upper_subset j₁ (mem_range_self z)))
    fun z => hr _ (hd.upper_subset j₁ (mem_range_self z))
  refine ⟨e, fun i₁ => Prod.ext (hL i₁).1 (hle i₁), fun j₁ => Prod.ext (hU j₁).1 (hue j₁),
    fun x => ?_⟩
  obtain ⟨-, -, -, hn, -, ht⟩ := hx x
  obtain ⟨-, -, -, hn', -, ht'⟩ := hx' (e x)
  obtain ⟨ei, ej, es, eu⟩ := hB x
  obtain ⟨-, hϑl, k, hk0, hk⟩ := hL (i x)
  obtain ⟨-, hϑu, k', hk0', hk'⟩ := hU (j x)
  have hfl : ∀ (a : ℝ) (m : ℤ), ⌊-(a + m)⌋ = ⌊-a⌋ - m := fun a m => by
    rw [neg_add, ← Int.cast_neg, Int.floor_add_intCast, sub_eq_add_neg]
  rw [ei, ej, es, eu, hϑl _ (hst x).1, hϑu _ (hst x).2, ← hn] at hn'
  rw [ei, ej, es, eu, hk _ (hst x).1, hk0, hk' _ (hst x).2, hk0', hfl, hfl, hfl, hfl] at ht'
  exact ⟨by exact_mod_cast hn', by rw [ht', ht]; ring⟩

end Kuperberg
