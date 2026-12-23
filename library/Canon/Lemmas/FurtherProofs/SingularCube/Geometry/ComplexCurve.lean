/-
Complex curves in space-time as link cobordisms.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.CobordismEnds

/-!
# Link cobordisms that are complex curves

Let a surface in space times the line have tangent planes that are kept by a continuous field `J` of
complex structures.  Then it is oriented as a complex curve, and if it is a product of links near
the two ends, it is a cobordism between them.

## Main result

* `FurtherProofs.SingularCube.exists_linkCobordism_of_complex`: the cobordism.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

section Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complex structure that keeps the image of a plane has no real eigenvector there. -/
theorem det_ne_zero_of_complex {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) {A : ℝ × ℝ →L[ℝ] E}
    (hA : Function.Injective A) {a b : ℝ × ℝ} (ha : a ≠ 0) (hab : J (A a) = A b) :
    a.1 * b.2 - a.2 * b.1 ≠ 0 := fun h => by
  have h1 : a.1 ^ 2 + a.2 ^ 2 ≠ 0 := fun h' => ha (Prod.ext
    (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg a.1, sq_nonneg a.2]))
    (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg a.1, sq_nonneg a.2])))
  set c := (a.1 * b.1 + a.2 * b.2) / (a.1 ^ 2 + a.2 ^ 2)
  have h2 : b = c • a := by
    refine Prod.ext ?_ ?_
    · change b.1 = c * a.1
      rw [div_mul_eq_mul_div, eq_div_iff h1]
      linear_combination -a.2 * h
    · change b.2 = c * a.2
      rw [div_mul_eq_mul_div, eq_div_iff h1]
      linear_combination a.1 * h
  have h3 : (c * c + 1) • A a = 0 := by
    have h4 := hJ (A a)
    rw [hab, h2, map_smul, map_smul, hab, h2, map_smul, smul_smul] at h4
    rw [add_smul, one_smul, h4, neg_add_cancel]
  have h5 : A a = 0 := (smul_eq_zero.1 h3).resolve_left (by nlinarith [mul_self_nonneg c])
  exact ha (hA (h5.trans (map_zero A).symm))

/-- A form `α` that is not zero on a complex plane gives with `-(α ∘ J)` a pair of forms which is
positive on the pairs `u`, `J u`. -/
theorem wedge_pos_of_complex {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) {A : ℝ × ℝ →L[ℝ] E}
    (hA : Function.Injective A) {α : E →L[ℝ] ℝ} (hα : ∃ e, α (A e) ≠ 0) {a b : ℝ × ℝ} (ha : a ≠ 0)
    (hab : J (A a) = A b) : 0 < Knot.wedge (α, -(α.comp J)) (A a) (A b) := by
  have h1 : Knot.wedge (α, -(α.comp J)) (A a) (A b) = α (A a) ^ 2 + α (A b) ^ 2 := by
    have h2 := hJ (A a)
    rw [hab] at h2
    simp only [Knot.wedge, neg_apply, ContinuousLinearMap.comp_apply, h2, hab, map_neg]
    ring
  rw [h1]
  refine lt_of_le_of_ne (by positivity) fun h => ?_
  have h2 : α (A a) = 0 := by nlinarith [sq_nonneg (α (A a)), sq_nonneg (α (A b))]
  have h3 : α (A b) = 0 := by nlinarith [sq_nonneg (α (A a)), sq_nonneg (α (A b))]
  have h4 := det_ne_zero_of_complex hJ hA ha hab
  obtain ⟨e, he⟩ := hα
  rw [← ContinuousLinearMap.comp_apply, ← Prod.mk.eta (p := a),
    Knot.continuousLinearMap_apply_prodMk] at h2
  rw [← ContinuousLinearMap.comp_apply, ← Prod.mk.eta (p := b),
    Knot.continuousLinearMap_apply_prodMk] at h3
  simp only [smul_eq_mul] at h2 h3
  refine he ?_
  rw [← ContinuousLinearMap.comp_apply, ← Prod.mk.eta (p := e),
    Knot.continuousLinearMap_apply_prodMk]
  have h5 : (α.comp A) (1, 0) = 0 := (mul_eq_zero.1 (show (a.1 * b.2 - a.2 * b.1) *
    (α.comp A) (1, 0) = 0 by linear_combination b.2 * h2 - a.2 * h3)).resolve_left h4
  have h6 : (α.comp A) (0, 1) = 0 := (mul_eq_zero.1 (show (a.1 * b.2 - a.2 * b.1) *
    (α.comp A) (0, 1) = 0 by linear_combination a.1 * h3 - b.1 * h2)).resolve_left h4
  rw [h5, h6, smul_zero, smul_zero, add_zero]

end Plane

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {V : Set (ℝ × ℝ)}
  {ψ : ℝ × ℝ → E}

/-- Near each point of a parametrisation there is a constant pair of forms which is positive on
it. -/
theorem exists_isPositiveChart_const [FiniteDimensional ℝ E] (hV : IsOpen V)
    (hψ : ContDiffOn ℝ ∞ ψ V) (hi : InjOn ψ V)
    (hU : ∀ V' ⊆ V, IsOpen V' → ∃ U, IsOpen U ∧ ψ '' V' = C ∩ U) {q : ℝ × ℝ} (hq : q ∈ V)
    (hd : Function.Injective (fderiv ℝ ψ q)) :
    ∃ (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)), ∃ V' ⊆ V, q ∈ V' ∧
      Knot.IsPositiveChart C (fun _ => ab) V' ψ := by
  obtain ⟨B, hB⟩ := (fderiv ℝ ψ q).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hd)
  let B' : E →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap B
  have hB' : ∀ v, B' (fderiv ℝ ψ q v) = v := fun v => LinearMap.congr_fun hB v
  let ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp B', (ContinuousLinearMap.snd ℝ ℝ ℝ).comp B')
  have h1 : ContinuousOn
      (fun x => Knot.wedge ab (fderiv ℝ ψ x (1, 0)) (fderiv ℝ ψ x (0, 1))) V := by
    have h2 : ContinuousOn (fderiv ℝ ψ) V := hψ.continuousOn_fderiv_of_isOpen hV (by simp)
    unfold Knot.wedge
    fun_prop
  refine ⟨ab, _, inter_subset_left, ⟨hq, ?_⟩, h1.isOpen_inter_preimage hV isOpen_Ioi,
    hψ.mono inter_subset_left, hi.mono inter_subset_left,
    fun V' hV' => hU V' (hV'.trans inter_subset_left), fun x hx => hx.2⟩
  change 0 < Knot.wedge ab (fderiv ℝ ψ q (1, 0)) (fderiv ℝ ψ q (0, 1))
  simp [Knot.wedge, ab, hB']

/-- A pair of forms which is positive on the pairs `u`, `J u` is positive on a parametrisation near
each point. -/
theorem exists_isPositiveChart_of_complex {J : E → E →L[ℝ] E} (hJ : Continuous J)
    (hJ2 : ∀ p v, J p (J p v) = -v) {ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)}
    (h : Knot.IsPositiveChart C (fun _ => ab) V ψ)
    (hψ : ∀ q ∈ V, ∀ a, ∃ b, J (ψ q) (fderiv ℝ ψ q a) = fderiv ℝ ψ q b)
    {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} (hc : ∀ q ∈ V, 0 < Knot.wedge (c (ψ q))
      (fderiv ℝ ψ q (1, 0)) (J (ψ q) (fderiv ℝ ψ q (1, 0)))) {q : ℝ × ℝ} (hq : q ∈ V) :
    ∃ V' φ, Knot.IsPositiveChart C c V' φ ∧ ψ q ∈ φ '' V' := by
  set g : ℝ × ℝ → ℝ := fun x =>
    Knot.wedge ab (fderiv ℝ ψ x (1, 0)) (J (ψ x) (fderiv ℝ ψ x (1, 0)))
  have hg : ContinuousOn g V := by
    have h1 : ContinuousOn (fderiv ℝ ψ) V := h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen
      (by simp)
    have h2 : ContinuousOn (fun x => fderiv ℝ ψ x (1, 0)) V := h1.clm_apply continuousOn_const
    have h3 : ContinuousOn (fun x => J (ψ x) (fderiv ℝ ψ x (1, 0))) V :=
      (hJ.comp_continuousOn h.contDiffOn.continuousOn).clm_apply h2
    exact ((ab.1.continuous.comp_continuousOn h2).mul (ab.2.continuous.comp_continuousOn h3)).sub
      ((ab.1.continuous.comp_continuousOn h3).mul (ab.2.continuous.comp_continuousOn h2))
  have key : ∀ x ∈ V, ∃ s : ℝ, s ≠ 0 ∧ ∀ ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ),
      Knot.wedge ab (fderiv ℝ ψ x (1, 0)) (J (ψ x) (fderiv ℝ ψ x (1, 0))) =
        s * Knot.wedge ab (fderiv ℝ ψ x (1, 0)) (fderiv ℝ ψ x (0, 1)) := fun x hx => by
    obtain ⟨⟨r, s⟩, hb⟩ := hψ x hx (1, 0)
    refine ⟨s, fun h0 => det_ne_zero_of_complex (hJ2 (ψ x)) (h.injective_fderiv hx)
      (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) hb (by simp [h0]), fun ab => ?_⟩
    rw [hb, Knot.continuousLinearMap_apply_prodMk _ r s]
    simp only [Knot.wedge, map_add, map_smul, smul_eq_mul]
    ring
  rcases lt_trichotomy (g q) 0 with h0 | h0 | h0
  · have h1 := h.mono inter_subset_left (hg.isOpen_inter_preimage h.isOpen (isOpen_Iio (a := 0)))
    refine ⟨_, _, h1.comp_swap fun x hx => ?_, q.swap, by simpa using ⟨hq, h0⟩, by simp⟩
    obtain ⟨s, -, hs⟩ := key x hx.1
    have h2 := hc x hx.1
    have h3 : g x < 0 := hx.2
    have h4 := h.wedge_pos hx.1
    rw [hs] at h2
    change Knot.wedge ab _ _ < 0 at h3
    rw [hs] at h3
    have h5 : s < 0 := neg_of_mul_neg_left h3 h4.le
    exact neg_of_mul_pos_right h2 h5.le
  · obtain ⟨s, hs0, hs⟩ := key q hq
    change Knot.wedge ab _ _ = 0 at h0
    rw [hs] at h0
    exact absurd h0 (mul_ne_zero hs0 (h.wedge_pos hq).ne')
  · have h1 := h.mono inter_subset_left (hg.isOpen_inter_preimage h.isOpen (isOpen_Ioi (a := 0)))
    refine ⟨_, _, ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, fun x hx => ?_⟩, q, ⟨hq, h0⟩, rfl⟩
    obtain ⟨s, -, hs⟩ := key x hx.1
    have h2 := hc x hx.1
    have h3 : 0 < g x := hx.2
    have h4 := h.wedge_pos hx.1
    rw [hs] at h2
    change 0 < Knot.wedge ab _ _ at h3
    rw [hs] at h3
    have h5 : 0 < s := (mul_pos_iff_of_pos_right h4).1 h3
    exact (mul_pos_iff_of_pos_left h5).1 h2

end Charts

variable {m m' : ℕ} {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}

/-- **Link cobordisms that are complex curves.**  Let a surface over all times be the cylinder over
the link `L` before a positive time and over the link `M` after a time less than `1`, and let `J` be
a continuous field of complex structures that keeps its tangent planes.  If `J` carries the upward
vector to positive multiples of the velocities of the links, then the surface with the orientation
of a complex curve is a cobordism between the reversed links. -/
theorem exists_linkCobordism_of_complex
    {J : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))}
    (hJ : Continuous J) (hJ2 : ∀ p v, J p (J p v) = -v)
    (hC : ∀ p ∈ C, ∃ (V : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ), IsOpen V ∧
      p ∈ ψ '' V ∧ ContDiffOn ℝ ∞ ψ V ∧ InjOn ψ V ∧
        (∀ V' ⊆ V, IsOpen V' → ∃ U, IsOpen U ∧ ψ '' V' = C ∩ U) ∧
          ∀ q ∈ V, Function.Injective (fderiv ℝ ψ q) ∧
            ∀ a, ∃ b, J (ψ q) (fderiv ℝ ψ q a) = fderiv ℝ ψ q b)
    (hcpt : IsCompact (C ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hL : ∀ t < ε, ∀ x, (x, t) ∈ C ↔ x ∈ L.carrier)
    (hM : ∀ t > 1 - ε, ∀ x, (x, t) ∈ C ↔ x ∈ M.carrier)
    (hdL : ∀ t < ε, ∀ k s, ∃ a > (0 : ℝ), J (L k s, t) (0, 1) = (a • deriv (L k) s, 0))
    (hdM : ∀ t > 1 - ε, ∀ k s, ∃ a > (0 : ℝ), J (M k s, t) (0, 1) = (a • deriv (M k) s, 0)) :
    ∃ S : Knot.LinkCobordism L.reverse M.reverse, S.carrier = C ∧
      ∀ V ψ, Knot.IsPositiveChart C S.coframe V ψ → ∀ q ∈ V, ∃ r s : ℝ, 0 < s ∧
        J (ψ q) (fderiv ℝ ψ q (1, 0)) = fderiv ℝ ψ q (r, s) := by
  have hC' : ∀ p ∈ C, ∃ ab V ψ q, Knot.IsPositiveChart C (fun _ => ab) V ψ ∧ q ∈ V ∧ ψ q = p ∧
      ∀ q ∈ V, ∀ a, ∃ b, J (ψ q) (fderiv ℝ ψ q a) = fderiv ℝ ψ q b := fun p hp => by
    obtain ⟨V, ψ, hV, ⟨q, hq, rfl⟩, hψ, hi, hU, hd⟩ := hC p hp
    obtain ⟨ab, V', hV', hq', h⟩ := exists_isPositiveChart_const hV hψ hi hU hq (hd q hq).1
    exact ⟨ab, V', ψ, q, h, hq', rfl, fun x hx => (hd x (hV' hx)).2⟩
  choose! ab V ψ q h hq hqp hJψ using hC'
  let c : EuclideanSpace ℝ (Fin 3) × ℝ → ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) := fun p => ((ab p).1, -((ab p).1.comp (J p)))
  -- the form is positive on the pairs `u`, `J u` of tangent vectors
  have key : ∀ (Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) x, DifferentiableAt ℝ Φ x →
      (∀ᶠ y in 𝓝 x, Φ y ∈ C) → ∀ v, fderiv ℝ Φ x v ≠ 0 → ∃ b,
        J (Φ x) (fderiv ℝ Φ x v) = fderiv ℝ (ψ (Φ x)) (q (Φ x)) b ∧
          0 < Knot.wedge (c (Φ x)) (fderiv ℝ Φ x v) (J (Φ x) (fderiv ℝ Φ x v)) := by
    intro Φ x hΦ hx v hv
    have hp : Φ x ∈ C := hx.self_of_nhds
    obtain ⟨a, ha⟩ := (h _ hp).fderiv_mem_range_of_eventually_mem hΦ hx (hq _ hp) (hqp _ hp).symm v
    obtain ⟨b, hb⟩ := hJψ _ hp _ (hq _ hp) a
    rw [hqp _ hp] at hb
    change fderiv ℝ (ψ (Φ x)) (q (Φ x)) a = _ at ha
    rw [← ha, hb]
    refine ⟨b, rfl, wedge_pos_of_complex (hJ2 _) ((h _ hp).injective_fderiv (hq _ hp)) ?_ ?_ hb⟩
    · by_contra! h0
      have h1 := (h _ hp).wedge_pos (hq _ hp)
      simp [Knot.wedge, h0] at h1
    · rintro rfl
      exact hv (by rw [← ha, map_zero])
  have hc : ∀ p ∈ C, ∃ V φ, Knot.IsPositiveChart C c V φ ∧ p ∈ φ '' V := fun p hp => by
    have h1 := exists_isPositiveChart_of_complex hJ hJ2 (h p hp) (hJψ p hp) (c := c)
      (fun x hx => ?_) (hq p hp)
    · rwa [hqp p hp] at h1
    · refine (key _ x ((h p hp).differentiableAt hx) ?_ (1, 0) fun h0 => ?_).choose_spec.2
      · filter_upwards [(h p hp).isOpen.mem_nhds hx] with y hy using (h p hp).mapsTo hy
      · simpa using (h p hp).injective_fderiv hx (h0.trans (map_zero _).symm)
  have hend : ∀ {N : ℕ} (Q : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) N)
      (t : ℝ), (∀ᶠ r in 𝓝 t, ∀ x, (x, r) ∈ C ↔ x ∈ Q.carrier) →
      (∀ k s, ∃ a > (0 : ℝ), J (Q k s, t) (0, 1) = (a • deriv (Q k) s, 0)) →
        ∀ k s, 0 < Knot.wedge (c (Q.reverse k s, t)) (deriv (Q.reverse k) s, 0) (0, 1) := by
    intro N Q t ht hd k s
    have h1 : deriv (Q.reverse k) s = -deriv (Q k) (-s) := deriv_comp_neg (Q k) s
    have h2 : Q.reverse k s = Q k (-s) := rfl
    obtain ⟨a, ha, h3⟩ := hd k (-s)
    have h4 := (key (fun x : ℝ × ℝ => (Q k x.1, x.2)) (-s, t)
      ((Q.contDiff_cylinderMap k).differentiable (by simp) _)
      ((continuous_snd.tendsto (-s, t)).eventually ht |>.mono fun x hx =>
        (hx _).2 (mem_iUnion.2 ⟨k, mem_range_self _⟩)) (0, 1)
      (by simp [Q.fderiv_cylinderMap_snd])).choose_spec.2
    rw [Q.fderiv_cylinderMap_snd, h3] at h4
    rw [h1, h2]
    have h5 : Knot.wedge (c (Q k (-s), t)) (0, 1) (a • deriv (Q k) (-s), 0) =
        a * Knot.wedge (c (Q k (-s), t)) (-deriv (Q k) (-s), 0) (0, 1) := by
      have h6 : ((a • deriv (Q k) (-s), 0) : EuclideanSpace ℝ (Fin 3) × ℝ) =
          -(a • (-deriv (Q k) (-s), (0 : ℝ))) := by simp
      rw [h6]
      simp only [Knot.wedge, map_neg, map_smul, smul_eq_mul]
      ring
    rw [h5] at h4
    exact (mul_pos_iff_of_pos_left ha).1 h4
  have hrev : ∀ {N : ℕ} (Q : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) N), Q.reverse.carrier = Q.carrier := fun Q =>
    iUnion_congr fun k => (neg_surjective (G := ℝ)).range_comp (Q k)
  obtain ⟨S, hS, hS'⟩ := exists_linkCobordism_of_coframe (L := L.reverse) (M := M.reverse) hc hcpt
    hε hε2 (fun t ht x => (hrev L).symm ▸ hL t ht x) (fun t ht x => (hrev M).symm ▸ hM t ht x)
    (fun t ht => hend L t ((eventually_lt_nhds ht).mono fun r => hL r) (hdL t ht))
    (fun t ht => hend M t ((eventually_gt_nhds ht).mono fun r => hM r) (hdM t ht))
  refine ⟨S, hS, fun V' φ hφ x hx => ?_⟩
  have h1 := hS' V' φ hφ
  have hp : φ x ∈ C := h1.mapsTo hx
  obtain ⟨b, hb, h2⟩ := key φ x (h1.differentiableAt hx)
    (by filter_upwards [h1.isOpen.mem_nhds hx] with y hy using h1.mapsTo hy) (1, 0)
    fun h0 => by simpa using h1.injective_fderiv hx (h0.trans (map_zero _).symm)
  obtain ⟨⟨r, s⟩, hrs⟩ := h1.fderiv_mem_range_of_eventually_mem
    ((h _ hp).differentiableAt (hq _ hp)) (by
      filter_upwards [(h _ hp).isOpen.mem_nhds (hq _ hp)] with y hy using (h _ hp).mapsTo hy) hx
    (hqp _ hp) b
  change fderiv ℝ φ x (r, s) = _ at hrs
  refine ⟨r, s, ?_, hb.trans hrs.symm⟩
  rw [hb, ← hrs, Knot.continuousLinearMap_apply_prodMk _ r s] at h2
  have h3 : Knot.wedge (c (φ x)) (fderiv ℝ φ x (1, 0))
      (r • fderiv ℝ φ x (1, 0) + s • fderiv ℝ φ x (0, 1)) =
        s * Knot.wedge (c (φ x)) (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1)) := by
    simp only [Knot.wedge, map_add, map_smul, smul_eq_mul]
    ring
  rw [h3] at h2
  exact (mul_pos_iff_of_pos_right (h1.wedge_pos hx)).1 h2

end FurtherProofs.SingularCube
