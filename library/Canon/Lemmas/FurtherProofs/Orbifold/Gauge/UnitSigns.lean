/-
Unit quaternions which are given up to their signs.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Meridian
import Canon.Lemmas.GaugeAnalysis.Marking.SimplyConnected
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.RotationLift

/-!
# Signs of unit quaternions

A frame of a bundle of quaternion algebras consists of unit quaternions which are unique up to their
signs.  If the bundle has a lift to the unit quaternions over a simply connected space, then the
signs can be chosen such that the frame is continuous there.  About a subspace of codimension two
this is so in polar coordinates, and if no choice is continuous off the subspace then the signs
change after a turn.

## Main results

* `FurtherProofs.Orbifold.exists_signs_of_simplyConnected`: locally constant signs over simply
  connected spaces.
* `FurtherProofs.Orbifold.exists_continuousOn_signs`: unit quaternions over such spaces.
* `FurtherProofs.Orbifold.exists_antiperiodic`: **unit quaternions which turn** about a subspace.
-/

open scoped Quaternion
open Set Filter Topology GaugeAnalysis
open GaugeAnalysis.Marking (paritySign paritySign_add)

namespace FurtherProofs.Orbifold

/-- **Signs over simply connected spaces.**  Functions without zeros over open sets, which are equal
up to locally constant signs, become equal if they are multiplied with locally constant signs. -/
theorem exists_signs_of_simplyConnected {C : Type*} [TopologicalSpace C] [SimplyConnectedSpace C]
    [LocallyPathConnectedSpace C] {ι V : Type*} [AddCommGroup V] [Module ℝ V] {A : ι → Set C}
    (hA : ∀ i, IsOpen (A i)) (hA' : ∀ x, ∃ i, x ∈ A i) {f : ι → C → V}
    (hf : ∀ i j, ∀ x ∈ A i ∩ A j, f i x ≠ 0 ∧
      ((∀ᶠ y in 𝓝 x, f j y = f i y) ∨ ∀ᶠ y in 𝓝 x, f j y = -f i y)) :
    ∃ ε : ι → C → ℝ, (∀ i x, ε i x = 1 ∨ ε i x = -1) ∧
      (∀ i, ∀ x ∈ A i, ∀ᶠ y in 𝓝 x, ε i y = ε i x) ∧
        ∀ i j, ∀ x ∈ A i ∩ A j, ε i x • f i x = ε j x • f j x := by
  classical
  have : IsAddTorsionFree V := .of_isTorsionFree ℝ V
  let g (i j : ι) (x : C) : ZMod 2 := if f j x = f i x then 0 else 1
  have h0 {i j : ι} {x : C} (hx : x ∈ A i ∩ A j) : f j x = f i x ∧ g i j x = 0 ∨
      f j x = -f i x ∧ g i j x = 1 := by
    obtain ⟨h1, h2⟩ := hf i j x hx
    refine (h2.imp Eventually.self_of_nhds Eventually.self_of_nhds).imp (fun h => ⟨h, if_pos h⟩)
      fun h => ⟨h, if_neg fun h3 => h1 (self_eq_neg.1 (h3.symm.trans h))⟩
  obtain ⟨Θ, χ, hΘ, hχ, hpot⟩ := exists_pathInvariant_of_cocycle (g := g) hA hA'
    (fun i j => (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      obtain ⟨h1, h2⟩ := hf i j z z.2
      rcases h2 with h2 | h2
      · filter_upwards [continuous_subtype_val.continuousAt (x := z) |>.eventually h2] with y hy
        exact (if_pos hy).trans (if_pos h2.self_of_nhds).symm
      · filter_upwards [continuous_subtype_val.continuousAt (x := z) |>.eventually h2] with y hy
        have h4 := (hf i j y y.2).1
        exact (if_neg fun h3 => h4 (self_eq_neg.1 (h3.symm.trans hy))).trans
          (if_neg fun h3 => h1 (self_eq_neg.1 (h3.symm.trans h2.self_of_nhds))).symm)
    fun i j k x hx => by
      have h1 := (hf i j x hx.1).1
      rcases h0 hx.1 with h2 | h2 <;> rcases h0 ⟨hx.1.2, hx.2⟩ with h3 | h3 <;>
        rcases h0 ⟨hx.1.1, hx.2⟩ with h4 | h4 <;> rw [h2.2, h3.2, h4.2] <;>
        first | rfl | exact (h1 (by simpa [h2.1, h3.1, self_eq_neg, eq_comm] using h4.1)).elim
  obtain ⟨a, ha⟩ := exists_potential_of_simplyConnected hΘ (T := C) continuous_id
  refine ⟨fun i x => paritySign (χ i x - a x), fun i x => ?_, fun i x hx => ?_, fun i j x hx => ?_⟩
  · exact ite_eq_or_eq _ _ _
  · obtain ⟨W, ⟨hW, hWp⟩, hWA⟩ := (path_connected_basis x).mem_iff.1 ((hA i).mem_nhds hx)
    filter_upwards [hW] with y hy
    obtain ⟨γ, hγ⟩ := hWp.joinedIn _ (mem_of_mem_nhds hW) y hy
    have h1 : a y - a x = χ i y - χ i x := (ha _ _ γ).symm.trans (hpot i _ _ γ fun t => hWA (hγ t))
    rw [sub_eq_sub_iff_sub_eq_sub.1 h1.symm]
  · beta_reduce
    rw [hχ i j x hx, add_sub_right_comm, paritySign_add, mul_smul]
    rcases h0 hx.symm with h1 | h1 <;> simp [h1, paritySign]

/-- Unit quaternions are continuous up to the sign if the conjugations by them are continuous. -/
theorem exists_continuousAt_of_conj {M : Type*} [TopologicalSpace M] {r : M → ℍ[ℝ]}
    (hr : ∀ y, ‖r y‖ = 1) {x : M}
    (h : ∀ᶠ y in 𝓝 x, ∀ q, ContinuousAt (fun z => r z * q * (r z)⁻¹) y) :
    ∃ u : M → ℍ[ℝ], ∀ᶠ y in 𝓝 x, ContinuousAt u y ∧ (r y = u y ∨ r y = -u y) := by
  have h0 (y : M) : r y ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let s (y : M) : ℍ[ℝ] := r x - r y * i * (r y)⁻¹ * (r x * i) - r y * j * (r y)⁻¹ * (r x * j) -
    r y * (i * j) * (r y)⁻¹ * (r x * (i * j))
  have hs (y : M) : s y = (4 * ((r y)⁻¹ * r x).re) • r y := by
    have h1 := congrArg (r y * ·)
      (PropertyP.sub_conj_eq_re (i := i) (j := j) rfl rfl ((r y)⁻¹ * r x))
    simp only [mul_sub, Quaternion.mul_coe_eq_smul] at h1
    rw [← h1, mul_inv_cancel_left₀ (h0 y)]
    simp only [s, mul_assoc]
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt s y := h.mono fun y hy =>
    ((continuousAt_const.sub ((hy i).mul continuousAt_const)).sub
      ((hy j).mul continuousAt_const)).sub ((hy (i * j)).mul continuousAt_const)
  have hx : s x ≠ 0 := by
    rw [hs, inv_mul_cancel₀ (h0 x)]
    simpa using h0 x
  refine ⟨fun y => ‖s y‖⁻¹ • s y, ?_⟩
  filter_upwards [hc, hc.self_of_nhds.eventually_ne hx] with y hy hy0
  refine ⟨(hy.norm.inv₀ (norm_ne_zero_iff.2 hy0)).smul hy, ?_⟩
  have h1 : 4 * ((r y)⁻¹ * r x).re ≠ 0 := fun h1 => hy0 (by rw [hs, h1, zero_smul])
  rw [hs, norm_smul, hr, mul_one, smul_smul, Real.norm_eq_abs]
  rcases abs_choice (4 * ((r y)⁻¹ * r x).re) with h2 | h2 <;> rw [h2]
  · exact .inl (by rw [inv_mul_cancel₀ h1, one_smul])
  · exact .inr (by rw [inv_neg, neg_mul, inv_mul_cancel₀ h1, neg_smul, one_smul, neg_neg])

private theorem eq_or_eq_neg_trans {V : Type*} [InvolutiveNeg V] {a b c : V}
    (h : a = c ∨ a = -c) (h' : b = c ∨ b = -c) : a = b ∨ a = -b := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

theorem eventually_eq_or_eq_neg {C : Type*} [TopologicalSpace C] {a b : C → ℍ[ℝ]} {x : C}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h0 : a x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, b y = a y ∨ b y = -a y) :
    (∀ᶠ y in 𝓝 x, b y = a y) ∨ ∀ᶠ y in 𝓝 x, b y = -a y := by
  rcases h.self_of_nhds with h1 | h1
  · refine .inl ((h.and ((hb.add ha).eventually_ne (y := 0) ?_)).mono fun y hy =>
      hy.1.resolve_right fun h2 => hy.2 ((congrArg (· + a y) h2).trans (neg_add_cancel _)))
    rw [Pi.add_apply, h1, ← two_smul ℝ]
    exact smul_ne_zero two_ne_zero h0
  · refine .inr ((h.and ((hb.sub ha).eventually_ne (y := 0) ?_)).mono fun y hy =>
      hy.1.resolve_left fun h2 => hy.2 (sub_eq_zero.2 h2))
    rw [Pi.sub_apply, h1, ← neg_add', ← two_smul ℝ]
    exact neg_ne_zero.2 (smul_ne_zero two_ne_zero h0)

variable {C κ : Type*} [TopologicalSpace C] {O : κ → Set C} {p : κ → C → ℍ[ℝ]} {e : C → ℍ[ℝ]}

/-- **Unit quaternions over simply connected spaces** become continuous with respect to given ones
if their signs are changed. -/
theorem exists_continuousOn_signs [SimplyConnectedSpace C] [LocallyPathConnectedSpace C]
    (hO : ∀ k, IsOpen (O k)) (hO' : ∀ x, ∃ k, x ∈ O k) (hp : ∀ k x, ‖p k x‖ = 1)
    (hpp : ∀ k l, ContinuousOn (fun x => (p k x)⁻¹ * p l x) (O k ∩ O l)) (he : ∀ x, ‖e x‖ = 1)
    (hpe : ∀ k, ∀ x ∈ O k, ∀ q, ContinuousAt
      (fun z => (p k z)⁻¹ * e z * q * ((p k z)⁻¹ * e z)⁻¹) x) :
    ∃ s : C → ℍ[ℝ], (∀ x, s x = e x ∨ s x = -e x) ∧
      ∀ k, ContinuousOn (fun x => (p k x)⁻¹ * s x) (O k) := by
  have hp0 (k : κ) (x : C) : p k x ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have he0 (x : C) : e x ≠ 0 := norm_ne_zero_iff.1 (by simp [he])
  have h1 (x : C) : ∃ (k : κ) (u : C → ℍ[ℝ]) (A : Set C), IsOpen A ∧ x ∈ A ∧ A ⊆ O k ∧
      ∀ y ∈ A, ContinuousAt u y ∧ (e y = p k y * u y ∨ e y = -(p k y * u y)) := by
    obtain ⟨k, hk⟩ := hO' x
    obtain ⟨u, hu⟩ := exists_continuousAt_of_conj (r := fun z => (p k z)⁻¹ * e z)
      (fun y => by simp [hp, he]) (((hO k).eventually_mem hk).mono fun y hy q => hpe k y hy q)
    obtain ⟨A, hA, hAo, hxA⟩ := eventually_nhds_iff.1 (((hO k).eventually_mem hk).and hu)
    refine ⟨k, u, A, hAo, hxA, fun y hy => (hA y hy).1, fun y hy => ⟨(hA y hy).2.1, ?_⟩⟩
    simpa [inv_mul_eq_iff_eq_mul₀ (hp0 k y)] using (hA y hy).2.2
  choose k u A hA hxA hAO hu using h1
  let f (i y : C) : ℍ[ℝ] := p (k i) y * u i y
  have hf {i y : C} (hy : y ∈ A i) : f i y = e y ∨ f i y = -e y :=
    (hu i y hy).2.imp Eq.symm fun h => (neg_eq_iff_eq_neg.2 h).symm
  have hf0 {i y : C} (hy : y ∈ A i) : f i y ≠ 0 := fun h =>
    he0 y (by simpa [h, eq_comm] using hf hy)
  have hfc {i : C} {l : κ} {y : C} (hy : y ∈ A i ∩ O l) :
      ContinuousAt (fun y => (p l y)⁻¹ * f i y) y := by
    exact (((hpp l (k i)).continuousAt (((hO l).inter (hO (k i))).mem_nhds
      ⟨hy.2, hAO i hy.1⟩)).mul (hu i y hy.1).1).congr (.of_forall fun y => mul_assoc _ _ _)
  obtain ⟨ε, hε, hεc, hεf⟩ := exists_signs_of_simplyConnected hA (fun x => ⟨x, hxA x⟩) (f := f)
      fun i j x hx => by
    have h1 := hfc ⟨hx.1, hAO i hx.1⟩
    have h2 := hfc ⟨hx.2, hAO i hx.1⟩
    have h3 : ∀ᶠ y in 𝓝 x, f j y = f i y ∨ f j y = -f i y := by
      filter_upwards [((hA i).inter (hA j)).mem_nhds hx] with y hy
      exact eq_or_eq_neg_trans (hf hy.2) (hf hy.1)
    refine ⟨hf0 hx.1, ?_⟩
    have h4 (y : C) : (p (k i) y)⁻¹ ≠ 0 := inv_ne_zero (hp0 _ y)
    rcases eventually_eq_or_eq_neg h1 h2 (mul_ne_zero (h4 x) (hf0 hx.1))
      (h3.mono fun y hy => by rcases hy with h | h <;> simp [h]) with h | h
    · exact .inl (h.mono fun y hy => mul_left_cancel₀ (h4 y) hy)
    · exact .inr (h.mono fun y hy => mul_left_cancel₀ (h4 y) (by rw [hy, mul_neg]))
  refine ⟨fun x => ε x x • f x x, fun x => ?_, fun l x hx => ?_⟩
  · rcases hε x x with h | h <;> rcases hf (hxA x) with h' | h' <;> simp [h, h']
  · have h1 := hfc ⟨hxA x, hx⟩
    refine ((h1.const_smul (ε x x)).congr ?_).continuousWithinAt
    filter_upwards [hεc x x (hxA x), (hA x).mem_nhds (hxA x)] with y hy hyA
    rw [← hy, hεf y x y ⟨hxA y, hyA⟩, mul_smul_comm]
    rfl

/-! ### Polar coordinates -/

section Polar

open Complex

variable {E M : Type*} [NormedAddCommGroup E] [TopologicalSpace M] {b : ℂ × E → M}
  (hb : IsOpenEmbedding b)
include hb

private theorem continuous_polar : Continuous fun z : ℂ × E => b (exp z.1, z.2) :=
  hb.continuous.comp ((continuous_exp.comp continuous_fst).prodMk continuous_snd)

/-- Functions which are continuous in polar coordinates. -/
theorem continuousAt_polar {V : Type*} [TopologicalSpace V] {f : M → V} {z : ℂ × E}
    (hf : ContinuousAt (fun z : ℂ × E => f (b (exp z.1, z.2))) z) :
    ContinuousAt f (b (exp z.1, z.2)) :=
  (tendsto_map'_iff.2 hf).mono_left
    ((hb.isOpenMap.comp (isOpenMap_exp.prodMap IsOpenMap.id)).nhds_le z)

/-- Periodic functions of polar coordinates. -/
theorem factorsThrough_polar {α : Type*} {f : ℂ × E → α}
    (hf : ∀ z, f (z.1 + 2 * Real.pi * I, z.2) = f z) :
    Function.FactorsThrough f fun z : ℂ × E => b (exp z.1, z.2) := fun z z' h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hb.injective h)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h3 : Function.Periodic (fun w => f (w, z'.2)) (2 * Real.pi * I) := fun w => hf (w, z'.2)
  rw [← Prod.mk.eta (p := z), hn, h2]
  exact h3.int_mul n z'.1

variable [NormedSpace ℝ E] {κ : Type*} {O : κ → Set M} {p : κ → M → ℍ[ℝ]} {e : M → ℍ[ℝ]}

/-- **Unit quaternions which turn** about a subspace of codimension two.  Off the subspace the unit
quaternions `e` are continuous up to signs with respect to the given ones, but no choice of the
signs is continuous.  In polar coordinates there is one, and it changes the sign after a turn. -/
theorem exists_antiperiodic (hO : ∀ k, IsOpen (O k)) (hbO : ∀ z, (∃ k, b z ∈ O k) ↔ z.1 ≠ 0)
    (hp : ∀ k x, ‖p k x‖ = 1) (hpp : ∀ k l, ContinuousOn (fun x => (p k x)⁻¹ * p l x) (O k ∩ O l))
    (he : ∀ x, ‖e x‖ = 1) (hpe : ∀ k, ∀ x ∈ O k ∩ range b, ∀ q, ContinuousAt
      (fun z => (p k z)⁻¹ * e z * q * ((p k z)⁻¹ * e z)⁻¹) x)
    (hodd : ∀ s : M → ℍ[ℝ], (∀ x, s x = e x ∨ s x = -e x) →
      ∃ k, ¬ContinuousOn (fun x => (p k x)⁻¹ * s x) (O k ∩ range b)) :
    ∃ s : ℂ × E → ℍ[ℝ], (∀ z, s z = e (b (exp z.1, z.2)) ∨ s z = -e (b (exp z.1, z.2))) ∧
      (∀ k z, b (exp z.1, z.2) ∈ O k →
        ContinuousAt (fun z => (p k (b (exp z.1, z.2)))⁻¹ * s z) z) ∧
      ∀ z, s (z.1 + 2 * Real.pi * I, z.2) = -s z := by
  have hc := continuous_polar hb
  obtain ⟨s, hs, hsc⟩ := exists_continuousOn_signs (C := ℂ × E)
    (O := fun k => (fun z : ℂ × E => b (exp z.1, z.2)) ⁻¹' O k)
    (p := fun k z => p k (b (exp z.1, z.2))) (e := fun z => e (b (exp z.1, z.2)))
    (fun k => (hO k).preimage hc) (fun z => (hbO _).2 (exp_ne_zero _)) (fun k z => hp k _)
    (fun k l => (hpp k l).comp hc.continuousOn fun z hz => hz) (fun z => he _)
    fun k z hz q => (hpe k _ ⟨hz, mem_range_self _⟩ q).comp
      (f := fun z : ℂ × E => b (exp z.1, z.2)) hc.continuousAt
  let τ (z : ℂ × E) : ℂ × E := (z.1 + 2 * Real.pi * I, z.2)
  have hτ : Continuous τ := (continuous_fst.add continuous_const).prodMk continuous_snd
  have hτc (z : ℂ × E) : b (exp (τ z).1, (τ z).2) = b (exp z.1, z.2) := by
    simp only [τ, exp_periodic z.1]
  have hsc' {k : κ} {z : ℂ × E} (hz : b (exp z.1, z.2) ∈ O k) :
      ContinuousAt (fun z => (p k (b (exp z.1, z.2)))⁻¹ * s z) z :=
    (hsc k).continuousAt (((hO k).preimage hc).mem_nhds hz)
  have hs0 (z : ℂ × E) : s z ≠ 0 := by
    have h0 := norm_ne_zero_iff.1 ((he (b (exp z.1, z.2))).trans_ne one_ne_zero)
    rcases hs z with h | h <;> simp [h, h0]
  have hsτ (z : ℂ × E) : s (τ z) = s z ∨ s (τ z) = -s z :=
    eq_or_eq_neg_trans (hτc z ▸ hs (τ z)) (hs z)
  have h1 (z : ℂ × E) : (∀ᶠ w in 𝓝 z, s (τ w) = s w) ∨ ∀ᶠ w in 𝓝 z, s (τ w) = -s w := by
    obtain ⟨k, hk⟩ := (hbO (exp z.1, z.2)).2 (exp_ne_zero _)
    have h2 (x : M) : (p k x)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.1 (by simp [hp]))
    have h3 := (hsc' ((hτc z).symm ▸ hk : b (exp (τ z).1, (τ z).2) ∈ O k)).comp hτ.continuousAt
    simp only [Function.comp_def, hτc] at h3
    rcases eventually_eq_or_eq_neg (hsc' hk) h3 (mul_ne_zero (h2 _) (hs0 z))
      (.of_forall fun w => (hsτ w).imp (congrArg _) fun h => by rw [h, mul_neg]) with h | h
    · exact .inl (h.mono fun w hw => mul_left_cancel₀ (h2 _) hw)
    · exact .inr (h.mono fun w hw => mul_left_cancel₀ (h2 _) (by rw [hw, mul_neg]))
  have hne {z : ℂ × E} (h : s (τ z) = -s z) : s (τ z) ≠ s z := fun h' => hs0 z (by
    have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ ℍ[ℝ]
    exact self_eq_neg.1 (h'.symm.trans h))
  have h2 : IsClopen {z | s (τ z) = s z} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun z hz => ?_),
      isOpen_iff_eventually.2 fun z hz => ?_⟩
    · exact ((h1 z).resolve_left fun h => hz h.self_of_nhds).mono fun w => hne
    · exact (h1 z).resolve_right fun h => hne h.self_of_nhds hz
  refine ⟨s, hs, fun k z => hsc', ?_⟩
  rcases isClopen_iff.1 h2 with h3 | h3
  · exact fun z => (hsτ z).resolve_left fun h4 => h3.le h4
  · have h4 := factorsThrough_polar hb fun z => (h3.ge (mem_univ z) : s (τ z) = s z)
    obtain ⟨k, hk⟩ := hodd (Function.extend (fun z : ℂ × E => b (exp z.1, z.2)) s e) fun x => by
      by_cases hx : ∃ z : ℂ × E, b (exp z.1, z.2) = x
      · obtain ⟨z, rfl⟩ := hx
        rw [h4.extend_apply e z]
        exact hs z
      · exact .inl (Function.extend_apply' _ _ _ hx)
    refine (hk ?_).elim
    rintro _ ⟨hx, w, rfl⟩
    have hw : b (exp (log w.1), w.2) = b w := by rw [exp_log ((hbO w).1 ⟨k, hx⟩)]
    rw [← hw] at hx ⊢
    refine (continuousAt_polar hb (z := (log w.1, w.2)) ?_).continuousWithinAt
    exact (hsc' hx).congr (.of_forall fun z => congrArg (_ * ·) (h4.extend_apply e z).symm)

end Polar

end FurtherProofs.Orbifold
