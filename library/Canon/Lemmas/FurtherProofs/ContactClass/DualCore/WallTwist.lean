/-
The values on loops of a cocycle changed at the crossings of a wall.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Wall

/-!
# Loops that cross a wall

Let a local cocycle be changed by the values of `a` at the crossings of a wall, where `a` is
carried along near the wall by conjugation.  The change is a local cocycle again, and its values on
loops differ from the old ones by powers of `a`.

## Main results

* `FurtherProofs.ContactClass.DualCore.IsWall.isLocalCocycle`: the changed cocycle.
* `IsWall.holonomy_eq_one`, `IsWall.holonomy_eq`: loops that cross the wall once, and loops that
  meet it only at their ends.
* `IsWall.holonomy_mem`, `IsWall.holonomy_mem_of_twist`: values in a subgroup.
-/

open scoped Real unitInterval
open Set Filter Topology Function IsLocalCocycle

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {X G : Type*} [TopologicalSpace X] [Group G] {φ : X → X → G} {u : X → Circle}
  {A N : Set X} {Λ L : X → ℝ} {a : X → G}

/-! ### Integers that vary continuously -/

/-- Integers whose multiples of the period vary continuously at a point are constant near it. -/
theorem eventually_eq_of_continuousAt {T : Type*} [TopologicalSpace T] {n : T → ℤ} {f : T → ℝ}
    {s : T} (hf : ContinuousAt f s) (hn : ∀ᶠ t in 𝓝 s, n t * (2 * π) = f t) :
    ∀ᶠ t in 𝓝 s, n t = n s := by
  filter_upwards [hn, Metric.continuousAt_iff'.1 hf (2 * π) (by positivity)] with t ht hd
  rw [← ht, ← hn.self_of_nhds, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos,
    mul_lt_iff_lt_one_left Real.two_pi_pos] at hd
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast hd))

/-- Two logarithms of a point of the circle differ by an integer. -/
theorem exists_int_of_exp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y) :
    ∃ n : ℤ, n * (2 * π) = x - y := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  exact ⟨n, by rw [hn]; ring⟩

/-! ### Values carried along -/

/-- The value on a loop from values carried along it. -/
private theorem holonomy_eq_mul_inv (hφ : IsLocalCocycle φ) {x : X} {c : Path x x} {ν : I → G}
    (h : Follows φ c ν) : hφ.holonomy x (Path.Homotopic.Quotient.mk c) = ν 1 * (ν 0)⁻¹ := by
  rw [hφ.holonomy_eq c (fun t => (ν t)⁻¹) fun t => (h t).mono fun s hs => ?_, inv_inv]
  simp only [hs, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- The coset of a subgroup that contains the values on all loops is carried along the space. -/
theorem exists_follows_coset (hφ : IsLocalCocycle φ) {S : Type*} [TopologicalSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S] (i : C(S, X)) {s₀ : S} {H : Subgroup G}
    (hH : ∀ l : Path s₀ s₀,
      hφ.holonomy _ (Path.Homotopic.Quotient.mk (l.map i.continuous)) ∈ H) :
    ∃ κ : S → G ⧸ H, Follows φ i κ ∧ κ s₀ = (1 : G) := by
  let T : ∀ {x y : S}, Path x y → G := fun {x y} c => (hφ.isCoveringMap.monodromy
    (Path.Homotopic.Quotient.mk (c.map i.continuous)) ⟨⟨i x, 1⟩, rfl⟩).1.value
  have hT : ∀ {x y w : S} (c : Path x y) (d : Path y w), T (c.trans d) = T c * T d := by
    intro x y w c d
    show (hφ.isCoveringMap.monodromy _ _).1.value = _
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, hφ.isCoveringMap.monodromy_trans_apply]
    simp only [T]
    generalize hp : hφ.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (c.map i.continuous)) ⟨⟨i x, 1⟩, rfl⟩ = p
    obtain ⟨⟨q, g⟩, hq⟩ := p
    obtain rfl : q = i y := hq
    exact hφ.monodromy_mul_left _ g
  have hTmem : ∀ l : Path s₀ s₀, T l ∈ H := fun l => (inv_mem_iff (H := H)).1 (hH l)
  have hTsymm : ∀ {x y : S} (c : Path x y), T c.symm = (T c)⁻¹ := by
    intro x y c
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hT]
    show (hφ.isCoveringMap.monodromy _ _).1.value = 1
    rw [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      hφ.isCoveringMap.monodromy_refl]
    rfl
  let p : ∀ x, Path s₀ x := fun x => PathConnectedSpace.somePath s₀ x
  refine ⟨fun x => ((T (p x))⁻¹ : G), fun x => ?_, QuotientGroup.eq.2 (by simpa using hTmem _)⟩
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hφ.trans (i x))
  filter_upwards [pathComponentIn_mem_nhds ((hUo.preimage i.continuous).mem_nhds hxU)] with y hy
  obtain ⟨c, hc⟩ := hy
  have hseg : T c = φ (i x) (i y) := by
    have h := hφ.monodromy_mk (c.map i.continuous) (fun t => φ (i x) (i (c t))) fun t =>
      ((i.continuous.comp c.continuous).tendsto t).eventually (hU _ (hc t))
    simp only [c.source, c.target, hφ.self] at h
    exact congrArg Total.value h
  refine QuotientGroup.eq.2 ?_
  have h := hTmem (((p x).trans c).trans (p y).symm)
  rwa [hT, hT, hTsymm, hseg, mul_assoc, ← inv_inv (T (p x))] at h

/-- If a coset is carried along the space to itself, the values on loops lie in the subgroup. -/
theorem holonomy_mem_of_follows (hφ : IsLocalCocycle φ) {S : Type*} [TopologicalSpace S]
    (i : C(S, X)) {s₀ : S} {H : Subgroup G} {κ : S → G ⧸ H} (hκ : Follows φ i κ)
    (h₀ : κ s₀ = (1 : G)) (l : Path s₀ s₀) :
    hφ.holonomy _ (Path.Homotopic.Quotient.mk (l.map i.continuous)) ∈ H := by
  obtain ⟨ν, hν, hν0⟩ := hφ.exists_follows (l.map i.continuous).continuous (1 : G)
  have h : (fun t => (ν t : G ⧸ H)) = κ ∘ l :=
    Follows.eq (φ := φ) (γ := l.map i.continuous)
      (fun t => (hν t).mono fun s hs => congrArg (fun g : G => (g : G ⧸ H)) hs)
      (hκ.comp l.continuous) (s₀ := 0) (by simp [hν0, h₀])
  have h1 := congrFun h 1
  simp only [comp_apply, l.target, h₀] at h1
  rw [holonomy_eq_mul_inv hφ hν, hν0, inv_one, mul_one]
  simpa using QuotientGroup.eq.1 h1.symm

/-- Values that are fixed by `a` over the set `A` are carried along by every cocycle that differs
there by powers of `a` and nowhere else. -/
theorem follows_of_fixed {χ χ' : X → X → G} {Y : Type*} [MulAction G Y] {T : Type*}
    [TopologicalSpace T] {i : T → X} (hi : Continuous i) {κ : T → Y} (hκ : Follows χ i κ)
    (hoff : ∀ x ∉ A, ∀ᶠ y in 𝓝 x, χ' x y = χ x y)
    (hon : ∀ x ∈ A, ∀ᶠ y in 𝓝 x,
      a x = MulAut.conj (χ x y) • a y ∧ ∃ j : ℤ, χ' x y = χ x y * a y ^ j)
    (hA : IsPreconnected (i ⁻¹' A)) {s₀ : T} (hs₀ : i s₀ ∈ A) (hfix : a (i s₀) • κ s₀ = κ s₀) :
    Follows χ' i κ := by
  have hloc : ∀ s, i s ∈ A → ∀ᶠ t in 𝓝 s, a (i t) • κ t = κ t ↔ a (i s) • κ s = κ s := by
    intro s hs
    filter_upwards [hκ s, (hi.tendsto s).eventually (hon _ hs)] with t h1 h2
    rw [h1, h2.1, MulAut.smul_def, MulAut.conj_apply, smul_smul, inv_mul_cancel_right, mul_smul]
    exact (MulAction.injective _).eq_iff.symm
  have : PreconnectedSpace ↥(i ⁻¹' A) := Subtype.preconnectedSpace hA
  have hlc : IsLocallyConstant fun s : ↥(i ⁻¹' A) => a (i s) • κ s = κ s :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
      (continuous_subtype_val.tendsto s).eventually ((hloc s.1 s.2).mono fun t ht => propext ht)
  intro s
  by_cases hs : i s ∈ A
  · have hfs : a (i s) • κ s = κ s :=
      (hlc.apply_eq_of_preconnectedSpace ⟨s₀, hs₀⟩ ⟨s, hs⟩).mp hfix
    filter_upwards [hκ s, (hi.tendsto s).eventually (hon _ hs), hloc s hs] with t h1 h2 h3
    obtain ⟨j, hj⟩ := h2.2
    have h4 : a (i t) ^ j • κ t = κ t :=
      (MulAction.stabilizer G (κ t)).zpow_mem (MulAction.mem_stabilizer_iff.2 (h3.2 hfs)) j
    rw [hj, mul_smul, h4, h1]
  · filter_upwards [hκ s, (hi.tendsto s).eventually (hoff _ hs)] with t h1 h2
    rw [h2, h1]

namespace IsWall

variable (h : IsWall u A N Λ L)
include h

/-- The logarithm off the wall is one on the wall too. -/
theorem exp_off (x : X) : Circle.exp (L x) = u x := by
  by_cases hx : x ∈ A
  · rw [← h.eqOn hx]
    exact h.near.2 x (h.subset hx)
  · exact h.off.2 x hx

/-- The side of the wall as the difference of the logarithms. -/
theorem wallSide_mul {x : X} (hx : x ∈ N) : wallSide Λ L x * (2 * π) = Λ x - L x := by
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq ((h.near.2 x hx).trans (h.exp_off x).symm)
  rw [wallSide, ← hn, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', round_intCast]

/-- The points near a point off the wall lie on its side. -/
theorem eventually_wallSide_eq {x : X} (hx : x ∈ N) (hxA : x ∉ A) :
    ∀ᶠ y in 𝓝 x, wallSide Λ L y = wallSide Λ L x :=
  eventually_eq_of_continuousAt ((h.near.1.continuousAt (h.isOpen.mem_nhds hx)).sub
    (h.off.1.continuousAt (h.isClosed.isOpen_compl.mem_nhds hxA)))
    (eventually_of_mem (h.isOpen.mem_nhds hx) fun _ => h.wallSide_mul)

omit h in
/-- Powers of the values carried along by conjugation. -/
theorem zpow_mul_eq {g b c : G} (hb : b = MulAut.conj g • c) (n : ℤ) : b ^ n * g = g * c ^ n := by
  rw [hb, MulAut.smul_def, MulAut.conj_apply, conj_zpow, inv_mul_cancel_right]

/-- Off the wall the cocycle does not change. -/
theorem eventually_wallTwist_eq (ha : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y)
    {x : X} (hx : x ∉ A) : ∀ᶠ y in 𝓝 x, wallTwist φ N Λ L a x y = φ x y := by
  by_cases hxN : x ∈ N
  · filter_upwards [h.isOpen.mem_nhds hxN, h.eventually_wallSide_eq hxN hx, ha x hxN]
      with y hy hk hc
    rw [wallTwist, if_pos ⟨hxN, hy⟩, hk, zpow_mul_eq hc, mul_inv_cancel_right]
  · exact Eventually.of_forall fun y => if_neg fun h => hxN h.1

/-- On the wall the cocycle changes by a power of `a`. -/
theorem eventually_wallTwist_eq_mul {x : X} (hx : x ∈ A) :
    ∀ᶠ y in 𝓝 x, y ∈ N ∧ wallTwist φ N Λ L a x y = φ x y * (a y ^ wallSide Λ L y)⁻¹ := by
  filter_upwards [h.isOpen.mem_nhds (h.subset hx)] with y hy
  refine ⟨hy, ?_⟩
  rw [wallTwist, if_pos ⟨h.subset hx, hy⟩, wallSide, h.eqOn hx, sub_self, zero_div, round_zero,
    zpow_zero, one_mul]

/-- The changed cocycle. -/
theorem isLocalCocycle (hφ : IsLocalCocycle φ)
    (ha : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y) :
    IsLocalCocycle (wallTwist φ N Λ L a) where
  self x := by
    rw [wallTwist]
    split_ifs <;> simp [hφ.self]
  trans x := by
    by_cases hx : x ∈ N
    · filter_upwards [h.isOpen.mem_nhds hx, hφ.trans x] with y hy ht
      filter_upwards [h.isOpen.mem_nhds hy, ht] with z hz ht'
      rw [wallTwist, wallTwist, wallTwist, if_pos ⟨hx, hz⟩, if_pos ⟨hx, hy⟩, if_pos ⟨hy, hz⟩, ht']
      group
    · filter_upwards [h.isClosed.isOpen_compl.mem_nhds fun h' => hx (h.subset h'), hφ.trans x]
        with y hy ht
      filter_upwards [h.eventually_wallTwist_eq ha hy, ht] with z hz ht'
      rw [hz, wallTwist, wallTwist, if_neg fun h => hx h.1, if_neg fun h => hx h.1, ht']

/-- **Values along a map.**  Values carried along by the cocycle are corrected, near the wall by
powers of `a`, to values carried along by the changed cocycle. -/
theorem follows_mul (ha : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y) {T : Type*}
    [TopologicalSpace T] {γ : T → X} (hγ : Continuous γ) {ν : T → G} (hν : Follows φ γ ν)
    {θ : T → ℝ} (hθ : Continuous θ) {m : T → ℤ} (hm : ∀ t, m t * (2 * π) = θ t - L (γ t))
    {c : T → G} (hon : ∀ s, γ s ∈ A → ∀ᶠ t in 𝓝 s, c t = a (γ t) ^ m t)
    (hoff : ∀ s, γ s ∉ A → ∀ᶠ t in 𝓝 s, c s * φ (γ s) (γ t) = φ (γ s) (γ t) * c t) :
    Follows (wallTwist φ N Λ L a) γ fun t => c t * ν t := by
  intro s
  show ∀ᶠ t in 𝓝 s, c s * ν s = wallTwist φ N Λ L a (γ s) (γ t) * (c t * ν t)
  by_cases hs : γ s ∈ A
  · have hk : ∀ᶠ t in 𝓝 s, m t - wallSide Λ L (γ t) = m s - wallSide Λ L (γ s) :=
      eventually_eq_of_continuousAt (hθ.continuousAt.sub
        ((h.near.1.continuousAt (h.isOpen.mem_nhds (h.subset hs))).comp hγ.continuousAt)) <| by
        filter_upwards [hγ.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds (h.subset hs))]
          with t ht
        push_cast
        rw [sub_mul, hm, h.wallSide_mul ht]
        exact sub_sub_sub_cancel_right _ _ _
    have hks : wallSide Λ L (γ s) = 0 := by
      rw [wallSide, h.eqOn hs, sub_self, zero_div, round_zero]
    filter_upwards [hν s, hon s hs, hk,
      (hγ.tendsto s).eventually (h.eventually_wallTwist_eq_mul (φ := φ) (a := a) hs),
      (hγ.tendsto s).eventually (ha _ (h.subset hs))] with t h1 h2 h3 h4 h5
    rw [h4.2, (hon s hs).self_of_nhds, h2, h1, smul_eq_mul, ← mul_assoc, zpow_mul_eq h5,
      show m s = m t - wallSide Λ L (γ t) by rw [h3, hks, sub_zero], zpow_sub]
    group
  · filter_upwards [hν s, hoff s hs, (hγ.tendsto s).eventually (h.eventually_wallTwist_eq ha hs)]
      with t h1 h2 h3
    rw [h3, h1, smul_eq_mul, ← mul_assoc, h2, mul_assoc]

/-- The number of crossings up to a point of a path, as an integer. -/
theorem exists_crossings {T : Type*} {γ : T → X} {θ : T → ℝ}
    (hθu : ∀ t, Circle.exp (θ t) = u (γ t)) : ∃ m : T → ℤ, ∀ t, m t * (2 * π) = θ t - L (γ t) := by
  choose m hm using fun t => exists_int_of_exp_eq ((hθu t).trans (h.exp_off (γ t)).symm)
  exact ⟨m, hm⟩

/-- A loop that crosses the wall `-1` times and has the value `a` has the changed value one. -/
theorem holonomy_eq_one (hφ : IsLocalCocycle φ)
    (ha : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y) {q : X} (hq : q ∈ A)
    {l : Path q q} {a' : I → G} (ha' : Follows (fun x y => MulAut.conj (φ x y)) l a')
    (haa : ∀ t, l t ∈ A → a' t = a (l t))
    (hl : hφ.holonomy q (Path.Homotopic.Quotient.mk l) = a q) {θ : I → ℝ}
    (hθ : Continuous θ) (hθu : ∀ t, Circle.exp (θ t) = u (l t)) (hdeg : θ 1 - θ 0 = -(2 * π)) :
    (h.isLocalCocycle hφ ha).holonomy q (Path.Homotopic.Quotient.mk l) = 1 := by
  obtain ⟨ν, hν, -⟩ := hφ.exists_follows l.continuous (1 : G)
  obtain ⟨m, hm⟩ := h.exists_crossings hθu
  have hμ := h.follows_mul ha l.continuous hν hθ hm (c := fun t => a' t ^ m t) (fun s hs => ?_)
    fun s hs => ?_
  · rw [holonomy_eq_mul_inv hφ hν] at hl
    have h0 : a' 0 = a q := by rw [haa 0 (by rwa [l.source]), l.source]
    have h1 : a' 1 = a q := by rw [haa 1 (by rwa [l.target]), l.target]
    have hm1 : m 1 + 1 = m 0 := by
      have e : ((m 1 + 1 : ℤ) : ℝ) * (2 * π) = (m 0 : ℝ) * (2 * π) := by
        push_cast
        rw [add_mul, hm, hm, l.source, l.target]
        linarith
      exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' e
    rw [holonomy_eq_mul_inv _ hμ, h0, h1, ← hm1, zpow_add_one, mul_inv_rev, mul_inv_rev, ← hl]
    group
  · filter_upwards [ha' s, (l.continuous.tendsto s).eventually (ha _ (h.subset hs))] with t h1 h2
    rw [← haa s hs, h1] at h2
    rw [show a' t = a (l t) from MulAction.injective _ h2]
  · have hms := eventually_eq_of_continuousAt (hθ.continuousAt.sub
      ((h.off.1.continuousAt (h.isClosed.isOpen_compl.mem_nhds hs)).comp l.continuous.continuousAt))
      (Eventually.of_forall hm)
    filter_upwards [ha' s, hms] with t h1 h2
    rw [h2, zpow_mul_eq h1]

/-- A loop that meets the wall only at its ends. -/
theorem holonomy_eq (hφ : IsLocalCocycle φ)
    (ha : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y) {p : X} (hp : p ∈ A)
    {g : Path p p} (hg : ∀ t, g t ∈ A → t = 0 ∨ t = 1) {θ : I → ℝ} (hθ : Continuous θ)
    (hθu : ∀ t, Circle.exp (θ t) = u (g t)) {w : ℤ} (hw : θ 1 - θ 0 = w * (2 * π)) :
    ∃ k : ℤ, (h.isLocalCocycle hφ ha).holonomy p (Path.Homotopic.Quotient.mk g) =
      a p ^ (k + w) * hφ.holonomy p (Path.Homotopic.Quotient.mk g) * (a p ^ k)⁻¹ := by
  obtain ⟨ν, hν, -⟩ := hφ.exists_follows g.continuous (1 : G)
  obtain ⟨m, hm⟩ := h.exists_crossings hθu
  have hoff : ∀ t, g t ∉ A ↔ t ∈ Ioo (0 : I) 1 := fun t => by
    refine ⟨fun ht => ⟨lt_of_le_of_ne t.2.1 ?_, lt_of_le_of_ne t.2.2 ?_⟩,
      fun ht hA => (hg t hA).elim ht.1.ne' ht.2.ne⟩
    · rintro rfl
      exact ht (by rwa [g.source])
    · rintro rfl
      exact ht (by rwa [g.target])
  -- between the ends the number of crossings is constant
  have hmc : ContinuousOn m (Ioo 0 1) := fun s hs => by
    have hs' := (hoff s).2 hs
    refine ((continuousAt_const (y := m s)).congr ?_).continuousWithinAt
    exact (eventually_eq_of_continuousAt (hθ.continuousAt.sub ((h.off.1.continuousAt
      (h.isClosed.isOpen_compl.mem_nhds hs')).comp g.continuous.continuousAt))
      (Eventually.of_forall hm)).mono fun t ht => ht.symm
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 (zero_lt_one' I)
  have hn : ∀ t ∈ Ioo (0 : I) 1, m t = m t₀ := fun t ht =>
    isPreconnected_Ioo.constant hmc ht ht₀
  have hμ := h.follows_mul ha g.continuous hν (θ := fun t => θ t - m t₀ * (2 * π)) (by fun_prop)
    (m := fun t => m t - m t₀) (fun t => by push_cast; rw [sub_mul, hm]; ring)
    (c := fun t => a (g t) ^ (m t - m t₀)) (fun s _ => Eventually.of_forall fun _ => rfl)
    fun s hs => by
      have hs' := (hoff s).1 hs
      filter_upwards [isOpen_Ioo.mem_nhds hs'] with t ht
      rw [hn s hs', hn t ht, sub_self, zpow_zero, zpow_zero, one_mul, mul_one]
  refine ⟨m 0 - m t₀, ?_⟩
  have hm1 : m 1 = m 0 + w := by
    have e : (m 1 : ℝ) * (2 * π) = ((m 0 + w : ℤ) : ℝ) * (2 * π) := by
      push_cast
      rw [add_mul, hm, hm, g.source, g.target]
      linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' e
  rw [holonomy_eq_mul_inv _ hμ, holonomy_eq_mul_inv hφ hν, g.source, g.target, hm1,
    add_sub_right_comm]
  group

/-- Values in a subgroup that contains the value at the wall stay in it. -/
theorem holonomy_mem (hφ : IsLocalCocycle φ)
    (ha : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y) {S : Type*} [TopologicalSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S] (i : C(S, X))
    (hiA : IsPathConnected (i ⁻¹' A)) {s₀ : S} (hs₀ : i s₀ ∈ A) {H : Subgroup G}
    (haH : a (i s₀) ∈ H)
    (hH : ∀ l : Path s₀ s₀, hφ.holonomy _ (Path.Homotopic.Quotient.mk (l.map i.continuous)) ∈ H)
    (l : Path s₀ s₀) : (h.isLocalCocycle hφ ha).holonomy _
      (Path.Homotopic.Quotient.mk (l.map i.continuous)) ∈ H := by
  obtain ⟨κ, hκ, h₀⟩ := exists_follows_coset hφ i hH
  refine holonomy_mem_of_follows _ i (follows_of_fixed (a := a) i.continuous hκ
    (fun x => h.eventually_wallTwist_eq ha) (fun x hx => ?_) hiA.isConnected.isPreconnected hs₀ ?_)
    h₀ l
  · filter_upwards [ha x (h.subset hx), h.eventually_wallTwist_eq_mul (φ := φ) (a := a) hx]
      with y h1 h2
    exact ⟨h1, -wallSide Λ L y, by rw [h2.2, zpow_neg]⟩
  · rw [h₀]
    exact (QuotientGroup.eq.2 (by simpa using haH)).symm

/-- Changed values in a subgroup that contains the value at the wall come from such values. -/
theorem holonomy_mem_of_twist [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hφ : IsLocalCocycle φ)
    (ha : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y) (hA : IsPreconnected A) {p : X}
    (hp : p ∈ A) {H : Subgroup G} (haH : a p ∈ H)
    (hH : ∀ g : Path p p, (h.isLocalCocycle hφ ha).holonomy p (Path.Homotopic.Quotient.mk g) ∈ H)
    (g : Path p p) : hφ.holonomy p (Path.Homotopic.Quotient.mk g) ∈ H := by
  obtain ⟨κ, hκ, h₀⟩ := exists_follows_coset (h.isLocalCocycle hφ ha) (ContinuousMap.id X)
    (s₀ := p) fun l => hH l
  refine holonomy_mem_of_follows hφ (ContinuousMap.id X) (follows_of_fixed (a := a) continuous_id hκ
    (fun x hx => (h.eventually_wallTwist_eq ha hx).mono fun y hy => hy.symm) (fun x hx => ?_) hA hp
    ?_) h₀ g
  · filter_upwards [ha x (h.subset hx), h.eventually_wallTwist_eq_mul (φ := φ) (a := a) hx]
      with y h1 h2
    refine ⟨?_, wallSide Λ L y, by rw [h2.2, inv_mul_cancel_right]⟩
    rw [h1, h2.2, MulAut.smul_def, MulAut.smul_def, MulAut.conj_apply, MulAut.conj_apply]
    group
  · show a p • κ p = κ p
    rw [h₀]
    exact (QuotientGroup.eq.2 (by simpa using haH)).symm

end IsWall

end FurtherProofs.ContactClass.DualCore

end
