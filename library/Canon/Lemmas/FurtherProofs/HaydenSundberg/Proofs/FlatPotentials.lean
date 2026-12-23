/-
Potentials off a cobordism whose changes happen at one height extend upwards in time.
-/
import Canon.Bridge.Proofs.Knot.Movie.FlatGraph
import Canon.Knot.Cobordism
import Canon.Knot.Complement
import Canon.Lemmas.FurtherProofs.HaydenSundberg.CosetPotential

/-!
# Potentials off cobordisms with flat changes

Let a cobordism change only over a part of the plane, where it lies at one height.  Then every point
off it but those of a wall at that height moves freely down to the time zero, so a potential at the
times up to zero extends to all points but the wall.  Across the wall it extends near every point
that can be moved inside the wall to a place which has been free so far.

## Main definitions

* `FurtherProofs.HaydenSundberg.Extends C I K`: potentials off the set `C` extend from the times
  in `I` to those in `K`.
* `FurtherProofs.HaydenSundberg.ExtendsUp`: they extend from the lower end of a cobordism.

## Main results

* `VanKampen.IsPotentialMod.exists_extension_of_locally`: extension by local potentials.
* `FurtherProofs.HaydenSundberg.extendsUp_of_flat`.
-/

open Set Filter Topology Function Knot Canon
open scoped Manifold

noncomputable section

namespace VanKampen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [Group H]
  {Φ : ∀ a b : E, Path a b → H} {N : Subgroup H} {U V : Set E} {φ : E → H}

/-- Near the point `x` of `U` there is a potential that agrees with the function `φ` on `V`. -/
def HasLocalPotential (Φ : ∀ a b : E, Path a b → H) (N : Subgroup H) (U V : Set E) (φ : E → H)
    (x : E) : Prop :=
  ∃ O κ, IsOpen O ∧ x ∈ O ∧ Convex ℝ O ∧ O ⊆ U ∧ IsPotentialMod Φ N O κ ∧
    ∀ y ∈ O ∩ V, κ y * (φ y)⁻¹ ∈ N

/-- Two elements in the coset of a third one are in one coset. -/
theorem mul_inv_mem_of_mem {a b c : H} (h : a * b⁻¹ ∈ N) (h' : c * b⁻¹ ∈ N) : a * c⁻¹ ∈ N := by
  have h1 := N.mul_mem h (N.inv_mem h')
  rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h1

/-- Two potentials inside a convex set that agree at one point agree at every point. -/
theorem IsPotentialMod.agree_of_convex {C : Set E} {φ ψ : E → H} (h : IsPotentialMod Φ N C φ)
    (h' : IsPotentialMod Φ N C ψ) (hC : Convex ℝ C) {a b : E} (ha : a ∈ C) (hb : b ∈ C)
    (hab : ψ b * (φ b)⁻¹ ∈ N) : ψ a * (φ a)⁻¹ ∈ N :=
  h.agree h' (.of_segment_subset (hC.segment_subset ha hb)) hab

/-- **Extension by local potentials.**  A function on a dense part of a set extends to a potential
when near every point of the set there is a potential that agrees with it. -/
theorem exists_extension_of_locally (hΦ : IsCocycleOn U Φ)
    (hV : ∀ x ∈ U, ∀ O, IsOpen O → x ∈ O → (O ∩ V).Nonempty)
    (hloc : ∀ x ∈ U, HasLocalPotential Φ N U V φ x) :
    ∃ ψ, IsPotentialMod Φ N U ψ ∧ ∀ x ∈ U ∩ V, ψ x * (φ x)⁻¹ ∈ N := by
  choose! O κ hO hxO hconv hOU hκ hφ using hloc
  refine ⟨fun x => κ x x, .of_locally hΦ fun x hx => ⟨O x, (hO x hx).mem_nhds (hxO x hx),
    ((hκ x hx).mono inter_subset_left).congr fun y hy => ?_⟩,
    fun x hx => hφ x hx.1 x ⟨hxO x hx.1, hx.2⟩⟩
  obtain ⟨w, ⟨hwy, hwx⟩, hwV⟩ := hV y hy.2 (O y ∩ O x) ((hO y hy.2).inter (hO x hx))
    ⟨hxO y hy.2, hy.1⟩
  exact ((hκ x hx).mono inter_subset_right).agree_of_convex ((hκ y hy.2).mono inter_subset_left)
    ((hconv y hy.2).inter (hconv x hx)) ⟨hxO y hy.2, hy.1⟩ ⟨hwy, hwx⟩
    (mul_inv_mem_of_mem (hφ y hy.2 w ⟨hwy, hwV⟩) (hφ x hx w ⟨hwx, hwV⟩))

end VanKampen

open VanKampen

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Potentials off the set `C` of space and time **extend** from the times in `I` to those in `K`:
a potential at the times in `I` agrees there, modulo the subgroup, with one at the times in `K`. -/
def Extends (C : Set (E3 × ℝ)) (I K : Set ℝ) : Prop :=
  ∀ ⦃H : Type⦄ [Group H] ⦃Φ : ∀ a b : E3 × ℝ, Path a b → H⦄ ⦃N : Subgroup H⦄ ⦃φ : E3 × ℝ → H⦄,
    IsCocycleOn Cᶜ Φ → IsPotentialMod Φ N (Cᶜ ∩ Prod.snd ⁻¹' I) φ →
      ∃ ψ, IsPotentialMod Φ N (Cᶜ ∩ Prod.snd ⁻¹' K) ψ ∧
        ∀ p ∈ Cᶜ ∩ Prod.snd ⁻¹' I, ψ p * (φ p)⁻¹ ∈ N

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Knot.Link 𝓘(ℝ, E3) E3 n₁}

/-- Potentials off the cobordism extend upwards, from the times up to zero to all times. -/
def ExtendsUp (E : Knot.LinkCobordism L₀ L₁) : Prop := Extends E.carrier (Iic 0) univ

/-- Up to the time zero a cobordism is the first link. -/
theorem mem_carrier_iff_of_le_zero (E : Knot.LinkCobordism L₀ L₁) {t : ℝ} (ht : t ≤ 0) {x : E3} :
    (x, t) ∈ E.carrier ↔ x ∈ L₀.carrier := by
  obtain ⟨ε, hε, h⟩ := E.bottom'
  exact (h t (by linarith)).1 x

/-- From the time one on a cobordism is the last link. -/
theorem mem_carrier_iff_of_one_le (E : Knot.LinkCobordism L₀ L₁) {t : ℝ} (ht : 1 ≤ t) {x : E3} :
    (x, t) ∈ E.carrier ↔ x ∈ L₁.carrier := by
  obtain ⟨ε, hε, h⟩ := E.top'
  exact (h t (by linarith)).1 x

/-- A cobordism is closed. -/
theorem isClosed_carrier (E : Knot.LinkCobordism L₀ L₁) : IsClosed E.carrier := by
  have e : E.carrier = (E.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) ∪ L₀.carrier ×ˢ Iic 0 ∪
      L₁.carrier ×ˢ Ici 1 := by
    ext ⟨x, t⟩
    constructor
    · intro h
      rcases le_total t 0 with h0 | h0
      · exact .inl (.inr ⟨(mem_carrier_iff_of_le_zero E h0).1 h, h0⟩)
      rcases le_total t 1 with h1 | h1
      exacts [.inl (.inl ⟨h, h0, h1⟩), .inr ⟨(mem_carrier_iff_of_one_le E h1).1 h, h1⟩]
    · rintro ((h | h) | h)
      exacts [h.1, (mem_carrier_iff_of_le_zero E h.2).2 h.1,
        (mem_carrier_iff_of_one_le E h.2).2 h.1]
  rw [e]
  exact (E.isCompact'.isClosed.union (L₀.isClosed_carrier.prod isClosed_Iic)).union
    (L₁.isClosed_carrier.prod isClosed_Ici)

/-- A point moved vertically. -/
def lift (x : E3 × ℝ) (δ : ℝ) : E3 × ℝ := (x.1 + δ • EuclideanSpace.single 2 1, x.2)

/-- The height of a point moved vertically. -/
theorem lift_height (x : E3 × ℝ) (δ : ℝ) : (lift x δ).1 2 = x.1 2 + δ := by
  simp [lift]

/-- Inside an open set a point can be moved a little upwards and downwards. -/
theorem exists_lift_mem {O : Set (E3 × ℝ)} (hO : IsOpen O) {x : E3 × ℝ} (hx : x ∈ O) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, lift x s ∈ O := by
  have hc : Continuous fun δ => lift x δ := by
    unfold lift
    fun_prop
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
    (hO.mem_nhds (by simpa [lift] using hx) : O ∈ 𝓝 (lift x 0)))
  refine ⟨ε / 2, by linarith, fun s hs => h ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  exact (abs_le.2 hs).trans_lt (by linarith)

section Wall

variable {H : Type} [Group H] {Φ : ∀ a b : E3 × ℝ, Path a b → H} {N : Subgroup H}
  {U V : Set (E3 × ℝ)} {φ : E3 × ℝ → H} {h : ℝ}

/-- **Along the wall**: let all points of an open set but those at the height `h` lie in the open
part on which a potential is given.  If near one point at this height of a convex subset there is a
potential that agrees with the given one, then there is one near every point of the subset. -/
theorem hasLocalPotential_of_convex (hφ : IsPotentialMod Φ N V φ) (hΦ : IsCocycleOn U Φ)
    (hV : IsOpen V) (hUV : ∀ x ∈ U, x.1 2 ≠ h → x ∈ V) {O : Set (E3 × ℝ)} (hO : IsOpen O)
    (hconv : Convex ℝ O) (hOU : O ⊆ U) {x y : E3 × ℝ} (hx : x ∈ O) (hy : y ∈ O) (hyh : y.1 2 = h)
    (hloc : HasLocalPotential Φ N U V φ y) : HasLocalPotential Φ N U V φ x := by
  obtain ⟨O', κ', hO', hyO', hconv', hOU', hκ', hφ'⟩ := hloc
  obtain ⟨δ, hδ, hlift⟩ := exists_lift_mem (hO.inter hO') ⟨hy, hyO'⟩
  obtain ⟨χ, hχ⟩ := hΦ.exists_isPotentialMod_convex hconv hOU
  have hp := hlift δ ⟨by linarith, le_rfl⟩
  have hm := hlift (-δ) ⟨le_rfl, by linarith⟩
  set p := lift y δ
  set m := lift y (-δ)
  have hph : h < p.1 2 := by rw [lift_height, hyh]; linarith
  have hmh : m.1 2 < h := by rw [lift_height, hyh]; linarith
  set κ : E3 × ℝ → H := fun z => φ p * (χ p)⁻¹ * χ z
  have hκ : IsPotentialMod Φ N O κ := (hχ.const_mul _).mono_right bot_le
  -- the potential agrees with the given one above and below the wall
  have h1 : κ p * (φ p)⁻¹ ∈ N := by
    simp only [κ]
    rw [inv_mul_cancel_right, mul_inv_cancel]
    exact N.one_mem
  have hpV := hUV p (hOU hp.1) hph.ne'
  have hmV := hUV m (hOU hm.1) hmh.ne
  have h2 : κ m * (φ m)⁻¹ ∈ N := by
    have h3 := (hκ'.mono inter_subset_right).agree_of_convex (hκ.mono inter_subset_left)
      (hconv.inter hconv') hm hp (mul_inv_mem_of_mem h1 (hφ' p ⟨hp.2, hpV⟩))
    have h4 := N.mul_mem h3 (hφ' m ⟨hm.2, hmV⟩)
    rwa [mul_assoc, inv_mul_cancel_left] at h4
  have hside : ∀ z ∈ O, z.1 2 ≠ h → κ z * (φ z)⁻¹ ∈ N := by
    have hag : ∀ S : Set ℝ, Convex ℝ S → (∀ s ∈ S, s ≠ h) → ∀ z ∈ O, z.1 2 ∈ S →
        ∀ w ∈ O, w.1 2 ∈ S → κ w * (φ w)⁻¹ ∈ N → κ z * (φ z)⁻¹ ∈ N :=
      fun S hS hne z hz hzS w hw hwS hwN => IsPotentialMod.agree_of_convex
        (hφ.mono fun v (hv : v ∈ O ∩ {v : E3 × ℝ | v.1 2 ∈ S}) => hUV v (hOU hv.1) (hne _ hv.2))
        (hκ.mono inter_subset_left) (hconv.inter (hS.is_linear_preimage
          (f := fun z : E3 × ℝ => z.1 2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)) ⟨hz, hzS⟩ ⟨hw, hwS⟩ hwN
    intro z hz hzh
    rcases lt_or_gt_of_ne hzh with hzh | hzh
    · exact hag (Iio h) (convex_Iio h) (fun s hs => ne_of_lt hs) z hz hzh m hm.1 hmh h2
    · exact hag (Ioi h) (convex_Ioi h) (fun s hs => ne_of_gt hs) z hz hzh p hp.1 hph h1
  refine ⟨O, κ, hO, hx, hconv, hOU, hκ, fun z hz => ?_⟩
  by_cases hzh : z.1 2 = h
  · -- at the wall one moves a little upwards
    obtain ⟨ε, hε, hz'⟩ := exists_lift_mem (hO.inter hV) hz
    have hI : ∀ u ∈ Icc (0 : ℝ) 1, u * ε ∈ Icc (-ε) ε := fun u hu => by
      constructor <;> nlinarith [hu.1, hu.2]
    refine (hφ.mono inter_subset_right).agree (hκ.mono inter_subset_left)
      (b := lift z ε) (JoinedIn.ofLine (f := fun u => lift z (u * ε)) ?_ (by simp [lift])
        (by simp) ?_) (hside _ (hz' ε ⟨by linarith, le_rfl⟩).1 (by rw [lift_height]; linarith))
    · unfold lift
      fun_prop
    · rintro _ ⟨u, hu, rfl⟩
      exact hz' _ (hI u hu)
  · exact hside z hz.1 hzh

end Wall

/-- **Potentials off a cobordism with flat changes extend upwards.**  Outside the part `R` of the
plane the cobordism stands still, and over it it lies at the height `h`.  Every free place at this
height is joined, among the free places there, to one that has been free since the time zero. -/
theorem extendsUp_of_flat {E : Knot.LinkCobordism L₀ L₁} {R : Set (ℝ × ℝ)} {h : ℝ}
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E3, (x 0, x 1) ∉ R → ((x, t) ∈ E.carrier ↔ x ∈ L₀.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E3, (x 0, x 1) ∈ R → (x, t) ∈ E.carrier → x 2 = h)
    (hfree : ∀ z ∈ R, ∀ t ∈ Icc (0 : ℝ) 1, (flatPoint h z, t) ∉ E.carrier → ∃ w t', 0 ≤ t' ∧
      (∀ s ∈ Icc (0 : ℝ) 1, s ≤ t' → (flatPoint h w, s) ∉ E.carrier) ∧
        JoinedIn {q : (ℝ × ℝ) × ℝ | q.1 ∈ R ∧ (flatPoint h q.1, q.2) ∉ E.carrier} (z, t) (w, t')) :
    ExtendsUp E := by
  intro H _ Φ N φ hΦ hφ
  -- the motion down to the time zero
  let G : E3 × ℝ → ℝ → E3 × ℝ := fun p u => (p.1, p.2 + u * (min p.2 0 - p.2))
  have hG : Continuous (uncurry G) := by
    simp only [G, uncurry_def]
    fun_prop
  set U := E.carrierᶜ
  have hU : IsOpen U := (isClosed_carrier E).isOpen_compl
  set V := keptIn G U
  have hV : IsOpen V := isOpen_keptIn hG hU
  obtain ⟨ψ, hψ, hψφ⟩ := hφ.exists_push hΦ (W := V) hG.continuousOn (fun x hx => hx)
    (fun x _ => by simp [G]) fun x hx => ⟨hx 1 (right_mem_Icc.2 zero_le_one), by simp [G]⟩
  have hVU : V ⊆ U := fun x hx => by simpa [G] using hx 0 (left_mem_Icc.2 zero_le_one)
  have hmem : ∀ x ∈ U, (∀ s ∈ Icc (0 : ℝ) 1, s ≤ x.2 → (x.1, s) ∉ E.carrier) → x ∈ V := by
    intro x hx hs u hu
    rcases le_or_gt x.2 0 with h0 | h0
    · simpa [G, min_eq_left h0] using hx
    have ht : x.2 + u * (min x.2 0 - x.2) ∈ Icc 0 x.2 := by
      rw [min_eq_right h0.le]
      constructor <;> nlinarith [hu.1, hu.2]
    rcases le_total (x.2 + u * (min x.2 0 - x.2)) 1 with h1 | h1
    · exact hs _ ⟨ht.1, h1⟩ ht.2
    · exact fun hm => hs 1 (right_mem_Icc.2 zero_le_one) (h1.trans ht.2)
        ((mem_carrier_iff_of_one_le E le_rfl).2 ((mem_carrier_iff_of_one_le E h1).1 hm))
  have hUV : ∀ x ∈ U, (x.1 0, x.1 1) ∉ R ∨ x.1 2 ≠ h → x ∈ V := by
    intro x hx hR
    refine hmem x hx fun s hs _ hm => ?_
    by_cases hxR : (x.1 0, x.1 1) ∈ R
    · exact (hR.resolve_left (not_not_intro hxR)) (hin s hs x.1 hxR hm)
    have h0 := (hout s hs x.1 hxR).1 hm
    refine hx ?_
    rcases le_total x.2 0 with h1 | h1
    · exact (mem_carrier_iff_of_le_zero E h1).2 h0
    rcases le_total x.2 1 with h2 | h2
    · exact (hout x.2 ⟨h1, h2⟩ x.1 hxR).2 h0
    · exact (mem_carrier_iff_of_one_le E h2).2 ((mem_carrier_iff_of_one_le E le_rfl).1
        ((hout 1 (right_mem_Icc.2 zero_le_one) x.1 hxR).2 h0))
  have hVloc : ∀ x ∈ V, HasLocalPotential Φ N U V ψ x := by
    intro x hx
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
    refine ⟨Metric.ball x r, ψ, Metric.isOpen_ball, Metric.mem_ball_self hr, convex_ball x r,
      hrV.trans hVU, hψ.mono hrV, fun y _ => ?_⟩
    rw [mul_inv_cancel]
    exact N.one_mem
  -- local potentials are carried along the wall
  have hwall : ∀ {q q' : (ℝ × ℝ) × ℝ},
      JoinedIn {q : (ℝ × ℝ) × ℝ | q.1 ∈ R ∧ (flatPoint h q.1, q.2) ∉ E.carrier} q q' →
      HasLocalPotential Φ N U V ψ (flatPoint h q'.1, q'.2) →
        HasLocalPotential Φ N U V ψ (flatPoint h q.1, q.2) := by
    intro q q' hq
    let f : unitInterval → E3 × ℝ := fun s => (flatPoint h (hq.somePath s).1, (hq.somePath s).2)
    have hf : Continuous f := ((contDiff_flatPoint h).continuous.comp
      (continuous_fst.comp hq.somePath.continuous)).prodMk
        (continuous_snd.comp hq.somePath.continuous)
    have hfU : ∀ s, f s ∈ U := fun s => (hq.somePath_mem s).2
    have hloc : IsLocallyConstant fun s => HasLocalPotential Φ N U V ψ (f s) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU _ (hfU s)
      filter_upwards [hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with s' hs'
      have key := fun {x y} (hx : x ∈ Metric.ball (f s) r) (hy : y ∈ Metric.ball (f s) r) =>
        hasLocalPotential_of_convex hψ hΦ hV (fun x hx hne => hUV x hx (.inr hne))
          Metric.isOpen_ball (convex_ball (f s) r) hrU hx hy
      exact propext ⟨key (Metric.mem_ball_self hr) hs' rfl, key hs' (Metric.mem_ball_self hr) rfl⟩
    have h01 := hloc.apply_eq_of_preconnectedSpace 1 0
    simp only [f, Path.source, Path.target] at h01
    exact h01.mp
  have hdense : ∀ x ∈ U, ∀ O, IsOpen O → x ∈ O → (O ∩ V).Nonempty := by
    intro x hx O hO hxO
    obtain ⟨δ, hδ, hl⟩ := exists_lift_mem (hO.inter hU) ⟨hxO, hx⟩
    by_cases hh : x.1 2 = h
    · have h1 := hl δ ⟨by linarith, le_rfl⟩
      exact ⟨_, h1.1, hUV _ h1.2 (.inr (by rw [lift_height, hh]; linarith))⟩
    · exact ⟨x, hxO, hUV x hx (.inr hh)⟩
  have hloc : ∀ x ∈ U, HasLocalPotential Φ N U V ψ x := by
    rintro ⟨x, t⟩ hx
    by_contra hn
    have hxV : (x, t) ∉ V := fun h1 => hn (hVloc _ h1)
    have hxR : (x 0, x 1) ∈ R := by
      by_contra h1
      exact hxV (hUV _ hx (.inl h1))
    obtain ⟨z, rfl⟩ : ∃ z, x = flatPoint h z := ⟨_, eq_flatPoint (by
      by_contra h1
      exact hxV (hUV _ hx (.inr h1)))⟩
    have h0 : 0 < t := by
      by_contra! h0
      exact hxV (hmem _ hx fun s hs hst hm => hx (by rwa [show t = s by linarith [hs.1, hst]]))
    -- from the times after the end one moves back to it
    obtain ⟨t₁, ht₁, hj₁⟩ : ∃ t₁ ∈ Icc (0 : ℝ) 1,
        JoinedIn {q : (ℝ × ℝ) × ℝ | q.1 ∈ R ∧ (flatPoint h q.1, q.2) ∉ E.carrier}
          (z, t) (z, t₁) := by
      rcases le_total t 1 with h1 | h1
      · exact ⟨t, ⟨h0.le, h1⟩, .refl ⟨hxR, hx⟩⟩
      refine ⟨1, right_mem_Icc.2 zero_le_one, .ofLine (f := fun u => (z, t + u * (1 - t)))
        (by fun_prop) (by simp) (by simp) ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨hxR, fun hm => hx ((mem_carrier_iff_of_one_le E h1).2 ?_)⟩
      exact (mem_carrier_iff_of_one_le E (by nlinarith [hu.2])).1 hm
    obtain ⟨w, t', -, hs, hj⟩ := hfree z hxR t₁ ht₁ hj₁.target_mem.2
    exact hn (hwall (hj₁.trans hj) (hVloc _ (hmem _ hj.target_mem.2 hs)))
  obtain ⟨χ, hχ, hχψ⟩ := exists_extension_of_locally hΦ hdense hloc
  refine ⟨χ, hχ.mono inter_subset_left, fun p hp => ?_⟩
  have hp0 : p.2 ≤ 0 := hp.2
  have hpG : ∀ u, G p u = p := fun u => by simp [G, min_eq_left hp0]
  have hpV : p ∈ V := fun u _ => by rw [hpG]; exact hp.1
  have h1 := N.mul_mem (hχψ p ⟨hp.1, hpV⟩) (hψφ p hpV fun u _ => by rw [hpG]; exact hp)
  rwa [mul_assoc, inv_mul_cancel_left] at h1

end FurtherProofs.HaydenSundberg

end
