/-
Potentials off traces of isotopies and off stacks of cobordisms.
-/
import Canon.Knot.CobordismStack
import Canon.Knot.Movie
import Canon.Lemmas.Knot.MovingCurveExtension
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FlatPotentials

/-!
# Potentials off traces and stacks

The trace of an isotopy of links is a product up to a homeomorphism that keeps the times, so
potentials off it extend upwards and downwards.  Cobordisms off which potentials extend upwards can
be stacked, and a cobordism with a cyclic group keeps it when such a cobordism is stacked on it.

## Main definitions

* `FurtherProofs.HaydenSundberg.ExtendsDown`: potentials extend from the upper end of a cobordism.
* `FurtherProofs.HaydenSundberg.HasCyclicPotentials`: every cocycle off the cobordism has a
  potential modulo a cyclic subgroup.

## Main results

* `FurtherProofs.HaydenSundberg.extends_of_isTrace`;
* `FurtherProofs.HaydenSundberg.ExtendsUp.stack`;
* `FurtherProofs.HaydenSundberg.HasCyclicPotentials.stack_left`, `stack_right`.
-/

open Set Filter Topology Function Knot VanKampen
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section TimeChange

variable {H : Type} [Group H] {Φ : ∀ a b : E3 × ℝ, Path a b → H} {N : Subgroup H}
  {C C' : Set (E3 × ℝ)} {I I' J K : Set ℝ} {g s : ℝ → ℝ}

/-- A change of the times. -/
def timeMap (g : ℝ → ℝ) (p : E3 × ℝ) : E3 × ℝ := (p.1, g p.2)

theorem continuous_timeMap (hg : Continuous g) : Continuous (timeMap g) :=
  continuous_fst.prodMk (hg.comp continuous_snd)

/-- The set `C'` is, by the change `g` of the times, the part of `C` at the times in `J`, where `s`
is the inverse change. -/
structure IsTimePart (C C' : Set (E3 × ℝ)) (J : Set ℝ) (g s : ℝ → ℝ) : Prop where
  /-- The change is continuous. -/
  continuous : Continuous g
  /-- The inverse change is continuous. -/
  continuous_symm : Continuous s
  /-- The second change is undone by the first one. -/
  right_inv : ∀ t ∈ J, g (s t) = t
  /-- The change leads off `C`. -/
  notMem : ∀ p ∉ C', timeMap g p ∉ C
  /-- The inverse change leads off `C'`. -/
  notMem_symm : ∀ p ∉ C, p.2 ∈ J → timeMap s p ∉ C'

theorem IsTimePart.isCocycleOn (h : IsTimePart C C' J g s) (hΦ : IsCocycleOn Cᶜ Φ) :
    IsCocycleOn C'ᶜ fun _ _ p => Φ _ _ (p.map (continuous_timeMap h.continuous)) :=
  (hΦ.comap (continuous_timeMap h.continuous)).mono h.notMem

/-- A potential off the part gives one at the times of the part. -/
theorem IsTimePart.isPotentialMod (h : IsTimePart C C' J g s) {ψ : E3 × ℝ → H}
    (hψ : IsPotentialMod (fun _ _ p => Φ _ _ (p.map (continuous_timeMap h.continuous))) N C'ᶜ ψ) :
    IsPotentialMod Φ N (Cᶜ ∩ Prod.snd ⁻¹' J) fun p => ψ (timeMap s p) :=
  hψ.of_section _ (continuous_timeMap h.continuous_symm).continuousOn
    (fun p hp => h.notMem_symm p hp.1 hp.2) fun p hp => Prod.ext rfl (h.right_inv p.2 hp.2)

/-- **Potentials extend over a part** when they extend off the part. -/
theorem IsTimePart.extends (h : IsTimePart C C' J g s) (h' : Extends C' I' univ)
    (hI' : MapsTo g I' I) (hIJ : ∀ t ∈ I, t ∈ J → s t ∈ I')
    (hJ : ∀ t ∈ K, I ∈ 𝓝[K] t ∨ J ∈ 𝓝[K] t) : Extends C I K := by
  intro H _ Φ N φ hΦ hφ
  obtain ⟨ψ, hψ, hψφ⟩ := h' (h.isCocycleOn hΦ) ((hφ.comap (continuous_timeMap h.continuous)).mono
    fun p hp => ⟨h.notMem p hp.1, hI' hp.2⟩)
  have hψ' := h.isPotentialMod (hψ.mono fun p hp => ⟨hp, trivial⟩)
  have hag : ∀ p ∈ Cᶜ, p.2 ∈ I → p.2 ∈ J → φ p * (ψ (timeMap s p))⁻¹ ∈ N := by
    intro p hp hpI hpJ
    have h1 := N.inv_mem (hψφ (timeMap s p) ⟨h.notMem_symm p hp hpJ, hIJ _ hpI hpJ⟩)
    rwa [mul_inv_rev, inv_inv, show timeMap g (timeMap s p) = p from
      Prod.ext rfl (h.right_inv p.2 hpJ)] at h1
  classical
  refine ⟨fun p => if p.2 ∈ I then φ p else ψ (timeMap s p),
    .of_locally (hΦ.mono inter_subset_left) fun p hp => ?_, fun p hp => ?_⟩
  · have hsnd : ∀ {A : Set ℝ}, A ∈ 𝓝[K] p.2 → ∃ O ∈ 𝓝 p, ∀ q ∈ O, q.2 ∈ K → q.2 ∈ A := by
      intro A hA
      obtain ⟨O, hO, hOA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hA
      exact ⟨_, continuous_snd.continuousAt.preimage_mem_nhds hO, fun q hq hqK => hOA ⟨hq, hqK⟩⟩
    rcases hJ p.2 hp.2 with h1 | h1
    · obtain ⟨O, hO, hOI⟩ := hsnd h1
      refine ⟨O, hO, (hφ.mono fun q hq => ⟨hq.2.1, hOI q hq.1 hq.2.2⟩).congr fun q hq => ?_⟩
      rw [if_pos (hOI q hq.1 hq.2.2), mul_inv_cancel]
      exact N.one_mem
    · obtain ⟨O, hO, hOJ⟩ := hsnd h1
      refine ⟨O, hO, (hψ'.mono fun q hq => ⟨hq.2.1, hOJ q hq.1 hq.2.2⟩).congr fun q hq => ?_⟩
      split_ifs with hI
      · exact hag q hq.2.1 hI (hOJ q hq.1 hq.2.2)
      · rw [mul_inv_cancel]
        exact N.one_mem
  · have hI : p.2 ∈ I := hp.2
    simp only [if_pos hI, mul_inv_cancel]
    exact N.one_mem

end TimeChange

variable {n₀ n₁ n₂ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}
  {L₂ : Link 𝓘(ℝ, E3) E3 n₂}

/-- Potentials off the cobordism extend downwards, from the times after one to all times. -/
def ExtendsDown (E : LinkCobordism L₀ L₁) : Prop := Extends E.carrier (Ici 1) univ

/-- Every cocycle off the cobordism has a potential modulo a cyclic subgroup. -/
def HasCyclicPotentials (E : LinkCobordism L₀ L₁) : Prop :=
  ∀ ⦃H : Type⦄ [Group H] ⦃Φ : ∀ a b : E3 × ℝ, Path a b → H⦄, IsCocycleOn E.carrierᶜ Φ →
    ∃ m φ, IsPotentialMod Φ (Subgroup.zpowers m) E.carrierᶜ φ

section Stack

variable {S : LinkCobordism L₀ L₁} {T : LinkCobordism L₁ L₂} {δ : ℝ}

/-- The lower half of a stack, and a piece of the upper half over which it is still the middle
link. -/
theorem isTimePart_lower (hδ : 0 ≤ δ) (h : ∀ t ≤ δ, ∀ x, (x, t) ∈ T.carrier ↔ x ∈ L₁.carrier) :
    IsTimePart (S.stack T).carrier S.carrier (Iic ((1 + δ) / 2)) (fun t => min t (1 + δ) / 2)
      fun t => 2 * t where
  continuous := by fun_prop
  continuous_symm := by fun_prop
  right_inv t ht := by
    rw [min_eq_left (by linarith [ht.out])]
    ring
  notMem p hp := by
    have h1 := min_le_left p.2 (1 + δ)
    have h2 := min_le_right p.2 (1 + δ)
    rintro (⟨-, hm⟩ | ⟨ht, hm⟩)
    · change (p.1, 2 * (min p.2 (1 + δ) / 2)) ∈ S.carrier at hm
      rw [mul_div_cancel₀ _ two_ne_zero] at hm
      rcases le_total p.2 (1 + δ) with h3 | h3
      · exact hp (by rwa [min_eq_left h3] at hm)
      · rw [min_eq_right h3, mem_carrier_iff_of_one_le S (by linarith)] at hm
        exact hp ((mem_carrier_iff_of_one_le S (by linarith)).2 hm)
    · change 1 / 2 ≤ min p.2 (1 + δ) / 2 at ht
      change (p.1, 2 * (min p.2 (1 + δ) / 2) - 1) ∈ T.carrier at hm
      exact hp ((mem_carrier_iff_of_one_le S (by linarith)).2 ((h _ (by linarith) _).1 hm))
  notMem_symm p hp hpt := fun hm => by
    change p.2 ≤ (1 + δ) / 2 at hpt
    change (p.1, 2 * p.2) ∈ S.carrier at hm
    rcases le_total p.2 (1 / 2) with h1 | h1
    · exact hp (.inl ⟨h1, hm⟩)
    · exact hp (.inr ⟨h1, (h _ (by linarith) _).2
        ((mem_carrier_iff_of_one_le S (by linarith)).1 hm)⟩)

/-- The upper half of a stack, and a piece of the lower half over which it is already the middle
link. -/
theorem isTimePart_upper (hδ : 0 ≤ δ)
    (h : ∀ t ≥ 1 - δ, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ L₁.carrier) :
    IsTimePart (S.stack T).carrier T.carrier (Ici ((1 - δ) / 2)) (fun t => (max t (-δ) + 1) / 2)
      fun t => 2 * t - 1 where
  continuous := by fun_prop
  continuous_symm := by fun_prop
  right_inv t ht := by
    rw [max_eq_left (by linarith [ht.out])]
    ring
  notMem p hp := by
    have h1 := le_max_left p.2 (-δ)
    have h2 := le_max_right p.2 (-δ)
    rintro (⟨ht, hm⟩ | ⟨-, hm⟩)
    · change (max p.2 (-δ) + 1) / 2 ≤ 1 / 2 at ht
      change (p.1, 2 * ((max p.2 (-δ) + 1) / 2)) ∈ S.carrier at hm
      exact hp ((mem_carrier_iff_of_le_zero T (by linarith)).2 ((h _ (by linarith) _).1 hm))
    · change (p.1, 2 * ((max p.2 (-δ) + 1) / 2) - 1) ∈ T.carrier at hm
      rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right] at hm
      rcases le_total (-δ) p.2 with h3 | h3
      · exact hp (by rwa [max_eq_left h3] at hm)
      · rw [max_eq_right h3, mem_carrier_iff_of_le_zero T (by linarith)] at hm
        exact hp ((mem_carrier_iff_of_le_zero T (by linarith)).2 hm)
  notMem_symm p hp hpt := fun hm => by
    change (1 - δ) / 2 ≤ p.2 at hpt
    change (p.1, 2 * p.2 - 1) ∈ T.carrier at hm
    rcases le_total (1 / 2) p.2 with h1 | h1
    · exact hp (.inr ⟨h1, hm⟩)
    · exact hp (.inl ⟨h1, (h _ (by linarith) _).2
        ((mem_carrier_iff_of_le_zero T (by linarith)).1 hm)⟩)

/-- Potentials off the lower half of a stack extend over the upper one. -/
theorem extends_upper (hT : ExtendsUp T) : Extends (S.stack T).carrier (Iic (1 / 2)) univ := by
  obtain ⟨ε, hε, h⟩ := S.top'
  refine (isTimePart_upper (half_pos hε).le fun t (ht : 1 - ε / 2 ≤ t) =>
    (h t (by linarith)).1).extends hT (fun t (ht : t ≤ 0) => ?_) (fun t (ht : t ≤ 1 / 2) _ => ?_)
      fun t _ => ?_
  · have h1 : max t (-(ε / 2)) ≤ 0 := max_le ht (by linarith)
    show (max t (-(ε / 2)) + 1) / 2 ≤ 1 / 2
    linarith
  · show 2 * t - 1 ≤ 0
    linarith
  · rw [nhdsWithin_univ]
    rcases lt_or_ge t (1 / 2) with h1 | h1
    exacts [.inl (Iic_mem_nhds h1), .inr (Ici_mem_nhds (by linarith))]

/-- Potentials off the upper half of a stack extend over the lower one. -/
theorem extends_lower (hS : ExtendsDown S) : Extends (S.stack T).carrier (Ici (1 / 2)) univ := by
  obtain ⟨ε, hε, h⟩ := T.bottom'
  refine (isTimePart_lower (half_pos hε).le fun t ht => (h t (by linarith)).1).extends hS
    (fun t (ht : 1 ≤ t) => ?_) (fun t (ht : 1 / 2 ≤ t) _ => ?_) fun t _ => ?_
  · have h1 : 1 ≤ min t (1 + ε / 2) := le_min ht (by linarith)
    show 1 / 2 ≤ min t (1 + ε / 2) / 2
    linarith
  · show 1 ≤ 2 * t
    linarith
  · rw [nhdsWithin_univ]
    rcases lt_or_ge (1 / 2) t with h1 | h1
    exacts [.inl (Ici_mem_nhds h1), .inr (Iic_mem_nhds (by linarith))]

/-- The lower half of a stack. -/
theorem isTimePart_lower_half : IsTimePart (S.stack T).carrier S.carrier (Iic (1 / 2))
    (fun t => min t 1 / 2) fun t => 2 * t := by
  have h := isTimePart_lower (S := S) (T := T) le_rfl fun t ht x => mem_carrier_iff_of_le_zero T ht
  rwa [add_zero] at h

/-- **Potentials off a stack extend upwards** when they do so off its parts. -/
theorem ExtendsUp.stack (hS : ExtendsUp S) (hT : ExtendsUp T) : ExtendsUp (S.stack T) := by
  intro H _ Φ N φ hΦ hφ
  have h : Extends (S.stack T).carrier (Iic 0) (Iic (1 / 2)) := by
    refine isTimePart_lower_half.extends hS (fun t (ht : t ≤ 0) => ?_)
      (fun t (ht : t ≤ 0) _ => ?_) fun t _ => .inr self_mem_nhdsWithin
    · have h1 := min_le_left t 1
      show min t 1 / 2 ≤ 0
      linarith
    · show 2 * t ≤ 0
      linarith
  obtain ⟨ψ, hψ, hψφ⟩ := h hΦ hφ
  obtain ⟨χ, hχ, hχψ⟩ := extends_upper hT hΦ hψ
  refine ⟨χ, hχ, fun p hp => ?_⟩
  have hp0 : p.2 ≤ 0 := hp.2
  have h1 := N.mul_mem (hχψ p ⟨hp.1, hp0.trans (by norm_num)⟩) (hψφ p hp)
  rwa [mul_assoc, inv_mul_cancel_left] at h1

/-- A cyclic group is kept when a cobordism off which potentials extend upwards is stacked on. -/
theorem HasCyclicPotentials.stack_right (hS : HasCyclicPotentials S) (hT : ExtendsUp T) :
    HasCyclicPotentials (S.stack T) := by
  intro H _ Φ hΦ
  obtain ⟨m, φ, hφ⟩ := hS (isTimePart_lower_half.isCocycleOn hΦ)
  obtain ⟨ψ, hψ, -⟩ := extends_upper hT hΦ (isTimePart_lower_half.isPotentialMod hφ)
  exact ⟨m, ψ, hψ.mono fun p hp => ⟨hp, trivial⟩⟩

/-- A cyclic group is kept when a cobordism off which potentials extend downwards is stacked
below. -/
theorem HasCyclicPotentials.stack_left (hT : HasCyclicPotentials T) (hS : ExtendsDown S) :
    HasCyclicPotentials (S.stack T) := by
  intro H _ Φ hΦ
  have h := isTimePart_upper (S := S) (T := T) le_rfl fun t (ht : 1 - 0 ≤ t) x =>
    mem_carrier_iff_of_one_le S (by linarith)
  obtain ⟨m, φ, hφ⟩ := hT (h.isCocycleOn hΦ)
  have hφ' := h.isPotentialMod hφ
  rw [sub_zero] at hφ'
  obtain ⟨ψ, hψ, -⟩ := extends_lower hS hΦ hφ'
  exact ⟨m, ψ, hψ.mono fun p hp => ⟨hp, trivial⟩⟩

end Stack

section Carry

variable {S T : LinkCobordism L₀ L₁}

/-- The complement of the image is the image of the complement. -/
theorem preimage_compl_of_image_eq {C C' : Set (E3 × ℝ)} {e : E3 × ℝ ≃ₜ E3 × ℝ}
    (he : e '' C = C') : e ⁻¹' C'ᶜ = Cᶜ := by
  rw [← he, preimage_compl, e.injective.preimage_image]

/-- A homeomorphism of space and time that fixes the times in `I` and carries one set to another
one carries extensions from these times along. -/
theorem Extends.of_homeomorph {C C' : Set (E3 × ℝ)} {I : Set ℝ} (h : Extends C I univ)
    (e : E3 × ℝ ≃ₜ E3 × ℝ) (he : e '' C = C') (hI : ∀ p : E3 × ℝ, p.2 ∈ I → e p = p) :
    Extends C' I univ := by
  intro H _ Φ N φ hΦ hφ
  have hC := preimage_compl_of_image_eq he
  obtain ⟨ψ, hψ, hψφ⟩ := h (hC ▸ hΦ.comap e.continuous) ((hφ.comap e.continuous).mono fun p hp =>
    ⟨hC.superset hp.1, by rw [mem_preimage, hI p hp.2]; exact hp.2⟩)
  refine ⟨fun p => ψ (e.symm p), .of_homeomorph e (hψ.mono fun p hp => ⟨hC.subset hp.1, trivial⟩),
    fun p hp => ?_⟩
  have hp' := hI p hp.2
  have h1 := hψφ p ⟨hC.subset (by rw [mem_preimage, hp']; exact hp.1), hp.2⟩
  simp only [e.symm_apply_eq.2 hp'.symm]
  rwa [hp'] at h1

/-- Potentials extend upwards off isotopic cobordisms. -/
theorem ExtendsUp.of_isotopicB (hS : ExtendsUp S) (h : S.IsotopicB T) : ExtendsUp T := by
  obtain ⟨ψ, -, -, hψ, he, -⟩ := h
  exact hS.of_homeomorph (ψ 1).toHomeomorph he fun p hp => hψ 1 p (.inl hp)

/-- Isotopic cobordisms have cyclic groups at the same time. -/
theorem HasCyclicPotentials.of_isotopicB (hS : HasCyclicPotentials S) (h : S.IsotopicB T) :
    HasCyclicPotentials T := by
  obtain ⟨ψ, -, -, -, he, -⟩ := h
  intro H _ Φ hΦ
  have hC := preimage_compl_of_image_eq (e := (ψ 1).toHomeomorph) he
  obtain ⟨m, φ, hφ⟩ := hS (hC ▸ hΦ.comap (ψ 1).toHomeomorph.continuous)
  exact ⟨m, _, .of_homeomorph (ψ 1).toHomeomorph (hC ▸ hφ)⟩

end Carry

/-- **Potentials off a product extend** upwards and downwards: the cobordism is a product up to a
homeomorphism that keeps the times. -/
theorem extends_of_homeomorph {S : LinkCobordism L₀ L₁} {K : Set E3} (g : E3 × ℝ ≃ₜ E3 × ℝ)
    (hg : ∀ p, (g p).2 = p.2) (h : ∀ p, p ∈ S.carrier ↔ (g p).1 ∈ K) :
    ExtendsUp S ∧ ExtendsDown S := by
  have key : ∀ (I : Set ℝ) (r : ℝ → ℝ), Continuous r → (∀ t, r t ∈ I) → (∀ t ∈ I, r t = t) →
      Extends S.carrier I univ := by
    intro I r hr hrI hrt H _ Φ N φ hΦ hφ
    let G : E3 × ℝ → ℝ → E3 × ℝ := fun p u => g.symm ((g p).1, p.2 + u * (r p.2 - p.2))
    have hG : Continuous (uncurry G) := by
      simp only [G, uncurry_def]
      fun_prop
    have hgG : ∀ p u, g (G p u) = ((g p).1, p.2 + u * (r p.2 - p.2)) := fun p u =>
      g.apply_symm_apply _
    have hGS : ∀ p u, G p u ∈ S.carrier ↔ p ∈ S.carrier := fun p u => by rw [h, h, hgG]
    have hGp : ∀ p u, u * (r p.2 - p.2) = 0 → G p u = p := fun p u h0 =>
      g.symm_apply_eq.2 (Prod.ext rfl (by rw [h0, add_zero, hg]))
    obtain ⟨ψ, hψ, hψφ⟩ := hφ.exists_push hΦ (W := S.carrierᶜ) hG.continuousOn
      (fun p hp u _ hm => hp ((hGS p u).1 hm)) (fun p _ => hGp p 0 (zero_mul _)) fun p hp =>
        ⟨fun hm => hp ((hGS p 1).1 hm), by
          rw [mem_preimage, ← hg, hgG, one_mul, add_sub_cancel]
          exact hrI _⟩
    refine ⟨ψ, hψ.mono inter_subset_left, fun p hp => hψφ p hp.1 fun u _ => ?_⟩
    rwa [hGp p u (by rw [hrt _ hp.2, sub_self, mul_zero])]
  exact ⟨key (Iic 0) (fun t => min t 0) (by fun_prop) (fun t => min_le_right t 0) fun t ht =>
    min_eq_left ht, key (Ici 1) (fun t => max t 1) (by fun_prop) (fun t => le_max_right t 1)
      fun t ht => max_eq_left ht⟩

section Trace

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {S : LinkCobordism F.link G.link} {Φ : ℝ → Link 𝓘(ℝ, E3) E3 F.n} {e : Fin F.n ≃ Fin G.n}

/-- A function of the time that vanishes near the ends of the unit interval and runs from `0` to `1`
on a part of it. -/
private def sweepTime (t : ℝ) : ℝ :=
  (4 * t - 1) * (Real.smoothTransition (8 * t - 1) * Real.smoothTransition (3 - 4 * t))

private theorem sweepTime_eq_zero {t : ℝ} (h : t < 1 / 8 ∨ 1 - 1 / 8 < t) : sweepTime t = 0 := by
  rcases h with h | h
  · rw [sweepTime, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]
  · rw [sweepTime, Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * t) (by linarith), mul_zero,
      mul_zero]

private theorem sweepTime_eq {u : ℝ} (h : u ∈ Icc (0 : ℝ) 1) : sweepTime ((1 + u) / 4) = u := by
  rw [sweepTime, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h.2])]
  ring

/-- **Potentials off the trace of an isotopy extend** upwards and downwards. -/
theorem extends_of_isTrace (h : IsTrace F G S Φ e) : ExtendsUp S ∧ ExtendsDown S := by
  obtain ⟨hΦ, h0, h1, hS⟩ := h
  have hb : ContDiff ℝ ∞ sweepTime := by
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
    exact ((contDiff_const.mul contDiff_id).sub contDiff_const).mul ((hs.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
        (hs.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))
  obtain ⟨ψ, -, -, hψt, -, hψ⟩ := exists_diffeomorph_family_timePreserving
    (F := fun r t i => Φ (r * sweepTime t) i)
    (fun i => (hΦ i).comp ((contDiff_fst.fst.mul (hb.comp contDiff_fst.snd)).prodMk contDiff_snd))
    (fun r t i => (Φ _).periodic i) (fun r t i s => (Φ _).deriv_ne_zero i s)
    (fun r t i j s s' h => (Φ _).injective h) (ε := 1 / 8) (by norm_num)
    (fun r r' t ht => by simp only [sweepTime_eq_zero ht, mul_zero]) 0 1
  let c : ℝ → ℝ := fun u => max 0 (min u 1)
  let θ : ℝ → ℝ := fun u => (1 + c u) / 4
  have hc : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hψt' : ∀ p, ((ψ 1).symm p).2 = p.2 := fun p => by rw [← hψt 1, (ψ 1).apply_symm_apply]
  let g : E3 × ℝ ≃ₜ E3 × ℝ :=
    { toFun := fun p => (((ψ 1).symm (p.1, θ p.2)).1, p.2)
      invFun := fun p => ((ψ 1 (p.1, θ p.2)).1, p.2)
      left_inv := fun p => by
        refine Prod.ext ?_ rfl
        show (ψ 1 (((ψ 1).symm (p.1, θ p.2)).1, θ p.2)).1 = p.1
        rw [show (((ψ 1).symm (p.1, θ p.2)).1, θ p.2) = (ψ 1).symm (p.1, θ p.2) from
          Prod.ext rfl (hψt' (p.1, θ p.2)).symm, (ψ 1).apply_symm_apply]
      right_inv := fun p => by
        refine Prod.ext ?_ rfl
        show ((ψ 1).symm ((ψ 1 (p.1, θ p.2)).1, θ p.2)).1 = p.1
        rw [show ((ψ 1 (p.1, θ p.2)).1, θ p.2) = ψ 1 (p.1, θ p.2) from
          Prod.ext rfl (hψt 1 (p.1, θ p.2)).symm, (ψ 1).symm_apply_apply]
      continuous_toFun := by
        have := (ψ 1).symm.continuous
        fun_prop
      continuous_invFun := by
        have := (ψ 1).continuous
        fun_prop }
  refine extends_of_homeomorph (K := F.link.carrier) g (fun p => rfl) fun p => ?_
  have hclamp : p ∈ S.carrier ↔ (p.1, c p.2) ∈ S.carrier := by
    rcases le_total p.2 0 with h2 | h2
    · rw [show c p.2 = 0 from max_eq_left ((min_le_left _ _).trans h2),
        mem_carrier_iff_of_le_zero S le_rfl]
      exact mem_carrier_iff_of_le_zero S h2
    rcases le_total p.2 1 with h3 | h3
    · rw [show c p.2 = p.2 by simp only [c, min_eq_left h3, max_eq_right h2]]
    · rw [show c p.2 = 1 by simp only [c, min_eq_right h3, max_eq_right zero_le_one],
        mem_carrier_iff_of_one_le S le_rfl]
      exact mem_carrier_iff_of_one_le S h3
  have hψ' : ∀ i s, ψ 1 (F.link i s, θ p.2) = (Φ (c p.2) i s, θ p.2) := fun i s => by
    have h2 := hψ (θ p.2) i s
    simp only [zero_mul, one_mul] at h2
    rwa [sweepTime_eq (hc _), h0] at h2
  rw [hclamp, hS _ (hc _)]
  simp only [Link.carrier, mem_iUnion, mem_range]
  refine exists_congr fun i => exists_congr fun s => ⟨fun h2 => ?_, fun h2 => ?_⟩
  · show F.link i s = ((ψ 1).symm (p.1, θ p.2)).1
    rw [← h2, ← hψ', (ψ 1).symm_apply_apply]
  · have h3 : (F.link i s, θ p.2) = (ψ 1).symm (p.1, θ p.2) := Prod.ext h2 (hψt' (p.1, θ p.2)).symm
    have h4 := hψ' i s
    rw [h3, (ψ 1).apply_symm_apply] at h4
    exact (congrArg Prod.fst h4).symm

end Trace

end FurtherProofs.HaydenSundberg

end
