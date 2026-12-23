/-
The operators of one-sided points on the circle.
-/
import Canon.Lemmas.ConformalNet.PairNetAxioms
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# One-sided points of the circle

The net of one-sided points gives an interval all operators on `ℓ²` of the finite sets of its
sites. An interval shorter than the circle of length four is placed in the circle, and its
operators act on `ℓ²` of the finite sets of sites of the circle.

## Main definitions

* `FurtherNotions.PairSector.place`: the sites of an interval as sites of the circle.
* `FurtherNotions.PairSector.act`: the action of an interval.
* `FurtherNotions.PairSector.unitary`: the matrices over two complementary parts.

## Main results

* `FurtherNotions.PairSector.act_mul_comm`: intervals that follow one another commute.
* `FurtherNotions.PairSector.not_commute`: intervals with a common site do not commute.
-/

open ConformalNet ConformalNet.PairNet GroupVonNeumann VonNeumannAlgebra VonNeumannAlgebra.EllTwo
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.PairSector

open scoped Classical

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The points of the circle of length four, each with a side. -/
abbrev CircleSite : Type := AddCircle (4 : ℝ) × Bool

variable {J K : Interval} {c d : ℝ}

/-- The sites of an interval that is moved by `c` and wound around the circle. -/
def place (K : Interval) (c : ℝ) (p : Site K) : CircleSite :=
  (((p.1.1 : ℝ) + c : ℝ), p.1.2)

/-- An interval shorter than the circle is embedded. -/
theorem place_injective (h : K.hi - K.lo < 4) (c : ℝ) : Function.Injective (place K c) :=
  fun p q hpq => by
    have h4 : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
    refine Site.ext (add_right_cancel (b := c) ?_) h2
    have hm : ∀ r : Site K, (r.1.1 : ℝ) + c ∈ Set.Ico (K.lo + c) (K.lo + c + 4) := fun r =>
      ⟨by linarith [r.1.1.2.1], by linarith [r.1.1.2.2]⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hm p) (hm q)).1 h1

/-- Two intervals that follow one another around the circle share no site. -/
theorem notMem_range_place (h₁ : J.hi + c ≤ K.lo + d) (h₂ : K.hi + d ≤ J.lo + c + 4) :
    ∀ p ∈ Set.range (place J c), p ∉ Set.range (place K d) := by
  rintro _ ⟨⟨⟨⟨x, hx₁, hx₂⟩, b⟩, hb, hb'⟩, rfl⟩ ⟨⟨⟨⟨y, hy₁, hy₂⟩, b'⟩, hc, hc'⟩, hq⟩
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hq
  change ((y + d : ℝ) : AddCircle (4 : ℝ)) = ((x + c : ℝ) : AddCircle (4 : ℝ)) at h3
  change b' = b at h4
  subst h4
  dsimp only at hb hb' hc hc'
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h3
  obtain ⟨n, hn⟩ := h3
  rw [zsmul_eq_mul] at hn
  have hn0 : (-1 : ℝ) < n := by linarith
  have hn2 : (n : ℝ) < 2 := by linarith
  have e : n = 0 ∨ n = 1 := by
    have h5 : (-1 : ℤ) < n := by exact_mod_cast hn0
    have h6 : n < 2 := by exact_mod_cast hn2
    omega
  rcases e with rfl | rfl
  · rw [Int.cast_zero, zero_mul] at hn
    cases b'
    · linarith [hc' rfl]
    · linarith [hb rfl]
  · rw [Int.cast_one, one_mul] at hn
    cases b'
    · linarith [hb' rfl]
    · linarith [hc rfl]

/-- The operators of an interval, acting on the sites of the circle. -/
def act (h : K.hi - K.lo < 4) (c : ℝ) :
    (net.alg K).Elements →⋆ₐ[ℂ] (GroupL2 (Finset CircleSite) →L[ℂ] GroupL2 (Finset CircleSite)) :=
  (amp (split (place K c) (place_injective h c))).comp
    (allOperators (PairNet.Space K)).toStarSubalgebra.subtype

/-- The action is normal. -/
theorem isNormalMap_act (h : K.hi - K.lo < 4) (c : ℝ) : IsNormalMap fun x => act h c x :=
  isNormalMap_amp _ _

/-- Acting on one part of a part. -/
theorem amp_split_comp {S T U : Type} {φ : S → T} (hφ : Function.Injective φ) {ψ : T → U}
    (hψ : Function.Injective ψ) {χ : S → U} (hχ : Function.Injective χ) (h : ψ ∘ φ = χ)
    (x : GroupL2 (Finset S) →L[ℂ] GroupL2 (Finset S)) :
    amp (split ψ hψ) (amp (split φ hφ) x) = amp (split χ hχ) x := by
  subst h
  refine ext_entry fun s t => ?_
  have hp : ∀ u, pull φ hφ (pull ψ hψ u) = pull (ψ ∘ φ) hχ u := fun u => by
    ext p
    simp [pull]
  rw [entry_amp_split, entry_amp_split, entry_amp_split, ← ite_and, hp, hp]
  exact if_congr (agree_comp_iff φ ψ hψ s t).symm rfl rfl

/-- The action restricts along an embedding that moves all points by the same amount. -/
theorem act_map (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) (f : Interval.Emb J K)
    (h : ∀ x, (((f x : ℝ) + d : ℝ) : AddCircle (4 : ℝ)) = (((x : ℝ) + c : ℝ) : AddCircle (4 : ℝ)))
    (hf : f.IsPreserving) (x : (net.alg J).Elements) : act hK d (net.map f x) = act hJ c x := by
  refine (amp_split_comp (site_injective f) (place_injective hK d) (place_injective hJ c)
    (funext fun p => Prod.ext (h p.1.1) ?_) _).trans ?_
  · show xor p.1.2 (SmallNets.reverses f) = p.1.2
    rw [SmallNets.reverses_eq_false hf, Bool.xor_false]
  · rw [SmallNets.reverses_eq_false hf]
    rfl

/-- The actions of two intervals that follow one another commute. -/
theorem act_mul_comm (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) (h₁ : J.hi + c ≤ K.lo + d)
    (h₂ : K.hi + d ≤ J.lo + c + 4) (x : (net.alg J).Elements) (y : (net.alg K).Elements) :
    act hJ c x * act hK d y = act hK d y * act hJ c x :=
  amp_split_commute _ _ _ _ (notMem_range_place h₁ h₂) _ _

/-! ### Two complementary parts -/

section Halves

variable {S S' T : Type} {φ : S → T} {ψ : S' → T} (h : Function.Bijective (Sum.elim φ ψ))

/-- Finite subsets of two complementary parts. -/
def halves : Finset S × Finset S' ≃ Finset T :=
  Finset.sumEquiv.symm.toEquiv.trans (Equiv.ofBijective _ h).finsetCongr

theorem halves_symm (s : Finset T) :
    (halves h).symm s = (pull φ (injective_left h.1) s, pull ψ (injective_right h.1) s) := by
  rw [Equiv.symm_apply_eq]
  ext p
  obtain ⟨a | a, rfl⟩ := h.2 p
  · refine Iff.trans ?_ (Finset.mem_map' _ (a := Sum.inl a)).symm
    simp [pull]
  · refine Iff.trans ?_ (Finset.mem_map' _ (a := Sum.inr a)).symm
    simp [pull]

/-- Finite sets agree outside one part when they have the same points in the other. -/
theorem agree_iff_pull_eq {φ : S → T} {ψ : S' → T} (hψ : Function.Injective ψ)
    (h : ∀ p, p ∉ Set.range φ ↔ p ∈ Set.range ψ) (s t : Finset T) :
    Agree φ s t ↔ pull ψ hψ s = pull ψ hψ t := by
  refine ⟨fun hA => ?_, fun he p hp => ?_⟩
  · ext a
    simpa [pull] using hA (ψ a) ((h _).2 ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := (h p).1 hp
    simpa [pull] using Finset.ext_iff.1 he a

include h in
/-- The points outside one part are those of the other. -/
theorem notMem_range_left_iff (p : T) : p ∉ Set.range φ ↔ p ∈ Set.range ψ := by
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨a | a, rfl⟩ := h.2 p
    exacts [absurd ⟨a, rfl⟩ hp, ⟨a, rfl⟩]
  · rintro ⟨b, rfl⟩ ⟨a, ha⟩
    exact Sum.inl_ne_inr (h.1 (a₁ := Sum.inl a) (a₂ := Sum.inr b) ha)

/-- The operators of the first part. -/
theorem amp_halves (x : GroupL2 (Finset S) →L[ℂ] GroupL2 (Finset S)) :
    amp (halves h) x = amp (split φ (injective_left h.1)) x := by
  refine ext_entry fun s t => ?_
  rw [entry_amp, entry_amp_split, halves_symm, halves_symm]
  exact if_congr (agree_iff_pull_eq (injective_right h.1) (notMem_range_left_iff h) s t).symm rfl rfl

/-- The operators of the second part. -/
theorem amp_prodComm_halves (x : GroupL2 (Finset S') →L[ℂ] GroupL2 (Finset S')) :
    amp ((Equiv.prodComm _ _).trans (halves h)) x = amp (split ψ (injective_right h.1)) x := by
  refine ext_entry fun s t => ?_
  rw [entry_amp, entry_amp_split]
  simp only [Equiv.symm_trans_apply, halves_symm]
  exact if_congr (agree_iff_pull_eq (injective_left h.1)
    (fun p => not_iff_comm.1 (notMem_range_left_iff h p)) s t).symm rfl rfl

/-- Square-summable matrices as vectors of the whole. -/
def unitary : GroupL2 (Finset S × Finset S') ≃ₗᵢ[ℂ] GroupL2 (Finset T) :=
  (splitting (Equiv.refl _)).symm.trans (splitting (halves h))

theorem unitary_pairing (u : GroupL2 (Finset S)) (v : GroupL2 (Finset S')) :
    unitary h (pairing (Equiv.refl _) u v) = pairing (halves h) u v := by
  show splitting _ ((splitting _).symm _) = _
  rw [← splitting_tensorVector, LinearIsometryEquiv.symm_apply_apply, splitting_tensorVector]

/-- The matrices multiply from the left by the operators of the first part. -/
theorem unitary_amp (x : GroupL2 (Finset S) →L[ℂ] GroupL2 (Finset S))
    (ξ : GroupL2 (Finset S × Finset S')) :
    unitary h (amp (Equiv.refl _) x ξ) = amp (split φ (injective_left h.1)) x (unitary h ξ) := by
  rw [← amp_halves h]
  refine DFunLike.congr_fun (f := (unitary h : _ →L[ℂ] _) ∘L amp (Equiv.refl _) x)
    (g := amp (halves h) x ∘L (unitary h : _ →L[ℂ] _))
    (ContinuousLinearMap.ext_on (dense_span_pairing (Equiv.refl _)) ?_) ξ
  rintro _ ⟨⟨u, v⟩, rfl⟩
  show unitary h (amp _ x (pairing _ u v)) = amp _ x (unitary h (pairing _ u v))
  rw [amp_pairing, unitary_pairing, unitary_pairing, amp_pairing]

end Halves

section Diagonal

variable {S T : Type} {φ ψ : S → T} (h : Function.Bijective (Sum.elim φ ψ))

/-- The matrices multiply from the right by the transposed operators of the second part. -/
theorem unitary_amp_prodComm (x : GroupL2 (Finset S) →L[ℂ] GroupL2 (Finset S))
    (ξ : GroupL2 (Finset S × Finset S)) :
    unitary h (amp (Equiv.prodComm _ _) x ξ) =
      amp (split ψ (injective_right h.1)) x (unitary h ξ) := by
  rw [← amp_prodComm_halves h]
  refine DFunLike.congr_fun (f := (unitary h : _ →L[ℂ] _) ∘L amp (Equiv.prodComm _ _) x)
    (g := amp ((Equiv.prodComm _ _).trans (halves h)) x ∘L (unitary h : _ →L[ℂ] _))
    (ContinuousLinearMap.ext_on (dense_span_pairing (Equiv.refl _)) ?_) ξ
  rintro _ ⟨⟨u, v⟩, rfl⟩
  have hp : ∀ a b, pairing (halves h) a b = pairing ((Equiv.prodComm _ _).trans (halves h)) b a :=
    fun a b => lp.ext (funext fun _ => mul_comm _ _)
  show unitary h (amp _ x (pairing _ u v)) = amp _ x (unitary h (pairing _ u v))
  rw [amp_prodComm_pairing, unitary_pairing, unitary_pairing, hp, hp, amp_pairing]

end Diagonal

/-! ### A common site -/

/-- Taking a common point away and putting it in do not commute. -/
theorem exists_amp_mul_ne {S S' T : Type} {φ : S → T} (hφ : Function.Injective φ) {ψ : S' → T}
    (hψ : Function.Injective ψ) {a : S} {b : S'} (h : φ a = ψ b) :
    ∃ x y, amp (split φ hφ) x * amp (split ψ hψ) y ≠ amp (split ψ hψ) y * amp (split φ hφ) x := by
  refine ⟨InnerProductSpace.rankOne ℂ (delta ∅) (delta {a}),
    InnerProductSpace.rankOne ℂ (delta {b}) (delta ∅), fun he => ?_⟩
  have h0 : ∀ {R : Type} (χ : R → T) (hχ : Function.Injective χ), split χ hχ (∅, ∅) = ∅ :=
    fun χ hχ => by simp [split]
  have h1 : ∀ {R : Type} (χ : R → T) (hχ : Function.Injective χ) (r : R),
      split χ hχ ({r}, ∅) = {χ r} := fun χ hχ r => by simp [split]
  have hy : amp (split ψ hψ) (InnerProductSpace.rankOne ℂ (delta {b}) (delta ∅)) (delta ∅) =
      delta {φ a} := by
    rw [← h0 ψ hψ, ← pairing_delta, amp_pairing, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, norm_delta, h, ← h1 ψ hψ, ← pairing_delta]
    simp
  have hx : amp (split φ hφ) (InnerProductSpace.rankOne ℂ (delta ∅) (delta {a})) (delta {φ a}) =
      delta ∅ := by
    rw [← h1 φ hφ, ← pairing_delta, amp_pairing, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, norm_delta, ← h0 φ hφ, ← pairing_delta]
    simp
  have hx' : amp (split φ hφ) (InnerProductSpace.rankOne ℂ (delta ∅) (delta {a})) (delta ∅) =
      0 := by
    rw [← h0 φ hφ, ← pairing_delta, amp_pairing, InnerProductSpace.rankOne_apply,
      inner_delta_left, delta_apply_ne (Finset.singleton_ne_empty a)]
    simp
  have h2 := DFunLike.congr_fun he (delta ∅)
  change amp (split φ hφ) _ (amp (split ψ hψ) _ _) = amp (split ψ hψ) _ (amp (split φ hφ) _ _) at h2
  rw [hy, hx, hx', map_zero] at h2
  have h3 := norm_delta (∅ : Finset T)
  rw [h2, norm_zero] at h3
  exact zero_ne_one h3

/-- The algebras of two intervals with a common site do not commute. -/
theorem not_commute (hJ : J.hi - J.lo < 4) (hK : K.hi - K.lo < 4) {p : Site J} {q : Site K}
    (h : place J c p = place K d q) : ¬ ∀ x y, Commute (act hJ c x) (act hK d y) := fun hc => by
  obtain ⟨x, y, hxy⟩ := exists_amp_mul_ne (place_injective hJ c) (place_injective hK d) h
  exact hxy (hc ⟨x, mem_allOperators x⟩ ⟨y, mem_allOperators y⟩)

/-- The right side of a point of an interval. -/
def rightSide {t : ℝ} (h : K.lo ≤ t) (h' : t < K.hi) : Site K :=
  ⟨(⟨t, h, h'.le⟩, true), fun _ => h', nofun⟩

end FurtherNotions.PairSector
