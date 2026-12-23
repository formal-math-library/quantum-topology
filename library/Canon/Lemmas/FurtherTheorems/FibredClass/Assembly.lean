/-
A surface homeomorphism whose lift rises everywhere, from its growth on the pieces.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.CollarGrowth
import Canon.Lemmas.FurtherTheorems.FibredClass.Return

/-!
# Growth on a space that is cut into pieces

A homeomorphism of a compact space permutes disjoint collars and the pieces between them.  If the
height on a covering grows on each piece whenever the first return to one piece of each cycle is a
given one, then an isotopic homeomorphism has a lift such that some power of it raises every point.

## Main definition

* `FurtherTheorems.FibredClass.levelPreserving κ`: the homeomorphisms that keep the level circles.

## Main results

* `FurtherTheorems.FibredClass.exists_forall_abs_le_of_invariant`: invariant functions are bounded.
* `FurtherTheorems.FibredClass.exists_forall_lt_iterate`: the homeomorphism that raises every point.
-/

open Set Function
open Homeomorph (IsotopicThrough)

namespace FurtherTheorems.FibredClass

variable {S E Γ J K : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {q : E → S}

/-- The homeomorphisms that carry each level circle of the annuli `κ j` onto itself. -/
def levelPreserving (κ : J → unitInterval × Circle → S) : Subgroup (S ≃ₜ S) where
  carrier := {e | ∀ j r, e '' (κ j '' ({r} ×ˢ univ)) = κ j '' ({r} ×ˢ univ)}
  one_mem' _ _ := image_id _
  mul_mem' {e f} he hf j r := (image_comp e f _).trans <| by rw [hf, he]
  inv_mem' {e} he j r := by
    conv_lhs => rw [← he j r]
    exact e.toEquiv.symm_image_image _

/-- A continuous function on a quotient covering of a compact space is bounded if the group keeps
it. -/
theorem exists_forall_abs_le_of_invariant [CompactSpace S] (hq : IsQuotientCoveringMap q Γ)
    {f : E → ℝ} (hf : Continuous f) (hΓ : ∀ (γ : Γ) x, f (γ • x) = f x) :
    ∃ D, 0 ≤ D ∧ ∀ x, |f x| ≤ D := by
  have hg : ∀ x, f (surjInv hq.surjective (q x)) = f x := fun x => by
    obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.1 (surjInv_eq hq.surjective (q x))
    rw [← hγ]
    exact hΓ γ x
  have hc : Continuous fun s => f (surjInv hq.surjective s) :=
    hq.toIsQuotientMap.continuous_iff.2 (hf.congr fun x => (hg x).symm)
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max D 0, le_max_right _ _, fun x => le_max_of_le_left (hg x ▸ hD (q x) (mem_univ _))⟩

omit [TopologicalSpace E] in
/-- Growth on one piece of a cycle is growth on all of them. -/
theorem exists_forall_add_le_of_iterate {P : E → E} {h : E → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x, |h (P x) - h x| ≤ D) {A B : Set E} {i : ℕ} (hAB : MapsTo P^[i] A B) {c C : ℝ}
    (hc : 0 < c) (hB : ∀ x ∈ B, ∀ n : ℕ, h x + c * n ≤ h (P^[n] x) + C) :
    ∃ C', ∀ x ∈ A, ∀ n : ℕ, h x + c * n ≤ h (P^[n] x) + C' := by
  have h1 : ∀ (n : ℕ) x, h x ≤ h (P^[n] x) + n * D := fun n x => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      push_cast
      linarith [(abs_le.1 (hD (P^[n] x))).1]
  refine ⟨|C| + i * D + c * i, fun x hx n => ?_⟩
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_total i n with hin | hni
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hin
    rw [iterate_add_apply]
    have h2 := hB _ (hAB hx) m
    push_cast
    nlinarith [h1 i x, le_abs_self C]
  · have h2 : (n : ℝ) ≤ i := Nat.cast_le.2 hni
    nlinarith [h1 n x, abs_nonneg C]

/-- **Growth everywhere from growth on the pieces.**  Let `p` permute the disjoint collars `κ j` of
a compact space, with their level circles, and the pieces `Q k` between them, and let `P` be a lift
of `p` to a quotient covering.  For each piece let `r k` be isotopic to the first return of `p`.  If
the height `h` grows at a positive rate over each piece for which the first return is `r k`, then a
homeomorphism isotopic to `P` has a power that raises every point. -/
theorem exists_forall_lt_iterate [T2Space S] [CompactSpace S] [Finite J] [Finite K]
    {κ : J → unitInterval × Circle → S} (hκ : IsCollarFamily κ) {Q : K → Set S}
    (hQ : ∀ k, IsClosed (Q k)) (hd : Pairwise (Disjoint on Q))
    (hQκ : ∀ x, (∀ j, x ∉ κ j '' (Ioo 0 1 ×ˢ univ)) → ∃ k, x ∈ Q k)
    (hq : IsQuotientCoveringMap q Γ) {p : S ≃ₜ S} {P : E ≃ₜ E} (hP : P ∈ equivariantHomeo Γ E)
    (hPq : ∀ x, q (P x) = p (q x)) {σ : Equiv.Perm K} (hpQ : ∀ k, MapsTo p (Q k) (Q (σ k)))
    {ρ : Equiv.Perm J} {τ : J → unitInterval ≃ₜ unitInterval}
    (hτ : ∀ j, τ j = .refl _ ∨ τ j = unitInterval.symmHomeomorph)
    (hp : ∀ j r, p '' (κ j '' ({r} ×ˢ univ)) = κ (ρ j) '' ({τ j r} ×ˢ univ))
    (hext : ∀ e : ↥(⋃ k, Q k) ≃ₜ ↥(⋃ k, Q k), IsotopicThrough ⊤ e 1 →
      ∃ e' : S ≃ₜ S, IsotopicThrough (levelPreserving κ) e' 1 ∧ ∀ x : ↥(⋃ k, Q k), e' x = e x)
    {g r : ∀ k, Q k ≃ₜ Q k} (hg : ∀ k (x : Q k), (g k x : S) = p^[minimalPeriod σ k] x)
    (hr : ∀ k, IsotopicThrough ⊤ (r k) (g k))
    {h : E → ℝ} (hh : Continuous h) {v : Γ → ℝ} (hv : ∀ γ x, h (γ • x) = h x + v γ)
    (hgrow : ∀ (p' : S ≃ₜ S) (P' : E ≃ₜ E), IsotopicThrough (equivariantHomeo Γ E) P P' →
      (∀ x, q (P' x) = p' (q x)) → (∀ k, MapsTo p' (Q k) (Q (σ k))) →
      ∀ k, (∀ x : Q k, p'^[minimalPeriod σ k] x = r k x) →
        ∃ c > 0, ∃ C, ∀ x, q x ∈ Q k → ∀ n : ℕ, h x + c * n ≤ h (P'^[n] x) + C) :
    ∃ P' : E ≃ₜ E, IsotopicThrough (equivariantHomeo Γ E) P P' ∧
      ∃ n : ℕ, ∀ x, h x < h (P'^[n] x) := by
  obtain ⟨e, he, heQ, her⟩ := exists_return hQ hd hpQ hext hg hr
  have he' : IsotopicThrough ⊤ p (e * p) := by
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 he
    have h2 : IsotopicThrough ⊤ e 1 := Homeomorph.isotopicThrough_iff.2
      ⟨F, h0, h1, fun t => (hF t).imp fun k hk => ⟨Subgroup.mem_top _, hk.2⟩⟩
    simpa using h2.symm.mul (.refl (Subgroup.mem_top p))
  obtain ⟨P₂, hP₂, hq₂⟩ := exists_isotopicThrough_lift hq he' hP hPq
  have hmaps : ∀ k, MapsTo (e * p : S ≃ₜ S) (Q k) (Q (σ k)) := fun k x hx => heQ _ (hpQ k hx)
  -- growth over the pieces
  have hΓ₂ := hP₂.mem_right
  obtain ⟨D, hD0, hD⟩ := exists_forall_abs_le_of_invariant hq (f := fun x => h (P₂ x) - h x)
    (by fun_prop) fun γ x => by rw [hΓ₂, hv, hv]; ring
  have hpiece : ∀ k, ∃ c > 0, ∃ C, ∀ x, q x ∈ Q k → ∀ n : ℕ, h x + c * n ≤ h (P₂^[n] x) + C :=
    fun k => by
      obtain ⟨l, hkl, hl⟩ := her k
      obtain ⟨c, hc, C, hC⟩ := hgrow (e * p) P₂ hP₂ hq₂ hmaps l hl
      obtain ⟨i, hi⟩ := hkl.exists_nat_pow_eq
      refine ⟨c, hc, exists_forall_add_le_of_iterate hD0 hD (A := q ⁻¹' Q k) (B := q ⁻¹' Q l)
        (i := i) ?_ hc hC⟩
      have h1 : ∀ i : ℕ, MapsTo P₂^[i] (q ⁻¹' Q k) (q ⁻¹' Q ((σ ^ i) k)) := fun i => by
        induction i with
        | zero => exact mapsTo_id _
        | succ i ih =>
          intro x hx
          rw [iterate_succ_apply', mem_preimage, hq₂, pow_succ']
          exact hmaps _ (ih hx)
      exact hi ▸ h1 i
  choose c hc C hC using hpiece
  obtain ⟨c₀, hc₀, hcc⟩ : ∃ c₀ > 0, ∀ k, c₀ ≤ c k := by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option K => o.elim 1 c
    refine ⟨_, ?_, fun k => ho (some k)⟩
    cases o
    exacts [one_pos, hc _]
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, ∀ k, C k ≤ C₀ :=
    (finite_range C).bddAbove.imp fun C₀ h k => h (mem_range_self k)
  -- the collars
  obtain ⟨p₃, P₃, -, hP₃, -, C₁, hC₁⟩ := hκ.exists_growth hq (e * p) (σ := ρ) hτ
    (fun j r => (image_comp e p _).trans (hp j r ▸ he.mem_left (ρ j) (τ j r))) hΓ₂ hq₂ hh hv
  obtain ⟨n, hn⟩ := exists_nat_gt ((C₀ + 2 * C₁) / c₀)
  refine ⟨P₃, hP₂.trans hP₃, n, fun x => ?_⟩
  obtain ⟨x₀, hx₀, h1, h2⟩ := hC₁ x
  obtain ⟨k, hk⟩ := hQκ _ hx₀
  have h3 := hC k x₀ hk n
  have h4 := mul_le_mul_of_nonneg_right (hcc k) (Nat.cast_nonneg (α := ℝ) n)
  rw [div_lt_iff₀ hc₀] at hn
  linarith [h2 n, hC₀ k]

end FurtherTheorems.FibredClass
