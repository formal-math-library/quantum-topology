/-
Changes of framings whose phases have given jumps, one after the other.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseElement
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseQuotient
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Spirals
import Canon.Lemmas.FieldTheoryResults.Kuperberg.ObjectTwisted

/-!
# Changes of framings with given jumps

A Heegaard diagram presents many framings. One is led to others by twists along the discs of the
circles and by spirals at the base points of the circles. In each case the element of the diagram
and the number of the framing change by one power. So this holds for the composites of these
changes, and their jumps are added.

## Main definitions

* `HasTwists P o h α β χ a b s r l u`: every framing has a change with the jumps `s`, `r`, `l`, `u`.

## Main results

* `HasJumps.mul`: the jumps of a product.
* `HasTwists.add`: composites of such changes.
* `HasTwists.of_single`: single twists and spirals are enough.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open AdditionalLemmas.Hennings (qUnit)
open scoped Manifold ContDiff Topology Quaternion Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {h : M → ℝ} {g : ℕ} {α β : Fin g → Circle → M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {a b : Fin g → M → ℝ} {f T : M → ℍ[ℝ]}
  {s r l u s' r' l' u' : Fin g → ℤ} {J : Set ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The phases of the constant change have no jumps. -/
theorem hasJumps_one (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) :
    HasJumps F h α β χ a b (fun _ => 1) 0 0 0 0 {0} := by
  have key : ∀ m : VecThree, ‖m‖ = 1 → m 0 ≠ -1 → IsAngle (phase 1 m).re (phase 1 m).im 0 :=
    fun m hm h0 => by
      have h1 := norm_sq_three m
      rw [hm] at h1
      have h2 : 0 < 1 + m 0 := by
        refine lt_of_le_of_ne ?_ fun h3 => h0 (by linarith)
        nlinarith [sq_nonneg (m 1), sq_nonneg (m 2)]
      simpa [phase_one, IsAngle] using h2
  refine ⟨0, 0, ⟨continuousOn_const, continuousOn_const, fun p hp h0 => ?_, fun p hp h0 => ?_⟩,
    fun _ _ _ => ⟨rfl, rfl⟩, fun i => by simp, fun j => by simp⟩
  · simpa using key _ (norm_unitNormal (hreg p hp)) h0
  · simpa using key _ (by rw [norm_neg, norm_unitNormal (hreg p hp)])
      fun h1 => h0 (by simpa using h1)

/-- **The jumps of a product.** -/
theorem HasJumps.mul (hT : HasJumps F h α β χ a b T s r l u {0})
    (hf : HasJumps G h α β χ a b f s' r' l' u' J) (hT1 : ∀ p, Quaternion.normSq (T p) = 1)
    (hG : ∀ p v, G p v = F p (rotor (T p) v)) (hF : IsLooselyPresented o F h α β χ)
    (hGp : IsLooselyPresented o G h α β χ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) :
    HasJumps F h α β χ a b (fun p => T p * f p) (s + s') (r + r') (l + l') (u + u') J := by
  have h1 := (hasJumps_one hreg).quotient hT hT1 hG hF hGp hh hreg
  have h2 : ∀ p v, F p v = G p (rotor (star (T p) * 1) v) := fun p v => by
    rw [hG, mul_one, ← rotor_mul_apply, Quaternion.self_mul_star, hT1, Quaternion.coe_one,
      rotor_one]
    rfl
  have h3 : ∀ p, Quaternion.normSq (star (T p) * 1) = 1 := fun p => by
    rw [mul_one, Quaternion.normSq_star, hT1]
  have h4 := hf.quotient h1 h3 h2 hGp hF hh fun p hp h0 => hreg p hp (by
    rw [gradVec_of_rotor (h3 p) (h2 p), h0, map_zero])
  convert h4 using 1
  · simp
  all_goals abel

variable [T2Space M] {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {w : End (𝟙_ C)}

/-- The surface of a framed diagram is regular. -/
theorem IsLooseElement.gradVec_ne_zero (hF : IsLooseElement P o F h α β χ w) (p : M)
    (hp : h p = 0) : gradVec F h p ≠ 0 := fun h0 => by
  obtain ⟨-, _, _, _, _, _, _, hc, -⟩ := hF
  obtain ⟨i, hi⟩ := hc.regular p hp
  exact hi (by rw [← gradVec_apply, h0, PiLp.zero_apply])

/-- Every framing which is loosely presented by the diagram `(α, β)` can be turned by unit
quaternions whose phases have the jumps `s`, `r`, `l` and `u`, so that the new framing is also
loosely presented, and the element of the diagram and the number of the framing change by the same
power. -/
def HasTwists {L : C} (P : TypedIntegrals H L) (o : Manifold.Orientation (𝓡 3) M) (h : M → ℝ)
    {g : ℕ} (α β : Fin g → Circle → M) (χ : VecThree → M) (a b : Fin g → M → ℝ)
    (s r l u : Fin g → ℤ) : Prop :=
  ∀ (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (w : End (𝟙_ C)) (p : ℝ),
    IsLooseElement P o F h α β χ w → HasFramingNumber o F p →
      ∃ (T : M → ℍ[ℝ]) (F₁ : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (e : ℤ),
        Continuous T ∧ (∀ p, Quaternion.normSq (T p) = 1) ∧ (∀ p ∈ startSet χ, T p = 1) ∧
        (∀ p v, F₁ p v = F p (rotor (T p) v)) ∧ HasJumps F h α β χ a b T s r l u {0} ∧
        IsLooseElement P o F₁ h α β χ (((qUnit P ^ e : (End (𝟙_ C))ˣ) : End (𝟙_ C)) * w) ∧
        HasFramingNumber o F₁ (p + 4 * e)

/-- The constant change. -/
theorem HasTwists.zero : HasTwists P o h α β χ a b 0 0 0 0 := fun F w p hF hp =>
  ⟨fun _ => 1, F, 0, continuous_const, fun _ => map_one _, fun _ _ => rfl, fun p v => by
    rw [rotor_one]; rfl, hasJumps_one hF.gradVec_ne_zero, by simpa using hF, by simpa using hp⟩

/-- **Composites of changes.** -/
theorem HasTwists.add (h₁ : HasTwists P o h α β χ a b s r l u)
    (h₂ : HasTwists P o h α β χ a b s' r' l' u') :
    HasTwists P o h α β χ a b (s + s') (r + r') (l + l') (u + u') := by
  intro F w p hF hp
  obtain ⟨T, G, e, hT, hT1, hTχ, hG, hJ, hGe, hGp⟩ := h₁ F w p hF hp
  obtain ⟨T', G', e', hT', hT1', hTχ', hG', hJ', hGe', hGp'⟩ := h₂ G _ _ hGe hGp
  obtain ⟨-, _, _, _, _, _, _, hc, -⟩ := id hF
  refine ⟨fun p => T p * T' p, G', e' + e, hT.mul hT', fun p => by rw [map_mul, hT1, hT1', mul_one],
    fun p hp => by simp only [hTχ p hp, hTχ' p hp, mul_one], fun p v => by
      rw [hG', hG, rotor_mul_apply], hJ.mul hJ' hT1 hG hF.1 hGe.1 hc.contMDiff hF.gradVec_ne_zero,
    ?_, ?_⟩
  · rwa [zpow_add, Units.val_mul, mul_assoc]
  · convert hGp' using 1
    push_cast
    ring

/-- **Single twists and spirals are enough.** -/
theorem HasTwists.of_single
    (hs : ∀ i, ∀ σ : ℤ, σ = 1 ∨ σ = -1 → HasTwists P o h α β χ a b (Pi.single i σ) 0 0 0)
    (hr : ∀ i, ∀ σ : ℤ, σ = 1 ∨ σ = -1 → HasTwists P o h α β χ a b 0 (Pi.single i σ) 0 0)
    (hl : ∀ i, ∀ σ : ℤ, σ = 1 ∨ σ = -1 → HasTwists P o h α β χ a b 0 0 (Pi.single i σ) 0)
    (hu : ∀ i, ∀ σ : ℤ, σ = 1 ∨ σ = -1 → HasTwists P o h α β χ a b 0 0 0 (Pi.single i σ))
    (s r l u : Fin g → ℤ) : HasTwists P o h α β χ a b s r l u := by
  have h1 := forall_of_add_of_single (Q := fun s => HasTwists P o h α β χ a b s 0 0 0) .zero
    (fun x y hx hy => by simpa using HasTwists.add hx hy) hs s
  have h2 := forall_of_add_of_single (Q := fun r => HasTwists P o h α β χ a b 0 r 0 0) .zero
    (fun x y hx hy => by simpa using HasTwists.add hx hy) hr r
  have h3 := forall_of_add_of_single (Q := fun l => HasTwists P o h α β χ a b 0 0 l 0) .zero
    (fun x y hx hy => by simpa using HasTwists.add hx hy) hl l
  have h4 := forall_of_add_of_single (Q := fun u => HasTwists P o h α β χ a b 0 0 0 u) .zero
    (fun x y hx hy => by simpa using HasTwists.add hx hy) hu u
  simpa using ((h1.add h2).add h3).add h4

end FurtherProofs.KuperbergFramed
