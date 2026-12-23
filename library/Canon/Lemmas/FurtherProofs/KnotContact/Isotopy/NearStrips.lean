/-
Strips of small energy in cobordisms near the trivial one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LinkChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmallStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LimitActions
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LimitTargets

/-!
# Strips of small energy in cobordisms near the trivial one

A disc with one letter that is hardly shorter than the chord at infinity has little energy.  So on
the cone of the limit it is near translates of the cylinder over one chord.

## Main results

* `KnotContact.IsNearTrivial.exists_isNearTranslate`: all strips of small energy.
* `KnotContact.IsNearTrivial.eventually_isNearTranslate`: strips between chords whose lengths have
  one limit.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)}
  {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ}
  {𝒯 : Set Target} {R : ℝ}

/-- **Strips of small energy** are near the cylinder over a chord of the limit. -/
theorem IsNearTrivial.exists_isNearTranslate (h : IsNearTrivial C R J₀)
    (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (hfin : Finite (LinkChord K₀ p₀)) (hJ₀ : IsCylindrical J₀) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ (D : (C n).Disc) (a : LinkChord (K' n) (p' n))
      (b : LinkChord (K n) (p n)), D.IsStrip a b → ℓ ≤ b.length → κ n * a.length ≤ b.length + δ →
        ∃ c : Chord (conormalCone K₀ ∪ fibreCone p₀), ∀ i, ∀ t > 0,
          IsNearTranslate ((chordCylinders _).map (c, false)) η
            (fun z => cotangentLift (φ n).symm (D.toFun z)) (D.puncture i) t (2 * t) := by
  by_contra! H
  obtain ⟨ν, hν, H⟩ := extraction_forall_of_frequently (P := fun m n =>
    ∃ (D : (C n).Disc) (a : LinkChord (K' n) (p' n)) (b : LinkChord (K n) (p n)), D.IsStrip a b ∧
      ℓ ≤ b.length ∧ κ n * a.length ≤ b.length + 1 / ((m : ℝ) + 1) ∧
        ∀ c : Chord (conormalCone K₀ ∪ fibreCone p₀), ∃ i, ∃ t > 0,
          ¬IsNearTranslate ((chordCylinders _).map (c, false)) η
            (fun z => cotangentLift (φ n).symm (D.toFun z)) (D.puncture i) t (2 * t))
    fun m => H _ Nat.one_div_pos_of_nat
  choose D a b hD hb hδ hne using H
  obtain ⟨R', hR'⟩ := h.exists_isBoundedCurve hC
  have hL := isLagrangianCone_union h₀
  -- the puncture
  set i : ∀ m, Fin (D m).arity := fun m => ⟨0, (hD m).2.1.symm ▸ one_pos⟩
  have hi (m : ℕ) (j : Fin (D m).arity) : j = i m :=
    Fin.ext (Nat.lt_one_iff.1 (j.2.trans_eq (hD m).2.1))
  have hset (m : ℕ) : {z : ℂ | ∀ j, z ≠ (D m).puncture j} = {((D m).puncture (i m) : ℂ)}ᶜ := by
    ext z
    exact ⟨fun h => h (i m), fun h j => hi m j ▸ h⟩
  -- the discs with their puncture at the origin
  set v : ℕ → ℂ → Phase := fun m z =>
    cotangentLift (φ (ν m)).symm ((D m).toFun ((D m).puncture (i m) + z)) with hvdef
  have hone (x : Phase) : scaleFibre 1 x = x := by simp [scaleFibre]
  have hpre (q : ℝ) : (fun z : ℂ => (q + z : ℂ)) ⁻¹' {(q : ℂ)}ᶜ = {0}ᶜ := by
    ext z
    simp
  have hv (m : ℕ) : IsBoundedCurve (limitTarget C φ f (ν m)) (conormalCone K₀ ∪ fibreCone p₀) R'
      upperHalf {0}ᶜ (v m) := by
    have h1 := (hset m ▸ hR' _ (D m)).comp_affine hC.isFamily hL (hC.mem (ν m)) one_pos
      ((D m).puncture (i m)) one_pos
    simp only [hone, inv_one, Target.scale_one, Complex.ofReal_one, one_mul, hpre] at h1
    exact h1
  have hE (m : ℕ) : (limitTarget C φ f (ν m)).energy upperHalf {0}ᶜ (v m) ≤
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    have h1 := (hC.energy_disc h₀ (hR' _ (D m)) (hD m).2.2).2
    have h2 := Target.energy_comp_affine hC.isFamily (hC.mem (ν m)) (hR' _ (D m)).toIsCurve one_pos
      ((D m).puncture (i m)) one_pos
    simp only [hone, inv_one, Target.scale_one, Complex.ofReal_one, one_mul, hpre, hset] at h2
    rw [hset, ← h2] at h1
    refine h1.trans_le (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, (hD m).2.1, one_smul, (hD m).1]
    linarith [hδ m]
  have hA (m : ℕ) : Tendsto ((limitTarget C φ f (ν m)).halfAction (v m) 0) (𝓝[>] 0)
      (𝓝 (b m).length) := by
    refine (hC.tendsto_halfAction_puncture (D m) ((hD m).2.2 (i m))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h1 := Target.halfAction_comp_affine (T := limitTarget C φ f (ν m))
      (u := fun z => cotangentLift (φ (ν m)).symm ((D m).toFun z)) one_pos hr
      ((D m).puncture (i m)) 0
    simp only [Complex.ofReal_one, one_mul, mul_zero, add_zero] at h1
    exact h1.symm
  have hlim (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) :
      TendstoTarget (fun m => (limitTarget C φ f (ν m)).scale (s m)) ⟨J₀, fun x => ‖x.2‖⁻¹⟩ := by
    have h1 := hC.tendsto (Function.extend ν s 1) fun n => by
      by_cases hn : ∃ k, ν k = n
      · obtain ⟨k, rfl⟩ := hn
        rw [hν.injective.extend_apply]
        exact hs k
      · rw [Function.extend_apply' _ _ _ hn]
        exact one_pos
    have h2 := h1.1.comp hν.tendsto_atTop
    have h3 := h1.2.comp hν.tendsto_atTop
    simp only [hν.injective.extend_apply] at h2 h3
    exact ⟨h2, h3⟩
  have hE0 : Tendsto (fun m => (limitTarget C φ f (ν m)).energy upperHalf {0}ᶜ (v m)) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hE
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, c, hc⟩ := (hC.isFamily.eventually_isNearTranslate hJ₀ hL (.of_equiv _ Chord.linkEquiv)
    (fun m => hC.mem (ν m)) hlim hv hℓ (fun m => ⟨_, hb m, hA m⟩) hE0 hη).exists
  obtain ⟨j, t, ht, hj⟩ := hne m c
  obtain ⟨s, hs, h1⟩ := hc t ht
  refine hj ⟨s, hs, fun z hz h2 h3 => ?_⟩
  rw [hi m j] at h2 h3 ⊢
  have h4 := h1 (z - (D m).puncture (i m)) (by simpa [upperHalf] using hz) (by simpa using h2)
    (by simpa using h3)
  simpa [hvdef] using h4

/-- Strips between chords whose lengths have one limit are near the cylinder over a chord. -/
theorem IsNearTrivial.eventually_isNearTranslate (h : IsNearTrivial C R J₀)
    (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (hfin : Finite (LinkChord K₀ p₀)) (hJ₀ : IsCylindrical J₀)
    {a : ∀ n, LinkChord (K' n) (p' n)} {b : ∀ n, LinkChord (K n) (p n)} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ha : Tendsto (fun n => (a n).length) atTop (𝓝 ℓ))
    (hb : Tendsto (fun n => (b n).length) atTop (𝓝 ℓ)) {D : ∀ n, (C n).Disc}
    (hD : ∀ n, (D n).IsStrip (a n) (b n)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ c : Chord (conormalCone K₀ ∪ fibreCone p₀), ∀ i, ∀ t > 0,
      IsNearTranslate ((chordCylinders _).map (c, false)) η
        (fun z => cotangentLift (φ n).symm ((D n).toFun z)) ((D n).puncture i) t (2 * t) := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_isNearTranslate hC h₀ hfin hJ₀ (half_pos hℓ) hη
  have h2 := (hC.tendsto_factor.mul ha).sub hb
  rw [one_mul, sub_self] at h2
  filter_upwards [h1, hb.eventually_const_le (half_lt_self hℓ), h2.eventually_le_const hδ]
    with n h1 h3 h4 using h1 _ _ _ (hD n) h3 (by linarith)

end KnotContact

end
