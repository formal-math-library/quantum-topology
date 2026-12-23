/-
Discs of a setting with one puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TrivialCluster
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Unique

/-!
# Discs with one puncture

A disc of a setting with one finite puncture has at most the action there that it has at infinity.
If the two actions are equal, the two ends have the same cylinder.

## Main results

* `KnotContact.Compactness.IsEndDisc.eq_of_action_eq`
* `KnotContact.Compactness.IsEndDisc.sum_action_lt`
-/

open Set

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target}
  {c : ι} {w : ℂ → Phase}

/-- A disc of a setting with one puncture and the same action at its two ends has the same cylinder
there. -/
theorem IsEndDisc.eq_of_action_eq {b : Fin 1 → ℝ} {e : Fin 1 → ι} (h : IsSetting 𝒯 L R V)
    (hT : T ∈ 𝒯) (hw : IsEndDisc T L R V b c e w) (he : V.action (e 0) = V.action c) : e 0 = c := by
  obtain ⟨-, Z, e', hZ, he', hw⟩ := hw
  obtain rfl : Z = Finset.univ.image b := Finset.coe_injective (by
    rw [← hZ, Finset.coe_image, Finset.coe_univ, image_univ])
  obtain ⟨ρ, r, hcl, -⟩ := IsCluster.of_isDisc (𝒯 := 𝒯) (T := fun _ => T) (fun _ => hT)
    (fun _ => Subsingleton.strictMono b) (fun _ => he') fun _ => hw
  obtain ⟨n, hn⟩ := (hcl.eventually_isNearTranslate h (i := 0) (fun j => Subsingleton.elim _ _) he
    one_pos).exists
  exact hn.1

/-- A disc with one puncture has less action there than at infinity if the cylinders differ. -/
theorem IsEndDisc.sum_action_lt (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {k : ℕ} {b : Fin k → ℝ}
    {e : Fin k → ι} (hw : IsEndDisc T L R V b c e w) (hk : k = 1) (hne : ∀ i, e i ≠ c) :
    ∑ i, V.action (e i) < V.action c := by
  subst hk
  exact (hw.sum_action_le h hT).lt_of_ne fun h1 => hne 0 (hw.eq_of_action_eq h hT (by simpa using h1))

end KnotContact.Compactness
