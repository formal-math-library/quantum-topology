/-
Numbers of trajectories modulo two as numbers of orbits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylinderFamily
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Orbits

/-!
# Trajectories modulo two

Regular data on a closed three-orbifold have instanton homology modulo two.  The differential counts
the trajectories of index one which start at a given critical connection, up to translation in time.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.orbits`: the trajectories up to translation.
* `FurtherProofs.Orbifold.SliceDatum.IsRegularModTwo`: data for which they can be counted.
* `FurtherProofs.Orbifold.SliceDatum.IsRegularModTwo.slice`: the slice with these numbers.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsRegularModTwo.finite_orbits`: they are finite in number.
* `FurtherProofs.Orbifold.SliceDatum.IsRegularModTwo.isCountModTwo`: their numbers modulo two.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

/-- Two maps with the same fibres have images of the same size. -/
private theorem encard_image_eq {α β γ : Type*} {f : α → β} {g : α → γ} {S : Set α}
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ g a = g b) : (f '' S).encard = (g '' S).encard := by
  obtain ⟨T, hT, hf⟩ := exists_subset_bijOn S f
  have hg : BijOn g T (g '' S) := by
    refine ⟨fun a ha => ⟨a, hT ha, rfl⟩, fun a ha b hb hab => hf.injOn ha hb
      ((h a (hT ha) b (hT hb)).2 hab), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := hf.surjOn ⟨a, ha, rfl⟩
    exact ⟨b, hb, (h b (hT hb) a ha).1 hab⟩
  rw [← hf.image_eq, ← hg.image_eq, hf.injOn.encard_image, hg.injOn.encard_image]

/-- The number of elements as a sum of signs. -/
private theorem signedSum_eq_ncard {α : Type*} {S : Set α} (hS : S.Finite) :
    InstantonFloer.Closed.signedSum S (fun _ σ => σ = 1) = S.ncard := by
  have h : ∃! σ : ℤ, σ = 1 := ⟨1, rfl, fun _ h => h⟩
  rw [← finsum_one, Nat.cast_finsum_mem hS]
  exact finsum_mem_congr rfl fun x _ => (dif_pos h).trans (h.choose_spec.1.trans Nat.cast_one.symm)

variable (N : SliceDatum (𝓡 3))

/-- The trajectories of index one from a critical connection to a class, up to translation. -/
def orbits (X : {b // N.term.IsCritical b}) (t : N.CriticalClass) :
    Set (Set (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :=
  (fun a => range fun (c : ℝ) (r : ℝ) => a (r + c)) '' N.rigidTrajectories X t

/-- The trajectories of index one can be counted modulo two. -/
structure IsRegularModTwo : Prop where
  connectedSpace : ConnectedSpace N.Slice
  isSmoothTerm : N.term.IsSmoothTerm
  isRegular : N.term.IsRegular
  isRegularTo (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass) :
    N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} 1
  exists_detects : ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧
    SliceTerm.Detects 𝓣
  exists_isClock (s : N.CriticalClass) : ∃ S : SliceTerm N.bundle, S.IsSmoothTerm ∧ N.IsClock S s

/-- Paths are translates if and only if they have the same translates. -/
private theorem range_comp_add_eq_iff {X : Type*} {a a' : ℝ → X} :
    (range fun c r : ℝ => a (r + c)) = (range fun c r : ℝ => a' (r + c)) ↔
      ∃ τ : ℝ, a' = fun r => a (r + τ) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.symm.subset ⟨0, rfl⟩
    exact ⟨c, by simpa using hc.symm⟩
  · rintro ⟨τ, rfl⟩
    refine Set.ext fun b => ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c - τ, funext fun r => by simp [add_assoc]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c + τ, funext fun r => by simp [add_assoc]⟩

namespace IsRegularModTwo

variable {N} (h : N.IsRegularModTwo)
include h

private theorem isMorse : N.IsMorse where
  connectedSpace := h.connectedSpace
  finite := have := h.connectedSpace; N.term.finite_criticalClass h.isRegular
  isRegular := h.isRegular
  isRegularTo s t z hz L hL hF hk := h.isRegularTo _ z hz L hL hF (hk.trans (by norm_num))

private theorem isRegularUpTo : N.cylinder.IsRegularUpTo N.perturbation 1 where
  isMorse k := by rcases k with k | k <;> exact h.isMorse
  isCylindrical := N.isCylindrical_family Unit
  isRegularTo := h.isRegularTo
  isRegularTo_perturbation k s t := by rcases k with k | k <;> exact h.isRegularTo _

/-- A trajectory of index one joins two different classes. -/
theorem orbits_self (X : {b // N.term.IsCritical b}) : N.orbits X ⟦X⟧ = ∅ := by
  rw [orbits, rigidTrajectories_self (by simp) h.isMorse, image_empty]

/-- The orbits under translations are those under translations and gauge transformations. -/
private theorem encard_orbits (X : {b // N.term.IsCritical b}) (t : N.CriticalClass) :
    (N.orbits X t).encard = ((fun a => {a' | ∃ g ∈ N.bundle.gaugeGroup, ∃ c : ℝ,
      a' = fun t => N.bundle.gaugeTransform g (a (t + c))}) '' N.rigidTrajectories X t).encard :=
  encard_image_eq fun _ ha _ ha' =>
    range_comp_add_eq_iff.trans (N.isOrbitMap.apply_eq_iff h.isMorse ha ha').symm

/-- **Finitely many trajectories**, and their number depends on the class of the start only. -/
theorem finite_orbits (X : {b // N.term.IsCritical b}) (t : N.CriticalClass) :
    (N.orbits X t).Finite ∧ ∀ Y : {b // N.term.IsCritical b}, (⟦Y⟧ : N.CriticalClass) = ⟦X⟧ →
      (N.orbits Y t).ncard = (N.orbits X t).ncard := by
  refine ⟨encard_ne_top_iff.1 ?_, fun Y hY => congrArg ENat.toNat ?_⟩
  · rw [h.encard_orbits, encard_ne_top_iff]
    exact N.isOrbitMap.finite_image_rigidTrajectories (by simp) h.isRegularUpTo
      (fun s => (h.exists_isClock s).imp fun _ hS => hS.2) X t
  · rw [h.encard_orbits, h.encard_orbits,
      ← N.isOrbitMap.image_isolatedTrajectories (by simp) h.isMorse, hY,
      N.isOrbitMap.image_isolatedTrajectories (by simp) h.isMorse]

/-- **Trajectories at which a condition holds once** are counted up to translation. -/
private theorem hasNumberModTwo {X : {b // N.term.IsCritical b}} {t : N.CriticalClass}
    {f : (ℝ × N.Slice → FormSpace) → ℝ} {c : ℤ}
    (hf : N.bundle.cylinder.theory.IsCondition fun _ : Unit => f) (hc : IsCut X t f c) :
    HasNumberModTwo ⟦X⟧ t f (N.orbits X t).ncard := by
  have h1 := hc.number_eq (by simp) h.isRegularUpTo hf (R := fun _ σ => σ = 1) (σ := 1)
    (m := 1) (fun a _ a' _ => range_comp_add_eq_iff) fun a _ _ => ⟨1, fun _ => .rfl,
      fun _ _ _ => (mul_one (1 : ℤ)).symm⟩
  have h2 := (one_mul _).trans (signedSum_eq_ncard (h.finite_orbits X t).1)
  exact ⟨hc.isRegularTo (by simp) h.isRegularUpTo hf,
    (congrArg Int.cast (h1.trans h2)).trans (Int.cast_natCast _)⟩

/-- **The numbers of trajectories** modulo two. -/
theorem isCountModTwo : IsCountModTwo fun s t : N.CriticalClass =>
    ((N.orbits s.out t).ncard : ZMod 2) := by
  have key {S : SliceTerm N.bundle} {Z : Set N.CriticalClass} (hZ : IsIndicator S Z) :=
    eventually_forall_clock (by simp) h.isRegularUpTo
      (fun s => (h.exists_isClock s).imp fun _ hS => hS.2) Quotient.out_eq
      (Q := fun s t f n => HasNumberModTwo s t f n) (n := fun s t => (N.orbits s.out t).ncard)
      (fun s t f hf h0 => by
        obtain ⟨h1, h2⟩ := number_eq_zero_of_forall_ne (by simp) h.isMorse hf h0 1
        exact ⟨h1, congrArg Int.cast h2⟩)
      (fun s t f c hf hc => by
        have h1 := h.hasNumberModTwo hf hc
        have h2 : (c : ZMod 2) = 1 := by rcases hc.eq_one_or with rfl | rfl <;> rfl
        rw [s.out_eq] at h1
        rwa [Int.cast_mul, h2, one_mul, Int.cast_natCast]) hZ
  have h1 (Z : Set N.CriticalClass) (s t : N.CriticalClass) :
      (((Z.indicator 1 s - Z.indicator 1 t) * (N.orbits s.out t).ncard : ℤ) : ZMod 2) =
        (Z.indicator 1 s - Z.indicator 1 t) * ((N.orbits s.out t).ncard : ZMod 2) := by
    by_cases hs : s ∈ Z <;> by_cases ht : t ∈ Z <;> simp [hs, ht]
  simp only [h1] at key
  exact ⟨fun hZ => (key hZ).mono fun ρ h x hx R hR s t => (h x hx R hR s t).1,
    fun hZ => (key hZ).mono fun ρ h x hx R hR s t => (h x hx R hR s t).2⟩

/-- The data with the numbers of trajectories. -/
def slice : ModTwoSlice where
  datum := N
  connectedSpace := h.connectedSpace
  isSmoothTerm_term := h.isSmoothTerm
  isRegular := h.isRegular
  isRegularTo := h.isRegularTo
  exists_isSmoothTerm_detects := h.exists_detects
  exists_isSmoothTerm_isClock := h.exists_isClock
  differential s t := (N.orbits s.out t).ncard
  differential_self s := by
    have h1 := h.orbits_self s.out
    rw [s.out_eq] at h1
    rw [h1, ncard_empty, Nat.cast_zero]
  isCount := h.isCountModTwo

end IsRegularModTwo

end FurtherProofs.Orbifold.SliceDatum
