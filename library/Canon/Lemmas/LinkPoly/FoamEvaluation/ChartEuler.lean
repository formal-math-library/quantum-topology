/-
Euler's formula for the charts of links.
-/
import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkChart

/-!
# Charts whose flows have face potentials

A chart of a link lists its points and arcs and the turns around the points.  If all flows on a
connected chart have face potentials, its points, arcs and regions satisfy Euler's formula.

## Main results

* `GlFoam.LinkChart.card_region_add`: Euler's formula.
* `GlFoam.LinkChart.isSound_of_card_le`: a criterion for sound charts.
-/

open CombinatorialMapB

namespace GlFoam

namespace LinkChart

variable {N A : Type} {C : LinkChart N A} [Fintype A] {σ : Equiv.Perm (A × Bool)}

/-- The flip of the arc ends. -/
abbrev flip (A : Type) : Equiv.Perm (A × Bool) := Equiv.prodCongr (Equiv.refl A) Equiv.boolNot

/-- **Euler's formula for a chart** whose flows have face potentials. -/
theorem card_region_add [Fintype N] (hσ : ∀ x, C.turn x = σ x)
    (hnode : ∀ x, C.node (σ x) = C.node x)
    (hcyc : ∀ x y, C.node x = C.node y → σ.SameCycle x y) (hsurj : Function.Surjective C.node)
    (hpot : HasFacePotentials σ (flip A)) (hconn : C.graph.Connected) :
    Nat.card C.Region + Fintype.card N = Fintype.card A + 2 := by
  classical
  have h1 := (hasFacePotentials_iff_euler σ (flip A) (fun x => by simp [Prod.map])
    fun x h => by simpa using congrArg Prod.snd h).1 hpot
  have hV : numOrbits ({σ} : Set (Equiv.Perm (A × Bool))) = Fintype.card N := by
    rw [numOrbits_singleton_eq_card_of_classifier σ C.node hnode hsurj hcyc,
      Nat.card_eq_fintype_card]
  have hF : numOrbits ({σ * flip A} : Set (Equiv.Perm (A × Bool))) = Nat.card C.Region := by
    refine numOrbits_singleton_eq_card_of_classifier _ (Quot.mk _)
      (fun x => (Quot.sound (r := C.Step) (a := x) (hσ _).symm).symm) Quot.exists_rep
      fun x y h => ?_
    have hg := Quot.eqvGen_exact h
    clear h
    induction hg with
    | rel a b hab => exact ⟨1, by rw [zpow_one, hab, hσ]; rfl⟩
    | refl a => exact Equiv.Perm.SameCycle.refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hE : numOrbits ({flip A} : Set (Equiv.Perm (A × Bool))) = Fintype.card A := by
    rw [numOrbits_prodCongr_boolNot, Nat.card_eq_fintype_card]
  have hC : numOrbits ({σ, flip A} : Set (Equiv.Perm (A × Bool))) = 1 := by
    rw [numOrbits_pair, Nat.card_eq_one_iff_unique]
    obtain ⟨n⟩ := hconn.nonempty
    obtain ⟨x₀, -⟩ := hsurj n
    have key : ∀ m n, C.graph.Reachable m n → ∀ x y, C.node x = m → C.node y = n →
        (Equiv.Perm.SameCycle.setoid σ ⊔ Equiv.Perm.SameCycle.setoid (flip A)) x y := by
      rintro m n ⟨p⟩
      induction p with
      | nil =>
        intro x y hx hy
        exact (le_sup_left : Equiv.Perm.SameCycle.setoid σ ≤ _) (hcyc x y (hx.trans hy.symm))
      | cons h q ih =>
        intro x y hx hy
        obtain ⟨z, h2, h3⟩ := C.exists_end_of_adj h
        have h4 : (Equiv.Perm.SameCycle.setoid σ ⊔ Equiv.Perm.SameCycle.setoid (flip A)) x z :=
          (le_sup_left : Equiv.Perm.SameCycle.setoid σ ≤ _) (hcyc x z (hx.trans h2.symm))
        have h5 : (Equiv.Perm.SameCycle.setoid σ ⊔ Equiv.Perm.SameCycle.setoid (flip A)) z
            (opposite z) :=
          (le_sup_right : Equiv.Perm.SameCycle.setoid (flip A) ≤ _) ⟨1, by rw [zpow_one]; rfl⟩
        exact Setoid.trans' _ (Setoid.trans' _ h4 h5) (ih _ _ h3 hy)
    refine ⟨⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_⟩,
      ⟨Quotient.mk _ x₀⟩⟩
    exact key _ _ (hconn.preconnected _ _) x y rfl rfl
  omega

/-- A turn that runs through all arc ends at a point is sound if there are at most three. -/
theorem isSound_of_card_le [DecidableEq N] [DecidableEq A] (hσ : ∀ x, C.turn x = σ x)
    (hnode : ∀ x, C.node (σ x) = C.node x) (hcyc : ∀ x y, C.node x = C.node y → σ.SameCycle x y)
    (hne : ∀ x, C.node (opposite x) ≠ C.node x) (hle : ∀ x, (C.endsWith x).card ≤ 3) :
    C.IsSound := by
  intro x
  have hmem {y} : y ∈ C.endsWith x ↔ C.node y = C.node x := by simp [endsWith]
  have h0 : x ∈ C.endsWith x := hmem.2 rfl
  have h1 : σ x ∈ C.endsWith x := hmem.2 (hnode x)
  have h2 : σ (σ x) ∈ C.endsWith x := hmem.2 ((hnode _).trans (hnode x))
  have h3 : σ (σ (σ x)) ∈ C.endsWith x := hmem.2 ((hnode _).trans ((hnode _).trans (hnode x)))
  have hclosed : σ (σ (σ x)) ∈ ({x, σ x, σ (σ x)} : Finset (A × Bool)) := by
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    obtain ⟨g1, g2, g3⟩ := h
    have g4 : σ (σ x) ≠ σ x := fun h => g3 (congrArg σ h)
    have g5 : σ x ≠ x := fun h => g4 (congrArg σ h)
    have g6 : σ (σ x) ≠ x := fun h => g2 (congrArg σ h)
    have h4 := Finset.card_le_card (s := {x, σ x, σ (σ x), σ (σ (σ x))}) (t := C.endsWith x) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption)
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm g1, g5.symm, g6.symm]),
      Finset.card_insert_of_notMem (by simp [Ne.symm g2, g4.symm]),
      Finset.card_pair (Ne.symm g3)] at h4
    have := hle x
    omega
  have hpow (k : ℕ) : (σ ^ k) x ∈ ({x, σ x, σ (σ x)} : Finset (A × Bool)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ih
      rcases ih with h | h | h <;> rw [h]
      exacts [by simp, by simp, hclosed]
  have heq : C.endsWith x = {x, σ x, σ (σ x)} := by
    refine Finset.Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨k, hk⟩ := (hcyc x y (hmem.1 hy).symm).exists_nat_pow_eq
      exact hk ▸ hpow k
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
  rw [hσ, hσ]
  refine ⟨hne x, heq, ?_⟩
  have hpos := Finset.card_pos.2 ⟨x, h0⟩
  have := hle x
  by_cases h : σ x = x
  · left
    rw [heq, h, h]
    simp
  · refine (em ((C.endsWith x).card = 1)).imp_right fun h4 => ⟨h, by omega⟩

end LinkChart

end GlFoam
