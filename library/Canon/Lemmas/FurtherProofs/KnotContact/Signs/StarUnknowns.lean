/-
The added unknowns of the linearised equation of a disc near a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PairedUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc

/-!
# The unknowns of a disc near a building

Near a building the linearised equation of a disc is taken with two unknowns for each puncture of
each disc of the building.  Those at the punctures where lower discs hang are added to those at its
own punctures.

## Main definition

* `KnotContact.FramedTarget.starProblem`: the linearised equation with these unknowns.

## Main results

* `KnotContact.FramedTarget.HasSign.eq_starProblem`: its sign.
* `KnotContact.FramedTarget.HasSign.isRegular_starProblem`: it is onto.

Role: lemma.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open Gluing (StarIndex)

section Pairs

variable {k K m : ℕ} {k' : Fin m → ℕ}

/-- The order of pairs of unknowns: first those of the upper disc, then those of the lower ones. -/
def starPairs (k : ℕ) (k' : Fin m → ℕ) :
    (Fin k ⊕ Σ i, Fin (k' i)) × Fin 2 ≃ Fin (k * 2 + ∑ i, k' i * 2) :=
  (Equiv.sumProdDistrib _ _ _).trans ((finProdFinEquiv.sumCongr
    (((Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight fun _ => finProdFinEquiv)).trans
      finSigmaFinEquiv)).trans finSumFinEquiv)

/-- The unknowns of a pair follow each other. -/
theorem starPairs_pair (i : Fin k ⊕ Σ i, Fin (k' i)) :
    Even (starPairs k k' (i, 0) : ℕ) ∧ (starPairs k k' (i, 1) : ℕ) = starPairs k k' (i, 0) + 1 := by
  obtain i | ⟨i, l⟩ := i
  · change Even (0 + 2 * (i : ℕ)) ∧ 1 + 2 * (i : ℕ) = 0 + 2 * i + 1
    simp [add_comm]
  · have h : ∀ ε : Fin 2, (starPairs k k' (.inr ⟨i, l⟩, ε) : ℕ) =
        k * 2 + (∑ a : Fin i, k' (Fin.castLE i.2.le a) * 2 + (ε + 2 * l)) := fun ε => by
      refine congrArg (k * 2 + ·) ?_
      exact finSigmaFinEquiv_apply _
    rw [h, h, ← Finset.sum_mul, Fin.val_zero, Fin.val_one, zero_add, add_comm 1, ← add_assoc,
      ← add_assoc]
    exact ⟨by simp [Nat.even_add], by ring⟩

theorem append_starPairs {α : Type*} (f : Fin k ⊕ (Σ i, Fin (k' i)) → Fin 2 → α) (y) (ε : Fin 2) :
    Fin.append (fun a => f (.inl a.divNat) a.modNat) (fun a => f (.inr ⟨(finSigmaFinEquiv.symm a).1,
      (finSigmaFinEquiv.symm a).2.divNat⟩) (finSigmaFinEquiv.symm a).2.modNat)
        (starPairs k k' (y, ε)) = f y ε := by
  have h1 : ∀ {n : ℕ} (i : Fin n), (finProdFinEquiv (i, ε)).divNat = i ∧
      (finProdFinEquiv (i, ε)).modNat = ε := fun i =>
    Prod.mk.inj (finProdFinEquiv.symm_apply_apply (i, ε))
  obtain i | ⟨i, l⟩ := y
  · change Fin.append _ _ (Fin.castAdd _ (finProdFinEquiv (i, ε))) = _
    rw [Fin.append_left, (h1 i).1, (h1 i).2]
  · change Fin.append _ _ (Fin.natAdd _ (finSigmaFinEquiv
      (⟨i, finProdFinEquiv (l, ε)⟩ : Σ i, Fin (k' i * 2)))) = _
    rw [Fin.append_right, Equiv.symm_apply_apply, (h1 l).1, (h1 l).2]

/-- The discs of a building have the punctures of a disc near it, and those where lower discs hang.
-/
def starPunctures {p : Fin m → Fin k} (hp : Function.Injective p)
    (j : Fin K ≃ StarIndex p k') : Fin K ⊕ Fin m ≃ Fin k ⊕ Σ i, Fin (k' i) :=
  Equiv.ofBijective (Sum.elim (fun l => Sum.map (↑) id (j l)) fun i => .inl (p i)) <| by
    have h1 : ∀ l i, Sum.map (↑) id (j l) ≠ .inl (p i) := fun l i h => by
      rcases hy : j l with y | y
      · rw [hy, Sum.map_inl] at h
        exact y.2 ⟨i, (Sum.inl_injective h).symm⟩
      · simp [hy] at h
    refine ⟨?_, ?_⟩
    · rintro (l | i) (l' | i') h
      · exact congrArg _ (j.injective
          (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ h))
      · exact (h1 l i' h).elim
      · exact (h1 l' i h.symm).elim
      · exact congrArg _ (hp (Sum.inl_injective h))
    · rintro (i | y)
      · by_cases hi : i ∈ range p
        · obtain ⟨a, rfl⟩ := hi
          exact ⟨.inr a, rfl⟩
        · exact ⟨.inl (j.symm (.inl ⟨i, hi⟩)), by simp⟩
      · exact ⟨.inl (j.symm (.inr y)), by simp⟩

end Pairs

namespace FramedTarget

variable {F : FramedTarget} {K k m N M : ℕ} {x : Fin K → ℝ} {u : ℂ → Phase} {r : Vec}
  {top : EndOperator} {E : Fin K → EndOperator} {s : Fin K → Vec} {v : Fin N → ℂ → Vec}
  {σ σ₁ : ℤˣ} {p : Fin m → Fin k} {k' : Fin m → ℕ}

/-- The linearised equation of a disc with two unknowns `Θ i 0` and `Θ i 1` at each puncture `i` of
the discs of a building. -/
def starProblem (F : FramedTarget) (x : Fin K → ℝ) (u : ℂ → Phase) (r : Vec)
    (Θ : Fin k ⊕ (Σ i, Fin (k' i)) → Fin 2 → ℂ → Vec) : DiscProblem :=
  { F.problem x u r with
    unknowns := k * 2 + ∑ i, k' i * 2
    image := Fin.append
      (fun a => dbarOperator x (F.potential u) (Θ (.inl a.divNat) a.modNat))
      fun a => dbarOperator x (F.potential u) (Θ (.inr ⟨(finSigmaFinEquiv.symm a).1,
        (finSigmaFinEquiv.symm a).2.divNat⟩) (finSigmaFinEquiv.symm a).2.modNat) }

theorem image_starPairs (Θ : Fin k ⊕ (Σ i, Fin (k' i)) → Fin 2 → ℂ → Vec) (y) (ε : Fin 2) :
    (F.starProblem x u r Θ).image (starPairs k k' (y, ε)) =
      dbarOperator x (F.potential u) (Θ y ε) :=
  append_starPairs (fun y ε => dbarOperator x (F.potential u) (Θ y ε)) y ε

/-- **The sign of a disc near a building** is that for the unknowns at the punctures of its discs,
up to the sign of a determinant. -/
theorem HasSign.eq_starProblem (h : F.HasSign x u r v top E σ) (hP : (F.problem x u r).HasIndex N)
    (htop : top.IsCap r) (hE : ∀ l, (E l).IsCap (s l)) (hends : (F.problem x u r).HasEnds top E)
    (hs : ∀ a, ContDiffOn ℝ ∞ (F.endVariation x u a) (puncturedHalf x))
    (hv : ∀ i, F.IsSolution x u r (v i)) (hp : Function.Injective p) (j : Fin K ≃ StarIndex p k')
    {Θ : Fin k ⊕ (Σ i, Fin (k' i)) → Fin 2 → ℂ → Vec}
    (hΘ : ∀ l ε, Θ (Sum.map (↑) id (j l)) ε - F.endVariation x u (finProdFinEquiv (l, ε)) ∈
      (F.problem x u r).sections)
    (hΘ' : ∀ i ε, ∃ c : Fin (K * 2) → ℝ, Θ (.inl (p i)) ε - ∑ a, c a • F.endVariation x u a ∈
      (F.problem x u r).sections) (hM : M = N + m * 2) {Q : Fin M → (ℂ → Vec) → ℝ}
    (hQ : ∀ i l ε, Q i (Θ (Sum.map (↑) id (j l)) ε) = 0)
    (hends' : (F.starProblem x u r Θ).HasEnds top E) (hQ' : (F.starProblem x u r Θ).IsFramedBy Q)
    (h' : (F.starProblem x u r Θ).HasSign top E Q σ₁) :
    let A := Matrix.of fun i a => Q i (Fin.append v
      (fun b => Θ (.inl (p b.divNat)) b.modNat) (Fin.cast hM a))
    A.det ≠ 0 ∧ ∀ τ : ℤˣ, 0 < ((τ : ℤ) : ℝ) * A.det → σ₁ = σ * τ :=
   h.eq_of_pairs (image_starPairs (r := r) Θ) (starPunctures hp j) hP htop hE hends hs hv
    starPairs_pair hΘ hΘ' hM hQ hends' hQ' h'

/-- The linearised equation of a signed disc is onto with these unknowns. -/
theorem HasSign.isRegular_starProblem (h : F.HasSign x u r v top E σ)
    (hs : ∀ a, ContDiffOn ℝ ∞ (F.endVariation x u a) (puncturedHalf x)) (j : Fin K ≃ StarIndex p k')
    {Θ : Fin k ⊕ (Σ i, Fin (k' i)) → Fin 2 → ℂ → Vec}
    (hΘ : ∀ l ε, Θ (Sum.map (↑) id (j l)) ε - F.endVariation x u (finProdFinEquiv (l, ε)) ∈
      (F.problem x u r).sections) : (F.starProblem x u r Θ).IsRegular :=
  h.isRegular_of_pairs (image_starPairs (r := r) Θ) hs (fun l => Sum.map (↑) id (j l)) hΘ

end FramedTarget

end KnotContact

end
