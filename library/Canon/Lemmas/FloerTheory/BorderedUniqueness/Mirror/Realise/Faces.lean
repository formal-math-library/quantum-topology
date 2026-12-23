/-
The faces of a code and the permutation that joins the marked ones.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Gluing
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts
import Canon.Lemmas.HeegaardFloer.MirrorCode

/-!
# Faces after joining the marked ones

The faces of a code are the cycles of the next corner.  Followed by a joining permutation the
cycles are the other faces and one for all marked faces, told apart by a key.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.faceKey`: the face of a corner, one for all marked ones.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.exists_slit`: a realisable code has a joining permutation.
* `FloerTheory.BorderedUniqueness.Realise.faceKey_eq_iff`: the key tells the cycles apart.
-/

noncomputable section

open Function Equiv Equiv.Perm BorderedFloer HeegaardFloer

namespace FloerTheory.BorderedUniqueness.Realise

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- A map that carries each step into a cycle carries cycles into cycles. -/
theorem sameCycle_map {α β : Type*} [Finite α] {f : Perm α} {g : Perm β} (φ : α → β)
    (h : ∀ x, g.SameCycle (φ x) (φ (f x))) {x y : α} (hxy : f.SameCycle x y) :
    g.SameCycle (φ x) (φ y) := by
  obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
  induction i with
  | zero => exact .refl _ _
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih (sameCycle_pow_right.2 (.refl _ _))).trans (h _)

/-- Equal images one step apart along a cycle are equal along it. -/
theorem sameCycle_congr {α β : Type*} [Finite α] {f : Perm α} (φ : α → β)
    (h : ∀ x, φ (f x) = φ x) {x y : α} (hxy : f.SameCycle x y) : φ y = φ x := by
  obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, h]
    exact ih (sameCycle_pow_right.2 (.refl _ _))

/-- Faces are the cycles of the next corner. -/
theorem faceOf_eq_iff (he : Involutive edge) (d e : Fin m × ZMod 4) :
    faceOf edge d = faceOf edge e ↔ (facePerm edge he).SameCycle d e := by
  constructor
  · intro h
    have he' : e ∈ faceOf edge d := h ▸ FloerAnalysis.CodeDarts.mem_faceOf_self he e
    obtain ⟨i, rfl⟩ := (mem_faceOf_iff he).1 he'
    exact ⟨i, by rw [zpow_natCast, Perm.coe_pow]; rfl⟩
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    refine (FloerAnalysis.CodeDarts.faceOf_eq_of_mem he ((mem_faceOf_iff he).2
      ⟨i, ?_⟩)).symm
    rw [Perm.coe_pow]
    rfl

variable {he : Involutive edge} {ρ : Perm (Fin m × ZMod 4)}

/-- A realisable code has a permutation joining its marked faces. -/
theorem exists_slit (h : IsRealisableCode p₀ edge low up P) :
    ∃ ρ, IsSlit (facePerm edge h.edge_edge) ρ P (P.image (faceOf edge)).card :=
  exists_isSlit _ P ⟨_, h.base_mem⟩ _ (faceOf_eq_iff h.edge_edge)

variable {r : ℕ}

/-- The joining permutation keeps the marked corners. -/
theorem IsSlit.mem_iff {α : Type*} {ν ρ' : Perm α} {S : Set α} (hs : IsSlit ν ρ' S r) (d : α) :
    ρ' d ∈ S ↔ d ∈ S := by
  refine ⟨fun h => by_contra fun hd => hd (hs.apply_eq d hd ▸ h), fun h => by_contra fun hd => ?_⟩
  have e := ρ'.injective (hs.apply_eq _ hd)
  exact hd (by rw [e]; exact h)

/-- The face of a corner, one value for all marked corners. -/
def faceKey (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4))
    (d : Fin m × ZMod 4) : Option (Finset (Fin m × ZMod 4)) :=
  if d ∈ P then none else some (faceOf edge d)

/-- Both gluings keep the face of a corner. -/
theorem faceKey_step (h : IsRealisableCode p₀ edge low up P)
    (hρ : IsSlit (facePerm edge he) ρ P r) (d : Fin m × ZMod 4) :
    faceKey edge P (facePerm edge he d) = faceKey edge P d ∧
      faceKey edge P ((facePerm edge he * ρ) d) = faceKey edge P d := by
  have h1 : ∀ d, faceKey edge P (facePerm edge he d) = faceKey edge P d := fun d => by
    by_cases hd : d ∈ P
    · simp [faceKey, hd, facePerm_apply, (h.faceNext_mem d).2 hd]
    · have hd' : facePerm edge he d ∉ P := mt (h.faceNext_mem d).1 hd
      simp only [faceKey, if_neg hd, if_neg hd', Option.some.injEq]
      rw [faceOf_eq_iff he]
      exact SameCycle.symm ⟨1, rfl⟩
  refine ⟨h1 d, ?_⟩
  rw [Perm.mul_apply, h1]
  by_cases hd : d ∈ P
  · have hd' : ρ d ∈ P := (hρ.mem_iff d).2 hd
    simp [faceKey, hd, hd']
  · rw [hρ.apply_eq d hd]

/-- **The key tells the cycles of the joined faces apart.** -/
theorem faceKey_eq_iff (h : IsRealisableCode p₀ edge low up P)
    (hρ : IsSlit (facePerm edge he) ρ P r) (a b : Fin m × ZMod 4) :
    faceKey edge P a = faceKey edge P b ↔ (facePerm edge he * ρ).SameCycle a b := by
  refine ⟨fun e => ?_, fun e => (sameCycle_congr _ (fun d => (faceKey_step h hρ d).2) e).symm⟩
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [faceKey, ha, hb] at e
  · exact hρ.sameCycle _ ha _ hb
  · obtain ⟨i, rfl⟩ := ((faceOf_eq_iff he a b).1 e).exists_nat_pow_eq
    clear e hb
    have hout : ∀ i : ℕ, (facePerm edge he ^ i) a ∉ P := fun i => by
      induction i with
      | zero => exact ha
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply, facePerm_apply, h.faceNext_mem]
        exact ih
    induction i with
    | zero => exact SameCycle.refl _ _
    | succ i ih =>
      refine ih.trans ⟨1, ?_⟩
      rw [zpow_one, pow_succ', Perm.mul_apply, Perm.mul_apply, hρ.apply_eq _ (hout i)]

end FloerTheory.BorderedUniqueness.Realise

end
