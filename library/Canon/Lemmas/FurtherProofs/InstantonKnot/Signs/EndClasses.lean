/-
Coherent signs for operators over a manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Associative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder

/-!
# Coherent signs

Let `𝒟 x` be the operators over a manifold whose limits at the ends are `x`.  If an operator over
the cylinder is joined to an end, the limit at this end changes.  Given signs over the cylinders, we
find signs for all `𝒟 x` which multiply whenever a cylinder is joined to an end, up to prescribed
signs `χ` which come from the order of the ends.  They are unique up to one sign.

## Main definition

* `FurtherProofs.InstantonKnot.HasEnds l P Y 𝒟 𝒟₀`: operators over a manifold with ends.

## Main results

* `FurtherProofs.InstantonKnot.HasEnds.exists_multiplies`: **coherent signs exist**.
* `FurtherProofs.InstantonKnot.HasEnds.exists_isMultiple`: **they are unique**.
-/

open Filter Topology Function

namespace FurtherProofs.InstantonKnot

open PropertyP

section Potential

variable {κ : Type*} [Finite κ] [DecidableEq κ] {𝓛 : κ → Type*}

/-- Signs for the changes of one coordinate come from signs of the points if they do not depend on
the way. -/
private theorem exists_potential {ρ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ}
    (h₀ : ∀ x k t, ρ x k t * ρ x k t = 1)
    (h₁ : ∀ x k s t, ρ (update x k s) k t * ρ x k s = ρ x k t)
    (h₂ : ∀ x j k u t, j ≠ k →
      ρ (update x j u) k t * ρ x j u = ρ (update x k t) j u * ρ x k t) :
    ∃ c : (∀ k, 𝓛 k) → ℤ, (∀ x, c x * c x = 1) ∧ ∀ x k t, c (update x k t) = c x * ρ x k t := by
  have := Fintype.ofFinite κ
  rcases isEmpty_or_nonempty (∀ k, 𝓛 k) with _ | ⟨⟨r⟩⟩
  · exact ⟨fun _ => 1, isEmptyElim, isEmptyElim⟩
  suffices h : ∀ s : Finset κ, ∃ c : (∀ k, 𝓛 k) → ℤ, (∀ x, c x * c x = 1) ∧
      ∀ x, (∀ k ∉ s, x k = r k) → ∀ k ∈ s, ∀ t, c (update x k t) = c x * ρ x k t by
    obtain ⟨c, h1, h2⟩ := h .univ
    exact ⟨c, h1, fun x k => h2 x (by simp) k (Finset.mem_univ k)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => rfl, by simp⟩
  | insert j s hj ih =>
    obtain ⟨c, h1, h2⟩ := ih
    refine ⟨fun x => c (update x j (r j)) * ρ (update x j (r j)) j (x j), fun x => ?_,
      fun x hx k hk t => ?_⟩
    · rw [mul_mul_mul_comm, h1, h₀, one_mul]
    · rcases eq_or_ne k j with rfl | hkj
      · have h3 := h₁ (update x k (r k)) k (x k) t
        rw [update_idem, update_eq_self] at h3
        dsimp only
        rw [update_idem, update_self, ← h3]
        ring
      · have h3 := h₂ (update x j (r j)) j k (x j) t hkj.symm
        rw [update_idem, update_eq_self] at h3
        have h4 := h2 (update x j (r j)) (fun i hi => by
          rcases eq_or_ne i j with rfl | hij
          · exact update_self ..
          · rw [update_of_ne hij]
            exact hx i (by simp [hij, hi])) k ((Finset.mem_insert.1 hk).resolve_left hkj) t
        dsimp only
        rw [update_comm hkj, h4, update_of_ne hkj.symm]
        linear_combination -c (update x j (r j)) * h3

/-- A function which is constant in each coordinate is constant. -/
theorem eq_of_update {α : Type*} {f : (∀ k, 𝓛 k) → α} (h : ∀ x k t, f (update x k t) = f x)
    (x y : ∀ k, 𝓛 k) : f x = f y := by
  have := Fintype.ofFinite κ
  suffices h1 : ∀ s : Finset κ, f (s.piecewise x y) = f y by simpa using h1 .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.piecewise_insert, h, ih]

end Potential

variable {ι κ : Type*} [DecidableEq κ] {𝓛 : κ → Type*} {l : Filter ι} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)]
  [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]

/-- The operators in `𝒟 x` over a manifold have the limits `x` at the ends, those in `𝒟₀ k s t` over
the cylinder over the end `k` have the limits `s` and `t`.  The manifold is cut at the end `k` by
`P k`.  If it has been cut at the place `a`, the cylinder is cut by `Y k a`. -/
structure HasEnds (l : Filter ι) (P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k))
    (Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k))
    (𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)) (𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)) : Prop where
  isOperatorClass (x : ∀ k, 𝓛 k) : IsOperatorClass (𝒟 x)
  same (x : ∀ k, 𝓛 k) (k : κ) (s t : 𝓛 k) : IsTriple l (P k) (P k) (P k) (Y k) (𝒟 (update x k t))
    (𝒟 (update x k s)) (𝒟₀ k (x k) t) (𝒟 x) (𝒟₀ k (x k) s) (𝒟₀ k s t)
  different (x : ∀ k, 𝓛 k) {j k : κ} (u : 𝓛 j) (t : 𝓛 k) : j ≠ k →
    IsTriple l (P k) (fun a => (P j a).swap) (fun a => (P j a).swap) (fun _ => P k)
      (𝒟 (update (update x j u) k t)) (𝒟 (update x j u)) (𝒟 (update x k t)) (𝒟₀ j (x j) u) (𝒟 x)
      (𝒟₀ k (x k) t)

namespace HasEnds

variable {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
  {𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}

theorem isGlueing (h : HasEnds l P Y 𝒟 𝒟₀) (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) :
    IsGlueing l (P k) (𝒟 (update x k t)) (𝒟 x) (𝒟₀ k (x k) t) := (h.same x k t t).first

variable [CompleteSpace E] [CompleteSpace F] [∀ k, CompleteSpace (E₀ k)] [∀ k, CompleteSpace (F₀ k)]
  {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)} {χ₀ : ∀ k, 𝓛 k → 𝓛 k → 𝓛 k → ℤ}
  {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ} {e : ∀ k, 𝓛 k → 𝓛 k → ZMod 2}

/-- **Coherent signs exist.** -/
theorem exists_multiplies [Finite κ] [l.NeBot] (h : HasEnds l P Y 𝒟 𝒟₀)
    (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t))
    (hY : ∀ k r s t, ∃ᶠ a in l, Multiplies l (Y k a) (χ₀ k r s t) (𝒟₀ k r t) (σ₀ k r t) (𝒟₀ k r s)
      (σ₀ k r s) (𝒟₀ k s t) (σ₀ k s t))
    (he : ∀ k s t, HasParity (𝒟₀ k s t) (e k s t)) (h₀ : ∀ x k t, χ x k t * χ x k t = 1)
    (h₁ : ∀ x k s t, χ (update x k s) k t * χ x k s * χ x k t = χ₀ k (x k) s t)
    (h₂ : ∀ x j k u t, j ≠ k → χ (update x j u) k t * χ x j u =
      (-1) ^ (e j (x j) u * e k (x k) t).val * (χ (update x k t) j u * χ x k t)) :
    ∃ σ : (∀ k, 𝓛 k) → BorderFunction E F, (∀ x, Orients (𝒟 x) (σ x)) ∧ ∀ x k t,
      Multiplies l (P k) (χ x k t) (𝒟 (update x k t)) (σ (update x k t)) (𝒟 x) (σ x) (𝒟₀ k (x k) t)
        (σ₀ k (x k) t) := by
  have hσ : ∀ x, ∃ σ, Orients (𝒟 x) σ := fun x => by
    obtain ⟨p, q, S, hS, i⟩ := (h.isOperatorClass x).exists_isInvertible
    exact ((h.isOperatorClass x).exists_orients hS i (one_mul 1)).imp fun _ => And.left
  choose σ hσ using hσ
  have hρ : ∀ x k t, ∃ ρ, ρ * ρ = 1 ∧ Multiplies l (P k) ρ (𝒟 (update x k t)) (σ (update x k t))
      (𝒟 x) (σ x) (𝒟₀ k (x k) t) (σ₀ k (x k) t) := fun x k t => by
    have h1 := h.same x k (x k) t
    rw [update_eq_self] at h1
    obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h1.first.second.exists_isInvertible
    obtain ⟨p₃, q₃, S₃, hS₃, i₃⟩ := h1.later.second.exists_isInvertible
    exact h1.exists_multiplies_later (hσ _) (hσ _) (hσ₀ k _ _) (hσ₀ k _ _) hS₂ hS₃ i₂ i₃
      ((hY k (x k) (x k) t).mono fun a ha => ⟨_, ha S₂ S₃ hS₂ hS₃ i₂ i₃⟩)
  choose ρ hρ₀ hρ using hρ
  have hρ₁ : ∀ x k s t, ρ (update x k s) k t * ρ x k s * ρ x k t = χ₀ k (x k) s t :=
    fun x k s t => by
      have hA := hρ (update x k s) k t
      rw [update_idem, update_self] at hA
      exact (h.same x k s t).mul_mul_eq (hσ _) (hσ₀ k _ _) (hσ _) (hσ₀ k _ _) (hσ₀ k _ _) hA
        (hρ x k s) (hρ x k t) (hY k (x k) s t)
  choose d hd using fun x => (h.isOperatorClass x).exists_hasParity
  have hρ₂ : ∀ x j k u t, j ≠ k → ρ (update x j u) k t * ρ x j u =
      (-1) ^ (e j (x j) u * e k (x k) t).val * (ρ (update x k t) j u * ρ x k t) :=
    fun x j k u t hjk => by
      have hA := hρ (update x j u) k t
      have hC := hρ (update x k t) j u
      have hG := h.isGlueing (update x k t) j u
      rw [update_of_ne hjk.symm] at hA
      rw [update_of_ne hjk, update_comm hjk.symm] at hC hG
      have h1 := (h.different x u t hjk).mul_mul_eq (hσ _) (hσ _) (hσ₀ j _ _) (hσ x) (hσ₀ k _ _) hA
        ((h.isGlueing x j u).multiplies_swap (hσ _) (hd x) (he j _ _) (hρ x j u))
        (hG.multiplies_swap (hσ _) (hd _) (he j _ _) hC) (.of_forall fun _ => hρ x k t)
      have h2 : d (update x k t) = d x + e k (x k) t :=
        (hd _).unique ((h.isGlueing x k t).hasParity (hd x) (he k _ _)) (h.isOperatorClass _)
      have h3 : ∀ a b c : ZMod 2,
          (-1 : ℤ) ^ (a * b).val * (-1) ^ ((a + c) * b).val = (-1) ^ (b * c).val := by decide
      rw [h2] at h1
      rw [← h3 (d x), ← h1]
      linear_combination -ρ (update x j u) k t * ρ x j u *
        (((-1) ^ ((d x + e k (x k) t) * e j (x j) u).val * ρ (update x k t) j u) ^ 2 *
            neg_one_pow_mul_self (d x * e j (x j) u).val + ρ (update x k t) j u ^ 2 *
          neg_one_pow_mul_self ((d x + e k (x k) t) * e j (x j) u).val + hρ₀ (update x k t) j u)
  obtain ⟨c, hc, hc'⟩ := exists_potential (ρ := fun x k t => χ x k t * ρ x k t)
    (fun x k t => by
      linear_combination ρ x k t * ρ x k t * h₀ x k t + hρ₀ x k t)
    (fun x k s t => by
      have h3 := (hρ₁ x k s t).trans (h₁ x k s t).symm
      have a := h₀ (update x k s) k t
      have b := h₀ x k s
      have c := h₀ x k t
      have c' := hρ₀ x k t
      generalize χ (update x k s) k t = A, χ x k s = B, χ x k t = C at *
      generalize ρ (update x k s) k t = A', ρ x k s = B', ρ x k t = C' at *
      linear_combination A * B * C * C * C' * h3 - A * A' * B * B' * (C' ^ 2 * c + c') +
        C * C' * (B ^ 2 * C ^ 2 * a + C ^ 2 * b + c))
    (fun x j k u t hjk => by
      have h3 := h₂ x j k u t hjk
      have h4 := hρ₂ x j k u t hjk
      have h5 := neg_one_pow_mul_self (e j (x j) u * e k (x k) t).val
      generalize (-1 : ℤ) ^ (e j (x j) u * e k (x k) t).val = s at *
      linear_combination ρ (update x j u) k t * ρ x j u * h3 +
        s * χ (update x k t) j u * χ x k t * h4 +
          χ (update x k t) j u * χ x k t * ρ (update x k t) j u * ρ x k t * h5)
  refine ⟨fun x => ⟨fun S => c x * σ x S⟩,
    fun x => (hσ x).of_isMultiple (fun _ _ _ _ _ => rfl) (hc x), fun x k t => ?_⟩
  have h1 := (h.isGlueing x k t).multiplies_of_isMultiple (hρ x k t)
    (τ := ⟨fun S => c (update x k t) * σ (update x k t) S⟩) (τ₁ := ⟨fun S => c x * σ x S⟩)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (.refl _ _) (hc x) (one_mul 1)
  convert h1 using 1
  rw [hc']
  linear_combination -χ x k t * (ρ x k t * ρ x k t * hc x + hρ₀ x k t)

omit [∀ k, CompleteSpace (E₀ k)] [∀ k, CompleteSpace (F₀ k)] in
/-- **Coherent signs are unique** up to one common sign. -/
theorem exists_isMultiple [Finite κ] [l.NeBot] (h : HasEnds l P Y 𝒟 𝒟₀)
    (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t)) (h₀ : ∀ x k t, χ x k t * χ x k t = 1)
    {σ τ : (∀ k, 𝓛 k) → BorderFunction E F} (hσ : ∀ x, Orients (𝒟 x) (σ x))
    (hτ : ∀ x, Orients (𝒟 x) (τ x))
    (hσ' : ∀ x k t, Multiplies l (P k) (χ x k t) (𝒟 (update x k t)) (σ (update x k t)) (𝒟 x) (σ x)
      (𝒟₀ k (x k) t) (σ₀ k (x k) t))
    (hτ' : ∀ x k t, Multiplies l (P k) (χ x k t) (𝒟 (update x k t)) (τ (update x k t)) (𝒟 x) (τ x)
      (𝒟₀ k (x k) t) (σ₀ k (x k) t)) :
    ∃ c, c * c = 1 ∧ ∀ x, IsMultiple c (𝒟 x) (σ x) (τ x) := by
  choose c hc hc' using fun x => (hσ x).exists_isMultiple (hτ x) (h.isOperatorClass x)
  have h1 : ∀ x k t, c (update x k t) = c x := fun x k t => by
    have h2 := (h.isGlueing x k t).multiplies_unique (hτ x) (hσ₀ k _ _)
      ((h.isGlueing x k t).multiplies_of_isMultiple (hσ' x k t) (hc' _) (hc' x) (.refl _ _) (hc x)
        (one_mul 1)) (hτ' x k t)
    linear_combination c x * χ x k t * h2 - c (update x k t) * (χ x k t * χ x k t * hc x + h₀ x k t)
      + c x * h₀ x k t
  rcases isEmpty_or_nonempty (∀ k, 𝓛 k) with _ | ⟨⟨r⟩⟩
  · exact ⟨1, one_mul 1, isEmptyElim⟩
  · refine ⟨c r, hc r, fun x => ?_⟩
    rw [eq_of_update h1 r x]
    exact hc' x

end HasEnds

end FurtherProofs.InstantonKnot
