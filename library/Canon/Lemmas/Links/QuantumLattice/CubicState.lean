/-
A state of qubits on the square lattice with a nontrivial third cohomology index.
-/
import Canon.Lemmas.Links.QuantumLattice.AutOn
import Canon.Lemmas.Links.QuantumLattice.PhaseAut
import Canon.Lemmas.Links.QuantumLattice.ProductState
import Canon.Lemmas.Links.QuantumLattice.SignClass
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarCone
import Canon.Lemmas.Quantum.Lattice.TwoDim.SplitFrame
import Canon.Published.QuantumLattice.PlanarAut

/-!
# A planar state of qubits that is protected by a flip symmetry

The group with two elements acts on the qubits of the square lattice by the exchange of the two
levels. Every unit square in the upper half plane has a sign, given by a cubic function of the
levels at its corners. Let `α` be the conjugation with the formal product of all these signs. The
state `ω₀ ∘ α`, for an invariant product state `ω₀`, has an index in the third cohomology of the
group. The flips of the upper half plane, conjugated by `α`, differ from the flips by signs along
the lowest row only, and the unitaries that implement the resulting automorphisms have the sign
cocycle.

## Main results

* `Published.QuantumLattice.CubicState.isQAut`: `α` belongs to the class `QAut`.
* `Published.QuantumLattice.CubicState.exists_factor`: the flips conjugated by `α`.
* `Published.QuantumLattice.CubicState.exists_implementers`: the unitaries with the sign cocycle.
-/

noncomputable section

namespace Published.QuantumLattice.CubicState

open Quantum.Lattice

/-- The step to the right on the square lattice. -/
def e₁ : Fin 2 → ℤ := ![1, 0]

/-- The step upwards on the square lattice. -/
def e₂ : Fin 2 → ℤ := ![0, 1]

/-- The level of the qubit at a site. -/
def x (p : Fin 2 → ℤ) : LocalFun (Fin 2 → ℤ) := ⟨fun s => s p, {p}, fun _ _ h => h p (by simp)⟩

/-- A constant function. -/
def cst (g : ZMod 2) : LocalFun (Fin 2 → ℤ) := ⟨fun _ => g, ∅, fun _ _ _ => rfl⟩

/-- The sites of the unit square with a given lower left corner. -/
def square (p : Fin 2 → ℤ) : Set (Fin 2 → ℤ) := {p, p + e₁, p + e₂, p + e₁ + e₂}

/-- The cubic function of the levels at the corners of a unit square. -/
def cube (p : Fin 2 → ℤ) : LocalFun (Fin 2 → ℤ) :=
  x p * (x p + x (p + e₁ + e₂)) * (x (p + e₁) + x (p + e₂))

/-- The product of the levels of two neighbours in a row. -/
def edge (p : Fin 2 → ℤ) : LocalFun (Fin 2 → ℤ) := x p * x (p + e₁)

/-- Functions of the corners of unit squares have formal products. -/
theorem isTame {f : (Fin 2 → ℤ) → LocalFun (Fin 2 → ℤ)}
    (h : ∀ p, DependsOn (f p : ((Fin 2 → ℤ) → ZMod 2) → ZMod 2) (square p)) : IsTame f := by
  intro X
  refine (X ∪ X.image (· - e₁) ∪ X.image (· - e₂) ∪ X.image (· - e₁ - e₂)).finite_toSet.subset
    fun p hp => ?_
  by_contra hpX
  refine hp ((h p).mono fun q hq hqX => hpX ?_)
  simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
  rcases hq with rfl | rfl | rfl | rfl
  · exact .inl (.inl (.inl hqX))
  · exact .inl (.inl (.inr ⟨_, hqX, by abel⟩))
  · exact .inl (.inr ⟨_, hqX, by abel⟩)
  · exact .inr ⟨_, hqX, by abel⟩

/-- The value of a function at a configuration. -/
def ev (φ : LocalFun (Fin 2 → ℤ)) (s : (Fin 2 → ℤ) → ZMod 2) : ZMod 2 :=
  (φ : ((Fin 2 → ℤ) → ZMod 2) → ZMod 2) s

theorem ev_ext {φ ψ : LocalFun (Fin 2 → ℤ)} (h : ∀ s, ev φ s = ev ψ s) : φ = ψ :=
  Subtype.ext (funext h)

theorem ev_add (φ ψ : LocalFun (Fin 2 → ℤ)) (s) : ev (φ + ψ) s = ev φ s + ev ψ s := rfl

theorem ev_mul (φ ψ : LocalFun (Fin 2 → ℤ)) (s) : ev (φ * ψ) s = ev φ s * ev ψ s := rfl

theorem ev_zero (s) : ev 0 s = 0 := rfl

theorem ev_x (p : Fin 2 → ℤ) (s) : ev (x p) s = s p := rfl

theorem ev_cst (g : ZMod 2) (s) : ev (cst g) s = g := rfl

open scoped Classical in
theorem ev_shift (Γ : Set (Fin 2 → ℤ)) (g : ZMod 2) (φ : LocalFun (Fin 2 → ℤ)) (s) :
    ev (shift Γ g φ) s = ev φ fun p => s p + if p ∈ Γ then g else 0 := rfl

theorem e₁_zero : e₁ 0 = 1 := rfl
theorem e₁_one : e₁ 1 = 0 := rfl
theorem e₂_zero : e₂ 0 = 0 := rfl
theorem e₂_one : e₂ 1 = 1 := rfl

/-- Cutting off a formal sum outside a set of sites. -/
def cut (S : (Fin 2 → ℤ) → Prop) [DecidablePred S] (f : (Fin 2 → ℤ) → LocalFun (Fin 2 → ℤ))
    (p : Fin 2 → ℤ) : LocalFun (Fin 2 → ℤ) := if S p then f p else 0

theorem ev_cut (S : (Fin 2 → ℤ) → Prop) [DecidablePred S]
    (f : (Fin 2 → ℤ) → LocalFun (Fin 2 → ℤ)) (p) (s) :
    ev (cut S f p) s = if S p then ev (f p) s else 0 := by
  unfold cut
  split_ifs <;> rfl

theorem mem_upper {p : Fin 2 → ℤ} : p ∈ halfPlane 1 true ↔ 0 ≤ p 1 := by simp [halfPlane]

/-- Flipping the upper half plane changes the cubic function by functions that cancel, except in
the lowest row. -/
theorem shift_cut_cube (g : ZMod 2) :
    (fun p => shift (halfPlane 1 true) g (cut (fun p => 0 ≤ p 1) cube p)) +
        cut (fun p => 0 ≤ p 1) cube =
      (cut (fun p => 0 ≤ p 1) (fun p => cst g * edge p) +
        cut (fun p => 0 ≤ p 1) (fun p => cst g * edge p) ∘ (Equiv.addRight e₂)) +
      (cut (fun p => 0 ≤ p 1) (fun p => cst g * (x p * x (p + e₂))) +
        cut (fun p => 0 ≤ p 1) (fun p => cst g * (x p * x (p + e₂))) ∘ (Equiv.addRight e₁)) +
      cut (fun p => p 1 = 0) (fun p => cst g * edge p) ∘ (Equiv.addRight e₂) := by
  funext p
  refine ev_ext fun s => ?_
  have key : ∀ a b c d g : ZMod 2, (a + g) * (a + g + (d + g)) * (b + g + (c + g)) +
      a * (a + d) * (b + c) = g * (a * b) + g * (c * d) + (g * (a * c) + g * (b * d)) := by decide
  simp only [Pi.add_apply, Function.comp_apply, Equiv.coe_addRight, ev_add, ev_shift, ev_cut,
    ev_mul, ev_x, ev_cst, cube, edge, mem_upper, e₁_one, e₂_one, add_zero]
  rcases lt_trichotomy (p 1) (-1) with h | h | h
  · simp [show ¬ 0 ≤ p 1 by omega, show ¬ 0 ≤ p 1 + 1 by omega, show p 1 + 1 ≠ 0 by omega]
  · simp [h, CharTwo.add_self_eq_zero]
  · simp [show 0 ≤ p 1 by omega, show 0 ≤ p 1 + 1 by omega, show p 1 + 1 ≠ 0 by omega, key,
      add_right_comm p e₁ e₂]

theorem mem_square {p q : Fin 2 → ℤ} (h : q ∈ square p) :
    (q 0 = p 0 ∨ q 0 = p 0 + 1) ∧ (q 1 = p 1 ∨ q 1 = p 1 + 1) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [e₁_zero, e₁_one, e₂_zero, e₂_one]

theorem dependsOn_cut {S : (Fin 2 → ℤ) → Prop} [DecidablePred S]
    {f : (Fin 2 → ℤ) → LocalFun (Fin 2 → ℤ)} {Γ : Set (Fin 2 → ℤ)} {p : Fin 2 → ℤ}
    (h : S p → DependsOn (f p : ((Fin 2 → ℤ) → ZMod 2) → ZMod 2) Γ) :
    DependsOn (cut S f p : ((Fin 2 → ℤ) → ZMod 2) → ZMod 2) Γ := by
  unfold cut
  split_ifs with hp
  · exact h hp
  · exact fun _ _ _ => rfl

theorem dependsOn_cube (p : Fin 2 → ℤ) :
    DependsOn (cube p : ((Fin 2 → ℤ) → ZMod 2) → ZMod 2) (square p) := fun s t h => by
  show s p * (s p + s (p + e₁ + e₂)) * (s (p + e₁) + s (p + e₂)) =
    t p * (t p + t (p + e₁ + e₂)) * (t (p + e₁) + t (p + e₂))
  simp only [h p (by simp [square]), h (p + e₁) (by simp [square]), h (p + e₂) (by simp [square]),
    h (p + e₁ + e₂) (by simp [square])]

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => 2) ι} {α : A ≃⋆ₐ[ℂ] A}

/-- A formal product of functions of the sites of a region is an automorphism of the region. -/
theorem isAutOn_cut {S : (Fin 2 → ℤ) → Prop} [DecidablePred S]
    {f : (Fin 2 → ℤ) → LocalFun (Fin 2 → ℤ)} {Γ : Set (Fin 2 → ℤ)} (h : IsPhaseAut ι (cut S f) α)
    (hf : ∀ p, S p → DependsOn (f p : ((Fin 2 → ℤ) → ZMod 2) → ZMod 2) Γ) : hι.IsAutOn Γ α :=
  isAutOn_iff_mem_supportedAut.2 (h.mem_supportedAut hι fun p => dependsOn_cut (hf p))

/-- **The formal product of the cubic functions over the upper half plane belongs to the class
`QAut`.** -/
theorem isQAut (h : IsPhaseAut ι (cut (fun p => 0 ≤ p 1) cube) α) : IsQAut hι α := by
  intro θ hθ
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.tan θ)
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have htame : ∀ S [DecidablePred S], IsTame (cut S cube) := fun S _ =>
    isTame fun p => dependsOn_cut fun _ => dependsOn_cube p
  obtain ⟨αL, hL⟩ := (htame fun p => 0 ≤ p 1 ∧ p 0 ≤ -2).exists_isPhaseAut hι
  obtain ⟨αR, hR⟩ := (htame fun p => 0 ≤ p 1 ∧ 0 ≤ p 0).exists_isPhaseAut hι
  obtain ⟨Θ, hΘ⟩ := (htame fun p => (M : ℤ) ≤ p 1 ∧ p 0 = -1).exists_isPhaseAut hι
  have hF := isPhaseAut_of_finite hι (f := cut (fun p => 0 ≤ p 1 ∧ p 1 < M ∧ p 0 = -1) cube)
    (T₁ := (Finset.range M).image fun y : ℕ => ![-1, (y : ℤ)]) fun p hp =>
      if_neg fun ⟨h1, h2, h3⟩ => hp (Finset.mem_image.2 ⟨(p 1).toNat, by simp; omega,
        funext (Fin.forall_fin_two.2 ⟨h3.symm, by simpa using h1⟩)⟩)
  have hsum : cut (fun p => 0 ≤ p 1 ∧ p 1 < M ∧ p 0 = -1) cube +
      (cut (fun p => 0 ≤ p 1 ∧ p 0 ≤ -2) cube + cut (fun p => 0 ≤ p 1 ∧ 0 ≤ p 0) cube) +
      cut (fun p => (M : ℤ) ≤ p 1 ∧ p 0 = -1) cube = cut (fun p => 0 ≤ p 1) cube := by
    funext p
    simp only [Pi.add_apply, cut]
    by_cases h1 : 0 ≤ p 1
    · rcases lt_trichotomy (p 0) (-1) with h0 | h0 | h0
      · simp [h1, show p 0 ≤ -2 by omega, show ¬ 0 ≤ p 0 by omega, show p 0 ≠ -1 by omega]
      · by_cases h2 : p 1 < M
        · simp [h1, h0, h2]
        · simp [h1, h0, h2, show (M : ℤ) ≤ p 1 by omega]
      · simp [h1, show ¬ p 0 ≤ -2 by omega, show 0 ≤ p 0 by omega, show p 0 ≠ -1 by omega]
    · simp [h1, show ¬ (M : ℤ) ≤ p 1 by omega]
  have he := h.unique hι (hsum ▸ (hF.add hι (hL.add hι hR)).add hι hΘ)
  refine ⟨αL, αR, Θ, isAutOn_cut hL fun p hp => (dependsOn_cube p).mono fun q hq => ?_,
    isAutOn_cut hR fun p hp => (dependsOn_cube p).mono fun q hq => ?_,
    isAutOn_cut hΘ fun p hp => (dependsOn_cube p).mono fun q hq hqθ => ?_, _, he⟩
  · have := mem_square hq
    simp [halfPlane]
    omega
  · have := mem_square hq
    simp [halfPlane]
    omega
  · have h1 := mem_square hq
    rw [mem_planarCone_iff (by linarith [hθ.1, Real.pi_pos]) hθ.2] at hqθ
    have h2 : |(q 0 : ℝ)| ≤ 1 := by exact_mod_cast abs_le.2 ⟨by omega, by omega⟩
    have h3 : (M : ℝ) ≤ |(q 1 : ℝ)| := by exact_mod_cast le_abs.2 (.inl (by omega))
    nlinarith

theorem dependsOn_edge (g : ZMod 2) (p : Fin 2 → ℤ) :
    DependsOn (cst g * edge p : ((Fin 2 → ℤ) → ZMod 2) → ZMod 2) {p, p + e₁} := fun s t h => by
  show g * (s p * s (p + e₁)) = g * (t p * t (p + e₁))
  rw [h p (by simp), h (p + e₁) (by simp)]

theorem isTame_edge (S : (Fin 2 → ℤ) → Prop) [DecidablePred S] (g : ZMod 2) :
    IsTame (cut S fun p => cst g * edge p) :=
  isTame fun p => dependsOn_cut fun _ => (dependsOn_edge _ p).mono fun q hq => by
    simp only [square, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto

/-- The sites of the first axis belong to every cone. -/
theorem mem_planarCone_of_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {p : Fin 2 → ℤ}
    (hp : p 1 = 0) : p ∈ planarCone θ := by
  rw [mem_planarCone_iff (by linarith [hθ.1, Real.pi_pos]) hθ.2, hp, Int.cast_zero, abs_zero]
  exact mul_nonneg (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2).le (abs_nonneg _)

/-- The formal product over the left half of the lowest row is an automorphism of the left half of
every cone. -/
theorem isAutOn_left {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {g : ZMod 2}
    (h : IsPhaseAut ι (cut (fun p => p 1 = 0 ∧ p 0 ≤ -2) fun p => cst g * edge p) α) :
    hι.IsAutOn (planarCone θ ∩ halfPlane 0 false) α :=
  isAutOn_cut h fun p hp => (dependsOn_edge g p).mono (by
    rintro _ (rfl | rfl)
    · exact ⟨mem_planarCone_of_eq_zero hθ hp.1, by simp [halfPlane]; omega⟩
    · exact ⟨mem_planarCone_of_eq_zero hθ (by simpa [e₁_one] using hp.1), by
        simp [halfPlane, e₁_zero]; omega⟩)

/-- The formal product over the right half of the lowest row is an automorphism of the right half of
every cone. -/
theorem isAutOn_right {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {g : ZMod 2}
    (h : IsPhaseAut ι (cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) fun p => cst g * edge p) α) :
    hι.IsAutOn (planarCone θ ∩ halfPlane 0 true) α :=
  isAutOn_cut h fun p hp => (dependsOn_edge g p).mono (by
    rintro _ (rfl | rfl)
    · exact ⟨mem_planarCone_of_eq_zero hθ hp.1, by simpa [halfPlane] using hp.2⟩
    · exact ⟨mem_planarCone_of_eq_zero hθ (by simpa [e₁_one] using hp.1), by
        simp [halfPlane, e₁_zero]; omega⟩)

variable {β : Multiplicative (ZMod 2) → A ≃⋆ₐ[ℂ] A}

/-- **Flipping the upper half plane** changes the formal product of the cubic functions by the
formal product of the edges of the lowest row. -/
theorem inv_mul_mul (h : IsPhaseAut ι (cut (fun p => 0 ≤ p 1) cube) α)
    (hβ : hι.IsOnSiteAction flipHom (halfPlane 1 true) β) (g : Multiplicative (ZMod 2))
    {η : A ≃⋆ₐ[ℂ] A}
    (hη : IsPhaseAut ι (cut (fun p => p 1 = 0) fun p => cst g.toAdd * edge p) η) :
    α⁻¹ * β g * α = η * β g := by
  have h1 := h.add hι (h.conj hβ g)
  rw [add_comm, shift_cut_cube] at h1
  have t2 : IsTame (cut (fun p => 0 ≤ p 1) fun p => cst g.toAdd * (x p * x (p + e₂))) :=
    isTame fun p => dependsOn_cut fun _ s t h => by
      show g.toAdd * (s p * s (p + e₂)) = g.toAdd * (t p * t (p + e₂))
      rw [h p (by simp [square]), h (p + e₂) (by simp [square])]
  have h2 := (((isTame_edge (fun p => 0 ≤ p 1) g.toAdd).isPhaseAut_add_reindex hι
    (Equiv.addRight e₂)).add hι
    (t2.isPhaseAut_add_reindex hι (Equiv.addRight e₁))).add hι (hη.reindex (Equiv.addRight e₂))
  have h3 := h1.unique hι h2
  rw [one_mul, one_mul, ← mul_assoc, ← mul_assoc] at h3
  rw [inv_eq_of_mul_eq_one_right (h.mul_self hι), ← h3, inv_mul_cancel_right]

/-- The formal product over a row is, up to an inner automorphism, the product of the formal
products over its two halves. -/
theorem exists_row_eq (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    {f : (Fin 2 → ℤ) → LocalFun (Fin 2 → ℤ)} {η ηL ηR : A ≃⋆ₐ[ℂ] A}
    (h : IsPhaseAut ι (cut (fun p => p 1 = 0) f) η)
    (hL : IsPhaseAut ι (cut (fun p => p 1 = 0 ∧ p 0 ≤ -2) f) ηL)
    (hR : IsPhaseAut ι (cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) f) ηR) :
    ∃ v : unitary A, η = Unitary.conjStarAlgAut ℂ A v * (ηL * ηR) := by
  have hF := isPhaseAut_of_finite hι (f := cut (fun p => p 1 = 0 ∧ p 0 = -1) f)
    (T₁ := {-e₁}) fun p hp => if_neg fun ⟨h1, h2⟩ =>
      hp (Finset.mem_singleton.2 (funext (Fin.forall_fin_two.2 ⟨h2, h1⟩)))
  have hsum : cut (fun p => p 1 = 0 ∧ p 0 = -1) f + (cut (fun p => p 1 = 0 ∧ p 0 ≤ -2) f +
      cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) f) = cut (fun p => p 1 = 0) f := by
    funext p
    simp only [Pi.add_apply, cut]
    by_cases h1 : p 1 = 0
    · rcases lt_trichotomy (p 0) (-1) with h0 | h0 | h0
      · simp [h1, show p 0 ≤ -2 by omega, show ¬ 0 ≤ p 0 by omega, show p 0 ≠ -1 by omega]
      · simp [h1, h0]
      · simp [h1, show ¬ p 0 ≤ -2 by omega, show 0 ≤ p 0 by omega, show p 0 ≠ -1 by omega]
    · simp [h1]
  exact ⟨_, h.unique hι (hsum ▸ hF.add hι (hL.add hι hR))⟩

/-- Flipping the upper right quadrant changes the edges of the half row by functions that cancel,
except at the origin. -/
theorem shift_cut_edge (g h : ZMod 2) :
    cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) (fun p => cst g * edge p) +
        (fun p => shift (halfPlane 0 true ∩ halfPlane 1 true) g
          (cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) (fun p => cst h * edge p) p)) +
        cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) (fun p => cst (g + h) * edge p) =
      (cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) (fun p => cst (g * h) * x p) +
        cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) (fun p => cst (g * h) * x p) ∘ (Equiv.addRight e₁)) +
      cut (fun p => p = 0) (fun p => cst (g * h) * x p) ∘ (Equiv.addRight e₁) +
      cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) fun _ => cst (g * h) := by
  funext p
  refine ev_ext fun s => ?_
  have key : ∀ a b g h : ZMod 2, g * (a * b) + h * ((a + g) * (b + g)) + (g + h) * (a * b) =
      g * h * a + g * h * b + g * h := by decide
  have hp : p + e₁ = 0 ↔ p 1 = 0 ∧ p 0 = -1 := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Pi.add_apply, e₁_zero, e₁_one, Pi.zero_apply]
    omega
  have hQ : ∀ {q : Fin 2 → ℤ}, q ∈ halfPlane 0 true ∩ halfPlane 1 true ↔ 0 ≤ q 0 ∧ 0 ≤ q 1 := by
    simp [halfPlane]
  simp only [Pi.add_apply, Function.comp_apply, Equiv.coe_addRight, ev_add, ev_shift, ev_cut,
    ev_mul, ev_x, ev_cst, edge, hQ, hp, e₁_zero, e₁_one, add_zero]
  by_cases h1 : p 1 = 0
  · rcases lt_trichotomy (p 0) (-1) with h0 | h0 | h0
    · simp [h1, show ¬ 0 ≤ p 0 by omega, show p 0 ≠ -1 by omega, show ¬ 0 ≤ p 0 + 1 by omega]
    · simp [h1, h0, CharTwo.add_self_eq_zero]
    · simp [h1, show 0 ≤ p 0 by omega, show p 0 ≠ -1 by omega, show 0 ≤ p 0 + 1 by omega, key]
  · simp [h1]

/-- The sign of the qubit at the origin, or one. -/
def originSign (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (a : ZMod 2) : unitary A :=
  ⟨phase ι (cst a * x 0), phase_mem_unitary hι _⟩

/-- **The defect of the half row** is the conjugation with the sign of the qubit at the origin. -/
theorem defect_eq (hβ : hι.IsOnSiteAction flipHom (halfPlane 0 true ∩ halfPlane 1 true) β)
    {ηR : Multiplicative (ZMod 2) → A ≃⋆ₐ[ℂ] A} (hR : ∀ g, IsPhaseAut ι
      (cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) fun p => cst g.toAdd * edge p) (ηR g))
    (g h : Multiplicative (ZMod 2)) : ηR g * β g * ηR h * (β g)⁻¹ * (ηR (g * h))⁻¹ =
      Unitary.conjStarAlgAut ℂ A (originSign hι (g.toAdd * h.toAdd)) := by
  have h1 := ((hR g).add hι ((hR h).conj hβ g)).add hι (hR (g * h))
  rw [toAdd_mul, shift_cut_edge] at h1
  have hx : ∀ a p, DependsOn (cst a * x p : ((Fin 2 → ℤ) → ZMod 2) → ZMod 2) (square p) :=
    fun a p s t h => by
      show a * s p = a * t p
      rw [h p (by simp [square])]
  have t1 : IsTame (cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) fun p => cst (g.toAdd * h.toAdd) * x p) :=
    isTame fun p => dependsOn_cut fun _ => hx _ p
  have h2 := isPhaseAut_of_finite hι (T₁ := {0})
    (f := cut (fun p => p = 0) fun p => cst (g.toAdd * h.toAdd) * x p) fun p hp =>
      if_neg fun h => hp (Finset.mem_singleton.2 h)
  have h3 := ((t1.isPhaseAut_add_reindex hι (Equiv.addRight e₁)).add hι
    (h2.reindex (Equiv.addRight e₁))).add hι (isPhaseAut_one hι
      (f := cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) fun _ => cst (g.toAdd * h.toAdd)) fun p =>
        dependsOn_cut fun _ _ _ _ => rfl)
  rw [inv_eq_of_mul_eq_one_right ((hR (g * h)).mul_self hι), mul_assoc (ηR g), mul_assoc (ηR g),
    h1.unique hι h3, one_mul, mul_one]
  refine congrArg _ (Subtype.ext ?_)
  simp [originSign, cut]

/-! ### The qubit at the origin -/

theorem originSign_mul (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (a b : ZMod 2) :
    (originSign hι a * originSign hι b : A) = originSign hι (a + b) :=
  (phase_add hι _ _).symm.trans (congrArg (phase ι) (ev_ext fun s => (add_mul a b (s 0)).symm))

theorem originSign_mem (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (a : ZMod 2) :
    (originSign hι a : A) ∈ hι.regionAlgebra {0} :=
  phase_mem_regionAlgebra hι _ fun s t h => by
    show a * s 0 = a * t 0
    rw [h 0 rfl]

/-- The diagonal unitary of a constant is a scalar. -/
theorem phase_cst (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (a : ZMod 2) :
    phase ι (cst a) = sign a • 1 := by
  rw [phase_eq hι (cst a) (X := ∅) fun _ _ _ => rfl, ← map_one (ι ∅), ← map_smul]
  refine congrArg (ι ∅) (opMatrix_injective ?_)
  rw [opMatrix_volumeSign, show opMatrix (sign a • (1 : VolumeOp (fun _ => 2) (∅ : Finset _))) =
    sign a • opMatrix 1 from map_smul _ _ _, show opMatrix (1 : VolumeOp (fun _ => 2) ∅) = 1 from
    map_one _, Matrix.smul_one_eq_diagonal]
  rfl

/-- The flips of the upper half plane change the signs of the qubit at the origin by a scalar. -/
theorem onSite_originSign (hβ : hι.IsOnSiteAction flipHom (halfPlane 1 true) β)
    (g : Multiplicative (ZMod 2)) (a : ZMod 2) :
    β g (originSign hι a) = sign (a * g.toAdd) • (originSign hι a : A) := by
  refine (onSite_phase hβ g _).trans ?_
  rw [show shift (halfPlane 1 true) g.toAdd (cst a * x 0) = cst (a * g.toAdd) + cst a * x 0 from
    ev_ext fun s => ?_, phase_add hι, phase_cst hι, smul_mul_assoc, one_mul]
  · rfl
  · rw [ev_shift, ev_mul, ev_add, ev_mul, ev_x, ev_x, ev_cst, ev_cst, ev_cst,
      if_pos (mem_upper.2 le_rfl), mul_add, add_comm]

/-- The values of the sign cocycle. -/
theorem coe_signCocycle (g h k : Multiplicative (ZMod 2)) :
    (groupCohomology.signCocycle g h k : ℂ) = sign (g.toAdd * h.toAdd * k.toAdd) := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [groupCohomology.signCocycle]
  rcases h2 g.toAdd with hg | hg <;> rcases h2 h.toAdd with hh | hh <;>
    rcases h2 k.toAdd with hk | hk <;> simp [hg, hh, hk, sign, ZMod.val_one]

section Implementers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {βU βRU ηL ηR : Multiplicative (ZMod 2) → A ≃⋆ₐ[ℂ] A} {θ : ℝ}
  {αL αR Θ : A ≃⋆ₐ[ℂ] A}

/-- The image of a unitary under a representation implements its conjugation. -/
theorem isImplementer_conj (π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : unitary A) :
    π₀.IsImplementer (Unitary.conjStarAlgAut ℂ A v) ⟨π₀ v, Unitary.map_mem π₀ v.2⟩ := fun a => by
  rw [Unitary.conjStarAlgAut_apply, map_mul, map_mul, map_star]

/-- An automorphism carries the conjugation with a unitary to that with its image. -/
theorem mul_conj_mul_inv (f : A ≃⋆ₐ[ℂ] A) (v : unitary A) :
    f * Unitary.conjStarAlgAut ℂ A v * f⁻¹ =
      Unitary.conjStarAlgAut ℂ A ⟨f v, Unitary.map_mem f v.2⟩ := StarAlgEquiv.ext fun a => by
  show f (v * f.symm a * star (v : A)) = f v * a * star (f v)
  rw [map_mul, map_mul, f.apply_symm_apply, map_star]

/-- The flips of the upper half plane, conjugated by the cubic phases, differ from the flips by the
formal products over the two halves of the lowest row, up to an inner automorphism. -/
theorem exists_factor (hα : IsPhaseAut ι (cut (fun p => 0 ≤ p 1) cube) α)
    (hU : hι.IsOnSiteAction flipHom (halfPlane 1 true) βU)
    (hL : ∀ g, IsPhaseAut ι
      (cut (fun p => p 1 = 0 ∧ p 0 ≤ -2) fun p => cst g.toAdd * edge p) (ηL g))
    (hR : ∀ g, IsPhaseAut ι
      (cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) fun p => cst g.toAdd * edge p) (ηR g))
    (g : Multiplicative (ZMod 2)) :
    ∃ w : unitary A, α⁻¹ * βU g * α = Unitary.conjStarAlgAut ℂ A w * (ηL g * ηR g) * βU g := by
  obtain ⟨η, hη⟩ := (isTame_edge (fun p => p 1 = 0) g.toAdd).exists_isPhaseAut hι
  obtain ⟨w, hw⟩ := exists_row_eq hι hη (hL g) (hR g)
  exact ⟨w, by rw [inv_mul_mul hα hU g hη, hw]⟩

/-- **The unitaries of the index** of the state with the cubic phases: their cocycle is the sign
cocycle. -/
theorem exists_implementers (hα : IsPhaseAut ι (cut (fun p => 0 ≤ p 1) cube) α)
    (hU : hι.IsOnSiteAction flipHom (halfPlane 1 true) βU)
    (hRU : hι.IsOnSiteAction flipHom (halfPlane 0 true ∩ halfPlane 1 true) βRU)
    (hL : ∀ g, IsPhaseAut ι
      (cut (fun p => p 1 = 0 ∧ p 0 ≤ -2) fun p => cst g.toAdd * edge p) (ηL g))
    (hR : ∀ g, IsPhaseAut ι
      (cut (fun p => p 1 = 0 ∧ 0 ≤ p 0) fun p => cst g.toAdd * edge p) (ηR g))
    (hdec : IsHalfPlaneDecomposition hι θ α αL αR Θ) (hinv : ∀ g, ∃ w, π₀.IsImplementer (βU g) w) :
    ∃ (W : Multiplicative (ZMod 2) → unitary (H →L[ℂ] H))
      (u : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → unitary (H →L[ℂ] H)),
      (∀ g, π₀.IsImplementer
        (αL * αR * Θ * (ηL g * ηR g * βU g) * Θ⁻¹ * (αL * αR)⁻¹) (W g)) ∧
      (∀ g h, π₀.IsImplementer
        (αR * (ηR g * βRU g * ηR h * (βRU g)⁻¹ * (ηR (g * h))⁻¹) * αR⁻¹) (u g h)) ∧
      ∀ g h k, (u g h * u (g * h) k : H →L[ℂ] H) = (groupCohomology.signCocycle g h k : ℂ) •
        (W g * u h k * star (W g : H →L[ℂ] H) * u g (h * k)) := by
  obtain ⟨v, hv⟩ := hdec.exists_eq
  have hW : ∀ g, ∃ W, π₀.IsImplementer
      (αL * αR * Θ * (ηL g * ηR g * βU g) * Θ⁻¹ * (αL * αR)⁻¹) W := fun g => by
    obtain ⟨w, hw⟩ := exists_factor hα hU hL hR g
    obtain ⟨W₀, hW₀⟩ := hinv g
    have e : αL * αR * Θ * (ηL g * ηR g * βU g) * Θ⁻¹ * (αL * αR)⁻¹ =
        (Unitary.conjStarAlgAut ℂ A v)⁻¹ * (α * Unitary.conjStarAlgAut ℂ A w * α⁻¹)⁻¹ * βU g *
          Unitary.conjStarAlgAut ℂ A v := by
      have h1 : αL * αR * Θ = (Unitary.conjStarAlgAut ℂ A v)⁻¹ * α := by rw [hv]; group
      have h2 : ηL g * ηR g * βU g = (Unitary.conjStarAlgAut ℂ A w)⁻¹ * (α⁻¹ * βU g * α) := by
        rw [hw]; group
      rw [mul_assoc _ Θ⁻¹, ← mul_inv_rev, h1, h2]
      group
    rw [e, mul_conj_mul_inv]
    exact ⟨_, (((isImplementer_conj π₀ v).inv.mul (isImplementer_conj π₀ _).inv).mul hW₀).mul
      (isImplementer_conj π₀ v)⟩
  choose W hW using hW
  let z : ZMod 2 → unitary A := fun a =>
    ⟨αR (originSign hι a), Unitary.map_mem αR (originSign hι a).2⟩
  refine ⟨W, fun g h => ⟨π₀ (z (g.toAdd * h.toAdd)), Unitary.map_mem π₀ (z _).2⟩, hW,
    fun g h => ?_, fun g h k => ?_⟩
  · rw [defect_eq hRU hR, mul_conj_mul_inv]
    exact isImplementer_conj π₀ _
  have h0 : ∀ a, (αL * αR * Θ) (originSign hι a) = z a := fun a => by
    have h1 := hι.regionAlgebra_mono (Set.singleton_subset_iff.2 (show (0 : Fin 2 → ℤ) ∈
      (planarCone θ)ᶜᶜ by simp [planarCone])) (originSign_mem hι a)
    have h2 := hι.regionAlgebra_mono (Set.singleton_subset_iff.2 (show (0 : Fin 2 → ℤ) ∈
      halfPlane 0 true by simp [halfPlane])) (originSign_mem hι a)
    have h3 := hι.regionAlgebra_mono (show halfPlane 0 true ⊆ (halfPlane 0 false)ᶜ from
      fun p hp => by simpa [halfPlane] using hp)
      ((isAutOn_iff_mem_supportedAut.1 hdec.right).2 _ h2).1
    show αL (αR (Θ _)) = αR _
    rw [hdec.outside.2 _ h1, hdec.left.2 _ h3]
  have h1 : (αL * αR * Θ * (ηL g * ηR g * βU g) * Θ⁻¹ * (αL * αR)⁻¹) (z (h.toAdd * k.toAdd)) =
      sign (h.toAdd * k.toAdd * g.toAdd) • (z (h.toAdd * k.toAdd) : A) := by
    rw [← h0, ← StarAlgEquiv.mul_apply, show αL * αR * Θ * (ηL g * ηR g * βU g) * Θ⁻¹ *
      (αL * αR)⁻¹ * (αL * αR * Θ) = αL * αR * Θ * (ηL g * ηR g * βU g) by group]
    show (αL * αR * Θ) (ηL g (ηR g (βU g _))) = _
    rw [onSite_originSign hU, map_smul, map_smul, map_smul]
    congr 2
    exact (congrArg (ηL g) ((hR g).apply_phase hι _)).trans ((hL g).apply_phase hι _)
  have h2 : ∀ a b, π₀ (z a) * π₀ (z b) = π₀ (z (a + b)) := fun a b => by
    show π₀ (αR _) * π₀ (αR _) = π₀ (αR _)
    rw [← map_mul, ← map_mul, originSign_mul]
  have h3 : ∀ a : ZMod 2, sign (a + a) = 1 := fun a => if_pos (CharTwo.add_self_eq_zero a)
  show π₀ (z _) * π₀ (z _) = _ • (_ * π₀ (z _) * _ * π₀ (z _))
  rw [← hW g, h1, map_smul, smul_mul_assoc, h2, h2, smul_smul, coe_signCocycle, ← sign_add,
    mul_comm (h.toAdd * k.toAdd), ← mul_assoc, h3, one_smul, toAdd_mul, toAdd_mul]
  congr 3
  ring

end Implementers

/-- There is a pure product state that all flips keep. -/
theorem exists_isPureProductState (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ξ ω₀, IsPureProductState hι ξ ω₀ ∧ ∀ (Γ : Set (Fin 2 → ℤ)) (β : Multiplicative (ZMod 2) →
      A ≃⋆ₐ[ℂ] A), hι.IsOnSiteAction flipHom Γ β → ∀ g a, ω₀ (β g a) = ω₀ a := by
  let ζ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ => ((Real.sqrt 2)⁻¹ : ℝ)
  have hζ : ‖ζ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp only [ζ, Complex.norm_real, norm_inv, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt
      zero_le_two]
    norm_num
  obtain ⟨ω₀, h, -⟩ := existsUnique_isPureProductState hι (ξ := fun _ => ζ) fun _ => hζ
  refine ⟨_, ω₀, h, fun Γ β hβ => h.apply_onSite hβ fun g _ => ⟨1, ?_⟩⟩
  rw [Circle.coe_one, one_smul]
  refine WithLp.ofLp_injective 2 (funext fun a => ?_)
  rw [Matrix.ofLp_toEuclideanCLM]
  have h2 : ∀ (a : Fin 2) (g : ZMod 2), ∃ b, ∀ k, bit a = bit k + g ↔ k = b := by decide
  obtain ⟨b, hb⟩ := h2 a g.toAdd
  show ∑ k, (if bit a = bit k + g.toAdd then (1 : ℂ) else 0) * _ = _
  simp [hb, ζ]

end Published.QuantumLattice.CubicState
