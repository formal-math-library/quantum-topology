/-
The quotients by two homotopic injective chain maps have the same homology.
-/
import Canon.Lemmas.Homology.MonomialGenerators

/-!
# Homology of the quotients by two homotopic injective chain maps

Let `d` be a square-zero endomorphism of a module `C` and let `U₁`, `U₂` be two endomorphisms
commuting with `d`, each with a linear left inverse, that are homotopic:
`d ∘ H + H ∘ d = U₁ - U₂`.  Let `π₁`, `π₂` be chain maps from `C` onto complexes inside `C`
with kernels the ranges of `U₁` and `U₂`.  Then the two quotient complexes have the same
homology: the class of a cycle `w` of the first quotient, with `d w = U₁ b`, is sent to the
class of `π₂ (w - H b)`, and the inverse is the same map for the homotopy `-H` in the other
direction.  No long exact sequence, no choice of lifts and no field is needed.

As in `SubquotientHomology.splitEquiv`, the statement is made for subquotient homology, the
submodules being homogeneous pieces in the application.

## Main definitions and results

* `SubquotientHomology.HomotopicData`: the hypotheses.
* `SubquotientHomology.swapMap`, `SubquotientHomology.swapEquiv`: the map
  `[w] ↦ [π₂ (w - H b)]` and the linear equivalence that it gives.
* `MonomialGenerators.divVar`: division by a variable on the free module on monomial
  generators, a left inverse of `MonomialGenerators.mulVar`.
* `MonomialGenerators.nonempty_pieceHomology_insert_equiv_insert`: for a family of generators
  `U^m x`, setting to zero one or the other of two variables whose multiplications are
  homotopic gives the same homology in every degree.
-/

namespace SubquotientHomology

variable {k : Type*} [Ring k] {C : Type*} [AddCommGroup C] [Module k C]

section Swap

variable (d d₁ d₂ U₁ U₂ V₁ V₂ H π₁ π₂ : C →ₗ[k] C) (A B A₁ B₁ P₁ Q₁ P₂ Q₂ : Submodule k C)

/-- The hypotheses under which the quotients by `U₁` and by `U₂` have the same homology: `U₁`
and `U₂` are chain maps with linear left inverses `V₁` and `V₂` and `H` is a homotopy between
them; `π₁` and `π₂` are chain maps, to the differentials `d₁` and `d₂`, with kernels the ranges
of `U₁` and `U₂`; they fix the submodules `P₁`, `Q₁` and `P₂`, `Q₂` of `A`, `B` and carry `A`
and `B` into them; and the submodules (homogeneous pieces, in the application) are matched by
`d`, `H`, `U₁` and `U₂` as the degrees dictate. -/
structure HomotopicData : Prop where
  /-- `d` squares to zero. -/
  d_comp_d : d ∘ₗ d = 0
  /-- `V₁` is a left inverse of `U₁`. -/
  V₁_comp_U₁ : V₁ ∘ₗ U₁ = LinearMap.id
  /-- `V₂` is a left inverse of `U₂`. -/
  V₂_comp_U₂ : V₂ ∘ₗ U₂ = LinearMap.id
  /-- `U₁` commutes with `d`. -/
  U₁_comp_d : U₁ ∘ₗ d = d ∘ₗ U₁
  /-- `U₂` commutes with `d`. -/
  U₂_comp_d : U₂ ∘ₗ d = d ∘ₗ U₂
  /-- `H` is a homotopy between `U₁` and `U₂`. -/
  homotopy : d ∘ₗ H + H ∘ₗ d = U₁ - U₂
  /-- `π₁` is a chain map. -/
  π₁_comp_d : π₁ ∘ₗ d = d₁ ∘ₗ π₁
  /-- `π₂` is a chain map. -/
  π₂_comp_d : π₂ ∘ₗ d = d₂ ∘ₗ π₂
  /-- The kernel of `π₁` is the range of `U₁`. -/
  ker_π₁ : LinearMap.ker π₁ = LinearMap.range U₁
  /-- The kernel of `π₂` is the range of `U₂`. -/
  ker_π₂ : LinearMap.ker π₂ = LinearMap.range U₂
  /-- `P₁` lies in `A`. -/
  P₁_le : P₁ ≤ A
  /-- `P₂` lies in `A`. -/
  P₂_le : P₂ ≤ A
  /-- `Q₁` lies in `B`. -/
  Q₁_le : Q₁ ≤ B
  /-- `Q₂` lies in `B`. -/
  Q₂_le : Q₂ ≤ B
  /-- `π₁` fixes `P₁`. -/
  π₁_P₁ : ∀ w ∈ P₁, π₁ w = w
  /-- `π₂` fixes `P₂`. -/
  π₂_P₂ : ∀ w ∈ P₂, π₂ w = w
  /-- `π₁` fixes `Q₁`. -/
  π₁_Q₁ : ∀ w ∈ Q₁, π₁ w = w
  /-- `π₂` fixes `Q₂`. -/
  π₂_Q₂ : ∀ w ∈ Q₂, π₂ w = w
  /-- `π₁` sends `A` into `P₁`. -/
  π₁_A : ∀ c ∈ A, π₁ c ∈ P₁
  /-- `π₂` sends `A` into `P₂`. -/
  π₂_A : ∀ c ∈ A, π₂ c ∈ P₂
  /-- `π₁` sends `B` into `Q₁`. -/
  π₁_B : ∀ c ∈ B, π₁ c ∈ Q₁
  /-- `π₂` sends `B` into `Q₂`. -/
  π₂_B : ∀ c ∈ B, π₂ c ∈ Q₂
  /-- `d` sends `B` into `A`. -/
  d_B : ∀ b ∈ B, d b ∈ A
  /-- `H` sends `A₁` into `A`. -/
  H_A₁ : ∀ a ∈ A₁, H a ∈ A
  /-- `H` sends `B₁` into `B`. -/
  H_B₁ : ∀ b ∈ B₁, H b ∈ B
  /-- An element whose image under `U₁` lies in `A` lies in `B₁`. -/
  U₁_mem_A : ∀ f, U₁ f ∈ A → f ∈ B₁
  /-- An element whose image under `U₂` lies in `A` lies in `B₁`. -/
  U₂_mem_A : ∀ f, U₂ f ∈ A → f ∈ B₁
  /-- An element whose image under `U₁` is the boundary of an element of `A` lies in `A₁`. -/
  U₁_eq_d : ∀ b, ∀ a ∈ A, U₁ b = d a → b ∈ A₁
  /-- An element whose image under `U₂` is the boundary of an element of `A` lies in `A₁`. -/
  U₂_eq_d : ∀ b, ∀ a ∈ A, U₂ b = d a → b ∈ A₁

variable {d d₁ d₂ U₁ U₂ V₁ V₂ H π₁ π₂ A B A₁ B₁ P₁ Q₁ P₂ Q₂}

namespace HomotopicData

variable (h : HomotopicData d d₁ d₂ U₁ U₂ V₁ V₂ H π₁ π₂ A B A₁ B₁ P₁ Q₁ P₂ Q₂)
include h

/-- The hypotheses are symmetric: the two quotients may be exchanged, with the homotopy
`-H`. -/
theorem symm : HomotopicData d d₂ d₁ U₂ U₁ V₂ V₁ (-H) π₂ π₁ A B A₁ B₁ P₂ Q₂ P₁ Q₁ where
  d_comp_d := h.d_comp_d
  V₁_comp_U₁ := h.V₂_comp_U₂
  V₂_comp_U₂ := h.V₁_comp_U₁
  U₁_comp_d := h.U₂_comp_d
  U₂_comp_d := h.U₁_comp_d
  homotopy := by
    rw [LinearMap.comp_neg, LinearMap.neg_comp, ← neg_add, h.homotopy, neg_sub]
  π₁_comp_d := h.π₂_comp_d
  π₂_comp_d := h.π₁_comp_d
  ker_π₁ := h.ker_π₂
  ker_π₂ := h.ker_π₁
  P₁_le := h.P₂_le
  P₂_le := h.P₁_le
  Q₁_le := h.Q₂_le
  Q₂_le := h.Q₁_le
  π₁_P₁ := h.π₂_P₂
  π₂_P₂ := h.π₁_P₁
  π₁_Q₁ := h.π₂_Q₂
  π₂_Q₂ := h.π₁_Q₁
  π₁_A := h.π₂_A
  π₂_A := h.π₁_A
  π₁_B := h.π₂_B
  π₂_B := h.π₁_B
  d_B := h.d_B
  H_A₁ a ha := by
    rw [LinearMap.neg_apply]
    exact neg_mem (h.H_A₁ a ha)
  H_B₁ b hb := by
    rw [LinearMap.neg_apply]
    exact neg_mem (h.H_B₁ b hb)
  U₁_mem_A := h.U₂_mem_A
  U₂_mem_A := h.U₁_mem_A
  U₁_eq_d := h.U₂_eq_d
  U₂_eq_d := h.U₁_eq_d

/-- `d` squares to zero, on elements. -/
theorem d_d (c : C) : d (d c) = 0 := LinearMap.congr_fun h.d_comp_d c

/-- `V₁` is a left inverse of `U₁`, on elements. -/
theorem V₁_U₁ (c : C) : V₁ (U₁ c) = c := LinearMap.congr_fun h.V₁_comp_U₁ c

/-- `U₁` commutes with `d`, on elements. -/
theorem U₁_d (c : C) : U₁ (d c) = d (U₁ c) := LinearMap.congr_fun h.U₁_comp_d c

/-- `U₂` commutes with `d`, on elements. -/
theorem U₂_d (c : C) : U₂ (d c) = d (U₂ c) := LinearMap.congr_fun h.U₂_comp_d c

/-- `π₁` is a chain map, on elements. -/
theorem π₁_d (c : C) : π₁ (d c) = d₁ (π₁ c) := LinearMap.congr_fun h.π₁_comp_d c

/-- `π₂` is a chain map, on elements. -/
theorem π₂_d (c : C) : π₂ (d c) = d₂ (π₂ c) := LinearMap.congr_fun h.π₂_comp_d c

/-- The homotopy, solved for `d (H c)`. -/
theorem d_H (c : C) : d (H c) = U₁ c - U₂ c - H (d c) := by
  have := LinearMap.congr_fun h.homotopy c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at this
  rw [← this]
  abel

/-- `U₁` is injective. -/
theorem injective_U₁ : Function.Injective U₁ :=
  Function.LeftInverse.injective h.V₁_U₁

/-- `π₁` kills the range of `U₁`. -/
theorem π₁_U₁ (c : C) : π₁ (U₁ c) = 0 := by
  have : U₁ c ∈ LinearMap.ker π₁ := h.ker_π₁ ▸ LinearMap.mem_range_self U₁ c
  simpa using this

/-- `π₂` kills the range of `U₂`. -/
theorem π₂_U₂ (c : C) : π₂ (U₂ c) = 0 := by
  have : U₂ c ∈ LinearMap.ker π₂ := h.ker_π₂ ▸ LinearMap.mem_range_self U₂ c
  simpa using this

/-- An element killed by `π₁` is in the range of `U₁`. -/
theorem exists_U₁_eq {c : C} (hc : π₁ c = 0) : ∃ f, U₁ f = c := by
  have : c ∈ LinearMap.range U₁ := h.ker_π₁ ▸ (LinearMap.mem_ker.2 hc)
  simpa using this

/-- An element killed by `π₂` is in the range of `U₂`. -/
theorem exists_U₂_eq {c : C} (hc : π₂ c = 0) : ∃ f, U₂ f = c := by
  have : c ∈ LinearMap.range U₂ := h.ker_π₂ ▸ (LinearMap.mem_ker.2 hc)
  simpa using this

/-- The boundary in `C` of a cycle `w` of the first quotient is `U₁ b` for a cycle `b` of
`A₁`, and `b` is the image of `d w` under the left inverse `V₁`. -/
theorem exists_cycle_of_mem_cyclesIn {w : C} (hw : w ∈ cyclesIn d₁ P₁) :
    ∃ b ∈ A₁, d b = 0 ∧ d w = U₁ b ∧ V₁ (d w) = b := by
  obtain ⟨hw0, hwP⟩ := mem_cyclesIn.1 hw
  have h1 : π₁ (d w) = 0 := by rw [h.π₁_d, h.π₁_P₁ w hwP, hw0]
  obtain ⟨b, hb⟩ := h.exists_U₁_eq h1
  refine ⟨b, h.U₁_eq_d b w (h.P₁_le hwP) hb, ?_, hb.symm, ?_⟩
  · apply h.injective_U₁
    rw [h.U₁_d, hb, h.d_d, map_zero]
  · rw [← hb, h.V₁_U₁]

end HomotopicData

/-- The map `[w] ↦ [π₂ (w - H b)]`, where `d w = U₁ b`, from the homology of the quotient by
`U₁` to the homology of the quotient by `U₂`. -/
def swapMap (h : HomotopicData d d₁ d₂ U₁ U₂ V₁ V₂ H π₁ π₂ A B A₁ B₁ P₁ Q₁ P₂ Q₂) :
    homologyIn d₁ P₁ Q₁ →ₗ[k] homologyIn d₂ P₂ Q₂ :=
  mapIn d₁ d₂ P₁ Q₁ P₂ Q₂ (π₂ ∘ₗ (LinearMap.id - H ∘ₗ V₁ ∘ₗ d))
    (fun w hw => by
      obtain ⟨b, hbA, hdb, hdw, hV⟩ := h.exists_cycle_of_mem_cyclesIn hw
      have hwA := h.P₁_le (mem_cyclesIn.1 hw).2
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hV]
      refine mem_cyclesIn.2 ⟨?_, h.π₂_A _ (sub_mem hwA (h.H_A₁ b hbA))⟩
      rw [← h.π₂_d, map_sub, hdw, h.d_H, hdb, map_zero, sub_zero, sub_sub_cancel, h.π₂_U₂])
    (fun w hw f hf hfw => by
      obtain ⟨-, hwP⟩ := mem_cyclesIn.1 hw
      have hwA := h.P₁_le hwP
      have hfB := h.Q₁_le hf
      have h1 : π₁ (w - d f) = 0 := by
        rw [map_sub, h.π₁_P₁ w hwP, h.π₁_d, h.π₁_Q₁ f hf, hfw, sub_self]
      obtain ⟨e, he⟩ := h.exists_U₁_eq h1
      have heB : e ∈ B₁ := h.U₁_mem_A e (he ▸ sub_mem hwA (h.d_B f hfB))
      have hw' : w = d f + U₁ e := by rw [he]; abel
      have hV : V₁ (d w) = d e := by
        rw [hw', map_add, h.d_d, zero_add, ← h.U₁_d, h.V₁_U₁]
      refine ⟨π₂ (f + H e), h.π₂_B _ (add_mem hfB (h.H_B₁ e heB)), ?_⟩
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hV]
      rw [← h.π₂_d, map_add, h.d_H]
      have h2 : d f + (U₁ e - U₂ e - H (d e)) = w - H (d e) - U₂ e := by rw [hw']; abel
      rw [h2, map_sub π₂ _ (U₂ e), h.π₂_U₂, sub_zero])

/-- `swapMap` sends the class of a cycle `w` to the class of `π₂ (w - H (V₁ (d w)))`. -/
theorem swapMap_mk (h : HomotopicData d d₁ d₂ U₁ U₂ V₁ V₂ H π₁ π₂ A B A₁ B₁ P₁ Q₁ P₂ Q₂)
    (w : cyclesIn d₁ P₁) :
    ∃ hw', swapMap h (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨π₂ (w - H (V₁ (d w))), hw'⟩ :=
  ⟨_, rfl⟩

/-- Going to the other quotient and back, with the opposite homotopy, is the identity. -/
theorem swapMap_swapMap {H' : C →ₗ[k] C}
    (h : HomotopicData d d₁ d₂ U₁ U₂ V₁ V₂ H π₁ π₂ A B A₁ B₁ P₁ Q₁ P₂ Q₂)
    (h' : HomotopicData d d₂ d₁ U₂ U₁ V₂ V₁ H' π₂ π₁ A B A₁ B₁ P₂ Q₂ P₁ Q₁) (hH : H' = -H)
    (x : homologyIn d₁ P₁ Q₁) : swapMap h' (swapMap h x) = x := by
  subst hH
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hbA, hdb, hdw, hV⟩ := h.exists_cycle_of_mem_cyclesIn hw
  obtain ⟨-, hwP⟩ := mem_cyclesIn.1 hw
  have hwA := h.P₁_le hwP
  obtain ⟨hw', h1⟩ := swapMap_mk h ⟨w, hw⟩
  rw [h1]
  obtain ⟨hw'', h2⟩ := swapMap_mk h' ⟨_, hw'⟩
  rw [h2, Submodule.Quotient.eq, mem_boundariesIn]
  obtain ⟨w', hw'def⟩ : ∃ w', w' = π₂ (w - H (V₁ (d w))) := ⟨_, rfl⟩
  have hw'P : w' ∈ P₂ := by
    rw [hw'def]
    exact (mem_cyclesIn.1 hw').2
  have hw'b : w' = π₂ (w - H b) := by rw [hw'def, hV]
  have h3 : π₂ (w - H b - w') = 0 := by
    rw [map_sub, h.π₂_P₂ w' hw'P, hw'b, sub_self]
  obtain ⟨γ, hγ⟩ := h.exists_U₂_eq h3
  have hγB : γ ∈ B₁ :=
    h.U₂_mem_A γ (hγ ▸ sub_mem (sub_mem hwA (h.H_A₁ b hbA)) (h.P₂_le hw'P))
  have hw'eq : w' = w - H b - U₂ γ := by rw [hγ]; abel
  have hdw' : d w' = U₂ (b - d γ) := by
    rw [hw'eq, map_sub, map_sub, hdw, h.d_H, hdb, map_zero, sub_zero, ← h.U₂_d, map_sub]
    abel
  have hV' : V₂ (d w') = b - d γ := by rw [hdw', h'.V₁_U₁]
  refine ⟨π₁ (H γ), h.π₁_B _ (h.H_B₁ γ hγB), ?_⟩
  change d₁ (π₁ (H γ)) =
    π₁ (π₂ (w - H (V₁ (d w))) - (-H) (V₂ (d (π₂ (w - H (V₁ (d w))))))) - w
  have h4 : w' + H (b - d γ) = w - U₁ γ + (U₁ γ - U₂ γ - H (d γ)) := by
    rw [hw'eq, map_sub]
    abel
  rw [← hw'def, hV', LinearMap.neg_apply, sub_neg_eq_add, ← h.π₁_d, h.d_H, h4, map_add,
    map_sub π₁ w, h.π₁_U₁, sub_zero, h.π₁_P₁ w hwP, add_sub_cancel_left]

/-- **Two homotopic injective chain maps have quotients with the same homology.** -/
noncomputable def swapEquiv
    (h : HomotopicData d d₁ d₂ U₁ U₂ V₁ V₂ H π₁ π₂ A B A₁ B₁ P₁ Q₁ P₂ Q₂) :
    homologyIn d₁ P₁ Q₁ ≃ₗ[k] homologyIn d₂ P₂ Q₂ :=
  LinearEquiv.ofLinearMap (swapMap h) (swapMap h.symm)
    (LinearMap.ext fun x => swapMap_swapMap h.symm h (neg_neg H).symm x)
    (LinearMap.ext fun x => swapMap_swapMap h h.symm rfl x)

end Swap

end SubquotientHomology

namespace MonomialGenerators

open SubquotientHomology

variable {k : Type*} [Ring k] {σ ι : Type*} [DecidableEq ι] {Γ : Type*} [AddCommGroup Γ]

section DivVar

variable (k σ)

/-- Division by the variable `U_j`: the generator `(x, m + e_j)` goes to `(x, m)`, and the
generators in which `U_j` does not occur go to zero. -/
noncomputable def divVar (j : ι) : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k) :=
  Finsupp.lcomapDomain (fun p : σ × (ι → ℕ) => (p.1, p.2 + Pi.single j 1))
    (injective_addSingle j)

/-- Division by `U_j` is a left inverse of multiplication by `U_j`. -/
theorem divVar_comp_mulVar (j : ι) : divVar k σ j ∘ₗ mulVar k σ j = LinearMap.id := by
  refine LinearMap.ext fun c => Finsupp.ext fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  exact mulVar_apply_add j c p

end DivVar

section Swap

variable {deg : σ × (ι → ℕ) → Γ} {Z : Finset ι}

omit [DecidableEq ι] [AddCommGroup Γ] in
/-- The piece for a larger set of variables lies in the piece for a smaller one. -/
theorem piece_mono {Z Z' : Finset ι} (h : Z ⊆ Z') (g : Γ) :
    piece k deg Z' g ≤ piece k deg Z g := by
  intro c hc
  rw [mem_piece] at hc ⊢
  exact fun p hp => ⟨fun i hi => (hc p hp).1 i (h hi), (hc p hp).2⟩

omit [DecidableEq ι] [AddCommGroup Γ] in
/-- `killVar j` fixes the piece for a set of variables containing `j`. -/
theorem killVar_eq_self_of_mem_piece {j : ι} (hj : j ∈ Z) {g : Γ} {c : (σ × (ι → ℕ)) →₀ k}
    (hc : c ∈ piece k deg Z g) : killVar k σ j c = c :=
  killVar_eq_self j c fun p hp => ((mem_piece.1 hc) p hp).1 j hj

/-- **Two variables.** Let `d`, `d₁`, `d₂` be endomorphisms of the free module on the
generators `(x, m)`, with `d` of square zero, homogeneous of degree `δ`, commuting with
multiplication by `U_a` and by `U_b`, and with `killVar a ∘ d = d₁ ∘ killVar a` and
`killVar b ∘ d = d₂ ∘ killVar b`.  If the variables `U_a` and `U_b` have the same degree `w`
and `H` is a homotopy between the multiplications by them, homogeneous of degree `w - δ`, then
the hypotheses of `SubquotientHomology.swapEquiv` hold for the pieces of degree `g`. -/
theorem homotopicData_mulVar_killVar {a b : ι} {w δ : Γ}
    {d d₁ d₂ H : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k)}
    (hwa : ∀ p : σ × (ι → ℕ), deg (p.1, p.2 + Pi.single a 1) = deg p + w)
    (hwb : ∀ p : σ × (ι → ℕ), deg (p.1, p.2 + Pi.single b 1) = deg p + w)
    (hdd : d ∘ₗ d = 0) (hUa : mulVar k σ a ∘ₗ d = d ∘ₗ mulVar k σ a)
    (hUb : mulVar k σ b ∘ₗ d = d ∘ₗ mulVar k σ b)
    (hH : d ∘ₗ H + H ∘ₗ d = mulVar k σ a - mulVar k σ b)
    (hπa : killVar k σ a ∘ₗ d = d₁ ∘ₗ killVar k σ a)
    (hπb : killVar k σ b ∘ₗ d = d₂ ∘ₗ killVar k σ b)
    (hd : ∀ g, ∀ c ∈ piece k deg Z g, d c ∈ piece k deg Z (g + δ))
    (hHdeg : ∀ g, ∀ c ∈ piece k deg Z g, H c ∈ piece k deg Z (g + (w - δ))) (g : Γ) :
    HomotopicData d d₁ d₂ (mulVar k σ a) (mulVar k σ b) (divVar k σ a) (divVar k σ b) H
      (killVar k σ a) (killVar k σ b)
      (piece k deg Z g) (piece k deg Z (g - δ))
      (piece k deg Z (g - (w - δ))) (piece k deg Z (g - (w - δ) - δ))
      (piece k deg (insert a Z) g) (piece k deg (insert a Z) (g - δ))
      (piece k deg (insert b Z) g) (piece k deg (insert b Z) (g - δ)) where
  d_comp_d := hdd
  V₁_comp_U₁ := divVar_comp_mulVar k σ a
  V₂_comp_U₂ := divVar_comp_mulVar k σ b
  U₁_comp_d := hUa
  U₂_comp_d := hUb
  homotopy := hH
  π₁_comp_d := hπa
  π₂_comp_d := hπb
  ker_π₁ := ker_killVar a
  ker_π₂ := ker_killVar b
  P₁_le := piece_mono (Finset.subset_insert a Z) g
  P₂_le := piece_mono (Finset.subset_insert b Z) g
  Q₁_le := piece_mono (Finset.subset_insert a Z) (g - δ)
  Q₂_le := piece_mono (Finset.subset_insert b Z) (g - δ)
  π₁_P₁ _ hw := killVar_eq_self_of_mem_piece (Finset.mem_insert_self a Z) hw
  π₂_P₂ _ hw := killVar_eq_self_of_mem_piece (Finset.mem_insert_self b Z) hw
  π₁_Q₁ _ hw := killVar_eq_self_of_mem_piece (Finset.mem_insert_self a Z) hw
  π₂_Q₂ _ hw := killVar_eq_self_of_mem_piece (Finset.mem_insert_self b Z) hw
  π₁_A c hc := by
    rw [← map_killVar_piece a]
    exact Submodule.mem_map_of_mem hc
  π₂_A c hc := by
    rw [← map_killVar_piece b]
    exact Submodule.mem_map_of_mem hc
  π₁_B c hc := by
    rw [← map_killVar_piece a]
    exact Submodule.mem_map_of_mem hc
  π₂_B c hc := by
    rw [← map_killVar_piece b]
    exact Submodule.mem_map_of_mem hc
  d_B b hb := by
    have := hd _ b hb
    rwa [sub_add_cancel] at this
  H_A₁ a ha := by
    have := hHdeg _ a ha
    rwa [sub_add_cancel] at this
  H_B₁ b hb := by
    have := hHdeg _ b hb
    rwa [piece_congr (show g - (w - δ) - δ + (w - δ) = g - δ by abel)] at this
  U₁_mem_A f hf := by
    have := mem_piece_of_mulVar_mem hwa hf
    rwa [piece_congr (show g - w = g - (w - δ) - δ by abel)] at this
  U₂_mem_A f hf := by
    have := mem_piece_of_mulVar_mem hwb hf
    rwa [piece_congr (show g - w = g - (w - δ) - δ by abel)] at this
  U₁_eq_d b a ha hb := by
    have h1 := hd _ a ha
    rw [← hb] at h1
    have := mem_piece_of_mulVar_mem hwa h1
    rwa [piece_congr (show g + δ - w = g - (w - δ) by abel)] at this
  U₂_eq_d b a ha hb := by
    have h1 := hd _ a ha
    rw [← hb] at h1
    have := mem_piece_of_mulVar_mem hwb h1
    rwa [piece_congr (show g + δ - w = g - (w - δ) by abel)] at this

/-- **Setting one or the other of two homotopic variables to zero.** Under the hypotheses of
`MonomialGenerators.homotopicData_mulVar_killVar`, the homology of `d₁` on the generators
without the variables of `insert a Z` and the homology of `d₂` on the generators without the
variables of `insert b Z` are linearly equivalent in every degree. -/
theorem nonempty_pieceHomology_insert_equiv_insert {a b : ι} {w δ : Γ}
    {d d₁ d₂ H : ((σ × (ι → ℕ)) →₀ k) →ₗ[k] ((σ × (ι → ℕ)) →₀ k)}
    (hwa : ∀ p : σ × (ι → ℕ), deg (p.1, p.2 + Pi.single a 1) = deg p + w)
    (hwb : ∀ p : σ × (ι → ℕ), deg (p.1, p.2 + Pi.single b 1) = deg p + w)
    (hdd : d ∘ₗ d = 0) (hUa : mulVar k σ a ∘ₗ d = d ∘ₗ mulVar k σ a)
    (hUb : mulVar k σ b ∘ₗ d = d ∘ₗ mulVar k σ b)
    (hH : d ∘ₗ H + H ∘ₗ d = mulVar k σ a - mulVar k σ b)
    (hπa : killVar k σ a ∘ₗ d = d₁ ∘ₗ killVar k σ a)
    (hπb : killVar k σ b ∘ₗ d = d₂ ∘ₗ killVar k σ b)
    (hd : ∀ g, ∀ c ∈ piece k deg Z g, d c ∈ piece k deg Z (g + δ))
    (hHdeg : ∀ g, ∀ c ∈ piece k deg Z g, H c ∈ piece k deg Z (g + (w - δ))) (g : Γ) :
    Nonempty (pieceHomology d₁ deg δ (insert a Z) g ≃ₗ[k]
      pieceHomology d₂ deg δ (insert b Z) g) :=
  ⟨swapEquiv (homotopicData_mulVar_killVar hwa hwb hdd hUa hUb hH hπa hπb hd hHdeg g)⟩

end Swap

end MonomialGenerators
