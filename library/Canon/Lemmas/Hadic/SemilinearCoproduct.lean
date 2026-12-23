/-
Semilinear ring homomorphisms, coproducts and universal R-matrices.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.SemilinearMultiple

/-!
# Base change of universal R-matrices

Let `σ : k₀⟦X⟧ → k⟦X⟧` be a ring homomorphism that carries the variable to a multiple of the
variable, and let `Θ : A₀ → A` be a `σ`-semilinear ring homomorphism from a `k₀⟦X⟧`-algebra
to a `k⟦X⟧`-algebra, with its completed tensor square `Θ ⊗̂ Θ`.  If `Θ` intertwines two
coproducts, `Θ ⊗̂ Θ` carries the hexagon identities of a universal R-matrix of the first
coproduct to those of its image.

## Main results

* `Hadic.map_completedTensorMap_of_semilinear`, `Hadic.map_completedTensorComm_of_semilinear`:
  the completed tensor products of semilinear ring homomorphisms are natural and commute with
  the flips.
* `Hadic.map_mul_comul_of_semilinear`: the image of an element that intertwines a coproduct
  with its opposite intertwines them on the image of `Θ`.
* `Hadic.IsUniversalRMatrix.map_of_semilinear`: the image of a universal R-matrix is a
  universal R-matrix, as soon as it intertwines the coproduct with its opposite.
-/

open PowerSeries TensorProduct

namespace Hadic

variable {k₀ k : Type*} [CommRing k₀] [CommRing k]

/-- The completed tensor products of semilinear ring homomorphisms are natural: if the
homomorphisms on the factors intertwine two pairs of algebra maps, their completed tensor
products intertwine the completed tensor products of these maps. -/
theorem map_completedTensorMap_of_semilinear (σ : k₀⟦X⟧ →+* k⟦X⟧) {c : k⟦X⟧} (hσ : σ X = c * X)
    {A₀ A₀' B₀ B₀' : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] [Ring A₀'] [Algebra k₀⟦X⟧ A₀']
    [Ring B₀] [Algebra k₀⟦X⟧ B₀] [Ring B₀'] [Algebra k₀⟦X⟧ B₀']
    {A A' B B' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring A'] [Algebra k⟦X⟧ A']
    [Ring B] [Algebra k⟦X⟧ B] [Ring B'] [Algebra k⟦X⟧ B']
    (Θ : A₀ →+* A) (Θ' : A₀' →+* A') (Λ : B₀ →+* B) (Λ' : B₀' →+* B')
    (p₀ : A₀ →ₐ[k₀⟦X⟧] B₀) (q₀ : A₀' →ₐ[k₀⟦X⟧] B₀') (p : A →ₐ[k⟦X⟧] B) (q : A' →ₐ[k⟦X⟧] B')
    (hp : ∀ a, Λ (p₀ a) = p (Θ a)) (hq : ∀ a, Λ' (q₀ a) = q (Θ' a))
    (Θ₂ : completedTensor k₀ A₀ A₀' →+* completedTensor k A A')
    (h₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀'), Θ₂ (r • x) = σ r • Θ₂ x)
    (hT : ∀ (a : A₀) (b : A₀'), Θ₂ (tmul k₀ a b) = tmul k (Θ a) (Θ' b))
    (Λ₂ : completedTensor k₀ B₀ B₀' →+* completedTensor k B B')
    (hΛ₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ B₀ B₀'), Λ₂ (r • x) = σ r • Λ₂ x)
    (hΛT : ∀ (a : B₀) (b : B₀'), Λ₂ (tmul k₀ a b) = tmul k (Λ a) (Λ' b))
    (x : completedTensor k₀ A₀ A₀') :
    Λ₂ (completedTensorMap k₀ p₀ q₀ x) = completedTensorMap k p q (Θ₂ x) := by
  have key : Λ₂.comp (completedTensorMap k₀ p₀ q₀).toRingHom =
      (completedTensorMap k p q).toRingHom.comp Θ₂ := by
    refine completedTensor_ringHom_ext_of_semilinear σ hσ (fun r x => ?_) (fun r x => ?_)
      fun a b => ?_
    · change Λ₂ (completedTensorMap k₀ p₀ q₀ (r • x)) = σ r • Λ₂ (completedTensorMap k₀ p₀ q₀ x)
      rw [map_smul, hΛ₂]
    · change completedTensorMap k p q (Θ₂ (r • x)) = σ r • completedTensorMap k p q (Θ₂ x)
      rw [h₂, map_smul]
    · change Λ₂ (completedTensorMap k₀ p₀ q₀ (tmul k₀ a b)) =
        completedTensorMap k p q (Θ₂ (tmul k₀ a b))
      rw [completedTensorMap_tmul, hΛT, hT, completedTensorMap_tmul, hp, hq]
  exact DFunLike.congr_fun key x

/-- The completed tensor products of semilinear ring homomorphisms commute with the flips. -/
theorem map_completedTensorComm_of_semilinear (σ : k₀⟦X⟧ →+* k⟦X⟧) {c : k⟦X⟧}
    (hσ : σ X = c * X)
    {A₀ A₀' : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] [Ring A₀'] [Algebra k₀⟦X⟧ A₀']
    {A A' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring A'] [Algebra k⟦X⟧ A']
    (Θ : A₀ →+* A) (Θ' : A₀' →+* A')
    (Θ₂ : completedTensor k₀ A₀ A₀' →+* completedTensor k A A')
    (h₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀'), Θ₂ (r • x) = σ r • Θ₂ x)
    (hT : ∀ (a : A₀) (b : A₀'), Θ₂ (tmul k₀ a b) = tmul k (Θ a) (Θ' b))
    (Λ₂ : completedTensor k₀ A₀' A₀ →+* completedTensor k A' A)
    (hΛ₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀' A₀), Λ₂ (r • x) = σ r • Λ₂ x)
    (hΛT : ∀ (b : A₀') (a : A₀), Λ₂ (tmul k₀ b a) = tmul k (Θ' b) (Θ a))
    (x : completedTensor k₀ A₀ A₀') :
    Λ₂ (completedTensorComm k₀ A₀ A₀' x) = completedTensorComm k A A' (Θ₂ x) := by
  have key : Λ₂.comp (completedTensorComm k₀ A₀ A₀').toRingHom =
      (completedTensorComm k A A').toRingHom.comp Θ₂ := by
    refine completedTensor_ringHom_ext_of_semilinear σ hσ (fun r x => ?_) (fun r x => ?_)
      fun a b => ?_
    · change Λ₂ (completedTensorComm k₀ A₀ A₀' (r • x)) =
        σ r • Λ₂ (completedTensorComm k₀ A₀ A₀' x)
      rw [map_smul, hΛ₂]
    · change completedTensorComm k A A' (Θ₂ (r • x)) = σ r • completedTensorComm k A A' (Θ₂ x)
      rw [h₂, map_smul]
    · change Λ₂ (completedTensorComm k₀ A₀ A₀' (tmul k₀ a b)) =
        completedTensorComm k A A' (Θ₂ (tmul k₀ a b))
      rw [completedTensorComm_tmul, hΛT, hT, completedTensorComm_tmul]
  exact DFunLike.congr_fun key x

/-- Let `Θ` be a semilinear ring homomorphism that intertwines two coproducts through its
completed tensor square `Θ₂`.  If `R₀` intertwines `Δ₀ e` with its flip, then `Θ₂ R₀`
intertwines `Δ (Θ e)` with its flip. -/
theorem map_mul_comul_of_semilinear (σ : k₀⟦X⟧ →+* k⟦X⟧) {c : k⟦X⟧} (hσ : σ X = c * X)
    {A₀ : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (Θ : A₀ →+* A) (Θ₂ : completedTensor k₀ A₀ A₀ →+* completedTensor k A A)
    (h₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀), Θ₂ (r • x) = σ r • Θ₂ x)
    (hT : ∀ a b : A₀, Θ₂ (tmul k₀ a b) = tmul k (Θ a) (Θ b))
    (Δ₀ : A₀ →ₐ[k₀⟦X⟧] completedTensor k₀ A₀ A₀) (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (hΔ : ∀ x, Θ₂ (Δ₀ x) = Δ (Θ x)) {R₀ : completedTensor k₀ A₀ A₀} {e : A₀}
    (h₀ : R₀ * Δ₀ e = completedTensorComm k₀ A₀ A₀ (Δ₀ e) * R₀) :
    Θ₂ R₀ * Δ (Θ e) = completedTensorComm k A A (Δ (Θ e)) * Θ₂ R₀ := by
  have e1 : Θ₂ (completedTensorComm k₀ A₀ A₀ (Δ₀ e)) =
      completedTensorComm k A A (Θ₂ (Δ₀ e)) :=
    map_completedTensorComm_of_semilinear σ hσ Θ Θ Θ₂ h₂ hT Θ₂ h₂ hT (Δ₀ e)
  calc Θ₂ R₀ * Δ (Θ e) = Θ₂ R₀ * Θ₂ (Δ₀ e) := by rw [hΔ]
    _ = Θ₂ (R₀ * Δ₀ e) := (map_mul Θ₂ _ _).symm
    _ = Θ₂ (completedTensorComm k₀ A₀ A₀ (Δ₀ e) * R₀) := congrArg Θ₂ h₀
    _ = Θ₂ (completedTensorComm k₀ A₀ A₀ (Δ₀ e)) * Θ₂ R₀ := map_mul Θ₂ _ _
    _ = completedTensorComm k A A (Δ (Θ e)) * Θ₂ R₀ := by rw [e1, hΔ]

/-- Let `Θ` be a semilinear ring homomorphism that intertwines two coproducts through its
completed tensor square `Θ₂`.  The first hexagon identity `(Δ₀ ⊗̂ id)(R₀) = (R₀)₁₃ (R₀)₂₃`
gives the same identity for `Δ` and `Θ₂ R₀`. -/
private theorem map_comul_fst_of_semilinear (σ : k₀⟦X⟧ →+* k⟦X⟧) {c : k⟦X⟧}
    (hσ : σ X = c * X)
    {A₀ : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (Θ : A₀ →+* A) (hΘ : ∀ (r : k₀⟦X⟧) (x : A₀), Θ (r • x) = σ r • Θ x)
    (Θ₂ : completedTensor k₀ A₀ A₀ →+* completedTensor k A A)
    (h₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀), Θ₂ (r • x) = σ r • Θ₂ x)
    (hT : ∀ a b : A₀, Θ₂ (tmul k₀ a b) = tmul k (Θ a) (Θ b))
    (Δ₀ : A₀ →ₐ[k₀⟦X⟧] completedTensor k₀ A₀ A₀) (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (hΔ : ∀ x, Θ₂ (Δ₀ x) = Δ (Θ x)) {R₀ : completedTensor k₀ A₀ A₀}
    (h₀ : completedTensorMap k₀ Δ₀ (AlgHom.id k₀⟦X⟧ A₀) R₀ =
      completedTensorMap k₀ (inl k₀ A₀ A₀) (AlgHom.id k₀⟦X⟧ A₀) R₀ *
        completedTensorMap k₀ (inr k₀ A₀ A₀) (AlgHom.id k₀⟦X⟧ A₀) R₀) :
    completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Θ₂ R₀) =
      completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (Θ₂ R₀) *
        completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (Θ₂ R₀) := by
  have hinl : ∀ a, Θ₂ (inl k₀ A₀ A₀ a) = inl k A A (Θ a) := fun a => by
    rw [inl_apply, hT, map_one, inl_apply]
  have hinr : ∀ a, Θ₂ (inr k₀ A₀ A₀ a) = inr k A A (Θ a) := fun a => by
    rw [inr_apply, hT, map_one, inr_apply]
  have hid : ∀ a, Θ (AlgHom.id k₀⟦X⟧ A₀ a) = AlgHom.id k⟦X⟧ A (Θ a) := fun _ => rfl
  refine Exists.elim (exists_ringHom_completedTensor_of_mul σ hσ Θ₂ h₂ Θ hΘ)
    fun Θ₃ h => ?_
  have h₃ := h.1
  have hT₃ := h.2
  have e1 := map_completedTensorMap_of_semilinear σ hσ Θ Θ Θ₂ Θ Δ₀ (AlgHom.id k₀⟦X⟧ A₀) Δ
    (AlgHom.id k⟦X⟧ A) hΔ hid Θ₂ h₂ hT Θ₃ h₃ hT₃ R₀
  have e2 := map_completedTensorMap_of_semilinear σ hσ Θ Θ Θ₂ Θ (inl k₀ A₀ A₀)
    (AlgHom.id k₀⟦X⟧ A₀) (inl k A A) (AlgHom.id k⟦X⟧ A) hinl hid Θ₂ h₂ hT Θ₃ h₃ hT₃ R₀
  have e3 := map_completedTensorMap_of_semilinear σ hσ Θ Θ Θ₂ Θ (inr k₀ A₀ A₀)
    (AlgHom.id k₀⟦X⟧ A₀) (inr k A A) (AlgHom.id k⟦X⟧ A) hinr hid Θ₂ h₂ hT Θ₃ h₃ hT₃ R₀
  exact e1.symm.trans ((congrArg Θ₃ h₀).trans ((map_mul Θ₃ _ _).trans
    (congrArg₂ (· * ·) e2 e3)))

/-- Let `Θ` be a semilinear ring homomorphism that intertwines two coproducts through its
completed tensor square `Θ₂`.  The second hexagon identity `(id ⊗̂ Δ₀)(R₀) = (R₀)₁₃ (R₀)₁₂`
gives the same identity for `Δ` and `Θ₂ R₀`. -/
private theorem map_comul_snd_of_semilinear (σ : k₀⟦X⟧ →+* k⟦X⟧) {c : k⟦X⟧}
    (hσ : σ X = c * X)
    {A₀ : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (Θ : A₀ →+* A) (hΘ : ∀ (r : k₀⟦X⟧) (x : A₀), Θ (r • x) = σ r • Θ x)
    (Θ₂ : completedTensor k₀ A₀ A₀ →+* completedTensor k A A)
    (h₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀), Θ₂ (r • x) = σ r • Θ₂ x)
    (hT : ∀ a b : A₀, Θ₂ (tmul k₀ a b) = tmul k (Θ a) (Θ b))
    (Δ₀ : A₀ →ₐ[k₀⟦X⟧] completedTensor k₀ A₀ A₀) (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)
    (hΔ : ∀ x, Θ₂ (Δ₀ x) = Δ (Θ x)) {R₀ : completedTensor k₀ A₀ A₀}
    (h₀ : completedTensorMap k₀ (AlgHom.id k₀⟦X⟧ A₀) Δ₀ R₀ =
      completedTensorMap k₀ (AlgHom.id k₀⟦X⟧ A₀) (inr k₀ A₀ A₀) R₀ *
        completedTensorMap k₀ (AlgHom.id k₀⟦X⟧ A₀) (inl k₀ A₀ A₀) R₀) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (Θ₂ R₀) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (Θ₂ R₀) *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (Θ₂ R₀) := by
  have hinl : ∀ a, Θ₂ (inl k₀ A₀ A₀ a) = inl k A A (Θ a) := fun a => by
    rw [inl_apply, hT, map_one, inl_apply]
  have hinr : ∀ a, Θ₂ (inr k₀ A₀ A₀ a) = inr k A A (Θ a) := fun a => by
    rw [inr_apply, hT, map_one, inr_apply]
  have hid : ∀ a, Θ (AlgHom.id k₀⟦X⟧ A₀ a) = AlgHom.id k⟦X⟧ A (Θ a) := fun _ => rfl
  refine Exists.elim (exists_ringHom_completedTensor_of_mul σ hσ Θ hΘ Θ₂ h₂)
    fun Θ₃ h => ?_
  have h₃ := h.1
  have hT₃ := h.2
  have e1 := map_completedTensorMap_of_semilinear σ hσ Θ Θ Θ Θ₂ (AlgHom.id k₀⟦X⟧ A₀) Δ₀
    (AlgHom.id k⟦X⟧ A) Δ hid hΔ Θ₂ h₂ hT Θ₃ h₃ hT₃ R₀
  have e2 := map_completedTensorMap_of_semilinear σ hσ Θ Θ Θ Θ₂ (AlgHom.id k₀⟦X⟧ A₀)
    (inr k₀ A₀ A₀) (AlgHom.id k⟦X⟧ A) (inr k A A) hid hinr Θ₂ h₂ hT Θ₃ h₃ hT₃ R₀
  have e3 := map_completedTensorMap_of_semilinear σ hσ Θ Θ Θ Θ₂ (AlgHom.id k₀⟦X⟧ A₀)
    (inl k₀ A₀ A₀) (AlgHom.id k⟦X⟧ A) (inl k A A) hid hinl Θ₂ h₂ hT Θ₃ h₃ hT₃ R₀
  exact e1.symm.trans ((congrArg Θ₃ h₀).trans ((map_mul Θ₃ _ _).trans
    (congrArg₂ (· * ·) e2 e3)))

/-- **Base change of universal R-matrices.**  Let `Θ` be a semilinear ring homomorphism that
intertwines two coproducts through its completed tensor square `Θ₂`, and let `R₀` be a
universal R-matrix for the first coproduct.  If `Θ₂ R₀` intertwines the second coproduct with
its opposite, it is a universal R-matrix for it: the two hexagon identities are the images of
those of `R₀`. -/
theorem IsUniversalRMatrix.map_of_semilinear (σ : k₀⟦X⟧ →+* k⟦X⟧) {c : k⟦X⟧}
    (hσ : σ X = c * X)
    {A₀ : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (Θ : A₀ →+* A) (hΘ : ∀ (r : k₀⟦X⟧) (x : A₀), Θ (r • x) = σ r • Θ x)
    (Θ₂ : completedTensor k₀ A₀ A₀ →+* completedTensor k A A)
    (h₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀), Θ₂ (r • x) = σ r • Θ₂ x)
    (hT : ∀ a b : A₀, Θ₂ (tmul k₀ a b) = tmul k (Θ a) (Θ b))
    {Δ₀ : A₀ →ₐ[k₀⟦X⟧] completedTensor k₀ A₀ A₀} {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    (hΔ : ∀ x, Θ₂ (Δ₀ x) = Δ (Θ x)) {R₀ : completedTensor k₀ A₀ A₀}
    (h₀ : IsUniversalRMatrix k₀ Δ₀ R₀)
    (hmul : ∀ x : A, Θ₂ R₀ * Δ x = completedTensorComm k A A (Δ x) * Θ₂ R₀) :
    IsUniversalRMatrix k Δ (Θ₂ R₀) :=
  ⟨h₀.isUnit.map Θ₂, hmul,
    map_comul_fst_of_semilinear σ hσ Θ hΘ Θ₂ h₂ hT Δ₀ Δ hΔ h₀.comul_fst,
    map_comul_snd_of_semilinear σ hσ Θ hΘ Θ₂ h₂ hT Δ₀ Δ hΔ h₀.comul_snd⟩

end Hadic
