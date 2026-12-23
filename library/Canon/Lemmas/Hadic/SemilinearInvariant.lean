/-
Universal invariants of bottom tangles under semilinear ring homomorphisms.
-/
import Canon.Hadic.BottomTangleInvariant
import Canon.Lemmas.Hadic.SemilinearMultiple

/-!
# Universal invariants and semilinear ring homomorphisms

Let `σ : k₀⟦X⟧ → k⟦X⟧` be a ring homomorphism that carries the variable to a multiple of the
variable, and let `Θ : A₀ → A` be a `σ`-semilinear ring homomorphism.  It has completed tensor
powers `A₀^{⊗̂ n} → A^{⊗̂ n}`.  When `Θ` carries the antipode, the universal R-matrix and the
balancing element of one topological ribbon Hopf algebra to those of the other, they carry the
universal invariant of every bottom tangle to the universal invariant.

## Main results

* `Hadic.exists_ringHom_completedPower_of_mul`: the completed tensor powers of `Θ`.
* `Hadic.map_bottomTangleInvariant_of_semilinear`: the universal invariants.
-/

open PowerSeries TensorProduct Diagram.Sliced

namespace Hadic

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (σ : k₀⟦X⟧ →+* k⟦X⟧) {c : k⟦X⟧}
  (hσ : σ X = c * X)

include hσ in
/-- Two semilinear additive maps from a completion to a separated module are equal when they agree
on the image of the algebra that is completed. -/
theorem completion_addMonoidHom_ext_of_semilinear {S₀ : Type*} [Ring S₀] [Algebra k₀⟦X⟧ S₀]
    {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V]
    {Φ₁ Φ₂ : completion k₀ S₀ →+ V} (h₁ : ∀ (r : k₀⟦X⟧) x, Φ₁ (r • x) = σ r • Φ₁ x)
    (h₂ : ∀ (r : k₀⟦X⟧) x, Φ₂ (r • x) = σ r • Φ₂ x)
    (h : ∀ s : S₀, Φ₁ (toCompletion k₀ S₀ s) = Φ₂ (toCompletion k₀ S₀ s)) : Φ₁ = Φ₂ := by
  refine AddMonoidHom.ext fun x => ?_
  rw [← sub_eq_zero]
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k₀ S₀ x n
  refine ⟨c ^ n • (Φ₁ y - Φ₂ y), ?_⟩
  rw [map_add, map_add, h s, h₁, h₂, map_pow, hσ, mul_pow, add_sub_add_left_eq_sub, ← smul_sub,
    mul_comm, mul_smul]

variable {A₀ A : Type*} [Ring A₀] [Algebra k₀⟦X⟧ A₀] [Ring A] [Algebra k⟦X⟧ A]

include hσ in
/-- The completed tensor power of a semilinear ring homomorphism: a semilinear ring homomorphism
between the completed tensor powers that sends `a₁ ⊗̂ ⋯ ⊗̂ aₙ` to `Θ a₁ ⊗̂ ⋯ ⊗̂ Θ aₙ`. -/
theorem exists_ringHom_completedPower_of_mul (Θ : A₀ →+* A)
    (hΘ : ∀ (r : k₀⟦X⟧) (x : A₀), Θ (r • x) = σ r • Θ x) (n : ℕ) :
    ∃ Θn : completedPower k₀ A₀ n →+* completedPower k A n,
      (∀ (r : k₀⟦X⟧) x, Θn (r • x) = σ r • Θn x) ∧
        ∀ a : Fin n → A₀, Θn (toCompletion k₀ _ (PiTensorProduct.tprod k₀⟦X⟧ a)) =
          toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => Θ (a i)) := by
  let : Algebra k₀⟦X⟧ (completedPower k A n) := Algebra.compHom _ σ
  have hup : ∀ [DecidableEq (Fin n)] (a : Fin n → A₀) (i : Fin n) (x : A₀),
      (fun j => Θ (Function.update a i x j)) = Function.update (fun j => Θ (a j)) i (Θ x) :=
    fun a i x => Function.comp_update Θ a i x
  let m : MultilinearMap k₀⟦X⟧ (fun _ : Fin n => A₀) (completedPower k A n) :=
    { toFun := fun a => toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => Θ (a i))
      map_update_add' := fun a i x y => by
        rw [hup, hup, hup, map_add, MultilinearMap.map_update_add, map_add]
      map_update_smul' := fun a i r x => by
        rw [hup, hup, hΘ, MultilinearMap.map_update_smul]
        exact map_smul (toCompletion k (⨂[k⟦X⟧] _ : Fin n, A)) (σ r) _ }
  let φ := PiTensorProduct.liftAlgHom m
    ((congrArg (fun v => toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ v))
      (funext fun _ => map_one Θ)).trans (map_one _)) fun a b => by
    change toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => Θ (a i * b i)) = _
    simp only [map_mul]
    rw [← Pi.mul_def, ← PiTensorProduct.tprod_mul_tprod, map_mul]
    rfl
  obtain ⟨Θn, h1, h2⟩ := exists_ringHom_completion_of_mul σ hσ φ.toRingHom fun r s => map_smul φ r s
  refine ⟨Θn, h1, fun a => ?_⟩
  rw [h2]
  exact PiTensorProduct.lift.tprod a

section Beads

variable (Θ : A₀ →+* A) (Θ₂ : completedTensor k₀ A₀ A₀ →+* completedTensor k A A)
  (h₂ : ∀ (r : k₀⟦X⟧) (x : completedTensor k₀ A₀ A₀), Θ₂ (r • x) = σ r • Θ₂ x)
  (hT : ∀ a b : A₀, Θ₂ (tmul k₀ a b) = tmul k (Θ a) (Θ b)) {N n : ℕ}
  (ΘN : completedPower k₀ A₀ N →+* completedPower k A N)
  (hN : ∀ (r : k₀⟦X⟧) x, ΘN (r • x) = σ r • ΘN x)
  (hNt : ∀ a : Fin N → A₀, ΘN (toCompletion k₀ _ (PiTensorProduct.tprod k₀⟦X⟧ a)) =
    toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => Θ (a i)))

include hNt in
/-- An element in one factor is carried to its image in that factor. -/
private theorem map_singleAlgHom (p : Fin N) (a : A₀) :
    ΘN (toCompletion k₀ _ (PiTensorProduct.singleAlgHom (R := k₀⟦X⟧) (A := fun _ => A₀) p a)) =
      toCompletion k _ (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) p (Θ a)) := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply, hNt]
  congr 2
  funext i
  exact Pi.apply_mulSingle (fun _ => Θ) (fun _ => map_one Θ) p a i

include hσ h₂ hT hN hNt in
/-- A two-tensor in two factors is carried to its image in these factors. -/
private theorem map_twoTensor (p q : Fin N) (R : completedTensor k₀ A₀ A₀) :
    ΘN (completionLinearMap k₀ (LinearMap.mul' k₀⟦X⟧ (⨂[k₀⟦X⟧] _ : Fin N, A₀) ∘ₗ
        TensorProduct.map
          (PiTensorProduct.singleAlgHom (R := k₀⟦X⟧) (A := fun _ => A₀) p).toLinearMap
          (PiTensorProduct.singleAlgHom (R := k₀⟦X⟧) (A := fun _ => A₀) q).toLinearMap) R) =
      completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin N, A) ∘ₗ
        TensorProduct.map
          (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) p).toLinearMap
          (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) q).toLinearMap) (Θ₂ R) := by
  set F₀ := completionLinearMap k₀ (LinearMap.mul' k₀⟦X⟧ (⨂[k₀⟦X⟧] _ : Fin N, A₀) ∘ₗ
    TensorProduct.map (PiTensorProduct.singleAlgHom (R := k₀⟦X⟧) (A := fun _ => A₀) p).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k₀⟦X⟧) (A := fun _ => A₀) q).toLinearMap) with hF₀
  set F := completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin N, A) ∘ₗ
    TensorProduct.map (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) p).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) q).toLinearMap) with hF
  have key : ΘN.toAddMonoidHom.comp F₀.toAddMonoidHom =
      F.toAddMonoidHom.comp Θ₂.toAddMonoidHom := by
    refine completion_addMonoidHom_ext_of_semilinear σ hσ (fun r x => ?_) (fun r x => ?_)
      fun s => ?_
    · change ΘN (F₀ (r • x)) = σ r • ΘN (F₀ x)
      rw [map_smul, hN]
    · change F (Θ₂ (r • x)) = σ r • F (Θ₂ x)
      rw [h₂, map_smul]
    · change ΘN (F₀ (toCompletion k₀ _ s)) = F (Θ₂ (toCompletion k₀ _ s))
      induction s using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b =>
        have e : Θ₂ (toCompletion k₀ _ (a ⊗ₜ[k₀⟦X⟧] b)) = toCompletion k _ (Θ a ⊗ₜ[k⟦X⟧] Θ b) :=
          hT a b
        rw [e, hF₀, hF, completionLinearMap_toCompletion, completionLinearMap_toCompletion]
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
          AlgHom.toLinearMap_apply, map_mul]
        rw [map_singleAlgHom Θ ΘN hNt, map_singleAlgHom Θ ΘN hNt]
      | add x y hx hy => simp only [map_add, hx, hy]
  exact DFunLike.congr_fun key R

include hσ h₂ hT hN hNt in
/-- The element at a slot is carried to the element at the slot for the images of the two-tensors
and of the balancing element. -/
private theorem map_slotElement (R Rinv : completedTensor k₀ A₀ A₀) (g ginv : A₀)
    (slots : List (ℕ × Bead)) (p : Fin N) :
    ΘN (slotElement k₀ R Rinv g ginv N slots p) =
      slotElement k (Θ₂ R) (Θ₂ Rinv) (Θ g) (Θ ginv) N slots p := by
  rcases hp : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | inv⟩
  all_goals simp only [slotElement, hp, map_one]
  · split_ifs with h
    · exact map_twoTensor σ hσ Θ Θ₂ h₂ hT ΘN hN hNt p _ Rinv
    · exact map_twoTensor σ hσ Θ Θ₂ h₂ hT ΘN hN hNt p _ R
    · exact map_one _
  · rw [map_singleAlgHom Θ ΘN hNt]
    split_ifs <;> rfl

variable (Θn : completedPower k₀ A₀ n →+* completedPower k A n)
  (hn : ∀ (r : k₀⟦X⟧) x, Θn (r • x) = σ r • Θn x)
  (hnt : ∀ a : Fin n → A₀, Θn (toCompletion k₀ _ (PiTensorProduct.tprod k₀⟦X⟧ a)) =
    toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => Θ (a i)))
  (S₀ : A₀ →ₗ[k₀⟦X⟧] A₀) (S : A →ₗ[k⟦X⟧] A) (hS : ∀ x, Θ (S₀ x) = S (Θ x))

include hnt hS in
/-- The content of a slot, put in the factor of its strand. -/
private theorem map_slotMap (s : Option (ℕ × Bead)) (a : A₀) :
    Θn (toCompletion k₀ _ (Hopf.slotMap k₀⟦X⟧ S₀ n s a)) =
      toCompletion k _ (Hopf.slotMap k⟦X⟧ S n s (Θ a)) := by
  rcases s with _ | ⟨i, ⟨c, l, inv, _ | _⟩ | inv⟩
  all_goals simp only [Hopf.slotMap, LinearMap.zero_apply, map_zero]
  all_goals split_ifs with h
  all_goals simp only [LinearMap.zero_apply, map_zero, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_singleAlgHom Θ Θn hnt, hS]

include hσ hN hNt hn hnt hS in
/-- The product of the contents of the slots along the strands. -/
private theorem map_beadMul (slots : List (ℕ × Bead)) (x : completedPower k₀ A₀ N) :
    Θn (completionLinearMap k₀ (PiTensorProduct.lift (Hopf.beadMul k₀⟦X⟧ S₀ n N slots)) x) =
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n N slots)) (ΘN x) := by
  set F₀ := completionLinearMap k₀ (PiTensorProduct.lift (Hopf.beadMul k₀⟦X⟧ S₀ n N slots)) with hF₀
  set F := completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n N slots)) with hF
  have key : Θn.toAddMonoidHom.comp F₀.toAddMonoidHom =
      F.toAddMonoidHom.comp ΘN.toAddMonoidHom := by
    refine completion_addMonoidHom_ext_of_semilinear σ hσ (fun r x => ?_) (fun r x => ?_)
      fun s => ?_
    · change Θn (F₀ (r • x)) = σ r • Θn (F₀ x)
      rw [map_smul, hn]
    · change F (ΘN (r • x)) = σ r • F (ΘN x)
      rw [hN, map_smul]
    · change Θn (F₀ (toCompletion k₀ _ s)) = F (ΘN (toCompletion k₀ _ s))
      induction s using PiTensorProduct.induction_on with
      | smul_tprod r a =>
        have e : toCompletion k₀ (⨂[k₀⟦X⟧] _ : Fin N, A₀) (r • PiTensorProduct.tprod k₀⟦X⟧ a) =
            r • toCompletion k₀ _ (PiTensorProduct.tprod k₀⟦X⟧ a) := map_smul _ r _
        rw [e, map_smul, hn, hN, map_smul, hNt, hF₀, hF, completionLinearMap_toCompletion,
          completionLinearMap_toCompletion, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
        congr 1
        simp only [Hopf.beadMul, MultilinearMap.compLinearMap_apply,
          MultilinearMap.mkPiAlgebraFin_apply]
        rw [map_list_prod, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
          List.map_ofFn]
        refine congrArg (fun f => (List.ofFn f).prod) (funext fun p => ?_)
        exact map_slotMap Θ Θn hnt S₀ S hS _ _
      | add x y hx hy => simp only [map_add, hx, hy]
  exact DFunLike.congr_fun key x

/-- The inverse of a unit is carried to the inverse. -/
private theorem map_ringInverse {M M' : Type*} [Ring M] [Ring M'] (f : M →+* M') {x : M}
    (hx : IsUnit x) : f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map f.toMonoidHom u)).symm

include hσ h₂ hT hn hnt hS in
/-- **Universal invariants under semilinear ring homomorphisms.**  Let `Θ` be a semilinear ring
homomorphism, `Θ₂` its completed tensor square and `Θn` its `n`-th completed tensor power.  If `Θ`
carries `S₀` to `S`, then for every invertible two-tensor `R` and every invertible `κ` the universal
invariant of a bottom tangle for `S₀`, `R`, `κ` is carried by `Θn` to the universal invariant for
`S`, `Θ₂ R`, `Θ κ`. -/
theorem map_bottomTangleInvariant_of_semilinear
    (hΘ : ∀ (r : k₀⟦X⟧) (x : A₀), Θ (r • x) = σ r • Θ x) {R : completedTensor k₀ A₀ A₀}
    (hR : IsUnit R) {κ : A₀} (hκ : IsUnit κ) (w : List (List Diagram.Elementary)) :
    Θn (bottomTangleInvariant k₀ S₀ R κ w n) =
      bottomTangleInvariant k S (Θ₂ R) (Θ κ) w n := by
  unfold bottomTangleInvariant
  split_ifs
  · generalize (List.range n).map _ = code
    obtain ⟨ΘN, hN, hNt⟩ := exists_ringHom_completedPower_of_mul σ hσ Θ hΘ
      (Hopf.beadSlots code).length
    rw [beadProduct, beadProduct, map_beadMul σ hσ Θ ΘN hN hNt Θn hn hnt S₀ S hS, map_list_prod,
      List.map_ofFn, ← map_ringInverse Θ₂ hR, ← map_ringInverse Θ hκ]
    refine congrArg (fun f => completionLinearMap k _ (List.ofFn f).prod) (funext fun p => ?_)
    exact map_slotElement σ hσ Θ Θ₂ h₂ hT ΘN hN hNt R _ κ _ _ p
  · exact map_zero Θn

end Beads

end Hadic
