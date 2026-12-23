/-
The product of beads of the universal invariant under a change of the ground ring.
-/
import Canon.Hopf.UniversalInvariant

/-!
# The universal invariant and a change of the ground ring

Let `K` be a commutative algebra over a commutative ring `k` and `A` an algebra over `K`, hence
over `k`.  The tensor powers of `A` over `k` map to its tensor powers over `K`
(`Hopf.powerBaseChange`, `Hopf.squareBaseChange` for the tensor square).  When `A` is a Hopf
algebra over `k`, these maps send the product of beads `Hopf.beadProduct`, from which the
universal invariant of a bottom tangle is built, to the element computed in the same way over `K`
(`Hopf.lift_beadMul_squareBaseChange`).  No Hopf algebra structure over `K` is needed for this:
the antipode enters as a `K`-linear map with the same values.

When `K` acts on `A` through a homomorphism to `k` which is the identity on `k`, the maps are
bijective, except that the tensor power of order zero is `k` over `k` and `K` over `K`.
-/

open TensorProduct Diagram.Sliced

namespace Hopf

section Maps

variable (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] {A : Type*} [Ring A] [Algebra k A]
  [Algebra K A] [IsScalarTower k K A]

/-- The canonical map from the `n`-th tensor power of `A` over `k` to its `n`-th tensor power
over `K`, for an algebra `A` over `K` and a ring `k` over which `K` is an algebra: it sends
`x₁ ⊗ ⋯ ⊗ xₙ` to `x₁ ⊗ ⋯ ⊗ xₙ`. -/
noncomputable def powerBaseChange (n : ℕ) :
    (⨂[k] _ : Fin n, A) →ₐ[k] ⨂[K] _ : Fin n, A :=
  PiTensorProduct.liftAlgHom ((PiTensorProduct.tprod K).restrictScalars k)
    (PiTensorProduct.one_def (R := K) (A := fun _ : Fin n => A)).symm
    fun x y => (PiTensorProduct.tprod_mul_tprod x y).symm

/-- The map `Hopf.powerBaseChange` sends a pure tensor over `k` to the pure tensor over `K` with the
same factors. -/
theorem powerBaseChange_tprod (n : ℕ) (x : Fin n → A) :
    powerBaseChange k K n (PiTensorProduct.tprod k x) = PiTensorProduct.tprod K x := by
  change PiTensorProduct.lift ((PiTensorProduct.tprod K).restrictScalars k)
    (PiTensorProduct.tprod k x) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

/-- The map `Hopf.powerBaseChange` sends an element put in one slot of the tensor power over `k` to
the same element in the same slot of the tensor power over `K`. -/
theorem powerBaseChange_singleAlgHom (n : ℕ) (p : Fin n) (a : A) :
    powerBaseChange k K n (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p a) =
      PiTensorProduct.singleAlgHom (R := K) (A := fun _ => A) p a := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply, powerBaseChange_tprod]

/-- The canonical map from the tensor square of `A` over `k` to its tensor square over `K`: it
sends `a ⊗ b` to `a ⊗ b`. -/
noncomputable def squareBaseChange : A ⊗[k] A →ₐ[k] A ⊗[K] A :=
  Algebra.TensorProduct.mapOfCompatibleSMul K k k A A

/-- The map `Hopf.squareBaseChange` sends the pure tensor `a ⊗ b` over `k` to the pure tensor
`a ⊗ b` over `K`. -/
theorem squareBaseChange_tmul (a b : A) : squareBaseChange k K (a ⊗ₜ[k] b) = a ⊗ₜ[K] b :=
  rfl

/-- The canonical maps commute with putting the two factors of a two-tensor in two slots of a
tensor power. -/
theorem powerBaseChange_mul_map (N : ℕ) (p q : Fin N) (T : A ⊗[k] A) :
    powerBaseChange k K N (LinearMap.mul' k (PiTensorProduct k (fun _ : Fin N => A))
        (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p).toLinearMap
          (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap T)) =
      LinearMap.mul' K (PiTensorProduct K (fun _ : Fin N => A))
        (TensorProduct.map (PiTensorProduct.singleAlgHom (R := K) (A := fun _ => A) p).toLinearMap
          (PiTensorProduct.singleAlgHom (R := K) (A := fun _ => A) q).toLinearMap
          (squareBaseChange k K T)) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mul'_apply, map_mul,
      powerBaseChange_singleAlgHom, squareBaseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The canonical map of tensor powers sends the element put at a slot to the element put there
for the images of the two-tensors. -/
theorem powerBaseChange_slotElement (R Rinv : A ⊗[k] A) (g ginv : A) (N : ℕ)
    (slots : List (ℕ × Bead)) (p : Fin N) :
    powerBaseChange k K N (slotElement k R Rinv g ginv N slots p) =
      slotElement K (squareBaseChange k K R) (squareBaseChange k K Rinv) g ginv N slots p := by
  rcases h : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | inv⟩
  · simp only [slotElement, h, map_one]
  · simp only [slotElement, h]
    by_cases hc : secondLegSlot slots c < N
    · rw [dif_pos hc, dif_pos hc, powerBaseChange_mul_map]
      cases inv <;> rfl
    · rw [dif_neg hc, dif_neg hc, map_one]
  · simp only [slotElement, h, map_one]
  · simp only [slotElement, h, powerBaseChange_singleAlgHom]

/-- The canonical map of tensor powers commutes with the maps applied to the contents of the
slots, for a `k`-linear map `S` and a `K`-linear map `S'` with the same values. -/
theorem powerBaseChange_slotMap (S : A →ₗ[k] A) (S' : A →ₗ[K] A) (hS : ∀ a, S' a = S a) (n : ℕ)
    (o : Option (ℕ × Bead)) (a : A) :
    powerBaseChange k K n (slotMap k S n o a) = slotMap K S' n o a := by
  rcases o with _ | ⟨i, ⟨c, l, inv, _ | _⟩ | inv⟩
  · simp [slotMap]
  · by_cases h : i < n
    · simp [slotMap, h, powerBaseChange_tprod]
    · simp [slotMap, h]
  · by_cases h : i < n
    · simp [slotMap, h, powerBaseChange_tprod, hS]
    · simp [slotMap, h]
  · by_cases h : i < n
    · simp [slotMap, h, powerBaseChange_tprod]
    · simp [slotMap, h]

/-- The canonical map of tensor powers commutes with the multiplication of the slots along the
strands. -/
theorem lift_beadMul_powerBaseChange (S : A →ₗ[k] A) (S' : A →ₗ[K] A) (hS : ∀ a, S' a = S a)
    (n N : ℕ) (slots : List (ℕ × Bead)) (x : ⨂[k] _ : Fin N, A) :
    PiTensorProduct.lift (beadMul K S' n N slots) (powerBaseChange k K N x) =
      powerBaseChange k K n (PiTensorProduct.lift (beadMul k S n N slots) x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, LinearMap.map_smul_of_tower, map_smul, map_smul, powerBaseChange_tprod,
      PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
    congr 1
    simp only [beadMul, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
    rw [map_list_prod, List.map_ofFn]
    congr 2
    funext p
    exact (powerBaseChange_slotMap k K S S' hS n _ _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If `K` acts on `A` through a map `ε` to `k`, the canonical map from the tensor square of `A`
over `k` to its tensor square over `K` is bijective. -/
theorem squareBaseChange_bijective (ε : K → k) (hε : ∀ (c : K) (a : A), c • a = ε c • a) :
    Function.Bijective (squareBaseChange k K (A := A)) := by
  have : TensorProduct.CompatibleSMul k K A A :=
    ⟨fun c m n => by rw [hε, hε, TensorProduct.smul_tmul]⟩
  exact (Algebra.TensorProduct.equivOfCompatibleSMul K k k A A).bijective

/-- If `K` acts on `A` through a ring homomorphism `ε` to `k` which is the identity on `k`, the
canonical map from a tensor power of `A` over `k` to the tensor power over `K` is injective. -/
theorem powerBaseChange_injective (ε : K →+* k) (hεk : ∀ r : k, ε (algebraMap k K r) = r)
    (hε : ∀ (c : K) (a : A), c • a = ε c • a) (n : ℕ) :
    Function.Injective (powerBaseChange k K n (A := A)) := by
  let _ : Module K (⨂[k] _ : Fin n, A) := Module.compHom _ ε
  let f : MultilinearMap K (fun _ : Fin n => A) (⨂[k] _ : Fin n, A) :=
    { toFun := PiTensorProduct.tprod k
      map_update_add' := fun m i x y => (PiTensorProduct.tprod k).map_update_add m i x y
      map_update_smul' := fun m i c x => by
        rw [hε, (PiTensorProduct.tprod k).map_update_smul]
        rfl }
  have hleft : ∀ x, PiTensorProduct.lift f (powerBaseChange k K n x) = x := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r g =>
      rw [map_smul, powerBaseChange_tprod, ← algebraMap_smul K r, map_smul,
        PiTensorProduct.lift.tprod]
      change ε (algebraMap k K r) • PiTensorProduct.tprod k g = _
      rw [hεk]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact Function.LeftInverse.injective hleft

/-- The canonical map from a tensor power of positive order of `A` over `k` to the tensor power
over `K` is surjective. -/
theorem powerBaseChange_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (powerBaseChange k K n (A := A)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  intro y
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r g =>
    refine ⟨PiTensorProduct.tprod k (Function.update g 0 (r • g 0)), ?_⟩
    rw [powerBaseChange_tprod, MultilinearMap.map_update_smul, Function.update_eq_self]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

end Maps

section Beads

variable (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] {A : Type*} [Ring A]
  [HopfAlgebra k A] [Algebra K A] [IsScalarTower k K A]

/-- The canonical map of tensor powers sends the product of beads over `k` to the element
computed in the same way over `K`, with the image of `R` in the tensor square over `K` and a
`K`-linear map `S'` which has the values of the antipode. -/
theorem lift_beadMul_squareBaseChange (S' : A →ₗ[K] A) (hS : ∀ a, S' a = HopfAlgebra.antipode k a)
    {R : A ⊗[k] A} (hR : IsUnit R) (g : A) (n : ℕ) (code : List (List Bead)) :
    PiTensorProduct.lift (beadMul K S' n (beadSlots code).length (beadSlots code))
        (List.ofFn (slotElement K (squareBaseChange k K R)
          (Ring.inverse (squareBaseChange k K R)) g (Ring.inverse g) (beadSlots code).length
          (beadSlots code))).prod =
      powerBaseChange k K n (beadProduct k R g n code) := by
  have hinv : Ring.inverse (squareBaseChange k K R) = squareBaseChange k K (Ring.inverse R) := by
    obtain ⟨u, rfl⟩ := hR
    have h : squareBaseChange k K (u : A ⊗[k] A) =
        (Units.map (MonoidHomClass.toMonoidHom (squareBaseChange k K (A := A))) u :
          (A ⊗[K] A)ˣ) := rfl
    rw [Ring.inverse_unit, h, Ring.inverse_unit]
    rfl
  rw [beadProduct, ← lift_beadMul_powerBaseChange k K (HopfAlgebra.antipode k) S' hS]
  congr 1
  rw [map_list_prod (powerBaseChange k K _), List.map_ofFn, hinv]
  congr 2
  funext p
  exact (powerBaseChange_slotElement k K R (Ring.inverse R) g (Ring.inverse g) _ _ p).symm

end Beads

end Hopf
