import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Tensor

/-!
# Adding handles

An automorphism of the free group on `g` handles that fixes the surface word extends by the
identity to `g + n` handles and still fixes the surface word.  Its matrix and its tensor are
those of genus `g`, pushed along the inclusion of the generators.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.addHandles`: the homomorphism.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.tensor_addHandles`: the tensor of an
  extended automorphism. -/

open Matrix

open scoped commutatorElement

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open _root_.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB mem_wordStabilizer)

variable {g n : ℕ}

variable (g n) in
/-- The inclusion of the generators of the first `g` handles. -/
def inclusion : Fin g ⊕ Fin g → Fin (g + n) ⊕ Fin (g + n) :=
  Sum.map (Fin.castAdd n) (Fin.castAdd n)

/-- The images of the generators under an extended automorphism. -/
def addImages (α : Aut g) : Fin (g + n) ⊕ Fin (g + n) →
    FreeGroup (Fin (g + n) ⊕ Fin (g + n)) :=
  Sum.elim
    (Fin.addCases (fun i => FreeGroup.map (inclusion g n) (α (genA i)))
      fun j => genA (Fin.natAdd g j))
    (Fin.addCases (fun i => FreeGroup.map (inclusion g n) (α (genB i)))
      fun j => genB (Fin.natAdd g j))

/-- The extended endomorphism on the old generators. -/
theorem lift_addImages_map (α : Aut g) (x : FreeGroup (Fin g ⊕ Fin g)) :
    FreeGroup.lift (addImages (n := n) α) (FreeGroup.map (inclusion g n) x) =
      FreeGroup.map (inclusion g n) (α x) := by
  refine DFunLike.congr_fun (f := (FreeGroup.lift (addImages (n := n) α)).comp
    (FreeGroup.map (inclusion g n))) (g := (FreeGroup.map (inclusion g n)).comp α.toMonoidHom)
    (FreeGroup.ext_hom _ _ fun a => ?_) x
  rcases a with i | i <;> simp [inclusion, addImages]

/-- Two extended endomorphisms compose to the extended product. -/
theorem lift_addImages_lift (α β : Aut g) (a : Fin (g + n) ⊕ Fin (g + n)) :
    FreeGroup.lift (addImages α) (addImages β a) = addImages (α * β) a := by
  rcases a with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  all_goals simp only [addImages, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
    Fin.addCases_right, MulAut.mul_apply]
  all_goals first
    | exact lift_addImages_map α _
    | simp

/-- The extended unit. -/
theorem addImages_one (a : Fin (g + n) ⊕ Fin (g + n)) :
    addImages (n := n) (1 : Aut g) a = FreeGroup.of a := by
  rcases a with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp [addImages, inclusion]

variable (g n) in
/-- **Adding handles.** -/
def addHandlesAut : Aut g →* Aut (g + n) where
  toFun α := Surface.Johnson.autOfImages (addImages α) (addImages α⁻¹)
    (fun a => by rw [lift_addImages_lift, inv_mul_cancel, addImages_one])
    (fun a => by rw [lift_addImages_lift, mul_inv_cancel, addImages_one])
  map_one' := MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (FreeGroup.lift (addImages (1 : Aut g))) (MonoidHom.id _)
      fun a => by simp [addImages_one]) x
  map_mul' α β := MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom (FreeGroup.lift (addImages (α * β)))
      ((FreeGroup.lift (addImages α)).comp (FreeGroup.lift (addImages β)))
      fun a => by simp [lift_addImages_lift]) x

/-- The value on a generator. -/
theorem addHandlesAut_of (α : Aut g) (a : Fin (g + n) ⊕ Fin (g + n)) :
    addHandlesAut g n α (FreeGroup.of a) = addImages α a := by
  simp [addHandlesAut]

/-- The value on an old word. -/
theorem addHandlesAut_map (α : Aut g) (x : FreeGroup (Fin g ⊕ Fin g)) :
    addHandlesAut g n α (FreeGroup.map (inclusion g n) x) =
      FreeGroup.map (inclusion g n) (α x) :=
  lift_addImages_map α x

/-- The surface word with more handles. -/
theorem surfaceRelator_add : Surface.surfaceRelator (g + n) =
    FreeGroup.map (inclusion g n) (Surface.surfaceRelator g) *
      (List.ofFn fun j : Fin n => ⁅genA (Fin.natAdd g j), genB (Fin.natAdd g j)⁆).prod := by
  simp only [Surface.surfaceRelator, ← commutatorElement_def, List.ofFn_add, List.prod_append,
    map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement, FreeGroup.map.of,
    inclusion, Sum.map_inl, Sum.map_inr, genA, genB]
  rfl

/-- An extended automorphism fixes the surface word. -/
theorem addHandlesAut_mem (α : wordStabilizer g) :
    addHandlesAut g n (α : Aut g) ∈ wordStabilizer (g + n) := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, surfaceRelator_add, map_mul,
    addHandlesAut_map, show (α : Aut g) (Surface.surfaceRelator g) = Surface.surfaceRelator g
      from α.2, map_list_prod, List.map_ofFn]
  congr 2
  refine List.ofFn_inj.2 (funext fun j => ?_)
  simp [map_commutatorElement, genA, genB, addHandlesAut_of, addImages]

variable (g n) in
/-- Adding handles on the stabilisers. -/
def addHandles : wordStabilizer g →* wordStabilizer (g + n) :=
  ((addHandlesAut g n).comp (wordStabilizer g).subtype).codRestrict _ addHandlesAut_mem

/-- The underlying automorphism. -/
theorem coe_addHandles (α : wordStabilizer g) :
    (addHandles g n α : Aut (g + n)) = addHandlesAut g n (α : Aut g) := rfl

variable (g n) in
/-- The matrix of the inclusion. -/
def inclusionMatrix : Matrix (Fin (g + n) ⊕ Fin (g + n)) (Fin g ⊕ Fin g) ℤ :=
  fun p a => if p = inclusion g n a then 1 else 0

/-- The inclusion on the first generators. -/
@[simp] theorem inclusionMatrix_mulVec_old (v : Vec g) (a : Fin g ⊕ Fin g) :
    (inclusionMatrix g n *ᵥ v) (inclusion g n a) = v a := by
  simp [inclusionMatrix, Matrix.mulVec, dotProduct,
    (Fin.castAdd_injective g n).sumMap (Fin.castAdd_injective g n) |>.eq_iff, inclusion]

/-- The inclusion preserves the form. -/
theorem omega_inclusionMatrix (u v : Vec g) :
    omega (inclusionMatrix g n *ᵥ u) (inclusionMatrix g n *ᵥ v) = omega u v := by
  have h0 : ∀ (w : Vec g) (j : Fin n),
      (inclusionMatrix g n *ᵥ w) (.inl (Fin.natAdd g j)) = 0 ∧
        (inclusionMatrix g n *ᵥ w) (.inr (Fin.natAdd g j)) = 0 := fun w j => by
    have hne : ∀ i : Fin g, Fin.natAdd g j ≠ Fin.castAdd n i := fun i h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [inclusionMatrix, inclusion, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hne]
  rw [omega_apply, omega_apply, Fin.sum_univ_add]
  have h : ∀ (w : Vec g) i, (inclusionMatrix g n *ᵥ w) (.inl (Fin.castAdd n i)) = w (.inl i) ∧
      (inclusionMatrix g n *ᵥ w) (.inr (Fin.castAdd n i)) = w (.inr i) := fun w i =>
    ⟨inclusionMatrix_mulVec_old w (.inl i), inclusionMatrix_mulVec_old w (.inr i)⟩
  simp [h, h0]

/-- The class of an old word. -/
theorem cl_map_inclusion (x : FreeGroup (Fin g ⊕ Fin g)) :
    cl (FreeGroup.map (inclusion g n) x) = inclusionMatrix g n *ᵥ cl x := by
  rw [eq_sum_of_additive (fun y => cl (FreeGroup.map (inclusion g n) y)) (fun y z => by simp) x]
  ext p
  simp [Matrix.mulVec, dotProduct, inclusionMatrix, Pi.single_apply]

/-- The second order function of an old word. -/
theorem secondFun_map_inclusion (x : FreeGroup (Fin g ⊕ Fin g)) :
    secondFun (FreeGroup.map (inclusion g n) x) =
      inclusionMatrix g n * secondFun x * (inclusionMatrix g n)ᵀ := by
  have h0 : ∀ {m : ℕ} (a : Fin m ⊕ Fin m), secondFun (FreeGroup.of a) = 0 :=
    fun a => quadraticLift_of _ _ a
  have h1 : ∀ {m : ℕ}, secondFun (1 : FreeGroup (Fin m ⊕ Fin m)) = 0 :=
    quadraticLift_one _ _
  induction x using FreeGroup.induction_on with
  | C1 => simp [h1]
  | of a => simp [h0]
  | inv_of a _ =>
    have hw : wedgeTensor (Pi.single a (1 : ℤ)) (Pi.single a 1) = 0 := by ext p q; simp
    simp [secondFun, quadraticLift_inv, freeClass_of, hw]
    ext p q
    simp
  | mul x y hx hy =>
    rw [map_mul, secondFun_mul, secondFun_mul, hx, hy, cl_map_inclusion, cl_map_inclusion,
      wedgeTensor_mulVec, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]

/-- The matrix of an extended automorphism on the old generators. -/
theorem classMatrix_addHandlesAut (α : Aut g) :
    classMatrix (addHandlesAut g n α) * inclusionMatrix g n =
      inclusionMatrix g n * classMatrix α := by
  ext p a
  have h : classMatrix (addHandlesAut g n α) *ᵥ (inclusionMatrix g n *ᵥ cl (FreeGroup.of a)) =
      inclusionMatrix g n *ᵥ (classMatrix α *ᵥ cl (FreeGroup.of a)) := by
    rw [← cl_map_inclusion, ← cl_apply, addHandlesAut_map, cl_map_inclusion, cl_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cl_of, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at h
  exact congrFun h p

/-- **The tensor of an extended automorphism.** -/
theorem tensor_addHandles (α : wordStabilizer g) :
    tensor (addHandles g n α : Aut (g + n)) = act (inclusionMatrix g n) (tensor (α : Aut g)) := by
  refine eq_of_pairing_eq fun a => ?_
  have hN : ∀ u v, omega (inclusionMatrix g n *ᵥ u) v =
      omega u ((inclusionMatrix g n)ᵀ *ᵥ v) := fun u v => by
    have h : ∀ i : Fin n,
        (inclusionMatrix g n *ᵥ u) (.inl (Fin.natAdd g i)) = 0 ∧
          (inclusionMatrix g n *ᵥ u) (.inr (Fin.natAdd g i)) = 0 := fun j => by
      have hne : ∀ i : Fin g, Fin.natAdd g j ≠ Fin.castAdd n i := fun i h => by
        have := congrArg Fin.val h
        simp at this
        omega
      simp [inclusionMatrix, inclusion, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hne]
    have h' : ∀ a : Fin g ⊕ Fin g,
        ((inclusionMatrix g n)ᵀ *ᵥ v) a = v (inclusion g n a) := fun a => by
      simp [inclusionMatrix, Matrix.mulVec, dotProduct]
    have h'' : ∀ i, (inclusionMatrix g n *ᵥ u) (.inl (Fin.castAdd n i)) = u (.inl i) ∧
        (inclusionMatrix g n *ᵥ u) (.inr (Fin.castAdd n i)) = u (.inr i) := fun i =>
      ⟨inclusionMatrix_mulVec_old u (.inl i), inclusionMatrix_mulVec_old u (.inr i)⟩
    simp [omega_apply, Fin.sum_univ_add, h, h', h'', inclusion]
  rw [pairing_act hN, ← cl_of, pairing_tensor]
  obtain ⟨b, rfl⟩ | hnew : (∃ b, inclusion g n b = a) ∨ ∀ b, inclusion g n b ≠ a := by
    by_cases h : ∃ b, inclusion g n b = a
    · exact Or.inl h
    · exact Or.inr fun b hb => h ⟨b, hb⟩
  · have hb : (inclusionMatrix g n)ᵀ *ᵥ cl (FreeGroup.of (inclusion g n b)) =
        cl (FreeGroup.of b) := by
      ext c
      simp [inclusionMatrix, Pi.single_apply, eq_comm,
        (Fin.castAdd_injective g n).sumMap (Fin.castAdd_injective g n) |>.eq_iff, inclusion]
    rw [hb, pairing_tensor, ← FreeGroup.map.of, displacement, displacement, coe_addHandles,
      ← map_inv, addHandlesAut_map, secondFun_map_inclusion, secondFun_map_inclusion]
    simp only [← Matrix.mul_assoc, classMatrix_addHandlesAut, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, ← Matrix.transpose_mul, classMatrix_addHandlesAut]
  · have hb : (inclusionMatrix g n)ᵀ *ᵥ cl (FreeGroup.of a) = 0 := by
      ext c
      simp [inclusionMatrix, Ne.symm (hnew c)]
    have hfix : addHandlesAut g n ((α : Aut g)⁻¹) (FreeGroup.of a) = FreeGroup.of a := by
      rw [addHandlesAut_of]
      rcases a with j | j <;> induction j using Fin.addCases with
      | left i => first | exact absurd rfl (hnew (.inl i)) | exact absurd rfl (hnew (.inr i))
      | right i => simp [addImages]
    rw [hb, map_zero, Matrix.mul_zero, Matrix.zero_mul, displacement, coe_addHandles, ← map_inv,
      hfix, show secondFun (FreeGroup.of a) = 0 from quadraticLift_of _ _ a]
    simp

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
