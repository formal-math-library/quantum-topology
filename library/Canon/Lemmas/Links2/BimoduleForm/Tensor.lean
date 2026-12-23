import Canon.Lemmas.Links2.BimoduleForm.Adjoint

/-!
# Inner products on tensor products of bimodules

Bimodules `X` and `Y` over `A` with inner products with values in `A` have exactly one inner
product on `X ⊗_A Y` with `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩`. Frames `u` of `X` and `v` of `Y`
give the frame `u i ⊗ v j`.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra Subfactor

universe u

namespace Published2.BimoduleForm

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

/-- The map `(a, b) ↦ a⋆ b` has the laws of an inner product on the bimodule `A`. -/
theorem isBimodPairing_regular : IsBimodPairing (regularBimod ℂ A) fun a b =>
    star ((regularBimod.equiv ℂ A).symm a) * (regularBimod.equiv ℂ A).symm b := by
  have h (a : A) (b : Aᵐᵒᵖ) (x : regularBimod ℂ A) :
      (regularBimod.equiv ℂ A).symm ((a ⊗ₜ[ℂ] b) • x) =
        a * (regularBimod.equiv ℂ A).symm x * b.unop := by
    obtain ⟨x, rfl⟩ := (regularBimod.equiv ℂ A).surjective x
    rw [regularBimod.smul_equiv, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  refine ⟨fun x y z => ?_, fun x y a => ?_, fun x y => ?_, fun a x y => ?_,
    Unit, inferInstance, fun _ => regularBimod.equiv ℂ A 1, fun x => ?_⟩
  all_goals beta_reduce
  · rw [map_add, mul_add]
  · rw [h, one_mul, unop_op, mul_assoc]
  · rw [star_mul, star_star]
  · rw [h, h, unop_one, mul_one, mul_one, star_mul, mul_assoc]
  · obtain ⟨x, rfl⟩ := (regularBimod.equiv ℂ A).surjective x
    simp only [AddEquiv.symm_apply_apply, star_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton, regularBimod.smul_equiv, unop_op]

variable {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (φ : BimodPairing X) (ψ : BimodPairing Y)

/-- The inner product is additive in its first variable. -/
theorem map_add_left (x y z : X) : φ (x + y) z = φ x z + φ y z := by
  rw [← star_apply, map_add_right, star_add, star_apply, star_apply]

/-- Elements of `A` on the right leave the first variable of the inner product on the left. -/
theorem map_op_smul_left (b : A) (x y : X) :
    φ (((1 : A) ⊗ₜ[ℂ] op b) • x) y = star b * φ x y := by
  rw [← star_apply, φ.2.2.1, star_mul, star_apply]

omit [StarRing A] in
/-- A map that is additive in each variable and balanced over `A` is balanced over `ℂ`. -/
theorem balanced_complex {P : Type u} [AddCommGroup P] {f : X →+ Y →+ P}
    (hf : ∀ (x : X) (b : A) (y : Y),
      f (((1 : A) ⊗ₜ[ℂ] op b) • x) y = f x ((b ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y)) (c : ℂ) (x : X) (y : Y) :
    f (c • x) y = f x (c • y) := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply',
    bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply]
  exact hf x (algebraMap ℂ A c) y

/-- The map `x' ⊗ y' ↦ ⟨y, ⟨x, x'⟩ y'⟩` on `X ⊗_A Y`, for fixed `x` and `y`. -/
theorem exists_tensorRight (x : X) (y : Y) : ∃ g : bimodTensor X Y →+ A,
    ∀ x' y', g (bimodTensor.tmul x' y') = ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') := by
  let f : X →+ Y →+ A := AddMonoidHom.mk' (fun x' => AddMonoidHom.mk'
      (fun y' => ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y')) fun y' z => by
        rw [smul_add, map_add_right]) fun x' z => by
      ext y'
      change ψ y _ = ψ y _ + ψ y _
      rw [map_add_right φ, TensorProduct.add_tmul, add_smul, map_add_right]
  have hf (x' : X) (b : A) (y' : Y) :
      f (((1 : A) ⊗ₜ[ℂ] op b) • x') y' = f x' ((b ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') := by
    change ψ y ((φ x _ ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') = ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • _ • y')
    rw [φ.2.2.1, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact ⟨bimodTensor.liftAddHom f (balanced_complex hf) hf, fun x' y' =>
    bimodTensor.liftAddHom_tmul f _ hf x' y'⟩

/-- The inner product `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩` as a map additive in each variable. -/
theorem exists_tensorHom : ∃ g : bimodTensor X Y →+ bimodTensor X Y →+ A, ∀ x y x' y',
    g (bimodTensor.tmul x y) (bimodTensor.tmul x' y') = ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') := by
  choose r hr using exists_tensorRight φ ψ
  let f : X →+ Y →+ bimodTensor X Y →+ A := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (r x)
      fun y z => bimodTensor.addHom_ext fun x' y' => by
        rw [AddMonoidHom.add_apply, hr, hr, hr, map_add_left]) fun x z => by
      ext y : 1
      refine bimodTensor.addHom_ext fun x' y' => ?_
      change r _ _ _ = r _ _ _ + r _ _ _
      rw [hr, hr, hr, map_add_left, TensorProduct.add_tmul, add_smul, map_add_right]
  have hf (x : X) (b : A) (y : Y) :
      f (((1 : A) ⊗ₜ[ℂ] op b) • x) y = f x ((b ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y) := by
    refine bimodTensor.addHom_ext fun x' y' => ?_
    change r _ _ _ = r _ _ _
    rw [hr, hr, ψ.2.2.2.2.1, map_op_smul_left, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
  refine ⟨bimodTensor.liftAddHom f (balanced_complex hf) hf, fun x y x' y' => ?_⟩
  rw [bimodTensor.liftAddHom_tmul]
  exact hr x y x' y'

omit [StarRing A] in
/-- Additive relations between elements of `X ⊗_A Y` and of `X' ⊗_A Y'` need only be checked on pure
tensors. -/
theorem induction₂ {X' Y' : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
    {p : bimodTensor X Y → bimodTensor X' Y' → Prop}
    (h : ∀ x y x' y', p (bimodTensor.tmul x y) (bimodTensor.tmul x' y'))
    (h1 : ∀ s s' t, p s t → p s' t → p (s + s') t) (h2 : ∀ s t t', p s t → p s t' → p s (t + t'))
    (s : bimodTensor X Y) (t : bimodTensor X' Y') : p s t := by
  induction s using bimodTensor.induction with
  | h x y =>
    induction t using bimodTensor.induction with
    | h x' y' => exact h x y x' y'
    | hadd t t' ht ht' => exact h2 _ t t' ht ht'
  | hadd s s' hs hs' => exact h1 s s' t hs hs'

/-- Inner products on `Z` and on `X ⊗_A Y` agree along a map when they agree on pure tensors. -/
theorem isometry_of_tmul {Z : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} {χ : BimodPairing (bimodTensor X Y)}
    {ω : BimodPairing Z} (f : bimodTensor X Y ⟶ Z)
    (h : ∀ x y x' y', ω (f.hom (bimodTensor.tmul x y)) (f.hom (bimodTensor.tmul x' y')) =
      χ (bimodTensor.tmul x y) (bimodTensor.tmul x' y')) (s t : bimodTensor X Y) :
    ω (f.hom s) (f.hom t) = χ s t := by
  refine induction₂ (p := fun s t => ω (f.hom s) (f.hom t) = χ s t) h (fun s s' t h h' => ?_)
    (fun s t t' h h' => ?_) s t
  · rw [map_add, map_add_left, map_add_left, h, h']
  · rw [map_add, map_add_right, map_add_right, h, h']

variable {φ ψ} in
/-- For frames `u` of `X` and `v` of `Y` the elements `u i ⊗ v j` are a frame of `X ⊗_A Y`. -/
theorem sum_tensor_frame {ι κ : Type*} [Fintype ι] [Fintype κ] {u : ι → X} {v : κ → Y}
    (hu : ∀ x, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • u i = x)
    (hv : ∀ y, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (ψ (v i) y)) • v i = y)
    {g : bimodTensor X Y → bimodTensor X Y →+ A} (hg : ∀ x y x' y',
      g (bimodTensor.tmul x y) (bimodTensor.tmul x' y') = ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y'))
    (t : bimodTensor X Y) :
    ∑ i : ι × κ, ((1 : A) ⊗ₜ[ℂ] op (g (bimodTensor.tmul (u i.1) (v i.2)) t)) •
      bimodTensor.tmul (u i.1) (v i.2) = t := by
  induction t using bimodTensor.induction with
  | h x y =>
    have h (i : ι) : ∑ j, bimodTensor.tmul (u i)
        (((1 : A) ⊗ₜ[ℂ] op (ψ (v j) ((φ (u i) x ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y))) • v j) =
        bimodTensor.tmul (((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • u i) y :=
      (map_sum (AddMonoidHom.mk' (bimodTensor.tmul (u i)) (bimodTensor.tmul_add (u i))) _ _).symm.trans
        ((congrArg _ (hv _)).trans (bimodTensor.tmul_balanced _ _ _).symm)
    simp only [hg, bimodTensor.right_smul_tmul, Fintype.sum_prod_type, h]
    exact (map_sum (AddMonoidHom.mk' (fun x => bimodTensor.tmul x y)
      fun x x' => bimodTensor.add_tmul x x' y) _ _).symm.trans (congrArg (bimodTensor.tmul · y) (hu x))
  | hadd t t' h h' =>
    simp only [map_add, op_add, TensorProduct.tmul_add, add_smul, Finset.sum_add_distrib, h, h']

/-- The bimodule `X ⊗_A Y` has exactly one inner product with
`⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩`. -/
theorem existsUnique_tensor : ∃! χ : BimodPairing (bimodTensor X Y), ∀ x y x' y',
    χ (bimodTensor.tmul x y) (bimodTensor.tmul x' y') = ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') := by
  obtain ⟨g, hg⟩ := exists_tensorHom φ ψ
  obtain ⟨ι, _, u, hu⟩ := exists_frame φ
  obtain ⟨κ, _, v, hv⟩ := exists_frame ψ
  let χ : BimodPairing (bimodTensor X Y) := ⟨fun s t => g s t, fun s t t' => map_add _ t t',
    fun s t a => ?_, fun s t => ?_, fun a s t => ?_, ι × κ, inferInstance, _,
    sum_tensor_frame hu hv hg⟩
  · exact ⟨χ, hg, fun ω hω => Subtype.ext (funext₂ (isometry_of_tmul (χ := χ) (𝟙 _)
      fun x y x' y' => (hω x y x' y').trans (hg x y x' y').symm))⟩
  · refine induction₂ (p := fun s t => g s (((1 : A) ⊗ₜ[ℂ] op a) • t) = g s t * a) (fun x y x' y' => ?_)
      (fun s s' t h h' => ?_) (fun s t t' h h' => ?_) s t
    · rw [bimodTensor.right_smul_tmul, hg, hg, ← ψ.2.2.1, ← mul_smul, ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      simp only [one_mul, mul_one]
    · rw [map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, h, h', add_mul]
    · rw [smul_add, map_add, map_add, h, h', add_mul]
  · refine induction₂ (p := fun s t => star (g s t) = g t s) (fun x y x' y' => ?_)
      (fun s s' t h h' => ?_) (fun s t t' h h' => ?_) s t
    · rw [hg, hg, star_apply, ψ.2.2.2.2.1, star_apply]
    · rw [map_add, map_add, AddMonoidHom.add_apply, star_add, h, h']
    · rw [map_add, map_add, AddMonoidHom.add_apply, star_add, h, h']
  · refine induction₂ (p := fun s t => g ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • s) t =
      g s ((star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • t)) (fun x y x' y' => ?_) (fun s s' t h h' => ?_)
      (fun s t t' h h' => ?_) s t
    · rw [bimodTensor.left_smul_tmul, bimodTensor.left_smul_tmul, hg, hg, φ.2.2.2.2.1]
    · rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, h, h']
    · rw [smul_add, map_add, map_add, h, h']

end Published2.BimoduleForm
