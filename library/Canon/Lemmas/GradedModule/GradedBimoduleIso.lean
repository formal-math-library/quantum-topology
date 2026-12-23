import Canon.GradedModule.GradedBimoduleCat

/-!
# Bijective maps of graded bimodules

A bijective map of graded bimodules that preserves the degree is an isomorphism: its inverse
preserves the degree as well.

## Main definitions

* `RightGradedModuleCat.GradedBimodule.isoOfBijective`.
-/

universe u v w

open CategoryTheory

namespace RightGradedModuleCat.GradedBimodule

variable {k : Type w} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {Λ : Type v} [AddCommGroupWithOne Λ]
  [DecidableEq Λ] {G H : GradedBimodule 𝒜 ℬ Λ}

/-- A map of graded bimodules commutes with the projections to the degrees. -/
theorem map_proj (f : G ⟶ H) (z : Λ) (x : G.carrier) :
    f.1 (G.toRight.proj z x) = H.toRight.proj z (f.1 x) := by
  induction x using G.toRight.induction_deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | homogeneous w x hx =>
    by_cases h : w = z
    · subst h
      rw [G.toRight.proj_of_mem hx, H.toRight.proj_of_mem (f.2.2.2 w x hx)]
    · rw [G.toRight.proj_of_mem_ne hx h, H.toRight.proj_of_mem_ne (f.2.2.2 w x hx) h, map_zero]

/-- A preimage of a homogeneous element under an injective map is homogeneous. -/
theorem mem_deg_of_map_mem (f : G ⟶ H) (hf : Function.Injective f.1) {z : Λ} {x : G.carrier}
    (hx : f.1 x ∈ H.deg z) : x ∈ G.deg z := by
  have h : G.toRight.proj z x = x := hf (by rw [map_proj, H.toRight.proj_of_mem hx])
  exact h ▸ G.toRight.proj_mem z x

/-- A bijective map of graded bimodules as an isomorphism. -/
noncomputable def isoOfBijective (f : G ⟶ H) (hf : Function.Bijective f.1) : G ≅ H where
  hom := f
  inv := ⟨(AddEquiv.ofBijective f.1 hf).symm.toAddMonoidHom,
    fun a x => hf.1 ((AddEquiv.apply_symm_apply (AddEquiv.ofBijective f.1 hf) _).trans
      (((congrArg (a • ·) (AddEquiv.apply_symm_apply (AddEquiv.ofBijective f.1 hf) x)).symm).trans
        (f.2.1 a _).symm)),
    fun b x => hf.1 ((AddEquiv.apply_symm_apply (AddEquiv.ofBijective f.1 hf) _).trans
      (((congrArg (b • ·) (AddEquiv.apply_symm_apply (AddEquiv.ofBijective f.1 hf) x)).symm).trans
        (f.2.2.1 b _).symm)),
    fun z x hx => mem_deg_of_map_mem f hf.1
      ((congrArg (· ∈ H.deg z) (AddEquiv.apply_symm_apply (AddEquiv.ofBijective f.1 hf) x)).mpr
        hx)⟩
  hom_inv_id := hom_ext fun x => AddEquiv.symm_apply_apply (AddEquiv.ofBijective f.1 hf) x
  inv_hom_id := hom_ext fun x => AddEquiv.apply_symm_apply (AddEquiv.ofBijective f.1 hf) x

/-- The isomorphism of a bijective map is that map. -/
@[simp]
theorem isoOfBijective_hom (f : G ⟶ H) (hf : Function.Bijective f.1) :
    (isoOfBijective f hf).hom = f :=
  rfl

end RightGradedModuleCat.GradedBimodule
