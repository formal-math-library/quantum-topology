/-
Isomorphisms between products of complex algebraic groups.
-/
import Canon.Lemmas.Hamiltonian.Point
import Canon.FurtherTheorems.MooreTachikawa.ProductGroup

/-!
# Isomorphisms between products of groups

The product of complex algebraic groups is associative, commutative and unital, and the
isomorphisms that say so are coherent.  All maps are given on functions.

## Main definitions

* `FurtherTheorems.MooreTachikawa.prodMap`: the product of two homomorphisms.
* `FurtherTheorems.MooreTachikawa.prodAssoc`, `FurtherTheorems.MooreTachikawa.prodComm`,
  `FurtherTheorems.MooreTachikawa.trivialProd`, `FurtherTheorems.MooreTachikawa.prodTrivial`: the
  isomorphisms.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open HamiltonianWitness (trivialGroup algHom_trivialGroup)

namespace FurtherTheorems.MooreTachikawa

variable {G H K G' H' : ComplexAlgebraicGroup}

/-- The product of two homomorphisms of groups, on functions. -/
def prodMap (φ : G.functions →ₐc[ℂ] G'.functions) (ψ : H.functions →ₐc[ℂ] H'.functions) :
    (prodGroup G H).functions →ₐc[ℂ] (prodGroup G' H').functions :=
  Bialgebra.TensorProduct.map φ ψ

/-- The associativity of products of groups, on functions. -/
def prodAssoc (G H K : ComplexAlgebraicGroup) :
    (prodGroup (prodGroup G H) K).functions ≃ₐc[ℂ] (prodGroup G (prodGroup H K)).functions :=
  Bialgebra.TensorProduct.assoc ℂ ℂ G.functions H.functions K.functions

/-- The symmetry of products of groups, on functions. -/
def prodComm (G H : ComplexAlgebraicGroup) :
    (prodGroup G H).functions ≃ₐc[ℂ] (prodGroup H G).functions :=
  Bialgebra.TensorProduct.comm ℂ G.functions H.functions

/-- The product with the trivial group on the left, on functions. -/
def trivialProd (G : ComplexAlgebraicGroup) :
    (prodGroup trivialGroup G).functions ≃ₐc[ℂ] G.functions :=
  Bialgebra.TensorProduct.lid ℂ G.functions

/-- The product with the trivial group on the right, on functions. -/
def prodTrivial (G : ComplexAlgebraicGroup) :
    (prodGroup G trivialGroup).functions ≃ₐc[ℂ] G.functions :=
  Bialgebra.TensorProduct.rid ℂ ℂ G.functions

@[simp]
theorem prodMap_fst (φ : G.functions →ₐc[ℂ] G'.functions) (ψ : H.functions →ₐc[ℂ] H'.functions)
    (f : G.functions) : prodMap φ ψ (fst G H f) = fst G' H' (φ f) := by
  rw [fst_apply, fst_apply]
  exact (Bialgebra.TensorProduct.map_tmul φ ψ f 1).trans (congrArg _ (map_one ψ))

@[simp]
theorem prodMap_snd (φ : G.functions →ₐc[ℂ] G'.functions) (ψ : H.functions →ₐc[ℂ] H'.functions)
    (f : H.functions) : prodMap φ ψ (snd G H f) = snd G' H' (ψ f) := by
  rw [snd_apply, snd_apply]
  exact (Bialgebra.TensorProduct.map_tmul φ ψ 1 f).trans (congrArg (· ⊗ₜ _) (map_one φ))

@[simp]
theorem prodAssoc_fst_fst (f : G.functions) :
    prodAssoc G H K (fst (prodGroup G H) K (fst G H f)) = fst G (prodGroup H K) f := by
  rw [fst_apply, fst_apply, fst_apply]
  rfl

@[simp]
theorem prodAssoc_fst_snd (f : H.functions) :
    prodAssoc G H K (fst (prodGroup G H) K (snd G H f)) =
      snd G (prodGroup H K) (fst H K f) := by
  rw [fst_apply, fst_apply, snd_apply]
  exact (snd_apply (G := G) (H := prodGroup H K) (f ⊗ₜ[ℂ] (1 : K.functions))).symm

@[simp]
theorem prodAssoc_snd (f : K.functions) :
    prodAssoc G H K (snd (prodGroup G H) K f) = snd G (prodGroup H K) (snd H K f) := by
  rw [snd_apply, snd_apply, snd_apply]
  rfl

@[simp]
theorem prodAssoc_symm_fst (f : G.functions) :
    (prodAssoc G H K).symm (fst G (prodGroup H K) f) = fst (prodGroup G H) K (fst G H f) := by
  rw [← prodAssoc_fst_fst, BialgEquiv.symm_apply_apply]

@[simp]
theorem prodAssoc_symm_snd_fst (f : H.functions) :
    (prodAssoc G H K).symm (snd G (prodGroup H K) (fst H K f)) =
      fst (prodGroup G H) K (snd G H f) := by
  rw [← prodAssoc_fst_snd, BialgEquiv.symm_apply_apply]

@[simp]
theorem prodAssoc_symm_snd_snd (f : K.functions) :
    (prodAssoc G H K).symm (snd G (prodGroup H K) (snd H K f)) = snd (prodGroup G H) K f := by
  rw [← prodAssoc_snd, BialgEquiv.symm_apply_apply]

@[simp]
theorem prodComm_fst (f : G.functions) : prodComm G H (fst G H f) = snd H G f := by
  rw [fst_apply, snd_apply]
  rfl

@[simp]
theorem prodComm_snd (f : H.functions) : prodComm G H (snd G H f) = fst H G f := by
  rw [fst_apply, snd_apply]
  rfl

@[simp]
theorem trivialProd_snd (f : G.functions) : trivialProd G (snd _ G f) = f := by
  rw [snd_apply]
  exact (Bialgebra.TensorProduct.lid_tmul 1 f).trans (one_smul ℂ f)

@[simp]
theorem prodTrivial_fst (f : G.functions) : prodTrivial G (fst G _ f) = f := by
  rw [fst_apply]
  exact (Bialgebra.TensorProduct.rid_tmul 1 f).trans (one_smul ℂ f)

/-- A homomorphism to a product of groups is determined by its components. -/
theorem prodGroup_ext {φ ψ : (prodGroup G H).functions →ₐc[ℂ] K.functions}
    (h : φ.comp (fst G H) = ψ.comp (fst G H)) (h' : φ.comp (snd G H) = ψ.comp (snd G H)) : φ = ψ :=
  BialgHom.ext fun x ↦ DFunLike.congr_fun (prodGroup_algHom_ext
    (φ := (φ : (prodGroup G H).functions →ₐ[ℂ] K.functions))
    (ψ := (ψ : (prodGroup G H).functions →ₐ[ℂ] K.functions)) (DFunLike.congr_fun h)
      (DFunLike.congr_fun h')) x

/-- There is one homomorphism to the trivial group. -/
theorem trivialGroup_ext {φ ψ : trivialGroup.functions →ₐc[ℂ] K.functions} : φ = ψ :=
  BialgHom.ext fun x ↦ DFunLike.congr_fun (algHom_trivialGroup
    (φ : trivialGroup.functions →ₐ[ℂ] K.functions)
    (ψ : trivialGroup.functions →ₐ[ℂ] K.functions)) x

/-- The pentagon. -/
theorem prodAssoc_pentagon (G H K L : ComplexAlgebraicGroup) :
    ((prodMap (BialgHom.id ℂ G.functions) (prodAssoc H K L).toBialgHom).comp
      (prodAssoc G (prodGroup H K) L).toBialgHom).comp
        (prodMap (prodAssoc G H K).toBialgHom (BialgHom.id ℂ L.functions)) =
      (prodAssoc G H (prodGroup K L)).toBialgHom.comp
        (prodAssoc (prodGroup G H) K L).toBialgHom := by
  refine prodGroup_ext (prodGroup_ext (prodGroup_ext ?_ ?_) ?_) ?_ <;>
    exact BialgHom.ext fun f ↦ by simp

/-- The triangle. -/
theorem prodAssoc_triangle (G H : ComplexAlgebraicGroup) :
    (prodMap (BialgHom.id ℂ G.functions) (trivialProd H).toBialgHom).comp
      (prodAssoc G trivialGroup H).toBialgHom =
        prodMap (prodTrivial G).toBialgHom (BialgHom.id ℂ H.functions) := by
  refine prodGroup_ext (prodGroup_ext ?_ trivialGroup_ext) ?_ <;>
    exact BialgHom.ext fun f ↦ by simp

/-- The first hexagon. -/
theorem prodAssoc_hexagon (G H K : ComplexAlgebraicGroup) :
    ((prodAssoc H K G).toBialgHom.comp (prodComm G (prodGroup H K)).toBialgHom).comp
      (prodAssoc G H K).toBialgHom =
        ((prodMap (BialgHom.id ℂ H.functions) (prodComm G K).toBialgHom).comp
          (prodAssoc H G K).toBialgHom).comp
            (prodMap (prodComm G H).toBialgHom (BialgHom.id ℂ K.functions)) := by
  refine prodGroup_ext (prodGroup_ext ?_ ?_) ?_ <;> exact BialgHom.ext fun f ↦ by simp

/-- The second hexagon. -/
theorem prodAssoc_symm_hexagon (G H K : ComplexAlgebraicGroup) :
    ((prodAssoc K G H).symm.toBialgHom.comp (prodComm (prodGroup G H) K).toBialgHom).comp
      (prodAssoc G H K).symm.toBialgHom =
        ((prodMap (prodComm G K).toBialgHom (BialgHom.id ℂ H.functions)).comp
          (prodAssoc G K H).symm.toBialgHom).comp
            (prodMap (BialgHom.id ℂ G.functions) (prodComm H K).toBialgHom) := by
  refine prodGroup_ext ?_ (prodGroup_ext ?_ ?_) <;> exact BialgHom.ext fun f ↦ by simp

/-- Exchanging the factors twice. -/
theorem prodComm_prodComm (G H : ComplexAlgebraicGroup) :
    (prodComm H G).toBialgHom.comp (prodComm G H).toBialgHom =
      BialgHom.id ℂ (prodGroup G H).functions := by
  refine prodGroup_ext ?_ ?_ <;> exact BialgHom.ext fun f ↦ by simp

end FurtherTheorems.MooreTachikawa
