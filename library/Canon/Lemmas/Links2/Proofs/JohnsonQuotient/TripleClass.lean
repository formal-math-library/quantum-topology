/-
The quotient of the third exterior power by the symplectic module, in the proofs and in the library.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TripleClass
import Canon.Published2.JohnsonQuotient
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Classes of triples

Let `H = ℤ^(2g)` with its standard symplectic basis.  The proofs write a product `u ∧ v ∧ w` as an
alternating tensor with `(2g)³` coordinates and divide all the tensors by the submodule `ω ∧ H`.
The library divides the third exterior power.

## Main definitions

* `Published2.Links.JohnsonQuotient.toTens`: the tensor of an element of the third exterior power.
* `Published2.Links.JohnsonQuotient.toTripleClass`: its class.

## Main results

* `Published2.Links.JohnsonQuotient.map_toTens_omegaWedge`: the submodules `ω ∧ H` agree.
* `Published2.Links.JohnsonQuotient.toTripleClass_injective`, `range_toTripleClass`: the official
  quotient is the subgroup that the classes of triples span in the quotient of the proofs.
* `Published2.Links.JohnsonQuotient.toTripleClass_tripleClass`: the classes of triples agree.
* `Published2.Links.JohnsonQuotient.classAct_toTripleClass`: the actions agree.
-/

open FiniteTypeFoundations FiniteTypeFoundations.MoritaCore Matrix
open Published2.JohnsonQuotient (omegaWedge wedgeOmega TripleQuotient symplecticAction)

noncomputable section

namespace Published2.Links.JohnsonQuotient

variable {g : ℕ}

variable (g) in
/-- The standard symplectic basis of `ℤ^(2g)`. -/
abbrev basis : Module.Basis (Fin g ⊕ Fin g) ℤ (Vec g) := Pi.basisFun ℤ (Fin g ⊕ Fin g)

/-- The coordinate of an element of the third exterior power at three basis vectors. -/
def coordinate (s : Fin 3 → Fin g ⊕ Fin g) : Module.Dual ℤ (⋀[ℤ]^3 (Vec g)) :=
  exteriorPower.pairingDual ℤ (Vec g) 3 (exteriorPower.ιMulti ℤ 3 fun j => (basis g).coord (s j))

/-- The alternating tensor of an element of the third exterior power. -/
def toTens : ⋀[ℤ]^3 (Vec g) →ₗ[ℤ] Tens g where
  toFun x r := Matrix.of fun p q => coordinate ![r, p, q] x
  map_add' x y := by
    ext r p q
    exact map_add (coordinate ![r, p, q]) x y
  map_smul' c x := by
    ext r p q
    exact map_smul (coordinate ![r, p, q]) c x

/-- The tensor of a product of three vectors is their alternated product. -/
theorem toTens_ιMulti (v : Fin 3 → Vec g) :
    toTens (exteriorPower.ιMulti ℤ 3 v) = JohnsonKernel.wedgeTriple (v 0) (v 1) (v 2) := by
  ext r p q
  change coordinate ![r, p, q] _ = _
  rw [coordinate, exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_three]
  simp [JohnsonKernel.wedgeTriple]
  ring

/-- An element of the third exterior power is determined by its tensor. -/
theorem toTens_injective : Function.Injective (toTens (g := g)) := by
  classical
  let _ : LinearOrder (Fin g ⊕ Fin g) := linearOrderOfSTO WellOrderingRel
  refine fun x y h => ((basis g).exteriorPower 3).repr.injective (Finsupp.ext fun s => ?_)
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_repr_apply]
  let t := Set.powersetCard.ofFinEmbEquiv.symm s
  have ht : exteriorPower.ιMultiDual ℤ 3 (basis g) s = coordinate ![t 0, t 1, t 2] :=
    congrArg (fun f => exteriorPower.pairingDual ℤ (Vec g) 3 (exteriorPower.ιMulti ℤ 3 f))
      (funext fun j => by fin_cases j <;> rfl)
  rw [ht]
  exact congrFun (congrFun (congrFun h (t 0)) (t 1)) (t 2)

/-- The tensor of `h ∧ ω` is the product of the symplectic form with `h`. -/
theorem toTens_wedgeOmega (h : Vec g) :
    toTens (wedgeOmega (basis g) h) = JohnsonKernel.wedgeWith (omegaMatrix g) h := by
  have hω : wedgeOmega (basis g) h =
      ∑ i, exteriorPower.ιMulti ℤ 3 ![h, basis g (.inl i), basis g (.inr i)] := by
    refine Subtype.ext ?_
    change ExteriorAlgebra.ι ℤ h * (Published2.JohnsonQuotient.omega (basis g)).1 = _
    simp [Published2.JohnsonQuotient.omega, Finset.mul_sum, ExteriorAlgebra.ιMulti_apply]
  rw [hω, map_sum, JohnsonKernel.omegaMatrix_eq_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toTens_ιMulti, ← JohnsonKernel.wedgeTriple_rotate]
  simp [JohnsonKernel.wedgeTriple]

/-- **The submodules agree**: for every genus the tensors of the elements of `ω ∧ H` are the
products of the symplectic class with the vectors. -/
theorem map_toTens_omegaWedge :
    (omegaWedge (basis g)).map toTens = JohnsonKernel.omegaTriples g := by
  rw [omegaWedge, ← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext toTens_wedgeOmega)

/-- The class of the tensor of an element of the third exterior power. -/
def toTripleClass : TripleQuotient (basis g) →ₗ[ℤ] JohnsonKernel.TripleClass g :=
  (omegaWedge (basis g)).mapQ (JohnsonKernel.omegaTriples g) toTens
    (Submodule.map_le_iff_le_comap.1 map_toTens_omegaWedge.le)

/-- **The classes of triples agree**: for all vectors `u`, `v`, `w` the official class of
`u ∧ v ∧ w` corresponds to the class of the proofs. -/
theorem toTripleClass_tripleClass (v : Fin 3 → Vec g) :
    toTripleClass (Published2.JohnsonQuotient.tripleClass (basis g) v) =
      JohnsonKernel.tripleClass (v 0) (v 1) (v 2) :=
  congrArg Submodule.Quotient.mk (toTens_ιMulti v)

/-- **The quotients agree**, first half: an element of the official quotient is determined by its
class in the proofs. -/
theorem toTripleClass_injective : Function.Injective (toTripleClass (g := g)) := by
  rw [← LinearMap.ker_eq_bot, toTripleClass, Submodule.ker_mapQ, ← map_toTens_omegaWedge,
    Submodule.comap_map_eq_of_injective toTens_injective, Submodule.mkQ_map_self]

/-- **The quotients agree**, second half: the elements of the official quotient correspond to the
sums of classes of triples of the proofs. -/
theorem range_toTripleClass : LinearMap.range (toTripleClass (g := g)) =
    Submodule.span ℤ {x | ∃ u v w, x = JohnsonKernel.tripleClass u v w} := by
  have h : LinearMap.range (toTripleClass (g := g)) = (⊤ : Submodule ℤ (⋀[ℤ]^3 (Vec g))).map
      (toTripleClass ∘ₗ (omegaWedge (basis g)).mkQ) := by
    rw [Submodule.map_comp, ← LinearMap.range_eq_map, Submodule.range_mkQ, LinearMap.range_eq_map]
  rw [h, ← exteriorPower.ιMulti_span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v 0, v 1, v 2, toTripleClass_tripleClass v⟩
  · rintro ⟨u, v, w, rfl⟩
    exact ⟨_, ⟨![u, v, w], rfl⟩, toTripleClass_tripleClass _⟩

/-- **The actions agree**: an automorphism `θ` of the free group that fixes the surface word acts on
the classes of the proofs as the matrix of `θ` acts on the official quotient. -/
theorem classAct_toTripleClass (θ : Surface.Johnson.wordStabilizer g)
    (x : TripleQuotient (basis g)) :
    JohnsonKernel.classAct θ (toTripleClass x) =
      toTripleClass (symplecticAction (basis g)
        ⟨classMatrix (θ : Aut g), classMatrix_mem_symplecticGroup θ⟩ x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  suffices h : act (classMatrix (θ : Aut g)) ∘ₗ toTens = toTens ∘ₗ exteriorPower.map 3
      (Matrix.toLin (basis g) (basis g) (classMatrix (θ : Aut g))) from
    congrArg Submodule.Quotient.mk (LinearMap.congr_fun h x)
  refine exteriorPower.linearMap_ext ?_
  ext1 v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, toTens_ιMulti,
    exteriorPower.map_apply_ιMulti, JohnsonKernel.act_wedgeTriple]
  simp [Matrix.toLin_eq_toLin']

end Published2.Links.JohnsonQuotient
