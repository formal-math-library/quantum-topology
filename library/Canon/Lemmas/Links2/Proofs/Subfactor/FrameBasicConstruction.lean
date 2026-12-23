import Canon.Lemmas.Links2.Proofs.Subfactor.BasicConstruction
import Canon.Lemmas.Links2.Proofs.Subfactor.Realisation
import Canon.Other.Proofs.Lemmas.Subfactor.FrameIndex
import Canon.Subfactor.IsSubfactor

/-!
# A II₁ factor in its basic construction

Let `N` be a subfactor of a II₁ factor `M` that has a right frame.  The proofs treat the basic
construction of `N` as a II₁ factor of its own, with the inclusion of `M`, the Jones projection and
the image of `M` as a subfactor.  Up to the isomorphism of the two Hilbert spaces `L²(M)` these are
the official basic construction, left multiplication, the official Jones projection and the official
subfactor of the left multiplications.

## Main results

* `Published2.Links.FrameBasicConstruction.isSubfactor_ofRange`: the image of a homomorphism.
* `Published2.Links.FrameBasicConstruction.carrierEquiv`: the basic construction.
* `Published2.Links.FrameBasicConstruction.coe_carrierEquiv_incl`: the inclusion of `M`.
* `Published2.Links.FrameBasicConstruction.coe_carrierEquiv_proj`: the Jones projection.
* `Published2.Links.FrameBasicConstruction.isSubfactor_range`: `M` as a subfactor.
-/

open Canon FiniteVonNeumannAlgebra
open Canon.Subfactor (RightFrame ofRange self)
open Published2.Links.Subfactor

universe u v

namespace Published2.Links.FrameBasicConstruction

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- **The image of a homomorphism.**  A homomorphism of II₁ factors from `M` to `P` that keeps the
traces makes `M` a subfactor of `P`.  Officially, on `L²(P)`, it consists of the left
multiplications by the images of the elements of `M`. -/
theorem isSubfactor_ofRange {P : Type v} [CStarAlgebra P] [FiniteVonNeumannAlgebra P]
    [IIOneFactor P] (f : M →⋆ₐ[ℂ] P) (hf : ∀ x, tr (f x) = tr x) :
    Subfactor.IsSubfactor (onL2 (ofRange f hf)) (onL2 (self P)) ∧
      (onL2 (ofRange f hf) : Set (L2 P →L[ℂ] L2 P)) = Set.range fun x => leftMul (f x) :=
  ⟨⟨onL2_le_self, (isIIOneFactor_onL2 _).1, (isIIOneFactor_onL2 _).1⟩,
    Set.ext fun _ => ⟨fun ⟨_, ⟨x, h⟩, h'⟩ => ⟨x, (congrArg leftMul h).trans h'⟩,
      fun ⟨x, h⟩ => ⟨f x, ⟨x, rfl⟩, h⟩⟩⟩

variable {N : Canon.Subfactor M} (F : N.RightFrame)

/-- **The basic construction** of the proofs is isomorphic to the official one. -/
noncomputable def carrierEquiv :
    F.Carrier ≃⋆ₐ[ℂ] ((traceState M).basicConstruction N.toStarSubalgebra).toStarSubalgebra :=
  StarAlgEquiv.ofBijective
    (((l2Equiv M).conjStarAlgEquiv.toStarAlgHom.comp
      N.basicConstruction.toStarSubalgebra.subtype).codRestrict _ fun z =>
        (conj_mem_basicConstruction_iff N).2 z.2)
    ⟨fun _ _ h => Subtype.ext ((l2Equiv M).conjStarAlgEquiv.injective (congrArg Subtype.val h)),
      fun T => ⟨⟨(l2Equiv M).conjStarAlgEquiv.symm T, (conj_mem_basicConstruction_iff N).1 (by
        rw [StarAlgEquiv.apply_symm_apply]; exact T.2)⟩,
        Subtype.ext ((l2Equiv M).conjStarAlgEquiv.apply_symm_apply _)⟩⟩

/-- The inclusion of `M` in the basic construction is the official left multiplication. -/
theorem coe_carrierEquiv_incl (x : M) :
    (carrierEquiv F (F.incl x) : (traceState M).L2 →L[ℂ] (traceState M).L2) =
      (traceState M).leftMul x :=
  conj_leftMul x

/-- The projection in the basic construction is the official Jones projection. -/
theorem coe_carrierEquiv_proj :
    (carrierEquiv F F.proj : (traceState M).L2 →L[ℂ] (traceState M).L2) =
      (traceState M).jonesProjection N.toStarSubalgebra :=
  conj_jonesProjection N

/-- The left multiplications by the elements of `M` are a von Neumann algebra. -/
theorem mem_generated_leftMul_iff {T : (traceState M).L2 →L[ℂ] (traceState M).L2} :
    T ∈ VonNeumannAlgebra.generated (Set.range (traceState M).leftMul) ↔
      ∃ x, (traceState M).leftMul x = T := by
  refine ⟨fun h => ?_, fun ⟨x, h⟩ => VonNeumannAlgebra.subset_generated _ ⟨x, h⟩⟩
  set G := (l2Equiv M).conjStarAlgEquiv
  have h1 : G.symm T ∈ VonNeumannAlgebra.generated (Set.range (leftMul (M := M))) := by
    rw [← G.apply_symm_apply T] at h
    refine (TracialVector.map_mem_centralizer_iff G
      (TracialVector.map_mem_centralizer_iff G fun S => exists_congr fun x => ?_) _).1 h
    rw [← conj_leftMul, (EquivLike.injective _).eq_iff]
  obtain ⟨x, -, hx⟩ := VonNeumannAlgebra.generated_le (M := onL2 (self M))
    (Set.range_subset_iff.2 fun x => leftMul_mem_onL2_iff.2 (Canon.Subfactor.mem_self x)) h1
  exact ⟨x, (conj_leftMul x).symm.trans ((congrArg G hx).trans (G.apply_symm_apply T))⟩

/-- **`M` as a subfactor of the basic construction.**  Officially it is the subfactor of the left
multiplications by the elements of `M`. -/
theorem isSubfactor_range :
    Subfactor.IsSubfactor (.generated (Set.range (traceState M).leftMul))
        ((traceState M).basicConstruction N.toStarSubalgebra) ∧
      ∀ z : F.Carrier, (carrierEquiv F z : (traceState M).L2 →L[ℂ] (traceState M).L2) ∈
        VonNeumannAlgebra.generated (Set.range (traceState M).leftMul) ↔ z ∈ F.range := by
  have hinj : Function.Injective (traceState M).leftMul := fun x y h => leftMul_injective <|
    (EquivLike.injective (l2Equiv M).conjStarAlgEquiv) (by rw [conj_leftMul, conj_leftMul, h])
  refine ⟨⟨VonNeumannAlgebra.generated_le (Set.subset_union_left.trans
    (VonNeumannAlgebra.subset_generated _)), fun T hT hc => ?_, fun T hT hc => ?_⟩, fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := mem_generated_leftMul_iff.1 hT
    have hx : x ∈ Set.center M := Semigroup.mem_center_iff.2 fun y => hinj (by
      rw [map_mul, map_mul]
      exact VonNeumannAlgebra.mem_commutant_iff.1 hc _ (mem_generated_leftMul_iff.2 ⟨y, rfl⟩))
    rw [IIOneFactor.center_eq] at hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, by rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]⟩
  · obtain ⟨z, hz⟩ := EquivLike.surjective (carrierEquiv F) ⟨T, hT⟩
    have hz' : z ∈ Set.center F.Carrier := Semigroup.mem_center_iff.2 fun y =>
      EquivLike.injective (carrierEquiv F) (Subtype.ext (by
        rw [map_mul, map_mul, hz]
        exact VonNeumannAlgebra.mem_commutant_iff.1 hc _ (carrierEquiv F y).2))
    rw [IIOneFactor.center_eq] at hz'
    obtain ⟨c, rfl⟩ := hz'
    rw [AlgHomClass.commutes] at hz
    exact ⟨c, (congrArg Subtype.val hz).symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  · rw [mem_generated_leftMul_iff]
    refine exists_congr fun x => ?_
    rw [← coe_carrierEquiv_incl F, ← Subtype.ext_iff, (EquivLike.injective _).eq_iff]
    rfl

end Published2.Links.FrameBasicConstruction
