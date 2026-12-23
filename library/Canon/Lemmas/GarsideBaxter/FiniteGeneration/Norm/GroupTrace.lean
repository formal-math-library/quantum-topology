/-
Finite cohomology of a group algebra from a subgroup of invertible index.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Transfer
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Step
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The trace from a subgroup of invertible index

For a subgroup `P` of a finite group `G` whose index is invertible in `k` the averaged sum
`f ↦ [G : P]⁻¹ ∑ g f g⁻¹` over the cosets `gP` is a trace from `kP` to `kG`, so finite cohomology
passes from `kP` to `kG`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.groupTrace`: the trace.

## Main results

* `GarsideBaxter.FiniteGeneration.hasFiniteCohomology_monoidAlgebra_of_index`.
-/

noncomputable section

universe u

open CategoryTheory
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k G : Type u} [Field k] [Group G]

variable (k) in
/-- The inclusion of the algebra of a subgroup. -/
abbrev subgroupHom (P : Subgroup G) : MonoidAlgebra k P →ₐc[k] MonoidAlgebra k G :=
  MonoidAlgebra.mapDomainBialgHom k P.subtype

variable (P : Subgroup G) {X Y : ModuleCat.{u} (MonoidAlgebra k G)}

/-- A map of restricted modules conjugated by a group element. -/
def conjMap (γ : G) :
    ((ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj X ⟶
      (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj Y) →ₗ[k] (X →ₗ[k] Y) where
  toFun f :=
    { toFun := fun x => MonoidAlgebra.of k G γ •
        (show Y from f.hom (MonoidAlgebra.of k G γ⁻¹ • x : X))
      map_add' := fun x y => by
        show MonoidAlgebra.of k G γ • (show Y from f.hom (MonoidAlgebra.of k G γ⁻¹ • (x + y) : X))
          = _
        rw [smul_add]
        exact (congrArg (MonoidAlgebra.of k G γ • ·) (f.hom.map_add _ _)).trans (smul_add _ _ _)
      map_smul' := fun r x => by
        show MonoidAlgebra.of k G γ • (show Y from f.hom (MonoidAlgebra.of k G γ⁻¹ • (r • x) : X))
          = _
        rw [smul_comm]
        refine (congrArg (MonoidAlgebra.of k G γ • ·) ?_).trans (smul_comm _ r _)
        have h := f.hom.map_smul (algebraMap k (MonoidAlgebra k P) r)
          (MonoidAlgebra.of k G γ⁻¹ • x : X)
        have e : ringHomOf (subgroupHom k P) (algebraMap k (MonoidAlgebra k P) r) =
            algebraMap k (MonoidAlgebra k G) r :=
          (subgroupHom k P : MonoidAlgebra k P →ₐ[k] MonoidAlgebra k G).commutes r
        refine Eq.trans (congrArg (fun y : X => (show Y from f.hom y)) ?_) (h.trans ?_)
        · show r • (MonoidAlgebra.of k G γ⁻¹ • x : X) =
            ringHomOf (subgroupHom k P) (algebraMap k (MonoidAlgebra k P) r) •
              (MonoidAlgebra.of k G γ⁻¹ • x : X)
          rw [e, algebraMap_smul]
        · show ringHomOf (subgroupHom k P) (algebraMap k (MonoidAlgebra k P) r) •
              (show Y from f.hom (MonoidAlgebra.of k G γ⁻¹ • x : X)) = _
          rw [e, algebraMap_smul] }
  map_add' f g := LinearMap.ext fun x => smul_add _ _ _
  map_smul' r f := LinearMap.ext fun x => by
    show MonoidAlgebra.of k G γ • (ringHomOf (subgroupHom k P)
      (algebraMap k (MonoidAlgebra k P) r) • (show Y from f.hom _)) = _
    rw [show ringHomOf (subgroupHom k P) (algebraMap k (MonoidAlgebra k P) r) =
        algebraMap k (MonoidAlgebra k G) r from
      (subgroupHom k P : MonoidAlgebra k P →ₐ[k] MonoidAlgebra k G).commutes r, algebraMap_smul,
      smul_comm]
    rfl

/-- The conjugate by a group element only depends on its coset. -/
theorem conjMap_mul_coe (γ : G) (q : P)
    (f : (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj X ⟶
      (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj Y) :
    conjMap P (γ * q) f = conjMap P γ f := by
  refine LinearMap.ext fun x => ?_
  have e : ringHomOf (subgroupHom k P) (MonoidAlgebra.of k P q⁻¹) =
      MonoidAlgebra.of k G ((q : G)⁻¹) := by
    exact MonoidAlgebra.mapDomainBialgHom_single P.subtype q⁻¹ 1
  have h := f.hom.map_smul (MonoidAlgebra.of k P q⁻¹) (MonoidAlgebra.of k G γ⁻¹ • x : X)
  show MonoidAlgebra.of k G (γ * q) •
    (show Y from f.hom (MonoidAlgebra.of k G (γ * q)⁻¹ • x : X)) =
      MonoidAlgebra.of k G γ • (show Y from f.hom (MonoidAlgebra.of k G γ⁻¹ • x : X))
  calc MonoidAlgebra.of k G (γ * q) •
        (show Y from f.hom (MonoidAlgebra.of k G (γ * q)⁻¹ • x : X))
      = MonoidAlgebra.of k G (γ * q) • (show Y from f.hom
          (ringHomOf (subgroupHom k P) (MonoidAlgebra.of k P q⁻¹) •
            (MonoidAlgebra.of k G γ⁻¹ • x : X) : X)) := by
        rw [e, ← mul_smul, ← map_mul, ← mul_inv_rev]
    _ = MonoidAlgebra.of k G (γ * q) • (ringHomOf (subgroupHom k P) (MonoidAlgebra.of k P q⁻¹) •
          (show Y from f.hom (MonoidAlgebra.of k G γ⁻¹ • x : X))) :=
        congrArg (MonoidAlgebra.of k G (γ * q) • ·) h
    _ = _ := by rw [e, ← mul_smul, ← map_mul, mul_inv_cancel_right]

/-- Conjugating and translating. -/
theorem of_smul_conjMap (g γ : G)
    (f : (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj X ⟶
      (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj Y) (x : X) :
    MonoidAlgebra.of k G g • conjMap P γ f x =
      conjMap P (g * γ) f (MonoidAlgebra.of k G g • x) := by
  show MonoidAlgebra.of k G g • MonoidAlgebra.of k G γ • _ =
    MonoidAlgebra.of k G (g * γ) •
      (show Y from f.hom (MonoidAlgebra.of k G (g * γ)⁻¹ • MonoidAlgebra.of k G g • x : X))
  rw [← mul_smul, ← map_mul, ← mul_smul, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

variable [Finite G]

/-- The sum of the conjugates over the cosets. -/
def traceSum :
    ((ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj X ⟶
      (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj Y) →ₗ[k] (X →ₗ[k] Y) :=
  letI := Fintype.ofFinite (G ⧸ P)
  ∑ c : G ⧸ P, conjMap P c.out

/-- The sum of the conjugates commutes with the group. -/
theorem traceSum_of_smul (g : G)
    (f : (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj X ⟶
      (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj Y) (x : X) :
    traceSum P f (MonoidAlgebra.of k G g • x) =
      MonoidAlgebra.of k G g • traceSum P f x := by
  let := Fintype.ofFinite (G ⧸ P)
  have hout : ∀ c : G ⧸ P, conjMap P (g • c).out f = conjMap P (g * c.out) f := fun c => by
    have hc : (QuotientGroup.mk (g * c.out) : G ⧸ P) = g • c := by
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have hmem := QuotientGroup.eq.1 (hc.trans (QuotientGroup.out_eq' (g • c)).symm)
    refine Eq.trans ?_ (conjMap_mul_coe P (g * c.out) ⟨_, hmem⟩ f)
    simp [mul_assoc]
  simp only [traceSum, LinearMap.sum_apply]
  rw [← (MulAction.bijective g).sum_comp
    (fun c : G ⧸ P => conjMap P c.out f (MonoidAlgebra.of k G g • x)), Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [hout, of_smul_conjMap]

/-- The sum of the conjugates of a map as a map of modules. -/
def traceHom (f : (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj X ⟶
      (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj Y) : X ⟶ Y :=
  ModuleCat.ofHom
    { toFun := traceSum P f
      map_add' := map_add (traceSum P f)
      map_smul' := fun a x => by
        simp only [RingHom.id_apply]
        induction a using MonoidAlgebra.induction_on with
        | of g => exact traceSum_of_smul P g f x
        | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
        | smul r a ha => rw [smul_assoc, map_smul, ha, smul_assoc] }

variable (k) in
/-- **The trace from a subgroup of invertible index.** -/
def groupTrace (hP : (P.index : k) ≠ 0) : HomTrace (subgroupHom k P) where
  tr := (P.index : k)⁻¹ •
    { toFun := traceHom P
      map_add' := fun f g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        LinearMap.congr_fun (map_add (traceSum P) f g) x)
      map_smul' := fun r f => ModuleCat.hom_ext (LinearMap.ext fun x =>
        LinearMap.congr_fun (map_smul (traceSum P) r f) x) }
  tr_comp_map {X Y Z} f b := by
    show (P.index : k)⁻¹ • traceHom P _ = ((P.index : k)⁻¹ • traceHom P f) ≫ b
    rw [Linear.smul_comp]
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show traceSum P _ x = b.hom (traceSum P f x)
    simp only [traceSum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun c _ => (b.hom.map_smul _ _).symm
  tr_map_comp {X Y Z} a f := by
    show (P.index : k)⁻¹ • traceHom P _ = a ≫ ((P.index : k)⁻¹ • traceHom P f)
    rw [Linear.comp_smul]
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show traceSum P _ x = traceSum P f (a.hom x)
    simp only [traceSum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun c _ =>
      congrArg (fun y : Y => MonoidAlgebra.of k G c.out • (show Z from f.hom y))
        (a.hom.map_smul _ x)
  tr_map {X Y} a := by
    show (P.index : k)⁻¹ • traceHom P _ = a
    have h : traceHom P ((ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).map a) =
        (P.index : k) • a := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      show traceSum P _ x = (P.index : k) • a.hom x
      simp only [traceSum, LinearMap.sum_apply]
      let := Fintype.ofFinite (G ⧸ P)
      rw [Finset.sum_eq_card_nsmul (b := a.hom x) fun c _ => by
          show MonoidAlgebra.of k G c.out •
            a.hom (MonoidAlgebra.of k G (c.out)⁻¹ • x) = a.hom x
          rw [← map_smul, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul],
        Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
        ← Nat.cast_smul_eq_nsmul k]
    rw [h, smul_smul, inv_mul_cancel₀ hP, one_smul]

/-- **Finite cohomology passes from a subgroup of invertible index to the group.** -/
theorem hasFiniteCohomology_monoidAlgebra_of_index (hP : (P.index : k) ≠ 0)
    (h : HasFiniteCohomology k (MonoidAlgebra k P)) :
    HasFiniteCohomology k (MonoidAlgebra k G) :=
  .of_homTrace
    (fun M _ => projective_restrictScalars_of_injective (subgroupHom k P)
      (MonoidAlgebra.mapDomain_injective Subtype.val_injective) M)
    (groupTrace k P hP) h

end GarsideBaxter.FiniteGeneration
