import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.GroupTrace
import Canon.Published3.Representation.RelativeTrace

/-!
# Traces from a subgroup on modules over group algebras

Let `P` be a subgroup of a finite group `G` and let `X` and `Y` be modules over the group algebra
`k[G]`. Maps of modules over `k[G]` are maps of the representations of `G` on `X` and `Y`, and maps
of the restricted modules are maps of the restricted representations. Under these identifications
the traces on modules are the relative trace and the average on representations.

## Main definitions

* `Published3.Links.RelativeTrace.homEquiv`: maps of modules are maps of representations.
* `Published3.Links.RelativeTrace.restrictHomEquiv`: the same over the algebra of the subgroup.

## Main results

* `Published3.Links.RelativeTrace.homEquiv_traceHom`, `traceSum_eq`, `homEquiv_groupTrace`.
-/

universe u

open CategoryTheory GarsideBaxter.FiniteGeneration Representation
open scoped ModuleCat

namespace Published3.Links.RelativeTrace

noncomputable section

variable {k G : Type u} [Field k] [Group G] (P : Subgroup G)
  {X Y : ModuleCat.{u} (MonoidAlgebra k G)}

/-- The representation of a group on a module over its group algebra. -/
abbrev rep (X : ModuleCat.{u} (MonoidAlgebra k G)) : Representation k G X :=
  Representation.ofModule' X

/-- The module over the algebra of a subgroup. -/
abbrev restrict (X : ModuleCat.{u} (MonoidAlgebra k G)) : ModuleCat.{u} (MonoidAlgebra k P) :=
  (ModuleCat.restrictScalars (ringHomOf (subgroupHom k P))).obj X

/-- A linear map that commutes with the group is linear over the group algebra. -/
theorem map_smul_of_intertwining (f : IntertwiningMap (rep X) (rep Y)) (a : MonoidAlgebra k G)
    (x : X) : f (a • x) = a • f x := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact f.isIntertwining _ _ g x
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | smul r a ha => rw [smul_assoc, map_smul, ha, smul_assoc]

/-- Maps of modules over the group algebra are maps of representations. -/
def homEquiv : (X ⟶ Y) ≃ IntertwiningMap (rep X) (rep Y) where
  toFun f :=
    { toLinearMap := f.hom.restrictScalars k
      isIntertwining' := fun g => LinearMap.ext fun x => f.hom.map_smul (MonoidAlgebra.of k G g) x }
  invFun f := ModuleCat.ofHom
    { toFun := f
      map_add' := map_add f
      map_smul' := map_smul_of_intertwining f }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inclusion of the algebra of a subgroup on elements of the subgroup. -/
theorem ringHomOf_of (p : P) : ringHomOf (subgroupHom k P) (MonoidAlgebra.of k P p) =
    MonoidAlgebra.of k G p :=
  MonoidAlgebra.mapDomainBialgHom_single P.subtype p 1

/-- The inclusion of the algebra of a subgroup on scalars. -/
theorem ringHomOf_algebraMap (r : k) :
    ringHomOf (subgroupHom k P) (algebraMap k (MonoidAlgebra k P) r) =
      algebraMap k (MonoidAlgebra k G) r :=
  (subgroupHom k P : MonoidAlgebra k P →ₐ[k] MonoidAlgebra k G).commutes r

/-- A map of restricted modules commutes with the image of the algebra of the subgroup. -/
theorem hom_smul (f : restrict P X ⟶ restrict P Y) (a : MonoidAlgebra k P) (x : X) :
    (show Y from f.hom (ringHomOf (subgroupHom k P) a • x : X)) =
      ringHomOf (subgroupHom k P) a • (show Y from f.hom x) :=
  f.hom.map_smul a x

/-- A linear map that commutes with a subgroup is linear over the algebra of the subgroup. -/
theorem map_smul_of_restrict
    (f : IntertwiningMap ((rep X).comp P.subtype) ((rep Y).comp P.subtype))
    (a : MonoidAlgebra k P) (x : X) :
    f (ringHomOf (subgroupHom k P) a • x) = ringHomOf (subgroupHom k P) a • f x := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [ringHomOf_of]
    exact f.isIntertwining _ _ g x
  | add a b ha hb => rw [map_add, add_smul, map_add, ha, hb, add_smul]
  | smul r a ha =>
    rw [Algebra.smul_def, map_mul, ringHomOf_algebraMap, mul_smul, mul_smul, algebraMap_smul,
      algebraMap_smul, map_smul, ha]

/-- Maps of modules over the algebra of a subgroup are maps of the restricted representations. -/
def restrictHomEquiv : (restrict P X ⟶ restrict P Y) ≃
    IntertwiningMap ((rep X).comp P.subtype) ((rep Y).comp P.subtype) where
  toFun f :=
    { toFun := fun x => f.hom x
      map_add' := fun x y => f.hom.map_add x y
      map_smul' := fun r x => by
        have h := hom_smul P f (algebraMap k (MonoidAlgebra k P) r) x
        rwa [ringHomOf_algebraMap, algebraMap_smul, algebraMap_smul] at h
      isIntertwining' := fun g => LinearMap.ext fun x => by
        have h := hom_smul P f (MonoidAlgebra.of k P g) x
        rwa [ringHomOf_of] at h }
  invFun f := ModuleCat.ofHom (X := restrict P X) (Y := restrict P Y)
    { toFun := fun x => f x
      map_add' := fun x y => map_add f (x : X) (y : X)
      map_smul' := fun a x => map_smul_of_restrict P f a x }
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite G]

/-- The sum of the conjugates over the cosets of a map of modules is the linear map that underlies
the relative trace. -/
theorem traceSum_eq (f : restrict P X ⟶ restrict P Y) :
    traceSum P f = (relativeTrace (rep X) (rep Y) P (restrictHomEquiv P f)).toLinearMap := by
  rw [traceSum, Subsingleton.elim (Fintype.ofFinite (G ⧸ P)) P.fintypeQuotientOfFiniteIndex,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [← QuotientGroup.out_eq' c]
  rfl

/-- The trace of a map of modules over the algebra of a subgroup is the relative trace of the map of
representations. -/
theorem homEquiv_traceHom (f : restrict P X ⟶ restrict P Y) :
    homEquiv (traceHom P f) = relativeTrace (rep X) (rep Y) P (restrictHomEquiv P f) :=
  IntertwiningMap.ext (traceSum_eq P f)

/-- The normalised trace of a map of modules over the algebra of a subgroup of invertible index is
the average of the map of representations. -/
theorem homEquiv_groupTrace [Invertible (P.index : k)] (hP : (P.index : k) ≠ 0)
    (f : restrict P X ⟶ restrict P Y) :
    homEquiv ((groupTrace k P hP).tr f) =
      relativeAverage (rep X) (rep Y) P (restrictHomEquiv P f) := by
  refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  have h := LinearMap.congr_fun (traceSum_eq P f) x
  change (P.index : k)⁻¹ • traceSum P f x = ⅟(P.index : k) • _
  rw [h, invOf_eq_inv]

end

end Published3.Links.RelativeTrace
