import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Exhaustion
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ExhaustionBound
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.DevissageBound
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreSections

/-!
# Bounds on pushes from exhausting cut-out loci

Let cut-out loci `S 0 ⊆ S 1 ⊆ ⋯` of `W` contain all field points of a prestack over `W_dR`.  A
push of a sheaf on it is bounded at field points by `m` as soon as the pushes of its parts on the
loci are: this computes bounds on pushes from ind-schemes on their stages.  When the parts are
pushed from schemes proper over the target, the stages may be bounded on strata.

## Main results

* `LanglandsTheory.fieldBound_push_of_exhaustion`: the bound;
* `LanglandsTheory.fieldBound_push_of_properStages`: the bound from strata of proper stages.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry TopologicalSpace
  DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack Kashiwara

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {S O : ℕ → Set W.obj}
  {U B : Prestack k} (t : U ⟶ ClassicalPrestack.deRham W) (π : U ⟶ B)

/-- **A push is bounded as soon as the pushes of the parts on exhausting loci are.** -/
theorem fieldBound_push_of_exhaustion
    (hπ : ∀ M : qcohHo.obj (op U), ∃ (N : qcohHo.obj (op B))
      (η : M ⟶ (sheafPullback π).obj N), (sheafPullback π).IsUniversalArrowTo η)
    (hdetect : ∀ M : qcohHo.obj (op U), (∀ m, fieldBound U m M) → IsZero M)
    (h : ∀ j, CutOut W (S j) (O j)) (hS : ∀ j, S j ⊆ S (j + 1)) (hO : ∀ j, O (j + 1) ⊆ O j)
    {M : qcohHo.obj (op U)}
    (hcover : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌), (dgPoints.algebra U).app _ p = algebraVertex R →
        IsFieldAlgebra R → ∃ j, p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S j)))
    {m : ℤ}
    (hstage : ∀ (j : ℕ) (M' : qcohHo.obj (op U)),
      (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O j)), ∀ n a,
        ((valueTuple U M'.as.as y).obj a).toDGModule.HomologyVanishes n) →
      (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S j)), ∀ n,
        (∀ a, ((valueTuple U M'.as.as y).obj a).toDGModule.HomologyVanishes n) ↔
          ∀ a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes n) →
      ∀ (N : qcohHo.obj (op B)) (η : M' ⟶ (sheafPullback π).obj N),
        (sheafPullback π).IsUniversalArrowTo η → fieldBound B m N)
    {N : qcohHo.obj (op B)} (η : M ⟶ (sheafPullback π).obj N)
    (hη : (sheafPullback π).IsUniversalArrowTo η) : fieldBound B m N := by
  obtain ⟨hshift, hpre, hzero, hadd, htri, hcs, -, hexact, hcop, -, hψ⟩ :=
    exists_triangulated_qcohHo (k := k)
  have := CategoryTheory.Functor.IsUniversalArrowTo.isRightAdjoint hπ
  let L := (sheafPullback π).leftAdjoint
  let adj : L ⊣ sheafPullback π := Adjunction.ofIsRightAdjoint _
  obtain ⟨i⟩ := nonempty_iso_of_isUniversalArrowTo adj hη
  refine (fieldBound B m).prop_of_iso i ?_
  let _ : ∀ T : Prestack k, HasShift (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := hshift
  let _ : ∀ T : Prestack k, Preadditive (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := hpre
  have : ∀ T : Prestack k, HasZeroObject (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := hzero
  have : ∀ (T : Prestack k) (n : ℤ),
      (shiftFunctor (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) n).Additive := hadd
  let _ : ∀ T : Prestack k, Pretriangulated (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := htri
  obtain ⟨φU, hdistU⟩ := hψ U
  obtain ⟨φB, hdistB⟩ := hψ B
  have : HasCoproducts.{u} (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) := hcop U
  let Q : SSet.hoFunctor.obj (QCoh B : SSet.{u + 1}) ⥤ SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}) :=
    sheafPullback π
  let _ : Q.CommShift ℤ := hcs π
  have : Q.IsTriangulated := hexact π
  obtain ⟨M', s, a, ha, hiso, hzero', hval⟩ := CutOut.exists_exhaustion t h hS hO M hcover
  refine fieldBound_leftAdjoint_of_exhaustion φU hdistU (Q := Q) (t := s) a φB hdistB adj ha
    hdetect hiso
    fun j => ?_
  obtain ⟨P, θ, hθ⟩ := hπ (M' j)
  obtain ⟨e⟩ := nonempty_iso_of_isUniversalArrowTo adj hθ
  exact (fieldBound B m).prop_of_iso e.symm (hstage j (M' j) (hzero' j) (hval j) P θ hθ)

/-- **Bounds on strata of proper stages bound a push.**  Let the parts on exhausting loci be pushed
from schemes proper over the target, compatibly with the map to it.  If on every irreducible closed
subset of a stage the restriction is bounded by `m - 2 r` over a non-empty open part with fibres of
dimension at most `r`, the push is bounded by `m`, given the bound on proper pushes by the
dimension of fibres. -/
theorem fieldBound_push_of_properStages {Y : Over (Spec (CommRingCat.of k))}
    (hY : IsSeparatedFiniteType Y) (π : U ⟶ (schemeDeRham k).obj Y)
    (hπ : ∀ M : qcohHo.obj (op U), ∃ (N : qcohHo.obj (op ((schemeDeRham k).obj Y)))
      (η : M ⟶ (sheafPullback π).obj N), (sheafPullback π).IsUniversalArrowTo η)
    (hdetect : ∀ M : qcohHo.obj (op U), (∀ m, fieldBound U m M) → IsZero M)
    (h : ∀ j, CutOut W (S j) (O j)) (hS : ∀ j, S j ⊆ S (j + 1)) (hO : ∀ j, O (j + 1) ⊆ O j)
    {M : qcohHo.obj (op U)}
    (hcover : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌), (dgPoints.algebra U).app _ p = algebraVertex R →
        IsFieldAlgebra R → ∃ j, p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S j)))
    (X : ℕ → Over (Spec (CommRingCat.of k))) (f : ∀ j, X j ⟶ Y) [∀ j, IsProper (f j).left]
    (g : ∀ j, (schemeDeRham k).obj (X j) ⟶ U) (hg : ∀ j, g j ≫ π = (schemeDeRham k).map (f j))
    (hpush : ∀ (j : ℕ) (M' : qcohHo.obj (op U)),
      (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O j)), ∀ n a,
        ((valueTuple U M'.as.as y).obj a).toDGModule.HomologyVanishes n) →
      (sheafPullback (g j)).IsUniversalArrowTo (𝟙 ((sheafPullback (g j)).obj M')))
    (hbound : ∀ (j : ℕ) (Z : Set (X j).left), IsLocallyClosed Z → ∀ r : ℕ,
      (∀ y, topologicalKrullDim ↥(Z ∩ (f j).left ⁻¹' {y}) ≤ r) → ∀ l : ℤ,
        pushBound (f j) Z l (l + 2 * (r : ℤ)))
    {m : ℤ}
    (hM : ∀ (j : ℕ) (Z : Set (X j).left), IsClosed Z → IsIrreducible Z →
      ∃ (V : Set (X j).left) (r : ℕ), IsOpen V ∧ (Z ∩ V).Nonempty ∧
        (∀ y, topologicalKrullDim ↥(Z ∩ V ∩ (f j).left ⁻¹' {y}) ≤ r) ∧
        ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
          (p : (dgPoints ((schemeDeRham k).obj (X j)) : SSet.{u + 1}) _⦋0⦌),
          (dgPoints.algebra ((schemeDeRham k).obj (X j))).app _ p = algebraVertex R →
            IsFieldAlgebra R →
              ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt p) ⊆ Z ∩ V →
                ∀ n, m - 2 * (r : ℤ) < n → ∀ a, ((valueTuple _
                  ((sheafPullback (g j)).obj M).as.as p).obj a).toDGModule.HomologyVanishes n)
    {N : qcohHo.obj (op ((schemeDeRham k).obj Y))} (η : M ⟶ (sheafPullback π).obj N)
    (hη : (sheafPullback π).IsUniversalArrowTo η) :
    fieldBound ((schemeDeRham k).obj Y) m N := by
  refine fieldBound_push_of_exhaustion t π hπ hdetect h hS hO hcover (fun j M' hz hv P θ hθ => ?_)
    η hη
  have h₁ : sheafPullback ((schemeDeRham k).map (f j)) =
      sheafPullback π ⋙ sheafPullback (g j) := by rw [← hg j, sheafPullback_comp]
  refine fieldBound_push_of_irreducible_strata (f j) hY (hbound j) (fun Z hZ hirr => ?_) _
    (CategoryTheory.Functor.IsUniversalArrowTo.of_comp h₁ (hpush j M' hz) hθ)
  obtain ⟨V, r, hV, hne, hdim, hval⟩ := hM j Z hZ hirr
  refine ⟨V, r, hV, hne, hdim, fun R p hp hR hpV n hn => ?_⟩
  have hval := hval R p hp hR hpV n hn
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh U : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  obtain ⟨F', rfl⟩ : ∃ F : (QCoh U : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) = M' :=
    SSet.Truncated.HomotopyCategory.mk_surjective M'
  refine forall_homologyVanishes_pullback (g j) F' p n ?_
  have hp' : (dgPoints.algebra U).app _ ((dgPointsMap (g j)).app _ p) = algebraVertex R :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (dgPointsMap_algebra (g j)) (op ⦋0⦌)) p).trans hp
  rcases (h j).mem_or_mem_of_isField t hp' hR.1 with hy | hy
  · exact (hv _ hy n).2 ((valueTuple_pullback (g j) F p) ▸ hval)
  · exact hz _ hy n

end LanglandsTheory

end
