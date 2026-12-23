import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreDetect
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreSections
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.StratumInduction

/-!
# Bounds on pushes from quasi-finite strata

A push of crystals is exact, so a bound on the pushes of the crystals bounded by `m` and zero at
the field points off a locally closed subset with fibres of dimension at most `r` follows from
the same bound for the crystals zero at the field points off an affine piece of the subset that is
quasi-finite over `r`-dimensional affine space over the target.

## Main results

* `LanglandsTheory.fieldBound_push_of_strata`: the reduction to strata;
* `LanglandsTheory.fieldBound_push_of_quasiFinite_strata`: the reduction to quasi-finite strata;
* `LanglandsTheory.fieldBound_push_scheme_of_quasiFinite_strata`: on the de Rham prestack of a
  scheme, where field points detect zero crystals.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  DerivedGeometry InfinityCat InfinityFoundations AlgebraicGeometry

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack Kashiwara

variable {k : Type u} [Field k] [CharZero k] {X₀ : Over (Spec (CommRingCat.of k))}
  [IsSeparated X₀.hom] [LocallyOfFiniteType X₀.hom] [QuasiCompact X₀.hom]

section Push

variable {W : ClassicalPrestack k}
  (q : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)).toBasedCategory)
  {U B : Prestack k} (t : U ⟶ ClassicalPrestack.deRham W) (π : U ⟶ B)
  (hπ : ∀ M : qcohHo.obj (op U), ∃ (N : qcohHo.obj (op B))
    (η : M ⟶ (sheafPullback π).obj N), (sheafPullback π).IsUniversalArrowTo η)
  (hdetect : ∀ M : qcohHo.obj (op U), (∀ m, fieldBound U m M) → IsZero M)

include hπ hdetect

/-- **A bound on pushes is reduced to strata.**  Let a property pass to sheaves that vanish at
field points wherever a sheaf with it does.  The pushes of the sheaves with it that are zero at the
field points off a closed subset are bounded by `m'` once every non-empty closed part of the subset
meets an open subset in a piece off which this holds. -/
theorem fieldBound_push_of_strata {Q : qcohHo.obj (op U) → Prop}
    (hQ : ∀ M M' : qcohHo.obj (op U),
      (∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌),
        (dgPoints.algebra U).app _ p = algebraVertex R → IsFieldAlgebra R → ∀ d,
          (∀ a, ((valueTuple U M.as.as p).obj a).toDGModule.HomologyVanishes d) →
            ∀ a, ((valueTuple U M'.as.as p).obj a).toDGModule.HomologyVanishes d) → Q M → Q M')
    {Z₀ : Set X₀.left} (hZ₀ : IsClosed Z₀) {m' : ℤ}
    (hstratum : ∀ Z ⊆ Z₀, IsClosed Z → Z.Nonempty →
      ∃ V : Set X₀.left, IsOpen V ∧ (Z ∩ V).Nonempty ∧
        ∀ M : qcohHo.obj (op U), Q M → ZeroAtFieldPoints q t (Z ∩ V)ᶜ M →
          ∀ (N : qcohHo.obj (op B)) (η : M ⟶ (sheafPullback π).obj N),
            (sheafPullback π).IsUniversalArrowTo η → fieldBound B m' N)
    {M : qcohHo.obj (op U)} (hm : Q M) (hM : ZeroAtFieldPoints q t Z₀ᶜ M)
    {N : qcohHo.obj (op B)} (η : M ⟶ (sheafPullback π).obj N)
    (hη : (sheafPullback π).IsUniversalArrowTo η) : fieldBound B m' N := by
  obtain ⟨hshift, hpre, hzero, hadd, htri, _, -, hexact, -, -, hψ⟩ :=
    exists_triangulated_qcohHo (k := k)
  have := CategoryTheory.Functor.IsUniversalArrowTo.isRightAdjoint hπ
  let L := (sheafPullback π).leftAdjoint
  let adj : L ⊣ sheafPullback π := Adjunction.ofIsRightAdjoint _
  let _ : L.CommShift ℤ := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := hexact π
  have hL : L.IsTriangulated := adj.isTriangulated_leftAdjoint
  have huniv : ∀ {M : qcohHo.obj (op U)} {N : qcohHo.obj (op B)}
      {η : M ⟶ (sheafPullback π).obj N}, (sheafPullback π).IsUniversalArrowTo η →
      (fieldBound B m' (L.obj M) ↔ fieldBound B m' N) := fun {_ _ _} hη =>
    let ⟨i⟩ := nonempty_iso_of_isUniversalArrowTo adj hη
    (fieldBound B m').prop_iff_of_iso i
  refine (huniv hη).1 ?_
  clear hη η N
  let _ : ∀ T : Prestack k, HasShift (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := hshift
  let _ : ∀ T : Prestack k, Preadditive (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := hpre
  have : ∀ T : Prestack k, HasZeroObject (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := hzero
  have : ∀ (T : Prestack k) (n : ℤ),
      (shiftFunctor (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) n).Additive := hadd
  let _ : ∀ T : Prestack k, Pretriangulated (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) := htri
  obtain ⟨φU, hdistU⟩ := hψ U
  obtain ⟨φB, hdistB⟩ := hψ B
  refine forall_of_strata q t φU hdistU (fun M => fieldBound B m' (L.obj M))
    (fun Z hZ => ?_) (fun T hT h₁ h₃ => fieldBound.ext₂ φB hdistB (L.map_distinguished T hT) h₁ h₃)
    (fun M h => hdetect M fun l R p hp hR d _ => h R p hp hR (fun x _ => Set.mem_univ x) d)
    hQ hZ₀ (fun Z hsub hZ hne => ?_) M hm hM
  · refine (fieldBound_iff_isZero φB).2 fun R p hp hR j _ => ?_
    have := isHomological_valueHomology hp φB (isStableCategory_qcoh B) hdistB
    exact (valueHomologyGroup hp).map_isZero ((shiftFunctor _ j).map_isZero (L.map_isZero hZ))
  · obtain ⟨V, hV, hne', hP⟩ := hstratum Z hsub hZ hne
    refine ⟨V, hV, hne', fun M hm hM => ?_⟩
    obtain ⟨N, η, hη⟩ := hπ M
    exact (huniv hη).2 (hP M hm hM N η hη)

/-- **A bound on pushes is reduced to quasi-finite strata.** -/
theorem fieldBound_push_of_quasiFinite_strata
    {Y : Scheme.{u}} (f : X₀.left ⟶ Y) [LocallyOfFiniteType f]
    {Z₀ : Set X₀.left} (hZ₀ : IsLocallyClosed Z₀) {r : ℕ}
    (hdim : ∀ y, topologicalKrullDim ↥(Z₀ ∩ f ⁻¹' {y}) ≤ r) {m m' : ℤ}
    (hstep : ∀ (V : Scheme.{u}) (i : V ⟶ X₀.left) (ψ : V ⟶ 𝔸(ULift.{u} (Fin r); Y)),
      IsAffine V → IsIntegral V → IsImmersion i → Set.range i ⊆ Z₀ → LocallyQuasiFinite ψ →
        ψ ≫ 𝔸(ULift.{u} (Fin r); Y) ↘ Y = i ≫ f →
          ∀ M : qcohHo.obj (op U), fieldBound U m M →
            ZeroAtFieldPoints q t (Set.range i)ᶜ M →
              ∀ (N : qcohHo.obj (op B)) (η : M ⟶ (sheafPullback π).obj N),
                (sheafPullback π).IsUniversalArrowTo η → fieldBound B m' N)
    {M : qcohHo.obj (op U)} (hm : fieldBound U m M) (hM : ZeroAtFieldPoints q t Z₀ᶜ M)
    {N : qcohHo.obj (op B)} (η : M ⟶ (sheafPullback π).obj N)
    (hη : (sheafPullback π).IsUniversalArrowTo η) : fieldBound B m' N :=
  fieldBound_push_of_strata q t π hπ hdetect
    (Q := fun M => fieldBound U m M ∧ ZeroAtFieldPoints q t Z₀ᶜ M)
    (fun _ _ h hM => ⟨fun R p hp hR n hn => h R p hp hR n (hM.1 R p hp hR n hn),
      fun R p hp hR hy d => h R p hp hR d (hM.2 R p hp hR hy d)⟩)
    isClosed_closure
    (fun Z hsub hZ hne => by
      by_cases hne₀ : (Z ∩ Z₀).Nonempty
      · obtain ⟨O, hO, hne', V, i, ψ, hV, hint, hi, hrange, hOZ, hψ, hw⟩ :=
          exists_quasiFinite_stratum f hZ₀ hdim hsub hZ hne₀
        exact ⟨O, hO, hne', fun M hM hZM => hstep V i ψ hV hint hi (hrange ▸ hOZ) hψ hw M hM.1
          (hrange ▸ hZM)⟩
      · refine ⟨Set.univ, isOpen_univ, hne.mono fun x hx => ⟨hx, trivial⟩,
          fun M hM hZM N η hη => ?_⟩
        -- such a crystal is zero at all field points
        refine fieldBound_push_of_strata q t π hπ hdetect (Q := fun _ => True)
          (fun _ _ _ _ => trivial) isClosed_empty
          (fun Z' hZ' _ hne' => absurd (hne'.mono hZ') Set.not_nonempty_empty) trivial
          (fun R p hp hR _ d => ?_) η hη
        rcases (cutOut_pointsLandingIn q hZ.isOpen_compl).mem_or_mem_of_isField t hp hR.1
          with hpZ | hpZ
        · exact hM.2 R p hp hR (pointsOver_mono q t (T := Zᶜᶜ)
            (fun x hx hx₀ => hne₀ ⟨x, Set.notMem_compl_iff.1 hx, hx₀⟩) hpZ) d
        · exact hZM R p hp hR (pointsOver_mono q t (T := Zᶜ)
            (Set.compl_subset_compl.2 Set.inter_subset_left) hpZ) d)
    ⟨hm, hM⟩ (fun R p hp hR hy => hM R p hp hR
      (pointsOver_mono q t (Set.compl_subset_compl.2 subset_closure) hy)) η hη

end Push

/-- **A bound on pushes from a scheme is reduced to quasi-finite strata.** -/
theorem fieldBound_push_scheme_of_quasiFinite_strata {B : Prestack k}
    (π : (schemeDeRham k).obj X₀ ⟶ B)
    (hπ : ∀ M : qcohHo.obj (op ((schemeDeRham k).obj X₀)), ∃ (N : qcohHo.obj (op B))
      (η : M ⟶ (sheafPullback π).obj N), (sheafPullback π).IsUniversalArrowTo η)
    {Y : Scheme.{u}} (f : X₀.left ⟶ Y) [LocallyOfFiniteType f]
    {Z₀ : Set X₀.left} (hZ₀ : IsLocallyClosed Z₀) {r : ℕ}
    (hdim : ∀ y, topologicalKrullDim ↥(Z₀ ∩ f ⁻¹' {y}) ≤ r) {m m' : ℤ}
    (hstep : ∀ (V : Scheme.{u}) (i : V ⟶ X₀.left) (ψ : V ⟶ 𝔸(ULift.{u} (Fin r); Y)),
      IsAffine V → IsIntegral V → IsImmersion i → Set.range i ⊆ Z₀ → LocallyQuasiFinite ψ →
        ψ ≫ 𝔸(ULift.{u} (Fin r); Y) ↘ Y = i ≫ f →
          ∀ M : qcohHo.obj (op ((schemeDeRham k).obj X₀)),
            fieldBound ((schemeDeRham k).obj X₀) m M →
            ZeroAtFieldPoints (U := (schemeDeRham k).obj X₀) (BasedFunctor.id _) (𝟙 _)
              (Set.range i)ᶜ M →
              ∀ (N : qcohHo.obj (op B)) (η : M ⟶ (sheafPullback π).obj N),
                (sheafPullback π).IsUniversalArrowTo η → fieldBound B m' N)
    {M : qcohHo.obj (op ((schemeDeRham k).obj X₀))}
    (hm : fieldBound ((schemeDeRham k).obj X₀) m M)
    (hM : ZeroAtFieldPoints (U := (schemeDeRham k).obj X₀) (BasedFunctor.id _) (𝟙 _) Z₀ᶜ M)
    {N : qcohHo.obj (op B)} (η : M ⟶ (sheafPullback π).obj N)
    (hη : (sheafPullback π).IsUniversalArrowTo η) : fieldBound B m' N :=
  fieldBound_push_of_quasiFinite_strata (BasedFunctor.id _) (𝟙 _) π hπ
    (fun M h => isZero_of_forall_fieldBound M h) f hZ₀ hdim hstep hm hM η hη

end LanglandsTheory

end
