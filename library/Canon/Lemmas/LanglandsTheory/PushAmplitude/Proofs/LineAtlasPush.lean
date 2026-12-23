import Canon.Lemmas.DerivedGeometry.IndProper.LineAtlas
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Origin
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Step
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineClasses

/-!
# The bound along an atlas shaped like a line over a field

Over a point with values in a field let a prestack have an atlas shaped like a projective line,
let a sheaf be bounded by `m` at field points and vanish at the origin of the second chart, and let
the restriction to the first chart be the cone of an endomorphism of the universal object of its
values there.  Then the push to the point is bounded by `m + 2`: one step along a line.

## Main result

* `LanglandsTheory.fieldBound_push_of_lineAtlas`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
open SSet InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
open CategoryTheory.Triangulated

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

section Classes

variable {Z : Prestack k} [iS : HasShift (qcohHo.obj (op Z)) ℤ]
  [iP : Preadditive (qcohHo.obj (op Z))] [iZ : HasZeroObject (qcohHo.obj (op Z))]
  [iA : ∀ n : ℤ, (shiftFunctor (qcohHo.obj (op Z)) n).Additive]
  [iT : Pretriangulated (qcohHo.obj (op Z))]
  (hψ : letI : HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ :=
      iS
    ∃ ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op Z)),
        K ∈ (distTriang (qcohHo.obj (op Z))) ↔ IsCofiberTriangle ψ K)
  {A : {R : CommDGAlgCat.{u} k // IsSemifree R}} {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  (ha : (dgPoints.algebra Z).app _ a = algebraVertex A) (hai : InfinityCat.IsStronglyInitial a)
  (hA : ∀ q : ℤ, q ≠ 0 → Subsingleton (A.1.homologyModule q))
  {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U)

include hψ hai hA hU in
/-- No classes off degree zero. -/
theorem qcohHo_hom_shift_self_eq_zero (n : ℤ) (hn : n ≠ 0) (f : U ⟶ U⟦n⟧) : f = 0 := by
  let _ : HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := iS
  let _ : Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    iP
  obtain ⟨φ, -⟩ := hψ
  exact hom_shift_self_eq_zero ha hai φ hU hA n hn f

include hψ hai hA hU in
/-- The classes of a sheaf bounded at field points. -/
theorem qcohHo_hom_shift_eq_zero [IsNoetherianRing A.1.zeroHomology] {m : ℤ}
    {M : qcohHo.obj (op Z)} (hM : fieldBound Z m M) (i : ℤ) (hi : i < -m) (f : U ⟶ M⟦i⟧) :
    f = 0 := by
  let _ : HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := iS
  let _ : Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    iP
  obtain ⟨φ, -⟩ := hψ
  exact hom_shift_eq_zero_of_fieldBound ha hai φ hU hA hM i hi f

include hψ in
/-- Shifts move the bound. -/
theorem fieldBound_qcohHo_shift {m : ℤ} {M : qcohHo.obj (op Z)} (hM : fieldBound Z m M) (j : ℤ) :
    fieldBound Z (m + j) ((shiftFunctor (qcohHo.obj (op Z)) j).obj M) := by
  let _ : HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := iS
  obtain ⟨φ, -⟩ := hψ
  exact (fieldBound_shift_iff φ j).2 hM

include hψ in
/-- The bound passes to third terms of triangles. -/
theorem fieldBound_qcohHo_obj₃ {T : Triangle (qcohHo.obj (op Z))} (hT : T ∈ distTriang _) {m : ℤ}
    (h₁ : fieldBound Z m T.obj₁) (h₂ : fieldBound Z (m + 1) T.obj₂) :
    fieldBound Z (m + 1) T.obj₃ := by
  let _ : HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ := iS
  let _ : Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    iP
  have : HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    iZ
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive :=
    iA
  let _ : Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1})) := iT
  obtain ⟨φ, hφ⟩ := hψ
  exact fieldBound.ext₃ φ hφ hT h₁ h₂

end Classes

/-- A pulled back endomorphism killed by a pullback stays killed on an equal sheaf. -/
theorem map_pullEnd_eq_zero {S T W : Prestack k} [Preadditive (qcohHo.obj (op W))] {g : W ⟶ S}
    {f : S ⟶ T} {M : qcohHo.obj (op T)} {N : qcohHo.obj (op S)}
    (h : (sheafPullback f).obj M = N) {x : End M}
    (hx : (sheafPullback g).map (pullEnd f rfl x) = 0) :
    (sheafPullback g).map (pullEnd f h x) = 0 := by
  subst h
  exact hx

variable
  [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]

/-- **The bound along an atlas shaped like a line over a field.** -/
theorem fieldBound_push_of_lineAtlas
    (hψ : ∀ T : Prestack k,
      letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
      ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op T)),
          K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
    {Y : Prestack k} {p : Y ⟶ point k} (L : LineAtlas p)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {S : Prestack k} (s : S ⟶ point k) {y : (dgPoints (pathReplacement s) : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra (pathReplacement s)).app _ y = algebraVertex R)
    (hyi : InfinityCat.IsStronglyInitial y) {U : qcohHo.obj (op (point k))}
    (hO : ∀ {T : Prestack k} (f : T ⟶ point k) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      {p : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hp : (dgPoints.algebra T).app _ p = algebraVertex R),
      HasUnitValue hp ((sheafPullback f).obj U))
    {A : qcohHo.obj (op (pathReplacement s))}
    (hA : (sheafPullback (pathReplacement.proj s)).obj U = A)
    {t₀ : End ((sheafPullback L.r₀).obj U)} {t₁ : End ((sheafPullback L.r₁).obj U)}
    (h01 : (pullEnd L.α (sheafPullback_obj_eq L.hα U) t₀ : _ ⟶ _) ≫
      pullEnd L.β (sheafPullback_obj_eq L.hβ U) t₁ = 𝟙 _)
    (hq₀ : IsLeftAdjointableAt L.q₀ (fibreProduct.fst L.p₀ s))
    (hq₁ : IsLeftAdjointableAt L.q₁ (fibreProduct.fst L.p₁ s)) (hv : L.Values t₀ t₁ s)
    {A₀ : {R : CommDGAlgCat.{u} k // IsSemifree R}} [IsNoetherianRing A₀.1.zeroHomology]
    (hA₀ : ∀ q : ℤ, q ≠ 0 → Subsingleton (A₀.1.homologyModule q))
    {z₀ : (dgPoints (fibreProduct L.r₀ s) : SSet.{u + 1}) _⦋0⦌}
    (hz₀ : (dgPoints.algebra _).app _ z₀ = algebraVertex A₀)
    (hz₀i : InfinityCat.IsStronglyInitial z₀)
    {A₁ : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hA₁ : ∀ q : ℤ, q ≠ 0 → Subsingleton (A₁.1.homologyModule q))
    {z₁ : (dgPoints (fibreProduct L.r₁ s) : SSet.{u + 1}) _⦋0⦌}
    (hz₁ : (dgPoints.algebra _).app _ z₁ = algebraVertex A₁)
    (hz₁i : InfinityCat.IsStronglyInitial z₁)
    (o : pathReplacement s ⟶ fibreProduct L.r₁ s)
    (ho : o ≫ fibreProduct.toPathReplacement L.r₁ s = 𝟙 _)
    (ho₁ : (sheafPullback o).map (pullEnd (fibreProduct.fst L.r₁ s) rfl t₁) = 0)
    {m : ℤ} {M : qcohHo.obj (op (fibreProduct p s))} (hM : fieldBound _ m M)
    (hzero : IsZero ((sheafPullback o).obj ((sheafPullback (fibreProduct.mapLeft L.q₁ L.hq₁)).obj
      ((sheafPullback (fibreProduct.mapLeft L.j L.hj)).obj M))))
    (htri : ∀ (L₀ : qcohHo.obj (op (fibreProduct L.r₀ s)) ⥤
        qcohHo.obj (op (fibreProduct L.p₀ s)))
      (_ : L₀ ⊣ sheafPullback (fibreProduct.mapLeft L.q₀ L.hq₀)) (X),
      ∃ (f : L₀.obj ((sheafPullback (fibreProduct.mapLeft L.q₀ L.hq₀)).obj X) ⟶
          L₀.obj ((sheafPullback (fibreProduct.mapLeft L.q₀ L.hq₀)).obj X))
        (g : L₀.obj ((sheafPullback (fibreProduct.mapLeft L.q₀ L.hq₀)).obj X) ⟶ X)
        (δ : X ⟶ (L₀.obj ((sheafPullback (fibreProduct.mapLeft L.q₀ L.hq₀)).obj X))⟦(1 : ℤ)⟧),
        Triangle.mk f g δ ∈ distTriang _)
    (hnil : ∀ (L₁ : qcohHo.obj (op (fibreProduct L.r₁ s)) ⥤
        qcohHo.obj (op (fibreProduct L.p₁ s)))
      (_ : L₁ ⊣ sheafPullback (fibreProduct.mapLeft L.q₁ L.hq₁)) (n : ℤ)
      (x : (sheafPullback (fibreProduct.toPathReplacement p s) ⋙
          sheafPullback (fibreProduct.mapLeft L.j L.hj) ⋙
          sheafPullback (fibreProduct.mapLeft L.q₁ L.hq₁)).obj A ⟶
        (shiftFunctor _ n).obj ((L₁ ⋙ sheafPullback (fibreProduct.mapLeft L.q₁ L.hq₁)).obj
          ((sheafPullback (fibreProduct.toPathReplacement p s) ⋙
            sheafPullback (fibreProduct.mapLeft L.j L.hj) ⋙
            sheafPullback (fibreProduct.mapLeft L.q₁ L.hq₁)).obj A))),
      ∃ j, (fun y => y ≫ (shiftFunctor _ n).map
          ((L₁ ⋙ sheafPullback (fibreProduct.mapLeft L.q₁ L.hq₁)).map
            (pullEnd (fibreProduct.fst L.r₁ s) (L.obj_eq₁ hA) t₁)) -
          (pullEnd (fibreProduct.fst L.r₁ s) (L.obj_eq₁ hA) t₁ : _ ⟶ _) ≫ y)^[j] x = 0)
    {N : qcohHo.obj (op (pathReplacement s))}
    {η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement p s)).obj N}
    (hη : (sheafPullback (fibreProduct.toPathReplacement p s)).IsUniversalArrowTo η) :
    fieldBound (pathReplacement s) (m + 2) N := by
  have := hv.small₀
  have := hv.small₁
  have := hv.small₀₁
  obtain ⟨P, hL⟩ := L.exists_isLineAt h01 hA hv
  have := hL.localizes₀.isIso
  obtain ⟨hF, G, G', η₀, hG⟩ := L.exists_generators hA hq₀ hq₁ hv hL
  have : (sheafPullback (fibreProduct.mapLeft (g := s) L.q₀ L.hq₀)).IsRightAdjoint :=
    CategoryTheory.Functor.IsUniversalArrowTo.isRightAdjoint fun X =>
    exists_universalArrow_of_hom_eq L.hq₀ hq₀ X
  have : (sheafPullback (fibreProduct.mapLeft (g := s) L.q₁ L.hq₁)).IsRightAdjoint :=
    CategoryTheory.Functor.IsUniversalArrowTo.isRightAdjoint fun X =>
    exists_universalArrow_of_hom_eq L.hq₁ hq₁ X
  let adj₀ := Adjunction.ofIsRightAdjoint (sheafPullback (fibreProduct.mapLeft (g := s) L.q₀ L.hq₀))
  let adj₁ := Adjunction.ofIsRightAdjoint (sheafPullback (fibreProduct.mapLeft (g := s) L.q₁ L.hq₁))
  let adj := Adjunction.ofIsRightAdjoint
    (sheafPullback (fibreProduct.toPathReplacement p s))
  let := adj₀.leftAdjointCommShift ℤ
  have := adj₀.commShift_of_rightAdjoint ℤ
  have := adj₀.isTriangulated_leftAdjoint
  let := adj₁.leftAdjointCommShift ℤ
  have := adj₁.commShift_of_rightAdjoint ℤ
  have := adj₁.isTriangulated_leftAdjoint
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have hU₀ : HasUnitValue hz₀ (((sheafPullback (fibreProduct.toPathReplacement p s)) ⋙
      (sheafPullback (fibreProduct.mapLeft (g := s) L.i L.hi)) ⋙
      (sheafPullback (fibreProduct.mapLeft (g := s) L.q₀ L.hq₀))).obj A) :=
    (congrArg (HasUnitValue hz₀) ((sheafPullback_obj_eq rfl U).trans rfl |>.symm.trans
      (L.obj_eq₀ hA))).mp (hO (fibreProduct.fst L.r₀ s ≫ L.r₀) hz₀)
  have hU₁ : HasUnitValue hz₁ (((sheafPullback (fibreProduct.toPathReplacement p s)) ⋙
      (sheafPullback (fibreProduct.mapLeft (g := s) L.j L.hj)) ⋙
      (sheafPullback (fibreProduct.mapLeft (g := s) L.q₁ L.hq₁))).obj A) :=
    (congrArg (HasUnitValue hz₁) ((sheafPullback_obj_eq rfl U).trans rfl |>.symm.trans
      (L.obj_eq₁ hA))).mp (hO (fibreProduct.fst L.r₁ s ≫ L.r₁) hz₁)
  have hUy : HasUnitValue hy A := hA ▸ hO (pathReplacement.proj s) hy
  have := hR.1.nontrivial
  have : Nontrivial (End A) := nontrivial_end_of_hasUnitValue hy hyi hUy
  have hU : ∀ n : ℤ, n ≠ 0 → ∀ f : A ⟶ A⟦n⟧, f = 0 := fun n hn f =>
    qcohHo_hom_shift_self_eq_zero (hψ _) hy hyi hR.2 hUy n hn f
  have hA0 : fieldBound (pathReplacement s) 0 A :=
    hA ▸ fieldBound_zero_of_hasUnitValue fun _ _ hp => hO (pathReplacement.proj s) hp
  let B : ObjectProperty (qcohHo.obj (op (pathReplacement s))) :=
    fieldBound (pathReplacement s) (m + 1)
  have : B.IsClosedUnderIsomorphisms :=
    inferInstanceAs (fieldBound (pathReplacement s) (m + 1)).IsClosedUnderIsomorphisms
  have hcl : ∀ J : Type u, B.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    isClosedUnderColimitsOfShape_fieldBound (Z := pathReplacement s) (m + 1) J
  have hB : ∀ n : ℤ, n ≤ m → B (A⟦n + 1⟧) := fun n hn => by
    have h := fieldBound_qcohHo_shift (hψ _) hA0 (n + 1)
    exact fieldBound_monotone (by omega : 0 + (n + 1) ≤ m + 1) _ h
  have hX : LineStep.localAtInfinity
      (sheafPullback (fibreProduct.mapLeft (g := s) L.j L.hj))
      (sheafPullback (fibreProduct.mapLeft (g := s) L.q₁ L.hq₁))
      (pullEnd (fibreProduct.fst L.r₁ s) (L.obj_eq₁ hA) t₁) M := by
    refine LineStep.actsInvertibly_of_isZero_map (σ := sheafPullback o) 
      (G := (sheafPullback (fibreProduct.toPathReplacement p s)) ⋙
        (sheafPullback (fibreProduct.mapLeft (g := s) L.j L.hj)) ⋙
        (sheafPullback (fibreProduct.mapLeft (g := s) L.q₁ L.hq₁)))
      hL.poly₁ (hv.isCompactDetecting L hA (P := P)).compact₁
      (fun X h => isZero_of_forall_hom_shift_eq_zero (hψ _) hz₁ hz₁i hU₁ h)
      (fun n hn x => qcohHo_hom_shift_self_eq_zero (hψ _) hz₁ hz₁i hA₁ hU₁ n hn x) hU
      (factorsFiniteSums_of_hasUnitValue hy hyi hUy) (eqToIso ?_) ?_ hzero
    · rw [L.comp_eq₁ s, ← sheafPullback_comp, ho, sheafPullback_id]
    · exact map_pullEnd_eq_zero (L.obj_eq₁ hA) ho₁
  obtain ⟨f, g, δ, hf⟩ := htri _ adj₀
    ((sheafPullback (fibreProduct.mapLeft (g := s) L.i L.hi)).obj M)
  obtain ⟨T, hT, h₁, h₂, ⟨e⟩⟩ := LineStep.exists_leftAdjoint_triangle hL hG
    (hv.isCompactDetecting L hA) adj₀ adj₁ adj
    (fun a => comp_comm_of_hasUnitValue hz₀ hz₀i hU₀ _ _)
    (fun a => comp_comm_of_hasUnitValue hz₁ hz₁i hU₁ _ _) hU
    (isIso_of_ne_zero_of_hasUnitValue hy hyi hR.1 hUy)
    (fun X h => isZero_of_forall_hom_shift_eq_zero (hψ _) hz₀ hz₀i hU₀ h)
    (hnil _ adj₁) B hB hX
    (fun i hi x => qcohHo_hom_shift_eq_zero (hψ _) hz₀ hz₀i hA₀ hU₀
      (fieldBound_sheafPullback _ (fieldBound_sheafPullback _ hM)) i hi x) hf
  obtain ⟨i⟩ := nonempty_iso_of_universalArrows (adj.isUniversalArrowTo_unit M) hη
  have h₂' := fieldBound_monotone (le_add_of_nonneg_right zero_le_one) _ h₂
  have h₃ := fieldBound_qcohHo_obj₃ (hψ _) hT h₁ h₂'
  rw [show m + 1 + 1 = m + 2 by ring] at h₃
  exact ObjectProperty.prop_of_iso (fieldBound (pathReplacement s) (m + 2)) (e ≪≫ i) h₃

end LanglandsTheory

end
