import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact

/-!
# Bounds on the values of a sheaf at field points

A quasi-coherent sheaf on a prestack is bounded above by `m` at field points if at every dg point
over an algebra that is a field in degree zero alone its value has no homology in degrees above
`m`; in cohomological degrees the values are in degrees `≥ -m`.  The bound passes to pullbacks
along any map, moves with shifts and passes to middle terms of triangles.  It is the form of a
lower bound on crystals that is local for stratifications and is kept by base change.

## Main definitions and results

* `LanglandsTheory.fieldBound`: the bound;
* `LanglandsTheory.fieldBound_sheafPullback`, `LanglandsTheory.fieldBound_shift_iff`,
  `LanglandsTheory.fieldBound.ext₂`: the closure properties.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
open InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- A semifree algebra is a *field in degree zero*: its homology is a field in degree zero and
vanishes in the other degrees. -/
def IsFieldAlgebra (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : Prop :=
  IsField R.1.zeroHomology ∧ ∀ n : ℤ, n ≠ 0 → Subsingleton (R.1.homologyModule n)

/-- The sheaves whose values at all dg points over fields have no homology above degree `m`. -/
def fieldBound (Z : Prestack k) (m : ℤ) : ObjectProperty (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) := fun M =>
  ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌),
    (dgPoints.algebra Z).app _ p = algebraVertex R → IsFieldAlgebra R →
      ∀ n, m < n → ∀ a, ((valueTuple Z M.as.as p).obj a).toDGModule.HomologyVanishes n

/-- The bound, on the module of the value. -/
theorem fieldBound_iff {m : ℤ} {M : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})} :
    fieldBound Z m M ↔
      ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
        (hp : (dgPoints.algebra Z).app _ p = algebraVertex R), IsFieldAlgebra R →
          ∀ n, m < n →
            (moduleOf R ((pointValue hp).app _ M.as.as)).toDGModule.HomologyVanishes n := by
  suffices key : ∀ (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
      (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
      (hp : (dgPoints.algebra Z).app _ p = algebraVertex R) (n : ℤ),
      (∀ a, ((valueTuple Z F p).obj a).toDGModule.HomologyVanishes n) ↔
        (moduleOf R ((pointValue hp).app _ F)).toDGModule.HomologyVanishes n from
    forall₄_congr fun R p hp _ => forall₂_congr fun n _ => key M.as.as R p hp n
  intro F R p hp n
  rw [valueTuple_eq_pointValue hp F]
  exact ⟨fun h => h 0, fun h _ => h⟩

instance (m : ℤ) : (fieldBound Z m).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := fieldBound_iff.2 fun R p hp hR n hn => by
    let e' := (SSet.hoFunctor.map (pointValue hp)).toFunctor.mapIso e
    exact homologyVanishes_moduleOf_of_iso e' (fieldBound_iff.1 h R p hp hR n hn)

/-- The bound grows. -/
theorem fieldBound_monotone : Monotone (fieldBound Z) := fun _ _ hm _ h R p hp hR n hn =>
  h R p hp hR n (hm.trans_lt hn)

/-- The value of a pullback at a dg point vanishes where that at its image does. -/
theorem forall_homologyVanishes_pullback (f : Y ⟶ Z) (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (p : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (h : ∀ a, ((valueTuple Z F ((dgPointsMap f).app _ p)).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple Y ((underlyingPullback f).app _ F) p).obj a).toDGModule.HomologyVanishes n :=
  (valueTuple_pullback f F p).symm ▸ h

/-- The bound on a vertex. -/
theorem fieldBound_hoObj_iff {m : ℤ} (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    fieldBound Z m (SSet.hoObj F) ↔
      ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌),
        (dgPoints.algebra Z).app _ p = algebraVertex R → IsFieldAlgebra R →
          ∀ n, m < n → ∀ a, ((valueTuple Z F p).obj a).toDGModule.HomologyVanishes n :=
  Iff.rfl

/-- Pullback keeps the bound, on vertices. -/
theorem fieldBound_underlyingPullback (f : Y ⟶ Z) {m : ℤ} {F : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h : fieldBound Z m (SSet.hoObj F)) :
    fieldBound Y m (SSet.hoObj ((underlyingPullback f).app _ F)) :=
  (fieldBound_hoObj_iff ((underlyingPullback f).app _ F)).2 fun R p hp hR n hn =>
    forall_homologyVanishes_pullback f F p n ((fieldBound_hoObj_iff F).1 h R
      ((dgPointsMap f).app _ p) ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (dgPointsMap_algebra f) (op ⦋0⦌)) p).trans hp) hR n hn)

/-- Pullback keeps the bound. -/
theorem fieldBound_sheafPullback (f : Y ⟶ Z) {m : ℤ} {M : qcohHo.obj (op Z)}
    (h : fieldBound Z m M) : fieldBound Y m ((sheafPullback f).obj M) := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  exact fieldBound_underlyingPullback f h

section Triangulated

variable [HasShift (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh Z : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)))

include φ

/-- The bound in terms of the homology of the shifts at field points. -/
theorem fieldBound_iff_isZero {m : ℤ} {M : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})} :
    fieldBound Z m M ↔
      ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
        (hp : (dgPoints.algebra Z).app _ p = algebraVertex R), IsFieldAlgebra R →
          ∀ j : ℤ, j < -m → IsZero ((valueHomologyGroup hp).obj (M⟦j⟧)) := by
  refine fieldBound_iff.trans (forall₄_congr fun R p hp hR => ⟨fun h j hj => ?_, fun h n hn => ?_⟩)
  · exact (isZero_valueHomology_shift_iff hp φ (isStableCategory_qcoh Z) M j).2 (h (-j) (by omega))
  · have := (isZero_valueHomology_shift_iff hp φ (isStableCategory_qcoh Z) M (-n)).1
      (h (-n) (by omega))
    rwa [neg_neg] at this

/-- Shifts move the bound. -/
theorem fieldBound_shift_iff {m : ℤ} {M : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})} (j : ℤ) :
    fieldBound Z (m + j) (M⟦j⟧) ↔ fieldBound Z m M := by
  refine (fieldBound_iff_isZero φ).trans (Iff.trans (forall₄_congr fun R p hp hR =>
    ⟨fun h i hi => ?_, fun h i hi => ?_⟩) (fieldBound_iff_isZero φ).symm)
  · exact (h (i - j) (by omega)).of_iso ((valueHomologyGroup hp).mapIso
      ((shiftFunctorAdd' _ j (i - j) i (by omega)).app M))
  · exact (h (j + i) (by omega)).of_iso ((valueHomologyGroup hp).mapIso
      ((shiftFunctorAdd' _ j i (j + i) rfl).app M).symm)

variable [HasZeroObject (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))] [Preadditive (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive] [Pretriangulated (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})),
    T ∈ distTriang (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ↔ IsCofiberTriangle φ T)

include hdist

/-- **The bound passes to middle terms of triangles.** -/
theorem fieldBound.ext₂ {T : Triangle (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))} (hT : T ∈ distTriang _) {m : ℤ}
    (h₁ : fieldBound Z m T.obj₁) (h₃ : fieldBound Z m T.obj₃) : fieldBound Z m T.obj₂ := by
  refine (fieldBound_iff_isZero φ).2 fun R p hp hR j hj => ?_
  have h₁ := (fieldBound_iff_isZero φ).1 h₁
  have h₃ := (fieldBound_iff_isZero φ).1 h₃
  have := isHomological_valueHomology hp φ (isStableCategory_qcoh Z) hdist
  let F := valueHomologyGroup hp
  exact ((F.map_distinguished_exact _ (T.shift_distinguished hT j))).isZero_of_both_zeros
    ((h₁ R p hp hR j hj).eq_of_src _ _) ((h₃ R p hp hR j hj).eq_of_tgt _ _)

/-- The bound passes to third terms of triangles. -/
theorem fieldBound.ext₃ {T : Triangle (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))} (hT : T ∈ distTriang _) {m : ℤ}
    (h₁ : fieldBound Z m T.obj₁) (h₂ : fieldBound Z (m + 1) T.obj₂) :
    fieldBound Z (m + 1) T.obj₃ :=
  fieldBound.ext₂ φ hdist (rot_of_distTriang _ hT) h₂ ((fieldBound_shift_iff φ 1).2 h₁)

/-- The bound passes to first terms of triangles. -/
theorem fieldBound.ext₁ {T : Triangle (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))} (hT : T ∈ distTriang _) {m : ℤ}
    (h₂ : fieldBound Z m T.obj₂) (h₃ : fieldBound Z (m + 1) T.obj₃) : fieldBound Z m T.obj₁ := by
  have h : fieldBound Z (m + 1 + -1) (T.obj₃⟦(-1 : ℤ)⟧) := (fieldBound_shift_iff φ (-1)).2 h₃
  rw [add_neg_cancel_right] at h
  exact fieldBound.ext₂ φ hdist (inv_rot_of_distTriang _ hT) h h₂

end Triangulated

end LanglandsTheory

end
