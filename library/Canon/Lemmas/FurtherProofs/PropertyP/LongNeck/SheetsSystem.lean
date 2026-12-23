/-
Terms on a neck whose slices are copies of a three-manifold.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckSystemUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SheetsCylinder

/-!
# Necks over copies of a three-manifold

Let the slices of a neck be copies of a three-manifold `N`, each with the frame of `N` or the
opposite frame.  A term on `N` with finitely many critical points gives such a term for the opposite
frame.

## Main results

* `FurtherProofs.PropertyP.isFrameEmbedding_sheetsFrame`: a copy is a part of all copies.
* `FurtherProofs.PropertyP.SliceTerm.IsNeckSystem.exists_sign`: the term for the frame with a sign.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι N E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {ε : ι → ℤˣ}

/-- A copy, with its sign, is a part of all copies. -/
theorem isFrameEmbedding_sheetsFrame {G : Type} [Group G] [MulAction G N] (a : ι) :
    IsFrameEmbedding J J G (fun i y => ((ε a : ℤ) : ℝ) • f i y) (sheetsFrame ε f)
      (Sheets.mk a) where
  isLocalDiffeomorph y := IsLocalDiffeomorphAt.of_comp_left (q := Sheets.proj)
    (Sheets.isOpenEmbedding_mk a).continuous.continuousAt (Sheets.isLocalDiffeomorph_proj _)
    ((Diffeomorph.refl J N ∞).isLocalDiffeomorph y)
  injective := (Sheets.isOpenEmbedding_mk a).injective
  map_smul _ _ := rfl
  mfderiv_eq i y := by
    have h1 : IsLocalDiffeomorph J J ∞ (Sheets.proj : Sheets ι N → N) :=
      Sheets.isLocalDiffeomorph_proj
    refine ((h1 _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine (mfderiv_comp_apply y ((h1 _).mdifferentiableAt (by simp))
      ((Sheets.contMDiff_mk (n := ∞) a y).mdifferentiableAt (by simp)) _).symm.trans ?_
    refine Eq.trans ?_ (mfderiv_proj_sheetsFrame i (Sheets.mk a y)).symm
    exact DFunLike.congr_fun (mfderiv_id (I := J) (x := y)) _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [J.Boundaryless] [CompactSpace N] [T2Space N] [MulAction (Fin 2 → ℤˣ) N]
  {hf : IsLocalFrameOn J E ∞ f univ} {ht : IsTwist f pairTwist} {S : SliceTerm hf pairTwist}
  {V : Set N} {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ}

omit [J.Boundaryless] in
/-- The term for the frame with a sign. -/
theorem SliceTerm.IsNeckSystem.exists_sign (h : S.IsNeckSystem V x m) (hS : S.IsLoopSum ht V)
    (s : ℤˣ) (he : IsLocalFrameOn J E ∞ (fun i y => ((s : ℤ) : ℝ) • f i y) univ)
    (ht' : IsTwist (fun i y => ((s : ℤ) : ℝ) • f i y) pairTwist) :
    ∃ S' : SliceTerm he pairTwist, S'.IsLoopSum ht' V ∧
      S'.IsNeckSystem V (fun k i y => ((s : ℤ) : ℝ) • x k i y) (fun k => ((s : ℤ) : ℝ) * m k) ∧
      (∀ A, S'.toFun A = S.toFun fun i y => ((s : ℤ) : ℝ) • A i y) ∧
      ∀ A a, S'.deriv A a =
        S.deriv (fun i y => ((s : ℤ) : ℝ) • A i y) fun i y => ((s : ℤ) : ℝ) • a i y := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h1 : ∀ (e : Fin 3 → (y : N) → TangentSpace J y) (he : IsLocalFrameOn J E ∞ e univ)
        (ht' : IsTwist e pairTwist), f = e → ∃ S' : SliceTerm he pairTwist, S'.IsLoopSum ht' V ∧
        S'.IsNeckSystem V x m ∧ (∀ A, S'.toFun A = S.toFun A) ∧
          ∀ A a, S'.deriv A a = S.deriv A a := by
      rintro _ he ht' rfl
      exact ⟨S, hS, h, fun _ => rfl, fun _ _ => rfl⟩
    simpa using h1 _ he ht' (by simp)
  · have h1 : ∀ (e : Fin 3 → (y : N) → TangentSpace J y) (he : IsLocalFrameOn J E ∞ e univ)
        (ht' : IsTwist e pairTwist), (fun i y => -f i y) = e →
        ∃ S' : SliceTerm he pairTwist, S'.IsLoopSum ht' V ∧
        S'.IsNeckSystem V (fun k i y => -x k i y) (fun k => -m k) ∧
        (∀ A, S'.toFun A = S.toFun fun i y => -A i y) ∧
          ∀ A a, S'.deriv A a = S.deriv (fun i y => -A i y) fun i y => -a i y := by
      rintro _ he ht' rfl
      exact ⟨S.reverse he, hS.reverse he, h.neg fun A => S.reverse_toFun_neg A, fun _ => rfl,
        fun _ _ => rfl⟩
    simpa using h1 _ he ht' (by simp)

end FurtherProofs.PropertyP
