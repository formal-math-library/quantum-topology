import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.TStructureDegrees
import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.UnitObjects
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# t-structures from the homotopy category

Let `C` be a stable ∞-category whose homotopy category carries a triangulated structure, with the
shift identified with suspension and the distinguished triangles those of cofibre sequences.
Suspensions and shifts of objects are read off from the shift functor, and a t-structure on the
homotopy category gives one on `C`, whose coconnective part is the right orthogonal of its
connective part.

## Main results

* `InfinityCat.nonempty_shift_iso_of_isSuspension`, `InfinityCat.isShift_iff`.
* `InfinityCat.isTStructure_of_homotopy`, `InfinityCat.rightOrthogonal_le_eq`,
  `InfinityCat.connectiveFrom_neg_le_eq`, `InfinityCat.coconnectiveUpTo_neg_ge_eq`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet Simplicial Opposite
  CategoryTheory.Pretriangulated InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- A square with zero objects in two opposite corners that is a pushout exhibits its last corner
as a suspension of its first. -/
theorem isSuspension_of_square (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀₁ : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (h₁₀ : IsZeroVertex C (z.app _ (unitSquareVertex 1 0)))
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsSuspension C (z.app _ (unitSquareVertex 0 0)) (z.app _ (unitSquareVertex 1 1)) := by
  refine ⟨diagramVertex z, ?_, ?_, ?_⟩
  · rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred]
    unfold IsCoexactTriangle squareCorner
    rw [homOfVertex_diagramVertex_eq]
    exact ⟨⟨h₀₁, h⟩, h₁₀⟩
  · rw [squareCorner, homOfVertex_diagramVertex_eq]
  · rw [squareCorner, homOfVertex_diagramVertex_eq]

/-- Every object of a stable ∞-category has a suspension. -/
theorem exists_isSuspension (hC : IsStableCategory C) (x : C _⦋0⦌) :
    ∃ y, IsSuspension C x y := by
  have := hC.quasicategory
  obtain ⟨o, ho⟩ := hC.exists_zero
  obtain ⟨g⟩ := ((isStronglyFinal_iff_isHomTerminal o).2 ho.2).nonempty_edge x
  obtain ⟨z, hg, h₀₁, h⟩ := exists_nullPushout hC g
  have hx : z.app _ (unitSquareVertex 0 0) = x :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (C.δ 1) hg).trans g.src_eq)
  have ho' : z.app _ (unitSquareVertex 1 0) = o :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (C.δ 0) hg).trans g.tgt_eq)
  exact ⟨_, hx ▸ isSuspension_of_square z h₀₁ (ho'.symm ▸ ho) h⟩

/-- Every object of a stable ∞-category is a suspension. -/
theorem exists_isSuspension_to (hC : IsStableCategory C) (y : C _⦋0⦌) :
    ∃ x, IsSuspension C x y := by
  have := hC.quasicategory
  obtain ⟨o, ho⟩ := hC.exists_zero
  obtain ⟨e⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge y
  obtain ⟨x'', y'', f'', g, g'', h, τ₁, τ₂, hy, hpb⟩ := hC.exists_fiber e
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨hx, hv, hiff⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  have hy' : z.app _ (unitSquareVertex 1 1) = y :=
    ((unitSquareEdge 0 0 1 1).map z).tgt_eq.symm.trans ((congrArg (C.δ 0)
      (((unitSquareTriangle 0 1).map z).d₁.symm.trans
        ((congrArg (C.δ 1) h₁).trans τ₁.d₁))).trans h.tgt_eq)
  exact ⟨_, hy' ▸ isSuspension_of_square z (hv.symm ▸ hy) (hx.symm ▸ ho)
    (hiff.2 ((hC.pullback_iff_pushout τ₁ τ₂ hy).1 hpb))⟩

variable [HasShift (hoFunctor.obj C) ℤ]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))

include φ

/-- A suspension is the shift by one in the homotopy category. -/
theorem nonempty_shift_iso_of_isSuspension {x y : C _⦋0⦌} (h : IsSuspension C x y) :
    Nonempty ((hoObj x)⟦(1 : ℤ)⟧ ≅ hoObj y) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨(shiftFunctor _ (1 : ℤ)).mapIso
      (eqToIso (congrArg hoObj (evalAt_app_eq_homOfVertex_app F (unitSquareVertex 0 0)).symm)) ≪≫
    φ.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨F, hF⟩) ≪≫
    eqToIso (congrArg hoObj (evalAt_app_eq_homOfVertex_app F (unitSquareVertex 1 1)))⟩

variable (hC : IsStableCategory C)

include hC

/-- Iterated suspensions are the iterated shifts of the homotopy category. -/
theorem isIteratedSuspension_iff (m : ℕ) (x y : C _⦋0⦌) :
    IsIteratedSuspension C m x y ↔ Nonempty ((hoObj x)⟦(m : ℤ)⟧ ≅ hoObj y) := by
  induction m generalizing x with
  | zero =>
    exact ⟨fun ⟨e⟩ => ⟨(shiftFunctorZero _ ℤ).app _ ≪≫ e⟩,
      fun ⟨e⟩ => ⟨((shiftFunctorZero _ ℤ).app (hoObj x)).symm ≪≫ e⟩⟩
  | succ m ih =>
    let a (w : C _⦋0⦌) := (shiftFunctorAdd' (hoFunctor.obj C) (1 : ℤ) (m : ℤ) ((m + 1 : ℕ) : ℤ)
      (by push_cast; ring)).app (hoObj w)
    refine ⟨fun ⟨z, hz, hzy⟩ => ?_, fun ⟨e⟩ => ?_⟩
    · obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hz
      obtain ⟨e'⟩ := (ih z).1 hzy
      exact ⟨a x ≪≫ (shiftFunctor _ (m : ℤ)).mapIso e ≪≫ e'⟩
    · obtain ⟨z, hz⟩ := exists_isSuspension hC x
      obtain ⟨e'⟩ := nonempty_shift_iso_of_isSuspension φ hz
      exact ⟨z, hz, (ih z).2 ⟨(shiftFunctor _ (m : ℤ)).mapIso e'.symm ≪≫ (a x).symm ≪≫ e⟩⟩

/-- Shifts of objects are the shifts of the homotopy category. -/
theorem isShift_iff (n : ℤ) (x y : C _⦋0⦌) :
    IsShift C n x y ↔ Nonempty ((hoObj x)⟦n⟧ ≅ hoObj y) := by
  match n with
  | .ofNat m => exact isIteratedSuspension_iff φ hC m x y
  | .negSucc m =>
    refine (isIteratedSuspension_iff φ hC (m + 1) y x).trans ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
    · exact ⟨(shiftFunctor _ (Int.negSucc m)).mapIso e.symm ≪≫
        (shiftFunctorCompIsoId _ _ _ (by omega)).app _⟩
    · exact ⟨(shiftFunctor _ ((m + 1 : ℕ) : ℤ)).mapIso e.symm ≪≫
        (shiftFunctorCompIsoId _ _ _ (by omega)).app _⟩

variable [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
  (t : Triangulated.TStructure (hoFunctor.obj C))

/-- A t-structure on the homotopy category is one on the stable ∞-category. -/
theorem isTStructure_of_homotopy
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang (hoFunctor.obj C) ↔
      IsCofiberTriangle φ T) :
    IsTStructure C {x | t.le 0 (hoObj x)} {x | t.ge 0 (hoObj x)} where
  isStableCategory := hC
  connective_of_iso := fun ⟨e⟩ hx => (t.le 0).prop_of_iso e hx
  coconnective_of_iso := fun ⟨e⟩ hx => (t.ge 0).prop_of_iso e hx
  connective_suspension := fun {x y} h hx => by
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ h
    exact t.le_monotone (show (-1 : ℤ) ≤ 0 by omega) _
      ((t.le (-1)).prop_of_iso e (t.le_shift 0 1 (-1) (by omega) _ hx))
  coconnective_loop := fun {x y} h hy => by
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ h
    refine t.ge_antitone (show (0 : ℤ) ≤ 1 by omega) _ ?_
    rw [← t.shift_ge 1 0 1 (by omega)]
    exact (t.ge 0).prop_of_iso e.symm hy
  hom_subsingleton := fun {x y y'} hx hy h => by
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ h
    have hy' : t.ge 1 (hoObj y') := by
      rw [← t.shift_ge 1 0 1 (by omega)]
      exact (t.ge 0).prop_of_iso e.symm hy
    exact ⟨fun f g => (t.zero' f hx hy').trans (t.zero' g hx hy').symm⟩
  exists_triangle := fun x => by
    have := hC.quasicategory
    obtain ⟨X, Y, hX, hY, f, g, h, mem⟩ := t.exists_triangle_zero_one (hoObj x)
    obtain ⟨D, hD, ⟨T⟩⟩ := (hdist _).1 mem
    have hs : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
        D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
      refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
      fin_cases a <;> rfl
    obtain ⟨z, hz, hiso, hpo⟩ := exists_square_corner_eq (cofiberShapeSquare D 2) 1 0 (x := x)
      (eqToIso (congrArg hoObj (hs 1 0)) ≪≫ (Triangle.π₂.mapIso T).symm)
    obtain ⟨y, hy⟩ := exists_isSuspension hC (z.app _ (unitSquareVertex 1 1))
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hy
    obtain ⟨e₀⟩ := hiso (unitSquareVertex 0 0)
    obtain ⟨e₁⟩ := hiso (unitSquareVertex 1 1)
    obtain ⟨e₂⟩ := hiso (unitSquareVertex 0 1)
    refine ⟨diagramVertex z, ?_, ?_, ?_, y, ?_, ?_⟩
    · unfold IsCoexactTriangle squareCorner
      rw [homOfVertex_diagramVertex_eq]
      exact ⟨isZeroVertex_of_iso e₂ ((hs 0 1).symm ▸ hD.isZero_lower), hpo hD.isPushout_left⟩
    · rw [squareCorner, homOfVertex_diagramVertex_eq, hz]
    · rw [squareCorner, homOfVertex_diagramVertex_eq]
      exact (t.le 0).prop_of_iso
        (Triangle.π₁.mapIso T ≪≫ eqToIso (congrArg hoObj (hs 0 0)).symm ≪≫ e₀) hX
    · exact (t.ge 0).prop_of_iso e (t.ge_shift 1 1 0 (by omega) _ ((t.ge 1).prop_of_iso
        (Triangle.π₃.mapIso T ≪≫ eqToIso (congrArg hoObj (hs 1 1)).symm ≪≫ e₁) hY))
    · rwa [squareCorner, homOfVertex_diagramVertex_eq]

/-- The right orthogonal of the connective part is the coconnective part. -/
theorem rightOrthogonal_le_eq :
    rightOrthogonal C {x | t.le 0 (hoObj x)} = {x | t.ge 0 (hoObj x)} := by
  ext y
  refine ⟨fun hy => ?_, fun hy x hx y' h => ?_⟩
  · obtain ⟨y', h⟩ := exists_isSuspension_to hC y
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ h
    have hy' : t.ge 1 (hoObj y') := by
      rw [t.ge_iff_isGE, t.isGE_iff_orthogonal 0 1 (by omega)]
      intro W f hW
      exact @Subsingleton.elim _ (hy W.as.as hW.le y' h) f 0
    exact (t.ge 0).prop_of_iso e (t.ge_shift 1 1 0 (by omega) _ hy')
  · obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ h
    have hy' : t.ge 1 (hoObj y') := by
      rw [← t.shift_ge 1 0 1 (by omega)]
      exact (t.ge 0).prop_of_iso e.symm hy
    exact ⟨fun f g => (t.zero' f hx hy').trans (t.zero' g hx hy').symm⟩

/-- The objects of cohomological degrees at most `n` for the connective part. -/
theorem connectiveFrom_neg_le_eq (n : ℤ) :
    connectiveFrom C {x | t.le 0 (hoObj x)} (-n) = {x | t.le n (hoObj x)} := by
  ext x
  rw [mem_connectiveFrom_neg_iff]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun hx => ?_⟩
  · obtain ⟨e⟩ := (isShift_iff φ hC n x y).1 h
    change t.le n (hoObj x)
    rw [← t.shift_le n 0 n (by omega)]
    exact (t.le 0).prop_of_iso e.symm hy
  · exact ⟨((hoObj x)⟦n⟧).as.as, t.le_shift n n 0 (by omega) _ hx,
      (isShift_iff φ hC n x _).2 ⟨Iso.refl _⟩⟩

/-- The objects of cohomological degrees at least `n` for the coconnective part. -/
theorem coconnectiveUpTo_neg_ge_eq (n : ℤ) :
    coconnectiveUpTo C {x | t.ge 0 (hoObj x)} (-n) = {x | t.ge n (hoObj x)} := by
  ext x
  rw [mem_coconnectiveUpTo_neg_iff]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun hx => ?_⟩
  · obtain ⟨e⟩ := (isShift_iff φ hC n x y).1 h
    change t.ge n (hoObj x)
    rw [← t.shift_ge n 0 n (by omega)]
    exact (t.ge 0).prop_of_iso e.symm hy
  · exact ⟨((hoObj x)⟦n⟧).as.as, t.ge_shift n n 0 (by omega) _ hx,
      (isShift_iff φ hC n x _).2 ⟨Iso.refl _⟩⟩

end InfinityCat

end
