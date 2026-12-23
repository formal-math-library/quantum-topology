import Canon.InfinityCat.TStructure
import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.InfinityCat.Stable.SuspensionSource
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The compact objects form a triangulated subcategory

In a stable quasicategory with colimits of spans suspension is an equivalence, so an object is
compact exactly when its suspension is, and a cofibre of a map of compact objects is compact, a
finite colimit of them.  So in the homotopy category, with shifts identified with suspension and
triangles those of cofibre sequences, the compact objects form a triangulated subcategory.

## Main results

* `InfinityCat.isCardinalCompact_iff_of_isSuspension`
* `InfinityCat.isTriangulated_of_iff_isCardinalCompact`
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- A zero vertex is zero in the homotopy category. -/
theorem isZero_hoObj_of_isZeroVertex [Quasicategory C] [Preadditive (hoFunctor.obj C)]
    {z : C _⦋0⦌} (hz : IsZeroVertex C z) : IsZero (hoObj z) := by
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := C) (x := z) (y := z) (0 : hoObj z ⟶ hoObj z)
  obtain ⟨s⟩ := ((isStronglyFinal_iff_isHomTerminal z).2 hz.2).nonempty_compStruct
    (Edge.id z) e (Edge.id z)
  have h := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  have hid : Truncated.HomotopyCategory.homMk (Edge.id z).toTruncated = 𝟙 (hoObj z) :=
    Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C) z
  refine Eq.trans ?_ he
  refine (Eq.trans ?_ h.symm).trans ((congrArg (· ≫ _) hid).trans (Category.id_comp _))
  exact hid.symm

/-- Compactness is unchanged by suspension. -/
theorem isCardinalCompact_iff_of_isSuspension (hC : IsStableCategory C)
    (hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) {x y : C _⦋0⦌} (h : IsSuspension C x y) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x ↔
      SSet.IsCardinalCompact.{w} Cardinal.aleph0 y := by
  have := hC.quasicategory
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have e₀ := (isEquivalence_suspensionFirstCorner hC.exists_zero hp).isCardinalCompact_iff
    Cardinal.aleph0.{w} ⟨F, hF⟩
  have e₁ := (isEquivalence_suspensionLastCorner hC).isCardinalCompact_iff
    Cardinal.aleph0.{w} ⟨F, hF⟩
  rw [squareCorner, squareCorner, ← evalAt_app_eq_homOfVertex_app,
    ← evalAt_app_eq_homOfVertex_app]
  exact e₀.trans e₁.symm

/-- The last corner of a pushout square is compact when the other three are. -/
theorem isCardinalCompact_corner [Quasicategory C] {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h : ∀ a b, ¬(a = 1 ∧ b = 1) →
      SSet.IsCardinalCompact.{w} Cardinal.aleph0 (z.app _ (unitSquareVertex a b))) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 (z.app _ (unitSquareVertex 1 1)) := by
  refine ((isPushoutSquare_iff_isColimitCocone z).1 hz).isCardinalCompact
    Cardinal.isRegular_aleph0 ?_ fun j => ?_
  · rw [hasCardinalLT_aleph0_iff]
    exact _root_.Finite.of_injective (fun p => SSet.N.mk p.2.1 p.2.2) fun ⟨n, x⟩ ⟨m, y⟩ hxy => by
      obtain rfl : n = m := congrArg (fun t : (Λ[2, 0] : SSet.{u}).N => t.dim) hxy
      rw [SSet.N.ext_iff, SSet.S.ext_iff'] at hxy
      aesop
  · rw [ι₀_spanCollapse_comp]
    have key : ∀ (e : Δ[1] ⟶ (Λ[2, 0] : SSet.{u})) {v v' : C _⦋0⦌} (a : Edge v v') (i : Fin 2),
        e ≫ hornSpan ((unitSquareEdge 0 0 1 0).map z) ((unitSquareEdge 0 0 0 1).map z) =
          SSet.yonedaEquiv.symm a.edge →
        e.app _ (stdSimplex.obj₀Equiv.symm i) = j →
        SSet.IsCardinalCompact.{w} Cardinal.aleph0 v →
        SSet.IsCardinalCompact.{w} Cardinal.aleph0 v' → SSet.IsCardinalCompact.{w} Cardinal.aleph0
          ((hornSpan ((unitSquareEdge 0 0 1 0).map z)
            ((unitSquareEdge 0 0 0 1).map z)).app _ j) := by
      intro e v v' a i he hj hv hv'
      rw [← hj]
      have hk := congrArg
        (fun f : Δ[1] ⟶ C => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) he
      rw [show (hornSpan ((unitSquareEdge 0 0 1 0).map z)
          ((unitSquareEdge 0 0 0 1).map z)).app _ (e.app _ (stdSimplex.obj₀Equiv.symm i)) = _
        from hk]
      fin_cases i
      · refine (congrArg _ (Eq.trans ?_ a.src_eq)).mpr hv
        exact congrArg (C.map · a.edge) (Quiver.Hom.unop_inj
          (SimplexCategory.Hom.ext_zero_left _ _ rfl))
      · refine (congrArg _ (Eq.trans ?_ a.tgt_eq)).mpr hv'
        exact congrArg (C.map · a.edge) (Quiver.Hom.unop_inj
          (SimplexCategory.Hom.ext_zero_left _ _ rfl))
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective j.1
    fin_cases i
    · exact key horn₂₀.ι₀₁ _ 0 (horn₂₀.isPushout.inl_desc _ _ _)
        (Subtype.ext ((SSet.stdSimplex.ext _ _ fun _ => rfl).trans hi))
        (h 0 0 (by decide)) (h 1 0 (by decide))
    · exact key horn₂₀.ι₀₁ _ 1 (horn₂₀.isPushout.inl_desc _ _ _)
        (Subtype.ext ((SSet.stdSimplex.ext _ _ fun _ => rfl).trans hi))
        (h 0 0 (by decide)) (h 1 0 (by decide))
    · exact key horn₂₀.ι₀₂ _ 1 (horn₂₀.isPushout.inr_desc _ _ _)
        (Subtype.ext ((SSet.stdSimplex.ext _ _ fun _ => rfl).trans hi))
        (h 0 0 (by decide)) (h 0 1 (by decide))

variable [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
  [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)]

/-- The compact objects form a triangulated subcategory of the homotopy category. -/
theorem isTriangulated_of_iff_isCardinalCompact
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hC : IsStableCategory C) (hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    (hne : ∃ a : C _⦋0⦌, SSet.IsCardinalCompact.{w} Cardinal.aleph0 a)
    (K : ObjectProperty (hoFunctor.obj C))
    (hK : ∀ x, K (hoObj x) ↔ SSet.IsCardinalCompact.{w} Cardinal.aleph0 x) :
    K.IsClosedUnderIsomorphisms ∧ K.IsTriangulated := by
  have := hC.quasicategory
  have hiso : K.IsClosedUnderIsomorphisms := ⟨fun {X Y} e hX =>
    (hK Y.as.as).2 (isCardinalCompact_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩
      ((hK X.as.as).1 hX))⟩
  have hsucc : ∀ X, K X ↔ K (X⟦(1 : ℤ)⟧) := fun X => by
    obtain ⟨y, hy⟩ := exists_isSuspension hC X.as.as
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hy
    exact (hK X.as.as).trans ((isCardinalCompact_iff_of_isSuspension hC hp hy).trans
      ((hK y).symm.trans (K.prop_iff_of_iso e.symm)))
  have hshift : ∀ (n : ℤ) X, K X ↔ K (X⟦n⟧) := fun n => by
    induction n using Int.induction_on with
    | zero => exact fun X => (K.prop_iff_of_iso ((shiftFunctorZero _ ℤ).app X)).symm
    | succ n ih =>
      exact fun X => (ih X).trans ((hsucc _).trans
        (K.prop_iff_of_iso ((shiftFunctorAdd' _ (n : ℤ) 1 _ rfl).app X).symm))
    | pred n ih =>
      exact fun X => (ih X).trans ((K.prop_iff_of_iso
        ((shiftFunctorAdd' _ (-(n : ℤ) - 1) 1 (-(n : ℤ)) (by omega)).app X)).trans (hsucc _).symm)
  have hclosed₃ : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ → K T.obj₁ → K T.obj₂ →
      K T.obj₃ := fun T hT h₁ h₂ => by
    obtain ⟨D, hD, ⟨i⟩⟩ := (hdist T).1 hT
    have hv : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
        D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
      refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
      fin_cases a <;> rfl
    refine K.prop_of_iso (Triangle.π₃.mapIso i).symm ?_
    change K (hoObj (D.app _ (cofiberShapeVertex 1 1)))
    rw [hK, show cofiberShapeVertex.{u} 1 1 = cofiberShapeVertex (Fin.castSucc (1 : Fin 2)) 1 from
      rfl, ← hv 1 1]
    refine isCardinalCompact_corner hD.isPushout_left fun a b hab => ?_
    have h0 : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (D.app _ (cofiberShapeVertex 0 1)) := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨z, hz⟩ := hC.exists_zero
      exact isCardinalCompact_of_retract (⟨0, 0,
        (isZero_hoObj_of_isZeroVertex hD.isZero_lower).eq_of_src _ _⟩ :
          Retract (hoObj (D.app _ (cofiberShapeVertex 0 1))) (hoObj a : hoFunctor.obj C)) ha
    rw [hv]
    fin_cases a <;> fin_cases b
    · exact (hK _).1 (K.prop_of_iso (Triangle.π₁.mapIso i) h₁)
    · exact h0
    · exact (hK _).1 (K.prop_of_iso (Triangle.π₂.mapIso i) h₂)
    · exact absurd ⟨rfl, rfl⟩ hab
  have : K.IsStableUnderShift ℤ := ⟨fun n => ⟨fun X hX => (hshift n X).1 hX⟩⟩
  have : K.IsTriangulatedClosed₃ := .mk' hclosed₃
  have : K.IsTriangulatedClosed₂ := .of_isTriangulatedClosed₃
  obtain ⟨z, hz⟩ := hC.exists_zero
  obtain ⟨a, ha⟩ := hne
  have hKz : K (hoObj z) := (hK z).2 (isCardinalCompact_of_retract (⟨0, 0,
    (isZero_hoObj_of_isZeroVertex hz).eq_of_src _ _⟩ :
      Retract (C := hoFunctor.obj C) (hoObj z) (hoObj a)) ha)
  have : K.ContainsZero := ⟨⟨hoObj z, isZero_hoObj_of_isZeroVertex hz, hKz⟩⟩
  exact ⟨hiso, { }⟩

end InfinityCat

end
