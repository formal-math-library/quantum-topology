/-
Cells and chains on moduli spaces of surfaces with closed boundary.
-/
import Canon.Lemmas.CategoryTheory.Twisted.MarkedFunctors
import Canon.Lemmas.ChainFactorization.CircleResolution.Proofs.Replacement
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Reductions
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.RoofCircles
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.RoofFamilies
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.RoofLabels

/-!
# The cellular category and the chains on moduli spaces

The cellular category of open–closed surfaces is quasi-isomorphic to the category of chains on the
moduli spaces of open–closed surfaces, as a differential graded symmetric monoidal category.

Both categories are quasi-isomorphic to categories of twisted complexes over open surfaces, in which
a circle is replaced by a resolution.  Without D-branes there are no open surfaces: then the
categories for two D-branes are compared, and the surfaces with free boundary are removed.

## Main results

* `FurtherNotions.OpenClosedModuli.joined_openClosedChains`
* `FurtherNotions.OpenClosedModuli.quasiIsomorphicOver_openClosedChains`,
  `FurtherNotions.OpenClosedModuli.quasiIsomorphic_openClosedChains`
-/

universe u

noncomputable section

open CategoryTheory ChainDGCategory ChainFactorization CircleResolution DGSymmetricMonoidalCategory
  MarkedCategory StatementNotions.OpenModuli FurtherNotions.OpenCategory

namespace FurtherNotions.OpenClosedModuli

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The cellular category and the category of chains on moduli spaces are joined by
quasi-isomorphisms, which respect classes of morphisms between open boundaries if these agree over
the roof. -/
theorem joined_openClosedChains [Nonempty L] {I : Type u} {T : I → Set (OpenClosedBoundary L)}
    {V : I → MorphismProperty (OpenClosed K d L)} (hV : ∀ i, IsHomological K (V i))
    {V' : I → MorphismProperty (OpenClosedChains K d L)} (hV' : ∀ i, IsHomological K (V' i))
    (hT : ∀ i, ∀ s ∈ T i, s.numClosed = 0)
    (hVV' : ∀ i, ∀ s ∈ T i, ∀ t ∈ T i, ∀ e : roofOpen K d L s ⟶ roofOpen K d L t,
      ChainDGCategory.d _ _ e = 0 →
        (V i ((roofCells K d L).map e) ↔ V' i ((roofChains K d L).map e))) :
    Joined (ofClasses (o := (OpenBoundary.empty L).1) OpenClosed.mk isSelfUnit_unit T hV)
      (ofClasses OpenClosedChains.mk isSelfUnit_unit T hV') := by
  obtain ⟨b⟩ := ‹Nonempty L›
  obtain ⟨X, hX, e⟩ := exists_map_closedResolution K d L
  obtain ⟨A, hA, h₁, h₂⟩ := exists_circleArrow b hX e
  let x := TwistedComplexes.unions (op := OpenClosedBoundary.union) (closedResolution K d L)
    (fun s : OpenClosedBoundary L => s.numClosed) (fun s => ⟨withCircles s 0⟩) (fun _ _ => rfl)
    fun _ _ => .refl _
  let y := TwistedComplexes.unions (op := OpenClosedBoundary.union)
    ((TwistedComplexes.map (roofChains K d L)).obj X)
    (fun s : OpenClosedBoundary L => s.numClosed) (fun s => ⟨withCircles s 0⟩) (fun _ _ => rfl)
    fun _ _ => .refl _
  have hx' : IsSelfUnit (R := K) (x.obj (OpenBoundary.empty L).1) :=
    TwistedComplexes.isSelfUnit_unions rfl isSelfUnit_unit
  have hy' : IsSelfUnit (R := K) (y.obj (OpenBoundary.empty L).1) :=
    TwistedComplexes.isSelfUnit_unions rfl isSelfUnit_unit
  have hx := joined_openClosed (x := x) b hV isSelfUnit_unit hx' (fun _ => .refl _) rfl hT
  have hxy := TwistedComplexes.joined_map (roofCells K d L) (roofChains K d L)
    (isQuasiFullyFaithful_roofCells K d L) (isQuasiFullyFaithful_roofChains K d L) hV hV'
    (fun s => s.numClosed) (roofOpen K d L) (fun _ _ => rfl) (closedIso_roofOpen K d L) hX rfl
    (isSelfUnit_roofOpen K d L) hT hVV' (x := x) (hx' := hx') (y := y) (hy' := hy') e
    (fun s => .refl _) fun s => .refl _
  have hy := joined_of_circle (F := OpenClosedChains.mk) (fun _ _ => rfl)
    ⟨fun _ _ => congrArg OpenClosedChains.boundary, fun X => ⟨X.boundary, rfl⟩⟩ hV' hA
    isSelfUnit_unit hy' (fun _ => .refl _) h₁ (fun s t => ?_) rfl hT
  · exact .trans _ _ _ hx (.trans _ _ _ hxy (.symm _ _ hy))
  · exact ClosedArrow.isHomologyIso_rightComp_of_iso (TwistedComplexes.closedIso_map_unions
      (q := roofOpen K d L) (hn := fun _ _ => rfl) (hq := closedIso_roofOpen K d L)
      (roofChains K d L) (.refl _) s).symm (h₂ _ (TwistedComplexes.exists_hasRank_unions hX s) t)

/-- Boundaries without intervals consist of circles. -/
theorem eq_of_numClosed {α β : OpenClosedBoundary L} (h : α.numClosed = β.numClosed)
    (hα : α.numOpen = 0) (hβ : β.numOpen = 0) : α = β := by
  obtain ⟨n, m, s, t⟩ := α
  obtain ⟨n', m', s', t'⟩ := β
  obtain rfl : n = n' := h
  obtain rfl : m = 0 := hα
  obtain rfl : m' = 0 := hβ
  exact congrArg₂ (OpenClosedBoundary.mk n 0) (funext fun i => i.elim0) (funext fun i => i.elim0)

theorem numOpen_eq_zero [IsEmpty L] (α : OpenClosedBoundary L) : α.numOpen = 0 :=
  not_ne_iff.1 fun h => isEmptyElim (α.src ⟨0, Nat.pos_of_ne_zero h⟩)

omit [CharZero K] in
/-- A boundary without intervals is a union of circles. -/
theorem power_circle_empty {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    [ChainDGCategory K C] [DGSymmetricMonoidalCategory K C] {F : OpenClosedBoundary L → C}
    (hF : ∀ α β, tensorObj (F α) (F β) = F (α.union β)) {α : OpenClosedBoundary L}
    (h : α.numOpen = 0) :
    power (F (circleBoundary L)) α.numClosed (F (OpenBoundary.empty L).1) = F α :=
  (power_circle hF (OpenBoundary.empty L).1 _).trans (congrArg F (eq_of_numClosed rfl rfl h))

variable (K d L) in
/-- **Cells and chains on moduli spaces.** The cellular category of open–closed surfaces is
quasi-isomorphic to the category of chains on their moduli spaces, as a differential graded
symmetric monoidal category, by functors that respect the types of boundaries. -/
theorem quasiIsomorphicOver_openClosedChains :
    QuasiIsomorphicOver
      ⟨@DGCat.mk K _ (OpenClosed K d L) OpenClosed.category _ _ OpenClosed.chainDGCategory _,
        OpenClosed.mk⟩
      ⟨@DGCat.mk K _ (OpenClosedChains K d L) OpenClosedChains.category _ _
        OpenClosedChains.chainDGCategory _, OpenClosedChains.mk⟩ := by
  obtain h | h := isEmpty_or_nonempty L
  · let L' := ULift.{u} Bool
    let f : L → L' := isEmptyElim
    have hj := joined_openClosedChains (K := K) (d := d)
      (T := fun i : L' => {s | s.numClosed = 0 ∧ s.branes ⊆ {i}})
      (fun i => (OpenClosed.branesProjection K d {i}).isHomological_negligible)
      (fun i => (OpenClosedChains.labelProjection K d {i}).isHomological_negligible)
      (fun i s hs => hs.1) fun i s _ t _ e he => by
        delta roofOpen at e he ⊢
        exact negligible_roof_iff {i} he
    have (a b : OpenClosed K d L) : IsIso ((OpenClosed.mapBranes (K := K) (d := d) f).μ a b) :=
      (OpenClosed.relabelIso _).isIso_hom
    have (a b : OpenClosedChains K d L) :
        IsIso ((OpenClosedChains.mapBranesMonoidal (K := K) (d := d) f).μ a b) :=
      (OpenClosedChains.branesUnion f a b).isIso_hom
    have h₁ (α : OpenClosed K d L) (β : OpenClosedBoundary L')
        (h : α.boundary.numClosed = β.numClosed) (hβ : β.numOpen = 0) :
        ClosedIso ((OpenClosed.mapBranes (K := K) (d := d) f).obj α) ⟨β⟩ := by
      obtain rfl := eq_of_numClosed
        (α := ((OpenClosed.mapBranes (K := K) (d := d) f).obj α).boundary) h
          (numOpen_eq_zero α.boundary) hβ
      exact .refl _
    have h (t : OpenClosedBoundary L) : power (R := K) (⟨circleBoundary L⟩ : OpenClosed K d L)
        t.numClosed (OpenClosed.empty K d L) = ⟨t⟩ :=
      power_circle_empty (F := OpenClosed.mk) (fun _ _ => rfl) (numOpen_eq_zero _)
    rw [← show _ = OpenClosed.mk from funext h]
    refine ((OpenClosed.isReduction f).quasiIsomorphicOver (OpenClosedChains.isReduction f) hj
      (u := OpenClosed.empty K d L) (a := ⟨circleBoundary L⟩) (c := circleBoundary L')
      isSelfUnit_unit (h₁ _ _ rfl rfl) (h₁ _ _ rfl rfl) (n := fun X => X.boundary.numClosed)
      (fun _ _ => rfl) ?_ fun t => ?_).comp OpenClosedChains.mk
    · simp only [h]
      exact ⟨fun s t e => congrArg (fun X : OpenClosed K d L =>
        (⟨X.boundary⟩ : OpenClosedChains K d L)) e, fun X => ⟨⟨X.boundary⟩, rfl⟩⟩
    · have h := power_circle_empty (K := K) (F := OpenClosedChains.mk (K := K) (d := d))
        (fun _ _ => rfl) (α := ((OpenClosedChains.mapBranes (K := K) (d := d) f).obj t).boundary)
        (numOpen_eq_zero t.boundary)
      exact h ▸ .refl _
  · exact (joined_openClosedChains (K := K) (d := d) (L := L) (I := PEmpty) (T := PEmpty.elim)
      (V := PEmpty.elim) (fun i => i.elim) (V' := PEmpty.elim) (fun i => i.elim) (fun i => i.elim)
        fun i => i.elim).quasiIsomorphicOver

variable (K d L) in
/-- The cellular category of open–closed surfaces is quasi-isomorphic to the category of chains on
their moduli spaces, as a differential graded symmetric monoidal category. -/
theorem quasiIsomorphic_openClosedChains :
    @QuasiIsomorphic K _ ⟨OpenClosed K d L⟩ ⟨OpenClosedChains K d L⟩ :=
  (quasiIsomorphicOver_openClosedChains K d L).quasiIsomorphic

end FurtherNotions.OpenClosedModuli
