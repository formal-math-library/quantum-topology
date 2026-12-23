/-
Families of submanifolds with continuously varying cuts, in the proofs and officially.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.RegularLevels
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Levels

/-!
# Families of submanifolds with cuts

In the proofs the families with cuts are formed for any class `F` of families and any relation `R`
between levels and members.  Officially they are defined for submanifolds, with the regular levels
of a linear height.  Let `F` consist of families of submanifolds of `ℝ^(r+1)` with a field, such as
the long manifolds, and let `R` say that the level is regular for the first coordinate.  Then the
families with cuts of the proofs are the official ones whose submanifolds form a family in `F`.

## Main definitions

* `Published2.Links.ManifoldSpace.toCuts`: the map to the official simplicial space.

## Main results

* `Published2.Links.ManifoldSpace.isMember_cutsClass_iff`: families with cuts over any space.
* `Published2.Links.ManifoldSpace.toCuts_injective`, `Published2.Links.ManifoldSpace.range_toCuts`:
  the simplicial space of families with cuts.
-/

open CategoryTheory CobordismProgram CobordismProgram.CutsResolution CobordismProgram.Submanifolds
open HigherBord Opposite Set
open Published2.ManifoldSpace (CutFamily cuts structuredFamilies)

noncomputable section

namespace Published2.Links.ManifoldSpace

variable {r d p : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} {F : FamilyClass (Member D)}
  {U : Set (EuclideanSpace ℝ (Fin (r + 1)))}
  (hF : ∀ {P : Type} [TopologicalSpace P] {v : P → Member D},
    F.IsMember v → Submanifolds.IsFamily D d U v)

/-- The height of the official families: the first coordinate. -/
abbrev height (r : ℕ) : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj 0).toLinearMap

/-- The official family of submanifolds with cuts of a family of the proofs. -/
def toCutFamily {P : Type} [TopologicalSpace P] {v : P → (Fin (p + 1) → ℝ) × Member D}
    (hv : (cutsClass F HasRegularLevel p).IsMember v) :
    CutFamily (⊤ : Subfunctor (structuredFamilies ⊤ d U (planeOf : ValuePlane D d → _)))
      (height r) p P where
  member s := graph d (v s).2
  isStructuredFamily := isStructuredFamily_graph (hF hv.2.2.2)
  mem := trivial
  cut i s := (v s).1 i
  continuous_cut i := (continuous_apply i).comp hv.1
  monotone_cut _ _ h s := (hv.2.2.1 s).1 h
  isOpen_cut_eq := hv.2.1
  mem_regularAt s := ⟨(isStructuredFamily_graph (hF hv.2.2.2)).const ⊤ s, fun z hz ⟨i, hi⟩ =>
    ((isRegularAt_iff (hF hv.2.2.2) s _).1 ((hv.2.2.1 s).2 i)).2 z hz hi.symm⟩

include hF in
/-- **Families of submanifolds with cuts.**  Let `F` consist of families of submanifolds with a
field.  Members with `p + 1` levels are a family with cuts of the proofs, for the regular levels of
the first coordinate, exactly when the members are a family in `F` and officially form a continuous
family of submanifolds with these cuts. -/
theorem isMember_cutsClass_iff {P : Type} [TopologicalSpace P]
    {v : P → (Fin (p + 1) → ℝ) × Member D} : (cutsClass F HasRegularLevel p).IsMember v ↔
      F.IsMember (fun s => (v s).2) ∧
        ∃ W : CutFamily (⊤ : Subfunctor (structuredFamilies ⊤ d U (planeOf : ValuePlane D d → _)))
            (height r) p P,
          (∀ s, W.member s = graph d (v s).2) ∧ ∀ i s, W.cut i s = (v s).1 i := by
  refine ⟨fun hv => ⟨hv.2.2.2, toCutFamily hF hv, fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨hv, W, hW, hc⟩
  refine ⟨continuous_pi fun i => (W.continuous_cut i).congr (hc i), fun i j => ?_,
    fun s => ⟨fun i j hij => ?_, fun i => (isRegularAt_iff (hF hv) s _).2 ?_⟩, hv⟩
  · simpa only [hc] using W.isOpen_cut_eq i j
  · simpa only [hc] using W.monotone_cut hij s
  · rw [← hW s]
    exact ⟨(W.mem_regularAt s).1, fun z hz hi =>
      (W.mem_regularAt s).2 z hz ⟨i, (hc i s).trans hi.symm⟩⟩

/-- The map from the simplicial space of families with cuts of the proofs to the official one. -/
def toCuts : cutsSpaces F HasRegularLevel ⟶
    cuts (⊤ : Subfunctor (structuredFamilies ⊤ d U (planeOf : ValuePlane D d → _))) (height r) ⋙
      (Functor.whiskeringLeft _ _ _).obj SimplexCategory.toTop₀.op where
  app _ :=
    { app := fun _ => ↾fun v => toCutFamily hF v.2
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

theorem toCuts_injective (q l : SimplexCategoryᵒᵖ) :
    Function.Injective (((toCuts (d := d) hF).app q).app l) := fun v v' h => by
  refine Subtype.ext (funext fun s => Prod.ext (funext fun i => ?_) ?_)
  · exact congrArg (fun W => W.cut i s) h
  · rw [← ofGraph_graph (hF v.2.2.2.2) s, ← ofGraph_graph (hF v'.2.2.2.2) s]
    exact congrArg (fun W => ofGraph (W.member s)) h

/-- **The simplicial space of submanifolds with cuts.**  The families with cuts of the proofs are
the official families of submanifolds with cuts whose members form a family in `F`. -/
theorem range_toCuts (q l : SimplexCategoryᵒᵖ) : range (((toCuts (d := d) hF).app q).app l) =
    {W | F.IsMember fun s => ofGraph (W.member s)} := by
  ext W
  constructor
  · rintro ⟨v, rfl⟩
    have h : F.IsMember fun s => ofGraph (graph d (v.1 s).2) :=
      (funext (ofGraph_graph (hF v.2.2.2.2))).symm ▸ v.2.2.2.2
    exact h
  · intro hW
    have h := graph_ofGraph W.isStructuredFamily
    exact ⟨⟨fun s => (fun i => W.cut i s, ofGraph (W.member s)),
      (isMember_cutsClass_iff hF).2 ⟨hW, W, fun s => (h s).symm, fun _ _ => rfl⟩⟩,
      CutFamily.ext (funext h) rfl⟩

end Published2.Links.ManifoldSpace
