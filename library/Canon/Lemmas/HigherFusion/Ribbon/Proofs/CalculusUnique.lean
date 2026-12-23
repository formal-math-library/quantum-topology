import Canon.HigherFusion.Ribbon.Calculus
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.RestrictEquivalence

/-!
# The graphical calculus is unique

The values of a triple simplicial space on cells have at most one extension to framed pictures that
is a homotopy right Kan extension, up to natural weak equivalence.  The coherent right Kan extension
represents the coherent transformations from the restrictions of diagrams, so a comparison with the
values is a map to it, and for a calculus this map is a weak equivalence on every picture.

## Main results

* `HigherCat.coherentRan.existsUnique_precomp_counit`: the coherent right Kan extension represents
  coherent transformations.
* `HigherFusion.FramedPictureKanExtension.exists_terminal`: a calculus that every other one maps to
  in exactly one way, by weak equivalences.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace HigherCat.coherentRan

variable {C D : Type} [SmallCategory C] [SmallCategory D] (p : D ⥤ C) (V : D ⥤ SSet.{0})

/-- The coherent transformation from the restriction of the coherent right Kan extension to the
diagram that was extended. -/
def counit : (coherentNat (p ⋙ coherentRan p V) V) _⦋0⦌ :=
  homEquiv p (coherentRan p V) V (SSet.stdSimplex.obj ⦋0⦌) (fst _ _)

/-- Its components are the evaluations at identities. -/
theorem component_counit (d : D) : coherentNat.component (counit p V) d =
    coherentNat.evalAt (F := p ⋙ corepresented.{0} (p.obj d) ⋙ discrete) d (ULift.up (𝟙 _)) := by
  ext Δ s
  rfl

variable {p V}

/-- Every coherent transformation from the restriction of a diagram comes from exactly one map of
the diagram to the coherent right Kan extension. -/
theorem existsUnique_precomp_counit {P : C ⥤ SSet.{0}} (φ : (coherentNat (p ⋙ P) V) _⦋0⦌) :
    ∃! v : P ⟶ coherentRan p V,
      (coherentNat.precomp (Functor.whiskerLeft p v) V).app _ (counit p V) = φ := by
  let K : SSet.{0} := SSet.stdSimplex.obj ⦋0⦌
  let e := homEquiv p P V K
  let i : P ⟶ P ⊗ (Functor.const C).obj K :=
    lift (𝟙 P) { app := fun _ => SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) }
  have hi : i ≫ fst _ _ = 𝟙 P := lift_fst _ _
  have hi' : fst _ _ ≫ i = 𝟙 (P ⊗ (Functor.const C).obj K) := by
    refine NatTrans.ext (funext fun c => SSet.hom_ext fun Δ => ?_)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext rfl ?_
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  have key : ∀ v : P ⟶ coherentRan p V,
      (coherentNat.precomp (Functor.whiskerLeft p v) V).app _ (counit p V) = φ ↔
        v = i ≫ e.symm φ := fun v => by
    have h : (coherentNat.precomp (Functor.whiskerLeft p v) V).app _ (counit p V) =
        e (fst _ _ ≫ v) := congrArg e (whiskerRight_fst v _)
    refine (Eq.congr_left h).trans (e.eq_symm_apply.symm.trans ?_)
    exact ⟨fun h => by rw [← h, ← Category.assoc, hi, Category.id_comp],
      fun h => by rw [h, ← Category.assoc, hi', Category.id_comp]⟩
  exact ⟨_, (key _).2 rfl, fun v => (key v).1⟩

end HigherCat.coherentRan

namespace HigherFusion.FramedPictureKanExtension

open HigherCat HigherCat.coherentRan Supplements FurtherTheorems.TangleHypothesis

variable {Y : NUpleSimplicialSpace.{0} 3}

/-- If the values of `Y` have a calculus, the coherent right Kan extension of the values agrees with
them on cells. -/
theorem isWeakEquivalence_component_counit (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (Γ : FramedPictureKanExtension Y) (J : BoxCellᵒᵖ) : IsWeakEquivalence
      (coherentNat.component (counit BoxCell.toFramed.op (BoxCell.toIndex.op ⋙ Y)) J) := by
  rw [component_counit, ← ranRestrict_eval]
  exact (isWeakEquivalence_ranRestrict Γ.kanComplex
    (isWeakEquivalence_reindex_corepresented Γ.kanComplex Γ.isRightKanExtension) (fun _ => hY _)
    (AreEquivalent.of_component (F' := BoxCell.toIndex.op ⋙ Y) (fun _ => hY _) Γ.comparison
      Γ.isWeakEquivalence_comparison).symm J).comp (cobar.isWeakEquivalence_eval _ J)

/-- **The graphical calculus is unique** (`HigherFusion.FramedPictureKanExtension`).  If the levels
of `Y` are Kan complexes and `Y` has a calculus, then it has one, `Γ₀`, that every other one maps to
in exactly one way compatible with the comparisons, and these maps are weak equivalences. -/
theorem exists_terminal (hY : ∀ k, SSet.KanComplex (Y.obj k)) (Γ : FramedPictureKanExtension Y) :
    ∃ Γ₀ : FramedPictureKanExtension Y, ∀ Γ' : FramedPictureKanExtension Y,
      ∃ w : Γ'.G ⟶ Γ₀.G, (∀ K, IsWeakEquivalence (w.app K)) ∧ ∀ v : Γ'.G ⟶ Γ₀.G,
        (coherentNat.precomp (Functor.whiskerLeft BoxCell.toFramed.op v)
          (BoxCell.toIndex.op ⋙ Y)).app _ Γ₀.comparison = Γ'.comparison ↔ v = w := by
  let V := BoxCell.toIndex.op ⋙ Y
  let R := coherentRan BoxCell.toFramed.op V
  have hR : ∀ K, SSet.KanComplex (R.obj K) := fun K =>
    coherentNat.kanComplex_of_kanComplex fun _ => hY _
  have key : ∀ Γ' : FramedPictureKanExtension Y, ∃ w : Γ'.G ⟶ R,
      (∀ K, IsWeakEquivalence (w.app K)) ∧ ∀ v : Γ'.G ⟶ R,
        (coherentNat.precomp (Functor.whiskerLeft BoxCell.toFramed.op v) V).app _
          (counit BoxCell.toFramed.op V) = Γ'.comparison ↔ v = w := fun Γ' => by
    obtain ⟨w, hw, huniq⟩ := existsUnique_precomp_counit Γ'.comparison
    refine ⟨w, fun K => ?_, fun v => ⟨huniq v, fun h => h ▸ hw⟩⟩
    refine (isWeakEquivalence_component_counit hY Γ (op K.unop)).of_comp_right ?_
    have h := Γ'.isWeakEquivalence_comparison (op K.unop)
    rwa [← hw, FusionFieldTheory.component_precomp] at h
  obtain ⟨w, hw, -⟩ := key Γ
  exact ⟨{
    G := R
    kanComplex := hR
    comparison := counit _ _
    isWeakEquivalence_comparison := isWeakEquivalence_component_counit hY Γ
    isRightKanExtension := (isHomotopyRightKanExtension_id_iff hR).2 fun K =>
      (coherentNat.isWeakEquivalence_postcomp _ w hw Γ.kanComplex hR).of_comp_left <| by
        rw [coherentNat.postcomp_reindex]
        exact ((isHomotopyRightKanExtension_id_iff Γ.kanComplex).1 Γ.isRightKanExtension K).comp
          (coherentNat.isWeakEquivalence_postcomp _ _ (fun _ => hw _) (fun _ => Γ.kanComplex _)
            fun _ => hR _) }, key⟩

end HigherFusion.FramedPictureKanExtension

end
