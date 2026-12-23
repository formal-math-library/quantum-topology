import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.TangleGeneral.Fibration.Deformation
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Fibrewise weak equivalences of left fibrations are homotopy equivalences over the base

Let `f : X ⟶ Y` be a map of left fibrations over `B` that is a weak homotopy equivalence on every
fibre.  The vertical paths of `Y` out of values of `f` are a left fibration over `Y`, whose fibres
are the homotopy fibres of the maps of fibres, so it is a trivial fibration.  A section of it
gives a map back over `B` together with both homotopies, which lie over constant paths of `B`
(compare Lurie, *Higher topos theory*, Remark 2.2.3.3).

## Main results

* `SSet.leftFibrations.exists_inverse_over`: the inverse and its homotopies over the base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open MorphismProperty SSet.modelCategoryQuillen

namespace SSet

namespace leftFibrations

open VerticalPath

/-- A map of left fibrations over `B` that is a weak homotopy equivalence on the fibres has an
inverse over `B` up to homotopies over constant paths of `B`. -/
theorem exists_inverse_over {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} (hp : leftFibrations p)
    (hq : leftFibrations q) (f : X ⟶ Y) (hf : f ≫ q = p)
    (hfib : ∀ b : B _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map p (SSet.const (X := Δ[0]) b) q (SSet.const b) f (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    ∃ g : Y ⟶ X, g ≫ p = q ∧
      (∃ Φ : X ⊗ Δ[1] ⟶ X, ι₀ ≫ Φ = f ≫ g ∧ ι₁ ≫ Φ = 𝟙 X ∧ Φ ≫ p = fst _ _ ≫ p) ∧
      (∃ Ψ : Y ⊗ Δ[1] ⟶ Y, ι₀ ≫ Ψ = 𝟙 Y ∧ ι₁ ≫ Ψ = g ≫ f ∧ Ψ ≫ q = fst _ _ ≫ q) := by
  let σ := pullback.fst f (source q)
  let h := pullback.snd f (source q)
  let π := h ≫ target q
  let r : X ⟶ pullback f (source q) :=
    pullback.lift (𝟙 X) (f ≫ refl q) (by rw [Category.id_comp, Category.assoc, refl_source,
      Category.comp_id])
  have hσh : σ ≫ f = h ≫ source q := pullback.condition
  have hπq : π ≫ q = σ ≫ p := by
    rw [← hf, reassoc_of% hσh]
    simp only [π, Category.assoc, target_comp, source_comp]
  have hrπ : r ≫ π = f := by
    simp only [π, r, h, pullback.lift_snd_assoc, Category.assoc, refl_target, Category.comp_id]
  have hrσ : r ≫ σ = 𝟙 X := pullback.lift_fst _ _ _
  have hπ : leftFibrations π := by
    intro Z W j hj
    refine ⟨fun {top bot} sq ↦ ?_⟩
    have := hp j hj
    have sqX : CommSq (top ≫ σ) j p (bot ≫ q) := ⟨by
      rw [Category.assoc, ← hπq, ← Category.assoc, sq.w, Category.assoc]⟩
    have := hq.leftFibrations_ends j hj
    have sqP : CommSq (top ≫ h) j (ends q)
        (pullback.lift (sqX.lift ≫ f) bot (by rw [Category.assoc, hf, sqX.fac_right])) := ⟨by
      apply pullback.hom_ext
      · rw [Category.assoc, ends_fst, Category.assoc, Category.assoc, pullback.lift_fst,
          sqX.fac_left_assoc, Category.assoc, hσh]
      · rw [Category.assoc, ends_snd, Category.assoc, Category.assoc, pullback.lift_snd, ← sq.w]⟩
    have hl₁ : sqP.lift ≫ source q = sqX.lift ≫ f := by
      exact ((congrArg (sqP.lift ≫ ·) (ends_fst q)).symm.trans
        (sqP.fac_right_assoc _)).trans (pullback.lift_fst _ _ _)
    have hl₂ : sqP.lift ≫ target q = bot := by
      exact ((congrArg (sqP.lift ≫ ·) (ends_snd q)).symm.trans
        (sqP.fac_right_assoc _)).trans (pullback.lift_snd _ _ _)
    refine ⟨⟨⟨pullback.lift sqX.lift sqP.lift hl₁.symm, ?_, ?_⟩⟩⟩
    · exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, sqX.fac_left])
        (by rw [Category.assoc, pullback.lift_snd, sqP.fac_left])
    · simp only [π, h, pullback.lift_snd_assoc, hl₂]
  have hσ : (MorphismProperty.monomorphisms SSet.{u}).rlp σ :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (source q)).flip
      hq.rlp_monomorphisms_source
  have hπt : (MorphismProperty.monomorphisms SSet.{u}).rlp π := by
    refine hπ.rlp_monomorphisms_of_fibres fun t n u hu ↦ ?_
    let c : (Δ[0] : SSet.{u}) ⟶ B := SSet.const (q.app _ t)
    have hc : ∀ {Z : SSet.{u}} (a : Z ⟶ Δ[0]), a ≫ c = SSet.const (q.app _ t) :=
      fun a ↦ comp_const a _
    let fb := pullback.map p c q c f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hf.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    let Pb := pullback π (pullback.fst q c)
    let πb : Pb ⟶ pullback q c := pullback.snd _ _
    let σb : Pb ⟶ pullback p c :=
      pullback.lift (pullback.fst _ _ ≫ σ) (πb ≫ pullback.snd q c) (by
        rw [Category.assoc, ← hπq, pullback.condition_assoc, pullback.condition, Category.assoc])
    let rb : pullback p c ⟶ Pb := pullback.lift (pullback.fst p c ≫ r) fb (by
      rw [Category.assoc, hrπ, pullback.lift_fst])
    have hrb : rb ≫ σb = 𝟙 _ := pullback.hom_ext
      (by simp only [rb, σb, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hrσ,
        Category.comp_id, Category.id_comp])
      (by simp only [rb, σb, πb, fb, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.id_comp, Category.comp_id])
    have hσb : (MorphismProperty.monomorphisms SSet.{u}).rlp σb := by
      intro M N i hi
      refine ⟨fun {top bot} sq ↦ ?_⟩
      have := hσ i hi
      have sqz : CommSq (top ≫ pullback.fst _ _) i σ (bot ≫ pullback.fst p c) := ⟨by
        rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, pullback.lift_fst]⟩
      have hz : (sqz.lift ≫ π) ≫ q = (bot ≫ pullback.snd p c) ≫ c := by
        rw [Category.assoc, hπq, sqz.fac_right_assoc, Category.assoc, pullback.condition,
          Category.assoc]
      refine ⟨⟨⟨pullback.lift sqz.lift (pullback.lift (sqz.lift ≫ π) (bot ≫ pullback.snd p c) hz)
        (pullback.lift_fst _ _ _).symm, ?_, ?_⟩⟩⟩
      · refine pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, sqz.fac_left]) ?_
        rw [Category.assoc, pullback.lift_snd]
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, sqz.fac_left_assoc, Category.assoc,
            pullback.condition, Category.assoc]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ← sq.w, Category.assoc,
            Category.assoc, pullback.lift_snd]
      · refine pullback.hom_ext ?_ ?_
        · simp only [σb, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, sqz.fac_right]
        · simp only [σb, πb, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    have hrbw : HigherCat.IsWeakEquivalence rb :=
      (CobordismLow.isWeakEquivalence_of_rlp fun j _ ↦ hσb j ‹_›).of_comp_right
        (by rw [hrb]; exact HigherCat.isWeakEquivalence_id _)
    have hπb : HigherCat.IsWeakEquivalence πb :=
      hrbw.of_comp_left (by rw [pullback.lift_snd]; exact hfib _)
    have : KanComplex (Δ[0] : SSet.{u}) :=
      (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{u}))
        stdSimplex.isTerminalObj₀).2 inferInstance
    have hc' : leftFibrations (pullback.snd q c) := MorphismProperty.of_isPullback
      (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback q c) hq
    have := hc'.fibration_of_kanComplex
    have : KanComplex (pullback q c) :=
      CobordismProgram.kanComplex_of_fibration (pullback.snd q c)
    have hπb' : leftFibrations πb := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback π (pullback.fst q c)) hπ
    have := hπb'.fibration_of_kanComplex
    have htriv := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence hπb ∂Δ[n].ι
      (MorphismProperty.monomorphisms.infer_property _)
    let pt : ∀ Z : SSet.{u}, Z ⟶ Δ[0] := fun Z ↦ SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let τ : ∀ Z : SSet.{u}, Z ⟶ pullback q c := fun Z ↦
      pullback.lift (SSet.const t) (pt Z) ((const_comp t q).trans (hc (pt Z)).symm)
    have sq : CommSq (pullback.lift u (τ _) (by rw [hu, pullback.lift_fst])) ∂Δ[n].ι πb (τ _) := ⟨by
      rw [pullback.lift_snd]
      exact pullback.hom_ext (by simp only [τ, Category.assoc, pullback.lift_fst, comp_const])
        (by simp only [τ, pt, Category.assoc, pullback.lift_snd, comp_const])⟩
    refine ⟨sq.lift ≫ pullback.fst _ _, ?_, ?_⟩
    · rw [sq.fac_left_assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, sq.fac_right_assoc, pullback.lift_fst]
  obtain ⟨s, -, hs, -⟩ := InfinityCat.exists_section_homotopy_over π fun _ ↦
    hπt _ (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨s ≫ σ, by rw [Category.assoc, ← hπq, reassoc_of% hs], ?_, ?_⟩
  · obtain ⟨G, hG₀, hG₁, hG, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms hπt
      (⊥ : X.Subcomplex).ι (f ≫ s) r (SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.elim)
      (by rw [Category.assoc, hs, Category.comp_id, hrπ])
    refine ⟨G ≫ σ, by rw [reassoc_of% hG₀], by rw [reassoc_of% hG₁, hrσ], ?_⟩
    rw [Category.assoc, ← hπq, reassoc_of% hG, reassoc_of% hs, hf]
  · have hsh : (s ≫ h) ≫ target q = 𝟙 Y := by rw [Category.assoc]; exact hs
    obtain ⟨G, hG₀, hG₁, hG, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms
      hq.rlp_monomorphisms_target (⊥ : Y.Subcomplex).ι (VerticalPath.refl q) (s ≫ h)
      (SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.elim) (by rw [refl_target, hsh])
    refine ⟨G ≫ source q, by rw [reassoc_of% hG₀, refl_source],
      by rw [reassoc_of% hG₁, Category.assoc, hσh], ?_⟩
    rw [Category.assoc, source_comp, ← target_comp, reassoc_of% hG, refl_target_assoc]

end leftFibrations

end SSet
