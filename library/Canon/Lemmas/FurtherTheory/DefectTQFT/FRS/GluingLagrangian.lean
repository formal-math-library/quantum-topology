/-
The Lagrangian subspaces of the two ends of the gluing cobordism of a cut world sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.FoldedData
import Canon.Lemmas.FurtherTheory.DefectTQFT.FRS.GluingLaw
import Canon.Lemmas.FurtherTheory.FRSGluing.DoublePiecesExist
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Circle
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Interval

/-!
# The Lagrangian subspaces of a gluing cobordism

The double of a cut world sheet has the Lagrangian subspace that is pulled back from the double of
the old sheet through the gluing cobordism.

## Main results

* `FurtherTheory.FRSGluing.lagrangian_eq_of_isFoldedData_interval`: sheets cut along an interval.
* `FurtherTheory.FRSGluing.lagrangian_eq_of_isFoldedData_circle`: sheets cut along a circle.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Set
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere
open TensorCat
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

section Pieces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {ι : Type} {f : ι → S2 → T.surface.carrier} {ε : ℝ}

/-- Let the source of a gluing cobordism consist of hemispheres and of what is left of the target
off some circles, and let `glue` keep what is left.  If the classes that agree off the circles with
a class of the Lagrangian subspace of the target lie in the Lagrangian subspace of the source, then
this is the one that is pulled back through the cobordism. -/
theorem lagrangian_eq_pullLagrangian (h : IsFoldedCobordism P glue N)
    (K : CutPieces (M := T.surface) f ε S.surface)
    (hrest : ∀ s ∉ equators f, K.rest s ∉ P.openCaps ∧ glue (K.rest s) = s)
    (hK : ∀ y ∈ T.lagrangian, ∀ x, singularCohomologyB.map ℝ ℝ 1 K.restMap x =
      singularCohomologyB.map ℝ ℝ 1 (offCircles f) y → x ∈ S.lagrangian) :
    S.lagrangian = N.toBordismB.pullLagrangian T.lagrangian := by
  have hle : N.toBordismB.pullLagrangian T.lagrangian ≤ S.lagrangian := fun x hx => by
    obtain ⟨g, hg, y, hy, e⟩ := exists_restrict_of_mem_pullLagrangian h _ hx
    let r : C(↥(equators f)ᶜ, (P.openCapsᶜ : Set S.surface.carrier)) :=
      ⟨fun s => ⟨K.rest s, (hrest s s.2).1⟩, K.restMap.continuous.subtype_mk _⟩
    have e1 : g.comp r = offCircles f :=
      ContinuousMap.ext fun s => (hg _).trans (hrest s s.2).2
    refine hK y hy x ?_
    rw [← e1, singularCohomologyB.map_comp, LinearMap.comp_apply, e, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp]
    rfl
  obtain ⟨β, hβ, hβL⟩ := S.isLagrangian
  obtain ⟨β', hβ', hβL'⟩ := T.isLagrangian
  exact le_antisymm ((N.toBordismB.isLagrangianB_pullLagrangian hβ hβ' hβL').2 _ hle hβL.1) hle

end Pieces

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ} {θ : 𝟭 C ≅ 𝟭 C}

omit [RightRigidCategory C] in
/-- What is left of a double keeps its sheet. -/
theorem sign_snd_sheetPoint_incl {Y : WorldSheet k A} {D : Double X} {D' : Double Y}
    {s : D.surface.surface.carrier} {y : Y.carrier}
    (h : y ∈ (𝓡∂ 2).boundary Y.carrier ↔ (D.incl s).1 ∈ (𝓡∂ 2).boundary X.carrier) :
    SignType.sign (sheetPoint D' y (D.incl s).2).2 = SignType.sign (D.incl s).2 := by
  show SignType.sign (Real.sign (D.incl s).2 * √(D'.height y)) = _
  rcases eq_or_ne (D.incl s).2 0 with h0 | h0
  · simp [h0]
  · have hpos : 0 < √(D'.height y) := Real.sqrt_pos.2 <|
      lt_of_le_of_ne (D'.isBoundaryDefining.nonneg y) fun e => h0 ?_
    · rw [sign_mul, sign_pos hpos, mul_one, sign_eq_coe_sign]
      rcases lt_or_gt_of_ne h0 with h1 | h1 <;> simp [h1]
    · have h1 : D.height (D.incl s).1 = 0 := (D.isBoundaryDefining.eq_zero_iff _).2
        (h.1 ((D'.isBoundaryDefining.eq_zero_iff _).1 e.symm))
      have h2 := (isDoubling_double D).incl_level s
      rw [h1] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 h2

/-- **The double of a sheet cut along an interval has the Lagrangian subspace that is pulled back
through its gluing cobordism.** -/
theorem lagrangian_eq_of_isFoldedData_interval {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    {Y : IntervalCut X f ε M N U U' ψ ψ'} {e : U ≅ U'ᘁ} {D : Double X} {D' : Double Y.sheet}
    {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (h : Y.IsFoldedData θ e D D' P glue) {W : DecoratedCobordism D'.surface D.surface}
    (hW : IsFoldedCobordism P glue W) :
    D'.surface.lagrangian = W.toBordismB.pullLagrangian D.surface.lagrangian := by
  obtain ⟨F, K, hK⟩ := exists_isIntervalPieces Y D D'
  obtain ⟨hn, hcap, -, -, hglue⟩ := h
  refine lagrangian_eq_pullLagrangian hW K (fun s hs => ?_) fun y hy x hx => hK.mem_lagrangian hy hx
  have hx := hK.notMem hs
  have hr := hK.rest s hs
  have hopen : K.rest s ∉ P.openCaps := fun hin => by
    simp only [ArcPairs.openCaps, mem_iUnion] at hin
    obtain ⟨i, b, p, ⟨hp, hp0⟩, e⟩ := hin
    obtain rfl : i = Fin.cast hn.symm 0 := Fin.ext (by have := i.2; simp; omega)
    have e1 := congrArg Prod.fst ((hcap b p hp).symm.trans ((congrArg D'.incl e).trans hr))
    have hside : 0 ≤ side b * p.2.2 := hp.2
    have hd : (p.1, p.2.2) ∈ discCap ε b := by
      refine ⟨?_, lt_of_lt_of_le (neg_neg_iff_pos.2 K.width.1) hside⟩
      show p.1 ^ 2 + p.2.2 ^ 2 ≤ 1
      have h1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
      nlinarith [sq_nonneg p.2.1]
    exact not_lt.2 hside ((Y.overlap _ hx b _ hd).1 e1.symm).1
  obtain ⟨h1, h2⟩ := hglue _ hopen _ hx (congrArg Prod.fst hr)
  refine ⟨hopen, D.injective_incl ((incl_eq_sheetPoint D h1 (h2.trans ?_)).trans
    (incl_eq_sheetPoint D rfl rfl).symm)⟩
  rw [hr]
  exact sign_snd_sheetPoint_incl (Y.rest_smooth _ hx).2.2

/-- **The double of a sheet cut along a circle has the Lagrangian subspace that is pulled back
through its gluing cobordism.** -/
theorem lagrangian_eq_of_isFoldedData_circle {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} {Y : CircleCut X f ε i j i' j' φ φ'}
    {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {D : Double X} {D' : Double Y.sheet}
    {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (h : Y.IsFoldedData θ e e' D D' P glue) {W : DecoratedCobordism D'.surface D.surface}
    (hW : IsFoldedCobordism P glue W) :
    D'.surface.lagrangian = W.toBordismB.pullLagrangian D.surface.lagrangian := by
  obtain ⟨F, K, hK⟩ := exists_isCirclePieces Y D D'
  obtain ⟨hn, hcap, -, -, -, hglue⟩ := h
  refine lagrangian_eq_pullLagrangian hW K (fun s hs => ?_) fun y hy x hx => hK.mem_lagrangian hy hx
  have hx := hK.notMem hs
  have hr := hK.rest s hs
  have hoff : ∀ b p, p ∈ hemisphere b → Y.cap b p ≠ Y.rest (D.incl s).1 := fun b p hp e1 =>
    not_lt.2 hp.2 ((Y.overlap _ hx b _
      ⟨hp.1, lt_of_lt_of_le (neg_neg_iff_pos.2 K.width.1) hp.2⟩).1 e1.symm).1
  have hopen : K.rest s ∉ P.openCaps := fun hin => by
    simp only [ArcPairs.openCaps, mem_iUnion] at hin
    obtain ⟨l, b, p, ⟨hp, -⟩, e1⟩ := hin
    have e2 := congrArg Prod.fst ((congrArg D'.incl e1).trans hr)
    obtain ⟨l, rfl⟩ : ∃ l', l = Fin.cast hn.symm l' := ⟨Fin.cast hn l, rfl⟩
    fin_cases l
    · exact hoff b p hp ((congrArg Prod.fst (hcap b p hp).1).symm.trans e2)
    · exact hoff b (p.1, -p.2.1, p.2.2) ⟨by
        show p.1 ^ 2 + (-p.2.1) ^ 2 + p.2.2 ^ 2 = 1
        rw [neg_sq]
        exact hp.1, hp.2⟩ ((congrArg Prod.fst (hcap b p hp).2).symm.trans e2)
  obtain ⟨h1, h2⟩ := hglue _ hopen _ hx (congrArg Prod.fst hr)
  refine ⟨hopen, D.injective_incl ((incl_eq_sheetPoint D h1 (h2.trans ?_)).trans
    (incl_eq_sheetPoint D rfl rfl).symm)⟩
  rw [hr]
  exact sign_snd_sheetPoint_incl (Y.rest_smooth _ hx).2.2

end FurtherTheory.FRSGluing

end
