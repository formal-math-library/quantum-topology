import Canon.Lemmas.LanglandsTheory.RunDetExamples.SeriesRun
import Canon.Lemmas.FurtherNotions.CrossChains.TorusAction

/-!
# The relative determinant of a step under diagonal matrices

On a smooth projective curve let one step at a point glue the trivial `SL₂`-bundle to itself by
`diag(t, t⁻¹)`.  Then `diag(c, c⁻¹)` acts on the chain, and it multiplies the relative determinant
of the step by `c⁸`: on the two quotients of rank two it multiplies by `c⁻²` before the step and by
`c²` after it.

## Main results

* `FurtherNotions.CrossChains.exists_isRunPushed_iff`
-/

noncomputable section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  WithConv HopfAlgebra InfinityCat
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FurtherNotions.CrossChains

open LanglandsStatement FactorisationOperation RelativeDet SatakeTheory LanglandsTheory
open LanglandsTheory.DiscSections LanglandsTheory.RunDetExamples

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  [Flat (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  [LocallyOfFinitePresentation (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  (u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ)

/-- The coefficients of `e, h, f` are multiplied by `c⁻², 1, c²`. -/
theorem repr_pushSections_torusHom (c : kˣ) {L : Set (Label oneStep.{w})}
    {n : ChainNode oneStep.{w}} (hL : L.Nonempty)
    (h : n.around L ≤ (n.around L).lift (𝟙 oneStep)) (v : (sl2Chain u).SectionsOn L n) (i : Fin 3) :
    (stepBasis u L n).repr (ChainPoint.pushSections (torusHom u c) (L := L) (L' := L) (n := n)
        (n' := n) h v) i =
      (stepBasis u L n).repr v i * PuncturedDiscData.baseHom ((sl2Chain u).discOn L)
        (![(↑c⁻¹ : k) ^ 2, 1, (c : k) ^ 2] i) := by
  let D := (sl2Chain u).discOn L
  let f : D ⟶ D := ChainPoint.pushDiscHom (torusHom u c) (L := L) (L' := L) h.1
  let e : SchemeTorsor.MapOver (functionsTestHom X f) ((sl2Chain u).torsor (n.around L))
      ((sl2Chain u).torsor (n.around L)) :=
    ChainPoint.pushTorsor (torusHom u c) (L := L) (L' := L) (n := n) (n' := n) h
  have hf : (PuncturedDiscData.functionsFunctor.map f).hom ((stepBasis u L n).repr v i) =
      (stepBasis u L n).repr v i := by
    rw [show f = 𝟙 D from PuncturedDiscData.Hom.ext rfl, CategoryTheory.Functor.map_id]
    rfl
  refine (repr_pullback (sl2Basis k) (D := D) (D' := D) (P := (sl2Chain u).torsor (n.around L))
    (P' := (sl2Chain u).torsor (n.around L)) (γ := snd _ _) act_snd_trivialTorsor (γ' := snd _ _)
    act_snd_trivialTorsor f e
    (fun i => PuncturedDiscData.baseHom D (![(↑c⁻¹ : k) ^ 2, 1, (c : k) ^ 2] i)) (fun i => ?_)
    v i).trans (congrArg (· * _) hf)
  refine Eq.trans ?_ (pushSections_torusHom u c (L := L) (L' := L) (n := n) (n' := n) hL h i)
  exact congrArg (ChainPoint.pushSections (torusHom u c) (L := L) (L' := L) (n := n)
    (n' := n) h) (frameBasis_apply (D := D) (P := (sl2Chain u).torsor (n.around L)) (snd _ _)
      act_snd_trivialTorsor _ i).symm

/-- Clearing the scalars. -/
theorem smul_eq_smul_iff_eq_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b c d : R} (h : d * c = 1) (ha : a = d ^ 2) (hb : b = c ^ 2) {ω ζ : M} :
    a ^ 2 • ζ = b ^ 2 • ω ↔ ζ = c ^ 8 • ω := by
  subst ha hb
  have h' : (d ^ 2) ^ 2 * c ^ 8 = (c ^ 2) ^ 2 := by
    rw [show (d ^ 2) ^ 2 * c ^ 8 = (d * c) ^ 4 * (c ^ 2) ^ 2 by ring, h, one_pow, one_mul]
  refine ⟨fun e => ?_, fun e => by rw [e, smul_smul, h']⟩
  calc ζ = (d * c) ^ 4 • ζ := by rw [h, one_pow, one_smul]
    _ = c ^ 4 • (d ^ 2) ^ 2 • ζ := by rw [smul_smul]; ring_nf
    _ = c ^ 8 • ω := by rw [e, smul_smul]; ring_nf

/-- **The pullback of the relative determinant of the step along `diag(c, c⁻¹)`** is multiplication
by `c⁸`. -/
theorem exists_isRunPushed_iff [IsAlgClosed k] (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ,
      Module.finrank (sl2Chain u).algebra ((sl2Chain u).RunDet (chainRun x u)) = 1 ∧
        ∀ (c : kˣ) (hD : RootSet.IsComap (torusHom u c).operation (chainRun x u) (chainRun x u))
          (ω ζ : (sl2Chain u).RunDet (chainRun x u)),
            ChainPoint.IsRunPushed (torusHom u c) hD ω ζ ↔
              ζ = (show (sl2Chain u).algebra from (c : k)) ^ 8 • ω := by
  obtain ⟨u, φ, hC, hJ, hΓ⟩ := exists_loop_agreeing.{w} x
  have hU : (Set.univ : Set (Label oneStep.{w})).Nonempty := ⟨(0 : Fin 1), trivial⟩
  refine ⟨u, (exists_commonLattice_and_finrank_runDet (A := sl2Chain u) (Field.toIsField k)
      (D := chainRun x u) labels_stepRun φ hC hJ
      (stepBasis u Set.univ (chainRun x u).before) (stepBasis u Set.univ (chainRun x u).after)
      (hΓ inputs_stepRun.1 inputs_stepRun.2)).2, fun c hD ω ζ => ?_⟩
  have hc (i : Fin 3) :
      ((![c⁻¹ ^ 2, 1, c ^ 2] i : kˣ) : k) = ![(↑c⁻¹ : k) ^ 2, 1, (c : k) ^ 2] i := by
    fin_cases i <;> simp
  refine (isRunPushed_diagonal_iff (A := sl2Chain u) (Field.toIsField k)
      (D := chainRun x u) labels_stepRun φ hC hJ
      (stepBasis u Set.univ (chainRun x u).before) (stepBasis u Set.univ (chainRun x u).after)
      (hΓ inputs_stepRun.1 inputs_stepRun.2) (torusHom u c) (fun _ => rfl) hD
      (c := (![c⁻¹ ^ 2, 1, c ^ 2] : Fin 3 → kˣ))
      (fun h v i => (repr_pushSections_torusHom u c hU h v i).trans ?_)
      (fun h v i => (repr_pushSections_torusHom u c hU h v i).trans ?_)).trans
    (smul_eq_smul_iff_eq_smul (R := (sl2Chain u).algebra) (d := (↑c⁻¹ : k)) c.inv_mul (hc 0) (hc 2))
  · exact congrArg (fun r => _ * PuncturedDiscData.baseHom _ r) (hc i).symm
  · exact congrArg (fun r => _ * PuncturedDiscData.baseHom _ r) (hc i).symm

end FurtherNotions.CrossChains

end
