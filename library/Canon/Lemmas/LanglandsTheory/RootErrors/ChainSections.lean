import Canon.Lemmas.LanglandsTheory.ChainSections.Agreeing
import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsTheory.Tori.ModelSections.DiscPuncture
import Canon.Lemmas.LanglandsStatement.RootedPointFixtures
import Canon.Lemmas.LanglandsStatement.UnpuncturedDisc
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The lattices of the chain of trivial bundles

On the chain of trivial bundles over a smooth projective curve the adjoint sections around some
points are free over the functions there on the vectors of the Lie algebra, and they embed in the
sections off the points.  So two of them agree exactly when they are equal, whatever the nodes: the
agreeing pairs of the two lattices, which are one lattice, are the diagonal and not all pairs.

## Main results

* `LanglandsTheory.ChainSections.restrictSections_offPoints_injective`
* `LanglandsTheory.ChainSections.mem_agreeing_trivialPoint_iff_eq`
* `LanglandsTheory.ChainSections.agreeing_trivialPoint_ne_top`
* `LanglandsTheory.ChainSections.exists_run_agreeing_ne_top`: a run of one step on the projective
  line for the multiplicative group.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  InfinityCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.ChainSections

open LanglandsStatement FactorisationOperation ChainPoint.Sanity

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w})
  (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)
  {L : Set (Label ρ)} {n n' : ChainNode ρ}

/-- Sections around points are sections off them. -/
theorem restrictSections_offPoints_injective :
    Function.Injective (restrictSections (A := trivialPoint (G := hopfGroup k H) ρ x hx)
      (n'.around_le_offPoints L)) := by
  let A := trivialPoint (G := hopfGroup k H) ρ x hx
  let f := ChainNode.discHom A.disjoint (n'.around_le_offPoints L)
  let γ : (A.torsor (n'.around L)).tot ⟶ hopfGroup k H := snd _ _
  let γ' : (A.torsor (n'.offPoints L)).tot ⟶ hopfGroup k H := snd _ _
  let b := Module.finBasis k (adjointComodule k H)
  have hf : Function.Injective (PuncturedDiscData.functionsFunctor.map f).hom :=
    pierce_injective ((n'.around L).disc A.points)
  have hγ := DiscSections.act_snd_trivialTorsor (H := H) (D := (n'.around L).disc A.points)
  have hγ' := DiscSections.act_snd_trivialTorsor (H := H) (D := (n'.offPoints L).disc A.points)
  intro s t hst
  obtain ⟨c, rfl⟩ := (DiscSections.bijective_linearCombination_frameSection γ hγ b).2 s
  obtain ⟨d, rfl⟩ := (DiscSections.bijective_linearCombination_frameSection γ hγ b).2 t
  dsimp only at hst
  have key : ∀ e : Fin _ → PuncturedDiscData.functionsFunctor.obj ((n'.around L).disc A.points),
      restrictSections (A := A) (n'.around_le_offPoints L)
          (∑ i, e i • DiscSections.frameSection γ hγ (b i)) =
        ∑ i, (PuncturedDiscData.functionsFunctor.map f).hom (e i) •
          DiscSections.frameSection γ' hγ' (b i) := fun e => by
    change LanglandsStatement.DiscSections.pullback f (A.restrict (n'.around_le_offPoints L))
      (∑ i, e i • DiscSections.frameSection γ hγ (b i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ,
      DiscSections.pullback_frameSection γ hγ (A.restrict (n'.around_le_offPoints L)) hγ'
        (lift_snd _ _) (b i)]
    rfl
  rw [key, key] at hst
  have h := (DiscSections.bijective_linearCombination_frameSection γ' hγ' b).1 hst
  exact congrArg (fun e => ∑ i, e i • DiscSections.frameSection γ hγ (b i))
    (funext fun i => hf (congrFun h i))

/-- **On the chain of trivial bundles the agreeing pairs are the diagonal**, for any group and any
modifications of the two nodes. -/
theorem mem_agreeing_trivialPoint_iff_eq (h : ChainNode.AgreesOff n n' L)
    (s t : (trivialPoint (G := hopfGroup k H) ρ x hx).SectionsOn L n') :
    (s, t) ∈ (trivialPoint (G := hopfGroup k H) ρ x hx).agreeing (n := n) (n' := n') h ↔
      s = t := by
  refine ⟨fun hm => restrictSections_offPoints_injective ρ x hx hm, ?_⟩
  rintro rfl
  exact diag_mem_agreeing_trivialPoint ρ x hx h s

/-- Around a non-empty set of points, for a group of positive dimension over a non-zero algebra,
not all pairs agree. -/
theorem agreeing_trivialPoint_ne_top [Nontrivial R] [Nontrivial (adjointComodule k H)]
    (h : ChainNode.AgreesOff n n' L) (hL : L.Nonempty) :
    (trivialPoint (G := hopfGroup k H) ρ x hx).agreeing (n := n) (n' := n') h ≠ ⊤ := fun e => by
  let A := trivialPoint (G := hopfGroup k H) ρ x hx
  have hp : (A.discOn L).points.Nonempty :=
    hL.elim fun i hi => ⟨x i, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩⟩
  have he : (A.discOn L).punctured = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi
  have : Nontrivial (A.discOn L).algebra := inferInstanceAs (Nontrivial R)
  have := UnpuncturedDisc.nontrivial_functions (D := A.discOn L) he hp
  let b := Module.finBasis k (adjointComodule k H)
  let B := DiscSections.frameBasis (D := A.discOn L) (P := A.torsor (n'.around L)) (snd _ _)
    DiscSections.act_snd_trivialTorsor b
  have : Nonempty (Fin (Module.finrank k (adjointComodule k H))) :=
    ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨i⟩ := this
  exact B.ne_zero i ((mem_agreeing_trivialPoint_iff_eq ρ x hx h (B i) 0).1
    (e.symm ▸ Submodule.mem_top))

/-- The multiplicative group has a tangent vector other than zero at the identity. -/
theorem nontrivial_adjointComodule_multiplicative (K : Type u) [Field K] :
    Nontrivial (adjointComodule K (LaurentPolynomial K)) := by
  let ξ : PointDerivation K (LaurentPolynomial K) :=
    PointDerivation.mk (Finsupp.linearCombination K (fun m : ℤ => (m : K)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap) fun a b => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [add_mul, map_add, hy, hz]; ring
    | single m c =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz => simp only [mul_add, map_add, hy, hz]; ring
      | single l d =>
        rw [AddMonoidAlgebra.single_mul_single]
        simp [-LaurentPolynomial.single_eq_C_mul_T]
        ring
  refine nontrivial_of_ne (show adjointComodule K (LaurentPolynomial K) from ξ) 0 fun e => ?_
  have := congrArg (fun ζ => PointDerivation.toForm K _ ζ (LaurentPolynomial.T 1))
    (show ξ = 0 from e)
  simp [ξ, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T] at this

/-- Over an algebraically closed field a run of one step of trivial bundles for the multiplicative
group on the projective line has two lattices that do not agree in all pairs. -/
theorem exists_run_agreeing_ne_top (K : Type u) [Field K] [IsAlgClosed K] :
    ∃ (X : Over (Spec (CommRingCat.of K))) (_ : IsProper X.hom)
      (A : ChainPoint.{u, w} X (hopfGroup K (LaurentPolynomial K))) (D : RootSet A.operation),
      A.agreeing D.agreesOff_before_after ≠ ⊤ := by
  have := AlgebraicGeometry.projectiveLine.isSmoothProjectiveCurve_hom K
  have := DiscSections.flat_hopfGroup K (LaurentPolynomial K)
  have := DiscSections.locallyOfFinitePresentation_hopfGroup K (LaurentPolynomial K)
  have := nontrivial_adjointComodule_multiplicative K
  obtain ⟨y, hy⟩ := AlgebraicGeometry.projectiveLine.nonempty_closedPoints K
  let p : testScheme (CommAlgCat.of K K) ⟶ projectiveLine K :=
    Over.homMk (pointOfClosedPoint (projectiveLine K).hom y hy)
      ((pointOfClosedPoint_comp _ _ _).trans (Spec.map_id _).symm)
  let D := RootedPointFixtures.pairRun.{w} {0} ⟨0, rfl⟩
  refine ⟨projectiveLine K, inferInstance,
    trivialPoint pairConv (fun _ => p) (fun _ _ h => absurd trivial h), D,
    agreeing_trivialPoint_ne_top pairConv (fun _ => p) (fun _ _ h => absurd trivial h)
      D.agreesOff_before_after ?_⟩
  exact ⟨_, (0 : Fin 2), rfl, ⟨rfl, (0 : Fin 1), rfl⟩⟩

end LanglandsTheory.ChainSections

end
