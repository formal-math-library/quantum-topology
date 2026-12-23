/-
The instanton complex of the three-torus with a perturbation.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusGrading
import Canon.Lemmas.FurtherNotions.InstantonFloer.Invariance
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Perturbed
import Canon.Lemmas.FurtherNotions.InstantonFloer.TorusHomology

/-!
# The three-torus with a perturbation

Without perturbation the instanton complex of the three-torus has two odd generators, and all other
data give the same homology.  The functions of two linked tubes make a generator even.  So for such
a perturbation the differential is not zero.

## Main results

* `FurtherNotions.InstantonFloer.parityPart_threeTorus_eq_bot`: the homology is odd, for all data.
* `FurtherNotions.InstantonFloer.finrank_homology_threeTorus`: its dimension, for all data.
* `FurtherNotions.InstantonFloer.exists_count_ne_zero`: a number of trajectories which is not zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module InstantonWeb GaugeAnalysis InstantonFloer.Admissible
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official
open GaugeAnalysis.TwistedTorus (dualCircle circleConnection circleLift isOriented_atlas
  isConnection_zero isTransverseCurve_dualCircle)
open InstantonFloer.Admissible.TorusModel (atlas metric Torus crossTorus)

noncomputable section

namespace FurtherNotions.InstantonFloer

section

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}

/-- Orientation data with a given representative of one generator. -/
theorem exists_rep_eq [I.Boundaryless] (ξ : UnitField a.metric) (c : a.toWebData.CriticalPoint) :
    ∃ d : OrientationData a, d.rep (Quot.mk _ c) = c.1 := by
  classical
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have h (c : a.toWebData.CriticalPoint) := Official.exists_isFraming_endOperator a.isOriented
    (fun i => (a.isPositive i).1) ξ (π := a.perturbation) (L := c.1.spin) c.1.isConnection
  let r (x : a.CriticalClass) : {c' : a.toWebData.CriticalPoint // Quot.mk _ c' = x} :=
    if hx : Quot.mk _ c = x then ⟨c, hx⟩ else ⟨x.out, x.out_eq⟩
  have hr : (r (Quot.mk _ c)).1 = c := congrArg Subtype.val (dif_pos rfl)
  exact ⟨⟨ξ, r, fun x => Quot.mk _ ⟨_, (h _).choose_spec⟩⟩, congrArg Subtype.val hr⟩

/-- Where the differential is zero, each generator gives a class of its degree which is not zero. -/
theorem parityPart_ne_bot {d : OrientationData a} (h : d.differential = 0)
    {ε : a.CriticalClass → ZMod 2} (hε : IsCanonicalParity d ε) (x : a.CriticalClass) :
    d.parityPart (ε x) ≠ ⊥ := by
  intro h0
  have h1 : Finsupp.single x (1 : ℂ) ∈ LinearMap.ker d.differential := by
    rw [h, LinearMap.ker_zero]
    trivial
  have h2 : (boundariesIn d.differential).mkQ ⟨_, h1⟩ ∈ d.parityPart (ε x) :=
    ⟨⟨_, h1⟩, Finsupp.single_mem_supported ℂ _ ⟨ε, hε, rfl⟩, rfl⟩
  rw [h0, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
  obtain ⟨v, hv⟩ := h2
  exact one_ne_zero (Finsupp.single_eq_zero.1 (hv.symm.trans (LinearMap.congr_fun h v)))

end

/-- The homology without perturbation has no even part. -/
theorem parityPart_torus_eq_bot {h : IsGoodUpTo metric ([] : Perturbation atlas univ dualCircle) 5}
    (d : OrientationData (TorusModel.data h)) : d.parityPart 0 = ⊥ := by
  have h1 : {x | ∃ ε, IsCanonicalParity d ε ∧ ε x = 0} = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨ε, hε, hx⟩ => by
      rw [TorusModel.eq_one_of_isCanonicalParity hε] at hx
      exact one_ne_zero hx
  rw [OrientationData.parityPart, h1, Finsupp.supported_empty, classesIn]
  simp

section All

variable {a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle} (d : OrientationData a)

/-- All data on the three-torus give the homology without perturbation. -/
private theorem exists_equiv_torus :
    ∃ (d' : OrientationData (TorusModel.data (TorusClasses.isGoodUpTo_nil 5)))
      (L : d.homology ≃ₗ[ℂ] d'.homology), ∀ p x, L x ∈ d'.parityPart p ↔ x ∈ d.parityPart p :=
  have ⟨d', _⟩ := exists_rep_eq (a := TorusModel.data (TorusClasses.isGoodUpTo_nil 5))
    TorusParity.axisField (TorusModel.criticalPoint _ true)
  ⟨d', d.exists_equiv_homology d' _root_.InstantonFloer.Closed.torusModel⟩

/-- **The instanton homology of the three-torus is odd**, for all data. -/
theorem parityPart_threeTorus_eq_bot : d.parityPart 0 = ⊥ := by
  obtain ⟨d', L, hL⟩ := exists_equiv_torus d
  exact eq_bot_iff.2 fun v hv =>
    L.map_eq_zero_iff.1 ((parityPart_torus_eq_bot d').le ((hL 0 v).2 hv))

/-- **The instanton homology of the three-torus** has dimension two, for all data. -/
theorem finrank_homology_threeTorus : finrank ℂ d.homology = 2 :=
  have ⟨d', L, _⟩ := exists_equiv_torus d
  L.finrank_eq.trans (finrank_homology_torus d')

end All

/-- The flat three-torus with a coordinate circle and a perturbation. -/
abbrev perturbedTorus {π : Perturbation atlas univ dualCircle} (h : IsGoodUpTo metric π 5) :
    FloerData (Manifold.FlatTorus.orientation 3) dualCircle :=
  { TorusModel.data (TorusClasses.isGoodUpTo_nil 5) with perturbation := π, isGood := h }

/-- **The flat connection is even** for some perturbation. -/
theorem exists_isCanonicalParity_eq_zero :
    ∃ (π : Perturbation atlas univ dualCircle) (h : IsGoodUpTo metric π 5)
      (d : OrientationData (perturbedTorus h)) (ε : (perturbedTorus h).CriticalClass → ZMod 2)
      (x : (perturbedTorus h).CriticalClass), IsCanonicalParity d ε ∧ ε x = 0 := by
  have hA (i : atlas.Index) : Convex ℝ (atlas.domain i) := convex_ball _ _
  obtain ⟨π, S, hπ, hS, h0, hm⟩ := LinkedTubes.exists_isGoodUpTo_isSliceFlow hA 5
  let c : (perturbedTorus hπ).toWebData.CriticalPoint := ⟨circleConnection, h0⟩
  obtain ⟨d, hd⟩ := exists_rep_eq (a := perturbedTorus hπ) TorusParity.axisField c
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity d
  refine ⟨π, hπ, d, ε, Quot.mk _ c, hε, ?_⟩
  obtain ⟨θ, hθ, h⟩ := hε (Quot.mk _ c)
  rw [hd] at hθ h
  obtain ⟨δ, n, hn, e⟩ := h.exists
  have h1 := (isSpectralFlow_hessianPath_iff isOriented_atlas hA isConnection_zero hS hθ.1
    isConnection_zero δ n).1 hn
  have hz : toForm (I := 𝓡 3) metric isOriented_atlas hA (0 - 0) = 0 := by
    simpa using toForm_add (I := 𝓡 3) metric isOriented_atlas hA 0 0
  simp only [hz] at h1
  -- the flow over the operator without perturbation
  let F := TorusClasses.quaternions hA
  have h2 : (0 : SliceTerm F).hessian F.isConnection_zero = F.hessian F.isConnection_zero.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  obtain ⟨K, K', hK, hK', -⟩ := id h1
  obtain ⟨L, hL⟩ := (0 : SliceTerm F).exists_isExtension_hessian F.isConnection_zero
  have h3 : IsSliceFlow _ _ _ _ := ⟨K, L, hK, hL, rfl⟩
  have h4 : IsSliceFlow _ _ _ _ := ⟨L, K', hL, hK', rfl⟩
  have h5 := TorusModel.even_of_isSpectralFlow circleLift ((isSpectralFlow_hessianPath_iff
    isOriented_atlas hA isConnection_zero (isTermOf_nil metric isOriented_atlas hA circleLift
      isConnection_zero) hθ.1 isConnection_zero δ _).2 (by simpa only [hz] using h3))
  have h6 := h1.unique (h3.add F.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
    inner_pairSymbol ((QuaternionBundle.isSymmetric_hessian _).sub
      (LinearMap.IsSymmetric.id.smul (conj_trivial δ))) (SliceTerm.isSymmetric_hessian _)
        (SliceTerm.isSymmetric_hessian _) h4)
  rw [h2] at h4
  rw [e, h6, hm _ h4, ZMod.intCast_zmod_eq_zero_iff_dvd _ 2]
  have := h5.two_dvd
  omega

/-- **A number of trajectories which is not zero**: for some data on the three-torus, trajectories
run from a generator to another one, and none runs back. -/
theorem exists_count_ne_zero :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a)
      (x y : a.CriticalClass), d.count x y ≠ 0 ∧ d.trajectories y x 1 = ∅ := by
  obtain ⟨π, h, d, ε, x, hε, hx⟩ := exists_isCanonicalParity_eq_zero
  have h1 : d.differential ≠ 0 := fun h1 =>
    parityPart_ne_bot h1 hε x (by rw [hx, parityPart_threeTorus_eq_bot])
  obtain ⟨x, y, hxy⟩ : ∃ x y, d.count x y ≠ 0 := by
    by_contra! h2
    refine h1 (Finsupp.lhom_ext fun x z => ?_)
    simp [OrientationData.differential, operatorOfMatrix, h2]
  refine ⟨_, d, x, y, hxy, not_nonempty_iff_eq_empty.1 fun h2 => ?_⟩
  obtain ⟨δ, hδ⟩ := d.exists_degree_eq_sub isTransverseCurve_dualCircle
  have h3 := hδ _ _ _ h2
  have h4 := hδ x y 1 (nonempty_iff_ne_empty.2 fun h4 => hxy (by
    simp [OrientationData.count, OrientationData.signedCount,
      _root_.InstantonFloer.Closed.signedSum, h4]))
  rw [h4, Int.cast_one] at h3
  have h5 : (2 : ZMod 8) = 0 := by linear_combination h3
  exact absurd h5 (by decide)

end FurtherNotions.InstantonFloer
