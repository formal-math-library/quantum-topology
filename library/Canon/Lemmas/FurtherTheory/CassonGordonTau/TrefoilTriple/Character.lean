/-
The character of order two and the degree of the half-turn bundle.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.FlowCriterion
import Canon.Lemmas.CassonGordon.Bordism.TorsionTarget
import Canon.Lemmas.CassonGordon.Trefoil.Character
import Canon.Lemmas.FurtherTheory.CassonGordonTau.TrefoilTriple.Bundle

/-!
# The character and the degree of the half-turn bundle

The labels of the cover by the 3-torus give the character, the first component, and twice the
time gives the degree.  The symmetry keeps both, and along the flow the character takes the value
one while the time stands still.

## Main results

* `FurtherTheory.CassonGordonTau.Triple.linearCombination_mirror`.
* `FurtherTheory.CassonGordonTau.Triple.pairCochain_track`.
* `FurtherTheory.CassonGordonTau.Triple.exists_bundleCharacter_eq_one`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology
open Knot.IsZeroSurgeryOfLift SingularHomology
open Knot.CassonGordon (IsCocycleCover)
open Knot.CassonGordon.Hex (circleCochain_mem)
open Knot.IsTwistedIntersectionMatrix (trackSimplex)
open scoped Real
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace FurtherTheory.CassonGordonTau.Triple

/-- The projection onto the bundle as a continuous map. -/
def bundleProjection : C(FlatTorus 3, Bundle) := ⟨toBundle, contMDiff_toBundle.continuous⟩

theorem isQuotientCoveringMap_bundleProjection :
    IsQuotientCoveringMap bundleProjection (Multiplicative Deck) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem exists_bundleLabel : ∃ (c : singularCochain Bundle Deck 1) (b : FlatTorus 3 → Deck),
    IsCocycleCover c bundleProjection b ∧
      ∀ (g : Multiplicative Deck) q, b (g • q) = g.toAdd + b q :=
  _root_.CassonGordon.exists_isCocycleCover_quotient isQuotientCoveringMap_bundleProjection

/-- The cochain of the labels of the cover. -/
def bundleCochain : singularCochain Bundle Deck 1 := Classical.choose exists_bundleLabel

/-- The labels of the cover. -/
def bundleLabel : FlatTorus 3 → Deck := Classical.choose (Classical.choose_spec exists_bundleLabel)

theorem isCocycleCover_bundleLabel :
    IsCocycleCover bundleCochain bundleProjection bundleLabel :=
  (Classical.choose_spec (Classical.choose_spec exists_bundleLabel)).1

theorem bundleLabel_deck (g : Deck) (q : FlatTorus 3) :
    bundleLabel (deck g q) = g + bundleLabel q :=
  (Classical.choose_spec (Classical.choose_spec exists_bundleLabel)).2 (Multiplicative.ofAdd g) q

theorem bundleCochain_mem : bundleCochain ∈ singularCocyclesB ℤ Bundle Deck 1 :=
  Knot.CassonGordon.mem_singularCocycles_of_increase (b := bundleLabel)
    isQuotientCoveringMap_bundleProjection fun e => by
      rw [← isCocycleCover_bundleLabel.edge e, add_sub_cancel_left]

/-- **Twice the time, on the circle.** -/
def bundlePhase : C(Bundle, Circle) where
  toFun := Quotient.lift (fun q : FlatTorus 3 => AddCircle.toCircle (2 • q 2)) fun q q'
      ⟨g, hg⟩ => by
    show AddCircle.toCircle (2 • q 2) = AddCircle.toCircle (2 • q' 2)
    subst hg
    show AddCircle.toCircle (2 • (q' 2 + half g.toAdd.2)) = _
    rw [nsmul_add, two_nsmul_half, add_zero]
  continuous_toFun := Continuous.quotient_lift (show Continuous
      fun q : FlatTorus 3 => AddCircle.toCircle (2 • q 2) from AddCircle.continuous_toCircle.comp
        (show Continuous fun q : FlatTorus 3 => 2 • q 2 from (continuous_apply 2).nsmul 2)) _

theorem bundlePhase_toBundle (q : FlatTorus 3) :
    bundlePhase (toBundle q) = AddCircle.toCircle (2 • q 2) := rfl

theorem bundlePhase_mirror (y : Bundle) : bundlePhase (mirror y) = bundlePhase y := by
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  rfl

/-- The cocycle of the character and of `e` times the degree. -/
def bundlePair (e : ℤ) : singularCochain Bundle (ZMod 2 × ℤ) 1 :=
  Knot.CassonGordon.pairCochain (AddMonoidHom.fst (ZMod 2) (ZMod 2)) bundleCochain
    (circleCochain ℤ e) bundlePhase (ContinuousMap.id Bundle)

theorem bundlePair_apply (e : ℤ) (σ : (TopCat.toSSet.obj (TopCat.of Bundle)) _⦋1⦌) :
    bundlePair e σ =
      ((bundleCochain σ).1, circleCochain ℤ e (singularSimplexMap 1 bundlePhase σ)) := by
  show ((bundleCochain _).1, _) = _
  rw [show singularSimplexMap 1 (ContinuousMap.id Bundle) σ = σ from ext_toMap fun _ => rfl,
    ContinuousMap.comp_id]

theorem bundlePair_mem (e : ℤ) : bundlePair e ∈ singularCocyclesB ℤ Bundle (ZMod 2 × ℤ) 1 :=
  Knot.CassonGordon.pairCochain_mem bundleCochain_mem (circleCochain_mem e) _ _

theorem exists_bundleCharacter : ∃ ψ : integralH1 Bundle →+ ZMod 2,
    ∀ c : singularChain Bundle 1, singularChainBoundary Bundle 1 c = 0 →
      ψ (chainClass c) = Finsupp.linearCombination ℤ (fun σ => (bundleCochain σ).1) c :=
  Knot.CassonGordon.exists_hom_chainClass (φ := fun σ => (bundleCochain σ).1)
    (Knot.CassonGordon.mem_singularCocycles_of_increase (b := fun q => (bundleLabel q).1)
      isQuotientCoveringMap_bundleProjection fun e => by
        rw [← Prod.fst_sub, ← isCocycleCover_bundleLabel.edge e, add_sub_cancel_left])

/-- **The character of the bundle.** -/
def bundleCharacter : integralH1 Bundle →+ ZMod 2 := Classical.choose exists_bundleCharacter

theorem bundleCharacter_chainClass {c : singularChain Bundle 1}
    (hc : singularChainBoundary Bundle 1 c = 0) :
    bundleCharacter (chainClass c) =
      Finsupp.linearCombination ℤ (fun σ => (bundleCochain σ).1) c :=
  Classical.choose_spec exists_bundleCharacter c hc

theorem exists_bundleDegree (e : ℤ) : ∃ ψ : integralH1 Bundle →+ ℤ,
    ∀ c : singularChain Bundle 1, singularChainBoundary Bundle 1 c = 0 →
      ψ (chainClass c) = Finsupp.linearCombination ℤ
        (fun σ => circleCochain ℤ e (singularSimplexMap 1 bundlePhase σ)) c :=
  Knot.CassonGordon.exists_hom_chainClass
    (φ := fun σ => circleCochain ℤ e (singularSimplexMap 1 bundlePhase σ))
    (singularCocycleMap ℤ ℤ 1 bundlePhase ⟨_, circleCochain_mem e⟩).2

/-- **`e` times the degree of the bundle.** -/
def bundleDegree (e : ℤ) : integralH1 Bundle →+ ℤ := Classical.choose (exists_bundleDegree e)

theorem bundleDegree_chainClass (e : ℤ) {c : singularChain Bundle 1}
    (hc : singularChainBoundary Bundle 1 c = 0) :
    bundleDegree e (chainClass c) = Finsupp.linearCombination ℤ
      (fun σ => circleCochain ℤ e (singularSimplexMap 1 bundlePhase σ)) c :=
  Classical.choose_spec (exists_bundleDegree e) c hc

theorem linearCombination_bundlePair (e : ℤ) {c : singularChain Bundle 1}
    (hc : singularChainBoundary Bundle 1 c = 0) :
    Finsupp.linearCombination ℤ (bundlePair e) c =
      (bundleCharacter (chainClass c), bundleDegree e (chainClass c)) := by
  rw [bundleCharacter_chainClass hc, bundleDegree_chainClass e hc]
  clear hc
  induction c using Finsupp.induction_linear with
  | zero => simp [Prod.ext_iff]
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ j => simp [bundlePair_apply]

/-- The change of the label of the character under the symmetry, on the bundle. -/
def mirrorShift : Bundle → ZMod 2 :=
  Quotient.lift (fun q => (bundleLabel (mirrorTorus q)).1 - (bundleLabel q).1) fun q q' h => by
    obtain ⟨g, rfl⟩ := toBundle_eq_iff.1 (Quotient.sound h)
    rw [mirrorTorus_deck, bundleLabel_deck, bundleLabel_deck, Prod.fst_add, Prod.fst_add]
    abel

theorem bundleCochain_mirror (σ : (TopCat.toSSet.obj (TopCat.of Bundle)) _⦋1⦌) :
    (bundleCochain (singularSimplexMap 1 ⟨mirror, mirror.continuous⟩ σ)).1 =
      (bundleCochain σ).1 + (mirrorShift (toMap σ (stdSimplex.vertex 1)) -
        mirrorShift (toMap σ (stdSimplex.vertex 0))) := by
  obtain ⟨τ, ⟨hτ, -⟩, -⟩ := isCocycleCover_bundleLabel.lift 1 σ 0
  have hm : Continuous mirrorTorus := continuous_pi fun i => by
    fin_cases i <;> simp [mirrorTorus] <;> fun_prop
  have h1 := congrArg Prod.fst (isCocycleCover_bundleLabel.edge τ)
  have h2 := congrArg Prod.fst
    (isCocycleCover_bundleLabel.edge (singularSimplexMap 1 ⟨mirrorTorus, hm⟩ τ))
  simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Prod.fst_add] at h1 h2
  have he : singularSimplexMap 1 bundleProjection (singularSimplexMap 1 ⟨mirrorTorus, hm⟩ τ) =
      singularSimplexMap 1 ⟨mirror, mirror.continuous⟩ σ := by
    rw [← hτ]
    exact ext_toMap fun _ => rfl
  rw [hτ] at h1
  rw [he] at h2
  have hv : ∀ s, mirrorShift (toMap σ s) =
      (bundleLabel (mirrorTorus (toMap τ s))).1 - (bundleLabel (toMap τ s)).1 := fun s => by
    rw [← hτ]
    rfl
  rw [hv, hv, ← h1, ← h2]
  abel

/-- **The symmetry keeps the character and the degree.** -/
theorem linearCombination_mirror (e : ℤ) {c : singularChain Bundle 1}
    (hc : singularChainBoundary Bundle 1 c = 0) :
    Finsupp.linearCombination ℤ (bundlePair e)
        (singularChainPush 1 ⟨mirror, mirror.continuous⟩ c) =
      Finsupp.linearCombination ℤ (bundlePair e) c := by
  rw [linearCombination_singularChainPush]
  let δ : singularCochain Bundle (ZMod 2 × ℤ) 1 := fun σ =>
    (mirrorShift (toMap σ (stdSimplex.vertex 1)) - mirrorShift (toMap σ (stdSimplex.vertex 0)), 0)
  have hsplit : bundlePair e ∘ singularSimplexMap 1 ⟨mirror, mirror.continuous⟩ =
      bundlePair e + δ := funext fun σ => by
    rw [Function.comp_apply, Pi.add_apply, bundlePair_apply, bundlePair_apply,
      bundleCochain_mirror,
      show singularSimplexMap 1 bundlePhase
          (singularSimplexMap 1 ⟨mirror, mirror.continuous⟩ σ) =
        singularSimplexMap 1 bundlePhase σ from ext_toMap fun s => by
          simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          exact bundlePhase_mirror _]
    simp [δ]
  have hδ : Finsupp.linearCombination ℤ δ c = 0 := by
    have h := Knot.CassonGordon.linearCombination_increase_eq_zero
      (fun y : Bundle => ((mirrorShift y, 0) : ZMod 2 × ℤ)) hc
    simpa [δ, Prod.mk_sub_mk] using h
  rw [hsplit]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
    Finset.sum_add_distrib] at hδ ⊢
  rw [hδ, add_zero]

/-- **Along the flow the character takes the value one and the time stands still.** -/
theorem pairCochain_track (e : ℤ) (q : FlatTorus 3) :
    bundlePair e (singularSimplexMap 1 bundleProjection (trackSimplex flow q)) = (1, 0) := by
  rw [bundlePair_apply]
  have hv : ∀ i : Fin 2, toMap (trackSimplex flow q) (stdSimplex.vertex i) =
      flow (⟨stdSimplex.vertex (S := ℝ) i 1, SingularSimplex.coord_one_mem _⟩, q) := fun i => by
    rw [trackSimplex, toMap_ofMap]; rfl
  have h := congrArg Prod.fst (isCocycleCover_bundleLabel.edge (trackSimplex flow q))
  have h0 : flow (⟨stdSimplex.vertex (S := ℝ) (0 : Fin 2) 1, SingularSimplex.coord_one_mem _⟩, q)
      = q := Eq.trans (congrArg (fun t => flow (t, q)) (Subtype.ext (by
        simp [stdSimplex.vertex]))) (flow_zero q)
  have h1 : flow (⟨stdSimplex.vertex (S := ℝ) (1 : Fin 2) 1, SingularSimplex.coord_one_mem _⟩, q)
      = deck (1, 0) q := Eq.trans (congrArg (fun t => flow (t, q)) (Subtype.ext (by
        simp [stdSimplex.vertex]))) (flow_one q)
  rw [hv, hv, h0, h1, bundleLabel_deck, Prod.fst_add, Prod.fst_add, add_comm (1 : ZMod 2)] at h
  refine Prod.ext (add_left_cancel h) ?_
  show circleCochain ℤ e _ = 0
  rw [← SingularCochain.map_ofPath_refl
    ((singularCocycles_one_eq ℤ Circle ℤ).le (circleCochain_mem e)) (bundlePhase (toBundle q))]
  refine congrArg (circleCochain ℤ e) (ext_toMap fun s => ?_)
  rw [toMap_ofPath]
  simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, trackSimplex, toMap_ofMap]
  rfl

variable {γ : C(Circle, Bundle)} {Γ : C(unitInterval, FlatTorus 3)}

theorem singularSimplexMap_ofPath_lift (hΓ : ∀ t, toBundle (Γ t) = γ (Circle.exp (2 * π * t))) :
    singularSimplexMap 1 bundleProjection
      (ofPath (⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1))) = circleSimplex γ :=
  ext_toMap fun s => by
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath]
    exact hΓ _

/-- The character on a loop, from a lift. -/
theorem bundleCharacter_circleSimplex (hΓ : ∀ t, toBundle (Γ t) = γ (Circle.exp (2 * π * t)))
    {g : Deck} (hg : Γ 1 = deck g (Γ 0)) :
    bundleCharacter (chainClass (Finsupp.single (circleSimplex γ) 1)) = g.1 := by
  rw [bundleCharacter_chainClass (Knot.singularChainBoundary_circleSimplex γ),
    Finsupp.linearCombination_single, one_smul]
  have h := isCocycleCover_bundleLabel.edge (ofPath (⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1)))
  rw [singularSimplexMap_ofPath_lift hΓ, Knot.CassonGordon.toMap_ofPath_vertex_zero,
    Knot.CassonGordon.toMap_ofPath_vertex_one, hg, bundleLabel_deck, add_comm g] at h
  exact congrArg Prod.fst (add_left_cancel h)

/-- The degree on a loop: `e` times twice the rise of the time along a lift. -/
theorem bundleDegree_circleSimplex (e : ℤ)
    (hΓ : ∀ t, toBundle (Γ t) = γ (Circle.exp (2 * π * t)))
    (θ : C(unitInterval, ℝ)) (hθ : ∀ t, Γ t 2 = ((θ t : ℝ) : AddCircle (1 : ℝ))) {w : ℤ}
    (hw : θ 1 - θ 0 = (w : ℝ) / 2) :
    bundleDegree e (chainClass (Finsupp.single (circleSimplex γ) 1)) = w * e := by
  rw [bundleDegree_chainClass e (Knot.singularChainBoundary_circleSimplex γ),
    Finsupp.linearCombination_single, one_smul]
  let δ : Path (bundlePhase (toBundle (Γ 0))) (bundlePhase (toBundle (Γ 1))) :=
    (⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1)).map (bundlePhase.comp bundleProjection).continuous
  have hs : singularSimplexMap 1 bundlePhase (circleSimplex γ) = ofPath δ := by
    rw [← singularSimplexMap_ofPath_lift hΓ]
    exact ext_toMap fun s => by
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath]
      rfl
  have hend : bundlePhase (toBundle (Γ 0)) = bundlePhase (toBundle (Γ 1)) := by
    rw [hΓ, hΓ]
    simp
  rw [hs]
  refine (circleCochain_ofPath_eq_of_lift e δ hend
    ⟨fun t => 2 * π * (2 * θ t), continuous_const.mul (continuous_const.mul θ.continuous)⟩
    (fun t => ?_) w ?_).trans (by simp)
  · show Circle.exp (2 * π * (2 * θ t)) = bundlePhase (toBundle (Γ t))
    rw [bundlePhase_toBundle, hθ, ← AddCircle.coe_nsmul, AddCircle.toCircle_apply_mk]
    refine congrArg Circle.exp ?_
    simp
  · show 2 * π * (2 * θ 1) = 2 * π * (2 * θ 0) + (w : ℝ) * (2 * π)
    rw [show θ 1 = θ 0 + (w : ℝ) / 2 by linarith]
    ring

/-- **The character of the bundle takes the value one.** -/
theorem exists_bundleCharacter_eq_one : ∃ x : integralH1 Bundle, bundleCharacter x = 1 := by
  let Γ : C(unitInterval, FlatTorus 3) :=
    ⟨fun t => flow (t, 0), flow.continuous.comp (Continuous.prodMk_left (0 : FlatTorus 3))⟩
  have hg : Γ 1 = deck (1, 0) (Γ 0) := by
    show flow (1, 0) = deck (1, 0) (flow (0, 0))
    rw [flow_zero, flow_one]
  let f : ℝ → Bundle := fun t =>
    toBundle ![(((t / 2 : ℝ)) : AddCircle (1 : ℝ)), 0, 0]
  have hf : Continuous f := contMDiff_toBundle.continuous.comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  have hΓf : ∀ t : unitInterval, toBundle (Γ t) = f t := fun t => by
    refine congrArg toBundle (funext fun i => ?_)
    show (![(0 : FlatTorus 3) 0 + (((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)), (0 : FlatTorus 3) 1,
      (0 : FlatTorus 3) 2] : FlatTorus 3) i = _
    fin_cases i
    · exact zero_add _
    · rfl
    · rfl
  have hend : f 1 = f 0 := by
    rw [show f 1 = toBundle (Γ 1) from (hΓf 1).symm,
      show f 0 = toBundle (Γ 0) from (hΓf 0).symm]
    exact toBundle_eq_iff.2 ⟨(1, 0), hg.symm⟩
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let γ : C(Circle, Bundle) := ⟨fun v => AddCircle.liftIco 1 0 f (e.symm v),
    (AddCircle.liftIco_continuous
      (show f 0 = f (0 + 1) by rw [zero_add]; exact hend.symm) hf.continuousOn).comp
        e.symm.continuous⟩
  refine ⟨chainClass (Finsupp.single (circleSimplex γ) 1), ?_⟩
  refine bundleCharacter_circleSimplex (Γ := Γ) (fun t => ?_) hg
  rw [hΓf]
  show f t = AddCircle.liftIco 1 0 f (e.symm (Circle.exp (2 * π * t)))
  have he : e.symm (Circle.exp (2 * π * t)) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      div_one]
  rw [he]
  rcases (unitInterval.le_one t).eq_or_lt with h1 | h1
  · rw [h1, AddCircle.coe_period, ← QuotientAddGroup.mk_zero,
      AddCircle.liftIco_coe_apply (by simp)]
    exact hend
  · rw [AddCircle.liftIco_coe_apply ⟨t.2.1, by simpa using h1⟩]

end FurtherTheory.CassonGordonTau.Triple
