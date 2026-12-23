/-
Smooth sections with compact support away from the singular set are smooth over the orbifold.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.SobolevSections.PathOperators

/-!
# Sections with compact support over the orbifold

## Main results

* `SingularInstanton.isOrbifoldSmooth_of_mem_testPairs`: they are smooth orbifold sections.
* `SingularInstanton.AuxData.differentiableAt_variation`: the gradient of the perturbation of
  auxiliary data is differentiable in their directions.
-/

open scoped Quaternion ContDiff
open Metric

noncomputable section

namespace SingularInstanton

variable {U V : Set ℍ[ℝ]} {G : Gram} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
  (hG : ∀ a d, SmoothOn (fun y => G y a d) V) (hdet : ∀ x ∈ V, 0 < (G x).det)
include hU hV hG hdet

/-- A pair of smooth forms with compact support in the complement of the singular set is a smooth
orbifold section. -/
theorem isOrbifoldSmooth_of_mem_testPairs {A : Form} (hA : ∀ a, SmoothOn (A a) V) {φ : PairPath}
    (hφ : φ ∈ testPairs V) (t : ℝ) : IsOrbifoldSmooth V G A (φ t) := by
  have hsub : {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V} ⊆ {y | ‖y‖⁻¹ • y ∈ sphere (0 : ℍ[ℝ]) 1} := fun y hy => by
    have h : ‖y‖⁻¹ • y ∈ V := hy
    rw [hV] at h
    exact h.2
  have hS : V ⊆ sphere 0 1 := hV ▸ Set.inter_subset_right
  refine ⟨(smoothOn_of_mem_testFunctions hφ.1 t).mono hsub,
    fun a => (smoothOn_of_mem_testFunctions (hφ.2 a) t).mono hsub,
    fun x _ => ⟨hφ.1.2.1 t x, fun a => (hφ.2 a).2.1 t x⟩, fun l => ?_⟩
  have hl : ∀ l : ℕ, (fun t => (extendedHessian G A)^[l] (φ t)) ∈ testPairs V := fun l => by
    induction l with
    | zero => exact hφ
    | succ l ih =>
      simp only [Function.iterate_succ', Function.comp_apply]
      exact (hasPairAdjoint_extendedHessian hU hV hG hdet hA).mapsTo ih
  obtain ⟨h1, h2⟩ := hl l
  set ψ : PairPath := fun t => (extendedHessian G A)^[l] (φ t)
  obtain ⟨-, -, K, hK, hKV, h0⟩ := h1
  choose _ _ L hL hLV g0 using h2
  let Z : Set ℍ[ℝ] := Prod.snd '' (K ∪ ⋃ a, L a)
  have hZ : IsCompact Z := (hK.union (isCompact_iUnion hL)).image continuous_snd
  have hZV : Z ⊆ V := by
    rintro _ ⟨p, hp | hp, rfl⟩
    · exact hKV p hp
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hp
      exact hLV a p ha
  have hψ := (hl l).1
  have hψ' := (hl l).2
  have hcont : ContinuousOn (pairNorm G (ψ t)) Z := by
    have c1 := ((smoothOn_of_mem_testFunctions hψ t).continuousOn subset_rfl).mono
      (hZV.trans hS)
    have c2 := fun a => ((smoothOn_of_mem_testFunctions (hψ' a) t).continuousOn subset_rfl).mono
      (hZV.trans hS)
    have c3 := fun i j => (((smoothOn_sqrt_det hG hdet).2.2 i j).continuousOn hS).mono hZV
    exact ((c1.norm.pow 2).add (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _
      fun d _ => (c3 a d).mul ((c2 a).inner (c2 d)))).sqrt
  obtain ⟨C, hC⟩ := hZ.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, fun x _ => ?_⟩
  by_cases hx : x ∈ Z
  · exact ((le_abs_self _).trans (hC x hx)).trans (le_max_left _ _)
  · have e1 : (ψ t).1 x = 0 := h0 t x fun h => hx ⟨_, Or.inl h, rfl⟩
    have e2 : ∀ a, (ψ t).2 a x = 0 := fun a =>
      g0 a t x fun h => hx ⟨_, Or.inr (Set.mem_iUnion.2 ⟨a, h⟩), rfl⟩
    show pairNorm G (ψ t) x ≤ _
    simp [pairNorm, e1, e2]

omit hU hV hG hdet in
/-- At a connection of the configuration space the gradient of the perturbation of auxiliary data is
differentiable in the direction of a smooth section with compact support, and of its image under the
complex structure of a tangent field. -/
theorem AuxData.differentiableAt_variation {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form} (a : AuxData Γ A₀)
    (J : TangentField Γ.link) {β : Form} (hβ : β ∈ configurationSpace Γ.complement a.metric A₀)
    {u : PairPath} (hu : u ∈ (cylinderData Γ.complement a.metric).testSections) (t : ℝ)
    {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) (b : Fin 3) :
    DifferentiableAt ℝ
        (fun s : ℝ => variation Γ.complement a.perturbation (β + s • (u t).2) b x) 0 ∧
      DifferentiableAt ℝ (fun s : ℝ => variation Γ.complement a.perturbation
        (β + s • (complexStructure a.metric (unitField a.metric J.toFun) (u t)).2) b x) 0 := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  have hG := GaugeAnalysis.InstantonChain.smoothOn_metric a
  have hdet : ∀ x ∈ Γ.complement, 0 < (a.metric x).det := fun x hx =>
    (GaugeAnalysis.InstantonChain.posDef_metric a hx).det_pos
  have h1 : u ∈ testPairs Γ.complement := by
    rwa [testSections_cylinderData] at hu
  have h2 : (fun t => complexStructure a.metric (unitField a.metric J.toFun) (u t)) ∈
      testPairs Γ.complement :=
    (hasPairAdjoint_complexStructure hU hV hG hdet
      (GaugeAnalysis.InstantonChain.smoothOn_unitField a J)).mapsTo h1
  have h := (a.isAdmissible.2.2.2.2.1 β hβ).2
  exact ⟨h _ (isOrbifoldSmooth_of_mem_testPairs hU hV hG hdet a.isSingularModel.1 h1 t) b x hx,
    h _ (isOrbifoldSmooth_of_mem_testPairs hU hV hG hdet a.isSingularModel.1 h2 t) b x hx⟩

end SingularInstanton
