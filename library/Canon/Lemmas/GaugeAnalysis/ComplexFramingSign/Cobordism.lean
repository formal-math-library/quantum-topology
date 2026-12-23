/-
Two complex framings of the complex operator of a cobordism give one orientation.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.TopologicalTheories.Excision.WeightedSections
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.ComplexField
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.ComplexOrientation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The complex orientation of a cobordism

The complex structure carries the variations of a connection on a cobordism to themselves: on an
end it does not depend on the time, so it is bounded there with all derivatives.  Where the
linearised operator is linear between the Sobolev spaces, the deformed operator with parameter one
commutes with the complex structures, so all its complex framings give one orientation.  Hence the
sign of an instanton does not depend on the complex framing, once gluing a framing of the finish
keeps the relative sign of two complex framings.

## Main results

* `GaugeAnalysis.ComplexCobordism.oneFormI_mem_variations`.
* `GaugeAnalysis.ComplexCobordism.relSign_complexFramings_eq_one`.
* `GaugeAnalysis.ComplexCobordism.isInstantonSign_unique_of_gluing`.
-/

noncomputable section

namespace GaugeAnalysis.ComplexCobordism

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FarTopology.Excision GaugeAnalysis.ComplexField
open SingularInstanton (Border relSign TransportSign IsLinearOn isFraming_of_relSign_ne_zero)

section Ends

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T T' : Set ℝ}
  (e : CylindricalEnd g g₃ collar T)

/-- A product chart reads the time and the point of space. -/
theorem timeCons_mem_domain {i : A₃.Index} {t : ℝ} {x : Coord 3} (ht : t ∈ T)
    (hx : x ∈ A₃.domain i) : timeCons t x ∈ A.domain (e.index i) := by
  rw [e.domain_index]
  refine ⟨by simpa [timeCons] using ht, ?_⟩
  rwa [show spacePart (timeCons t x) = x from PiLp.ext fun k => by simp [spacePart, timeCons]]

/-- An almost complex structure with a field on the end does not depend on the time there. -/
theorem toFun_eq_of_time {J : FarTopology.Excision.ComplexField g} {ξ : OrbifoldField g₃}
    (hξ : e.HasField J ξ) {i : A₃.Index} {t t' : ℝ} (ht : t ∈ T) (ht' : t' ∈ T) {x : Coord 3}
    (hx : x ∈ A₃.domain i) :
    J.toFun (e.index i) (timeCons t x) = J.toFun (e.index i) (timeCons t' x) := by
  refine toFun_eq_of_column J (timeCons_mem_domain e ht hx) (timeCons_mem_domain e ht' hx)
    (by rw [e.gram_index i t ht x hx, e.gram_index i t' ht' x hx])
    (by rw [e.gram_index i t ht x hx]; simp [productGram]) fun k => ?_
  obtain ⟨h0, hs⟩ := hξ i t ht x hx
  obtain ⟨h0', hs'⟩ := hξ i t' ht' x hx
  cases k using Fin.cases with
  | zero => rw [h0, h0']
  | succ k => rw [hs, hs']

/-- The complex structure on the values of 1-forms at a point. -/
def structureMap (J : FarTopology.Excision.ComplexField g) (i : A.Index) (z : Coord 4) :
    (Fin 4 → End3) →L[ℝ] (Fin 4 → End3) :=
  ContinuousLinearMap.pi fun μ => -∑ ν, J.toFun i z ν μ • ContinuousLinearMap.proj ν

theorem structureMap_apply (J : FarTopology.Excision.ComplexField g) (u : FrameOneForm A)
    (i : A.Index) (z : Coord 4) : structureMap J i z (u i z) = J.oneFormI u i z :=
  funext fun μ => by simp [structureMap, FarTopology.Excision.ComplexField.oneFormI]

theorem contDiffOn_structureMap (J : FarTopology.Excision.ComplexField g) (i : A.Index) :
    ContDiffOn ℝ ∞ (structureMap J i) (A.domain i) := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun μ => ?_
  have h : ContDiffOn ℝ ∞ (fun z => -∑ ν, J.toFun i z ν μ • v ν) (A.domain i) :=
    (ContDiffOn.sum fun ν _ => (J.contDiffOn_toFun i ν μ).smul contDiffOn_const).neg
  exact h.congr fun z _ => by simp [structureMap]

/-- The complex structure is bounded with all derivatives on an end. -/
theorem exists_bound_structureMap (hT : IsOpen T) (hT' : T' ⊆ T)
    {J : FarTopology.Excision.ComplexField g} {ξ : OrbifoldField g₃} (hξ : e.HasField J ξ)
    {i : A₃.Index} {C : Set (Coord 3)} (h : C ⊆ A₃.domain i) (hC : IsCompact C) (j : ℕ) :
    ∃ c : ℝ, ∀ z ∈ {z : Coord 4 | z 0 ∈ T' ∧ spacePart z ∈ C},
      ‖iteratedFDeriv ℝ j (structureMap J (e.index i)) z‖ ≤ c :=
  exists_bound_of_time hT hT' (A₃.isOpen_domain i) h hC
    (by simpa only [e.domain_index] using contDiffOn_structureMap J (e.index i))
    (fun t ht t' ht' x hx => by simp only [structureMap, toFun_eq_of_time e hξ ht ht' hx]) j

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  {S' : Set M'} {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃' : BifoldMetric A₃'}
  {collar' : ℝ × M' → W}

/-- The 2-form of a pair supported in two ends is antisymmetric and self-dual on the charts. -/
theorem endsForm_snd (e : CylindricalEnd g g₃ collar (Iio (-1)))
    (e' : CylindricalEnd g g₃' collar' (Ioi 1)) (P : BifoldBundle A) (p : ℝ → FramePair A₃)
    (p' : ℝ → FramePair A₃') (i : A.Index) (z : Coord 4) (μ ν : Fin 4) :
    (endsForm e e' P p p').2 i z ν μ = -(endsForm e e' P p p').2 i z μ ν ∧
      (z ∈ A.domain i →
        selfDual g (endsForm e e' P p p').2 i z μ ν = (endsForm e e' P p p').2 i z μ ν) := by
  unfold endsForm
  split_ifs with h
  · exact ⟨h.2.choose_spec.1.2.1.2.2.2.1 i z μ ν, fun hz => h.2.choose_spec.1.2.2.1 i z hz μ ν⟩
  · exact ⟨by simp, fun _ => end3_ext fun c => by simp [selfDual]⟩

/-- The derivative of a family of self-dual 2-forms is self-dual. -/
theorem selfDual_deriv {V : ℝ → FrameTwoForm A} {i : A.Index} {z : Coord 4}
    (hV : ∀ s μ ν, selfDual g (V s) i z μ ν = V s i z μ ν)
    (hd : ∀ μ ν, DifferentiableAt ℝ (fun s => V s i z μ ν) 0) (μ ν : Fin 4) :
    selfDual g (fun j y κ l => deriv (fun s => V s j y κ l) 0) i z μ ν =
      deriv (fun s => V s i z μ ν) 0 := by
  have h : HasDerivAt (fun s => selfDual g (V s) i z μ ν)
      (selfDual g (fun j y κ l => deriv (fun s => V s j y κ l) 0) i z μ ν) 0 :=
    ((hd μ ν).hasDerivAt.fun_add ((HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun d _ =>
        (hd c d).hasDerivAt.fun_const_smul _).fun_const_smul _)).fun_const_smul _
  rw [show (fun s => selfDual g (V s) i z μ ν) = fun s => V s i z μ ν from
    funext fun s => hV s μ ν] at h
  exact h.deriv.symm

/-- The self-dual part is linear in the values at a point. -/
theorem selfDual_linear {r : ℝ} {β β' γ : FrameTwoForm A} {i : A.Index} {z : Coord 4}
    (h : ∀ κ l, γ i z κ l = r • β i z κ l + r • β' i z κ l) (μ ν : Fin 4) :
    selfDual g γ i z μ ν = r • selfDual g β i z μ ν + r • selfDual g β' i z μ ν := by
  refine end3_ext fun c => ?_
  have e : ∀ η : FrameTwoForm A, c (selfDual g η i z μ ν) = _ := fun η =>
    congrFun (congrFun (component_selfDual (g := g) (i := i) (z := z) c η) μ) ν
  have hc : component c γ i z = r • component c β i z + r • component c β' i z := by
    ext κ l
    simp [component, h κ l]
  rw [map_add, map_smul, map_smul, e, e, e, hc]
  simp only [FourComplex.hodge, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

/-- The structure squares to `-1` on pairs supported in the charts with self-dual 2-forms. -/
theorem valueI_valueI_eq_neg (J : FarTopology.Excision.ComplexField g)
    {v : FrameZeroForm A × FrameTwoForm A}
    (h0 : ∀ i, ∀ z ∉ A.domain i, v.1 i z = 0 ∧ v.2 i z = 0)
    (hanti : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, v.2 i z ν μ = -v.2 i z μ ν)
    (hsd : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) :
    J.valueI (J.valueI v) = -v := by
  refine Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)
  all_goals by_cases hz : z ∈ A.domain i
  · exact (valueI_valueI J hz (hanti i z hz) (hsd i z hz)).1
  · exact end3_ext fun c => by simp [FarTopology.Excision.ComplexField.valueI, h0 i z hz]
  · exact (valueI_valueI J hz (hanti i z hz) (hsd i z hz)).2 μ ν
  · exact end3_ext fun c => by simp [FarTopology.Excision.ComplexField.valueI, h0 i z hz]

end Ends

/-- Half a linear map less its conjugate by complex structures is linear and commutes with
them. -/
theorem complexPart_spec {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {E : Submodule ℝ U} {D D' : U → T} {I : U → U} {J : T → T}
    (hD : IsLinearMap ℝ fun u : E => D u) (hI : IsLinearMap ℝ I) (hJ : IsLinearMap ℝ J)
    (hmem : ∀ u ∈ E, I u ∈ E) (hII : ∀ u ∈ E, I (I u) = -u)
    (hJJ : ∀ u ∈ E, J (J (D u)) = -D u)
    (hD' : ∀ u, D' u = (2 : ℝ)⁻¹ • D u - (2 : ℝ)⁻¹ • J (D (I u))) :
    (IsLinearMap ℝ fun u : E => D' u) ∧ ∀ u ∈ E, D' (I u) = J (D' u) := by
  have hadd : ∀ u ∈ E, ∀ v ∈ E, D (u + v) = D u + D v := fun u hu v hv =>
    hD.map_add ⟨u, hu⟩ ⟨v, hv⟩
  have hsmul : ∀ (r : ℝ), ∀ u ∈ E, D (r • u) = r • D u := fun r u hu => hD.map_smul r ⟨u, hu⟩
  refine ⟨⟨fun u v => ?_, fun r u => ?_⟩, fun u hu => ?_⟩
  · simp only [hD', Submodule.coe_add, hadd _ u.2 _ v.2, hI.map_add,
      hadd _ (hmem _ u.2) _ (hmem _ v.2), hJ.map_add]
    module
  · simp only [hD', Submodule.coe_smul, hsmul r _ u.2, hI.map_smul, hsmul r _ (hmem _ u.2),
      hJ.map_smul]
    module
  · have e : D (I (I u)) = -D u := by
      rw [hII u hu, ← neg_one_smul ℝ u, hsmul _ u hu, neg_one_smul]
    rw [hD', hD', e, hJ.map_sub, hJ.map_smul, hJ.map_smul, hJ.map_neg, hJJ _ (hmem u hu)]
    module

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ L.curve) (β : MarkedConnection b.atlas univ L'.curve)
  (c : MarkedConnection X.atlas univ w₄)

/-- The complex structure carries the weighted Sobolev spaces of 1-forms to themselves. -/
theorem oneFormI_mem_variations {ε : ℝ} {u : FrameOneForm X.atlas} (hu : u ∈ X.variations c ε) :
    X.complexField.oneFormI u ∈ X.variations c ε := by
  obtain ⟨φ, hφ, h⟩ := hu
  have h' := h.apply (fun n => contDiffOn_of_isOneForm (hφ n).1)
    (contDiffOn_structureMap X.complexField)
    (fun i C hC hc j _ => exists_bound_structureMap X.leftEnd isOpen_Iio
      (Iic_subset_Iio.2 (by norm_num)) X.hasField_left hC hc j)
    (fun i C hC hc j _ => exists_bound_structureMap X.rightEnd isOpen_Ioi
      (Ici_subset_Ioi.2 (by norm_num)) X.hasField_right hC hc j)
  simp only [structureMap_apply] at h'
  exact ⟨fun n => X.complexField.oneFormI (φ n),
    fun n => ⟨isOneForm_oneFormI X.complexField (hφ n).1, (hφ n).2.mono fun i z _ hz =>
      funext fun μ => by simp [FarTopology.Excision.ComplexField.oneFormI, hz]⟩, h'⟩

open CobordismData.deformed (doubled)

omit [T2Space W] [IsManifold (𝓡 4) ∞ W] in
/-- Doubling the 2-form is linear. -/
theorem isLinearMap_doubled {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄} :
    IsLinearMap ℝ (doubled (A := A)) :=
  ⟨fun v w => Prod.ext rfl (show (2 : ℝ) • (v.2 + w.2) = _ from smul_add (2 : ℝ) v.2 w.2),
    fun r v => Prod.ext rfl (show (2 : ℝ) • r • v.2 = _ from smul_comm (2 : ℝ) r v.2)⟩

/-- Where the perturbation term is differentiable along a smooth 1-form, its value under the
linearised operator, with the 2-form doubled, is supported in the charts and self-dual. -/
theorem valueI_valueI_linearised {u : FrameOneForm X.atlas} (hu : c.bundle.IsOneForm u)
    (hdiff : ∀ i, ∀ z ∈ X.atlas.domain i, ∀ μ ν,
      DifferentiableAt ℝ (fun s : ℝ => X.perturb α β c (c.form + s • u) i z μ ν) 0) :
    X.complexField.valueI (X.complexField.valueI (doubled (X.linearised α β c u))) =
      -doubled (X.linearised α β c u) := by
  have hends : ∀ (v : FrameOneForm X.atlas) (i : X.atlas.Index) (z : Coord 4),
      z ∈ X.atlas.domain i → ∀ μ ν : Fin 4,
      X.perturb α β c v i z ν μ = -X.perturb α β c v i z μ ν ∧
        selfDual X.metric (X.perturb α β c v) i z μ ν = X.perturb α β c v i z μ ν := by
    intro v i z hz μ ν
    unfold CobordismData.perturb
    split_ifs
    all_goals first
      | exact ⟨by simp, end3_ext fun k => by simp [selfDual]⟩
      | exact ⟨(endsForm_snd X.leftEnd X.rightEnd _ _ _ i z μ ν).1,
          (endsForm_snd X.leftEnd X.rightEnd _ _ _ i z μ ν).2 hz⟩
  rw [CobordismData.linearised, extendForms_of_isOneForm hu]
  refine valueI_valueI_eq_neg X.complexField (fun i z hz => ?_) (fun i z hz μ ν => ?_)
    fun i z hz μ ν => ?_
  · refine ⟨if_neg hz, funext fun μ => funext fun ν => ?_⟩
    simp only [doubled, CobordismData.linearised.operator, Pi.smul_apply, if_neg hz, Pi.zero_apply]
    module
  all_goals
    set V : ℝ → FrameTwoForm X.atlas := fun s => X.perturb α β c (c.form + s • u) with hV
    have hcurl : ∀ κ l, covCurl c.form u i z l κ = -covCurl c.form u i z κ l := fun κ l => by
      simp [covCurl]; abel
    have hval : ∀ κ l, (doubled (CobordismData.linearised.operator X.metric c.form
        (X.perturb α β c) u)).2 i z κ l =
        (2 : ℝ) • selfDual X.metric (covCurl c.form u) i z κ l +
          (2 : ℝ) • deriv (fun s => V s i z κ l) 0 := fun κ l => by
      simp only [doubled, CobordismData.linearised.operator, Pi.smul_apply, if_pos hz, smul_add, hV]
  · rw [hval, hval, selfDual_antisymm hcurl μ ν, show (fun s => V s i z ν μ) = fun s =>
      -V s i z μ ν from funext fun s => (hends (c.form + s • u) i z hz μ ν).1,
      deriv.fun_neg]
    module
  · have hdual := selfDual_deriv (g := X.metric) (V := V) (i := i) (z := z)
      (fun s κ l => (hends (c.form + s • u) i z hz κ l).2)
      (fun κ l => hdiff i z hz κ l) μ ν
    have hproj := selfDual_selfDual X.complexField hz hcurl μ ν
    rw [selfDual_linear (β := selfDual X.metric (covCurl c.form u))
      (β' := fun j y κ l => deriv (fun s => V s j y κ l) 0) hval μ ν, hproj, hdual, hval]

/-- The deformed operator with parameter one is half the doubled operator less its conjugate. -/
theorem deformed_one (u : FrameOneForm X.atlas) :
    X.deformed α β c (fun _ => 1) u = (2 : ℝ)⁻¹ • doubled (X.linearised α β c u) -
      (2 : ℝ)⁻¹ • X.complexField.valueI
        (doubled (X.linearised α β c (X.complexField.oneFormI u))) := by
  have h : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  unfold CobordismData.deformed
  dsimp only
  generalize doubled (X.linearised α β c u) = v
  generalize X.complexField.valueI (doubled (X.linearised α β c (X.complexField.oneFormI u))) = v'
  simp only [one_div, h]
  refine Prod.ext ?_ ?_
  · funext i z
    simp only [Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply]
  · funext i z μ ν
    simp only [Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply]

/-- The complex structure squares to `-1` on the values, also with a doubled 2-form. -/
theorem valueI_valueI_doubled {ε : ℝ} {v : FrameZeroForm X.atlas × FrameTwoForm X.atlas}
    (hv : v ∈ X.values c ε) :
    X.complexField.valueI (X.complexField.valueI (doubled v)) = -doubled v := by
  obtain ⟨h0, ha, hs⟩ := spec_of_mem_weightedValues hv
  have e : (doubled v).2 = v.2 + (1 : ℝ) • v.2 := by
    rw [one_smul]
    exact two_smul ℝ v.2
  refine valueI_valueI_eq_neg X.complexField (fun i z hz => ⟨(h0 i z hz).1, ?_⟩)
    (fun i z _ μ ν => ?_) fun i z hz μ ν => ?_
  · rw [e, one_smul, Pi.add_apply, Pi.add_apply, (h0 i z hz).2, add_zero]
  · rw [e, one_smul]
    simp only [Pi.add_apply]
    rw [ha i z μ ν, neg_add]
  · rw [e, selfDual_add_smul, hs i z hz, one_smul, one_smul]
    rfl

variable {ε : ℝ} (hlin : IsLinearOn (X.linearised α β c) (X.variations c ε) (X.values c ε))
  (hmap : MapsTo (X.linearised α β c) (X.variations c ε) (X.values c ε))
include hlin hmap

/-- **At parameter one the deformed operator is complex linear**, where the linearised operator is
linear between the Sobolev spaces. -/
theorem deformed_one_spec : ∃ E : Submodule ℝ (FrameOneForm X.atlas),
    (E : Set (FrameOneForm X.atlas)) = X.variations c ε ∧
      (IsLinearMap ℝ fun u : E => X.deformed α β c (fun _ => 1) u) ∧
        ∀ u ∈ E, X.deformed α β c (fun _ => 1) (X.complexField.oneFormI u) =
          X.complexField.valueI (X.deformed α β c (fun _ => 1) u) := by
  obtain ⟨⟨E, hE, hD⟩, -⟩ := hlin
  have hmem : ∀ u ∈ E, X.complexField.oneFormI u ∈ E := fun u hu => by
    rw [← SetLike.mem_coe, hE] at hu ⊢
    exact oneFormI_mem_variations X c hu
  have hJ : IsLinearMap ℝ X.complexField.oneFormI := by
    constructor <;> intros <;> funext i z μ <;> refine end3_ext fun c => ?_ <;>
      simp [FarTopology.Excision.ComplexField.oneFormI, Fin.sum_univ_four] <;> ring
  have hJT : IsLinearMap ℝ X.complexField.valueI :=
    ⟨valueI_add X.complexField, valueI_smul X.complexField⟩
  have hII : ∀ u ∈ E, X.complexField.oneFormI (X.complexField.oneFormI u) = -u := fun u hu => by
    rw [← SetLike.mem_coe, hE] at hu
    obtain ⟨φ, hφ, h, -⟩ := hu
    funext i z μ
    by_cases hz : z ∈ X.atlas.domain i
    · exact oneFormI_oneFormI X.complexField hz u μ
    · have h0 : u i z = 0 := tendsto_nhds_unique (h i z) (by
        simp only [(hφ _).1.2.1 i z hz, tendsto_const_nhds])
      exact end3_ext fun c => by simp [FarTopology.Excision.ComplexField.oneFormI, h0]
  refine ⟨E, hE, complexPart_spec (D := fun u => doubled (X.linearised α β c u))
    (isLinearMap_doubled.mk'.comp hD.mk').isLinear hJ hJT hmem hII (fun u hu => ?_) (deformed_one X α β c)⟩
  exact valueI_valueI_doubled X c (hmap (by rwa [← hE] : u ∈ X.variations c ε))

/-- Two complex framings of the deformed operator with parameter one give one orientation. -/
theorem relSign_complexFramings_eq_one
    {f g : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas)}
    (hf : f.IsComplexFraming (X.deformed α β c fun _ => 1) X.complexField.oneFormI
      X.complexField.valueI (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas))
    (hg : g.IsComplexFraming (X.deformed α β c fun _ => 1) X.complexField.oneFormI
      X.complexField.valueI (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas)) :
    relSign (X.deformed α β c fun _ => 1) (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas)
      f g = 1 := by
  obtain ⟨E, hE, hlin1, hcomm⟩ := deformed_one_spec X α β c hlin hmap
  obtain ⟨-, F, hF⟩ := hlin
  rw [← hE, ← hF] at hf hg ⊢
  refine ComplexOrientation.relSign_eq_one_of_complex hlin1 (fun u hu => ?_) hcomm
    ⟨valueI_add X.complexField, valueI_smul X.complexField⟩ (fun w hw => ?_) hf hg
  · rw [← SetLike.mem_coe, hE] at hu ⊢
    exact oneFormI_mem_variations X c hu
  · rw [← SetLike.mem_coe, hF] at hw
    obtain ⟨h0, ha, hs⟩ := spec_of_mem_weightedValues hw
    exact valueI_valueI_eq_neg X.complexField h0 (fun i z _ => ha i z) hs

omit hlin hmap

/-- The sign of an instanton is unique, once gluing the framing of the finish keeps the relative
sign of two complex framings. -/
theorem isInstantonSign_unique_of_gluing (p : a.OrientedPoint) (q : b.OrientedPoint)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsLinearOn (X.linearised p.connection q.connection c) (X.variations c ε) (X.values c ε) ∧
      MapsTo (X.linearised p.connection q.connection c) (X.variations c ε) (X.values c ε) ∧
      ∀ f g : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas),
        f.IsComplexFraming (X.deformed p.connection q.connection c fun _ => 1)
            X.complexField.oneFormI X.complexField.valueI (X.variations c ε) (X.values c ε)
            (oneFormEvals X.atlas) →
        g.IsComplexFraming (X.deformed p.connection q.connection c fun _ => 1)
            X.complexField.oneFormI X.complexField.valueI (X.variations c ε) (X.values c ε)
            (oneFormEvals X.atlas) →
        ∀ᶠ T in atTop,
          relSign (X.deformed p.connection q.connection c
              (CobordismData.switch (left := left) (right := right) T 1))
            (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas)
            (f.append (X.placeLate c T q.framing)) (g.append (X.placeLate c T q.framing)) =
          relSign (X.deformed p.connection q.connection c fun _ => 1)
            (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas) f g)
    {σ τ : ℤ} (hσ : X.IsInstantonSign c p q σ) (hτ : X.IsInstantonSign c p q τ) : σ = τ := by
  obtain ⟨ε, ⟨hlin, hmap, hglue⟩, ⟨f, hf, hT⟩, g, hg, hT'⟩ := (h.and (hσ.and hτ)).exists
  obtain ⟨T, hS, hT, hT'⟩ := ((hglue f g hf hg).and (hT.and hT')).exists
  have one := hS.trans
    (relSign_complexFramings_eq_one X p.connection q.connection c hlin hmap hf hg)
  obtain ⟨hl, N, r, k, h0, h1, hm, hk, hc, e⟩ := hT
  refine TransportSign.eq_sign ⟨hl, N, r, k, h0, h1, hm, hk, hc, ?_⟩ hT'
  obtain ⟨⟨E, hE, hE1⟩, F, hF⟩ := hl 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨hf', hg', hfg⟩ := isFraming_of_relSign_ne_zero (one.trans_ne one_ne_zero)
  have hlast : (k (Fin.last N)).IsFraming _ _ _ (oneFormEvals X.atlas) :=
    hk (Fin.last N) 1 ⟨h1 ▸ hm.monotone (Fin.le_last _), by simp [h1]⟩
  simp only [← hE, ← hF] at one e hf' hg' hlast ⊢
  rw [← SingularInstanton.relSign_mul hE1 hlast hf' hg' (hlast.index_eq hE1 hf') hfg, one,
    mul_one]
  exact e

end GaugeAnalysis.ComplexCobordism

end
