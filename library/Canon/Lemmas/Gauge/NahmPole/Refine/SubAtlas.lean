/-
Atlases made of some of the charts of another one, and the restriction of weighted elements.
-/
import Canon.Lemmas.Gauge.NahmPole.Refine.ExtendValue

/-!
# Subatlases and unions of atlases

Two atlases adapted to a bundle have a union, of which both are made of some of the charts.  An
element of the weighted spaces on an atlas restricts to one on such a subatlas, and this is a
bijection for values.

## Main definitions

* `KapustinWitten.Atlas.subAtlas`: some of the charts, with cores that still cover.
* `KapustinWitten.Atlas.merge`: the union of two atlases.
* `KapustinWitten.EdgeSobolev.restrictCLM`, `KapustinWitten.EdgeLebesgue.restrictCLM`: the
  restrictions.

## Main results

* `KapustinWitten.EdgeSobolev.restrictCLM_injective`: no element vanishes on a subatlas only.
* `KapustinWitten.EdgeLebesgue.restrictCLM_bijective`: restriction of values is bijective.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

namespace Atlas

/-- The atlas made of the charts `σ i` of an atlas, when their cores still cover the manifold. -/
def subAtlas (𝒰 : Atlas P o) {n : ℕ} (σ : Fin n → Fin 𝒰.size)
    (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i)) : Atlas P o where
  size := n
  chart i := 𝒰.chart (σ i)
  triv i := 𝒰.triv (σ i)
  core i := 𝒰.core (σ i)
  isOrientedChart i := 𝒰.isOrientedChart (σ i)
  source_subset i := 𝒰.source_subset (σ i)
  isOpen_core i := 𝒰.isOpen_core (σ i)
  isCompact_closure_core i := 𝒰.isCompact_closure_core (σ i)
  closure_core_subset i := 𝒰.closure_core_subset (σ i)
  exists_mem_core := hσ

/-- The union of two atlases: the charts of both. -/
def merge (𝒰 𝒱 : Atlas P o) : Atlas P o where
  size := 𝒰.size + 𝒱.size
  chart := Fin.append 𝒰.chart 𝒱.chart
  triv := Fin.append 𝒰.triv 𝒱.triv
  core := Fin.append 𝒰.core 𝒱.core
  isOrientedChart := Fin.addCases (fun i => by simpa using 𝒰.isOrientedChart i)
    fun i => by simpa using 𝒱.isOrientedChart i
  source_subset := Fin.addCases (fun i => by simpa using 𝒰.source_subset i)
    fun i => by simpa using 𝒱.source_subset i
  isOpen_core := Fin.addCases (fun i => by simpa using 𝒰.isOpen_core i)
    fun i => by simpa using 𝒱.isOpen_core i
  isCompact_closure_core := Fin.addCases (fun i => by simpa using 𝒰.isCompact_closure_core i)
    fun i => by simpa using 𝒱.isCompact_closure_core i
  closure_core_subset := Fin.addCases (fun i => by simpa using 𝒰.closure_core_subset i)
    fun i => by simpa using 𝒱.closure_core_subset i
  exists_mem_core x := (𝒰.exists_mem_core x).imp' (Fin.castAdd 𝒱.size) fun i hi => by simpa using hi

/-- The charts of the first atlas in the union give it back. -/
theorem subAtlas_merge_left (𝒰 𝒱 : Atlas P o)
    (h : ∀ x, ∃ i, x ∈ (𝒰.merge 𝒱).core (Fin.castAdd 𝒱.size i)) :
    (𝒰.merge 𝒱).subAtlas (Fin.castAdd 𝒱.size) h = 𝒰 := by
  obtain ⟨n, ch, tr, co, _, _, _, _, _, _⟩ := 𝒰
  simp only [subAtlas, merge]
  congr 1 <;> funext i <;> simp

/-- The charts of the second atlas in the union give it back. -/
theorem subAtlas_merge_right (𝒰 𝒱 : Atlas P o)
    (h : ∀ x, ∃ i, x ∈ (𝒰.merge 𝒱).core (Fin.natAdd 𝒰.size i)) :
    (𝒰.merge 𝒱).subAtlas (Fin.natAdd 𝒰.size) h = 𝒱 := by
  obtain ⟨n, ch, tr, co, _, _, _, _, _, _⟩ := 𝒱
  simp only [subAtlas, merge]
  congr 1 <;> funext i <;> simp

variable {𝒰 : Atlas P o} {lam : ℝ} {n : ℕ} {σ : Fin n → Fin 𝒰.size}

/-- Weighted values in two charts are related by the rule of change. -/
theorem IsWeightedValue.transportValue_ae_eq {v : Fin 𝒰.size → Coord → Target 𝔸}
    (h : 𝒰.IsWeightedValue lam v) (c d : Fin 𝒰.size) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d →
      v c z = 𝒰.transportValue lam c d z (v d (𝒰.change c d z)) := by
  filter_upwards [h.2 c d, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzc hd
  obtain ⟨a, b, b'⟩ := hz hd
  obtain ⟨p, q, q'⟩ := 𝒰.transportValue_rule lam c d hzc.2 (𝒰.change_mem_region ⟨hzc, hd⟩).2
    (v d (𝒰.change c d z))
  have hne : z 3 ^ lam ≠ 0 := (Real.rpow_pos_of_pos hzc.2 lam).ne'
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_) <;>
    refine smul_right_injective 𝔸 hne ?_
  · exact (a μ ν).trans (p μ ν).symm
  · exact b.trans q.symm
  · exact b'.trans q'.symm

variable [FiniteDimensional ℝ 𝔸]

/-- **A weighted form whose values vanish on charts that cover vanishes.** -/
theorem IsWeightedForm.ae_eq_zero {j : Fin 𝒰.size → Coord → OneJet 𝔸} (h : 𝒰.IsWeightedForm lam j)
    (hj : ∀ c, MemLp (j c) 2 (volume.restrict (𝒰.region c)))
    (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i))
    (h0 : ∀ i, ∀ᵐ w ∂volume.restrict (𝒰.region (σ i)), (j (σ i) w).1 = 0) (c : Fin 𝒰.size) :
    j c =ᵐ[volume.restrict (𝒰.region c)] 0 := by
  refine h.ae_eq_of_fst (j' := fun _ _ => (0 : OneJet 𝔸)) .zero (hj c) MemLp.zero' ?_
  filter_upwards [eventually_all.2 fun i => h.2.2 c (σ i),
    eventually_all.2 fun i => 𝒰.ae_comp_change c (σ i) (h0 i),
    ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hz0 hzc
  obtain ⟨i, hi⟩ := hσ (param (𝒰.chart c) z)
  funext μ
  refine smul_right_injective 𝔸 (Real.rpow_pos_of_pos (show 0 < z 3 from hzc.2) lam).ne' ?_
  show z 3 ^ lam • (j c z).1 μ = z 3 ^ lam • (0 : 𝔸)
  rw [hz i hi μ, hz0 i hi]
  simp [carry_zero]

end Atlas

variable {𝒰 : Atlas P o} {lam : ℝ} {n : ℕ}

namespace EdgeSobolev

variable [CompleteSpace 𝔸]

/-- The restriction of an element to a subatlas. -/
def restrictCLM (lam : ℝ) (σ : Fin n → Fin 𝒰.size) (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i)) :
    EdgeSobolev 𝒰 lam →L[ℝ] EdgeSobolev (𝒰.subAtlas σ hσ) lam :=
  ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)).comp
    (edgeSobolevSubmodule 𝒰 lam).subtypeL).codRestrict
      (edgeSobolevSubmodule (𝒰.subAtlas σ hσ) lam) fun f => by
    obtain ⟨j, e, h1, h2⟩ := f.2
    exact ⟨fun i => j (σ i), fun i => e (σ i),
      ⟨fun i => h1.1 (σ i), fun i => h1.2.1 (σ i), fun i l => h1.2.2 (σ i) (σ l)⟩,
      ⟨fun i => h2.1 (σ i), fun i => h2.2.1 (σ i), fun i l => h2.2.2 (σ i) (σ l)⟩⟩

/-- **An element that vanishes on a subatlas vanishes.** -/
theorem restrictCLM_injective [FiniteDimensional ℝ 𝔸] (lam : ℝ) (σ : Fin n → Fin 𝒰.size)
    (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i)) :
    Function.Injective (restrictCLM (𝒰 := 𝒰) lam σ hσ) := by
  refine (injective_iff_map_eq_zero (restrictCLM (𝒰 := 𝒰) lam σ hσ)).2 fun f hf => ?_
  have h0 : ∀ i, f.rep (σ i) =ᵐ[volume.restrict (𝒰.region (σ i))] 0 := fun i => by
    have h : f.1 (σ i) = 0 := congrFun (congrArg Subtype.val hf) i
    show ⇑(f.1 (σ i)) =ᵐ[volume.restrict (𝒰.region (σ i))] 0
    rw [h]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨w1, w2⟩ := f.isWeightedForm_rep
  refine Subtype.ext (funext fun c => Lp.ext ?_)
  have hm := fun c => memLp_prod_iff.1 (Lp.memLp (f.1 c))
  filter_upwards [Lp.coeFn_zero (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c)),
    w1.ae_eq_zero (fun c => (hm c).1) hσ (fun i => (h0 i).mono fun w hw => by rw [hw]; rfl) c,
    w2.ae_eq_zero (fun c => (hm c).2) hσ (fun i => (h0 i).mono fun w hw => by rw [hw]; rfl) c]
    with z hz h1 h2
  refine Eq.trans ?_ hz.symm
  exact Prod.ext h1 h2

end EdgeSobolev

namespace EdgeLebesgue

/-- The restriction of an element to a subatlas. -/
def restrictCLM (lam : ℝ) (σ : Fin n → Fin 𝒰.size) (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i)) :
    EdgeLebesgue 𝒰 lam →L[ℝ] EdgeLebesgue (𝒰.subAtlas σ hσ) lam :=
  ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)).comp
    (edgeLebesgueSubmodule 𝒰 lam).subtypeL).codRestrict
      (edgeLebesgueSubmodule (𝒰.subAtlas σ hσ) lam) fun f => by
    obtain ⟨v, e, h⟩ := f.2
    exact ⟨fun i => v (σ i), fun i => e (σ i),
      fun i => h.1 (σ i), fun i l => h.2 (σ i) (σ l)⟩

theorem rep_restrictCLM (lam : ℝ) (σ : Fin n → Fin 𝒰.size) (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i))
    (f : EdgeLebesgue 𝒰 lam) (i : Fin n) :
    (restrictCLM (𝒰 := 𝒰) lam σ hσ f).rep i = f.rep (σ i) :=
  rfl

/-- **Restriction of values to a subatlas is bijective.** -/
theorem restrictCLM_bijective [FiniteDimensional ℝ 𝔸] (lam : ℝ) (σ : Fin n → Fin 𝒰.size)
    (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i)) :
    Function.Bijective (restrictCLM (𝒰 := 𝒰) lam σ hσ) := by
  set R := restrictCLM (𝒰 := 𝒰) lam σ hσ
  refine ⟨(injective_iff_map_eq_zero R).2 fun f hf => ?_, fun g => ?_⟩
  · refine Subtype.ext (funext fun c => Lp.ext ?_)
    have h0 : ∀ i, f.rep (σ i) =ᵐ[volume.restrict (𝒰.region (σ i))] 0 := fun i => by
      have h : f.1 (σ i) = 0 := congrFun (congrArg Subtype.val hf) i
      show ⇑(f.1 (σ i)) =ᵐ[volume.restrict (𝒰.region (σ i))] 0
      rw [h]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [Lp.coeFn_zero (Target 𝔸) 2 (volume.restrict (𝒰.region c)),
      eventually_all.2 fun i => (isWeightedValue_coe f.2).transportValue_ae_eq c (σ i),
      eventually_all.2 fun i => 𝒰.ae_comp_change c (σ i) (h0 i)] with z hz ht hz0
    obtain ⟨i, hi⟩ := hσ (param (𝒰.chart c) z)
    refine Eq.trans ?_ hz.symm
    rw [ht i hi, show f.1 (σ i) (𝒰.change c (σ i) z) = 0 from hz0 i hi,
      Atlas.transportValue_zero]
    rfl
  · obtain ⟨v, hv, -, hsum⟩ := exists_eq_sum_isSupported (𝒰 := 𝒰.subAtlas σ hσ)
      (S := fun i => 𝒰.core (σ i)) (fun i => 𝒰.isOpen_core (σ i)) hσ g
    have hpre : ∀ i, ∃ f : EdgeLebesgue 𝒰 lam, R f = v i := fun i => by
      obtain ⟨M, -, hM⟩ := exists_extend (𝒰 := 𝒰) lam (σ i)
      obtain ⟨f, hf, hfS, -⟩ := hM (𝒰.core (σ i)) Subset.rfl ((v i).rep i) (Lp.memLp ((v i).1 i))
        ((isWeightedValue_coe (v i).2).1 i) (hv i i)
      have hS : (R f).IsSupported (𝒰.core (σ i)) := fun l => by
        simp only [R]
        exact hfS (σ l)
      refine ⟨f, eq_of_isSupported (𝒰 := 𝒰.subAtlas σ hσ) (c := i) (S := 𝒰.core (σ i))
        Subset.rfl hS (hv i) ?_⟩
      simp only [R, rep_restrictCLM]
      exact hf
    choose f hf using hpre
    exact ⟨∑ i, f i, by rw [map_sum, hsum]; exact Finset.sum_congr rfl fun i _ => hf i⟩

end EdgeLebesgue

end KapustinWitten

end
