/-
The weighted spaces of two atlases and the linearisation on them.
-/
import Canon.Lemmas.Gauge.NahmPole.Refine.Cut

/-!
# Independence of the atlas

The weighted spaces of two atlases are equivalent through those of their union, by restriction,
and the equivalences carry the linearisation on one atlas to the linearisation on the other.  So
properties of the linearisation such as being Fredholm can be checked on an adapted atlas.

## Main results

* `KapustinWitten.Atlas.exists_equiv_subAtlas`: the equivalences with a subatlas.
* `KapustinWitten.exists_equiv_atlas`: the equivalences between two atlases.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W] {𝔸 : Type*} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

omit [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] in
/-- Moving a value is linear in it. -/
theorem conjTarget_pullTarget_smul (σ : 𝔸 →ₗ[ℝ] 𝔸) (J : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ)
    (v : Target 𝔸) :
    conjTarget σ (pullTarget J (r • v)) = r • conjTarget σ (pullTarget J v) := by
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · simp only [conjTarget, pullTarget, pullTwo, Prod.smul_fst, Pi.smul_apply, map_sum, map_smul,
      Finset.smul_sum, smul_comm r]
  · simp [conjTarget, pullTarget]
  · simp [conjTarget, pullTarget]

/-- **The weighted spaces of a subatlas.**  Restriction gives equivalences that carry the
linearisation on either atlas to that on the other. -/
theorem Atlas.exists_equiv_subAtlas (𝒰 : Atlas P o) {n : ℕ} (σ : Fin n → Fin 𝒰.size)
    (hσ : ∀ x, ∃ i, x ∈ 𝒰.core (σ i)) (lam : ℝ) :
    ∃ e : EdgeSobolev 𝒰 lam ≃L[ℝ] EdgeSobolev (𝒰.subAtlas σ hσ) lam,
      ∃ e' : EdgeLebesgue 𝒰 (lam - 1) ≃L[ℝ] EdgeLebesgue (𝒰.subAtlas σ hσ) (lam - 1),
        ∀ (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
          (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P),
        (∀ T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1),
          IsLinearisationOn g F T → IsLinearisationOn (𝒰 := 𝒰.subAtlas σ hσ) (lam := lam) g F
            ((e' : _ →L[ℝ] _).comp (T.comp (e.symm : _ →L[ℝ] _)))) ∧
        ∀ T : EdgeSobolev (𝒰.subAtlas σ hσ) lam →L[ℝ]
            EdgeLebesgue (𝒰.subAtlas σ hσ) (lam - 1),
          IsLinearisationOn g F T → IsLinearisationOn (𝒰 := 𝒰) (lam := lam) g F
            ((e'.symm : _ →L[ℝ] _).comp (T.comp (e : _ →L[ℝ] _))) := by
  have b1 := EdgeSobolev.restrictCLM_bijective (𝒰 := 𝒰) lam σ hσ
  have b2 := EdgeLebesgue.restrictCLM_bijective (𝒰 := 𝒰) (lam - 1) σ hσ
  set e : EdgeSobolev 𝒰 lam ≃L[ℝ] EdgeSobolev (𝒰.subAtlas σ hσ) lam :=
    ContinuousLinearEquiv.ofBijective (EdgeSobolev.restrictCLM (𝒰 := 𝒰) lam σ hσ)
      (LinearMap.ker_eq_bot.2 b1.1) (LinearMap.range_eq_top.2 b1.2) with he
  set e' : EdgeLebesgue 𝒰 (lam - 1) ≃L[ℝ] EdgeLebesgue (𝒰.subAtlas σ hσ) (lam - 1) :=
    ContinuousLinearEquiv.ofBijective (EdgeLebesgue.restrictCLM (𝒰 := 𝒰) (lam - 1) σ hσ)
      (LinearMap.ker_eq_bot.2 b2.1) (LinearMap.range_eq_top.2 b2.2) with he'
  have hrep : ∀ (f : EdgeSobolev 𝒰 lam) (i : Fin n), (e f).rep i = f.rep (σ i) := fun f i => rfl
  have hrep' : ∀ (u : EdgeLebesgue 𝒰 (lam - 1)) (i : Fin n), (e' u).rep i = u.rep (σ i) :=
    fun u i => rfl
  refine ⟨e, e', fun g F => ⟨fun T hT f' i => ?_, fun T hT f a => ?_⟩⟩
  · have h := hT (e.symm f') (σ i)
    rw [← hrep (e.symm f') i, ← hrep' (T (e.symm f')) i, e.apply_symm_apply] at h
    exact h
  · set h := e'.symm (T (e f))
    have hh : ∀ i, ∀ᵐ w ∂volume.restrict (𝒰.region (σ i)), h.rep (σ i) w = w 3 ^ (1 - lam) •
        linearization g F (𝒰.chart (σ i)) (𝒰.triv (σ i)) w
          (unweight lam (w 3) (f.rep (σ i) w).1, unweight lam (w 3) (f.rep (σ i) w).2) :=
      fun i => by
        have hi := hT (e f) i
        rw [hrep f i, ← e'.apply_symm_apply (T (e f)), hrep' h i] at hi
        exact hi
    obtain ⟨w1, w2⟩ := f.isWeightedForm_rep
    have hm : ∀ c, MemLp (fun z => (f.rep c z).1) 2 (volume.restrict (𝒰.region c)) ∧
        MemLp (fun z => (f.rep c z).2) 2 (volume.restrict (𝒰.region c)) :=
      fun c => memLp_prod_iff.1 (Lp.memLp (f.1 c))
    show ∀ᵐ z ∂volume.restrict (𝒰.region a), h.rep a z = z 3 ^ (1 - lam) •
      linearization g F (𝒰.chart a) (𝒰.triv a) z
        (unweight lam (z 3) (f.rep a z).1, unweight lam (z 3) (f.rep a z).2)
    filter_upwards [eventually_all.2 fun i =>
        (isWeightedValue_coe h.2).transportValue_ae_eq a (σ i),
      eventually_all.2 fun i => 𝒰.ae_comp_change a (σ i) (hh i),
      eventually_all.2 fun i => w1.unweight_ae_eq (fun c => (hm c).1) a (σ i),
      eventually_all.2 fun i => w2.unweight_ae_eq (fun c => (hm c).2) a (σ i),
      ae_restrict_mem (𝒰.isOpen_region a).measurableSet] with z ht hz e1 e2 hza
    obtain ⟨i, hi⟩ := hσ (param (𝒰.chart a) z)
    have hO : z ∈ 𝒰.overlap a (σ i) := ⟨hza, hi⟩
    have hy : (0 : ℝ) < z 3 := hza.2
    have hy' : (0 : ℝ) < 𝒰.change a (σ i) z 3 := (𝒰.change_mem_region hO).2
    have hc : (𝒰.change a (σ i) z 3 / z 3) ^ (lam - 1) * 𝒰.change a (σ i) z 3 ^ (1 - lam) =
        z 3 ^ (1 - lam) := by
      rw [Real.div_rpow hy'.le hy.le, show (1 - lam) = -(lam - 1) by ring, Real.rpow_neg hy'.le,
        Real.rpow_neg hy.le, div_mul_eq_mul_div, mul_inv_cancel₀
          (Real.rpow_pos_of_pos hy' _).ne', one_div]
    rw [show h.rep a z = _ from ht i hi, e1 i hi, e2 i hi, 𝒰.linearizationAt_change g F hO
      (unweight lam (𝒰.change a (σ i) z 3) (f.rep (σ i) (𝒰.change a (σ i) z)).1,
        unweight lam (𝒰.change a (σ i) z 3) (f.rep (σ i) (𝒰.change a (σ i) z)).2),
      show h.1 (σ i) (𝒰.change a (σ i) z) = _ from hz i hi,
      Atlas.transportValue, conjTarget_pullTarget_smul, smul_smul, hc]

/-- **Independence of the atlas.**  The weighted spaces of two atlases are equivalent, by
equivalences that carry the linearisation on the one to the linearisation on the other. -/
theorem exists_equiv_atlas (𝒰 𝒱 : Atlas P o) (lam : ℝ) :
    ∃ e : EdgeSobolev 𝒰 lam ≃L[ℝ] EdgeSobolev 𝒱 lam,
      ∃ e' : EdgeLebesgue 𝒰 (lam - 1) ≃L[ℝ] EdgeLebesgue 𝒱 (lam - 1),
        ∀ (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
          (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P)
          (T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)),
          IsLinearisationOn g F T → IsLinearisationOn g F ((e' : _ →L[ℝ] _).comp
            (T.comp (e.symm : _ →L[ℝ] _)) : EdgeSobolev 𝒱 lam →L[ℝ] EdgeLebesgue 𝒱 (lam - 1)) := by
  have h1 : ∀ x, ∃ i, x ∈ (𝒰.merge 𝒱).core (Fin.castAdd 𝒱.size i) := fun x =>
    (𝒰.exists_mem_core x).imp fun i hi => by simpa [Atlas.merge] using hi
  have h2 : ∀ x, ∃ i, x ∈ (𝒰.merge 𝒱).core (Fin.natAdd 𝒰.size i) := fun x =>
    (𝒱.exists_mem_core x).imp fun i hi => by simpa [Atlas.merge] using hi
  have k1 := (𝒰.merge 𝒱).exists_equiv_subAtlas (Fin.castAdd 𝒱.size) h1 lam
  have k2 := (𝒰.merge 𝒱).exists_equiv_subAtlas (Fin.natAdd 𝒰.size) h2 lam
  rw [Atlas.subAtlas_merge_left] at k1
  rw [Atlas.subAtlas_merge_right] at k2
  obtain ⟨a, a', ha⟩ := k1
  obtain ⟨b, b', hb⟩ := k2
  refine ⟨a.symm.trans b, a'.symm.trans b', fun g F T hT => ?_⟩
  have := (hb g F).1 _ ((ha g F).2 T hT)
  exact this

end KapustinWitten

end
