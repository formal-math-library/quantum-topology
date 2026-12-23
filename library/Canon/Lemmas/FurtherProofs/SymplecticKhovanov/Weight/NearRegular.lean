/-
Structures near the complex one with regular discs, on an extension of a Kähler submanifold.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EmbeddedForm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedPair
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedShear
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.FormRegular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NearbyPaths

/-!
# Regular structures near the complex one

A manifold extends a Kähler submanifold, and two submanifolds of the latter are isotropic and
transverse.  Then there are structures on the extension, as near to the complex one as one likes and
different from it only near the common points and at times in an open set, for which all discs that
are not constant are regular.

## Main definitions and results

* `SeidelSmith.IsNeckPath p c T C Tα Tβ j ψ K`: the structures.
* `SeidelSmith.exists_isNeckPath`: they exist.
-/

open Set Function EmbeddedKahler HeegaardFloer Manifold
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.Orientation (IsTamedPath IsTamingForm)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold.IsChartExtension (restrictPath)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : Z → X} {P W : Type*} [NormedAddCommGroup P]
  [InnerProductSpace ℂ P] [FiniteDimensional ℂ P] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {ψ : Z → P} {f : X → W} {Tα Tβ A U : Set Z} {T : Set ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

variable (p) in
/-- On the extension `X` of the Kähler submanifold `Z` the path `K` of structures differs from the
complex one only on the compact subset `C` of `Z`, at times in `T`, and at most by the factor `c`.
The discs between two submanifolds of `Z` that are not constant are regular. -/
structure IsNeckPath (c : ℝ) (T : Set ℝ) (C Tα Tβ : Set Z) (j : Z → X) (ψ : Z → P)
    (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  isCompact : IsCompact C
  eq_of_notMem_times : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → K t = complexStructurePath (d := d) X t
  eq_of_notMem_image : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∉ j '' C,
    K t q = complexStructurePath (d := d) X t q
  isTamedStructure : IsTamedStructure ψ C (restrictPath j K)
  norm_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : Z) (v : Fin d → ℂ),
    ‖derivAt ψ x (restrictPath j K t x v)‖ ≤ c * ‖derivAt ψ x v‖
  norm_sq_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : Z) (v : Fin d → ℂ), ‖derivAt ψ x v‖ ^ 2 ≤
    c * symplecticForm (derivAt ψ x v) (derivAt ψ x (restrictPath j K t x v))
  isTamedPath : IsTamedPath (j '' Tα) (j '' Tβ) K
  isRegularDisc : ∀ x y u, IsDiscBetween (j '' Tα) (j '' Tβ) K x y u → (∃ z z', u z ≠ u z') →
    IsRegularDisc p K (j '' Tα) (j '' Tβ) x y u

/-- **Regular structures near the complex one** exist. -/
theorem exists_isNeckPath (hj : IsChartExtension (Fin d → ℂ) j)
    (hψ : IsKahlerEmbedding (d := d) ψ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ f) (hfc : Topology.IsClosedEmbedding f)
    (hfd : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) f x)) (L : P →ₗᵢ[ℝ] W) {c₀ : W}
    (hfA : ∀ z ∈ A, ∀ᶠ y in 𝓝 z, f (j y) = c₀ + L (ψ y))
    (hT : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed (j '' Tα)) (hβ : IsClosed (j '' Tβ))
    (hfin : (Tα ∩ Tβ).Finite) (hαA : Tα ⊆ A) (hβA : Tβ ⊆ A)
    (hα' : ∀ x ∈ Tα, ∀ v ∈ tangentVectors (d := d) Tα x, ∀ w ∈ tangentVectors (d := d) Tα x,
      inducedForm ψ x v w = 0)
    (hβ' : ∀ x ∈ Tβ, ∀ v ∈ tangentVectors (d := d) Tβ x, ∀ w ∈ tangentVectors (d := d) Tβ x,
      inducedForm ψ x v w = 0)
    (hU : IsOpen U) (hTU : Tα ∩ Tβ ⊆ U) (hUA : U ⊆ A) (hTo : IsOpen T)
    (hT' : (T ∩ Ioo (0 : ℝ) 1).Nonempty) {c : ℝ} (hc : 1 < c) (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ C ⊆ U, ∃ K, IsNeckPath (d := d) p c T C Tα Tβ j ψ K := by
  have hemb : Topology.IsClosedEmbedding ψ := ⟨hψ.1.isEmbedding, hψ.2.1⟩
  have : FiniteDimensional ℝ P := FiniteDimensional.complexToReal P
  have : LocallyCompactSpace Z := hemb.locallyCompactSpace
  obtain ⟨C, hC, hTC, hCU⟩ := exists_compact_between hfin.isCompact hU hTU
  have hΩ := isSmoothForm_embeddedForm (e := f) hI hf hfd
  have hi : ∀ x, IsTamingForm (embeddedForm (d := d) f x) := fun x =>
    isTamingForm_embeddedForm (hfd x)
  have hΩA : ∀ x ∈ A, embeddedForm (d := d) f (j x) = kahlerForm (d := d) ψ x := fun x hx =>
    embeddedForm_eq_kahlerForm hψ hj ((hf _).mdifferentiableAt (by simp)) L c₀ (hfA x hx)
  have him (S : Set Z) (hSA : S ⊆ A) (hS : ∀ x ∈ S, ∀ v ∈ tangentVectors (d := d) S x,
      ∀ w ∈ tangentVectors (d := d) S x, inducedForm ψ x v w = 0) :
      ∀ x ∈ j '' S, ∀ v ∈ tangentVectors (d := d) (j '' S) x,
        ∀ w ∈ tangentVectors (d := d) (j '' S) x, embeddedForm (d := d) f x v w = 0 := by
    rintro _ ⟨x, hx, rfl⟩ v hv w hw
    rw [hj.tangentVectors_image] at hv hw
    rw [hΩA x (hSA hx)]
    exact hS x hx v hv w hw
  have hin : j '' Tα ∩ j '' Tβ = j '' (Tα ∩ Tβ) := (image_inter hj.isOpenEmbedding.injective).symm
  obtain ⟨G, -, hGd, hG⟩ := hΩ.exists_isGδ_dense_isRegularDisc (U := j '' interior C) (T := T)
    (J₀ := complexStructurePath (d := d) X) hi hI hp hp' (hj.isStraightPair_image hT) hα hβ
    (hin ▸ hfin.image j) (him _ hαA hα') (him _ hβA hβ') hf hfc hfd
    (hj.isOpenEmbedding.isOpenMap _ isOpen_interior) (hin ▸ image_mono hTC) hTo hT'
  have hJ₀ : complexStructurePath (d := d) X ∈ timedPaths (embeddedForm (d := d) f)
      (j '' interior C) T (complexStructurePath (d := d) X) := by
    refine mem_timedPaths_iff.2 ⟨⟨(FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients.1
      hI).2, fun s hs x => ⟨⟨hI.1 s hs x, (hi x).map_smul_I, fun v => ?_⟩, fun _ => rfl⟩⟩,
      fun _ _ _ _ => rfl⟩
    by_cases hv : v = 0
    · simp [hv]
    · exact ((hi x).pos v hv).le
  obtain ⟨Q, hQ⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 L.injective)
  let e : X → P := fun x => Q.toContinuousLinearMap (f x - c₀)
  have he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, P) ∞ e :=
    Q.toContinuousLinearMap.contDiff.contMDiff.comp (hf.sub contMDiff_const)
  have hde : ∀ x ∈ A, ∀ v : Fin d → ℂ, derivAt e (j x) v = derivAt ψ x v := fun x hx v => by
    have h1 : e ∘ j =ᶠ[𝓝 x] ψ := (hfA x hx).mono fun y hy => by
      change Q (f (j y) - c₀) = ψ y
      rw [hy, add_sub_cancel_left]
      exact LinearMap.congr_fun hQ (ψ y)
    have h2 := hj.mfderiv_comp ((he (j x)).mdifferentiableAt (by simp))
    exact (DFunLike.congr_fun h2 v).symm.trans (DFunLike.congr_fun h1.mfderiv_eq v)
  have hCA : C ⊆ A := hCU.trans hUA
  have hψd : ∀ (x : Z) {v : Fin d → ℂ}, v ≠ 0 → 0 < ‖derivAt ψ x v‖ := fun x v hv =>
    norm_pos_iff.2 fun h0 => hv (injective_mfderiv_of_isKahlerEmbedding hψ x
      (h0.trans (map_zero (derivAt ψ x)).symm))
  have hI' : ∀ (x : Z) (v : Fin d → ℂ), derivAt ψ x (Complex.I • v) = Complex.I • derivAt ψ x v :=
    hψ.2.2
  have hsym : ∀ a : P, symplecticForm a (Complex.I • a) = ‖a‖ ^ 2 := fun a => by
    rw [symplecticForm, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.I_mul_im]
    exact (congrArg Complex.re (Complex.ofReal_pow ‖a‖ 2)).symm
  have hsm : ∀ K ∈ timedPaths (embeddedForm (d := d) f) (j '' interior C) T
      (complexStructurePath (d := d) X), ∀ x, ContDiffOn ℝ ∞ (PathCoefficients.coefficients K x)
        (FloerAnalysis.PathSpace.chartDomain (Fin d → ℂ) x) := fun K hK => hK.1
  have hc0 : 0 < c := by linarith
  have h1 := eventually_forall_neg hsm (J₀ := ⟨_, hJ₀⟩) he
    (g := fun q => ‖q.2‖ ^ 2 - c ^ 2 * ‖q.1‖ ^ 2) (by fun_prop) (fun t a b => by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring) (hC.image hj.isOpenEmbedding.continuous) (by
      rintro t - _ ⟨x, hx, rfl⟩ (v : Fin d → ℂ) hv
      change ‖derivAt e (j x) (Complex.I • v)‖ ^ 2 - c ^ 2 * ‖derivAt e (j x) v‖ ^ 2 < 0
      rw [hde x (hCA hx), hde x (hCA hx), hI', norm_smul, Complex.norm_I, one_mul]
      have h3 := pow_pos (hψd x hv) 2
      nlinarith [mul_pos h3 (by nlinarith : 0 < c ^ 2 - 1)])
  have h2 := eventually_forall_neg hsm (J₀ := ⟨_, hJ₀⟩) he
    (g := fun q => ‖q.1‖ ^ 2 - c * symplecticForm q.1 q.2) (by
      unfold symplecticForm
      fun_prop) (fun t a b => by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, symplecticForm]
      rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right]
      simp
      ring) (hC.image hj.isOpenEmbedding.continuous) (by
      rintro t - _ ⟨x, hx, rfl⟩ (v : Fin d → ℂ) hv
      change ‖derivAt e (j x) v‖ ^ 2 - c * symplecticForm (derivAt e (j x) v)
        (derivAt e (j x) (Complex.I • v)) < 0
      rw [hde x (hCA hx), hde x (hCA hx), hI', hsym]
      have h3 := pow_pos (hψd x hv) 2
      nlinarith)
  obtain ⟨K, ⟨hK1, hK2⟩, hKG⟩ := mem_closure_iff_nhds.1 (hGd ⟨_, hJ₀⟩) _ (h1.and h2)
  have hK := mem_timedPaths_iff.1 K.2
  obtain ⟨hKt, hKr⟩ := hG K hKG
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∉ j '' C, K.1 t q = complexStructurePath (d := d) X t q :=
    fun t ht q hq => (hK.1.2 t ht q).2 fun h => hq (image_mono interior_subset h)
  have hclose : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : Z) (v : Fin d → ℂ),
      ‖derivAt ψ x (restrictPath j K.1 t x v)‖ ≤ c * ‖derivAt ψ x v‖ ∧ ‖derivAt ψ x v‖ ^ 2 ≤
        c * symplecticForm (derivAt ψ x v) (derivAt ψ x (restrictPath j K.1 t x v)) := by
    intro t ht x v
    by_cases hx : x ∈ C
    · by_cases hv : v = 0
      · have h3 : derivAt ψ x v = 0 := hv ▸ map_zero (derivAt ψ x)
        have h4 : derivAt ψ x (restrictPath j K.1 t x v) = 0 :=
          (congrArg (derivAt ψ x) (hv ▸ map_zero (K.1 t (j x)))).trans (map_zero (derivAt ψ x))
        simp [h3, h4, symplecticForm]
      · have h3 : ‖derivAt e (j x) (K.1 t (j x) v)‖ ^ 2 - c ^ 2 * ‖derivAt e (j x) v‖ ^ 2 < 0 :=
          hK1 t ht (j x) (mem_image_of_mem j hx) v hv
        have h4 : ‖derivAt e (j x) v‖ ^ 2 - c * symplecticForm (derivAt e (j x) v)
            (derivAt e (j x) (K.1 t (j x) v)) < 0 :=
          hK2 t ht (j x) (mem_image_of_mem j hx) v hv
        rw [hde x (hCA hx) v, hde x (hCA hx) (K.1 t (j x) v)] at h3 h4
        exact ⟨le_of_sq_le_sq (by rw [mul_pow]; exact (sub_neg.1 h3).le) (by positivity),
          (sub_neg.1 h4).le⟩
    · have h3 : restrictPath j K.1 t x v = Complex.I • v :=
        congrArg (fun A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => A v) (hout t ht (j x) fun h =>
          hx ((hj.isOpenEmbedding.injective.mem_set_image).1 h))
      rw [h3, hI', hsym, norm_smul, Complex.norm_I, one_mul]
      exact ⟨le_mul_of_one_le_left (norm_nonneg _) hc.le,
        le_mul_of_one_le_left (sq_nonneg _) hc.le⟩
  refine ⟨C, hCU, K.1, hC, fun t ht hTt => funext fun q => hK.2 t ht hTt q, hout,
    ⟨hj.isAlmostComplexPath_restrictPath hKt.1, fun t ht x v hv => ?_, fun t ht x hx => ?_⟩,
    fun t ht x v => (hclose t ht x v).1, fun t ht x v => (hclose t ht x v).2, hKt, hKr⟩
  · have h3 := (hclose t ht x v).2
    exact pos_of_mul_pos_right ((pow_pos (hψd x hv) 2).trans_le h3) hc0.le
  · exact hout t ht (j x) fun h => hx ((hj.isOpenEmbedding.injective.mem_set_image).1 h)

end SeidelSmith
