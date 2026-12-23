/-
Bundles over an orbifold which are isomorphic near each point by conjugations are twists.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConjugations
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Twists
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueRelative

/-!
# Twists from conjugations

Let two bundles of quaternion algebras over a four-orbifold be isomorphic over open sets, by
conjugations with unit quaternions off a set which does not separate.  If the ratios of these are
continuous there, then they extend to smooth sections, and one of the bundles is a twist of the
other one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsIsoOver.eq_of_dense`: isomorphisms which are the same
  on a dense set.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isTwist_of_isConjugation`: **twists**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {V : Set M}

/-- **Isomorphisms which are the same on a dense set** are the same. -/
theorem IsIsoOver.eq_of_dense {O : Set M} {U U' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F'.IsIsoOver F O U)
    (h' : F'.IsIsoOver F O U') (hV : Dense (proj ⁻¹' V : Set (Cover I M)))
    (hU : ∀ x ∈ O ∩ V, U x = U' x) {x : M} (hx : x ∈ O) : U x = U' x := by
  refine LinearIsometryEquiv.ext fun q => ?_
  set k := T.cover.index (lift x)
  let f (y : Cover I M) : ℍ[ℝ] := (F.cover.turn k y).symm (F.cover.turn k (lift x) (U x q))
  have hf : F.cover.IsSmoothAt f (lift x) := contMDiffAt_const.congr_of_eventuallyEq
    (.of_forall fun y => (F.cover.turn k y).apply_symm_apply _)
  have h1 := (h.symm.trans h').isSmoothAt_cover (y := lift x) (by rw [proj_lift]; exact ⟨hx, hx⟩) hf
  have h2 := h1.eq_of_dense hf hV <| by
    filter_upwards [(continuous_proj.tendsto' _ x (proj_lift x)).eventually
      (h.choose.mem_nhds hx)] with y hy hyV
    simp [hU _ ⟨hy, hyV⟩]
  rw [proj_lift] at h2
  simpa [f] using h2.symm

/-- **Bundles which are isomorphic near each point by conjugations** are twists of each other, if
the ratios of these are continuous.  Over `s none` the bundles are the same.  Over `V` the functions
of the twist are the inverses of the unit quaternions. -/
theorem exists_isTwist_of_isConjugation (hM : IsLocallyDouble I M)
    (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I M))ᶜ)
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I M)))
    (hF : ∀ x ∈ V, ∀ q, F.IsSmoothAt (fun _ => q) x) (hT : T'.IsIdentification T (.refl M))
    {κ : Type} {s : Option κ → Set M} {hs : ∀ k, IsOpen (s k)} (hsM : ∀ x, ∃ k, x ∈ s k)
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (.ofSet (s none) (hs none)))
    {g : Option κ → M → ℍ[ℝ]} (hg : ∀ k, F.IsConjugation F' (.ofSet (s k) (hs k)) V (g k))
    (hg1 : ∀ x, g none x = 1)
    (hgg : ∀ k l, ContinuousOn (fun x => (g k x)⁻¹ * g l x) (s k ∩ s l ∩ V)) :
    ∃ v : Option κ → M → ℍ[ℝ], F'.IsTwist F s v ∧ (∀ x, v none x = 1) ∧
      ∀ k, ∀ x ∈ s k ∩ V, v k x = (g k x)⁻¹ := by
  have hD := hV.dense_compl
  rw [compl_compl] at hD
  have hg0 (k : Option κ) (x : M) : g k x ≠ 0 := (hg k).ne_zero x
  have hso (k l : Option κ) : IsOpen (s k ∩ s l) := (hs k).inter (hs l)
  -- the ratios are sections
  have hg' (k : Option κ) : F.IsConjugation F' ((OpenPartialHomeomorph.refl M).restrOpen _ (hs k)) V
      (g k) := (hg k).of_eqOn (fun x hx => hx.2) fun _ _ => rfl
  choose S hS using fun k l => (hg' k).exists_ratio hV hVr (hg' l) hM (subset_univ _)
    (subset_univ _) (fun x hx => hF x hx.2) (hgg k l)
  have hS1 {k l : Option κ} {x : M} (hx : x ∈ s k ∩ s l) : ‖S k l x‖ = 1 := by
    refine tendsto_nhds_unique_of_frequently_eq (hS k l x hx).1.continuousAt_norm.tendsto
      tendsto_const_nhds (((continuous_proj.tendsto' _ x (proj_lift x)).frequently
        (mem_closure_iff_frequently.1 (hD (lift x)))).mp ?_)
    filter_upwards [(hso k l).mem_nhds hx] with y hy hyV
    rw [(hS k l y hy).2 hyV, norm_mul, norm_inv, (hg k).norm_eq_one, (hg l).norm_eq_one, inv_one,
      one_mul]
  -- the isomorphisms
  have h1 (k : Option κ) : ∃ R, F'.IsIsoOver F (s k) R ∧ (k = none → R = fun _ => .refl ℝ ℍ[ℝ]) ∧
      ∀ x ∈ s k ∩ V, ∀ q, R x q = (g k x)⁻¹ * q * g k x := by
    obtain _ | i := k
    · exact ⟨_, ⟨hs none, 0, isBundleMap_of_isIdentification h⟩, fun _ => rfl,
        fun x _ q => by simp [hg1]⟩
    · obtain ⟨U, b, hU, hUg⟩ := exists_isBundleMap_of_isConjugation hT.symm (hs _) (hg (some i))
      refine ⟨_, IsIsoOver.symm ⟨_, b, hU⟩, by simp, fun x hx q => ?_⟩
      rw [LinearIsometryEquiv.symm_apply_eq, hUg x hx.1 hx.2 (hVr (by
        rw [mem_preimage, proj_lift]; exact hx.2))]
      simp [mul_assoc, hg0]
  choose R hR hR1 hRg using h1
  refine exists_isTwist_of_cocycle hsM hR (fun x q => by rw [hR1 none rfl]; rfl)
    (S := fun i => S (some i)) (fun {i k x} hi hk => ⟨(hS _ _ x ⟨hi, hk⟩).1, hS1 ⟨hi, hk⟩, ?_⟩)
    (fun {i j k x} hi hj hk => ?_) (w := fun k x => (g k x)⁻¹) fun x hx =>
      ⟨by rw [hg1, inv_one], fun k hk => ⟨by rw [norm_inv, (hg k).norm_eq_one, inv_one],
        fun q => by rw [hRg k x ⟨hk, hx⟩, inv_inv], fun i hi => by
          rw [(hS _ _ x ⟨hi, hk⟩).2 hx, mul_inv_cancel_right₀ (hg0 k x)]⟩⟩
  · obtain ⟨W, b, hW, hWS⟩ := exists_isBundleMap_conj (F := F) (hso (some i) k)
      (g := fun x => (S (some i) k x)⁻¹) fun x hx => ⟨isSmoothAt_inv (hS _ _ x hx).1
        (norm_ne_zero_iff.1 (by simp [hS1 hx])), by simp [hS1 hx]⟩
    have h2 := ((hR (some i)).mono (hso _ k) inter_subset_left).eq_of_dense
      (((hR k).trans ⟨_, b, hW⟩).mono (hso (some i) k) fun x hx => ⟨hx.2, hx⟩) hD
      (fun x hx => LinearIsometryEquiv.ext fun q => ?_) ⟨hi, hk⟩
    · intro q
      rw [h2, LinearIsometryEquiv.trans_apply, hWS x ⟨hi, hk⟩, inv_inv]
    · rw [LinearIsometryEquiv.trans_apply, hWS x hx.1, hRg _ x ⟨hx.1.1, hx.2⟩,
        hRg _ x ⟨hx.1.2, hx.2⟩, (hS _ _ x hx.1).2 hx.2]
      simp [mul_assoc, hg0]
  · have h2 := InstantonKnot.MetricBundle.IsSmoothAt.eq_of_dense
      (isSmoothAt_mul (hS _ _ x ⟨hi, hj⟩).1 (hS _ _ x ⟨hj, hk⟩).1) (hS _ _ x ⟨hi, hk⟩).1 hD <| by
        filter_upwards [(continuous_proj.tendsto' _ x (proj_lift x)).eventually
          (((hso (some i) (some j)).inter (hs k)).mem_nhds ⟨⟨hi, hj⟩, hk⟩)] with y ⟨hy, hyk⟩ hyV
        simp [(hS _ _ _ hy).2 hyV, (hS _ _ _ ⟨hy.2, hyk⟩).2 hyV, (hS _ _ _ ⟨hy.1, hyk⟩).2 hyV,
          mul_assoc, hg0]
    simpa only [Function.comp_apply, proj_lift] using h2

end FurtherProofs.Orbifold.QuaternionBundle
