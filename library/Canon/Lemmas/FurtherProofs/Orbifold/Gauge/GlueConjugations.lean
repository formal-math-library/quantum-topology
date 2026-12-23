/-
Isomorphisms of bundles over orbifolds from local ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reidentify
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Defect
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationRatio
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.OfFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Slices

/-!
# Local isomorphisms glue

Let two bundles of quaternion algebras over an orbifold be isomorphic near each point of a compact
set, and let the isomorphisms be conjugations by unit quaternions off a set which does not separate.
If the ratios of these are continuous there, then they are smooth sections.  So a section which fits
to them gives an isomorphism off its zeros.  Over a three-dimensional orbifold there is one without
zeros on the compact set.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_isConjugation`: isomorphisms from
  sections.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConjugation`: **local isomorphisms glue** over
  a three-dimensional orbifold.
-/

open scoped Manifold Topology Quaternion
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot.Official (conjugation)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']

private theorem star_eq {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : star q = q⁻¹ := by
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, mul_one, Quaternion.coe_one]

/-- Unit quaternions which differ by smooth sections from those of local isomorphisms are those of
an isomorphism. -/
private theorem isConjugation_of_forall {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'}
    {V O : Set X} (hD : Dense (proj ⁻¹' V : Set (Cover I X)))
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X))) (hO : IsOpen O) {u : X → ℍ[ℝ]}
    (hu : ∀ x, ‖u x‖ = 1)
    (h : ∀ x ∈ j.source ∩ O, ∃ (A : Set X) (hA : IsOpen A) (g v : X → ℍ[ℝ]), x ∈ A ∧
      F.IsConjugation F' (j.restrOpen A hA) V g ∧ (∀ y, ‖v y‖ = 1) ∧
      (∀ y ∈ A ∩ O, F.IsSmoothAt v y) ∧ ∀ y ∈ V, g y * v y = u y) :
    F.IsConjugation F' (j.restrOpen O hO) V u := by
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  refine QuaternionBundle.isConjugation_of_dense hD hu fun x hx => ?_
  obtain ⟨A, hA, g, v, hxA, hg, hv, hvs, hgv⟩ := h x hx
  obtain ⟨U, hU, -, hUg⟩ := hg.exists_isCovered
  obtain ⟨e, W, he⟩ := hU x ⟨hx.1, hxA⟩
  have h1 : F.cover.IsCovered F.cover (.ofSet _ ((hA.inter hO).preimage continuous_proj))
      fun y => conjugation (v (proj y)) (hv _) :=
    InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ => by
      have h2 := MetricBundle.isSmoothAt_proj.1 (hvs _ hy)
      refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
        (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
          (InstantonKnot.QuaternionBundle.isSmoothAt_inv (Q := F.onCover) h2 (h0 (hv _))) hφ)
            h2).congr_of_eventuallyEq (.of_forall fun z => ?_)
      exact congrArg (fun q => q * φ z * v (proj z)) (star_eq (hv _))
  refine ⟨_, _, ((isLift_ofSet (hA.inter hO) ⟨hxA, hx.2⟩).trans he.toIsLift).congr fun y hy =>
    ⟨⟨(he.proj_mem_source hy.2).1, hy.1.2⟩, rfl⟩, h1.trans he.isCovered contMDiffOn_id,
    fun y hy hyV q => ?_⟩
  show W y (v (proj y) * q * star (v (proj y))) = _
  rw [he.apply_eq hy.2 (.inr (hVr hyV)), hUg _ ⟨he.proj_mem_source hy.2, hyV⟩, star_eq (hv _),
    ← hgv _ hyV]
  simp [mul_assoc]

section

variable {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}

/-- **Isomorphisms from sections.**  Local isomorphisms are conjugations by the unit quaternions
`g k` over the set `V`, whose complement does not separate, and the ratios of these are continuous
there.  Then other values off `V` give unit quaternions `g' k` with smooth ratios, and each section
`f` relative to these gives an isomorphism off its zeros. -/
theorem QuaternionBundle.exists_forall_isConjugation (h : IsLocallyDouble I X)
    (F : QuaternionBundle T) (F' : QuaternionBundle T') {j : OpenPartialHomeomorph X X'} {V : Set X}
    (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I X))ᶜ)
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X)))
    (hF : ∀ x ∈ j.source ∩ V, ∀ q, F.IsSmoothAt (fun _ => q) x) {κ : Type*} {A : κ → Set X}
    {hA : ∀ k, IsOpen (A k)} {g : κ → X → ℍ[ℝ]} (hAj : ∀ k, A k ⊆ j.source)
    (hg : ∀ k, F.IsConjugation F' (j.restrOpen (A k) (hA k)) V (g k))
    (hgg : ∀ k l, ContinuousOn (fun x => (g k x)⁻¹ * g l x) (A k ∩ A l ∩ V)) :
    ∃ g' : κ → X → ℍ[ℝ], (∀ k x, ‖g' k x‖ = 1) ∧ (∀ k, EqOn (g' k) (g k) V) ∧
      (∀ k l, ∀ x ∈ A k ∩ A l, F.IsSmoothAt (fun y => (g' k y)⁻¹ * g' l y) x) ∧
      ∀ f : X → ℍ[ℝ], (∀ k, ∀ x ∈ A k, F.IsSmoothAt (fun y => (g' k y)⁻¹ * f y) x) →
        ∃ (hO : IsOpen {x | x ∈ ⋃ k, A k ∧ f x ≠ 0}) (u : X → ℍ[ℝ]),
          (∀ x, f x ≠ 0 → u x = ‖f x‖⁻¹ • f x) ∧ F.IsConjugation F' (j.restrOpen _ hO) V u ∧
            ∀ k, ContinuousOn (fun x => (g k x)⁻¹ * u x)
              (A k ∩ {x | x ∈ ⋃ k, A k ∧ f x ≠ 0} ∩ V) := by
  classical
  have hD := hV.dense_compl
  rw [compl_compl] at hD
  have hD' (x : X) : ∃ᶠ y in 𝓝 (lift x : Cover I X), proj y ∈ V := mem_closure_iff_frequently.1
    (hD (lift x))
  have hp (x : X) : Tendsto proj (𝓝 (lift x : Cover I X)) (𝓝 x) :=
    continuous_proj.tendsto' _ x (proj_lift x)
  have h0 (k : κ) (x : X) : g k x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hg k).norm_eq_one])
  -- the ratios
  choose s hs using fun k l =>
    (hg k).exists_ratio hV hVr (hg l) h (hAj k) (hAj l)
      (fun x hx => hF x ⟨hAj k hx.1.1, hx.2⟩) (hgg k l)
  have hs1 {k l x} (hx : x ∈ A k ∩ A l) : ‖s k l x‖ = 1 := by
    refine tendsto_nhds_unique_of_frequently_eq (hs k l x hx).1.continuousAt_norm.tendsto
      tendsto_const_nhds (((hp x).frequently (hD' x)).mp ?_)
    filter_upwards [((hA k).inter (hA l)).mem_nhds hx] with y hy hyV
    rw [(hs k l y hy).2 hyV, norm_mul, norm_inv, (hg k).norm_eq_one, (hg l).norm_eq_one, inv_one,
      one_mul]
  have hss {k l m x} (hk : x ∈ A k) (hl : x ∈ A l) (hm : x ∈ A m) :
      s k l x * s l m x = s k m x := by
    have h1 := InstantonKnot.MetricBundle.IsSmoothAt.eq_of_frequently
      (isSmoothAt_mul (hs k l x ⟨hk, hl⟩).1 (hs l m x ⟨hl, hm⟩).1) (hs k m x ⟨hk, hm⟩).1
      ((hD' x).mp ?_)
    · rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h1
    · filter_upwards [(hp x).eventually (((hA k).inter ((hA l).inter (hA m))).mem_nhds
        ⟨hk, hl, hm⟩)] with y hy hyV
      show s k l (proj y) * s l m (proj y) = s k m (proj y)
      rw [(hs k l _ ⟨hy.1, hy.2.1⟩).2 hyV, (hs l m _ hy.2).2 hyV, (hs k m _ ⟨hy.1, hy.2.2⟩).2 hyV,
        mul_assoc, mul_inv_cancel_left₀ (h0 l _)]
  -- other values of the given quaternions off `V`, for which the ratios are these sections
  choose ι hι using fun x (hx : x ∈ ⋃ k, A k) => mem_iUnion.1 hx
  let g' (k : κ) (x : X) : ℍ[ℝ] :=
    if hx : x ∈ A k ∧ x ∉ V then s (ι x (mem_iUnion_of_mem k hx.1)) k x else g k x
  have hg1 (k : κ) (x : X) : ‖g' k x‖ = 1 := by
    by_cases hx : x ∈ A k ∧ x ∉ V
    · rw [show g' k x = _ from dif_pos hx, hs1 ⟨hι _ _, hx.1⟩]
    · rw [show g' k x = _ from dif_neg hx, (hg k).norm_eq_one]
  have hg0 (k : κ) (x : X) : g' k x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1])
  have hgV {k x} (hx : x ∈ V) : g' k x = g k x := dif_neg fun h => h.2 hx
  have hgs {k l x} (hx : x ∈ A k ∩ A l) : (g' k x)⁻¹ * g' l x = s k l x := by
    by_cases hxV : x ∈ V
    · rw [hgV hxV, hgV hxV, (hs k l x hx).2 hxV]
    · rw [inv_mul_eq_iff_eq_mul₀ (hg0 k x), show g' k x = _ from dif_pos ⟨hx.1, hxV⟩,
        show g' l x = _ from dif_pos ⟨hx.2, hxV⟩, hss (hι _ _) hx.1 hx.2]
  refine ⟨g', hg1, fun k x => hgV, fun k l x hx => (hs k l x hx).1.congr_of_eventuallyEq ?_,
    fun f hf => ?_⟩
  · filter_upwards [((hA k).inter (hA l)).mem_nhds hx] with y hy using hgs hy
  -- the isomorphism of a section
  have hO : IsOpen {x | x ∈ ⋃ k, A k ∧ f x ≠ 0} := isOpen_iff_mem_nhds.2 fun x ⟨hx, hx0⟩ => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    filter_upwards [(hA k).mem_nhds hk, (hf k x hk).continuousAt_norm.eventually_ne
      (norm_ne_zero_iff.2 (mul_ne_zero (inv_ne_zero (hg0 k x)) hx0))] with y hy hy'
    exact ⟨mem_iUnion_of_mem k hy, right_ne_zero_of_mul (norm_ne_zero_iff.1 hy')⟩
  let u (x : X) : ℍ[ℝ] := if f x = 0 then 1 else ‖f x‖⁻¹ • f x
  have hu (x : X) : ‖u x‖ = 1 := by
    by_cases hx : f x = 0
    · exact (congrArg norm (if_pos hx)).trans norm_one
    · exact (congrArg norm (if_neg hx)).trans (norm_smul_inv_norm hx)
  have hgu {k x} (hx : x ∈ A k ∩ {x | x ∈ ⋃ k, A k ∧ f x ≠ 0}) :
      F.IsSmoothAt (fun y => (g' k y)⁻¹ * u y) x := by
    refine (isSmoothAt_inv_norm_smul (hf k x hx.1)
      (mul_ne_zero (inv_ne_zero (hg0 k x)) hx.2.2)).2.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hx.2] with y hy
    rw [show u y = _ from if_neg hy.2, norm_mul, norm_inv, hg1, inv_one, one_mul, mul_smul_comm]
  refine ⟨hO, u, fun x hx => if_neg hx, isConjugation_of_forall hD hVr hO hu fun x hx => ?_,
    fun k x hx => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx.2.1
    refine ⟨A k, hA k, g k, fun y => (g' k y)⁻¹ * u y, hk, hg k, fun y => ?_, fun y => hgu,
      fun y hy => ?_⟩
    · rw [norm_mul, norm_inv, hg1, hu, inv_one, one_mul]
    · beta_reduce
      rw [hgV hy, mul_inv_cancel_left₀ (h0 k y)]
  · have h1 := ((hgu hx.1).add (hF x ⟨hAj k hx.1.1, hx.2⟩ (-((g' k x)⁻¹ * u x)))).continuousAt_norm
    have h2 : ContinuousAt (fun y => (g' k y)⁻¹ * u y) x :=
      tendsto_iff_norm_sub_tendsto_zero.2 (by simpa [ContinuousAt, sub_eq_add_neg] using h1)
    exact h2.continuousWithinAt.congr (fun y hy => by rw [hgV hy.2]) (by rw [hgV hx.2])

end

variable [T2Space X] {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3}

/-- **Local isomorphisms glue** near a compact set.  They are conjugations by unit quaternions over
the set `V`, whose complement does not separate, and the ratios of these are continuous there. -/
theorem QuaternionBundle.exists_isConjugation (h : IsLocallyDouble I X) (F : QuaternionBundle T)
    (F' : QuaternionBundle T') {j : OpenPartialHomeomorph X X'} {V : Set X}
    (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I X))ᶜ)
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I X)))
    (hF : ∀ x ∈ j.source ∩ V, ∀ q, F.IsSmoothAt (fun _ => q) x) {κ : Type*} {A : κ → Set X}
    {hA : ∀ k, IsOpen (A k)} {g : κ → X → ℍ[ℝ]} (hAj : ∀ k, A k ⊆ j.source)
    (hg : ∀ k, F.IsConjugation F' (j.restrOpen (A k) (hA k)) V (g k))
    (hgg : ∀ k l, ContinuousOn (fun x => (g k x)⁻¹ * g l x) (A k ∩ A l ∩ V)) {K : Set X}
    (hK : IsCompact K) (hKA : K ⊆ ⋃ k, A k) :
    ∃ (O : Set X) (hO : IsOpen O) (f : X → ℍ[ℝ]), K ⊆ O ∧ O ⊆ ⋃ k, A k ∧
      F.IsConjugation F' (j.restrOpen O hO) V f ∧
      ∀ k, ContinuousOn (fun x => (g k x)⁻¹ * f x) (A k ∩ O ∩ V) := by
  obtain ⟨g', hg1, -, hgs, h1⟩ := F.exists_forall_isConjugation h F' hV hVr hF hAj hg hgg
  -- a section without zeros
  obtain ⟨f, hf, hf0⟩ := F.exists_forall_mem_ne_zero h hA (g := fun k x => (g' k x)⁻¹)
    (fun k x => inv_ne_zero (norm_ne_zero_iff.1 (by simp [hg1])))
    (by simpa only [inv_inv] using hgs) hK hKA
  obtain ⟨hO, u, -, hu, huc⟩ := h1 f hf
  exact ⟨_, hO, u, fun x hx => ⟨hKA hx, hf0 x hx⟩, fun x hx => hx.1, hu, huc⟩

end FurtherProofs.Orbifold
