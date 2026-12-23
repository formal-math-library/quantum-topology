/-
Isomorphisms of bundles over an orbifold which are conjugations on a dense part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueRelative

/-!
# Isomorphisms which are conjugations on a dense part

Two bundles over an orbifold are the same near a closed set.  An isomorphism of them is the
conjugation by given unit quaternions off a set which does not separate.  Then it is a gauge
transformation near the closed set, if its values at the singular points are chosen well.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_eventually_eq`
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T₁ T₂ : MetricFrame I M 4} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {C V : Set M}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} {u : M → ℍ[ℝ]}

/-- **Isomorphisms which are conjugations** off a set which does not separate are so near `C`, where
both bundles are the same. -/
theorem IsBundleMap.exists_eventually_eq (hU : F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b)
    (h₁ : F₁.IsRelative F C) (h₂ : F₂.IsRelative F C) (h : IsLocallyDouble I M)
    (hV : IsNonseparating (proj ⁻¹' V : Set (Cover I M))ᶜ)
    (hVr : proj ⁻¹' V ⊆ (regular : Set (Cover I M)))
    (hF : ∀ x ∈ V, ∀ q, F.IsSmoothAt (fun _ => q) x) (hu : ∀ x ∈ V, ‖u x‖ = 1)
    (huc : ContinuousOn u V) (hUu : ∀ x ∈ V, ∀ q, U x q = (u x)⁻¹ * q * u x) :
    ∃ (U' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b' : M → FormSpace) (g : M → ℍ[ℝ]),
      F₁.IsBundleMap F₂ (.refl M) U' (fun _ => 1) b' ∧ (∀ᶠ x in 𝓝ˢ C,
        (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U' x q = (g x)⁻¹ * q * g x) ∧
          ∀ x ∈ V, U' x = U x ∧ g x = u x := by
  classical
  obtain ⟨K₁, hK₁, -, hKC₁, e₁⟩ := h₁.exists_isIdentification
  obtain ⟨K₂, hK₂, -, hKC₂, e₂⟩ := h₂.exists_isIdentification
  have hO : IsOpen (K₁ᶜ ∩ K₂ᶜ) := hK₁.isOpen_compl.inter hK₂.isOpen_compl
  have h0 {x : M} (hx : x ∈ V) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu x hx])
  have hD := hV.dense_compl
  rw [compl_compl] at hD
  have hc : F.IsConjugation F ((OpenPartialHomeomorph.refl M).restrOpen _ hO) V
      fun x => if x ∈ V then (u x)⁻¹ else 1 := by
    have h1 := e₁.symm.isCovered.trans (hU.isCovered.trans e₂.isCovered)
    refine IsConjugation.of_eqOn ⟨fun x => ?_, _, h1, fun x => hU.map_mul x, fun x hx q => ?_⟩
      (fun x hx => ⟨hx.2.1, mem_univ x, hx.2.2⟩) fun _ _ => rfl
    · split_ifs with hx
      exacts [by rw [norm_inv, hu x hx, inv_one], norm_one]
    · rw [if_pos hx.2, inv_inv]
      exact hUu x hx.2 q
  have hc' : F.IsConjugation F ((OpenPartialHomeomorph.refl M).restrOpen _ hO) V fun _ => 1 :=
    IsConjugation.of_eqOn ⟨fun _ => norm_one, _, F.toMetricBundle.isIdentification_refl.isCovered,
      fun _ _ _ => rfl, fun _ _ _ => by simp⟩ (subset_univ _) fun _ _ => rfl
  obtain ⟨s, hs⟩ := hc.exists_ratio hV hVr hc' h (subset_univ _) (subset_univ _)
    (fun x hx => hF x hx.2) <| (huc.mono inter_subset_right).congr fun x hx => by simp [hx.2]
  rw [inter_self] at hs
  have hsu {x : M} (hx : x ∈ K₁ᶜ ∩ K₂ᶜ) (hxV : x ∈ V) : s x = u x := by
    simpa [hxV] using (hs x hx).2 hxV
  have hs1 {x : M} (hx : x ∈ K₁ᶜ ∩ K₂ᶜ) : ‖s x‖ = 1 := by
    refine tendsto_nhds_unique_of_frequently_eq (hs x hx).1.continuousAt_norm.tendsto
      tendsto_const_nhds (((continuous_proj.tendsto' _ x (proj_lift x)).frequently
        (mem_closure_iff_frequently.1 (hD (lift x)))).mp ?_)
    filter_upwards [hO.mem_nhds hx] with y hy hyV
    rw [hsu hy hyV, hu y hyV]
  obtain ⟨W, c, hW, hWs⟩ := exists_isBundleMap_conj hO fun x hx => ⟨(hs x hx).1, hs1 hx⟩
  have h1 := (isBundleMap_of_isIdentification e₁).trans
    (hW.trans (isBundleMap_of_isIdentification e₂.symm))
  let U' (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ K₁ᶜ ∩ K₂ᶜ then W x else U x
  have hU' {x : M} (hx : x ∈ V) : U' x = U x := by
    by_cases hxO : x ∈ K₁ᶜ ∩ K₂ᶜ
    · refine (if_pos hxO).trans (LinearIsometryEquiv.ext fun q => ?_)
      rw [hWs x hxO, hsu hxO hx, hUu x hx]
    · exact if_neg hxO
  obtain ⟨b', hb'⟩ := exists_isBundleMap_of_forall_dense (F := F₁) (G := F₂) (j := .refl M)
    (U := U') hD (fun x p q => by
      by_cases hx : x ∈ K₁ᶜ ∩ K₂ᶜ
      exacts [by simp only [U', if_pos hx, hW.map_mul], by simp only [U', if_neg hx, hU.map_mul]])
    fun x _ => by
      by_cases hx : x ∈ K₁ᶜ ∩ K₂ᶜ
      · exact ⟨_, _, _, _, h1, ⟨hx.1, hx, hx.2⟩, by simp, if_pos hx, fun y hy =>
          ⟨mem_univ y, rfl, fun _ _ => if_pos hy.2.1⟩⟩
      · exact ⟨_, _, _, _, hU, mem_univ x, rfl, if_neg hx, fun y _ =>
          ⟨mem_univ y, rfl, fun hy _ => hU' hy⟩⟩
  refine ⟨U', b', fun x => if x ∈ K₁ᶜ ∩ K₂ᶜ then s x else u x, hb', ?_, fun x hx =>
    ⟨hU' hx, ite_eq_right_iff.2 fun hxO => hsu hxO hx⟩⟩
  filter_upwards [hO.mem_nhdsSet.2 fun x hx => ⟨disjoint_right.1 hKC₁ hx, disjoint_right.1 hKC₂ hx⟩]
    with x hx
  refine ⟨⟨(hs x hx).1.congr_of_eventuallyEq ?_, by rw [if_pos hx, hs1 hx]⟩, fun q => ?_⟩
  · filter_upwards [hO.mem_nhds hx] with y hy using if_pos hy
  · rw [if_pos hx, ← hWs x hx, show U' x = W x from if_pos hx]

end FurtherProofs.Orbifold.QuaternionBundle
