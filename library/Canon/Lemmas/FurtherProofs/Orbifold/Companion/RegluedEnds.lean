/-
Bundles over a four-orbifold with ends which are the same on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.TwistSections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Twists
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.EndExtension
import Canon.Lemmas.FurtherProofs.Orbifold.SignStrata
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Signs

/-!
# Bundles which are the same on the ends

Infinitely many bundles over a four-orbifold are the same on its ends.  Then two of them are locally
isomorphic by conjugation with functions whose ratios are sections of one of them.  A section of
norm one in these charts would be an isomorphism.  It exists off small holes at finitely many
points, one in each part of the strata which does not reach the ends.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_isReglued`: up to isomorphism the
  bundles are one of them which is changed near these points.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {T T' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {C : Set M}

/-- A twist of the bundle `F` with a section of norm one off a small set is isomorphic to a bundle
which is glued from `F` off this set and `F` over a neighbourhood of it. -/
private theorem IsTwist.exists_isReglued {α : Type*} {s : α → Set M} {v : α → M → ℍ[ℝ]}
    (h : F'.IsTwist F s v) {Q D : Set M} (hQ : IsOpen Q) (hD : IsCompact D) (hQD : Q ⊆ D)
    (hDC : Disjoint D C) {k : M → α} (hk : ∀ x ∈ Q, x ∈ s (k x) ∧ ∀ᶠ y in 𝓝 x, k y = k x)
    {V : Set M} (hV : IsClosed V) (hVQ : V ⊆ Q) {g : M → ℍ[ℝ]}
    (hg : ∀ x ∉ V, ‖g x‖ = 1 ∧ ∀ i, x ∈ s i → F.IsSmoothAt (fun y => v i y * g y) x) :
    ∃ (T'' : MetricFrame I M 4) (F'' : QuaternionBundle T'') (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b : M → FormSpace), F''.IsRelative F C ∧ F''.IsReglued F Q V ∧
        F'.IsBundleMap F'' (.refl M) U (fun _ => 1) b ∧
          ∀ x ∉ V, ∀ q, U x q = (g x)⁻¹ * q * g x := by
  have hw (x) (hx : x ∈ Vᶜ ∩ Q) : F.IsSmoothAt (fun y => (v (k y) y * g y)⁻¹) x ∧
      ‖(v (k x) x * g x)⁻¹‖ = 1 := by
    obtain ⟨h1, h2⟩ := hg x hx.1
    obtain ⟨h3, h4⟩ := hk x hx.2
    have h5 : ‖v (k x) x * g x‖ = 1 := by rw [norm_mul, h.norm_eq, h1, one_mul]
    refine ⟨(isSmoothAt_inv (h2 _ h3) (norm_ne_zero_iff.1 (by simp [h5]))).congr_of_eventuallyEq ?_,
      by rw [norm_inv, h5, inv_one]⟩
    filter_upwards [h4] with y hy
    rw [hy]
  obtain ⟨T'', F'', W, b, b', h1, h2, -⟩ := F.exists_isGlued hV.isOpen_compl hQ
    (compl_subset_iff_union.1 (by rwa [compl_compl])) hw hD hDC hQD
  obtain ⟨U, a, hU, hUg, -⟩ := h.exists_isBundleMap_of_isGlued h2 hk hV subset_rfl hVQ hg
    fun _ _ => rfl
  exact ⟨T'', F'', U, a, h1, ⟨_, _, W, b, b', (compl_compl V).le, hw, h2⟩, hU, hUg⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- A twist of the bundle `F` has a section of norm one off the open set `V`, if this set meets all
parts of strata without ends. -/
private theorem exists_section (W : F.Ends N ε) (hI : ∀ x : M, HasSignChart 4 I x) {V : Set M}
    (hV : IsOpen V) {r : ℝ} (hr : 0 < r) (hVr : ∀ x ∈ V, W.time x ≤ r)
    (hVU : ∀ U, IsClopenOnStrata I U → (∀ x ∈ U, W.time x ≤ 0) → U.Nonempty → (U ∩ V).Nonempty)
    {α : Type*} {s : Option α → Set M} {v : Option α → M → ℍ[ℝ]}
    (h : F'.IsTwist F s v) (hv : ∀ x, v none x = 1)
    (hs : ∀ x, r ≤ W.time x → x ∈ s none) :
    ∃ g : M → ℍ[ℝ], ∀ x ∉ V, ‖g x‖ = 1 ∧ ∀ i, x ∈ s i →
      F.IsSmoothAt (fun y => v i y * g y) x := by
  have hW := W.isEndSystem
  have hτ := hW.contMDiff.continuous
  obtain ⟨f₀, hf₀, hf₁⟩ := h.exists_ne_zero hv
    (isClosed_le continuous_const hτ : IsClosed {x | r ≤ W.time x}) hs
  obtain ⟨f, hf, -, hf0⟩ := F.exists_forall_zero_mem_of_hasSignChart hI h.isOpen h.exists_mem
    (v := v) (fun i x => norm_ne_zero_iff.1 (by simp [h.norm_eq]))
    (fun i j x hx => h.isSmoothAt hx.1 hx.2) hf₀
    (hW.isCompact_le r) (hV.union (isOpen_lt continuous_const hτ : IsOpen {x | 3 * r < W.time x}))
    (fun U hU hU' => by
      by_cases h1 : ∀ x ∈ U, W.time x ≤ 0
      · exact (hVU U hU h1 hU').mono (inter_subset_inter_right _ subset_union_left)
      · push Not at h1
        obtain ⟨x, hx, hx0⟩ := h1
        obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := hW.exists_map_eq hx0
        have h2 (c : ℝ) : ε k * (ε k * c) = c := by rw [← mul_assoc, W.sign_mul_self, one_mul]
        have h3 : (ε k * (4 * r), y) ∈ (W.endAt k).map.source :=
          ((W.endAt k).mem_source_map _).2 (by rw [h2]; positivity)
        refine ⟨(W.endAt k).map (ε k * (4 * r), y),
          ((W.toEnd k).toEnd.map_mem_iff hU y (((W.endAt k).mem_source_map _).1 hp)
            (((W.endAt k).mem_source_map _).1 h3)).1 hx, .inr ?_⟩
        refine lt_of_lt_of_eq ?_ (hW.apply_map k _ h3).symm
        show 3 * r < ε k * (ε k * (4 * r))
        rw [h2]
        linarith)
    fun x hx hx0 => absurd hx0 (hf₁ x (not_le.1 hx : r < W.time x).le)
  exact h.exists_section hv W hr hVr hs hf hf0

/-- **Bundles which are the same on the ends** differ near finitely many points off `C` only, up to
isomorphism, if all strata which meet `C` reach the ends. -/
theorem Ends.exists_forall_isReglued {W : F.Ends N ε} {C₀ : Set M}
    (hWC₀ : ∀ x, 0 < W.time x → x ∈ C₀)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hI : ∀ x : M, HasSignChart 4 I x) : ∃ S : Set M, S.Finite ∧ Disjoint S C ∧
    ∀ {ι : Type} (l : Ultrafilter ι) {T' : ι → MetricFrame I M 4}
      {F' : ∀ n, QuaternionBundle (T' n)}, (∀ n, (F' n).IsRelative F C₀) → ∀ r > 0, ∀ᶠ m in l,
        ∃ s ∈ l, ∀ O, IsOpen O → S ⊆ O → ∃ Q ⊆ O, IsOpen Q ∧ S ⊆ Q ∧ ∀ B ∈ 𝓝ˢ S, ∀ n ∈ s,
          ∃ (T'' : MetricFrame I M 4) (F'' : QuaternionBundle T''), F''.IsRelative (F' m) Oᶜ ∧
            F''.IsReglued (F' m) Q B ∧ F.AreIsomorphicAlong {x | r ≤ W.time x} (F' n) F'' := by
  have := locallyCompactSpace_quotient I M
  have hτ := W.isEndSystem.contMDiff.continuous
  obtain ⟨P, hP, hPU⟩ := exists_finite_forall_inter_nonempty (W.isEndSystem.isCompact_le 0)
    fun x _ => hI x
  set S := {p ∈ P | ∃ U, IsClopenOnStrata I U ∧ p ∈ U ∧ ∀ y ∈ U, W.time y ≤ 0}
  have hS : S.Finite := hP.subset (sep_subset _ _)
  have hSτ {x} (hx : x ∈ S) : W.time x ≤ 0 :=
    let ⟨_, _, _, h1, h2⟩ := hx
    h2 x h1
  refine ⟨S, hS, disjoint_left.2 fun p hp hpC => ?_, fun {ι} l {T' F'} hF r hr => ?_⟩
  · obtain ⟨-, U, hU, hpU, h0⟩ := hp
    obtain ⟨y, hy, hy0⟩ := hWC U hU ⟨p, hpU, hpC⟩
    exact (h0 y hy).not_gt hy0
  have h0 : {x | r ≤ W.time x} ⊆ interior C₀ := fun x hx =>
    interior_maximal (fun y hy => hWC₀ y hy) (isOpen_lt continuous_const hτ) (hr.trans_le hx)
  obtain ⟨α, _, s, hs, hev⟩ := exists_isTwist (l := l) (isClosed_le continuous_const hτ) h0
    (W.isEndSystem.isCompact_le r) (fun x (hx : ¬r ≤ W.time x) => (not_le.1 hx).le) hF
  filter_upwards [hev] with m hm
  refine ⟨_, hm, fun O hO hSO => ?_⟩
  obtain ⟨n₀, v₀, hv₀, -⟩ := hm.exists
  -- small open sets round the points
  obtain ⟨N, hN, hNd⟩ := hS.t2_separation
  choose k₀ hk₀ using hv₀.exists_mem
  classical
  let N' (x : M) : Set M := N x ∩ s (k₀ x) ∩ O ∩ {y | W.time y < r}
  have hN' (x : M) : IsOpen (N' x) := (((hN x).2.inter (hv₀.isOpen _)).inter hO).inter
    (isOpen_lt hτ continuous_const)
  let k (y : M) : Option α := if h : ∃ x ∈ S, y ∈ N' x then k₀ h.choose else none
  have hk {x y : M} (hx : x ∈ S) (hy : y ∈ N' x) : k y = k₀ x := by
    have h1 : ∃ x ∈ S, y ∈ N' x := ⟨x, hx, hy⟩
    rw [show k y = k₀ h1.choose from dif_pos h1]
    by_contra h2
    exact disjoint_left.1 (hNd h1.choose_spec.1 hx fun h => h2 (by rw [h]))
      h1.choose_spec.2.1.1.1 hy.1.1.1
  obtain ⟨D, hD, hSD, hDN⟩ := exists_compact_between hS.isCompact
    (isOpen_biUnion fun x (_ : x ∈ S) => hN' x) fun x hx => mem_biUnion hx
      ⟨⟨⟨(hN x).1, hk₀ x⟩, hSO hx⟩, (hSτ hx).trans_lt hr⟩
  have hDO {y} (hy : y ∈ D) : y ∈ O ∧ W.time y < r := by
    obtain ⟨x, hx, h1⟩ := mem_iUnion₂.1 (hDN hy)
    exact ⟨h1.1.2, h1.2⟩
  refine ⟨interior D, fun y hy => (hDO (interior_subset hy)).1, isOpen_interior, hSD,
    fun B hB n ⟨v, hv, hv1⟩ => ?_⟩
  obtain ⟨V, hV, hSV, hVD⟩ := exists_compact_between hS.isCompact
    (isOpen_interior.inter isOpen_interior)
    (subset_inter hSD (subset_interior_iff_mem_nhdsSet.2 hB))
  obtain ⟨g, hg⟩ := exists_section ((hF m).ends W hWC₀) hI (V := interior V) isOpen_interior
    hr (fun x hx => (hDO (interior_subset (hVD (interior_subset hx)).1)).2.le) (fun U hU h1 h2 => by
      obtain ⟨p, hpU, hp⟩ := hPU U hU (h2.imp fun x hx => ⟨hx, h1 x hx⟩)
      exact ⟨p, hpU, hSV ⟨hp, U, hU, hpU, h1⟩⟩) hv hv1 hs
  obtain ⟨T'', F'', U, b, h1, h2, h3, h4⟩ := hv.exists_isReglued isOpen_interior hD interior_subset
    (C := Oᶜ) (disjoint_left.2 fun y hy => not_not.2 (hDO hy).1) (k := k) (fun y hy => by
      obtain ⟨x, hx, h1⟩ := mem_iUnion₂.1 (hDN (interior_subset hy))
      refine ⟨hk hx h1 ▸ h1.1.1.2, ?_⟩
      filter_upwards [(hN' x).mem_nhds h1] with z hz
      rw [hk hx hz, hk hx h1]) hV.isClosed (fun y hy => (hVD hy).1)
    fun x hx => hg x fun h => hx (interior_subset h)
  refine ⟨T'', F'', h1, h2.mono fun y hy => interior_subset (hVD hy).2, U, b, g, h3, ?_⟩
  obtain ⟨K, hK, -, hKC, hF'⟩ := (hF m).exists_isIdentification
  filter_upwards [(((hv.isOpen none).inter (isOpen_lt continuous_const hτ :
    IsOpen {x | 0 < W.time x})).inter hV.isClosed.isOpen_compl).mem_nhdsSet.2 fun x hx =>
      ⟨⟨hs hx, hr.trans_le hx⟩, fun h => (hDO (interior_subset (hVD h).1)).2.not_ge hx⟩]
    with x ⟨⟨h5, h6⟩, h7⟩
  obtain ⟨h8, h9⟩ := hg x fun h => h7 (interior_subset h)
  refine ⟨⟨(hF'.isSmoothAt_comp_iff fun h => disjoint_left.1 hKC h (hWC₀ x h6)).1
    ((h9 none h5).congr_of_eventuallyEq (.of_forall fun y => ?_)), h8⟩, h4 x h7⟩
  simp [hv1]

end FurtherProofs.Orbifold.QuaternionBundle
