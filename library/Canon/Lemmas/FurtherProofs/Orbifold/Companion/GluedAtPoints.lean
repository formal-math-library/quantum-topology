/-
Bundles over a four-orbifold which are changed at finitely many given points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.TwistSections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Puncture
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Sections

/-!
# Bundles which are changed at given points

A twist of a bundle over a four-orbifold is the same bundle over the cylindrical ends.  Then it is
also changed at finitely many given points only, if there is one in each part of the singular set
and of its complement which does not reach the ends: the twist is isomorphic to each bundle which is
glued from the old one off the points and the old one near them, by a suitable section which is
defined off the points.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTwist.exists_areIsomorphicAlong`
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {T T' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **Twists are changes at given points**, which form the finite set `Z`, up to isomorphism.  The
isomorphism is a gauge transformation near the closed set `C`, which contains the ends and over
which the twist is the given bundle, and on the open set `V` off the points over which the functions
of the twist are sections of the given bundle. -/
theorem IsTwist.exists_areIsomorphicAlong {α : Type*} {s : Option α → Set M}
    {v : Option α → M → ℍ[ℝ]} (hv : F'.IsTwist F s v) (hv1 : ∀ x, v none x = 1)
    (hI : IsLocallyDouble I M) (W : F.Ends N ε) {C : Set M} (hC : IsClosed C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (hsC : C ⊆ s none) {Z : Set M} (hZ : Z.Finite)
    (hZC : Disjoint Z C) (hZS : ∀ x R, ∃ K, IsPreconnected K ∧ x ∈ K ∧
      (∃ y ∈ K, y ∈ Z ∨ R < W.time y) ∧ ∀ y ∈ K, y ∈ singularSet I M ↔ x ∈ singularSet I M)
    {O : Set M} (hO : O ∈ 𝓝ˢ Z) {V : Set M} (hV : IsOpen V) (hVZ : Disjoint V Z)
    (hvV : ∀ i, ∀ x ∈ s i, x ∈ V → F.IsSmoothAt (v i) x) :
    ∃ Q ⊆ O, IsOpen Q ∧ Z ⊆ Q ∧ ∃ w : M → ℍ[ℝ], (∀ x ∈ Q \ Z, F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧
      ∀ K ⊆ Q, IsCompact K → ∀ w' : M → ℍ[ℝ], (∀ x ∈ Q \ Z, F.IsSmoothAt w' x ∧ ‖w' x‖ = 1) →
        (∀ x ∈ Q \ K, w' x = w x) → ∀ {T'' : MetricFrame I M 4} {F'' : QuaternionBundle T''}
          {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b b' : M → FormSpace}, F''.IsGlued F Zᶜ Q w' U b b' →
            F.AreIsomorphicAlong (C ∪ V) F'' F' := by
  classical
  have hτ := W.isEndSystem.contMDiff.continuous
  -- small open sets round the points
  obtain ⟨D, hD, hDd⟩ := hZ.t2_separation
  choose k₀ hk₀ using hv.exists_mem
  let N' (x : M) : Set M := D x ∩ s (k₀ x) ∩ interior O ∩ Cᶜ
  have hN' (x : M) : IsOpen (N' x) :=
    (((hD x).2.inter (hv.isOpen _)).inter isOpen_interior).inter hC.isOpen_compl
  have hZN {x : M} (hx : x ∈ Z) : x ∈ N' x :=
    ⟨⟨⟨(hD x).1, hk₀ x⟩, subset_interior_iff_mem_nhdsSet.2 hO hx⟩, disjoint_left.1 hZC hx⟩
  let ζ (y : M) : M := if h : ∃ x ∈ Z, y ∈ N' x then h.choose else y
  have hζ {x y : M} (hx : x ∈ Z) (hy : y ∈ N' x) : ζ y = x := by
    have h1 : ∃ x ∈ Z, y ∈ N' x := ⟨x, hx, hy⟩
    rw [show ζ y = h1.choose from dif_pos h1]
    by_contra h2
    exact disjoint_left.1 (hDd h1.choose_spec.1 hx h2) h1.choose_spec.2.1.1.1 hy.1.1.1
  choose! B' hB' K' hKN hK' hBK hu using fun x (hx : x ∈ Z) =>
    F.exists_isSmoothAt_off_point ((hN' x).mem_nhds (hZN hx))
  -- a section of norm one off the holes
  let Y : Set M := ⋃ x ∈ Z, interior (B' x)
  have hY : IsOpen Y := isOpen_biUnion fun _ _ => isOpen_interior
  have hYN {y : M} (hy : y ∈ Y) : ∃ x ∈ Z, y ∈ B' x ∧ y ∈ K' x ∧ y ∈ N' x := by
    obtain ⟨x, hx, h1⟩ := mem_iUnion₂.1 hy
    have h2 := interior_subset h1
    exact ⟨x, hx, h2, hBK x hx h2, hKN x hx (hBK x hx h2)⟩
  have hYτ {y : M} (hy : y ∈ Y) : W.time y ≤ 1 := by
    obtain ⟨x, -, -, -, h1⟩ := hYN hy
    exact (not_lt.1 fun h2 => h1.2 (hWC y h2)).trans zero_le_one
  obtain ⟨f₀, hf₀, hf₀1⟩ := hv.exists_ne_zero hv1 hC hsC
  obtain ⟨f, hf, -, hfY⟩ := F.exists_forall_zero_mem hI hv.isOpen hv.exists_mem
    (fun i x => norm_ne_zero_iff.1 (by simp [hv.norm_eq])) (fun i j x hx => hv.isSmoothAt hx.1 hx.2)
    (hY.union (isOpen_lt continuous_const hτ : IsOpen {x | 3 * (1 : ℝ) < W.time x})) (fun x => by
      obtain ⟨K, hK, hxK, ⟨y, hy, hyZ⟩, hKS⟩ := hZS x (3 * 1)
      refine ⟨K, hK, hxK, ⟨y, hy, hyZ.imp (fun h => ?_) id⟩, hKS⟩
      exact mem_biUnion h (mem_interior_iff_mem_nhds.2 (hB' y h))) hf₀
    (W.isEndSystem.isCompact_le 0) fun x hx hx0 => absurd hx0 (hf₀1 x (hWC x (not_le.1 hx)))
  obtain ⟨g, hg⟩ := hv.exists_section hv1 W one_pos (fun x => hYτ)
    (fun x hx => hsC (hWC x (one_pos.trans_le hx))) hf hfY
  -- it is changed to one off the points
  have hNY {x y : M} (hx : x ∈ Z) (hy : y ∈ N' x \ B' x) : y ∉ Y := fun h1 => by
    obtain ⟨z, hz, h2, -, h3⟩ := hYN h1
    rw [← hζ hz h3, hζ hx hy.1] at h2
    exact hy.2 h2
  have h1 (x : M) (hx : x ∈ Z) := hu x hx (fun y => (v (k₀ x) y * g y)⁻¹) fun y hy => by
    obtain ⟨h2, h3⟩ := hg y (hNY hx hy)
    have h4 : ‖v (k₀ x) y * g y‖ = 1 := by rw [norm_mul, h2, hv.norm_eq, one_mul]
    exact ⟨isSmoothAt_inv (h3 _ hy.1.1.1.2) (norm_ne_zero_iff.1 (by simp [h4])),
      by rw [norm_inv, h4, inv_one]⟩
  choose! u hu1 hu2 using h1
  let Q : Set M := ⋃ x ∈ Z, N' x
  have hQ : IsOpen Q := isOpen_biUnion fun x _ => hN' x
  refine ⟨Q, fun y hy => ?_, hQ, fun x hx => mem_biUnion hx (hZN hx), fun y => u (ζ y) y,
    fun y hy => ?_, fun K hKQ hK w' hws hw' T'' F'' U b b' hF'' => ?_⟩
  · obtain ⟨x, -, h2⟩ := mem_iUnion₂.1 hy
    exact interior_subset h2.1.2
  · obtain ⟨x, hx, h2⟩ := mem_iUnion₂.1 hy.1
    obtain ⟨h3, h4⟩ := hu1 x hx y ⟨h2, fun h3 => hy.2 (h3 ▸ hx)⟩
    refine ⟨h3.congr_of_eventuallyEq ?_, (congrArg (fun z => ‖u z y‖) (hζ hx h2)).trans h4⟩
    filter_upwards [(hN' x).mem_nhds h2] with z hz
    rw [hζ hx hz]
  -- the isomorphism
  let K₁ : Set M := K ∪ ⋃ x ∈ Z, K' x
  have hK₁ : IsCompact K₁ := hK.union (hZ.isCompact_biUnion hK')
  have hK₁Q : K₁ ⊆ Q := union_subset hKQ (biUnion_mono subset_rfl hKN)
  have hYK : Y ⊆ K₁ := fun y hy => by
    obtain ⟨x, hx, -, h2, -⟩ := hYN hy
    exact .inr (mem_biUnion hx h2)
  have hQC {x : M} (hx : x ∈ C) : x ∉ K₁ := fun h2 => by
    obtain ⟨y, -, h3⟩ := mem_iUnion₂.1 (hK₁Q h2)
    exact h3.2 hx
  have hk (y : M) (hy : y ∈ Q) : y ∈ s (k₀ (ζ y)) ∧ ∀ᶠ z in 𝓝 y, k₀ (ζ z) = k₀ (ζ y) := by
    obtain ⟨x, hx, h2⟩ := mem_iUnion₂.1 hy
    refine ⟨by rw [hζ hx h2]; exact h2.1.1.2, ?_⟩
    filter_upwards [(hN' x).mem_nhds h2] with z hz
    rw [hζ hx hz, hζ hx h2]
  have hwg (y : M) (hy : y ∈ Q \ K₁) : w' y = (v (k₀ (ζ y)) y * g y)⁻¹ := by
    obtain ⟨x, hx, h2⟩ := mem_iUnion₂.1 hy.1
    rw [hw' y ⟨hy.1, fun h => hy.2 (.inl h)⟩]
    beta_reduce
    rw [hζ hx h2]
    exact hu2 x hx y fun h => hy.2 (.inr (mem_biUnion hx h))
  obtain ⟨U', c, hU', hUg, hUw⟩ := hv.exists_isBundleMap_of_isGlued hF'' hk hK₁.isClosed
    (compl_subset_compl.2 fun x hx => hYK (mem_biUnion hx (mem_interior_iff_mem_nhds.2 (hB' x hx))))
    hK₁Q (fun x hx => hg x fun h => hx (hYK h)) hwg
  -- the section with which it conjugates
  have hv0 (i : Option α) (y : M) : v i y ≠ 0 := norm_ne_zero_iff.1 (by simp [hv.norm_eq])
  let g' (y : M) : ℍ[ℝ] := if y ∈ V ∩ Q then (w' y * v (k₀ (ζ y)) y)⁻¹ else g y
  have hg' {y : M} (hy : y ∉ K₁) : g' y = g y := by
    by_cases h2 : y ∈ V ∩ Q
    · simp [g', hwg y ⟨h2.2, hy⟩, hv0]
    · exact if_neg h2
  have key {x : M} (hx : x ∉ K₁) {i : Option α} (hi : x ∈ s i) (hvi : F.IsSmoothAt (v i) x) :
      (F.IsSmoothAt g' x ∧ ‖g' x‖ = 1) ∧ ∀ q, U' x q = (g' x)⁻¹ * q * g' x := by
    obtain ⟨h2, h3⟩ := hg x fun h => hx (hYK h)
    rw [hg' hx]
    refine ⟨⟨(isSmoothAt_mul (isSmoothAt_inv hvi (hv0 i x)) (h3 i hi)).congr_of_eventuallyEq ?_,
      h2⟩, hUg x hx⟩
    filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [hg' hy, hv0]
  refine AreIsomorphicAlong.symm ⟨U', c, g', hU', ?_⟩
  filter_upwards [(((hv.isOpen none).inter hK₁.isClosed.isOpen_compl).union hV).mem_nhdsSet.2
    (union_subset_union_left V fun x hx => ⟨hsC hx, hQC hx⟩)] with x hx
  by_cases hxQ : x ∈ V ∩ Q
  · obtain ⟨h2, h3⟩ := hk x hxQ.2
    have hxZ : x ∉ Z := disjoint_left.1 hVZ hxQ.1
    obtain ⟨h4, h5⟩ := hws x ⟨hxQ.2, hxZ⟩
    have h6 : w' x ≠ 0 := norm_ne_zero_iff.1 (by simp [h5])
    have h7 : g' x = (w' x * v (k₀ (ζ x)) x)⁻¹ := if_pos hxQ
    refine ⟨⟨(isSmoothAt_inv (isSmoothAt_mul h4 (hvV _ x h2 hxQ.1))
      (mul_ne_zero h6 (hv0 _ x))).congr_of_eventuallyEq ?_, by simp [h7, h5, hv.norm_eq]⟩,
      fun q => ?_⟩
    · filter_upwards [h3, (hV.inter hQ).mem_nhds hxQ] with y hy hy'
      exact (if_pos hy').trans (by rw [hy])
    · have h8 := hUw x hxQ.2 q
      rw [hF''.apply_eq _ hxZ hxQ.2] at h8
      have h9 : U' x q = w' x * ((w' x)⁻¹ * U' x q * w' x) * (w' x)⁻¹ := by simp [mul_assoc, h6]
      rw [h9, h8, h7, inv_inv, mul_inv_rev]
      simp only [mul_assoc]
  · obtain hx | hx := hx
    · exact key hx.2 hx.1 ((isSmooth_one.isSmoothAt x).congr_of_eventuallyEq
        (.of_forall fun y => by simp [hv1]))
    · obtain ⟨i, hi⟩ := hv.exists_mem x
      exact key (fun h => hxQ ⟨hx, hK₁Q h⟩) hi (hvV i x hi hx)

end FurtherProofs.Orbifold.QuaternionBundle
