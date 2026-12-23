/-
Cutting a compact manifold and capping the ends.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Cutting a manifold and capping the ends

Let `K` be a closed subset of a compact manifold `P`, with or without boundary, and let the ends of
the complement of `K` be parametrised by a manifold `C` without a closed subset `Z`.  Gluing `C` to
the complement of `K` gives a compact manifold, in which `K` is replaced by `Z`.

## Main definitions and results

* `UniversalPairing.IsCapped`: the manifold `Q` is `P` cut along `K` and capped by `C`.
* `UniversalPairing.IsCapped.exists_map`: maps out of the result.
* `UniversalPairing.exists_isCapped`: existence, with an orientation.
-/

open Set Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {P C Q : Type} [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace Q] [ChartedSpace H Q]

/-- By the maps `i` and `f`, the manifold `Q` is `P` cut along `K` with the ends capped by `C`: it
is covered by the complement of `K` in `P` and by `C`, which meet in the complement of `Z` in `C`,
mapped to `P` by `κ`. -/
structure IsCapped (I : ModelWithCorners ℝ E H) (K : Set P) (Z : Set C) (κ : C → P) (i : C → Q)
    (f : P → Q) : Prop where
  /-- The caps are open in the result. -/
  isLocalDiffeomorph : IsLocalDiffeomorph I I ∞ i
  /-- The caps are embedded. -/
  injective : Injective i
  /-- The complement of the cut is open in the result. -/
  isLocalDiffeomorphAt : ∀ x ∉ K, IsLocalDiffeomorphAt I I ∞ f x
  /-- The complement of the cut is embedded. -/
  injOn : InjOn f Kᶜ
  /-- The ends lie off the cut. -/
  notMem : ∀ z ∉ Z, κ z ∉ K
  /-- The ends are glued to the caps. -/
  apply_eq : ∀ z ∉ Z, f (κ z) = i z
  /-- Only the centres of the caps are new. -/
  image_compl : f '' Kᶜ = (i '' Z)ᶜ

variable {I : ModelWithCorners ℝ E H} {K : Set P} {Z : Set C} {κ : C → P}

namespace IsCapped

variable {i : C → Q} {f : P → Q} (h : IsCapped I K Z κ i f)
include h

/-- Every point of the result is a centre of a cap or comes from the complement of the cut. -/
theorem exists_eq (y : Q) : (∃ z ∈ Z, i z = y) ∨ ∃ x ∉ K, f x = y := by
  by_cases hy : y ∈ i '' Z
  · exact .inl hy
  · exact .inr (h.image_compl.superset hy)

/-- Every point of the result is in a cap or comes from the complement of the cut. -/
theorem ne_of_mem {x : P} (hx : x ∉ K) {z : C} (hz : z ∈ Z) : f x ≠ i z := fun he =>
  h.image_compl.subset ⟨x, hx, rfl⟩ ⟨z, hz, he.symm⟩

/-- A point of a cap which comes from the complement of the cut is glued to it. -/
theorem eq_of_apply_eq {x : P} (hx : x ∉ K) {z : C} (he : f x = i z) : z ∉ Z ∧ κ z = x := by
  have hz : z ∉ Z := fun hz => h.ne_of_mem hx hz he
  exact ⟨hz, h.injOn (h.notMem z hz) hx ((h.apply_eq z hz).trans he.symm)⟩

/-- A map of the caps and a map of the complement of the cut which agree on the ends give a map of
the result. -/
theorem exists_map {T : Type*} (a : C → T) (g : P → T) (hag : ∀ z ∉ Z, a z = g (κ z)) :
    ∃ u : Q → T, (∀ z, u (i z) = a z) ∧ ∀ x ∉ K, u (f x) = g x := by
  classical
  have hr : ∀ y, (¬ ∃ z, i z = y) → ∃ x, x ∉ K ∧ f x = y := fun y hy =>
    (h.exists_eq y).resolve_left fun ⟨z, _, hz⟩ => hy ⟨z, hz⟩
  let u : Q → T := fun y => if hy : ∃ z, i z = y then a hy.choose else g (hr y hy).choose
  have hu : ∀ z, u (i z) = a z := fun z => by
    have hy : ∃ z', i z' = i z := ⟨z, rfl⟩
    simp only [u, dif_pos hy, h.injective hy.choose_spec]
  refine ⟨u, hu, fun x hx => ?_⟩
  by_cases hy : ∃ z, i z = f x
  · obtain ⟨z, hz⟩ := hy
    obtain ⟨hzZ, rfl⟩ := h.eq_of_apply_eq hx hz.symm
    rw [← hz, hu, hag z hzZ]
  · have := (hr _ hy).choose_spec
    simp only [u, dif_neg hy, h.injOn this.1 hx this.2]

/-- The complement of a closed cut is an open subset of the result. -/
theorem isOpenEmbedding (hK : IsClosed K) : IsOpenEmbedding (Kᶜ.domRestrict f) := by
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun x =>
    (h.isLocalDiffeomorphAt x x.2).contMDiffAt.continuousAt.comp continuousAt_subtype_val)
    (injOn_iff_injective.1 h.injOn) (IsOpenMap.of_nhds_le fun x => ?_)
  obtain ⟨Φ, hx, hΦ⟩ := h.isLocalDiffeomorphAt x x.2
  have h1 : map (Kᶜ.domRestrict f) (𝓝 x) = map f (𝓝 (x : P)) := by
    rw [← hK.isOpen_compl.isOpenEmbedding_subtypeVal.map_nhds_eq x, Filter.map_map]
    rfl
  rw [h1, Filter.map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx))]
  change 𝓝 (f x) ≤ _
  rw [hΦ hx]
  exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hx).ge

end IsCapped

/-- **A manifold can be cut and its ends capped.**  The caps are glued along the complement of `Z`;
a neighbourhood of `Z` and its closure give with `K` an open and a closed set. -/
theorem exists_isCapped [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P] [T2Space C]
    [IsManifold I ∞ P] [IsManifold I ∞ C] (hK : IsClosed K) (hZ : IsClosed Z)
    (hne : Zᶜ.Nonempty) (hκK : ∀ z ∉ Z, κ z ∉ K)
    (hκ : ∀ z ∉ Z, IsLocalDiffeomorphAt I I ∞ κ z) (hκi : InjOn κ Zᶜ) {U N : Set C}
    (hU : IsOpen U) (hN : IsCompact N) (hZU : Z ⊆ U) (hUN : U ⊆ N)
    (hclosed : IsClosed (K ∪ κ '' (N \ Z))) (hopen : IsOpen (K ∪ κ '' (U \ Z)))
    {oP : Manifold.Orientation I P} {oC : Manifold.Orientation I C}
    (ho : ∀ z ∉ Z, oC.PreservesAt oP κ z) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace H Q) (_ : IsManifold I ∞ Q)
      (i : C → Q) (f : P → Q) (oQ : Manifold.Orientation I Q), T2Space Q ∧ CompactSpace Q ∧
        IsCapped I K Z κ i f ∧ oC.Preserves oQ i ∧ ∀ x ∉ K, oP.PreservesAt oQ f x := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  have : Nonempty C := ⟨z₀⟩
  let W : Opens P := ⟨Kᶜ, hK.isOpen_compl⟩
  let σ : C → W := fun z => if h : κ z ∈ W then ⟨κ z, h⟩ else ⟨κ z₀, hκK z₀ hz₀⟩
  have hσ : ∀ z ∉ Z, (σ z : P) = κ z := fun z hz => by
    have h : κ z ∈ W := hκK z hz
    simp only [σ, dif_pos h]
  let U₀ : Opens C := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hσi : InjOn σ U₀ := fun z hz w hw h =>
    hκi hz hw ((hσ z hz).symm.trans ((congrArg Subtype.val h).trans (hσ w hw)))
  have hval := isLocalDiffeomorph_subtype_val (I := I) (n := (∞ : WithTop ℕ∞)) W
  have hσl : ∀ z ∈ U₀, IsLocalDiffeomorphAt I I ∞ σ z := fun z hz =>
    isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hκ z hz) (by
        filter_upwards [U₀.isOpen.mem_nhds hz] with w hw using (hσ w hw).symm))
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt U₀ σ hσi hσl
  have hmem : ∀ z, z ∈ D.U ↔ z ∉ Z := fun z => by rw [hDU]; rfl
  have hDσ' : ∀ z ∉ Z, (D.σ z : P) = κ z := fun z hz => by rw [hDσ, hσ z hz]
  have hmemV : ∀ w : W, w ∈ D.V ↔ (w : P) ∈ κ '' Zᶜ := fun w => by
    rw [← SetLike.mem_coe, hDV]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hσ z hz).symm⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, Subtype.ext ((hσ z hz).trans h)⟩
  have : IsManifold I ∞ D.Space := OpenGluing.isManifold hD
  let f : P → D.Space := fun x => if h : x ∈ W then D.inr ⟨x, h⟩ else D.inl z₀
  have hf : ∀ w : W, f w = D.inr w := fun w => by simp only [f, dif_pos w.2]
  have hfl : ∀ w : W, IsLocalDiffeomorphAt I I ∞ f w := fun w =>
    isLocalDiffeomorphAt_of_comp_right (hval w) (isLocalDiffeomorphAt_congr_of_eventuallyEq
      (OpenGluing.isLocalDiffeomorphAt_inr hD w) (Eventually.of_forall fun w' => (hf w').symm))
  have hDs : D.IsSmooth I 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  obtain ⟨oQ, hl, hr⟩ := OpenGluing.exists_orientation hDs oC (oP.restrictOpens W) fun z hz => by
    have hz' := (hmem z).1 hz
    rw [hDσ]
    refine Orientation.PreservesAt.of_comp_left (g := (Subtype.val : W → P))
      (Orientation.restrictOpens_preserves oP W _) ((ho z hz').congr_of_eventuallyEq ?_)
      ((hval _).mdifferentiableAt (by simp)) ((hσl z hz').mdifferentiableAt (by simp))
    filter_upwards [U₀.isOpen.mem_nhds hz'] with w hw using (hσ w hw).symm
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, D.inl, f, oQ, ?_, ?_,
    ⟨fun x => OpenGluing.isLocalDiffeomorphAt_inl hD x, D.inl_injective, fun x hx => hfl ⟨x, hx⟩,
      fun x hx y hy h => ?_, hκK, fun z hz => ?_, ?_⟩, hl, fun x hx => ?_⟩
  · -- Hausdorff
    refine D.t2Space fun z w hz hw => ⟨U, Subtype.val ⁻¹' (K ∪ κ '' (N \ Z))ᶜ, hU,
      hclosed.isOpen_compl.preimage continuous_subtype_val,
      hZU (not_not.1 fun h => hz ((hmem z).2 h)), ?_,
      fun z' hz' hz'U hmem' => hmem' (.inr ⟨z', ⟨hUN hz', (hmem z').1 hz'U⟩, ?_⟩)⟩
    · rintro (h | ⟨z', hz', h⟩)
      · exact w.2 h
      · exact hw ((hmemV w).2 ⟨z', hz'.2, h⟩)
    · exact (hDσ' z' ((hmem z').1 hz'U)).symm
  · -- compact
    have hK₂ : IsCompact (Subtype.val ⁻¹' (K ∪ κ '' (U \ Z))ᶜ : Set W) :=
      IsInducing.subtypeVal.isCompact_preimage' hopen.isClosed_compl.isCompact fun p hp =>
        ⟨⟨p, fun h => hp (.inl h)⟩, rfl⟩
    refine D.compactSpace hN hK₂ (fun z => ?_) fun w => ?_
    · by_cases hz : z ∈ N
      · exact .inl hz
      · have hzZ : z ∉ Z := fun h => hz (hUN (hZU h))
        refine .inr ⟨(hmem z).2 hzZ, ?_⟩
        rintro (h | ⟨z', hz', h⟩)
        · exact (D.σ z).2 h
        · exact hz (hUN (hκi hz'.2 hzZ (h.trans (hDσ' z hzZ)) ▸ hz'.1))
    · by_cases hw : (w : P) ∈ κ '' (U \ Z)
      · obtain ⟨z, hz, hzw⟩ := hw
        have hw' : D.σ z = w := Subtype.ext ((hDσ' z hz.2).trans hzw)
        refine .inr ⟨(hmemV w).2 ⟨z, hz.2, hzw⟩, ?_⟩
        rw [← hw', D.τ_σ z ((hmem z).2 hz.2)]
        exact hUN hz.1
      · exact .inl fun h => h.elim w.2 hw
  · have := D.inr_injective (((hf ⟨x, hx⟩).symm.trans h).trans (hf ⟨y, hy⟩))
    exact congrArg Subtype.val this
  · rw [← hDσ' z hz, hf, D.inr_σ ((hmem z).2 hz)]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨z, hz, h⟩
      rw [hf ⟨x, hx⟩] at h
      exact (hmem z).1 (D.inl_eq_inr_iff.1 h).1 hz
    · intro hy
      obtain ⟨z | w, rfl⟩ := D.surjective_proj y
      · have hz : z ∉ Z := fun hz => hy ⟨z, hz, rfl⟩
        exact ⟨κ z, hκK z hz, by
          rw [← hDσ' z hz, hf, D.inr_σ ((hmem z).2 hz)]
          rfl⟩
      · exact ⟨w, w.2, hf w⟩
  · exact Orientation.PreservesAt.of_comp_right
      (Orientation.restrictOpens_preserves oP W ⟨x, hx⟩)
      ((hr ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun w => (hf w).symm))
      ((hfl ⟨x, hx⟩).mdifferentiableAt (by simp)) ((hval _).mdifferentiableAt (by simp))

end UniversalPairing
