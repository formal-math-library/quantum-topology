/-
The setting of compactness of targets with two ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CrossStiffness

/-!
# The setting of targets with two ends

The scalings of targets with the same two ends and the targets of the ends form a family, if the
targets are a compact set.  Together with the cylinders of both ends it is a setting of compactness,
if no cylinder of one end is a translate of a cylinder of the other end with the same action.

## Main results

* `KnotContact.Compactness.IsSetting.of_forall_isTwoEnded`.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι ι' : Type*} {T₀ T₁ : Target} {𝒮 : Set Target} {L : Set Phase} {R : ℝ}
  {V : Cylinders ι} {V' : Cylinders ι'}

/-- A cylinder that is stiff for targets and for their ends is stiff for the whole family. -/
theorem IsStiff.union_family {W : ℂ → Phase} (hL : IsLagrangianCone L)
    (h₀ : IsStiff {S | S.IsSame T₀} L R W) (h₁ : IsStiff {S | S.IsSame T₁} L R W)
    (h : IsStiff 𝒮 L R W) :
    IsStiff ({S | S.IsSame T₀ ∨ S.IsSame T₁} ∪ ⋃ T ∈ 𝒮, T.family T₀ T₁) L R W := by
  intro η hη
  obtain ⟨η₀, hη₀, h₀⟩ := h₀ η hη
  obtain ⟨η₁, hη₁, h₁⟩ := h₁ η hη
  obtain ⟨η₂, hη₂, h₂⟩ := h η hη
  have hmono {a b e e' x : ℝ} {u : ℂ → Phase} (he : e ≤ e') (h : IsNearTranslate W e u x a b) :
      IsNearTranslate W e' u x a b :=
    h.imp fun s hs => ⟨hs.1, fun z hz h1 h2 => (hs.2 z hz h1 h2).trans he⟩
  refine ⟨min η₀ (min η₁ η₂), lt_min hη₀ (lt_min hη₁ hη₂),
    fun S hS u x r r' hr hrr hu hwin => ?_⟩
  rcases Target.mem_union_family.1 hS with hS | hS | ⟨T, hT, c, hc, hS⟩
  · exact h₀ S hS u x r r' hr hrr hu fun t ht ht' => hmono (min_le_left _ _) (hwin t ht ht')
  · exact h₁ S hS u x r r' hr hrr hu fun t ht ht' =>
      hmono ((min_le_right _ _).trans (min_le_left _ _)) (hwin t ht ht')
  · have key {a b η : ℝ} : IsNearTranslate W η (fun z => scaleFibre c (u z)) x a b ↔
        IsNearTranslate W η u x a b := by
      constructor
      · rintro ⟨s, hs, h1⟩
        refine ⟨c⁻¹ * s, by positivity, fun z hz h2 h3 => ?_⟩
        have h4 := h1 z hz h2 h3
        rwa [← relDist_scaleFibre (inv_pos.2 hc), scaleFibre_inv_scaleFibre hc.ne',
          scaleFibre_scaleFibre] at h4
      · rintro ⟨s, hs, h1⟩
        refine ⟨c * s, by positivity, fun z hz h2 h3 => ?_⟩
        rw [← scaleFibre_scaleFibre, relDist_scaleFibre hc]
        exact h1 z hz h2 h3
    exact key.1 (h₂ T hT _ x r r' hr hrr (hu.of_scale hS hc hL uniqueDiffOn_upperHalf)
      fun t ht ht' => key.2 (hmono ((min_le_right _ _).trans (min_le_right _ _)) (hwin t ht ht')))

/-- **The setting of a compact set of targets with the same two ends**, from the settings of the
ends. -/
theorem IsSetting.of_forall_isTwoEnded (h₀ : IsSetting {S | S.IsSame T₀} L R V)
    (h₁ : IsSetting {S | S.IsSame T₁} L R V') {A₀ A₁ : Set Phase}
    (h : ∀ T ∈ 𝒮, T.IsTwoEnded T₀ T₁ A₀ A₁)
    (hc : ∀ T : ℕ → Target, (∀ n, T n ∈ 𝒮) → ∃ T' ∈ 𝒮, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoTarget (fun n => T (φ n)) T')
    (hne : ∀ i j (s : ℝ), 0 < s → V.action i = V'.action j →
      ∃ z ∈ upperHalf, z ≠ 0 ∧ V.map i z ≠ scaleFibre s (V'.map j z)) :
    IsSetting ({S | S.IsSame T₀ ∨ S.IsSame T₁} ∪ ⋃ T ∈ 𝒮, T.family T₀ T₁) L R (V.sum V') where
  isFamily := Target.isFamily_of_forall_isTwoEnded h₀.isFamily h₁.isFamily h hc
  isLagrangianCone := h₀.isLagrangianCone
  finite := by
    have := h₀.finite
    have := h₁.finite
    infer_instance
  action_ne_zero := Sum.rec h₀.action_ne_zero h₁.action_ne_zero
  isBoundedCurve := Sum.rec
    (fun i => (h₀.isBoundedCurve i).imp fun S hS => ⟨.inl (.inl hS.1), hS.2⟩)
    fun j => (h₁.isBoundedCurve j).imp fun S hS => ⟨.inl (.inr hS.1), hS.2⟩
  map_mul := Sum.rec h₀.map_mul h₁.map_mul
  eq_of_translate := by
    rintro (i | i) (j | j) s hs hij h
    · exact congrArg _ (h₀.eq_of_translate i j s hs hij h)
    · obtain ⟨z, hz, hz0, h1⟩ := hne i j s hs hij
      exact (h1 (h z hz hz0)).elim
    · obtain ⟨z, hz, hz0, h1⟩ := hne j i s⁻¹ (inv_pos.2 hs) hij.symm
      refine (h1 ?_).elim
      have h2 : V'.map i z = scaleFibre s (V.map j z) := h z hz hz0
      rw [h2, scaleFibre_inv_scaleFibre hs.ne']
    · exact congrArg _ (h₁.eq_of_translate i j s hs hij h)
  exists_eq S hS D hD u hu h0 := by
    rcases Target.mem_union_family.1 hS with hS | hS | ⟨T, hT, c, hc, hS⟩
    · exact h₀.exists_eq S hS D hD u hu h0
    · exact h₁.exists_eq S hS D hD u hu h0
    · have hDu := (isClosed_convex_uniqueDiffOn hD).2.2
      obtain ⟨y, hy⟩ := (h T hT).exists_eq h₀ h₁ hD (hu.of_scale hS hc h₀.isLagrangianCone hDu)
        fun z hz => (hS.density_eq_scaleFibre hc (h T hT).contDiffOn_weight hDu hz
          (hu.mapsTo ⟨mem_univ z, hz⟩)).trans (h0 z hz)
      exact ⟨scaleFibre c⁻¹ y, fun z hz => by
        rw [← hy z hz, scaleFibre_inv_scaleFibre hc.ne']⟩
  exists_eq_or S hS u hu h0 := by
    rcases Target.mem_union_family.1 hS with hS | hS | ⟨T, hT, c, hc, hS⟩
    · exact (h₀.exists_eq_or S hS u hu h0).imp id fun ⟨i, hi⟩ => ⟨.inl i, hi⟩
    · exact (h₁.exists_eq_or S hS u hu h0).imp id fun ⟨i, hi⟩ => ⟨.inr i, hi⟩
    · obtain ⟨y, hy⟩ := (h T hT).exists_eq_compl h₀ h₁
        (hu.of_scale hS hc h₀.isLagrangianCone uniqueDiffOn_upperHalf) fun z hz hz0 =>
          (hS.density_eq_scaleFibre hc (h T hT).contDiffOn_weight uniqueDiffOn_upperHalf hz
            (hu.mapsTo ⟨hz0, hz⟩)).trans (h0 z hz hz0)
      exact .inl ⟨scaleFibre c⁻¹ y, fun z hz hz0 => by
        rw [← hy z hz hz0, scaleFibre_inv_scaleFibre hc.ne']⟩
  stiff := by
    have hs₀ := And.intro (h₀.isFamily.contDiffOn_acs T₀ (.refl T₀))
      (h₀.isFamily.contDiffOn_weight T₀ (.refl T₀))
    have hs₁ := And.intro (h₁.isFamily.contDiffOn_acs T₁ (.refl T₁))
      (h₁.isFamily.contDiffOn_weight T₁ (.refl T₁))
    have key {W : ℂ → Phase} {κ : ℝ} (hκ0 : κ ≠ 0)
        (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 → W (a * z) = scaleFibre (a ^ κ) (W z))
        (hW : ∀ z ∈ upperHalf, z ≠ 0 → (W z).2 ≠ 0) (hWc : ContinuousOn W ({0}ᶜ ∩ upperHalf))
        (h2 : IsStiff {S | S.IsSame T₀} L R W) (h3 : IsStiff {S | S.IsSame T₁} L R W) :=
      h2.union_family (𝒮 := 𝒮) h₀.isLagrangianCone h3 fun η hη => by
        obtain ⟨η', hη', h4⟩ := Target.isStiff_isTwoEnded (A₀ := A₀) (A₁ := A₁) hs₀ hs₁ hκ0 hκ hW
          hWc h2 h3 η hη
        exact ⟨η', hη', fun T hT => h4 T (h T hT)⟩
    rintro (i | i)
    · obtain ⟨κ, hκ0, hκ⟩ := h₀.exists_exponent i
      exact key hκ0 hκ (fun z => h₀.map_snd_ne_zero i) (h₀.continuousOn_map i) (h₀.stiff i)
        (h₀.isStiff h₁ i)
    · obtain ⟨κ, hκ0, hκ⟩ := h₁.exists_exponent i
      exact key hκ0 hκ (fun z => h₁.map_snd_ne_zero i) (h₁.continuousOn_map i) (h₁.isStiff h₀ i)
        (h₁.stiff i)

end KnotContact.Compactness
