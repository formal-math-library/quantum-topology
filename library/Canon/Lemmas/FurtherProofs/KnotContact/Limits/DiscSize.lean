/-
The size of a disc does not change under symmetries.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Apart
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Unique
import Mathlib.Algebra.Order.Group.Equiv

/-!
# Sizes of discs

The size of a disc consists of its energy and of the number of its punctures.  It is positive unless
the disc is a cylinder.  Möbius transformations and scalings do not change it: where a disc has
punctures its covectors grow or shrink, and elsewhere on the boundary it has limits.

## Main results

* `KnotContact.Compactness.IsEndDisc.size_pos`: discs that are no cylinders.
* `KnotContact.Compactness.IsEndDisc.size_eq`: sizes of discs that agree up to symmetries.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups OnePoint

noncomputable section

namespace KnotContact.Compactness

variable {ι κ κ' : Type*} [Fintype κ] [Fintype κ'] {𝒯 : Set Target} {L : Set Phase} {R : ℝ}
  {V : Cylinders ι} {T T' : Target} {b : κ → ℝ} {b' : κ' → ℝ} {c c' : ι} {e : κ → ι} {e' : κ' → ι}
  {w w' : ℂ → Phase}

theorem Cylinders.size_sub_sum (V : Cylinders ι) (c : ι) (e : κ → ι) :
    V.size c - ∑ i, V.size (e i) =
      toLex (V.action c - ∑ i, V.action (e i), (Fintype.card κ : ℤ) - 1) := by
  have h1 : ∑ i, V.size (e i) = toLex (∑ i, (V.action (e i), (-1 : ℤ))) :=
    (map_sum (toLexAddEquiv (ℝ × ℤ)) _ _).symm
  rw [h1, size, ← toLex_sub]
  refine congrArg toLex (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]
    ring

/-- **The size of a disc** is positive unless it is a cylinder. -/
theorem IsEndDisc.size_pos (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) (hw : IsEndDisc T L R V b c e w)
    (hne : Fintype.card κ = 1 → ∑ i, V.action (e i) < V.action c) :
    0 < V.size c - ∑ i, V.size (e i) := by
  have h1 := hw.sum_action_le h hT
  rw [V.size_sub_sum, ← toLex_zero, Prod.Lex.toLex_lt_toLex']
  refine ⟨sub_nonneg.2 h1, fun h2 => ?_⟩
  have h3 : V.action c - ∑ i, V.action (e i) = 0 := h2.symm
  have h4 : Fintype.card κ ≠ 1 := fun hm => (sub_pos.2 (hne hm)).ne' h3
  have h5 : Fintype.card κ ≠ 0 := fun hm => by
    have := Fintype.card_eq_zero_iff.1 hm
    exact h.action_ne_zero c (by simpa using h3)
  simp only [Prod.snd_zero]
  omega

omit [Fintype κ] in
/-- Towards its ends a disc has no limits. -/
private theorem exists_not_tendsto (h : IsSetting 𝒯 L R V) (hw : IsEndDisc T L R V b c e w)
    (i : Option κ) : ∃ (l : Filter ℝ) (z : ℝ → ℍ), Tendsto (fun t => (z t : ℂ)) l
      (boundaryFilter (i.elim ∞ fun i => (b i : OnePoint ℝ))) ∧
        ∀ x : Phase, x.2 ≠ 0 → ¬Tendsto (fun t => w (z t)) l (𝓝 x) := by
  obtain ⟨-, Z, E, hZ, -, hw⟩ := hw
  cases i with
  | none =>
    have h1 (t : ℝ) (ht : 0 < t) : ((ofComplex (t * Complex.I) : ℍ) : ℂ) = t * Complex.I := by
      rw [ofComplex_apply_of_im_pos (by simpa using ht)]
    refine ⟨atTop, fun t => ofComplex (t * Complex.I), tendsto_norm_atTop_iff_cobounded.1 ?_,
      fun x hx hx' => hw.not_tendsto_top h hx (hx'.congr' ?_)⟩
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp [h1 t ht, abs_of_pos ht]
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [h1 t ht]
  | some i =>
    have h1 (t : ℝ) (ht : 0 < t) : ((ofComplex (b i + t * Complex.I) : ℍ) : ℂ) =
        b i + t * Complex.I := by
      rw [ofComplex_apply_of_im_pos (by simpa using ht)]
    refine ⟨𝓝[>] 0, fun t => ofComplex (b i + t * Complex.I), ?_, fun x hx hx' =>
      hw.not_tendsto h (Finset.mem_coe.1 (hZ ▸ mem_range_self i)) hx (hx'.congr' ?_)⟩
    · change Tendsto _ _ (𝓝 (b i : ℂ))
      have h2 : Continuous fun t : ℝ => (b i : ℂ) + t * Complex.I := by fun_prop
      refine Tendsto.congr' ?_ ((by simpa using h2.tendsto 0 : Tendsto _ _ (𝓝 (b i : ℂ))).mono_left
        nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with t ht using (h1 t ht).symm
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h1 t ht]

/-- Discs that agree up to symmetries have equally many punctures. -/
private theorem card_le (h : IsSetting 𝒯 L R V) (hw : IsEndDisc T L R V b c e w)
    (hw' : IsEndDisc T' L R V b' c' e' w') {s : ℝ} (hs : s ≠ 0) {g : SL(2, ℝ)}
    (heq : ∀ z : ℍ, w' z = scaleFibre s (w ↑(g • z))) : Fintype.card κ' ≤ Fintype.card κ := by
  have h1 (i' : Option κ') : ∃ i : Option κ, (g : GL (Fin 2) ℝ) • i'.elim (∞ : OnePoint ℝ)
      (fun i => (b' i : OnePoint ℝ)) = i.elim ∞ fun i => (b i : OnePoint ℝ) := by
    obtain ⟨l, z, hz, hlim⟩ := exists_not_tendsto h hw' i'
    have h2 := tendsto_boundaryFilter_smul hz (tendsto_const_nhds (x := g))
    generalize (g : GL (Fin 2) ℝ) • i'.elim (∞ : OnePoint ℝ) (fun i => (b' i : OnePoint ℝ)) = y
      at h2
    cases y with
    | infty => exact ⟨none, rfl⟩
    | coe a =>
      by_contra! h3
      obtain ⟨-, Z, E, hZ, -, hw⟩ := hw
      have h4 : ∀ a' ∈ Z, (a : ℂ) ≠ a' := fun a' ha' haa' => by
        obtain ⟨i, rfl⟩ := hZ.superset ha'
        exact h3 (some i) (congrArg _ (Complex.ofReal_injective haa'))
      have h5 : (a : ℂ) ∈ upperHalf := by simp [upperHalf]
      have h6 : Tendsto (fun t => ((g • z t : ℍ) : ℂ)) l (𝓝[{z | 0 < z.im}] (a : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨h2, .of_forall fun t => (g • z t).im_pos⟩
      refine hlim (scaleFibre s (w a)) (smul_ne_zero hs (hw.mapsTo ⟨h4, h5⟩)) ?_
      simp only [heq]
      exact ((fibreScaling s).continuous.tendsto _).comp ((hw.tendsto_apply h5 h4).comp h6)
  choose f hf using h1
  have h2 : Function.Injective f := fun i j hij => by
    have h3 := (hf i).trans ((congrArg (fun i : Option κ => i.elim (∞ : OnePoint ℝ)
      fun i => (b i : OnePoint ℝ)) hij).trans (hf j).symm)
    have h4 := MulAction.injective _ h3
    cases i <;> cases j
    · rfl
    · exact absurd h4 (OnePoint.infty_ne_coe _)
    · exact absurd h4 (OnePoint.coe_ne_infty _)
    · exact congrArg some (hw'.1 (OnePoint.coe_injective h4))
  simpa using Fintype.card_le_of_injective f h2

/-- **Sizes do not change under symmetries.** -/
theorem IsEndDisc.size_eq (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) (hT' : T' ∈ 𝒯) {s : ℝ} (hs : 0 < s)
    (hTT' : EqOn T'.weight (T.scale s⁻¹).weight punctured) (hw : IsEndDisc T L R V b c e w)
    (hw' : IsEndDisc T' L R V b' c' e' w') {g : SL(2, ℝ)}
    (heq : ∀ z : ℍ, w' z = scaleFibre s (w ↑(g • z))) :
    V.size c' - ∑ i, V.size (e' i) = V.size c - ∑ i, V.size (e i) := by
  have h0 : Fintype.card κ' = Fintype.card κ := le_antisymm (card_le h hw hw' hs.ne' heq)
    (card_le h hw' hw (inv_ne_zero hs.ne') (g := g⁻¹) fun z => by
      rw [heq, smul_inv_smul, scaleFibre_scaleFibre, inv_mul_cancel₀ hs.ne', scaleFibre, one_smul])
  obtain ⟨W, hW⟩ := hw.exists_halfMap
  have hW' (z : ℍ) : W.move g s z = w' z := by
    rw [heq, ← hW]
    rfl
  obtain ⟨h1, h2⟩ := hw.energy_toComplex hW h hT
  obtain ⟨h3, h4⟩ := hw'.energy_toComplex hW' h hT'
  have h5 := hw.isCurve_toComplex hW
  have h6 := Target.energy_toComplex_move (h.isFamily.contDiffOn_weight T hT)
    (by simpa using h5.contDiffOn) (fun z => hW z ▸ hw.snd_ne_zero z) g hs
    (O := {z | 0 < z.im}) isOpen_upperHalfPlaneSet Subset.rfl
  have h7 : Target.IsSame ⟨(T.scale s⁻¹).acs, T'.weight⟩ (T.scale s⁻¹) := ⟨eqOn_refl _ _, hTT'⟩
  have h8 : {z : ℂ | 0 < z.im} ∩ moebius g⁻¹ ⁻¹' {z | 0 < z.im} = {z | 0 < z.im} :=
    inter_eq_left.2 fun z _ => im_moebius_pos _ _
  have h9 : T'.energy univ {z | 0 < z.im} (W.move g s).toComplex =
      (T.scale s⁻¹).energy univ {z | 0 < z.im} (W.move g s).toComplex :=
    h7.energy_eq (by simpa using isOpen_upperHalfPlaneSet.measurableSet) fun z hz => by
      rw [toComplex_eventuallyEq hW' hz.1 |>.eq_of_nhds]
      exact hw'.snd_ne_zero ⟨z, hz.1⟩
  rw [h8, h2, ← h9, h4, ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 h3) (sub_nonneg.2 h1)] at h6
  rw [V.size_sub_sum, V.size_sub_sum, h6, h0]

end KnotContact.Compactness
