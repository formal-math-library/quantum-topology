/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.LoopMonodromy
import Canon.Lemmas.KTheory.FHT.SplittingField

/-!
# The affine action on the classes of a field

An element that normalises a torus carries a field of splitting classes to a field along the
translated map, so in the weights of the given field it acts by an affine map, the same at all
points, with the transformation of the weights as linear part.  Once round a loop with a given
monodromy a field moves by that monodromy.

## Main results

* `KTheory.CompactOperatorBundle.IsSplittingField.exists_map_eq_shift`: the affine map.
* `KTheory.CompactOperatorBundle.SplittingClass.map_torus`: the torus acts trivially on classes.
* `KTheory.CompactOperatorBundle.IsSplittingField.apply_eq_shift_of_hasLoopMonodromy`: the
  translation of a loop.
-/

open Filter LieStrata Set
open scoped Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}
  {g : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} {hg : ∀ y, a (A y) = g * a y * g⁻¹}
  {hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}

/-- The weights are transformed by an element that maps the lattice to itself. -/
theorem exists_weightForm_eq
    (hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ))
    (μ : ι → ℤ) : ∃ μ' : ι → ℤ, ∀ y, weightForm μ' (A y) = weightForm μ y := by
  classical
  choose m hm using fun j => hA (Pi.single j 1)
  refine ⟨fun j => ∑ i, m j i * μ i, fun y => ?_⟩
  suffices h : weightForm (fun j => ∑ i, m j i * μ i) = (weightForm μ).comp A.symm.toLinearMap by
    rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, A.symm_apply_apply]
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  have hj : (fun i => ((Pi.single j (1 : ℤ) : ι → ℤ) i : ℝ)) = Pi.single j (1 : ℝ) :=
    funext fun i => by rcases eq_or_ne i j with rfl | h <;> simp [*]
  have h := hm j
  rw [hj] at h
  simp [weightForm_apply, h, Pi.single_apply, mul_comm]

namespace SplittingClass

/-- An element of the torus acts trivially on the classes. -/
theorem map_torus (v : ι → ℝ) {hg : ∀ y, a (LinearEquiv.refl ℝ (ι → ℝ) y) = a v * a y * (a v)⁻¹}
    {hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ,
      (LinearEquiv.refl ℝ (ι → ℝ)).symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}
    (C : τ.SplittingClass a) : C.map (a v) (LinearEquiv.refl ℝ (ι → ℝ)) hg hA = C := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  refine (TorusSplitting.toClass_eq_iff.2 ⟨S.rep v, ?_⟩).symm
  refine TorusSplitting.ext' (S.smul_frame v) (funext fun y => ?_)
  rw [TorusSplitting.map_rep, TorusSplitting.move_rep, mul_assoc, ← S.rep_add, add_comm,
    S.rep_add, inv_mul_cancel_left]
  rfl

/-- Translations compose. -/
theorem map_map {g' : G} {A' : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} {hg' : ∀ y, a (A' y) = g' * a y * g'⁻¹}
    {hA' : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A'.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}
    {hgg : ∀ y, a ((A.trans A') y) = g' * g * a y * (g' * g)⁻¹}
    {hAA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ,
      (A.trans A').symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}
    (C : τ.SplittingClass a) :
    (C.map g A hg hA).map g' A' hg' hA' = C.map (g' * g) (A.trans A') hgg hAA := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  simp only [map_toClass]
  exact congrArg TorusSplitting.toClass
    (TorusSplitting.ext' (mul_smul g' g S.frame).symm (funext fun y => rfl))

end SplittingClass

namespace IsSplittingField

variable {Z : Type*} [TopologicalSpace Z] {c : Z → X} {s : Set Z} {Λ : Z → τ.SplittingClass a}

/-- The translate of a field is a field along the translated map. -/
theorem map (h : IsSplittingField c s Λ) :
    IsSplittingField (fun z => g • c z) s fun z => (Λ z).map g A hg hA := by
  refine ⟨fun z hz => by rw [SplittingClass.point_map, h.point_eq z hz], fun z hz => ?_⟩
  obtain ⟨N, S, hN, hS, hSe⟩ := h.exists_family z hz
  refine ⟨N, fun x => TorusSplitting.map g A hg hA (S x), hN, ⟨?_, fun v => ?_⟩, fun x => by
    rw [← SplittingClass.map_toClass, hSe]⟩
  · exact τ.continuous_smul.comp (continuous_const.prodMk hS.continuous_frame)
  · exact (hS.continuous_rep v).comp (continuous_fst.prodMk
      (A.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd))

/-- **An element that normalises the torus acts on the weights of a field by one affine map.** -/
theorem exists_map_eq_shift (h : IsSplittingField c s Λ) (hs : IsPreconnected s) {w : Z → Z}
    (hw : ContinuousOn w s) (hmaps : MapsTo w s s) (hcw : ∀ z ∈ s, c (w z) = g • c z) :
    ∃ f₀ : ι → ℤ, ∀ z ∈ s, ∀ μ μ' : ι → ℤ, (∀ y, weightForm μ' (A y) = weightForm μ y) →
      ((Λ z).shift μ).map g A hg hA = (Λ (w z)).shift (μ' + f₀) := by
  have h₁ : IsSplittingField (fun z => c (w z)) s fun z => Λ (w z) := h.comp hw hmaps
  have h₂ : IsSplittingField (fun z => c (w z)) s fun z => (Λ z).map g A hg hA :=
    ⟨fun z hz => (h.map.point_eq z hz).trans (hcw z hz).symm, h.map.exists_family⟩
  obtain ⟨f₀, hf⟩ := h₁.exists_shift_eq hs h₂
  refine ⟨f₀, fun z hz μ μ' hμ => ?_⟩
  rw [SplittingClass.map_shift _ hμ, ← hf z hz, SplittingClass.shift_shift]

/-- A translation of the parameters that fixes the map moves a field by one weight. -/
theorem exists_apply_eq_shift (h : IsSplittingField c s Λ) (hs : IsPreconnected s) {w : Z → Z}
    (hw : ContinuousOn w s) (hmaps : MapsTo w s s) (hcw : ∀ z ∈ s, c (w z) = c z) :
    ∃ δ : ι → ℤ, ∀ z ∈ s, Λ (w z) = (Λ z).shift δ := by
  have h₁ : IsSplittingField c s fun z => Λ (w z) :=
    ⟨fun z hz => (h.point_eq _ (hmaps hz)).trans (hcw z hz), (h.comp hw hmaps).exists_family⟩
  obtain ⟨δ, hδ⟩ := h.exists_shift_eq hs h₁
  exact ⟨δ, fun z hz => (hδ z hz).symm⟩

/-- **Once round a loop a field moves by the monodromy.** -/
theorem apply_eq_shift_of_hasLoopMonodromy (h : IsSplittingField c s Λ) {σ : ℝ → Z}
    (hσ : ContinuousOn σ (Icc 0 1)) (hmaps : MapsTo σ (Icc 0 1) s) {γ : ℝ → X}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t = c (σ t)) (hloop : c (σ 1) = c (σ 0)) {ℓ : ι → ℤ}
    (hm : HasLoopMonodromy τ a γ fun i => (ℓ i : ℝ)) :
    Λ (σ 1) = (Λ (σ 0)).shift (-ℓ) := by
  obtain ⟨-, ⟨S⟩, hmon⟩ := hm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let T : Icc (0 : ℝ) 1 → τ.TorusSplitting a := fun t =>
    { frame := S.frame t
      rep := S.rep t
      continuous_rep := fun v => (S.continuous_rep v).comp_continuous
        (continuous_const.prodMk continuous_id) fun y => ⟨t.2, trivial⟩
      rep_add := S.rep_add t t.2
      rep_int := S.rep_int t t.2
      smul_frame := S.smul_frame t t.2 }
  have hT : IsContinuousFamily T :=
    ⟨S.continuous_frame.comp_continuous continuous_subtype_val fun t => t.2,
      fun v => (S.continuous_rep v).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun q => ⟨q.1.2, trivial⟩⟩
  let L : ℝ → τ.SplittingClass a := fun t => (T (projIcc 0 1 zero_le_one t)).toClass
  have hL : ∀ t : Icc (0 : ℝ) 1, L t = (T t).toClass := fun t => by
    simp only [L, projIcc_val]
  have hLfield : IsSplittingField (fun t => c (σ t)) (Icc 0 1) L :=
    ⟨fun t ht => by
      rw [show L t = (T ⟨t, ht⟩).toClass from hL ⟨t, ht⟩, SplittingClass.point_toClass]
      exact (S.proj_frame t ht).trans (hγ t ht),
    fun _ _ => ⟨Icc 0 1, T, self_mem_nhdsWithin, hT, fun x => (hL x).symm⟩⟩
  obtain ⟨μ, hμ⟩ := (h.comp hσ hmaps).exists_shift_eq isPreconnected_Icc hLfield
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    (by rw [S.proj_frame 0 h0, S.proj_frame 1 h1, hγ 0 h0, hγ 1 h1, hloop])
  have hcls : L 1 = (L 0).shift (-ℓ) := by
    rw [show L 1 = (T ⟨1, h1⟩).toClass from hL ⟨1, h1⟩,
      show L 0 = (T ⟨0, h0⟩).toClass from hL ⟨0, h0⟩, SplittingClass.shift_toClass, eq_comm,
      TorusSplitting.toClass_eq_iff]
    refine ⟨w, TorusSplitting.ext' hw.symm (funext fun y => Subtype.ext ?_)⟩
    have hexp : (Circle.exp (2 * Real.pi * ∑ i, (ℓ i : ℝ) * y i) : ℂ) = (weightExp ℓ y : ℂ) := by
      simp [weightExp, weightForm_apply, mul_comm]
    have hmy := hmon S w hw.symm y
    rw [hexp] at hmy
    show (S.rep 1 y : H →L[ℂ] H) = _
    simp only [TorusSplitting.move_rep, TorusSplitting.shift_rep, Submonoid.coe_mul,
      coe_weightUnitary, neg_neg, smul_mul_assoc, one_mul, mul_smul_comm, ← Unitary.star_eq_inv,
      Unitary.coe_star]
    show _ = (weightExp ℓ y : ℂ) • (star (w : H →L[ℂ] H) * (S.rep 0 y : H →L[ℂ] H) *
      (w : H →L[ℂ] H))
    rw [mul_assoc, ← mul_smul_comm, ← hmy, ← mul_assoc, Unitary.star_mul_self_of_mem w.2, one_mul]
  rw [← hμ 1 h1, ← hμ 0 h0, SplittingClass.shift_shift, add_comm,
    ← SplittingClass.shift_shift] at hcls
  have hcancel := congrArg (SplittingClass.shift (-μ)) hcls
  simpa using hcancel

end IsSplittingField

end KTheory.CompactOperatorBundle
