/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Relative
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.Relative.CocoreSweep
import Canon.Lemmas.Skein.SlabBand

/-!
# Coordinates of a 2-handle which extend across the attaching annulus

A 2-handle of a three-manifold `W` is the image of the standard handle `D² × [-1, 1]` under a
smooth embedding `η`, which is given on the standard handle only.  When the points of the attaching
annulus are interior points of `W`, the part `|z| ≤ c` of the handle, for `c < 1`, has a
neighbourhood in `W` with coordinates in `ℝ³` which invert `η` on the handle.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TwoHandle

open Skein

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Local extensions give an extension near a compact set.**  Let `f` be a map which near each
point of a compact set `C` agrees on the set `S` with a smooth map.  Then it agrees on `S` with a
smooth map defined on an open set around `C`. -/
theorem exists_contMDiffOn_eqOn_of_local {C S : Set M} (hC : IsCompact C) {f : M → V}
    (hloc : ∀ x ∈ C, ∃ U ∈ 𝓝 x, ∃ g : M → V, ContMDiffOn I 𝓘(ℝ, V) ∞ g U ∧ EqOn g f (U ∩ S)) :
    ∃ (O : Set M) (F : M → V), IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, V) ∞ F O ∧
      EqOn F f (O ∩ S) := by
  choose! U hU g hg hgf using hloc
  have hb : ∀ x ∈ C, ∃ β : SmoothBumpFunction I x, tsupport β ⊆ interior (U x) := fun x hx => by
    obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
      (interior_mem_nhds.2 (hU x hx))
    exact ⟨β, hβ⟩
  choose β hβ using hb
  obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' (fun x hx => support (β x hx))
    fun x hx => (β x hx).support_mem_nhds
  have hsm : ∀ x : C, ContMDiff I 𝓘(ℝ, V) ∞ fun y => β x x.2 y • g x y := fun x =>
    contMDiff_of_tsupport fun y hy => by
      have h1 : y ∈ interior (U x) := hβ x x.2 (tsupport_smul_subset_left _ _ hy)
      exact (β x x.2).contMDiffAt.smul ((hg x x.2).contMDiffAt (mem_interior_iff_mem_nhds.1 h1))
  set s : M → ℝ := fun y => ∑ x ∈ t, β x x.2 y with hs
  have hspos : ∀ y ∈ ⋃ x ∈ t, support (β x x.2), 0 < s y := by
    intro y hy
    simp only [mem_iUnion, exists_prop] at hy
    obtain ⟨x, hxt, hx⟩ := hy
    exact (lt_of_le_of_ne (β x x.2).nonneg (Ne.symm hx)).trans_le
      (Finset.single_le_sum (f := fun x : C => β x x.2 y) (fun x _ => (β x x.2).nonneg) hxt)
  refine ⟨⋃ x ∈ t, support (β x x.2), fun y => (s y)⁻¹ • ∑ x ∈ t, β x x.2 y • g x y,
    isOpen_biUnion fun x _ => (β x x.2).isOpen_support, ht, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ s y :=
      (contMDiff_finsetSum fun (x : C) _ => (β x x.2).contMDiff) y
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (s y)⁻¹) y :=
      (contDiffAt_inv ℝ (hspos y hy).ne').contMDiffAt.comp y h1
    exact (h2.smul ((contMDiff_finsetSum fun (x : C) _ => hsm x) y)).contMDiffWithinAt
  · have h1 : ∀ x ∈ t, β x x.2 y • g x y = β x x.2 y • f y := fun x _ => by
      by_cases h0 : β x x.2 y = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hgf x x.2 ⟨interior_subset (hβ x x.2 (subset_tsupport _ h0)), hy.2⟩]
    show (s y)⁻¹ • ∑ x ∈ t, β x x.2 y • g x y = f y
    rw [Finset.sum_congr rfl h1, ← Finset.sum_smul, smul_smul, inv_mul_cancel₀ (hspos y hy.1).ne',
      one_smul]

end Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {η : EuclideanSpace ℝ (Fin 3) → W}

/-- The squared distance to the third coordinate axis. -/
def radiusSq (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p 0 * p 0 + p 1 * p 1

/-- The squared distance to the axis is smooth. -/
theorem contDiff_radiusSq : ContDiff ℝ ∞ radiusSq := by
  unfold radiusSq
  fun_prop

/-- The derivative of the squared distance to the axis at a point in the direction of the point
itself. -/
theorem fderiv_radiusSq_self (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ radiusSq p p = 2 * radiusSq p := by
  have h : ∀ k : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 := ((h 0).mul (h 0)).add ((h 1).mul (h 1))
  rw [show radiusSq = fun q : EuclideanSpace ℝ (Fin 3) => q 0 * q 0 + q 1 * q 1 from rfl]
  erw [h1.fderiv]
  simp
  ring

/-- **The embedding of a handle extends across the attaching annulus, locally.**  Let `η` be smooth
on the standard handle, and let `p` be a point of the standard handle at a height of absolute
value less than `1` whose image is an interior point of the manifold.  Then `η` agrees on the
standard handle near `p` with a map which is smooth on an open set around `p`. -/
theorem exists_contMDiffOn_extension (hE : Module.finrank ℝ E = 3)
    (hη : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ η standardHandle)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandle) (hp2 : |p 2| < 1)
    (hint : I.IsInteriorPoint (η p)) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 3))) (θ : EuclideanSpace ℝ (Fin 3) → W), IsOpen O ∧ p ∈ O ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ θ O ∧ EqOn θ η (O ∩ standardHandle) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := SlabBand.continuous_apply 2
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  set φ := extChartAt I (η p) with hφ
  -- a neighbourhood of `p` whose part in the handle goes to the chart
  obtain ⟨U₀, hU₀, hpU₀, hU₀s⟩ := mem_nhdsWithin.1
    ((hη.continuousOn p hp).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) (η p)))
  set U₁ : Set (EuclideanSpace ℝ (Fin 3)) := U₀ ∩ {q | |q 2| < 1} with hU₁
  have hU₁o : IsOpen U₁ := hU₀.inter (isOpen_lt hc2.abs continuous_const)
  have hpU₁ : p ∈ U₁ := ⟨hpU₀, hp2⟩
  set ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => 1 - radiusSq q with hρ
  have hρs : ContDiff ℝ ∞ ρ := contDiff_const.sub contDiff_radiusSq
  have hmem : U₁ ∩ {q | 0 ≤ ρ q} ⊆ U₀ ∩ standardHandle := fun q hq =>
    ⟨hq.1.1, sub_nonneg.1 hq.2, le_of_lt hq.1.2⟩
  have hf : ContDiffOn ℝ ∞ (fun q => e (φ (η q))) (U₁ ∩ {q | 0 ≤ ρ q}) := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, E) ∞ (φ ∘ η)
        (U₁ ∩ {q | 0 ≤ ρ q}) :=
      (contMDiffOn_extChartAt (x := η p)).comp (hη.mono fun q hq => (hmem hq).2) fun q hq => by
        rw [← extChartAt_source I]
        exact hU₀s (hmem hq)
    exact e.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h1)
  obtain ⟨g, O, hO, hpO, hg, hgf⟩ : ∃ (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (O : Set (EuclideanSpace ℝ (Fin 3))), IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      ∀ y ∈ O, 0 ≤ ρ y → g y = e (φ (η y)) := by
    rcases hp.1.lt_or_eq with h1 | h1
    · exact ⟨fun q => e (φ (η q)), U₁ ∩ {q | 0 < ρ q},
        hU₁o.inter (isOpen_lt continuous_const hρs.continuous), ⟨hpU₁, sub_pos.2 h1⟩,
        hf.mono fun q hq => ⟨hq.1, (show 0 < ρ q from hq.2).le⟩, fun _ _ _ => rfl⟩
    · refine SeeleyExtension.exists_contDiffOn_extension_of_regular isOpen_univ (mem_univ p)
        hρs.contDiffOn (v := p) ?_ (hU₁o.mem_nhds hpU₁) hf
      have h2 : fderiv ℝ ρ p = -fderiv ℝ radiusSq p := by
        rw [hρ, fderiv_const_sub]
      rw [h2, neg_apply, fderiv_radiusSq_self, radiusSq, h1]
      norm_num
  have hgp : g p = e (φ (η p)) := hgf p hpO (sub_nonneg.2 hp.1)
  have hgc : ContinuousOn (fun q => e.symm (g q)) O := e.symm.continuous.comp_continuousOn
    hg.continuousOn
  have hV : IsOpen (O ∩ (fun q => e.symm (g q)) ⁻¹' interior φ.target) :=
    hgc.isOpen_inter_preimage hO isOpen_interior
  refine ⟨(O ∩ (fun q => e.symm (g q)) ⁻¹' interior φ.target) ∩ U₁, fun q => φ.symm (e.symm (g q)),
    hV.inter hU₁o, ⟨⟨hpO, ?_⟩, hpU₁⟩, ?_, ?_⟩
  · show e.symm (g p) ∈ interior φ.target
    rw [hgp, e.symm_apply_apply]
    exact (I.isInteriorPoint_iff).1 hint
  · exact (contMDiffOn_extChartAt_symm (η p)).comp
      (contMDiffOn_iff_contDiffOn.2 (e.symm.contDiff.comp_contDiffOn
        (hg.mono fun q hq => hq.1.1))) fun q hq => interior_subset (s := φ.target) hq.1.2
  · rintro q ⟨⟨⟨hqO, -⟩, hqU⟩, hqS⟩
    show φ.symm (e.symm (g q)) = η q
    rw [hgf q hqO (sub_nonneg.2 hqS.1), e.symm_apply_apply]
    exact φ.left_inv (hU₀s ⟨hqU.1, hqS⟩)

/-- An injective linear map between spaces of the same finite dimension is bijective. -/
theorem bijective_of_injective_of_finrank_eq {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ V'] (h : Module.finrank ℝ V = Module.finrank ℝ V') {L : V →L[ℝ] V'}
    (hL : Injective L) : Bijective L :=
  ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) h).1 hL⟩

/-- **Local coordinates at a point of a handle.**  At the image of a point of the standard handle
at a height of absolute value less than `1` there is a smooth map to `ℝ³`, defined near that point,
which inverts the embedding of the handle. -/
theorem exists_local_inverse [T2Space W] (hE : Module.finrank ℝ E = 3)
    (hη : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ η standardHandle)
    (hd : ∀ p ∈ standardHandle, Injective
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I η standardHandle p))
    (hinj : InjOn η standardHandle) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandle)
    (hp2 : |p 2| < 1) (hint : I.IsInteriorPoint (η p)) :
    ∃ U ∈ 𝓝 (η p), ∃ κ : W → EuclideanSpace ℝ (Fin 3),
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ U ∧
      ∀ q ∈ standardHandle, η q ∈ U → κ (η q) = q := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨O, θ, hO, hpO, hθ, hθη⟩ := exists_contMDiffOn_extension hE hη hp hp2 hint
  have hθat : ∀ q ∈ O, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ θ q := fun q hq =>
    (hθ q hq).contMDiffAt (hO.mem_nhds hq)
  have hθp : θ p = η p := hθη ⟨hpO, hp⟩
  have hud : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) standardHandle p :=
    SlabBand.uniqueMDiffOn_solidCylinder p hp
  have hev : θ =ᶠ[𝓝[standardHandle] p] η := by
    filter_upwards [inter_mem_nhdsWithin standardHandle (hO.mem_nhds hpO)] with q hq
    exact hθη ⟨hq.2, hq.1⟩
  -- the differential of the extension is bijective, so the extension has a local inverse
  have hder : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I θ p : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I η standardHandle p :=
    (MDifferentiable.mfderivWithin ((hθat p hpO).mdifferentiableAt (by simp)) hud).symm.trans
      (hev.mfderivWithin_eq hθp)
  have hbij : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I θ p) := by
    refine bijective_of_injective_of_finrank_eq (V := EuclideanSpace ℝ (Fin 3)) (V' := E)
      (finrank_euclideanSpace_fin.trans hE.symm) ?_
    rw [hder]
    exact hd p hp
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ θ p :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (by filter_upwards [hO.mem_nhds hpO] with q hq using hθat q hq) hbij
  -- the points of the handle near `η p` come from points near `p`
  set O' : Set (EuclideanSpace ℝ (Fin 3)) := O ∩ hloc.localInverse.target with hO'
  have hO'o : IsOpen O' := hO.inter hloc.localInverse.open_target
  have hK : IsCompact (η '' (standardHandle \ O')) :=
    (isCompact_standardHandle.diff hO'o).image_of_continuousOn
      (hη.continuousOn.mono sdiff_subset)
  have hpK : η p ∉ η '' (standardHandle \ O') := by
    rintro ⟨q, hq, hqp⟩
    exact hq.2 (hinj hq.1 hp hqp ▸ ⟨hpO, hloc.localInverse_mem_target⟩)
  refine ⟨hloc.localInverse.source ∩ (η '' (standardHandle \ O'))ᶜ,
    inter_mem (hloc.localInverse_open_source.mem_nhds (hθp ▸ hloc.localInverse_mem_source))
      (hK.isClosed.isOpen_compl.mem_nhds hpK), hloc.localInverse,
    hloc.localInverse_contMDiffOn.mono inter_subset_left, fun q hq hqU => ?_⟩
  have hqO : q ∈ O' := by
    by_contra h
    exact hqU.2 ⟨q, ⟨hq, h⟩, rfl⟩
  rw [← hθη ⟨hqO.1, hq⟩]
  exact hloc.localInverse_left_inv hqO.2

/-- **Coordinates around a 2-handle.**  Let `η` be a smooth embedding of the standard handle in a
three-manifold `W`, such that the points of the handle at heights of absolute value less than `1`
are interior points of `W`.  For every `c < 1` there are an open set `V` of `W`, which contains the
part of the handle at heights of absolute value at most `c`, and an injective local diffeomorphism
`κ` of `V` to `ℝ³` which inverts `η` at the points of the handle in `V`. -/
theorem exists_coordinates [T2Space W] (hE : Module.finrank ℝ E = 3)
    (hη : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ η standardHandle)
    (hd : ∀ p ∈ standardHandle, Injective
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I η standardHandle p))
    (hinj : InjOn η standardHandle)
    (hint : ∀ p ∈ standardHandle, |p 2| < 1 → I.IsInteriorPoint (η p)) {c : ℝ} (hc : c < 1) :
    ∃ (V : Set W) (κ : W → EuclideanSpace ℝ (Fin 3)), IsOpen V ∧
      (∀ p ∈ standardHandle, |p 2| ≤ c → η p ∈ V) ∧ InjOn κ V ∧
      (∀ x ∈ V, IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ x) ∧
      ∀ p ∈ standardHandle, η p ∈ V → κ (η p) = p := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hc2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := SlabBand.continuous_apply 2
  have hC : IsCompact (η '' (standardHandle ∩ {p | |p 2| ≤ c})) :=
    (isCompact_standardHandle.inter_right (isClosed_le hc2.abs continuous_const)
      ).image_of_continuousOn (hη.continuousOn.mono inter_subset_left)
  -- a smooth map near the compact part of the handle which inverts `η`
  obtain ⟨O, κ, hO, hCO, hκ, hκη⟩ := exists_contMDiffOn_eqOn_of_local (I := I)
    (S := η '' standardHandle) hC (f := invFunOn η standardHandle) (by
      rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩
      obtain ⟨U, hU, g, hg, hgη⟩ := exists_local_inverse hE hη hd hinj hp
        (lt_of_le_of_lt hpc hc) (hint p hp (lt_of_le_of_lt hpc hc))
      refine ⟨U, hU, g, hg, ?_⟩
      rintro _ ⟨hqU, q, hq, rfl⟩
      rw [hgη q hq hqU, hinj.leftInvOn_invFunOn hq])
  have hκη' : ∀ p ∈ standardHandle, η p ∈ O → κ (η p) = p := fun p hp hpO => by
    rw [hκη ⟨hpO, p, hp, rfl⟩, hinj.leftInvOn_invFunOn hp]
  have hκat : ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ x := fun x hx =>
    (hκ x hx).contMDiffAt (hO.mem_nhds hx)
  -- it is a local diffeomorphism at the points of the compact part
  have hloc : ∀ x ∈ η '' (standardHandle ∩ {p | |p 2| ≤ c}),
      IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ x := by
    rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩
    have hpO : η p ∈ O := hCO ⟨p, ⟨hp, hpc⟩, rfl⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (hint p hp (lt_of_le_of_lt hpc hc))
      (by filter_upwards [hO.mem_nhds hpO] with q hq using hκat q hq) ?_
    have hud : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) standardHandle p :=
      SlabBand.uniqueMDiffOn_solidCylinder p hp
    have hev : κ ∘ η =ᶠ[𝓝[standardHandle] p] id := by
      filter_upwards [self_mem_nhdsWithin,
        (hη.continuousOn p hp).preimage_mem_nhdsWithin (hO.mem_nhds hpO)] with q hq hqO
      exact hκη' q hq hqO
    have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (κ ∘ η)
        standardHandle p = (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) κ (η p)).comp
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I η standardHandle p) :=
      mfderiv_comp_mfderivWithin p ((hκat _ hpO).mdifferentiableAt (by simp))
        (hη.mdifferentiableOn (by simp) p hp) hud
    have h2 : (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (κ ∘ η)
        standardHandle p : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        ContinuousLinearMap.id ℝ _ :=
      (hev.mfderivWithin_eq (hκη' p hp hpO)).trans (mfderivWithin_id hud)
    have hsurj : Surjective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) κ (η p)) := fun v =>
      ⟨mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I η standardHandle p v, by
        have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
          (h1.symm.trans h2)
        exact h3⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := E)
      (V₂ := EuclideanSpace ℝ (Fin 3)) (f := (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) κ (η p) :
        E →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap)
      (hE.trans finrank_euclideanSpace_fin.symm)).2 hsurj, hsurj⟩
  -- it is injective near the compact part
  obtain ⟨T, hT, hCT, hTinj⟩ := InjOn.exists_isOpen_superset (f := κ) (by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
      rw [hκη' p hp.1 (hCO ⟨p, hp, rfl⟩), hκη' q hq.1 (hCO ⟨q, hq, rfl⟩)] at h
      rw [h]) hC (fun x hx => (hloc x hx).contMDiffAt.continuousAt) fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := hloc x hx
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun a ha b hb hab =>
      Φ.injOn ha hb ((hΦ ha).symm.trans (hab.trans (hΦ hb)))⟩
  have hD : IsOpen {x | IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ x} := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨Φ, hxΦ, hΦ⟩ => ?_
    filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy
    exact ⟨Φ, hy, hΦ⟩
  refine ⟨O ∩ T ∩ {x | IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ x}, κ,
    (hO.inter hT).inter hD, fun p hp hpc => ?_, hTinj.mono fun x hx => hx.1.2, fun x hx => hx.2,
    fun p hp hpV => hκη' p hp hpV.1.1⟩
  have hmem : η p ∈ η '' (standardHandle ∩ {p | |p 2| ≤ c}) := ⟨p, ⟨hp, hpc⟩, rfl⟩
  exact ⟨⟨hCO hmem, hCT hmem⟩, hloc _ hmem⟩

end FurtherTheory.TwoHandle
