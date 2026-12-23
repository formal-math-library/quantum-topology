/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.PrincipalDivision
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Horizontal sections of a principal bundle

A horizontal section of a connection over an open set is a smooth section whose velocities the
connection kills.  Two of them differ by a locally constant element of the group.  The base may
have a boundary.

## Main definition

* `PrincipalBundle.IsHorizontalSection`.

## Main results

* `PrincipalBundle.IsHorizontalSection.eventually_eq`: two horizontal sections.
* `PrincipalBundle.IsHorizontalSection.apply_mfderiv`: the connection on maps that move in a
  horizontal section.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]

/-- The section `s` over the open set `U` is smooth and the form `Θ` kills its velocities. -/
def IsHorizontalSection (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (U : Set M)
    (s : M → P.E) : Prop :=
  IsOpen U ∧ ContMDiffOn IM I' ∞ s U ∧ (∀ y ∈ U, P.proj (s y) = y) ∧
    ∀ y ∈ U, ∀ v, Θ (s y) (mfderiv IM I' s y v) = 0

variable {IM I'} {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} {U V : Set M}
  {s s' q : M → P.E}

/-- A horizontal section restricts to a smaller open set. -/
theorem IsHorizontalSection.mono (hs : IsHorizontalSection IM I' Θ U s) (hVU : V ⊆ U)
    (hV : IsOpen V) : IsHorizontalSection IM I' Θ V s :=
  ⟨hV, hs.2.1.mono hVU, fun y hy => hs.2.2.1 y (hVU hy), fun y hy => hs.2.2.2 y (hVU hy)⟩

omit [ChartedSpace H G] [ChartedSpace HM M] [ChartedSpace H' P.E] in
/-- The group coordinate of a section over chosen points. -/
theorem exists_coord (hq : ∀ x, P.proj (q x) = x) (hs : ∀ y ∈ U, P.proj (s y) = y) :
    ∃ g : M → G, ∀ y ∈ U, op (g y) • q y = s y := by
  classical
  exact ⟨fun y => if h : y ∈ U then
    (P.exists_smul_eq (p := q y) (q := s y) ((hq y).trans (hs y h).symm)).choose else 1,
    fun y hy => by
      simp only [dif_pos hy]
      exact (P.exists_smul_eq (p := q y) (q := s y) ((hq y).trans (hs y hy).symm)).choose_spec⟩

omit [ChartedSpace H G] [ChartedSpace HM M] [ChartedSpace H' P.E] in
/-- Every point has a coordinate over chosen points, and it commutes with the action. -/
theorem exists_fibreCoordinate (hq : ∀ x, P.proj (q x) = x) :
    ∃ c : P.E → G, (∀ p, op (c p) • q (P.proj p) = p) ∧ ∀ g p, c (op g • p) = c p * g := by
  choose c hc using fun p : P.E => P.exists_smul_eq (p := q (P.proj p)) (q := p) (hq _)
  refine ⟨c, hc, fun g p => P.smul_left_injective (q (P.proj p)) ?_⟩
  have h1 := hc (op g • p)
  rw [P.proj_smul] at h1
  show op (c (op g • p)) • q _ = op (c p * g) • q _
  rw [h1, op_mul, mul_smul, hc]

variable [LieGroup I ∞ G] [IsManifold IM ∞ M] [IsManifold I' ∞ P.E] {hP : P.IsSmooth IM I I'}

section Moved

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

/-- A connection on the velocity of `S · κ` is `Ad κ⁻¹` of its value on the velocity of `S`, plus
the logarithmic derivative of `κ`. -/
theorem IsConnection.apply_mfderiv_eventually (hΘ : P.IsConnection I I' hP Θ) {Φ S : N → P.E}
    {κ : N → G} {n : N} (hκ : MDifferentiableAt J I κ n) (hS : MDifferentiableAt J I' S n)
    (heq : Φ =ᶠ[𝓝 n] fun m => op (κ m) • S m) (v : TangentSpace J n) :
    @id E (Θ (Φ n) (mfderiv J I' Φ n v)) =
      @id E (LieGroup.adjoint I G (κ n)⁻¹ (Θ (S n) (mfderiv J I' S n v))) +
        @id E (mfderiv J I (fun m => (κ n)⁻¹ * κ m) n v) := by
  have e1 := hΘ.apply_mfderiv_smul hS hκ v
  have e2 := mfderiv_comp_apply_of_eq (g := fun z : G => (κ n)⁻¹ * z) (f := κ) n
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) hκ rfl v
  refine Eq.trans ?_ (e1.trans (congrArg (fun c : E => _ + c) e2.symm))
  rw [heq.mfderiv_eq]
  exact form_apply_congr Θ heq.eq_of_nhds _

/-- A connection reads a map that moves in the horizontal section `s` times `κ` as the
logarithmic derivative of `κ`. -/
theorem IsHorizontalSection.apply_mfderiv (hs : IsHorizontalSection IM I' Θ U s)
    (hΘ : P.IsConnection I I' hP Θ) {Φ : N → P.E} {f : N → M} {κ : N → G} {n : N}
    (hκ : MDifferentiableAt J I κ n) (hf : MDifferentiableAt J IM f n) (hU : f n ∈ U)
    (heq : Φ =ᶠ[𝓝 n] fun m => op (κ m) • s (f m)) (v : TangentSpace J n) :
    @id E (Θ (Φ n) (mfderiv J I' Φ n v)) = @id E (mfderiv J I (fun m => (κ n)⁻¹ * κ m) n v) := by
  have hsd : MDifferentiableAt IM I' s (f n) :=
    (hs.2.1.contMDiffAt (hs.1.mem_nhds hU)).mdifferentiableAt (by simp)
  refine (hΘ.apply_mfderiv_eventually hκ (hsd.comp n hf) heq v).trans ?_
  rw [Function.comp_apply, mfderiv_comp_apply_of_eq (g := s) (f := f) n hsd hf rfl v,
    hs.2.2.2 _ hU, map_zero]
  exact zero_add _

end Moved

/-- A map to the group whose logarithmic derivative vanishes on an open set is locally constant
there. -/
theorem eventually_eq_of_logDeriv_eq_zero (hU : IsOpen U) {g : M → G}
    (hg : ContMDiffOn IM I ∞ g U)
    (h : ∀ y ∈ U, ∀ v : TangentSpace IM y,
      @id E (mfderiv IM I (fun m => (g y)⁻¹ * g m) y v) = 0) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, g y = g x := by
  have hgd : ∀ y ∈ U, MDifferentiableAt IM I g y := fun y hy =>
    (hg.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hzero : ∀ y ∈ U, mfderiv IM I g y = 0 := by
    refine fun y hy => ContinuousLinearMap.ext fun v => ?_
    have hgd' : MDifferentiableAt IM I (fun m => (g y)⁻¹ * g m) y :=
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)).comp y (hgd y hy)
    have e2 := mfderiv_comp_apply_of_eq (g := fun z : G => g y * z)
      (f := fun m => (g y)⁻¹ * g m) y
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) hgd' rfl v
    rw [show ((fun z : G => g y * z) ∘ fun m => (g y)⁻¹ * g m) = g from
      funext fun z => mul_inv_cancel_left _ _] at e2
    exact e2.trans ((congrArg _ (h y hy v)).trans (map_zero _))
  set φ := extChartAt I (g x) with hφ
  set W := U ∩ g ⁻¹' φ.source with hW
  have hWo : IsOpen W := hg.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hxW : x ∈ W := ⟨hx, mem_extChartAt_source _⟩
  have hφd : ∀ y ∈ W, MDifferentiableAt I 𝓘(ℝ, E) φ (g y) := fun y hy =>
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source I]; exact hy.2)
  have h := Manifold.eventually_eq_of_mfderiv_eq_zero (I := IM) hWo (s := φ ∘ g)
    (fun y hy => (hφd y hy).comp y (hgd y hy.1))
    (fun y hy => by
      rw [mfderiv_comp y (hφd y hy) (hgd y hy.1), hzero y hy.1]
      exact ContinuousLinearMap.comp_zero _) hxW
  filter_upwards [h, hWo.mem_nhds hxW] with y hy hyW
  exact φ.injOn hyW.2 (mem_extChartAt_source _) hy

/-- A translate of a horizontal section is horizontal. -/
theorem IsHorizontalSection.smul (hs : IsHorizontalSection IM I' Θ U s)
    (hΘ : P.IsConnection I I' hP Θ) (h : G) :
    IsHorizontalSection IM I' Θ U fun y => op h • s y := by
  refine ⟨hs.1, hP.contMDiff_smul.comp_contMDiffOn (hs.2.1.prodMk contMDiffOn_const),
    fun y hy => by rw [P.proj_smul]; exact hs.2.2.1 y hy, fun y hy v => ?_⟩
  refine (hs.apply_mfderiv hΘ (J := IM) (f := id) (κ := fun _ => h) mdifferentiableAt_const
    mdifferentiableAt_id hy EventuallyEq.rfl v).trans ?_
  rw [mfderiv_const]
  rfl

/-- Two horizontal sections differ by a locally constant element of the group. -/
theorem IsHorizontalSection.eventually_eq (hs : IsHorizontalSection IM I' Θ U s)
    (hs' : IsHorizontalSection IM I' Θ V s') (hΘ : P.IsConnection I I' hP Θ) {g : M → G}
    (hg : ∀ y ∈ U ∩ V, op (g y) • s y = s' y) {x : M} (hx : x ∈ U ∩ V) :
    ∀ᶠ y in 𝓝 x, g y = g x := by
  obtain ⟨e, hxe, he, hesm, -⟩ := hP.exists_trivialization x
  set W := U ∩ V ∩ e.baseSet with hW
  have hWo : IsOpen W := (hs.1.inter hs'.1).inter e.open_baseSet
  have hmem : ∀ y ∈ W, s y ∈ e.source ∧ s' y ∈ e.source := fun y hy =>
    ⟨e.mem_source.2 (by rw [hs.2.2.1 y hy.1.1]; exact hy.2),
      e.mem_source.2 (by rw [hs'.2.2.1 y hy.1.2]; exact hy.2)⟩
  have heq : ∀ y ∈ W, g y = (e (s y)).2⁻¹ * (e (s' y)).2 := fun y hy => by
    rw [← hg y hy.1, he _ (hmem y hy).1, inv_mul_cancel_left]
  have hgs : ContMDiffOn IM I ∞ g W :=
    ((((contMDiff_snd.comp_contMDiffOn hesm).comp (hs.2.1.mono fun y hy => hy.1.1)
      fun y hy => (hmem y hy).1).inv).mul
      ((contMDiff_snd.comp_contMDiffOn hesm).comp (hs'.2.1.mono fun y hy => hy.1.2)
        fun y hy => (hmem y hy).2)).congr heq
  refine eventually_eq_of_logDeriv_eq_zero hWo hgs (fun y hy v => ?_) ⟨hx, hxe⟩
  exact (hs.apply_mfderiv hΘ (J := IM) (f := id)
    ((hgs.contMDiffAt (hWo.mem_nhds hy)).mdifferentiableAt (by simp)) mdifferentiableAt_id hy.1.1
    (eventually_of_mem (hWo.mem_nhds hy) fun w hw => (hg w hw.1).symm) v).symm.trans
      (hs'.2.2.2 y hy.1.2 v)

/-- The group coordinates of two horizontal sections over chosen points have a locally constant
quotient. -/
theorem IsHorizontalSection.eventually_coord (hs : IsHorizontalSection IM I' Θ U s)
    (hs' : IsHorizontalSection IM I' Θ V s') (hΘ : P.IsConnection I I' hP Θ) {g g' : M → G}
    (hg : ∀ y ∈ U, op (g y) • q y = s y) (hg' : ∀ y ∈ V, op (g' y) • q y = s' y)
    {x : M} (hx : x ∈ U ∩ V) : ∀ᶠ y in 𝓝 x, (g y)⁻¹ * g' y = (g x)⁻¹ * g' x :=
  hs.eventually_eq hs' hΘ (g := fun y => (g y)⁻¹ * g' y) (fun y hy => by
    rw [← hg y hy.1, ← hg' y hy.2, smul_smul, ← op_mul, mul_inv_cancel_left]) hx

/-- The group coordinate over a smooth section is smooth. -/
theorem IsHorizontalSection.exists_coordinate (hs : IsHorizontalSection IM I' Θ U s)
    (hP : P.IsSmooth IM I I') :
    ∃ κ : P.E → G, ContMDiffOn I' I ∞ κ (P.proj ⁻¹' U) ∧
      ∀ p, P.proj p ∈ U → op (κ p) • s (P.proj p) = p := by
  classical
  let κ : P.E → G := fun p => if h : P.proj p ∈ U then
    (P.exists_smul_eq (p := s (P.proj p)) (q := p) (hs.2.2.1 _ h)).choose else 1
  have hκ : ∀ p, P.proj p ∈ U → op (κ p) • s (P.proj p) = p := fun p hp => by
    simp only [κ, dif_pos hp]
    exact (P.exists_smul_eq (p := s (P.proj p)) (q := p) (hs.2.2.1 _ hp)).choose_spec
  refine ⟨κ, fun p hp => ContMDiffAt.contMDiffWithinAt ?_, hκ⟩
  obtain ⟨e, hpe, he, hesm, -⟩ := hP.exists_trivialization (P.proj p)
  have hπ : ContMDiff I' IM ∞ P.proj := hP.contMDiff_proj
  have hV : IsOpen (P.proj ⁻¹' (U ∩ e.baseSet)) :=
    (hs.1.inter e.open_baseSet).preimage hπ.continuous
  have hmem : ∀ x ∈ P.proj ⁻¹' (U ∩ e.baseSet), x ∈ e.source ∧ s (P.proj x) ∈ e.source :=
    fun x hx => ⟨e.mem_source.2 hx.2, e.mem_source.2 (by rw [hs.2.2.1 _ hx.1]; exact hx.2)⟩
  have hsm : ContMDiffOn I' I ∞ (fun x => (e (s (P.proj x))).2⁻¹ * (e x).2)
      (P.proj ⁻¹' (U ∩ e.baseSet)) :=
    (((contMDiff_snd.comp_contMDiffOn hesm).comp
      (hs.2.1.comp hπ.contMDiffOn fun x hx => hx.1) fun x hx => (hmem x hx).2).inv).mul
      ((contMDiff_snd.comp_contMDiffOn hesm).mono fun x hx => (hmem x hx).1)
  refine (hsm.congr fun x hx => ?_).contMDiffAt (hV.mem_nhds ⟨hp, hpe⟩)
  have h1 := he _ (hmem x hx).2 (κ x)
  rw [hκ x hx.1] at h1
  rw [h1, inv_mul_cancel_left]

end PrincipalBundle

end
