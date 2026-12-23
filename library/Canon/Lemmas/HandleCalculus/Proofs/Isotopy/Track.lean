import Canon.Other.Proofs.Lemmas.Manifold.RisingField
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The velocity field of a moving embedding

A map with injective differential at a point has a smooth left inverse near the image. So a smooth
family of embeddings of a compact set moves by a smooth field on the product of the time with the
ambient manifold.

## Main results

* `HandleCalculus.Isotopy.exists_leftInverse_near`: left inverses of immersions;
* `HandleCalculus.Isotopy.exists_local_field_chart`: fields with given coordinates in a chart;
* `HandleCalculus.Isotopy.exists_velocity_section_of_stationary`: the field of a family of
  embeddings with a standing part;
* `HandleCalculus.Isotopy.exists_velocity_section`: the case of no standing part.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- A smooth map with injective derivative at a point has a smooth left inverse near the point. -/
theorem exists_leftInverse_near {g : E' → E} {Z : Set E'} (hZ : IsOpen Z)
    (hg : ContDiffOn ℝ ∞ g Z) {z₀ : E'} (hz₀ : z₀ ∈ Z) (hinj : Injective (fderiv ℝ g z₀)) :
    ∃ (O : Set E) (r : E → E'), IsOpen O ∧ g z₀ ∈ O ∧ ContDiffOn ℝ ∞ r O ∧ MapsTo r O Z ∧
      ∀ᶠ z in 𝓝 z₀, g z ∈ O ∧ r (g z) = z := by
  obtain ⟨A₀, hA₀⟩ := (fderiv ℝ g z₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let A : E →L[ℝ] E' := A₀.toContinuousLinearMap
  have hAg : ContDiffOn ℝ ∞ (A ∘ g) Z := A.contDiff.comp_contDiffOn hg
  have hd : fderiv ℝ (A ∘ g) z₀ = ContinuousLinearMap.id ℝ E' :=
    (A.hasFDerivAt.comp z₀
      ((hg.contDiffAt (hZ.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun v => DFunLike.congr_fun hA₀ v)
  obtain ⟨ψ, hzψ, hψZ, hψe, -, hψs⟩ :=
    Canon.exists_smoothChart hZ hAg hz₀ (by rw [hd]; exact bijective_id)
  refine ⟨A ⁻¹' ψ.target, ψ.symm ∘ A, ψ.open_target.preimage A.continuous, ?_,
    hψs.comp A.contDiff.contDiffOn fun _ h => h, fun y hy => hψZ (ψ.map_target hy), ?_⟩
  · show A (g z₀) ∈ ψ.target
    rw [show A (g z₀) = ψ z₀ from (hψe hzψ).symm]; exact ψ.map_source hzψ
  · filter_upwards [ψ.open_source.mem_nhds hzψ] with z hz
    refine ⟨?_, ?_⟩
    · show A (g z) ∈ ψ.target
      rw [show A (g z) = ψ z from (hψe hz).symm]; exact ψ.map_source hz
    show ψ.symm (A (g z)) = z
    rw [show A (g z) = ψ z from (hψe hz).symm, ψ.left_inv hz]

section Field

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- On the product of the time with a manifold there is, over a chart of the manifold, a field of
unit time component with prescribed smooth coordinates. -/
theorem exists_local_field_chart {x : M} {U : Set (ℝ × M)}
    (hUs : ∀ q ∈ U, q.2 ∈ (chartAt E x).source) {b : ℝ × M → E}
    (hb : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ b U) :
    ∃ Y : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) q,
      CMDiff[U] ∞ (fun q ↦ (⟨q, Y q⟩ : TangentBundle (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) ∧
      ∀ q ∈ U, (Y q).1 = (1 : ℝ) ∧
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) q.2 (Y q).2 = b q ∧
        (b q = 0 → (Y q).2 = (0 : E)) := by
  let Y : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) q := fun q =>
    ((1 : ℝ), (tangentCoordChange 𝓘(ℝ, E) x q.2) q.2 (b q))
  have hsrc : ∀ q ∈ U, q.2 ∈ (extChartAt 𝓘(ℝ, E) x).source := fun q hq => by
    rw [extChartAt_source]; exact hUs q hq
  have hcoord : ∀ q ∈ U, (tangentCoordChange 𝓘(ℝ, E) q.2 x) q.2
      (tangentCoordChange 𝓘(ℝ, E) x q.2 q.2 (b q)) = b q := fun q hq => by
    rw [tangentCoordChange_comp ⟨⟨hsrc q hq, mem_extChartAt_source q.2⟩, hsrc q hq⟩,
      tangentCoordChange_self (hsrc q hq)]
  refine ⟨Y, fun q hq => ?_, fun q hq => ⟨rfl, ?_, fun h => ?_⟩⟩
  · have h1 : ContMDiffWithinAt (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
        (fun q : ℝ × M => (⟨q.2, (Y q).2⟩ : TangentBundle 𝓘(ℝ, E) M)) U q := by
      rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).contMDiffWithinAt_iff
        (by simpa using hUs q hq)]
      exact ⟨contMDiffWithinAt_snd, (hb q hq).congr (fun y hy => hcoord y hy) (hcoord q hq)⟩
    have h2 : ContMDiffWithinAt (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ)).tangent ∞
        (fun q : ℝ × M => (⟨q.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) U q := by
      rw [(trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)).contMDiffWithinAt_iff
        (by simp [chartAt_self_eq])]
      exact ⟨contMDiffWithinAt_fst, (contMDiffWithinAt_const (c := (1 : ℝ))).congr
        (fun y _ => by simp) (by simp)⟩
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E)) (M := ℝ)
      (M' := M)).contMDiffAt.comp_contMDiffWithinAt q (h2.prodMk h1)
  · refine (Canon.mfderiv_eq_fderiv_chart (hsrc q hq)
      ((contMDiffAt_extChartAt' (n := ∞) (hUs q hq)).mdifferentiableAt (by simp)) _).trans ?_
    rw [hcoord q hq]
    have hid : (extChartAt 𝓘(ℝ, E) x ∘ (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x q.2)]
        id := by
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds
        ((extChartAt 𝓘(ℝ, E) x).map_source (hsrc q hq))] with p hp
      exact (extChartAt 𝓘(ℝ, E) x).right_inv hp
    rw [hid.fderiv_eq, fderiv_id]
    rfl
  · show tangentCoordChange 𝓘(ℝ, E) x q.2 q.2 (b q) = 0
    rw [h, map_zero]

end Field

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]

/-- A smooth family of embeddings of a compact set `K` whose points outside a compact subset `K₁`
stand still, and whose points of `K₁` stay in an open set, moves by a smooth field on the product
of the time with the manifold: its time component is one, and outside the open set its space
component vanishes. -/
theorem exists_velocity_section_of_stationary {F : ℝ × X → M} {N : Set X} (hN : IsOpen N)
    (hF : ContMDiffOn (𝓘(ℝ).prod I') 𝓘(ℝ, E) ∞ F (univ ×ˢ N)) {K : Set X} (hK : IsCompact K)
    (hKN : K ⊆ N) {J : Set ℝ} (hJ : IsCompact J) (hinj : ∀ t ∈ J, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ J, ∀ x ∈ K, Injective (mfderiv I' 𝓘(ℝ, E) (fun x => F (t, x)) x))
    {K₁ : Set X} (hK₁ : IsCompact K₁) (hK₁K : K₁ ⊆ K)
    (hstat : ∀ x ∈ K, x ∉ K₁ → ∀ t s, F (t, x) = F (s, x))
    {O : Set M} (hO : IsOpen O) (hFO : ∀ t ∈ J, ∀ x ∈ K₁, F (t, x) ∈ O) :
    ∃ S : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) q,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E)).tangent ∞
        (fun q ↦ (⟨q, S q⟩ : TangentBundle (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) ∧
      (∀ q, (S q).1 = (1 : ℝ)) ∧ (∀ q : ℝ × M, q.2 ∉ O → (S q).2 = (0 : E)) ∧
      ∀ t ∈ J, ∀ x ∈ K, (S (t, F (t, x))).2 = mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => F (s, x)) t (1 : ℝ) := by
  classical
  set C : Set (ℝ × X) := J ×ˢ K
  have hC : IsCompact C := hJ.prod hK
  set G : ℝ × X → ℝ × M := fun p => (p.1, F p)
  have hCN : C ⊆ univ ×ˢ N := prod_mono (subset_univ _) hKN
  have hGc : ContinuousOn G (univ ×ˢ N) := continuousOn_fst.prodMk hF.continuousOn
  have himg : ∀ C' ⊆ C, IsCompact C' → IsClosed (G '' C') := fun C' h hC' =>
    (hC'.image_of_continuousOn (hGc.mono (h.trans hCN))).isClosed
  let W : ℝ × X → E := fun p => mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => F (s, p.2)) p.1 (1 : ℝ)
  let t : ∀ q : ℝ × M, Set (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) q) := fun q =>
    {v | v.1 = (1 : ℝ) ∧ (q.2 ∉ O → v.2 = (0 : E)) ∧ ∀ p ∈ C, G p = q → v.2 = W p}
  have hconv : ∀ q, Convex ℝ (t q) := fun q v hv w hw a b _ _ hab => by
    refine ⟨?_, fun h => ?_, fun p hp e => ?_⟩
    · show a • v.1 + b • w.1 = _
      rw [hv.1, hw.1]
      exact (Convex.combo_self hab (1 : ℝ) :)
    · show a • v.2 + b • w.2 = _
      rw [hv.2.1 h, hw.2.1 h]
      exact (Convex.combo_self hab (0 : E) :)
    · show a • v.2 + b • w.2 = _
      rw [hv.2.2 p hp e, hw.2.2 p hp e]
      exact (Convex.combo_self hab (W p) :)
  obtain ⟨S, hS⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓘(ℝ).prod 𝓘(ℝ, E))
    (n := (⊤ : ℕ∞)) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) : ℝ × M → Type _) t hconv fun q₀ => by
    by_cases hq₀ : q₀ ∈ G '' (J ×ˢ K₁)
    swap
    · set U : Set (ℝ × M) := (G '' (J ×ˢ K₁))ᶜ ∩ Prod.snd ⁻¹' (chartAt E q₀.2).source
      have hU : IsOpen U := (himg (J ×ˢ K₁) (prod_mono Subset.rfl hK₁K)
        (hJ.prod hK₁)).isOpen_compl.inter
        ((chartAt E q₀.2).open_source.preimage continuous_snd)
      obtain ⟨Y, hY, hYe⟩ := exists_local_field_chart (x := q₀.2) (U := U)
        (b := fun _ => (0 : E)) (fun q hq => hq.2) contMDiffOn_const
      refine ⟨U, hU.mem_nhds ⟨hq₀, mem_chart_source E q₀.2⟩, Y, hY, fun q hq =>
        ⟨(hYe q hq).1, fun _ => (hYe q hq).2.2 rfl, fun p hp e => ?_⟩⟩
      have hp₁ : p.2 ∉ K₁ := fun h => hq.1 ⟨p, ⟨hp.1, h⟩, e⟩
      rw [(hYe q hq).2.2 rfl]
      show (0 : E) = mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => F (s, p.2)) p.1 (1 : ℝ)
      rw [show (fun s => F (s, p.2)) = fun _ => F p from
        funext fun s => hstat p.2 hp.2 hp₁ s p.1, mfderiv_const]
      rfl
    obtain ⟨⟨s, x₀⟩, ⟨hs : s ∈ J, hx₁ : x₀ ∈ K₁⟩, rfl⟩ := hq₀
    have hx₀ : x₀ ∈ K := hK₁K hx₁
    set y₀ := F (s, x₀)
    set φ := extChartAt 𝓘(ℝ, E) y₀ with hφdef
    set ψ := extChartAt I' x₀ with hψdef
    set T : Set E' := ψ.target ∩ ψ.symm ⁻¹' N
    have hT : IsOpen T := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) hN
    have hin : ContMDiffOn 𝓘(ℝ, ℝ × E') (𝓘(ℝ).prod I') ∞
        (fun z : ℝ × E' => (z.1, ψ.symm z.2)) (univ ×ˢ T) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm x₀).comp
        contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2.1)
    have hFin : ContMDiffOn 𝓘(ℝ, ℝ × E') 𝓘(ℝ, E) ∞ (fun z : ℝ × E' => F (z.1, ψ.symm z.2))
        (univ ×ˢ T) :=
      hF.comp hin fun z hz => ⟨trivial, hz.2.2⟩
    set Z : Set (ℝ × E') := (univ ×ˢ T) ∩ (fun z => F (z.1, ψ.symm z.2)) ⁻¹' φ.source
    have hZ : IsOpen Z :=
      hFin.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hT) (isOpen_extChartAt_source y₀)
    set g : ℝ × E' → ℝ × E := fun z => (z.1, φ (F (z.1, ψ.symm z.2)))
    have hg : ContDiffOn ℝ ∞ g Z := contDiffOn_fst.prodMk
      (((contMDiffOn_extChartAt (n := ∞) (I := 𝓘(ℝ, E)) (x := y₀)).comp
        (hFin.mono inter_subset_left) fun z hz => by simpa [φ] using hz.2).contDiffOn)
    have hψx : ψ.symm (ψ x₀) = x₀ := ψ.left_inv (mem_extChartAt_source x₀)
    have hz₀ : (s, ψ x₀) ∈ Z := ⟨⟨trivial, mem_extChartAt_target x₀, by
        rw [mem_preimage, hψx]; exact hKN hx₀⟩, by
        show F (s, ψ.symm (ψ x₀)) ∈ φ.source
        rw [hψx]; exact mem_extChartAt_source y₀⟩
    have hinjd : Injective (fderiv ℝ g (s, ψ x₀)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hd := ((hg.contDiffAt (hZ.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt
      have h1 : fderiv ℝ g (s, ψ x₀) v = 0 := hv
      have hv1 : v.1 = 0 := by
        have := (hd.fst.unique
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, ψ x₀) : ℝ × E')))).symm
        have h2 := DFunLike.congr_fun this v
        simp [h1] at h2
        exact h2
      have hslice : HasFDerivAt (fun u : E' => φ (F (s, ψ.symm u)))
          ((ContinuousLinearMap.snd ℝ ℝ E).comp
            ((fderiv ℝ g (s, ψ x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E'))) (ψ x₀) :=
        (hd.comp (ψ x₀) (hasFDerivAt_prodMk_right s (ψ x₀))).snd
      have hmd : MDifferentiableAt I' 𝓘(ℝ, E) (fun x => F (s, x)) x₀ :=
        ((hF.contMDiffAt ((isOpen_univ.prod hN).mem_nhds ⟨trivial, hKN hx₀⟩)).comp x₀
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      have he : mfderiv I' 𝓘(ℝ, E) (fun x => F (s, x)) x₀ =
          (ContinuousLinearMap.snd ℝ ℝ E).comp
            ((fderiv ℝ g (s, ψ x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E')) := by
        rw [hmd.mfderiv, I'.range_eq_univ, fderivWithin_univ]
        exact hslice.fderiv
      have h3 : mfderiv I' 𝓘(ℝ, E) (fun x => F (s, x)) x₀ v.2 = (0 : E) := by
        rw [he]
        show (fderiv ℝ g (s, ψ x₀) (0, v.2)).2 = 0
        rw [← hv1, h1]; rfl
      exact Prod.ext hv1 ((injective_iff_map_eq_zero _).1 (himm s hs x₀ hx₀) v.2 h3)
    obtain ⟨Or, r, hOr, hgO, hr, hrZ, hrev⟩ := exists_leftInverse_near hZ hg hz₀ hinjd
    obtain ⟨Z', hZ'sub, hZ', hz₀'⟩ := eventually_nhds_iff.1 (hrev.and (hZ.eventually_mem hz₀))
    set N' : Set (ℝ × X) :=
      (univ ×ˢ ψ.source) ∩ (fun p => (p.1, ψ p.2)) ⁻¹' Z'
    have hN' : IsOpen N' := (continuousOn_fst.prodMk ((continuousOn_extChartAt x₀).comp
      continuousOn_snd fun p hp => hp.2)).isOpen_inter_preimage
        (isOpen_univ.prod (isOpen_extChartAt_source x₀)) hZ'
    have hbad : (s, y₀) ∉ G '' (C \ N') := by
      rintro ⟨⟨t', x'⟩, ⟨⟨ht', hx'⟩, hn⟩, e⟩
      obtain rfl : t' = s := congrArg Prod.fst e
      obtain rfl : x' = x₀ := hinj t' ht' hx' hx₀ (congrArg Prod.snd e)
      exact hn ⟨⟨trivial, mem_extChartAt_source x'⟩, hz₀'⟩
    set V : Set (ℝ × M) := univ ×ˢ (chartAt E y₀).source
    have hφV : ∀ q ∈ V, q.2 ∈ φ.source := fun q hq => by simpa [φ] using hq.2
    have hcoordc : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
        (fun q : ℝ × M => (q.1, φ q.2)) V :=
      contMDiffOn_fst.prodMk_space ((contMDiffOn_extChartAt (n := ∞) (I := 𝓘(ℝ, E)) (x := y₀)).comp
        contMDiffOn_snd fun q hq => hq.2)
    set U : Set (ℝ × M) := (V ∩ (fun q => (q.1, φ q.2)) ⁻¹' Or) ∩
      (Prod.snd ⁻¹' O ∩ (G '' (C \ N'))ᶜ)
    have hU : IsOpen U := (hcoordc.continuousOn.isOpen_inter_preimage
      (isOpen_univ.prod (chartAt E y₀).open_source) hOr).inter
        ((hO.preimage continuous_snd).inter
          (himg _ sdiff_subset (hC.diff hN')).isOpen_compl)
    have hqU : (s, y₀) ∈ U := by
      refine ⟨⟨⟨trivial, mem_chart_source E y₀⟩, ?_⟩, hFO s hs x₀ hx₁, hbad⟩
      have := hgO
      rwa [show g (s, ψ x₀) = (s, φ y₀) by simp only [g]; rw [hψx]] at this
    let b : ℝ × M → E := fun q => (fderiv ℝ g (r (q.1, φ q.2)) (1, 0)).2
    have hb : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ b U := by
      have h1 : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ g z (1, 0)).2) Z :=
        ((hg.fderiv_of_isOpen hZ (by simp)).clm_apply contDiffOn_const).snd
      exact ((h1.comp hr hrZ).contMDiffOn).comp (hcoordc.mono fun q hq => hq.1.1) fun q hq => hq.1.2
    obtain ⟨Y, hY, hYe⟩ := exists_local_field_chart (x := y₀) (fun q hq => hq.1.1.2) hb
    refine ⟨U, hU.mem_nhds hqU, Y, hY, fun q hq =>
      ⟨(hYe q hq).1, fun h => absurd hq.2.1 h, ?_⟩⟩
    rintro ⟨t', x'⟩ hp rfl
    have hpN : (t', x') ∈ N' := by
      by_contra hn
      exact hq.2.2 ⟨_, ⟨hp, hn⟩, rfl⟩
    obtain ⟨⟨hzO, hzr⟩, hzZ⟩ := hZ'sub _ hpN.2
    have hψx' : ψ.symm (ψ x') = x' := ψ.left_inv hpN.1.2
    have hgz : g (t', ψ x') = (t', φ (F (t', x'))) := by simp only [g]; rw [hψx']
    have hb' : b (G (t', x')) = (fderiv ℝ g (t', ψ x') (1, 0)).2 := by
      show (fderiv ℝ g (r (t', φ (F (t', x')))) (1, 0)).2 = _
      rw [← hgz, hzr]
    have hmem : F (t', x') ∈ φ.source := hφV _ hq.1.1
    have hder : HasDerivAt (fun u => φ (F (u, x'))) (fderiv ℝ g (t', ψ x') (1, 0)).2 t' := by
      have hl : HasDerivAt (fun u : ℝ => (u, ψ x')) ((1 : ℝ), (0 : E')) t' :=
        (hasDerivAt_id t').prodMk (hasDerivAt_const t' (ψ x'))
      have hd := (((hg.contDiffAt (hZ.mem_nhds hzZ)).differentiableAt (by simp)).hasFDerivAt
        ).comp_hasDerivAt t' hl
      have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E)).comp_hasDerivAt t' hd
      simpa [Function.comp_def, g, hψx'] using this
    have hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun u => F (u, x')) t' :=
      ((hF.contMDiffAt ((isOpen_univ.prod hN).mem_nhds ⟨trivial, hKN hp.2⟩)).comp t'
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (F (t', x')) :=
      (contMDiffAt_extChartAt' (n := ∞) (hq.1.1.2 : F (t', x') ∈ (chartAt E y₀).source)
        ).mdifferentiableAt (by simp)
    have hW : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (F (t', x')) (W (t', x')) =
        b (G (t', x')) := by
      have := DFunLike.congr_fun (hasMFDerivAt_unique hder.hasFDerivAt.hasMFDerivAt
        (hφd.hasMFDerivAt.comp t' hγ.hasMFDerivAt)) (1 : ℝ)
      rw [hb']
      exact (this.symm.trans (one_smul _ _) :)
    exact (isInvertible_mfderiv_extChartAt hmem).bijective.1 ((hYe _ hq).2.1.trans hW.symm)
  exact ⟨S, S.contMDiff, fun q => (hS q).1, fun q => (hS q).2.1,
    fun t ht x hx => (hS (t, F (t, x))).2.2 (t, x) ⟨ht, hx⟩ rfl⟩

/-- A smooth family of embeddings of a compact set, moving inside a compact set's interior, moves
by a smooth field on the product of the time with the manifold: its time component is one, and
outside the given interior its space component vanishes. -/
theorem exists_velocity_section {F : ℝ × X → M} {N : Set X} (hN : IsOpen N)
    (hF : ContMDiffOn (𝓘(ℝ).prod I') 𝓘(ℝ, E) ∞ F (univ ×ˢ N)) {K : Set X} (hK : IsCompact K)
    (hKN : K ⊆ N) {J : Set ℝ} (hJ : IsCompact J) (hinj : ∀ t ∈ J, InjOn (fun x => F (t, x)) K)
    (himm : ∀ t ∈ J, ∀ x ∈ K, Injective (mfderiv I' 𝓘(ℝ, E) (fun x => F (t, x)) x))
    {O : Set M} (hO : IsOpen O) (hFO : ∀ t ∈ J, ∀ x ∈ K, F (t, x) ∈ O) :
    ∃ S : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) q,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E)).tangent ∞
        (fun q ↦ (⟨q, S q⟩ : TangentBundle (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) ∧
      (∀ q, (S q).1 = (1 : ℝ)) ∧ (∀ q : ℝ × M, q.2 ∉ O → (S q).2 = (0 : E)) ∧
      ∀ t ∈ J, ∀ x ∈ K, (S (t, F (t, x))).2 = mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => F (s, x)) t (1 : ℝ) :=
  exists_velocity_section_of_stationary hN hF hK hKN hJ hinj himm hK Subset.rfl
    (fun _ hx hx' => absurd hx hx') hO hFO

end HandleCalculus.Isotopy
