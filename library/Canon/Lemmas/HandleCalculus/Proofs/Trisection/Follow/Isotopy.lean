/-
A smooth family of regular wall triples is followed by an isotopy.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Track
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Flow
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Tangent
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Walls
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy

/-!
# Isotopy following a family of wall triples

A smooth family of regular wall triples on a compact four-manifold is followed by an isotopy which
carries each piece of the first triple to the piece of each later one.  The field of the isotopy is
tangent to the three moving faces, and near the surface to the three whole levels; such fields
exist locally and are glued by a partition of unity.

## Main results

* `HandleCalculus.Trisect.WallTriple.IsSmoothFamily.exists_tangent_section`: the field;
* `HandleCalculus.Trisect.WallTriple.IsSmoothFamily.exists_isotopy`: the isotopy;
* `HandleCalculus.Trisect.WallTriple.IsSmoothFamily.exists_isIsotopicToIdIn`: its end.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

section Chart

variable {f : ℝ × M → ℝ} (hf : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ f)
include hf

/-- A smooth function of time and point is smooth in the coordinates of a chart. -/
theorem contDiffOn_chart (x : M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 4) => f (z.1, (extChartAt (𝓡 4) x).symm z.2))
      (univ ×ˢ (extChartAt (𝓡 4) x).target) :=
  (hf.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
    ((contMDiffOn_extChartAt_symm x).comp contDiff_snd.contMDiff.contMDiffOn
      fun _ hz => hz.2))).contDiffOn

/-- The differential along a field with time component one in the coordinates of a chart. -/
theorem mfderiv_eq_fderiv_time {x : M} {q : ℝ × M}
    (hq : q.2 ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) x).source)
    {Y : TangentSpace (𝓘(ℝ).prod (𝓡 4)) q} (hY : Y.1 = (1 : ℝ)) {β : EuclideanSpace ℝ (Fin 4)}
    (hβ : mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) x) q.2 Y.2 = β) :
    mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) f q Y =
      fderiv ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin 4) => f (z.1, (extChartAt (𝓡 4) x).symm z.2))
        (q.1, extChartAt (𝓡 4) x q.2) (1, β) := by
  set φ := extChartAt (𝓡 4) x
  set fc : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ := fun z => f (z.1, φ.symm z.2)
  have hsrc : q.2 ∈ φ.source := by rw [extChartAt_source]; exact hq
  have hφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ q.2 :=
    (contMDiffAt_extChartAt' (n := ∞) hq).mdifferentiableAt (by simp)
  have hΞ := HasMFDerivAt.prodMk (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓡 4) q)
    (hφ.hasMFDerivAt.comp q (hasMFDerivAt_snd q))
  have hfc : HasFDerivAt fc (fderiv ℝ fc (q.1, φ q.2)) (q.1, φ q.2) :=
    (((contDiffOn_chart hf x).contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target x)).mem_nhds
      ⟨trivial, φ.map_source hsrc⟩)).differentiableAt (by simp)).hasFDerivAt
  have he : (fun p : ℝ × M => fc (p.1, φ p.2)) =ᶠ[𝓝 q] f := by
    filter_upwards [(((chartAt (EuclideanSpace ℝ (Fin 4)) x).open_source).preimage
      continuous_snd).mem_nhds
      (show q ∈ Prod.snd ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 4)) x).source from hq)] with p hp
    simp only [fc, φ.left_inv (show p.2 ∈ φ.source by rw [extChartAt_source]; exact hp)]
  have hfc' := hfc.hasMFDerivAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hfc'
  have hc := (hfc'.comp q hΞ).congr_of_eventuallyEq he.symm
  rw [hc.mfderiv]
  show fderiv ℝ fc (q.1, φ q.2) (Y.1, mfderiv (𝓡 4) (𝓡 4) φ q.2 Y.2) = _
  rw [hY, hβ]

/-- The differential at a fixed time in the coordinates of the chart at the point. -/
theorem differential_eq_fderiv_comp_inr (u : ℝ) (x : M) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => f (u, y)) x =
      (fderiv ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin 4) => f (z.1, (extChartAt (𝓡 4) x).symm z.2))
        (u, extChartAt (𝓡 4) x x)).comp (ContinuousLinearMap.inr ℝ ℝ _) := by
  set φ := extChartAt (𝓡 4) x
  have hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y => f (u, y)) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have h := (((contDiffOn_chart hf x).contDiffAt ((isOpen_univ.prod
    (isOpen_extChartAt_target x)).mem_nhds ⟨trivial, φ.map_source (mem_extChartAt_source x)⟩)
    ).differentiableAt (by simp)).hasFDerivAt (x := (u, φ x))
  rw [← (h.comp (φ x) (hasFDerivAt_prodMk_right u (φ x))).fderiv, differential,
    ((hu x).mdifferentiableAt (by simp)).mfderiv, (𝓡 4).range_eq_univ, fderivWithin_univ]
  rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- A regular point at a fixed time is regular in time and point together. -/
theorem mfderiv_ne_zero_of_differential {u : ℝ} {x : M}
    (h : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => f (u, y)) x ≠ 0) :
    mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) f (u, x) ≠ 0 := fun e => h <| by
  refine (mfderiv_comp (g := f) (f := fun y : M => (u, y)) x ((hf _).mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).trans ?_
  rw [e]
  exact ContinuousLinearMap.zero_comp _

end Chart

namespace WallTriple

/-- The first and the third wall of a regular triple are transverse on the surface. -/
theorem IsRegular.indep_left_top {W : WallTriple M} (h : W.IsRegular) {x : M} (ha : W.left x = 0)
    (hb : W.right x = 0) : LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x] := by
  obtain ⟨w, v, hw, -, hv, hBv⟩ :=
    exists_dual_of_linearIndependent_pair (h.indep_left_right x ha hb)
  have hC := differential_add_eq_zero_of_eq_neg h.contMDiff_left h.contMDiff_right h.contMDiff_top
    (h.top_eq_near x ha hb) ha (hw.symm ▸ one_ne_zero) hv
  rw [LinearIndependent.pair_iff]
  intro s t e
  have ev := DFunLike.congr_fun e v
  have ew := DFunLike.congr_fun e w
  simp [hv, hw] at ev ew
  have ht : t = 0 := ev.resolve_right (by linarith)
  exact ⟨by simpa [ht] using ew, ht⟩

/-- Three functions of time and point which are smooth in both together. -/
structure IsSmoothFamily (W : ℝ → WallTriple M) : Prop where
  /-- The first wall is smooth in time and point. -/
  left : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => (W q.1).left q.2
  /-- The second wall is smooth in time and point. -/
  right : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => (W q.1).right q.2
  /-- The third wall is smooth in time and point. -/
  top : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => (W q.1).top q.2

namespace IsSmoothFamily

variable {W : ℝ → WallTriple M} (hW : IsSmoothFamily W) (hreg : ∀ u, (W u).IsRegular)
include hW

omit [IsManifold (𝓡 4) ∞ M] in
/-- The family run in a smooth reparametrisation of the time. -/
theorem comp {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) : IsSmoothFamily fun u => W (τ u) :=
  have h : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)) ∞ fun q : ℝ × M => (τ q.1, q.2) :=
    (hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  ⟨hW.left.comp h, hW.right.comp h, hW.top.comp h⟩

include hreg

/-- Near each point of the surface some field with time component one is tangent to all three
levels. -/
theorem exists_local_tangent {q₀ : ℝ × M} (hq₀ : q₀.2 ∈ (W q₀.1).surface) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ q₀ ∈ V ∧
      ∃ Y : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 4)) q,
        ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)).tangent ∞
          (fun q ↦ (⟨q, Y q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 4)) (ℝ × M))) V ∧
        ∀ q ∈ V, (Y q).1 = (1 : ℝ) ∧
          ((W q.1).left q.2 = 0 → mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ)
            (fun p : ℝ × M => (W p.1).left p.2) q (Y q) = (0 : ℝ)) ∧
          ((W q.1).right q.2 = 0 → mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ)
            (fun p : ℝ × M => (W p.1).right p.2) q (Y q) = (0 : ℝ)) ∧
          ((W q.1).top q.2 = 0 → mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ)
            (fun p : ℝ × M => (W p.1).top p.2) q (Y q) = (0 : ℝ)) := by
  obtain ⟨u, x⟩ := q₀
  obtain ⟨ha, hb⟩ := hq₀
  set φ := extChartAt (𝓡 4) x
  have hxs : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  have hab := (hreg u).indep_left_right x ha hb
  have hbc := (hreg u).indep_right_top x ha hb
  have hac := (hreg u).indep_left_top ha hb
  rw [show (W u).left = fun y => (fun q : ℝ × M => (W q.1).left q.2) (u, y) from rfl,
    show (W u).right = fun y => (fun q : ℝ × M => (W q.1).right q.2) (u, y) from rfl,
    differential_eq_fderiv_comp_inr hW.left, differential_eq_fderiv_comp_inr hW.right] at hab
  rw [show (W u).right = fun y => (fun q : ℝ × M => (W q.1).right q.2) (u, y) from rfl,
    show (W u).top = fun y => (fun q : ℝ × M => (W q.1).top q.2) (u, y) from rfl,
    differential_eq_fderiv_comp_inr hW.right, differential_eq_fderiv_comp_inr hW.top] at hbc
  rw [show (W u).left = fun y => (fun q : ℝ × M => (W q.1).left q.2) (u, y) from rfl,
    show (W u).top = fun y => (fun q : ℝ × M => (W q.1).top q.2) (u, y) from rfl,
    differential_eq_fderiv_comp_inr hW.left, differential_eq_fderiv_comp_inr hW.top] at hac
  obtain ⟨T, β, hT, hz₀, hTt, hβ, hβe⟩ := exists_tangent_walls
    (isOpen_univ.prod (isOpen_extChartAt_target x)) (z₀ := (u, φ x))
    ⟨trivial, φ.map_source (mem_extChartAt_source x)⟩ (contDiffOn_chart hW.left x)
    (contDiffOn_chart hW.right x) (contDiffOn_chart hW.top x)
    (show (W u).left (φ.symm (φ x)) = 0 from hxs.symm ▸ ha)
    (show (W u).right (φ.symm (φ x)) = 0 from hxs.symm ▸ hb) hab hbc hac
    (fun z _ h₁ h₂ => ((hreg z.1).top_eq_zero_iff h₁).2 h₂)
  have hcoord : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
      (fun q : ℝ × M => (q.1, φ q.2)) (univ ×ˢ (chartAt (EuclideanSpace ℝ (Fin 4)) x).source) :=
    contMDiffOn_fst.prodMk_space ((contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := x)).comp
      contMDiffOn_snd
      fun q hq => hq.2)
  set V : Set (ℝ × M) :=
    (univ ×ˢ (chartAt (EuclideanSpace ℝ (Fin 4)) x).source) ∩ (fun q => (q.1, φ q.2)) ⁻¹' T
  have hV : IsOpen V := hcoord.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod (chartAt (EuclideanSpace ℝ (Fin 4)) x).open_source) hT
  obtain ⟨Y, hY, hYe⟩ := Isotopy.exists_local_field_chart (x := x) (U := V) (fun q hq => hq.1.2)
    (hβ.contMDiffOn.comp (hcoord.mono inter_subset_left) fun q hq => hq.2)
  refine ⟨V, hV, ⟨⟨trivial, mem_chart_source (EuclideanSpace ℝ (Fin 4)) x⟩, hz₀⟩, Y, hY,
    fun q hq => ?_⟩
  obtain ⟨h1, h2, -⟩ := hYe q hq
  obtain ⟨ea, eb, ec⟩ := hβe _ hq.2
  have hs : φ.symm (φ q.2) = q.2 := φ.left_inv (by rw [extChartAt_source]; exact hq.1.2)
  refine ⟨h1, fun _ => ?_, fun h => ?_, fun h => ?_⟩
  · rw [mfderiv_eq_fderiv_time hW.left hq.1.2 h1 h2]; exact ea
  · rw [mfderiv_eq_fderiv_time hW.right hq.1.2 h1 h2]
    exact eb (show (W q.1).right (φ.symm (φ q.2)) = 0 from hs.symm ▸ h)
  · rw [mfderiv_eq_fderiv_time hW.top hq.1.2 h1 h2]
    exact ec (show (W q.1).top (φ.symm (φ q.2)) = 0 from hs.symm ▸ h)

omit hW hreg in
/-- Near a point where a moving level is regular some field with time component one is tangent to
it. -/
theorem exists_local_tangent_one {f : ℝ × M → ℝ}
    (hf : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ f) {q₀ : ℝ × M}
    (hd : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => f (q₀.1, y)) q₀.2 ≠ 0) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ q₀ ∈ V ∧
      ∃ Y : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 4)) q,
        ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)).tangent ∞
          (fun q ↦ (⟨q, Y q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 4)) (ℝ × M))) V ∧
        ∀ q ∈ V, (Y q).1 = (1 : ℝ) ∧
          mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) f q (Y q) = (0 : ℝ) := by
  obtain ⟨u, x⟩ := q₀
  set φ := extChartAt (𝓡 4) x
  rw [differential_eq_fderiv_comp_inr hf] at hd
  obtain ⟨T, β, hT, hz₀, -, hβ, hβe⟩ := exists_tangent_wall
    (isOpen_univ.prod (isOpen_extChartAt_target x))
    (show (u, φ x) ∈ univ ×ˢ φ.target from ⟨trivial, φ.map_source (mem_extChartAt_source x)⟩)
    (contDiffOn_chart hf x) hd
  have hcoord : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
      (fun q : ℝ × M => (q.1, φ q.2)) (univ ×ˢ (chartAt (EuclideanSpace ℝ (Fin 4)) x).source) :=
    contMDiffOn_fst.prodMk_space ((contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := x)).comp
      contMDiffOn_snd
      fun q hq => hq.2)
  set V : Set (ℝ × M) :=
    (univ ×ˢ (chartAt (EuclideanSpace ℝ (Fin 4)) x).source) ∩ (fun q => (q.1, φ q.2)) ⁻¹' T
  have hV : IsOpen V := hcoord.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod (chartAt (EuclideanSpace ℝ (Fin 4)) x).open_source) hT
  obtain ⟨Y, hY, hYe⟩ := Isotopy.exists_local_field_chart (x := x) (U := V) (fun q hq => hq.1.2)
    (hβ.contMDiffOn.comp (hcoord.mono inter_subset_left) fun q hq => hq.2)
  refine ⟨V, hV, ⟨⟨trivial, mem_chart_source (EuclideanSpace ℝ (Fin 4)) x⟩, hz₀⟩, Y, hY,
    fun q hq => ⟨(hYe q hq).1, ?_⟩⟩
  rw [mfderiv_eq_fderiv_time hf hq.1.2 (hYe q hq).1 (hYe q hq).2.1]
  exact hβe _ hq.2

variable [T2Space M] [CompactSpace M]

/-- A field with time component one tangent to the three moving faces, and near the surface to the
three whole levels. -/
theorem exists_tangent_section :
    ∃ (S : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 4)) q) (U : Set (ℝ × M)), IsOpen U ∧
      (∀ q : ℝ × M, q.2 ∈ (W q.1).surface → q ∈ U) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)).tangent ∞
        (fun q ↦ (⟨q, S q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 4)) (ℝ × M))) ∧
      (∀ q, (S q).1 = (1 : ℝ)) ∧
      (∀ q : ℝ × M, (W q.1).left q.2 = 0 → ((W q.1).right q.2 ≤ 0 ∨ q ∈ U) →
        mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) (fun p : ℝ × M => (W p.1).left p.2) q (S q) = (0 : ℝ)) ∧
      (∀ q : ℝ × M, (W q.1).right q.2 = 0 → ((W q.1).left q.2 ≤ 0 ∨ q ∈ U) →
        mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) (fun p : ℝ × M => (W p.1).right p.2) q (S q) = (0 : ℝ)) ∧
      ∀ q : ℝ × M, (W q.1).top q.2 = 0 → (0 ≤ (W q.1).left q.2 ∨ q ∈ U) →
        mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) (fun p : ℝ × M => (W p.1).top p.2) q (S q) = (0 : ℝ) := by
  set A : ℝ × M → ℝ := fun p => (W p.1).left p.2
  set B : ℝ × M → ℝ := fun p => (W p.1).right p.2
  set C : ℝ × M → ℝ := fun p => (W p.1).top p.2
  have hA : Continuous A := hW.left.continuous
  have hB : Continuous B := hW.right.continuous
  have hC : Continuous C := hW.top.continuous
  let Ω : Set (ℝ × M) := {q₀ | ∃ V : Set (ℝ × M), IsOpen V ∧ q₀ ∈ V ∧
      ∃ Y : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 4)) q,
        ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)).tangent ∞
          (fun q ↦ (⟨q, Y q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 4)) (ℝ × M))) V ∧
        ∀ q ∈ V, (Y q).1 = (1 : ℝ) ∧
          (A q = 0 → mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) A q (Y q) = (0 : ℝ)) ∧
          (B q = 0 → mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) B q (Y q) = (0 : ℝ)) ∧
          (C q = 0 → mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) C q (Y q) = (0 : ℝ))}
  have hΩ : IsOpen Ω := isOpen_iff_mem_nhds.2 fun q ⟨V, hV, hqV, h⟩ =>
    mem_of_superset (hV.mem_nhds hqV) fun p hp => ⟨V, hV, hp, h⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) M
  have hSc : IsClosed {q : ℝ × M | A q = 0 ∧ B q = 0} :=
    (isClosed_eq hA continuous_const).inter (isClosed_eq hB continuous_const)
  obtain ⟨U, hU, hSU, hUΩ⟩ := normal_exists_closure_subset hSc hΩ
    fun q hq => hW.exists_local_tangent hreg hq
  let t : ∀ q : ℝ × M, Set (TangentSpace (𝓘(ℝ).prod (𝓡 4)) q) := fun q =>
    {v | v.1 = (1 : ℝ) ∧
      (A q = 0 → (B q ≤ 0 ∨ q ∈ U) → mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) A q v = (0 : ℝ)) ∧
      (B q = 0 → (A q ≤ 0 ∨ q ∈ U) → mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) B q v = (0 : ℝ)) ∧
      (C q = 0 → (0 ≤ A q ∨ q ∈ U) → mfderiv (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) C q v = (0 : ℝ))}
  have hconv : ∀ q, Convex ℝ (t q) := fun q v hv w hw r s _ _ hrs => by
    refine ⟨?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
    · show r • v.1 + s • w.1 = _
      rw [hv.1, hw.1]
      exact (Convex.combo_self hrs (1 : ℝ) :)
    · rw [map_add, map_smul, map_smul, hv.2.1 h₁ h₂, hw.2.1 h₁ h₂]
      exact Convex.combo_self hrs (0 : ℝ)
    · rw [map_add, map_smul, map_smul, hv.2.2.1 h₁ h₂, hw.2.2.1 h₁ h₂]
      exact Convex.combo_self hrs (0 : ℝ)
    · rw [map_add, map_smul, map_smul, hv.2.2.2 h₁ h₂, hw.2.2.2 h₁ h₂]
      exact Convex.combo_self hrs (0 : ℝ)
  obtain ⟨S, hS⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓘(ℝ).prod (𝓡 4))
    (n := (⊤ : ℕ∞)) (TangentSpace (𝓘(ℝ).prod (𝓡 4)) : ℝ × M → Type _) t hconv fun q₀ => by
    by_cases hq₀ : q₀ ∈ closure U
    · obtain ⟨V, hV, hqV, Y, hY, hYe⟩ := hUΩ hq₀
      exact ⟨V, hV.mem_nhds hqV, Y, hY, fun q hq => ⟨(hYe q hq).1, fun h _ => (hYe q hq).2.1 h,
        fun h _ => (hYe q hq).2.2.1 h, fun h _ => (hYe q hq).2.2.2 h⟩⟩
    have hnS : ¬ (A q₀ = 0 ∧ B q₀ = 0) := fun h => hq₀ (subset_closure (hSU h))
    have hR := hreg q₀.1
    -- away from the surface a face is met by no other one
    set FA : Set (ℝ × M) := {q | A q = 0 ∧ B q ≤ 0}
    set FB : Set (ℝ × M) := {q | B q = 0 ∧ A q ≤ 0}
    set FC : Set (ℝ × M) := {q | C q = 0 ∧ 0 ≤ A q}
    have hFA : IsClosed FA :=
      (isClosed_eq hA continuous_const).inter (isClosed_le hB continuous_const)
    have hFB : IsClosed FB :=
      (isClosed_eq hB continuous_const).inter (isClosed_le hA continuous_const)
    have hFC : IsClosed FC :=
      (isClosed_eq hC continuous_const).inter (isClosed_le continuous_const hA)
    have hout : (closure U)ᶜ ∈ 𝓝 q₀ := isClosed_closure.isOpen_compl.mem_nhds hq₀
    by_cases ha : q₀ ∈ FA
    · have hb : q₀ ∉ FB := fun h => hnS ⟨ha.1, h.1⟩
      have hc : q₀ ∉ FC := fun h => hnS ⟨ha.1, (hR.top_eq_zero_iff ha.1).1 h.1⟩
      obtain ⟨V, hV, hqV, Y, hY, hYe⟩ := exists_local_tangent_one hW.left
        (hR.left_ne_zero q₀.2 ha.1 ha.2)
      exact ⟨V ∩ ((closure U)ᶜ ∩ (FBᶜ ∩ FCᶜ)), inter_mem (hV.mem_nhds hqV) (inter_mem hout
        ((hFB.isOpen_compl.inter hFC.isOpen_compl).mem_nhds ⟨hb, hc⟩)), Y,
        hY.mono inter_subset_left, fun q hq => ⟨(hYe q hq.1).1, fun _ _ => (hYe q hq.1).2,
          fun h h' => (hq.2.2.1 ⟨h, h'.resolve_right fun h'' => hq.2.1 (subset_closure h'')⟩).elim,
          fun h h' => (hq.2.2.2 ⟨h, h'.resolve_right fun h'' => hq.2.1 (subset_closure h'')⟩).elim⟩⟩
    by_cases hb : q₀ ∈ FB
    · have hc : q₀ ∉ FC := fun h => hnS ⟨le_antisymm hb.2 h.2, hb.1⟩
      obtain ⟨V, hV, hqV, Y, hY, hYe⟩ := exists_local_tangent_one hW.right
        (hR.right_ne_zero q₀.2 hb.1 hb.2)
      exact ⟨V ∩ ((closure U)ᶜ ∩ (FAᶜ ∩ FCᶜ)), inter_mem (hV.mem_nhds hqV) (inter_mem hout
        ((hFA.isOpen_compl.inter hFC.isOpen_compl).mem_nhds ⟨ha, hc⟩)), Y,
        hY.mono inter_subset_left, fun q hq => ⟨(hYe q hq.1).1,
          fun h h' => (hq.2.2.1 ⟨h, h'.resolve_right fun h'' => hq.2.1 (subset_closure h'')⟩).elim,
          fun _ _ => (hYe q hq.1).2,
          fun h h' => (hq.2.2.2 ⟨h, h'.resolve_right fun h'' => hq.2.1 (subset_closure h'')⟩).elim⟩⟩
    by_cases hc : q₀ ∈ FC
    · obtain ⟨V, hV, hqV, Y, hY, hYe⟩ := exists_local_tangent_one hW.top
        (hR.top_ne_zero q₀.2 hc.1 hc.2)
      exact ⟨V ∩ ((closure U)ᶜ ∩ (FAᶜ ∩ FBᶜ)), inter_mem (hV.mem_nhds hqV) (inter_mem hout
        ((hFA.isOpen_compl.inter hFB.isOpen_compl).mem_nhds ⟨ha, hb⟩)), Y,
        hY.mono inter_subset_left, fun q hq => ⟨(hYe q hq.1).1,
          fun h h' => (hq.2.2.1 ⟨h, h'.resolve_right fun h'' => hq.2.1 (subset_closure h'')⟩).elim,
          fun h h' => (hq.2.2.2 ⟨h, h'.resolve_right fun h'' => hq.2.1 (subset_closure h'')⟩).elim,
          fun _ _ => (hYe q hq.1).2⟩⟩
    obtain ⟨Y, hY, hYe⟩ := Isotopy.exists_local_field_chart (x := q₀.2)
      (U := (univ ×ˢ (chartAt (EuclideanSpace ℝ (Fin 4)) q₀.2).source : Set (ℝ × M)))
      (b := fun _ => (0 : EuclideanSpace ℝ (Fin 4))) (fun q hq => hq.2) contMDiffOn_const
    exact ⟨_ ∩ ((closure U)ᶜ ∩ (FAᶜ ∩ (FBᶜ ∩ FCᶜ))),
      inter_mem ((isOpen_univ.prod (chartAt _ q₀.2).open_source).mem_nhds
        ⟨trivial, mem_chart_source _ q₀.2⟩) (inter_mem hout ((hFA.isOpen_compl.inter
          (hFB.isOpen_compl.inter hFC.isOpen_compl)).mem_nhds ⟨ha, hb, hc⟩)), Y,
      hY.mono inter_subset_left, fun q hq => ⟨(hYe q hq.1).1,
        fun h h' => (hq.2.2.1 ⟨h, h'.resolve_right fun h'' => hq.2.1 (subset_closure h'')⟩).elim,
        fun h h' => (hq.2.2.2.1 ⟨h, h'.resolve_right fun h'' => hq.2.1 (subset_closure h'')⟩).elim,
        fun h h' => (hq.2.2.2.2 ⟨h, h'.resolve_right fun h'' => hq.2.1 (subset_closure h'')⟩).elim⟩⟩
  exact ⟨S, U, hU, fun q hq => hSU hq, S.contMDiff, fun q => (hS q).1, fun q => (hS q).2.1,
    fun q => (hS q).2.2.1, fun q => (hS q).2.2.2⟩

/-- A regular family over the line is followed by an isotopy. -/
theorem exists_isotopy_of_forall_isRegular :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M,
      ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ x, Φ 0 x = x) ∧
      ∀ t c, Φ t '' (W 0).piece c = (W (Real.smoothTransition t)).piece c := by
  obtain ⟨S, U, hU, hSU, hS, hS1, hTA, hTB, hTC⟩ := hW.exists_tangent_section hreg
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hcurve⟩ := exists_isotopy_of_section hS hS1
  refine ⟨Φ, hΦ, hΦ', hΦ0, fun t c => ?_⟩
  set A : ℝ × M → ℝ := fun p => (W p.1).left p.2
  set B : ℝ × M → ℝ := fun p => (W p.1).right p.2
  set C : ℝ × M → ℝ := fun p => (W p.1).top p.2
  have hA : Continuous A := hW.left.continuous
  have hB : Continuous B := hW.right.continuous
  have hC : Continuous C := hW.top.continuous
  suffices key : ∀ x, Φ t x ∈ (W (Real.smoothTransition t)).piece c ↔ x ∈ (W 0).piece c by
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ (key x).2 hx,
      fun h => ⟨(Φ t).symm y, (key _).1 (by rwa [(Φ t).apply_symm_apply]),
        (Φ t).apply_symm_apply y⟩⟩
  intro x
  obtain ⟨γ, hγ0, hγ, hγt⟩ := hcurve x
  have hγc : ∀ s ∈ Ioo (-1 : ℝ) 2, ContinuousAt (fun u => (u, γ u)) s := fun s hs =>
    hγ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hs)
  -- a curve on a moving face stays on it, on the surface or off it
  have hSA : ∀ s ∈ Ioo (-1 : ℝ) 2, A (s, γ s) = 0 → (B (s, γ s) < 0 ∨ B (s, γ s) = 0) →
      ∀ᶠ u in 𝓝 s, A (u, γ u) = 0 := fun s hs h0 h => by
    refine eventually_eq_zero_of_tangent hS hW.left isOpen_Ioo hγ hs h0
      (mfderiv_ne_zero_of_differential hW.left
        ((hreg s).left_ne_zero _ h0 (h.elim le_of_lt le_of_eq))) ?_
    rcases h with h | h
    · filter_upwards [hB.continuousAt.eventually_lt_const h] with y hy e
      exact hTA y e (Or.inl hy.le)
    · filter_upwards [hU.mem_nhds (hSU (s, γ s) ⟨h0, h⟩)] with y hy e
      exact hTA y e (Or.inr hy)
  have hSB : ∀ s ∈ Ioo (-1 : ℝ) 2, B (s, γ s) = 0 → (A (s, γ s) < 0 ∨ A (s, γ s) = 0) →
      ∀ᶠ u in 𝓝 s, B (u, γ u) = 0 := fun s hs h0 h => by
    refine eventually_eq_zero_of_tangent hS hW.right isOpen_Ioo hγ hs h0
      (mfderiv_ne_zero_of_differential hW.right
        ((hreg s).right_ne_zero _ h0 (h.elim le_of_lt le_of_eq))) ?_
    rcases h with h | h
    · filter_upwards [hA.continuousAt.eventually_lt_const h] with y hy e
      exact hTB y e (Or.inl hy.le)
    · filter_upwards [hU.mem_nhds (hSU (s, γ s) ⟨h, h0⟩)] with y hy e
      exact hTB y e (Or.inr hy)
  have hSS : ∀ s ∈ Ioo (-1 : ℝ) 2, A (s, γ s) = 0 → B (s, γ s) = 0 →
      ∀ᶠ u in 𝓝 s, A (u, γ u) = 0 ∧ B (u, γ u) = 0 := fun s hs ha hb =>
    (hSA s hs ha (Or.inr hb)).and (hSB s hs hb (Or.inr ha))
  have hFA : ∀ s ∈ Ioo (-1 : ℝ) 2, A (s, γ s) = 0 → B (s, γ s) ≤ 0 →
      ∀ᶠ u in 𝓝 s, A (u, γ u) = 0 ∧ B (u, γ u) ≤ 0 := fun s hs ha hb => by
    rcases hb.eq_or_lt with hb | hb
    · exact (hSS s hs ha hb).mono fun u hu => ⟨hu.1, hu.2.le⟩
    · filter_upwards [hSA s hs ha (Or.inl hb),
        (hγc s hs).eventually (hB.continuousAt.eventually_lt_const hb)] with u h₁ h₂
      exact ⟨h₁, h₂.le⟩
  have hFB : ∀ s ∈ Ioo (-1 : ℝ) 2, B (s, γ s) = 0 → A (s, γ s) ≤ 0 →
      ∀ᶠ u in 𝓝 s, B (u, γ u) = 0 ∧ A (u, γ u) ≤ 0 := fun s hs hb ha => by
    rcases ha.eq_or_lt with ha | ha
    · exact (hSS s hs ha hb).mono fun u hu => ⟨hu.2, hu.1.le⟩
    · filter_upwards [hSB s hs hb (Or.inl ha),
        (hγc s hs).eventually (hA.continuousAt.eventually_lt_const ha)] with u h₁ h₂
      exact ⟨h₁, h₂.le⟩
  have hFC : ∀ s ∈ Ioo (-1 : ℝ) 2, C (s, γ s) = 0 → 0 ≤ A (s, γ s) →
      ∀ᶠ u in 𝓝 s, C (u, γ u) = 0 ∧ 0 ≤ A (u, γ u) := fun s hs hc ha => by
    rcases ha.eq_or_lt with ha | ha
    · exact (hSS s hs ha.symm (((hreg s).top_eq_zero_iff ha.symm).1 hc)).mono fun u hu =>
        ⟨((hreg u).top_eq_zero_iff hu.1).2 hu.2, hu.1.ge⟩
    · have he : ∀ᶠ u in 𝓝 s, C (u, γ u) = 0 := by
        refine eventually_eq_zero_of_tangent hS hW.top isOpen_Ioo hγ hs hc
          (mfderiv_ne_zero_of_differential hW.top ((hreg s).top_ne_zero _ hc ha.le)) ?_
        filter_upwards [hA.continuousAt.eventually_const_lt ha] with y hy e
        exact hTC y e (Or.inl hy.le)
      filter_upwards [he, (hγc s hs).eventually (hA.continuousAt.eventually_const_lt ha)]
        with u h₁ h₂
      exact ⟨h₁, h₂.le⟩
  -- so membership in a moving piece is locally constant along the curve
  have hopen : ∀ s ∈ Ioo (-1 : ℝ) 2, γ s ∈ (W s).piece c → ∀ᶠ u in 𝓝 s, γ u ∈ (W u).piece c := by
    have hev : ∀ {f : ℝ × M → ℝ}, Continuous f → ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 2 → f (s, γ s) < 0 →
        ∀ᶠ u in 𝓝 s, f (u, γ u) < 0 := fun hf _ hs h =>
      (hγc _ hs).eventually (hf.continuousAt.eventually_lt_const h)
    have hev' : ∀ {f : ℝ × M → ℝ}, Continuous f → ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 2 → 0 < f (s, γ s) →
        ∀ᶠ u in 𝓝 s, 0 < f (u, γ u) := fun hf _ hs h =>
      (hγc _ hs).eventually (hf.continuousAt.eventually_const_lt h)
    intro s hs hx
    fin_cases c
    · obtain ⟨ha : A (s, γ s) ≤ 0, hb : B (s, γ s) ≤ 0⟩ := hx
      rcases ha.eq_or_lt with ha | ha
      · exact (hFA s hs ha hb).mono fun u hu => ⟨hu.1.le, hu.2⟩
      rcases hb.eq_or_lt with hb | hb
      · exact (hFB s hs hb ha.le).mono fun u hu => ⟨hu.2, hu.1.le⟩
      exact ((hev hA hs ha).and (hev hB hs hb)).mono fun u hu => ⟨hu.1.le, hu.2.le⟩
    · obtain ⟨hb : 0 ≤ B (s, γ s), hc : C (s, γ s) ≤ 0⟩ := hx
      rcases hb.eq_or_lt with hb | hb
      · rcases le_or_gt (A (s, γ s)) 0 with ha | ha
        · exact (hFB s hs hb.symm ha).mono fun u hu =>
            ⟨hu.1.ge, (hreg u).top_nonpos _ hu.2 hu.1.ge⟩
        · exact absurd hc ((hreg s).top_pos _ ha hb.ge).not_ge
      rcases hc.eq_or_lt with hc | hc
      · rcases le_or_gt 0 (A (s, γ s)) with ha | ha
        · exact ((hFC s hs hc ha).and (hev' hB hs hb)).mono fun u hu => ⟨hu.2.le, hu.1.1.le⟩
        · exact ((hev hA hs ha).and (hev' hB hs hb)).mono fun u hu =>
            ⟨hu.2.le, (hreg u).top_nonpos _ hu.1.le hu.2.le⟩
      exact ((hev' hB hs hb).and (hev hC hs hc)).mono fun u hu => ⟨hu.1.le, hu.2.le⟩
    · obtain ⟨ha : 0 ≤ A (s, γ s), hc : 0 ≤ C (s, γ s)⟩ := hx
      rcases ha.eq_or_lt with ha | ha
      · rcases le_or_gt (B (s, γ s)) 0 with hb | hb
        · refine (hFA s hs ha.symm hb).mono fun u hu => ⟨hu.1.ge, ?_⟩
          rcases hu.2.eq_or_lt with hb' | hb'
          · exact (((hreg u).top_eq_zero_iff hu.1).2 hb').ge
          · exact ((hreg u).top_pos_of_neg _ hu.1 hb').le
        · exact absurd hc ((hreg s).top_neg_of_pos _ ha.symm hb).not_ge
      rcases hc.eq_or_lt with hc | hc
      · exact (hFC s hs hc.symm ha.le).mono fun u hu => ⟨hu.2, hu.1.ge⟩
      exact ((hev' hA hs ha).and (hev' hC hs hc)).mono fun u hu => ⟨hu.1.le, hu.2.le⟩
  have hclosed : IsClosed {p : ℝ × M | p.2 ∈ (W p.1).piece c} := by
    fin_cases c
    · exact (isClosed_le hA continuous_const).inter (isClosed_le hB continuous_const)
    · exact (isClosed_le continuous_const hB).inter (isClosed_le hC continuous_const)
    · exact (isClosed_le continuous_const hA).inter (isClosed_le continuous_const hC)
  let P : Set ℝ := {s | γ s ∈ (W s).piece c}
  have hsub : Ioo (-1 : ℝ) 2 ⊆ interior P ∪ interior Pᶜ := fun s hs => by
    by_cases h : s ∈ P
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen s hs h))
    · exact Or.inr (mem_interior_iff_mem_nhds.2
        ((hγc s hs).preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds h)))
  have hdisj : Disjoint (interior P) (interior Pᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  have hτ : Real.smoothTransition t ∈ Ioo (-1 : ℝ) 2 :=
    ⟨by linarith [Real.smoothTransition.nonneg t], by linarith [Real.smoothTransition.le_one t]⟩
  rw [hγt t, ← hγ0]
  rcases isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hdisj hsub with h | h
  · exact iff_of_true (interior_subset (h hτ) : _ ∈ P)
      (interior_subset (h (by norm_num)) : (0 : ℝ) ∈ P)
  · exact iff_of_false (interior_subset (h hτ) : _ ∈ Pᶜ)
      (interior_subset (h (by norm_num)) : (0 : ℝ) ∈ Pᶜ)

omit hreg in
/-- **A family of regular wall triples is followed by an isotopy**, in a smooth reparametrisation
of the time. -/
theorem exists_isotopy (h : ∀ u ∈ Icc (0 : ℝ) 1, (W u).IsRegular) :
    ∃ (Φ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M) (σ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ x, Φ 0 x = x) ∧ ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      ∀ t c, Φ t '' (W 0).piece c = (W (σ t)).piece c := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hc⟩ :=
    (hW.comp Real.smoothTransition.contDiff).exists_isotopy_of_forall_isRegular
    fun u => h _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨Φ, Real.smoothTransition ∘ Real.smoothTransition, hΦ, hΦ', hΦ0,
    Real.smoothTransition.contDiff.comp Real.smoothTransition.contDiff, by simp, by simp,
    fun t c => ?_⟩
  simpa using hc t c

omit hreg in
/-- The first triple of a regular family is carried to the last by a map isotopic to the
identity. -/
theorem exists_isIsotopicToIdIn (h : ∀ u ∈ Icc (0 : ℝ) 1, (W u).IsRegular) :
    ∃ Ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsIsotopicToIdIn (𝓡 4) univ Ψ ∧
      ∀ c, Ψ '' (W 0).piece c = (W 1).piece c := by
  obtain ⟨Φ, σ, hΦ, hΦ', hΦ0, -, -, hσ, hc⟩ := hW.exists_isotopy h
  exact ⟨Φ 1, ⟨Φ, hΦ, hΦ', hΦ0, rfl, univ, isCompact_univ, Subset.rfl,
    fun _ x hx => absurd (mem_univ x) hx⟩, fun c => (hc 1 c).trans (by rw [hσ])⟩

end IsSmoothFamily

end WallTriple

end HandleCalculus.Trisect

end
