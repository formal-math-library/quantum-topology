/-
Smooth frames of model connections near surfaces of codimension two.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.ModelCoordinates
import Canon.Lemmas.FurtherProofs.SingularCobordism.Monodromy
import Canon.Lemmas.FurtherProofs.SingularForms.Removable.GluedPotential
import Canon.Lemmas.FurtherProofs.SingularForms.Removable.RadialSystem
import Canon.Lemmas.FurtherProofs.SingularForms.SmoothFrameMap

/-!
# Smooth frames near surfaces of codimension two

A model connection over `ℝ × S³` for a surface and a sheet is a connection on a manifold over
`ℝ × S³`, off a set of codimension two.  It has frames in which it extends smoothly over a point of
this set, if there are such frames near it off the discs' centres and the holonomy around small
circles, followed as often as they go around, tends to `-1`.

## Main result

* `FurtherProofs.InstantonKnot.IsDiscChart.exists_isSmoothFrame`: smooth frames.
-/

open Set Metric Filter Topology Module Manifold SingularInstanton
open scoped ContDiff Quaternion Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {S P : Set (ℝ × ℍ[ℝ])}
  {A : PairPath} {p : N → ℝ × ℍ[ℝ]} {α : (z : N) → TangentSpace I z →L[ℝ] ℍ[ℝ]} {D : Set N} {y : N}
  {e : OpenPartialHomeomorph N (X × ℂ)} {f : X → ℂ → ℝ × ℍ[ℝ]} {m : ℕ} {l : Filter ℍ[ℝ]}
  (hes : ContMDiffOn I 𝓘(ℝ, X × ℂ) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ e.symm e.target)
  (hE : Nonempty (E ≃L[ℝ] X × ℂ)) (hA : IsSingularModelAlong S P A)
  (hW : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1})
  (hp : ContMDiff I 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ p) (hp1 : ∀ z, ‖(p z).2‖ = 1) (hy : p y ∈ S ∪ P)
  (hα : ∀ z, α z = (cylinderForm A (p z)).comp (mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p z))
  (hD : ∀ z, z ∈ D ↔ p z ∉ S ∪ P) (hDo : IsOpen D) (hDd : Dense D)
  (hl : Tendsto (· ^ m) (l ⊓ 𝓟 {v | ‖v‖ = 1}) (𝓝 (-1)))
  (hDe : ∀ z ∈ e.source, z ∈ D → (e z).2 ≠ 0)
  (h : ∀ z ∈ e.source, (e z).2 ≠ 0 → ∃ r, IsSmoothFrame α D r z)
  (h' : ∀ z r s, IsSmoothFrame α D r z → IsSmoothFrame α D s z → HasSmoothChange I D r s z)
include hes hE hA hW hp hp1 hy hα hD hDo hDd hl hDe h h'

private theorem IsDiscChart.exists_isSmoothFrame_of_eq_zero (he : IsDiscChart A p D m l e f y)
    (hey : e y = 0) : ∃ r, IsSmoothFrame α D r y := by
  obtain ⟨L⟩ := hE
  obtain ⟨D', hDo', hDd', hD', hD0⟩ := exists_dense_extension e hDo hDd
  set F : X × ℂ → ℝ × ℍ[ℝ] := p ∘ e.symm
  set β : X × ℂ → X × ℂ →L[ℝ] ℍ[ℝ] := fun z => (cylinderForm A (F z)).comp (fderiv ℝ F z)
  have hφ {z} (hz : z ∈ e.target) : ContMDiffAt 𝓘(ℝ, X × ℂ) I ∞ e.symm z :=
    hes.2.contMDiffAt (e.open_target.mem_nhds hz)
  have hes' {z} (hz : z ∈ e.source) : ContMDiffAt I 𝓘(ℝ, X × ℂ) ∞ e z :=
    hes.1.contMDiffAt (e.open_source.mem_nhds hz)
  have hFs {z} (hz : z ∈ e.target) : ContDiffAt ℝ ∞ F z :=
    (hp.contMDiffAt.comp z (hφ hz)).contDiffAt
  -- frames in the chart
  have h1 {r : N → automorphisms} {z} (hz : z ∈ e.target) (hr : IsSmoothFrame α D r (e.symm z)) :
      IsSmoothFrame (I := 𝓘(ℝ, X × ℂ)) β D' (r ∘ e.symm) z := by
    refine hr.comp L ((e.open_target.eventually_mem hz).mono fun w hw => hφ hw) ?_
    filter_upwards [e.open_target.mem_nhds hz] with w hw hwD
    refine ⟨(hD' w hw).1 hwD, .rfl, ?_⟩
    rw [hα]
    exact congrArg (fun T : X × ℂ →L[ℝ] ℝ × ℍ[ℝ] => (cylinderForm A (F w)).comp T)
      (mfderiv_eq_fderiv.symm.trans (mfderiv_comp w (hp.mdifferentiable (by simp) _)
        ((hφ hw).mdifferentiableAt (by simp))))
  have h2 {r : X × ℂ → automorphisms} {z} (hz : z ∈ e.source)
      (hr : IsSmoothFrame (I := 𝓘(ℝ, X × ℂ)) β D' r (e z)) : IsSmoothFrame α D (r ∘ e) z := by
    refine hr.comp L.symm ((e.open_source.eventually_mem hz).mono fun w hw => hes' hw) ?_
    filter_upwards [e.open_source.mem_nhds hz] with w hw hwD
    refine ⟨(hD' _ (e.map_source hw)).2 (by rwa [e.left_inv hw]), .rfl, ?_⟩
    have h3 : p =ᶠ[𝓝 w] F ∘ e := (e.eventually_left_inverse hw).mono fun v hv =>
      (congrArg p hv).symm
    have h4 := h3.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ × ℍ[ℝ]))
    have h5 := mfderiv_comp w ((hFs (e.map_source hw)).contMDiffAt.mdifferentiableAt (by simp))
      ((hes' hw).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h5
    refine (hα w).trans ((congrArg (fun T : E →L[ℝ] ℝ × ℍ[ℝ] => (cylinderForm A (p w)).comp T)
      (h4.trans h5)).trans ?_)
    exact congrArg (fun q => (cylinderForm A q).comp ((fderiv ℝ F (e w)).comp
      (mfderiv I 𝓘(ℝ, X × ℂ) e w))) h3.self_of_nhds
  have hy0 : (0 : X × ℂ) ∈ e.target := hey ▸ e.map_source he.mem_source
  have hφ0 : e.symm 0 = y := hey ▸ e.left_inv he.mem_source
  -- the curvature in the chart
  obtain ⟨Ω, n, hΩ⟩ := exists_curvature_comp hA hW (F := F) (z₀ := 0)
    ((e.open_target.eventually_mem hy0).mono fun z hz => ⟨hFs hz, hp1 _⟩)
    ((congrArg (· ∈ S ∪ P) (congrArg p hφ0)).mpr hy)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((e.open_target.eventually_mem hy0).and hΩ)
  have hball' (z) (hz : z ∈ ball 0 δ₀ ∩ D') :=
    (hball z hz.1).2.2 ((hD _).1 ((hD' z (hball z hz.1).1).1 hz.2))
  obtain ⟨δ, hδ, U, s, B, hs⟩ := exists_hasConstantChanges (Ω := Ω) (n := n) hDo' hDd' hδ₀
    (fun z hz => (hball' z hz).1.contDiffWithinAt) (fun z hz v => (hball' z hz).2.1 _)
    (fun z hz hz0 => by
      have h3 := (hball z hz).1
      obtain ⟨r, hr⟩ := h _ (e.map_target h3) (by rwa [e.right_inv h3])
      exact ⟨_, h1 h3 hr⟩)
    (fun z hz hz0 r s hr hs => by
      have h3 := (hball z hz).1
      have h4 := e.right_inv h3
      refine HasSmoothChange.comp (h' _ _ _ (h2 (e.map_target h3) (h4.symm ▸ hr))
        (h2 (e.map_target h3) (h4.symm ▸ hs)))
        ((e.open_target.eventually_mem h3).mono fun w hw => hφ hw) ?_
      filter_upwards [e.open_target.mem_nhds h3] with w hw hwD
      have h5 := e.right_inv hw
      exact ⟨(hD' w hw).1 hwD, (congrArg r h5).symm, (congrArg s h5).symm⟩)
    (fun z hz => (hball z hz).2.1.contDiffWithinAt) (fun z hz => (hball' z hz).2.2)
  -- the smaller chart
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  set O : Set N := e.source ∩ e ⁻¹' ball 0 δ
  have hO : IsOpen O := e.isOpen_inter_preimage isOpen_ball
  have hyO : y ∈ O := ⟨he.mem_source, by simpa [hey] using hδ⟩
  have hA' := isConnectionOn_cylinderForm (O := {q | ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1})
    (Orbifold.isSmoothOver_component hA.1) hW (fun q hq => ⟨fun h => by simpa [h] using hq.1, hq⟩)
    fun μ t x hx => Orbifold.re_component hA.1 μ hx
  have hpD {z} (hz : z ∈ D) : ‖(p z).2‖⁻¹ • (p z).2 ∈ sliceComplement S P (p z).1 := by
    rw [hp1, inv_one, one_smul]
    exact ⟨hp1 z, fun h => (hD z).1 hz (.inl h), fun h => (hD z).1 hz (.inr h)⟩
  have heD {z} (hz : z ∈ e.source) (hzD : z ∈ D) : e z ∈ D' :=
    (hD' _ (e.map_source hz)).2 (by rwa [e.left_inv hz])
  have hU {z} {i : Fin 4} (hz : z ∈ e.source) (hi : e z ∈ U i) : ∀ᶠ w in 𝓝 z, e w ∈ U i :=
    (e.continuousAt hz).preimage_mem_nhds ((hs.isOpen i).mem_nhds hi)
  obtain ⟨r, hr⟩ := (he.restrOpen hO hyO).exists_frame_of_bounded (C := 2 * C)
    (P := fun r x => x ∈ e.source ∧ ∃ i g, e x ∈ U i ∧ ∀ᶠ w in 𝓝[D] x, r w = s i (e w) * g) hDd hl
    (fun z hz v => hA'.re _ v (hpD hz)) (hA'.contDiffOn.continuousOn.mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact hpD hz)) (fun z hz => (hFs (e.map_source hz.1)).differentiableAt (by simp))
    (fun r x ⟨hx, i, g, hi, hg⟩ => by
      filter_upwards [e.open_source.mem_nhds hx, hU hx hi, eventually_nhds_nhdsWithin.2 hg]
        with w h3 h4 h5 using ⟨h3, i, g, h4, h5⟩)
    (fun r r' x ⟨hx, i, g, hi, hg⟩ hr => ⟨hx, i, g, hi, by
      filter_upwards [hg, hr] with w h3 h4 using h4.trans h3⟩)
    (fun r x g' ⟨hx, i, g, hi, hg⟩ => ⟨hx, i, g * g', hi, hg.mono fun w hw =>
      (congrArg (· * g') hw).trans (mul_assoc _ _ _)⟩)
    (fun z hz hz0 r r' ⟨hx, i, g, hi, hg⟩ ⟨_, j, g', hj, hg'⟩ => by
      obtain ⟨g₀, hg₀⟩ := hs.exists_eq_mul i j
      refine ⟨g⁻¹ * (g₀ * g'), ?_⟩
      filter_upwards [hg, hg', nhdsWithin_le_nhds (hU hx hi), nhdsWithin_le_nhds (hU hx hj),
        self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hz.2)] with w h3 h4 h5 h6 h7 h8
      rw [h3, h4, hg₀ _ h5 h6 h8.2 (heD h8.1 h7)]
      group)
    (fun z hz hz0 => by
      obtain ⟨i, hi⟩ := hs.exists_mem hz.2.2 hz0
      exact ⟨fun w => s i (e w), hz.1, i, 1, hi, .of_forall fun w => (mul_one _).symm⟩)
    (fun r z hz hzD ⟨hx, i, g, hi, hg⟩ q => by
      have h3 := isFrameChange_iff.1 (hs.isFrameChange i hi hz.2.2 (heD hx hzD))
      have h4 : (fun w => (r (e.symm w)).1 q) =ᶠ[𝓝 (e z)] fun w => (s i w).1 (g.1 q) := by
        filter_upwards [(e.tendsto_symm hx).eventually (hDo.nhdsWithin_eq hzD ▸ hg),
          e.open_target.mem_nhds (e.map_source hx)] with w h5 h6
        rw [h5, e.right_inv h6]
        rfl
      refine ⟨_, (((h3.1 (g.1 q)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq h4,
        fun v => ?_⟩
      have h5 : (r z).1 q = (s i (e z)).1 (g.1 q) :=
        (congrArg (fun w => (r w).1 q) (e.left_inv hx)).symm.trans h4.self_of_nhds
      have h6 : β (e z) v = cylinderForm A (p z) (fderiv ℝ (p ∘ e.symm) (e z) v) :=
        congrArg (fun x => cylinderForm A (p x) (fderiv ℝ F (e z) v)) (e.left_inv hx)
      have h7 : ‖B i (e z) v‖ * ‖q‖ ≤ C * ‖v‖ * ‖q‖ := by
        gcongr
        exact (B i (e z)).le_of_opNorm_le (hC i _ hz.2.2) v
      rw [h3.2, h5, h6]
      refine (congrArg norm (sub_add_cancel _ _)).trans_le ?_
      rw [LinearIsometryEquiv.norm_map, Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, LinearIsometryEquiv.norm_map]
      linarith)
  -- the potential in the new frame
  have h3 : ∀ᶠ z in 𝓝 (0 : X × ℂ), z.2 ≠ 0 →
      ∃ i g, z ∈ U i ∧ ∀ᶠ w in 𝓝[D'] z, (r ∘ e.symm) w = s i w * g := by
    have h4 := (hφ hy0).continuousAt
    filter_upwards [h4.eventually (hφ0.symm ▸ hr), e.open_target.mem_nhds hy0] with z h5 h6 h7
    obtain ⟨-, i, g, hi, hg⟩ := h5 (by
      have h8 : e (e.symm z) = z := e.right_inv h6
      exact (congrArg (fun w : X × ℂ => w.2 ≠ 0) h8).mpr h7)
    refine ⟨i, g, by rwa [e.right_inv h6] at hi, eventually_nhdsWithin_iff.2 ?_⟩
    filter_upwards [(hφ h6).continuousAt.eventually (eventually_nhdsWithin_iff.1 hg),
      e.open_target.mem_nhds h6] with w h8 h9 h10
    exact (h8 ((hD' w h9).1 h10)).trans (congrArg (fun v => s i v * g) (e.right_inv h9))
  have h4 (z) (hz : z ∈ D') : z.2 ≠ 0 := by
    by_cases hze : z ∈ e.target
    · have h5 := hDe _ (e.map_target hze) ((hD' z hze).1 hz)
      rwa [e.right_inv hze] at h5
    · exact hD0 z hz hze
  obtain ⟨B', hB'⟩ := exists_smooth_potential hDo' hDd' h4 hδ hs.contDiffOn
    (fun i z hz v => hs.re i v hz) hs.isOpen (fun i z h4 h5 h6 => hs.isFrameChange i h4 h5 h6) h3
  exact ⟨_, h2 he.mem_source (hey.symm ▸ isSmoothFrame_of_potential hB')⟩

/-- **Smooth frames near a surface**, on a cover on which small circles go `m` times around it. -/
theorem IsDiscChart.exists_isSmoothFrame (he : IsDiscChart A p D m l e f y) :
    ∃ r, IsSmoothFrame α D r y := by
  have h1 (z : N) : (e z - e y).2 = (e z).2 := by rw [Prod.snd_sub, he.apply_snd, sub_zero]
  have h2 {z} : z ∈ (e.trans (Homeomorph.subRight (e y)).toOpenPartialHomeomorph).source ↔
    z ∈ e.source := by simp
  refine he.centred.exists_isSmoothFrame_of_eq_zero ⟨?_, ?_⟩ hE hA hW hp hp1 hy hα hD hDo hDd hl
    (fun z hz hzD => ?_) (fun z hz hz0 => ?_) h' (sub_self _)
  · exact ((contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn hes.1).mono fun z => h2.1
  · exact hes.2.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz => by
      simpa using hz
  · exact (h1 z).trans_ne (hDe z (h2.1 hz) hzD)
  · exact h z (h2.1 hz) ((h1 z).symm.trans_ne hz0)

end FurtherProofs.InstantonKnot
