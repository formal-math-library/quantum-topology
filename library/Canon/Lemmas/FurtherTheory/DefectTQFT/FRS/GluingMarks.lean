/-
The marked points of the two ends of a gluing cobordism.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Charts
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.FurtherTheory.DefectTQFT.FRS.GluingLaw

/-!
# The marked points of the surface that a gluing cobordism closes

The ribbons of a gluing cobordism reach the target exactly over the marked points off the caps, so
the marked points of the target are the images of these, with the same colours and signs.

## Main results

* `FurtherTheory.FRSGluing.image_marks`: the marked points of the target.
-/

open CategoryTheory BordismB DGGPR RibbonGraphB Set Filter Topology Manifold
open DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T}

/-- The centre of a hemisphere. -/
private theorem pole_mem_hemisphere (b : Bool) : pole b ∈ hemisphere b := by
  cases b <;> simp [hemisphere, roundSphere, pole]

/-- A marked point of the target is the image of one off the caps, of the same colour. -/
theorem exists_mark_over (h : IsFoldedCobordism P glue N) {p : MarkedPoint C T.surface}
    (hp : p ∈ T.marks) :
    ∃ m ∈ S.marks, m.pt ∉ P.closedCaps ∧ glue m.pt = p.pt ∧ m.colour = p.colour := by
  obtain ⟨-, q, hq, -, heq, -, hout, hsurj, -, hfig, -⟩ := h
  obtain ⟨ε, hε, hstr⟩ := N.graph.exists_isStraightBelow_outCollar
  obtain ⟨s₀, hs₀, hs₀p⟩ := hsurj p.pt
  set Z : Set (Icc (0 : ℝ) 1 × S.surface.carrier) :=
    univ ×ˢ (MarkedPoint.pt '' {m ∈ S.marks | m.colour = p.colour})
  have hZ : IsClosed (q '' Z) := ((isCompact_univ.prod
    ((S.finite_marks.subset (sep_subset _ _)).image _).isCompact).image hq).isClosed
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      N.toBordismB.outCollar (halfLineMk s, p.pt) ∈ q '' Z := by
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    have hσs : -outward true * (-outward true * s) = s := outward_mul_self true s
    have hz := (hstr.2.1.ge.trans (sep_subset _ _)) (mem_ribbonsOver_iff.2
      ⟨p, hp, -outward true * s, by
        show -outward true * (-outward true * s) ∈ Ioo 0 ε
        rw [hσs]; exact hs, ⟨1, one_pos, 1, one_pos, 0, rfl⟩⟩)
    rw [hfig] at hz
    obtain ⟨⟨m, hm, t, -, _, -, _, -, _, e⟩, -⟩ := hz
    refine ⟨(projIcc (0 : ℝ) 1 zero_le_one t, m.pt), ⟨mem_univ _, m, ⟨hm, ?_⟩, rfl⟩, ?_⟩
    · exact (congrArg (fun z : Σ x : N.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
        TangentSpace (𝓡∂ (2 + 1)) x × C => z.2.2.2) e).symm
    · rw [show N.toBordismB.outCollar (halfLineMk s, p.pt) =
        collarLine N.toBordismB.outCollar true (-outward true * s, p.pt) by
          simp only [collarLine, hσs]]
      exact (congrArg Sigma.fst e).symm
  have hlim : Tendsto (fun s : ℝ => N.toBordismB.outCollar (halfLineMk s, p.pt)) (𝓝[>] (0 : ℝ))
      (𝓝 (N.toBordismB.outEnd p.pt)) :=
    ((N.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨a, ⟨-, m, ⟨hm, hc⟩, hma⟩, ha⟩ := hZ.mem_of_tendsto hlim hev
  rw [← hs₀p, ← hout s₀ hs₀] at ha
  have hpole : ∀ i b, P.cap i b (pole b) ∈ P.openCaps := fun i b => mem_iUnion₂.2
    ⟨i, b, pole b, ⟨pole_mem_hemisphere b, by cases b <;> simp [pole]⟩, rfl⟩
  have hcap : m.pt ∉ P.closedCaps := fun hin => by
    obtain ⟨i, b, z, hz, e⟩ := P.exists_of_mem_closedCaps hin
    obtain rfl := P.mark_unique i b z hz m hm e.symm
    rcases (heq _ _).1 ha with e' | ⟨-, -, e'⟩
    · rw [e'] at hma
      exact hs₀ (mem_of_eq_of_mem ((e.trans hma).symm : s₀ = _) (hpole i b))
    · rw [← hma, ← e] at e'
      refine hs₀ (mem_of_eq_of_mem (ArcPairs.Identified.eq_cap e' hz : s₀ = _) ?_)
      convert hpole i (!b) using 2
      cases b <;> simp [flipZ, pole]
  rcases (heq _ _).1 ha with e | ⟨-, -, e⟩
  · rw [e] at hma
    replace hma : m.pt = s₀ := hma
    exact ⟨m, hm, hcap, (congrArg glue hma).trans hs₀p, hc⟩
  · exact absurd (ArcPairs.Identified.mem_closedCaps e) (hma ▸ hcap)

/-- Over a point off the caps the ribbon range is the whole line. -/
theorem mem_ribbonRange_of_eq {X : Type} {q : Icc (0 : ℝ) 1 × S.surface.carrier → X}
    (heq : ∀ a b, q a = q b ↔ a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧ P.Identified a.2 b.2))
    {s : S.surface.carrier} (hs : s ∉ P.closedCaps) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {a : Icc (0 : ℝ) 1 × S.surface.carrier}
    (ha : q (projIcc (0 : ℝ) 1 zero_le_one t, s) = q a) : a ∈ P.ribbonRange := fun _ hcen => by
  rcases (heq _ a).1 ha with rfl | ⟨htop, -⟩
  · obtain ⟨⟨i, b⟩, e⟩ := hcen
    exact hs (mem_of_eq_of_mem (e.symm : s = _) (P.cap_mem_closedCaps i (pole_mem_hemisphere b)))
  · rw [projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩] at htop
    exact ht.2.ne htop

/-- A marked point off the caps goes to a marked point of the target, of the same colour. -/
theorem exists_mark_under (h : IsFoldedCobordism P glue N) {m : MarkedPoint C S.surface}
    (hm : m ∈ S.marks) (hcap : m.pt ∉ P.closedCaps) :
    ∃ p ∈ T.marks, p.pt = glue m.pt ∧ p.colour = m.colour := by
  obtain ⟨-, q, hq, -, heq, -, hout, -, -, hfig, -⟩ := h
  obtain ⟨ε, hε, hstr⟩ := N.graph.exists_isStraightBelow_outCollar
  have h1 : q (⟨1, right_mem_Icc.2 zero_le_one⟩, m.pt) = N.toBordismB.outEnd (glue m.pt) :=
    hout _ fun h' => hcap (P.openCaps_subset_closedCaps h')
  set Z : Set N.toBordismB.carrier := (fun x : Icc (0 : ℝ) ε × T.surface.carrier =>
    N.toBordismB.outCollar (halfLineMk x.1, x.2)) ''
      (univ ×ˢ (MarkedPoint.pt '' {p ∈ T.marks | p.colour = m.colour}))
  have hZ : IsClosed Z := ((isCompact_univ.prod
    ((T.finite_marks.subset (sep_subset _ _)).image _).isCompact).image
      (N.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        ((continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd))).isClosed
  have hlim : Tendsto (fun t : ℝ => q (projIcc (0 : ℝ) 1 zero_le_one t, m.pt)) (𝓝[<] (1 : ℝ))
      (𝓝 (N.toBordismB.outEnd (glue m.pt))) := by
    rw [← h1]
    have hc : Continuous fun t : ℝ => q (projIcc (0 : ℝ) 1 zero_le_one t, m.pt) :=
      hq.comp (continuous_projIcc.prodMk continuous_const)
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [projIcc_right] at this
  have hnear : N.toBordismB.outCollar '' {x | halfLineCoord x.1 < ε} ∈
      𝓝 (N.toBordismB.outEnd (glue m.pt)) :=
    (N.toBordismB.isLocalDiffeomorph_outCollar.isOpenMap _ (isOpen_lt
      (continuous_halfLineCoord.comp continuous_fst) continuous_const)).mem_nhds
        ⟨(halfLineMk 0, glue m.pt), by simpa using hε, rfl⟩
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), q (projIcc (0 : ℝ) 1 zero_le_one t, m.pt) ∈ Z := by
    filter_upwards [hlim hnear, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht ht01
    obtain ⟨z, hz, hz1, hzc⟩ : ∃ z ∈ N.graph.figure.1,
        z.1 = q (projIcc (0 : ℝ) 1 zero_le_one t, m.pt) ∧ z.2.2.2 = m.colour := by
      rw [hfig]
      exact ⟨_, ⟨⟨m, hm, t, ht01, 1, one_pos, 1, one_pos, 0, rfl⟩,
        fun a ha => mem_ribbonRange_of_eq heq hcap ht01 ha⟩, rfl, rfl⟩
    obtain ⟨p, hp, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 (hstr.2.1.le ⟨hz, hz1 ▸ ht⟩)
    have hv' : -outward true * v ∈ Ioo 0 ε := hv
    refine ⟨(⟨-outward true * v, hv'.1.le, hv'.2.le⟩, p.pt), ⟨mem_univ _, p, ⟨hp, ?_⟩, rfl⟩,
      (fst_of_mem_coreFigure hzv).symm.trans hz1⟩
    obtain ⟨_, -, _, -, _, rfl⟩ := hzv
    exact hzc
  obtain ⟨⟨u, y⟩, ⟨-, p, ⟨hp, hc⟩, rfl⟩, e⟩ := hZ.mem_of_tendsto hlim hev
  exact ⟨p, hp, congrArg Prod.snd (N.toBordismB.injective_outCollar e), hc⟩

/-- A marked point off the caps and the marked point below it have the same sign. -/
theorem positive_eq (h : IsFoldedCobordism P glue N) {m : MarkedPoint C S.surface}
    (hm : m ∈ S.marks) (hcap : m.pt ∉ P.closedCaps) {p : MarkedPoint C T.surface}
    (hp : p ∈ T.marks) (hpm : p.pt = glue m.pt) : p.positive = m.positive := by
  obtain ⟨-, q, hq, -, heq, -, hout, -, hsm, hfig, -⟩ := h
  obtain ⟨ε, hε, hstr⟩ := N.graph.exists_isStraightBelow_outCollar
  have hl := N.toBordismB.isLocalDiffeomorph_outCollar (halfLineMk 0, p.pt)
  have hinv : ∀ w, N.toBordismB.outCollar w ∈ hl.localInverse.source →
      hl.localInverse (N.toBordismB.outCollar w) = w := fun w hw =>
    N.toBordismB.injective_outCollar (hl.localInverse_right_inv hw)
  let H : N.toBordismB.carrier → ℝ := fun z => halfLineCoord (hl.localInverse z).1
  have hH : ∀ z ∈ hl.localInverse.source, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) H z :=
    fun z hz => ((contMDiff_halfLineCoord.contMDiffAt.comp z (contMDiffAt_fst.comp z
      (hl.localInverse_contMDiffOn.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hz)))).mdifferentiableAt (by simp) :)
  let g : ℝ → N.toBordismB.carrier := fun t => q (projIcc (0 : ℝ) 1 zero_le_one t, m.pt)
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) g t := fun t ht => by
    have hs : (projIcc (0 : ℝ) 1 zero_le_one t, m.pt) ∉ P.seam := fun hs => by
      have h1 : ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) = 1 := hs.1
      rw [projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩] at h1
      exact ht.2.ne h1
    exact ((hsm _ hs).1.comp t ((contMDiffOn_projIcc.contMDiffAt
      (Icc_mem_nhds ht.1 ht.2)).prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hg1 : g 1 = N.toBordismB.outEnd p.pt := by
    show q (projIcc (0 : ℝ) 1 zero_le_one 1, m.pt) = _
    rw [projIcc_right, hpm]
    exact hout _ fun h' => hcap (P.openCaps_subset_closedCaps h')
  have hgc : Continuous g := hq.comp (continuous_projIcc.prodMk continuous_const)
  by_contra hne
  -- near the top the ribbon is the collar line over `p`, run backwards
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ g t ∈ hl.localInverse.source ∧
      0 < H (g t) ∧ 0 < deriv (H ∘ g) t := by
    have hsrc : hl.localInverse.source ∈ 𝓝 (g 1) :=
      hl.localInverse_open_source.mem_nhds (by rw [hg1]; exact hl.localInverse_mem_source)
    have hnear : N.toBordismB.outCollar '' {x | halfLineCoord x.1 < ε} ∈ 𝓝 (g 1) :=
      (N.toBordismB.isLocalDiffeomorph_outCollar.isOpenMap _ (isOpen_lt
        (continuous_halfLineCoord.comp continuous_fst) continuous_const)).mem_nhds
          ⟨(halfLineMk 0, p.pt), by simpa using hε, hg1.symm⟩
    have hoth : ∀ᶠ z in 𝓝 (g 1), (hl.localInverse z).2 ∉ MarkedPoint.pt '' (T.marks \ {p}) := by
      have hc : ContinuousAt (fun z => (hl.localInverse z).2) (g 1) :=
        (hl.localInverse_contMDiffOn.contMDiffAt hsrc).continuousAt.snd
      refine hc.eventually_mem ((T.finite_marks.sdiff.image _).isClosed.isOpen_compl.mem_nhds ?_)
      rw [hg1, show N.toBordismB.outEnd p.pt = N.toBordismB.outCollar (halfLineMk 0, p.pt) from rfl,
        hinv _ hl.localInverse_mem_source]
      rintro ⟨p', ⟨hp', hne'⟩, e⟩
      exact hne' (T.injOn_pt hp' hp e)
    have hg1' : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) := hgc.continuousAt.mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ), hg1'.eventually_mem hsrc,
      hg1'.eventually_mem hnear, hg1'.eventually hoth] with t ht hts htn hto
    let E3 := EuclideanSpace ℝ (Fin (2 + 1))
    obtain ⟨z, hz, hz1, hz2⟩ : ∃ z ∈ N.graph.figure.1, z.1 = g t ∧
        (z.2.1 : E3) = (1 * outward m.positive) • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) g t 1 : E3) := by
      rw [hfig]
      exact ⟨_, ⟨⟨m, hm, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩,
        fun a ha => mem_ribbonRange_of_eq heq hcap ht ha⟩, rfl, rfl⟩
    obtain ⟨p', hp', v, hv, α, hα, _, -, _, rfl⟩ :=
      mem_ribbonsOver_iff.1 (hstr.2.1.le ⟨hz, hz1 ▸ htn⟩)
    have hv' : 0 < -outward true * v := hv.1
    replace hz1 : collarLine N.toBordismB.outCollar true (v, p'.pt) = g t := hz1
    have hi : hl.localInverse (g t) = (halfLineMk (-outward true * v), p'.pt) := by
      rw [← hz1]
      exact hinv _ (mem_of_eq_of_mem hz1 hts)
    obtain rfl : p' = p := by
      by_contra hne'
      exact hto ⟨p', ⟨hp', hne'⟩, by rw [hi]⟩
    refine ⟨ht, hts, ?_, ?_⟩
    · show 0 < halfLineCoord (hl.localInverse (g t)).1
      rw [hi, halfLineCoord_mk_of_nonneg hv'.le]
      exact hv'
    let L : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) H (g t)
    let D : E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) g t 1
    let E : E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun s => collarLine N.toBordismB.outCollar true (s, p'.pt)) v 1
    have hLD : L D = deriv (H ∘ g) t := by
      have h1 := mfderiv_comp_apply t (hH _ hts) (hg t ht) (1 : ℝ)
      rw [mfderiv_eq_fderiv] at h1
      exact h1.symm
    have hLE : L E = -1 := by
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => collarLine N.toBordismB.outCollar true (s, p'.pt)) v :=
        MDifferentiableAt.comp (g := collarLine N.toBordismB.outCollar true)
          (f := fun s : ℝ => (s, p'.pt)) v
          (mdifferentiableAt_collarLine N.toBordismB.isLocalDiffeomorph_outCollar hv' p'.pt)
          (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      have h1 := mfderiv_comp_apply v (hH _ (mem_of_eq_of_mem hz1 hts)) hd (1 : ℝ)
      have hev : H ∘ (fun s => collarLine N.toBordismB.outCollar true (s, p'.pt)) =ᶠ[𝓝 v]
          fun s => -outward true * s := by
        filter_upwards [hd.continuousAt.eventually_mem
          (hl.localInverse_open_source.mem_nhds (mem_of_eq_of_mem hz1 hts)),
          (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hv']
          with s h2 h3
        show halfLineCoord (hl.localInverse (N.toBordismB.outCollar (halfLineMk _, p'.pt))).1 = _
        rw [hinv _ h2]
        exact halfLineCoord_mk_of_nonneg (le_of_lt h3)
      rw [mfderiv_eq_fderiv, hev.fderiv_eq, hz1] at h1
      have h2 : fderiv ℝ (fun s : ℝ => -outward true * s) v 1 = -1 := by
        rw [((hasDerivAt_id' v).const_mul (-outward true)).hasFDerivAt.fderiv]
        simp [outward]
      exact h1.symm.trans h2
    have hDE : (α * outward p'.positive) • E = (1 * outward m.positive) • D := hz2
    have h3 := congrArg L hDE
    rw [map_smul, map_smul, hLD, hLE] at h3
    have hs : outward p'.positive = -outward m.positive := by
      revert hne
      cases p'.positive <;> cases m.positive <;> simp [outward]
    have hσ : outward m.positive * outward m.positive = 1 := by
      cases m.positive <;> simp [outward]
    rw [hs] at h3
    simp only [smul_eq_mul] at h3
    have h4 : deriv (H ∘ g) t = α := by
      linear_combination (-outward m.positive) * h3 + (α - deriv (H ∘ g) t) * hσ
    rw [h4]
    exact hα
  obtain ⟨t₀, ht₀, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := (1 : ℝ))).1 hev
  have ht₀' : t₀ < 1 := ht₀
  have hmono : StrictMonoOn (H ∘ g) (Ioo t₀ 1) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (differentiableAt_of_deriv_ne_zero
      (hsub ht).2.2.2.ne').continuousAt.continuousWithinAt)
    fun t ht => (hsub (interior_subset ht)).2.2.2
  have hlim : Tendsto (H ∘ g) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h0 : H (g 1) = 0 := by
      show halfLineCoord (hl.localInverse (g 1)).1 = 0
      rw [hg1]
      rw [show N.toBordismB.outEnd p.pt = N.toBordismB.outCollar (halfLineMk 0, p.pt) from rfl,
        hinv _ hl.localInverse_mem_source]
      simp
    have hc : ContinuousAt H (g 1) :=
      (hH _ (by rw [hg1]; exact hl.localInverse_mem_source)).continuousAt
    exact h0 ▸ (hc.comp hgc.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hmid : (t₀ + 1) / 2 ∈ Ioo t₀ 1 := ⟨by linarith, by linarith⟩
  refine not_lt.2 (ge_of_tendsto hlim ?_) (hsub hmid).2.2.1
  filter_upwards [Ioo_mem_nhdsLT hmid.2] with t ht
  exact (hmono hmid ⟨hmid.1.trans ht.1, ht.2⟩ ht.1).le

/-- **The marked points of the target** are the images of the marked points of the source that are
no centres of caps, with their colours and signs. -/
theorem image_marks (h : IsFoldedCobordism P glue N) :
    (fun p : MarkedPoint C T.surface => (p.pt, p.colour, p.positive)) '' T.marks =
      (fun m : MarkedPoint C S.surface => (glue m.pt, m.colour, m.positive)) ''
        {m ∈ S.marks | m.pt ∉ P.centres} := by
  have hcen : ∀ m ∈ S.marks, m.pt ∈ P.centres ↔ m.pt ∈ P.closedCaps := fun m hm => by
    constructor
    · rintro ⟨⟨i, b⟩, e⟩
      exact mem_of_eq_of_mem e.symm (P.cap_mem_closedCaps i (pole_mem_hemisphere b))
    · intro hin
      obtain ⟨i, b, z, hz, e⟩ := P.exists_of_mem_closedCaps hin
      obtain rfl := P.mark_unique i b z hz m hm e.symm
      exact ⟨(i, b), e⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨m, hm, hcap, e, hc⟩ := exists_mark_over h hp
    exact ⟨m, ⟨hm, fun h' => hcap ((hcen m hm).1 h')⟩,
      Prod.ext e (Prod.ext hc (positive_eq h hm hcap hp e.symm).symm)⟩
  · rintro ⟨m, ⟨hm, hn⟩, rfl⟩
    have hcap : m.pt ∉ P.closedCaps := fun h' => hn ((hcen m hm).2 h')
    obtain ⟨p, hp, e, hc⟩ := exists_mark_under h hm hcap
    exact ⟨p, hp, Prod.ext e (Prod.ext hc (positive_eq h hm hcap hp e))⟩

end FurtherTheory.FRSGluing

end
