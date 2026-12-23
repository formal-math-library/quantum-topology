/-
Paths of diagrams in the proofs and isotopies of coloured ribbon graphs.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.PathFraming
import Canon.Lemmas.RibbonGraph.Surface.Generic.OfDiagram
import Canon.Published2.SkeinCategory.Isotopy

/-!
# Paths of diagrams and isotopies of coloured ribbon graphs

In the proofs a path of diagrams consists of the curves of the ribbons and the squares of the
coupons at all times, without framings. The two notions agree: every path of diagrams has framings
with which it is an isotopy of coloured ribbon graphs, and the curves and squares of an isotopy form
a path of diagrams.

## Main results

* `Published2.Links.RibbonGraph.isDiagramPath_iff_isIsotopy`: paths of diagrams are the curves and
  squares of isotopies.
* `Published2.Links.RibbonGraph.exists_isDiagramPath_of_isIsotopy`: the path of a given isotopy.
* `Published2.Links.RibbonGraph.forall_isIsotopy_iff`: isotopies for all times are paths of diagrams
  with smooth framings.
-/

open CategoryTheory FurtherNotions.RibbonGraphB.SurfaceDiagram RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold Topology

universe v u

namespace Published2.Links.RibbonGraph

/-- A map that agrees with smooth ones on all strips of width one is smooth. -/
theorem contMDiff_of_shift {F E H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] {f : ℝ × F → N}
    (h : ∀ a : ℝ, ∃ g : ℝ × F → N, ContMDiffOn 𝓘(ℝ, ℝ × F) I ∞ g (Icc 0 1 ×ˢ univ) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, f (a + t, y) = g (t, y)) : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ f := by
  intro z
  obtain ⟨g, hg, hfg⟩ := h (z.1 - 1 / 2)
  have hz : (z.1 - (z.1 - 1 / 2), z.2) = ((1 / 2 : ℝ), z.2) := by rw [sub_sub_cancel]
  have hmem : Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝 ((1 / 2 : ℝ), z.2) :=
    prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)) Filter.univ_mem
  have hsub : ContDiff ℝ ∞ fun w : ℝ × F => (w.1 - (z.1 - 1 / 2), w.2) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hG : ContMDiffAt 𝓘(ℝ, ℝ × F) I ∞ g (z.1 - (z.1 - 1 / 2), z.2) := by
    rw [hz]
    exact hg.contMDiffAt hmem
  refine (hG.comp z hsub.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ w : ℝ × F in 𝓝 z, w.1 - (z.1 - 1 / 2) ∈ Icc (0 : ℝ) 1 :=
    (hsub.continuous.fst.tendsto' z (1 / 2) (by simp)).eventually
      (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hev] with w hw
  exact (congrArg f (by rw [add_sub_cancel])).trans (hfg _ hw w.2)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {Γ : RibbonGraphB} {γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ}
  {κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ}

/-- The points at which the free bases of a path of diagrams stand, as a boundary of diagrams. -/
noncomputable def pathBoundary (h : IsDiagramPath Γ U γ κ) (x : Γ.Colouring C) (top : Bool) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := (fun b : Fin Γ.ribbons × Bool =>
    ((⟨(γ 0 b.1 (level b.2)).1, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M),
      x.ribbon b.1, Γ.upward b top)) '' {b | Γ.IsFree b ∧ (γ 0 b.1 (level b.2)).2 = level top}
  finite := (toFinite _).image _
  mem_surface := by
    rintro _ ⟨b, ⟨hb, -⟩, rfl⟩
    obtain ⟨top', m, hm, h'⟩ := h.free_end b hb
    change (γ 0 b.1 (level b.2)).1 ∈ U
    rwa [(h' 0 (left_mem_Icc.2 zero_le_one)).1]
  framing_ne_zero := by
    rintro _ ⟨b, -, rfl⟩ h0
    exact one_ne_zero (congrArg Prod.fst h0)
  position_injective := by
    rintro _ ⟨b, ⟨hb, hbt⟩, rfl⟩ _ ⟨b', ⟨hb', hbt'⟩, rfl⟩ he
    obtain ⟨h1, h2⟩ := h.strand_injective 0 (left_mem_Icc.2 zero_le_one) b.1 b'.1 _
      (level_mem_Icc b.2) _ (level_mem_Icc b'.2) (Prod.ext he (hbt.trans hbt'.symm))
    obtain rfl : b = b' := Prod.ext h1 (level_injective (h2.resolve_right fun h3 =>
      Bool.false_ne_true (hb.1.symm.trans h3.1)))
    rfl

/-- **A path of diagrams is an isotopy.** The curves and squares of a path of diagrams have framings
with which they form an isotopy of coloured ribbon graphs. -/
theorem exists_isIsotopy [T2Space M] (h : IsDiagramPath Γ U γ κ) (x : Γ.Colouring C) :
    ∃ (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (E : ℝ → SurfaceDiagram U X Y),
      Published2.SkeinCategory.IsIsotopy E ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ ν,
        data (E t) = ⟨Γ, x, γ t, ν, κ t⟩ := by
  choose ν hν hνi hνp hνl hνf using exists_pathFraming h
  have hν' : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun z =>
        (⟨(γ z.1 r z.2).1, ((ν r z).1, (ν r z).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
        (Icc 0 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z => (ν r z).2.2) (Icc 0 1 ×ˢ univ) := fun r =>
    ⟨fun z hz => (hν r z hz).1, fun z hz => (hν r z hz).2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have key : ∀ t : Icc (0 : ℝ) 1, ∃ S : SurfaceDiagram U (pathBoundary h x false)
      (pathBoundary h x true), data S = ⟨Γ, x, γ t, fun r s => ν r (t, s), κ t⟩ := by
    rintro ⟨t, ht⟩
    have hpts : ∀ top, (if top then pathBoundary h x true else pathBoundary h x false) =
        pathBoundary h x top := fun top => by cases top <;> rfl
    have hsec : ContDiff ℝ ∞ fun s : ℝ => (t, s) := contDiff_const.prodMk contDiff_id
    have hsec' : ContDiff ℝ ∞ fun q : ℝ × ℝ => (t, q) := contDiff_const.prodMk contDiff_id
    have hfix : ∀ b, Γ.IsFree b → γ t b.1 (level b.2) = γ 0 b.1 (level b.2) := fun b hb => by
      obtain ⟨top, m, -, hm⟩ := h.free_end b hb
      exact (hm t ht).1.trans (hm 0 h0).1.symm
    refine ⟨{
      graph := Γ
      colouring := x
      strand := γ t
      framing := fun r s => ν r (t, s)
      plaque := κ t
      boundary_covered := ?_
      plaque_upward := h.plaque_upward t ht
      strand_contMDiff := fun r => ?_
      framing_contMDiff := fun r => ?_
      plaque_contMDiff := fun c => ?_
      framing_independent := fun r => hνi r t ht
      plaque_immersion := h.plaque_immersion t ht
      annular_periodic := fun r hr => ⟨h.annular_periodic t ht r hr, hνp r hr t ht⟩
      strand_injective := fun r r' s s' hs hs' => h.strand_injective t ht r r' s hs s' hs'
      plaque_injective := fun c c' q q' hq hq' => h.plaque_injective t ht c c' q hq q' hq'
      strand_plaque := fun r c s q hs hq => h.strand_plaque t ht r c s hs q hq
      legs_attached := fun c top => ?_
      strand_mem := h.strand_mem t ht
      plaque_mem := h.plaque_mem t ht
      free_end := fun b hb => ?_ }, rfl⟩
    · intro top a ha
      rw [hpts] at ha
      obtain ⟨b, ⟨hb, hbt⟩, rfl⟩ := ha
      exact ⟨b, hb, (hfix b hb).trans (Prod.ext rfl hbt)⟩
    · have hr := (h.strand_contMDiff r).comp hsec.contMDiff
      exact ⟨contMDiff_fst.comp hr, (contMDiff_snd.comp hr).contDiff⟩
    · have hmap : ∀ s : ℝ, (t, s) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun s => ⟨ht, mem_univ s⟩
      exact ⟨(hν' r).1.comp_contMDiff hsec.contMDiff hmap, (hν' r).2.comp_contDiff hsec hmap⟩
    · have hc := (h.plaque_contMDiff c).comp hsec'.contMDiff
      exact ⟨contMDiff_fst.comp hc, (contMDiff_snd.comp hc).contDiff⟩
    · obtain ⟨xs, h1, h2, h3⟩ := h.legs_attached t ht c top
      refine ⟨xs, h1, h2, List.forall₂_iff_zip.2 ⟨h3.length_eq, fun {b y} hby => ?_⟩⟩
      obtain ⟨hb, hy⟩ := List.of_mem_zip hby
      obtain ⟨h4, h5⟩ := List.forall₂_zip h3 hby
      exact ⟨h4, h5, hνl b.1 t ht b.2 c top hb y (h2 y hy) h4⟩
    · obtain ⟨top, m, -, hm⟩ := h.free_end b hb
      have h1 := (hνf b.1 b.2 hb t ht).1
      have hbt : (γ 0 b.1 (level b.2)).2 = level top := congrArg Prod.snd (hm 0 h0).1
      refine ⟨top, (⟨(γ 0 b.1 (level b.2)).1, ((1 : ℝ), (0 : ℝ))⟩, x.ribbon b.1, Γ.upward b top),
        ?_, rfl, rfl, (hfix b hb).trans (Prod.ext rfl hbt), h1, ?_⟩
      · rw [hpts]
        exact ⟨b, ⟨hb, hbt⟩, rfl⟩
      filter_upwards [h.vertical_end b hb t ht, (hνf b.1 b.2 hb t ht).2] with s h2 h3
      exact ⟨h2.trans (congrArg Prod.fst (hfix b hb)), h3.trans h1.symm⟩
  choose S hS using key
  have hSt : ∀ t ∈ Icc (0 : ℝ) 1, data (S (projIcc 0 1 zero_le_one t)) =
      ⟨Γ, x, γ t, fun r s => ν r (t, s), κ t⟩ := fun t ht => by
    rw [projIcc_of_mem _ ht]
    exact hS ⟨t, ht⟩
  refine ⟨_, _, fun t => S (projIcc 0 1 zero_le_one t), ⟨Γ, x, fun r z => γ z.1 r z.2, ν,
    fun c z => κ z.1 c z.2, fun r => ?_, hν', fun c => ?_, hSt⟩,
    fun t ht => ⟨fun r s => ν r (t, s), hSt t ht⟩⟩
  · exact ⟨(contMDiff_fst.comp (h.strand_contMDiff r)).contMDiffOn,
      (contMDiff_snd.comp (h.strand_contMDiff r)).contDiff.contDiffOn⟩
  · exact ⟨(contMDiff_fst.comp (h.plaque_contMDiff c)).contMDiffOn,
      (contMDiff_snd.comp (h.plaque_contMDiff c)).contDiff.contDiffOn⟩

/-- The curves and squares of one diagram form a constant path. -/
theorem isDiagramPath_of_data {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S : SurfaceDiagram U X Y}
    {x : Γ.Colouring C} {g : Fin Γ.ribbons → ℝ → M × ℝ} {n : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
    {k : Fin Γ.coupons → ℝ × ℝ → M × ℝ} (h : data S = ⟨Γ, x, g, n, k⟩) :
    IsDiagramPath Γ U (fun _ => g) (fun _ => k) := by
  cases h
  exact S.isDiagramPath_const

/-- The free ends of the ribbons of a diagram are points of a finite set. -/
theorem free_end_mem {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S : SurfaceDiagram U X Y}
    {x : Γ.Colouring C} {g : Fin Γ.ribbons → ℝ → M × ℝ} {n : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
    {k : Fin Γ.coupons → ℝ × ℝ → M × ℝ} (h : data S = ⟨Γ, x, g, n, k⟩)
    {b : Fin Γ.ribbons × Bool} (hb : Γ.IsFree b) :
    g b.1 (level b.2) ∈ ⋃ top, (fun a => (a.1.proj, level top)) ''
      (if top then Y else X).pts := by
  cases h
  obtain ⟨top, a, ha, -, -, e, -, -⟩ := S.free_end b hb
  exact mem_iUnion.2 ⟨top, a, ha, e.symm⟩

/-- Smooth curves and squares which at each time of `[0, 1]` are those of a diagram, with one ribbon
graph and one boundary, form a path of diagrams. -/
theorem isDiagramPath_of_forall_data {x : Γ.Colouring C}
    (hγ : ∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun z : ℝ × ℝ => γ z.1 r z.2)
    (hκ : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × ℝ × ℝ => κ z.1 c z.2) {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ (S : SurfaceDiagram U X Y) (ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ),
      data S = ⟨Γ, x, γ t, ν, κ t⟩) : IsDiagramPath Γ U γ κ := by
  choose! S ν hS using h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, IsDiagramPath Γ U (fun _ => γ t) (fun _ => κ t) := fun t ht =>
    isDiagramPath_of_data (hS t ht)
  refine ⟨hγ, hκ, fun t ht => (hp t ht).velocity_ne 0 h0,
    fun t ht => (hp t ht).annular_periodic 0 h0, fun t ht => (hp t ht).strand_injective 0 h0,
    fun t ht => (hp t ht).plaque_upward 0 h0, fun t ht => (hp t ht).plaque_immersion 0 h0,
    fun t ht => (hp t ht).plaque_injective 0 h0, fun t ht => (hp t ht).strand_plaque 0 h0,
    fun t ht => (hp t ht).legs_attached 0 h0, fun t ht => (hp t ht).strand_mem 0 h0,
    fun t ht => (hp t ht).plaque_mem 0 h0, fun b hb => ?_,
    fun b hb t ht => (hp t ht).vertical_end b hb 0 h0⟩
  -- a free base moves continuously in a finite set of points
  have : T1Space M := ChartedSpace.t1Space (ℝ × ℝ) M
  have hc : Continuous fun t => γ t b.1 (level b.2) :=
    (hγ b.1).continuous.comp (continuous_id.prodMk continuous_const)
  have hfin : (⋃ top : Bool, (fun a => (a.1.proj, level top)) ''
      (if top then Y else X).pts).Finite :=
    finite_iUnion fun top => (if top then Y else X).finite.image _
  obtain ⟨y, -, hy⟩ := isPreconnected_Icc.eqOn_const_of_mapsTo hfin.isDiscrete hc.continuousOn
    (fun t ht => free_end_mem (hS t ht) hb) ⟨_, free_end_mem (hS 0 h0) hb⟩
  obtain ⟨top, m, hm, h'⟩ := (hp 0 h0).free_end b hb
  refine ⟨top, m, hm, fun t ht => ⟨(hy ht).trans ((hy h0).symm.trans (h' 0 h0).1), ?_⟩⟩
  obtain ⟨_, _, _, h''⟩ := (hp t ht).free_end b hb
  exact (h'' 0 h0).2

/-- **Paths of diagrams and isotopies of coloured ribbon graphs agree.** Let `x` be a colouring of
the ribbon graph `Γ`. Curves and squares form a path of diagrams in the sense of the proofs exactly
if they are smooth at all times and are, for times in `[0, 1]`, the ribbons and coupons of an
isotopy of coloured ribbon graphs. -/
theorem isDiagramPath_iff_isIsotopy [T2Space M] (x : Γ.Colouring C) :
    IsDiagramPath Γ U γ κ ↔
      ((∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun z : ℝ × ℝ => γ z.1 r z.2) ∧
        ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
          fun z : ℝ × ℝ × ℝ => κ z.1 c z.2) ∧
      ∃ (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (E : ℝ → SurfaceDiagram U X Y),
        Published2.SkeinCategory.IsIsotopy E ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∃ ν, data (E t) = ⟨Γ, x, γ t, ν, κ t⟩ :=
  ⟨fun h => ⟨⟨h.strand_contMDiff, h.plaque_contMDiff⟩, exists_isIsotopy h x⟩,
    fun ⟨h, _, _, E, _, hE⟩ => isDiagramPath_of_forall_data h.1 h.2 fun t ht => ⟨E t, hE t ht⟩⟩

/-- Every isotopy of coloured ribbon graphs is a path of diagrams, after a change of the time that
lets it rest before and after. -/
theorem exists_isDiagramPath_of_isIsotopy {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {E : ℝ → SurfaceDiagram U X Y} (h : Published2.SkeinCategory.IsIsotopy E) :
    ∃ (Γ : RibbonGraphB) (x : Γ.Colouring C) (γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ)
      (κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ), IsDiagramPath Γ U γ κ ∧
        ∀ t, ∃ ν, data (E (Real.smoothTransition t)) = ⟨Γ, x, γ t, ν, κ t⟩ := by
  obtain ⟨Γ, x, γ, ν, κ, hγ, -, hκ, hE⟩ := h
  have hθ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hd : ∀ t, data (E (Real.smoothTransition t)) =
      dataAt x γ ν κ (Real.smoothTransition t) := fun t => hE _ (hθ t)
  have h2 : ∀ F : Type, [NormedAddCommGroup F] → [NormedSpace ℝ F] →
      ContDiff ℝ ∞ fun z : ℝ × F => (Real.smoothTransition z.1, z.2) := fun F _ _ =>
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨Γ, x, fun t r s => γ r (Real.smoothTransition t, s),
    fun t c q => κ c (Real.smoothTransition t, q), isDiagramPath_of_forall_data (x := x)
      (fun r => ?_) (fun c => ?_) fun t _ => ⟨_, _, hd t⟩, fun t => ⟨_, hd t⟩⟩
  · exact ((hγ r).1.comp_contMDiff (h2 ℝ).contMDiff fun z => ⟨hθ z.1, trivial⟩).prodMk
      ((hγ r).2.comp_contDiff (h2 ℝ) fun z => ⟨hθ z.1, trivial⟩).contMDiff
  · exact ((hκ c).1.comp_contMDiff (h2 (ℝ × ℝ)).contMDiff fun z => ⟨hθ z.1, trivial⟩).prodMk
      ((hκ c).2.comp_contDiff (h2 (ℝ × ℝ)) fun z => ⟨hθ z.1, trivial⟩).contMDiff

/-- A family of diagrams that is an isotopy at all intervals of length one has one coloured ribbon
graph. -/
theorem exists_data_eq {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : ℝ → SurfaceDiagram U X Y}
    (h : ∀ a, Published2.SkeinCategory.IsIsotopy fun t => E (a + t)) :
    ∃ (Γ : RibbonGraphB) (x : Γ.Colouring C), ∀ t, ∃ γ ν κ, data (E t) = ⟨Γ, x, γ, ν, κ⟩ := by
  let G : ℝ → Σ Γ : RibbonGraphB, Γ.Colouring C := fun t => ⟨(E t).graph, (E t).colouring⟩
  have hG : IsLocallyConstant G := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨Γ, x, γ, ν, κ, -, -, -, hE⟩ := h (t - 1 / 2)
    have hs : ∀ s, s - (t - 1 / 2) ∈ Icc (0 : ℝ) 1 → G s = ⟨Γ, x⟩ := fun s hs => by
      have h1 := hE _ hs
      simp only [add_sub_cancel] at h1
      exact congrArg (fun d : Data C M => (⟨d.1, d.2.1⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C)) h1
    have hev : ∀ᶠ s in 𝓝 t, s - (t - 1 / 2) ∈ Icc (0 : ℝ) 1 :=
      ((continuous_id.sub continuous_const).tendsto' t (1 / 2) (by simp)).eventually
        (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hev] with s h1
    exact (hs s h1).trans (hs t hev.self_of_nhds).symm
  refine ⟨(E 0).graph, (E 0).colouring, fun t => ?_⟩
  have key : ∀ (d : Data C M) (Γ : RibbonGraphB) (x : Γ.Colouring C),
      (⟨d.1, d.2.1⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C) = ⟨Γ, x⟩ →
        ∃ γ ν κ, d = ⟨Γ, x, γ, ν, κ⟩ := by
    rintro ⟨Γ, x, γ, ν, κ⟩ _ _ h
    cases h
    exact ⟨γ, ν, κ, rfl⟩
  exact key (data (E t)) _ _ (hG.apply_eq_of_preconnectedSpace t 0)

/-- **Isotopies are paths of diagrams with smooth framings.** A family of diagrams is an isotopy at
all intervals of length one exactly if its curves and squares form a path of diagrams there and its
framings are smooth. -/
theorem forall_isIsotopy_iff {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {E : ℝ → SurfaceDiagram U X Y} :
    (∀ a, Published2.SkeinCategory.IsIsotopy fun t => E (a + t)) ↔
    ∃ (Γ : RibbonGraphB) (x : Γ.Colouring C) (γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ)
      (ν : ℝ → Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) (κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ),
      (∀ a, IsDiagramPath Γ U (fun t => γ (a + t)) fun t => κ (a + t)) ∧
      (∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun z : ℝ × ℝ =>
          (⟨(γ z.1 r z.2).1, ((ν z.1 r z.2).1, (ν z.1 r z.2).2.1)⟩ :
            TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
        ContDiff ℝ ∞ fun z : ℝ × ℝ => (ν z.1 r z.2).2.2) ∧
      ∀ t, data (E t) = ⟨Γ, x, γ t, ν t, κ t⟩ := by
  have hadd (a : ℝ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
      ContDiff ℝ ∞ fun w : ℝ × F => (a + w.1, w.2) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  constructor
  · intro h
    obtain ⟨Γ, x, hE⟩ := exists_data_eq h
    choose γ ν κ hE using hE
    -- near every time the curves, framings and squares are those of an isotopy
    have key (a : ℝ) : ∃ (γ' : Fin Γ.ribbons → ℝ × ℝ → M × ℝ)
        (ν' : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) (κ' : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ),
        IsSmoothFamily (Icc 0 1) γ' ν' κ' ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          (∀ r s, γ (a + t) r s = γ' r (t, s)) ∧ (∀ r s, ν (a + t) r s = ν' r (t, s)) ∧
            ∀ c q, κ (a + t) c q = κ' c (t, q) := by
      obtain ⟨Γ', x', γ', ν', κ', hγ', hν', hκ', hd⟩ := h a
      have e t (ht : t ∈ Icc (0 : ℝ) 1) :
          (⟨Γ, x, γ (a + t), ν (a + t), κ (a + t)⟩ : Data C M) = dataAt x' γ' ν' κ' t :=
        (hE (a + t)).symm.trans (hd t ht)
      obtain rfl : Γ = Γ' := congrArg Sigma.fst (e 0 (left_mem_Icc.2 zero_le_one))
      refine ⟨γ', ν', κ', ⟨hγ', hν', hκ'⟩, fun t ht => ?_⟩
      have e' := eq_of_heq (Sigma.mk.inj_iff.1 (e t ht)).2
      exact ⟨fun r s => congrFun₂ (congrArg (fun w => w.2.1) e') r s,
        fun r s => congrFun₂ (congrArg (fun w => w.2.2.1) e') r s,
        fun c q => congrFun₂ (congrArg (fun w => w.2.2.2) e') c q⟩
    choose γ' ν' κ' hs hd using key
    have hγ r : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun z : ℝ × ℝ => γ z.1 r z.2 :=
      contMDiff_of_shift fun a => ⟨γ' a r, ((hs a).strand r).1.prodMk
        ((hs a).strand r).2.contMDiffOn, fun t ht => (hd a t ht).1 r⟩
    have hκ c : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun z : ℝ × ℝ × ℝ => κ z.1 c z.2 :=
      contMDiff_of_shift fun a => ⟨κ' a c, ((hs a).plaque c).1.prodMk
        ((hs a).plaque c).2.contMDiffOn, fun t ht => (hd a t ht).2.2 c⟩
    refine ⟨Γ, x, γ, ν, κ, fun a => isDiagramPath_of_forall_data
      (fun r => (hγ r).comp (hadd a ℝ).contMDiff) (fun c => (hκ c).comp (hadd a (ℝ × ℝ)).contMDiff)
      fun t _ => ⟨E (a + t), ν (a + t), hE (a + t)⟩, fun r => ⟨?_, ?_⟩, hE⟩
    · refine contMDiff_of_shift fun a => ⟨_, ((hs a).framing r).1, fun t ht s => ?_⟩
      exact congrArg₂ (fun (p : M) (v : ℝ × ℝ) => (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
        (congrArg Prod.fst ((hd a t ht).1 r s)) (by rw [(hd a t ht).2.1])
    · refine (contMDiff_of_shift fun a =>
        ⟨_, ((hs a).framing r).2.contMDiffOn, fun t ht s => ?_⟩).contDiff
      simp only [(hd a t ht).2.1]
  · rintro ⟨Γ, x, γ, ν, κ, h, hν, hE⟩ a
    refine ⟨Γ, x, fun r z => γ (a + z.1) r z.2, fun r z => ν (a + z.1) r z.2,
      fun c z => κ (a + z.1) c z.2, fun r => ?_, fun r => ?_, fun c => ?_, fun t _ => hE (a + t)⟩
    · have hr := (h a).strand_contMDiff r
      exact ⟨(contMDiff_fst.comp hr).contMDiffOn, (contMDiff_snd.comp hr).contDiff.contDiffOn⟩
    · exact ⟨((hν r).1.comp (hadd a ℝ).contMDiff).contMDiffOn,
        ((hν r).2.comp (hadd a ℝ)).contDiffOn⟩
    · have hc := (h a).plaque_contMDiff c
      exact ⟨(contMDiff_fst.comp hc).contMDiffOn, (contMDiff_snd.comp hc).contDiff.contDiffOn⟩

end Published2.Links.RibbonGraph
