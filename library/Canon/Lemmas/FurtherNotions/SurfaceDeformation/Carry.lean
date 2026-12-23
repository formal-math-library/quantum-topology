/-
Families of maps that carry moving points with vectors, and patches along moving ribbons.
-/
import Canon.Lemmas.Manifold.ChartMixDeriv
import Canon.Lemmas.RibbonGraph.Surface.IsotopyMotion
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch

/-!
# Carrying moving points with vectors

Let `x i`, for `i` in some set of indices, be moving points of `M × ℝ`, with a moving vector `v i`
at each of them. A smooth family `G t` of maps of an open set of `M × ℝ` carries them from the
time `a` when `G a` is the identity and `G t` carries the point `x i a` with the vector `v i a` to
the point `x i t` with the vector `v i t`. Such families near two parts of space glue.

Near a point of a moving ribbon the core curves and the framings span small patches of surface in
`M × ℝ` that move smoothly with the ribbon: in a chart of `M` they are
`(s, b) ↦ γ (t, s) + b • ν (t, s)`. For a ribbon that stands still this is
`RibbonGraphB.exists_ribbon_patch`.

## Main definitions

* `FurtherNotions.SurfaceDeformation.CarriesFrom`: a family carries moving points with vectors.

## Main statements

* `FurtherNotions.SurfaceDeformation.exists_carriesFrom_extend`: two families glue.
* `FurtherNotions.SurfaceDeformation.exists_carriesFrom_of_isCompact`: families that exist near each
  point of a compact set glue to one near the compact set.
* `FurtherNotions.SurfaceDeformation.exists_moving_patch`: the patches.
-/

open Set Function TopologicalSpace Filter Manifold RibbonGraphB Bundle
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherNotions.SurfaceDeformation

/-! ### Carrying points -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {ι : Type*}
  {x : ι → ℝ → M × ℝ} {v : ι → ℝ → ℝ × ℝ × ℝ} {a : ℝ}

/-- On the open set `D` of times and points the smooth family `G` of maps of `M × ℝ` carries the
moving points `x i`, each with its vector `v i`, from the time `a`: it is the identity at the time
`a`, and at a time `t` it carries the point `x i a` to `x i t` and the vector `v i a` there to
`v i t`. -/
structure CarriesFrom (x : ι → ℝ → M × ℝ) (v : ι → ℝ → ℝ × ℝ × ℝ) (a : ℝ)
    (D : Set (ℝ × M × ℝ)) (G : ℝ → M × ℝ → M × ℝ) : Prop where
  isOpen : IsOpen D
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) D
  apply_self : ∀ y, (a, y) ∈ D → G a y = y
  apply_point : ∀ t i, (t, x i a) ∈ D → G t (x i a) = x i t
  apply_vector : ∀ t i, (t, x i a) ∈ D → spaceMapDeriv (G t) (x i a) (v i a) = v i t

/-- Each map of a carrying family is differentiable at the points of its domain. -/
theorem CarriesFrom.mdifferentiableAt {D : Set (ℝ × M × ℝ)} {G : ℝ → M × ℝ → M × ℝ}
    (h : CarriesFrom x v a D G) {t : ℝ} {y : M × ℝ} (hy : (t, y) ∈ D) :
    MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (G t) y :=
  (contMDiffAt_family h.isOpen h.contMDiffOn hy).self_of_nhds.mdifferentiableAt (by simp)

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M]

/-- **Gluing.** Near a point where some family carries the moving points, every family that
carries them near a part of space glues with it to one that carries them near both, and is the
former off a closed set that avoids a given closed set. -/
theorem exists_carriesFrom_extend {D' : Set (ℝ × M × ℝ)} {G' : ℝ → M × ℝ → M × ℝ}
    (hG' : CarriesFrom x v a D' G') {y₀ : M × ℝ} (hy₀ : (a, y₀) ∈ D')
    {Fix : Set (M × ℝ)} (hFix : IsClosed Fix) (hy₀F : y₀ ∉ Fix) :
    ∃ N ∈ 𝓝 y₀, ∃ L, IsClosed L ∧ Disjoint L Fix ∧ ∀ D G, CarriesFrom x v a D G →
      ∃ D'' G'', CarriesFrom x v a D'' G'' ∧ (∀ y, (a, y) ∈ D → (a, y) ∈ D'') ∧
        (∀ y ∈ N, (a, y) ∈ D'') ∧ ∀ t y, y ∉ L → G'' t y = G t y := by
  obtain ⟨r, hr, hsub⟩ := exists_pos_ball_inter_range_subset_target
    (J := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀
  set Bd : Set (M × ℝ) := chartDisc (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ r with hBd
  have hBo : IsOpen Bd := isOpen_chartDisc y₀ r
  have hca : Continuous fun y : M × ℝ => ((a, y) : ℝ × M × ℝ) :=
    continuous_const.prodMk continuous_id
  obtain ⟨f, hf, -, hfO, hf1⟩ := exists_bump_space
    ((hBo.inter (hG'.isOpen.preimage hca)).inter hFix.isOpen_compl)
    (show y₀ ∈ Bd ∩ (fun y => (a, y)) ⁻¹' D' ∩ Fixᶜ from
      ⟨⟨mem_chartDisc_self y₀ hr, hy₀⟩, hy₀F⟩)
  set χ : M × ℝ → ℝ := fun y => Real.smoothTransition (f y) with hχ
  have hχsm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp hf
  have hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set L : Set (M × ℝ) := tsupport f with hL
  have hχ0 : ∀ y ∉ L, χ y = 0 := fun y hy => by
    simp [hχ, image_eq_zero_of_notMem_tsupport hy]
  set O₁ : Set (M × ℝ) := interior {y | f y = 1} with hO₁
  have hO₁χ : ∀ y ∈ O₁, χ y = 1 ∧ y ∈ L := fun y hy => by
    have h1 : f y = 1 := interior_subset (s := {y | f y = 1}) hy
    refine ⟨by simp [hχ, h1], subset_tsupport f ?_⟩
    simp [Function.mem_support, h1]
  refine ⟨O₁, interior_mem_nhds.2 hf1, L, isClosed_tsupport f,
    Set.disjoint_left.2 fun y hy hy' => (hfO hy).2 hy', fun D G hG => ?_⟩
  -- the three pieces
  set P₁ : Set (ℝ × M × ℝ) := D ∩ univ ×ˢ Lᶜ with hP₁
  set P₂ : Set (ℝ × M × ℝ) := (D ∩ D') ∩ (fun z => (G z.1 z.2, G' z.1 z.2)) ⁻¹' (Bd ×ˢ Bd) with hP₂
  set P₃ : Set (ℝ × M × ℝ) := D' ∩ univ ×ˢ O₁ with hP₃
  have hP₁o : IsOpen P₁ :=
    hG.isOpen.inter (isOpen_univ.prod (isClosed_tsupport f).isOpen_compl)
  have hP₂o : IsOpen P₂ :=
    ((hG.contMDiffOn.continuousOn.mono inter_subset_left).prodMk
      (hG'.contMDiffOn.continuousOn.mono inter_subset_right)).isOpen_inter_preimage
      (hG.isOpen.inter hG'.isOpen) (hBo.prod hBo)
  have hP₃o : IsOpen P₃ := hG'.isOpen.inter (isOpen_univ.prod isOpen_interior)
  classical
  set H : ℝ → M × ℝ → M × ℝ := fun t y =>
    if y ∉ L then G t y else if (t, y) ∈ P₂ then
      chartMix (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ (χ y) (G t y) (G' t y) else G' t y with hH
  have hH₁ : ∀ t y, y ∉ L → H t y = G t y := fun t y hy => by simp [hH, hy]
  have hH₂ : ∀ t y, (t, y) ∈ P₂ →
      H t y = chartMix (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ (χ y) (G t y) (G' t y) := fun t y hy => by
    by_cases hyL : y ∉ L
    · rw [hH₁ t y hyL, hχ0 y hyL, chartMix_zero hy.2.1.1]
    · simp [hH, not_not.1 hyL, hy]
  have hH₃ : ∀ t y, y ∈ O₁ → H t y = G' t y := fun t y hy => by
    by_cases hy2 : (t, y) ∈ P₂
    · rw [hH₂ t y hy2, (hO₁χ y hy).1, chartMix_one hy2.2.2.1]
    · simp [hH, (hO₁χ y hy).2, hy2]
  -- smoothness on the pieces
  have hmix : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => H z.1 z.2) P₂ := by
    set ψ := extChartAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ with hψ
    have hsrc : ∀ {y}, y ∈ Bd → y ∈ (chartAt (ModelProd (ℝ × ℝ) ℝ) y₀).source := fun hy =>
      (extChartAt_source (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) y₀ ▸ hy.1 :)
    have hχz : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M × ℝ => χ z.2) P₂ :=
      (hχsm.comp contMDiff_snd).contMDiffOn
    have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
        (fun z : ℝ × M × ℝ => ψ (G z.1 z.2)) P₂ :=
      contMDiffOn_extChartAt.comp (hG.contMDiffOn.mono fun z hz => hz.1.1) fun z hz => hsrc hz.2.1
    have hg' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
        (fun z : ℝ × M × ℝ => ψ (G' z.1 z.2)) P₂ :=
      contMDiffOn_extChartAt.comp (hG'.contMDiffOn.mono fun z hz => hz.1.2) fun z hz => hsrc hz.2.2
    refine ((contMDiffOn_extChartAt_symm y₀).comp
      (((contMDiffOn_const (c := (1 : ℝ))).sub hχz).smul hg |>.add (hχz.smul hg'))
      fun z hz => hsub (combo_mem_ball_inter_range hz.2.1 hz.2.2 (hχ01 _))).congr
      fun z hz => hH₂ z.1 z.2 hz
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => H z.1 z.2) (P₁ ∪ P₂ ∪ P₃) := by
    rintro z ((hz | hz) | hz)
    · exact ((hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hz.1)).congr_of_eventuallyEq
        ((hP₁o.eventually_mem hz).mono fun w hw => hH₁ _ _ hw.2.2)).contMDiffWithinAt
    · exact (hmix.contMDiffAt (hP₂o.mem_nhds hz)).contMDiffWithinAt
    · exact ((hG'.contMDiffOn.contMDiffAt (hG'.isOpen.mem_nhds hz.1)).congr_of_eventuallyEq
        ((hP₃o.eventually_mem hz).mono fun w hw => hH₃ _ _ hw.2.2)).contMDiffWithinAt
  have hslice : ∀ {P : Set (ℝ × M × ℝ)}, IsOpen P → ∀ {t : ℝ} {y : M × ℝ}, (t, y) ∈ P →
      ∀ᶠ y' in 𝓝 y, (t, y') ∈ P := fun {P} hP {t y} h =>
    ((continuous_const.prodMk continuous_id : Continuous fun y' : M × ℝ =>
      ((t, y') : ℝ × M × ℝ)).tendsto y).eventually (hP.mem_nhds h)
  have hopen : IsOpen (P₁ ∪ P₂ ∪ P₃) := (hP₁o.union hP₂o).union hP₃o
  have hcar : CarriesFrom x v a (P₁ ∪ P₂ ∪ P₃) H := by
    refine ⟨hopen, hsm, ?_, ?_, ?_⟩
    · rintro y ((h | h) | h)
      · rw [hH₁ a y h.2.2, hG.apply_self y h.1]
      · rw [hH₂ a y h, hG.apply_self y h.1.1, hG'.apply_self y h.1.2, chartMix_self]
        have : G a y ∈ Bd := h.2.1
        rw [hG.apply_self y h.1.1] at this
        exact this.1
      · rw [hH₃ a y h.2.2, hG'.apply_self y h.1]
    · rintro t i ((h | h) | h)
      · rw [hH₁ t _ h.2.2, hG.apply_point t i h.1]
      · rw [hH₂ t _ h, hG.apply_point t i h.1.1, hG'.apply_point t i h.1.2, chartMix_self]
        have : G t (x i a) ∈ Bd := h.2.1
        rw [hG.apply_point t i h.1.1] at this
        exact this.1
      · rw [hH₃ t _ h.2.2, hG'.apply_point t i h.1]
    · rintro t i ((h | h) | h)
      · rw [spaceMapDeriv_congr ((hslice hP₁o h).mono fun y hy => hH₁ t y hy.2.2),
          hG.apply_vector t i h.1]
      · have hd := hG.mdifferentiableAt h.1.1
        have hd' := hG'.mdifferentiableAt h.1.2
        have hHd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
            (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (H t) (x i a) :=
          (contMDiffAt_family hopen hsm (Or.inl (Or.inr h))).self_of_nhds.mdifferentiableAt
            (by simp)
        have e := hG.apply_vector t i h.1.1
        have e' := hG'.apply_vector t i h.1.2
        refine Eq.trans ((spaceMapDeriv_eq_iff hHd hd _).2 (mfderiv_chartMix_apply hsub
          (hχsm.mdifferentiableAt (by simp)) hχ01 hd hd' h.2.1
          ((hG.apply_point t i h.1.1).trans (hG'.apply_point t i h.1.2).symm) hHd
          ((hslice hP₂o h).mono fun y hy => hH₂ t y hy)
          ((spaceMapDeriv_eq_iff hd hd' _).1 (e.trans e'.symm)))) e
      · rw [spaceMapDeriv_congr ((hslice hP₃o h).mono fun y hy => hH₃ t y hy.2.2),
          hG'.apply_vector t i h.1]
  refine ⟨P₁ ∪ P₂ ∪ P₃, H, hcar, fun y hy => ?_, fun y hy => ?_, hH₁⟩
  · by_cases hyL : y ∈ L
    · refine Or.inl (Or.inr ⟨⟨hy, (hfO hyL).1.2⟩, ?_⟩)
      show G a y ∈ Bd ∧ G' a y ∈ Bd
      rw [hG.apply_self y hy, hG'.apply_self y (hfO hyL).1.2]
      exact ⟨(hfO hyL).1.1, (hfO hyL).1.1⟩
    · exact Or.inl (Or.inl ⟨hy, mem_univ _, hyL⟩)
  · exact Or.inr ⟨(hfO (hO₁χ y hy).2).1.2, mem_univ _, hy⟩

/-- **Gluing along a compact set.** If every point of the compact set `K` lies in the domain of a
family `G₀` that carries the moving points, or lies off the closed set `Fix` and has some carrying
family near it, then some carrying family is defined near all of `K`, and it is `G₀` near the
points of `Fix`. -/
theorem exists_carriesFrom_of_isCompact {K Fix : Set (M × ℝ)} (hK : IsCompact K)
    (hFix : IsClosed Fix) {D₀ : Set (ℝ × M × ℝ)} {G₀ : ℝ → M × ℝ → M × ℝ}
    (h₀ : CarriesFrom x v a D₀ G₀)
    (hloc : ∀ y ∈ K, (a, y) ∈ D₀ ∨ y ∉ Fix ∧ ∃ D G, CarriesFrom x v a D G ∧ (a, y) ∈ D) :
    ∃ D G, CarriesFrom x v a D G ∧ (∀ y ∈ K, (a, y) ∈ D) ∧
      ∀ y ∈ Fix, ∀ᶠ y' in 𝓝 y, ∀ t, G t y' = G₀ t y' := by
  let Good : Set (M × ℝ) → Prop := fun K => ∃ D G, CarriesFrom x v a D G ∧
    (∀ y, (a, y) ∈ D₀ → (a, y) ∈ D) ∧ (∀ y ∈ K, (a, y) ∈ D) ∧
    ∀ y ∈ Fix, ∀ᶠ y' in 𝓝 y, ∀ t, G t y' = G₀ t y'
  have hall : ∀ K', Good K' → Good (K' ∪ K) := by
    refine IsCompact.induction_on hK (p := fun s => ∀ K', Good K' → Good (K' ∪ s)) ?_ ?_ ?_ ?_
    · intro K' hK'
      rwa [union_empty]
    · rintro s t hst ht K' hK'
      obtain ⟨D, G, hG, hD₀, hD, hfix⟩ := ht K' hK'
      exact ⟨D, G, hG, hD₀, fun y hy => hD y (union_subset_union_right K' hst hy), hfix⟩
    · intro s t hs ht K' hK'
      rw [← union_assoc]
      exact ht _ (hs K' hK')
    · intro y₀ hy₀
      rcases hloc y₀ hy₀ with hy | ⟨hyF, D', G', hG', hmem⟩
      · have hN : {y | (a, y) ∈ D₀} ∈ 𝓝 y₀ :=
          ((continuous_const.prodMk continuous_id : Continuous fun y' : M × ℝ =>
            ((a, y') : ℝ × M × ℝ)).tendsto y₀).eventually (h₀.isOpen.mem_nhds hy)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds hN, fun K' hK' => ?_⟩
        obtain ⟨D, G, hG, hD₀, hD, hfix⟩ := hK'
        exact ⟨D, G, hG, hD₀, fun y hy => hy.elim (hD y) (hD₀ y), hfix⟩
      · obtain ⟨N, hN, L, hL, hLF, hext⟩ := exists_carriesFrom_extend hG' hmem hFix hyF
        refine ⟨N, mem_nhdsWithin_of_mem_nhds hN, fun K' hK' => ?_⟩
        obtain ⟨D, G, hG, hD₀, hD, hfix⟩ := hK'
        obtain ⟨D'', G'', hG'', hDD, hND, heq⟩ := hext D G hG
        refine ⟨D'', G'', hG'', fun y hy => hDD y (hD₀ y hy),
          fun y hy => hy.elim (fun h => hDD y (hD y h)) (hND y), fun y hy => ?_⟩
        filter_upwards [hfix y hy, hL.isOpen_compl.mem_nhds (Set.disjoint_right.1 hLF hy)]
          with y' hy' hy'' t
        rw [heq t y' hy'', hy' t]
  obtain ⟨D, G, hG, -, hD, hfix⟩ := hall ∅
    ⟨D₀, G₀, h₀, fun _ h => h, fun y hy => absurd hy (notMem_empty y),
      fun y _ => Eventually.of_forall fun _ _ => rfl⟩
  exact ⟨D, G, hG, fun y hy => hD y (Or.inr hy), hfix⟩

end

/-! ### A patch along a moving ribbon -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- **The patches along a moving ribbon.** Let the curves `γ (t, ·)` in `M × ℝ`, with the vectors
`ν (t, ·)` along them, depend smoothly on the time `t`. Near a time `a` and a parameter `s₀` there
are patches `P t`, depending smoothly on the time, whose cores are the curves and whose
differentials along the core carry `(u, w)` to `u γ' + w ν`. -/
theorem exists_moving_patch {γ : ℝ × ℝ → M × ℝ} {ν : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p => (γ p).1)
    (hγ2 : ContDiff ℝ ∞ fun p => (γ p).2)
    (hν : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p =>
      (⟨(γ p).1, ((ν p).1, (ν p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
    (hν3 : ContDiff ℝ ∞ fun p => (ν p).2.2) (a s₀ : ℝ) :
    ∃ (O : Set (ℝ × ℝ × ℝ)) (P : ℝ → ℝ × ℝ → M × ℝ), IsOpen O ∧ (a, s₀, 0) ∈ O ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × ℝ × ℝ => P z.1 z.2) O ∧
      ∀ t s, (t, s, 0) ∈ O → P t (s, 0) = γ (t, s) ∧ ∀ u w : ℝ,
        spaceDeriv (P t) (s, 0) (u, w) = u • spaceDeriv (fun s => γ (t, s)) s 1 + w • ν (t, s) := by
  set c := chartAt (ℝ × ℝ) (γ (a, s₀)).1 with hc
  set J : Set (ℝ × ℝ) := (fun p => (γ p).1) ⁻¹' c.source with hJ
  have hJo : IsOpen J := c.open_source.preimage hγ.continuous
  -- the framing in the chart
  set μ : ℝ × ℝ → ℝ × ℝ := fun p =>
    (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c ⟨(γ p).1, ((ν p).1, (ν p).2.1)⟩).2 with hμ
  have hμsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ μ J := by
    have h1 := (contMDiffOn_chart (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)
      (x := (γ (a, s₀)).1)).contMDiffOn_tangentMapWithin (m := ∞) le_rfl c.open_source.uniqueMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun p => tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c ⟨(γ p).1, ((ν p).1, (ν p).2.1)⟩) J := by
      refine (h1.comp hν.contMDiffOn fun s hs => hs).congr fun s hs => ?_
      exact (tangentMapWithin_eq_tangentMap (c.open_source.uniqueMDiffWithinAt hs)
        ((mdifferentiable_chart (γ (a, s₀)).1).mdifferentiableAt hs)).symm
    exact (contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)).comp_contMDiffOn h2
  -- the patches
  set pr : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2.1) with hpr
  have hprd : ContDiff ℝ ∞ pr := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hprm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ pr :=
    contMDiff_fst.prodMk_space ((contDiff_fst (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_snd)
  have hlast : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × ℝ × ℝ => z.2.2 :=
    (contDiff_snd (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_snd
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => c (γ (pr z)).1 + z.2.2 • μ (pr z) with hΦ
  have hΦsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ Φ (pr ⁻¹' J) :=
    ((contMDiffOn_chart.comp hγ.contMDiffOn fun p hp => hp).comp hprm.contMDiffOn
      fun z hz => hz).add (hlast.contMDiffOn.smul (hμsm.comp hprm.contMDiffOn fun z hz => hz))
  set O : Set (ℝ × ℝ × ℝ) := pr ⁻¹' J ∩ Φ ⁻¹' c.target with hO
  have hOo : IsOpen O :=
    hΦsm.continuousOn.isOpen_inter_preimage (hJo.preimage hprd.continuous) c.open_target
  set P : ℝ → ℝ × ℝ → M × ℝ := fun t q =>
    (c.symm (Φ (t, q)), (γ (t, q.1)).2 + q.2 * (ν (t, q.1)).2.2) with hP
  have hPsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ × ℝ => P z.1 z.2) O :=
    (contMDiffOn_chart_symm.comp (hΦsm.mono inter_subset_left) fun z hz => hz.2).prodMk
      ((hγ2.contMDiff.comp hprm).add (hlast.smul (hν3.contMDiff.comp hprm))).contMDiffOn
  have hmem : ∀ t s, (γ (t, s)).1 ∈ c.source → (t, s, (0 : ℝ)) ∈ O := fun t s hs => by
    refine ⟨hs, ?_⟩
    show c (γ (t, s)).1 + (0 : ℝ) • μ (t, s) ∈ c.target
    rw [zero_smul, add_zero]
    exact c.map_source hs
  refine ⟨O, P, hOo, hmem a s₀ (mem_chart_source _ _), hPsm, fun t s hs => ?_⟩
  have hsJ : (γ (t, s)).1 ∈ c.source := hs.1
  have hPd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (P t) (s, 0) :=
    ((hPsm.contMDiffAt (hOo.mem_nhds hs)).comp (s, (0 : ℝ))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hcore : ∀ s', (γ (t, s')).1 ∈ c.source → P t (s', 0) = γ (t, s') := fun s' hs' => by
    refine Prod.ext ?_ ?_
    · show c.symm (c (γ (t, s')).1 + (0 : ℝ) • μ (t, s')) = (γ (t, s')).1
      rw [zero_smul, add_zero, c.left_inv hs']
    · show (γ (t, s')).2 + 0 * _ = (γ (t, s')).2
      ring
  refine ⟨hcore s hsJ, fun u w => ?_⟩
  have hu : spaceDeriv (P t) (s, 0) (1, 0) = spaceDeriv (fun s => γ (t, s)) s 1 := by
    have h := spaceDeriv_comp (P := P t) (g := fun s' : ℝ => (s', (0 : ℝ))) (x := s) hPd
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)) 1
    refine h.symm.trans (spaceDeriv_congr ?_ 1)
    filter_upwards [(hJo.preimage (Continuous.prodMk_right t)).mem_nhds hsJ] with s' hs'
      using hcore s' hs'
  have hw : spaceDeriv (P t) (s, 0) (0, 1) = ν (t, s) := by
    have h := spaceDeriv_comp (P := P t) (g := fun b : ℝ => (s, b)) (x := (0 : ℝ)) hPd
      ((hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))) 1
    refine h.symm.trans ?_
    have hline : HasFDerivAt (fun b : ℝ => c (γ (t, s)).1 + b • μ (t, s))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (μ (t, s))) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const (μ (t, s))).const_add _
    have hsymm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c.symm
        (c (γ (t, s)).1 + (0 : ℝ) • μ (t, s)) := by
      rw [zero_smul, add_zero]
      exact (mdifferentiable_chart (γ (a, s₀)).1).mdifferentiableAt_symm (c.map_source hsJ)
    have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun b : ℝ => c.symm (c (γ (t, s)).1 + b • μ (t, s)))
        (0 : ℝ) (1 : ℝ) : ℝ × ℝ) = ((ν (t, s)).1, (ν (t, s)).2.1) := by
      refine (mfderiv_comp_apply (0 : ℝ) hsymm hline.hasMFDerivAt.mdifferentiableAt
        (1 : ℝ)).trans ?_
      rw [hline.hasMFDerivAt.mfderiv]
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c.symm (c (γ (t, s)).1 + (0 : ℝ) • μ (t, s))
        ((1 : ℝ) • μ (t, s)) = _
      rw [zero_smul, add_zero, one_smul]
      exact congrArg (fun L => L ((ν (t, s)).1, (ν (t, s)).2.1))
        ((mdifferentiable_chart (I := 𝓘(ℝ, ℝ × ℝ)) (γ (a, s₀)).1).symm_comp_deriv hsJ)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (congrArg Prod.fst h1 :)
    · exact (congrArg Prod.snd h1 :)
    · show fderiv ℝ (fun b : ℝ => (γ (t, s)).2 + b * (ν (t, s)).2.2) 0 1 = _
      rw [fderiv_const_add, fderiv_mul_const (differentiableAt_fun_id)]
      simp
  rw [spaceDeriv_apply_eq_add, hu, hw]

end

end FurtherNotions.SurfaceDeformation

end
