/-
Tubes from the resolutions of a diagram to a loop beside them.
-/
import Canon.Lemmas.Manifold.SphereInversion
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleColumn
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SlabTubes

/-!
# Tubes to the loop beside a diagram

The resolutions of a diagram beside a Hopf link lie over the plane.  Columns lead from their arcs to
the loop of the Hopf link, and so tubes to the loop act on the groups of these links.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.IsShownBy.exists_planeTubes`
* `FurtherProofs.SingularCube.SaddleCube.IsPlanarAt.exists_planeTubes`
-/

open Set Filter Function Topology Diagram Metric SingularInstanton
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- A closed set is a link if it is one together with curves in a plane off it. -/
theorem IsLink.of_planeLink {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y] {U L₀ K : Set Y} {κ : ℂ × ℝ → Y}
    {Z : Set ℂ} (h : IsLink U L₀ (planeLink κ K Z)) (hκ : IsChartOff U κ) (hK : IsClosed K)
    (hKκ : Disjoint K (range κ)) (hZ : IsCompact Z) : IsLink U L₀ K where
  isSubmanifoldAt y := by
    by_cases hy : y ∈ K
    · have h1 : IsClosed ((fun z => κ (z, 0)) '' Z) := (hZ.image
        (hκ.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))).isClosed
      refine (h.isSubmanifoldAt y).congr ?_
      filter_upwards [h1.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ =>
        disjoint_left.1 hKκ hy ⟨_, hz⟩] with x hx
      exact ⟨fun h2 => h2.resolve_right hx, .inl⟩
    · refine ⟨fun _ => 1, ?_, fun h1 => (hy h1).elim⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hy] with x hx
      exact ⟨contMDiffAt_const, iff_of_false hx one_ne_zero⟩
  mem_iff {y} hy := (mem_planeLink_iff_of_notMem fun h1 =>
    hκ.disjoint.le_bot ⟨h1, hy⟩).symm.trans (h.mem_iff hy)

/-- A thin slab around a graph lies under all sets over it. -/
private theorem slab_notMem {H : EuclideanSpace ℝ (Fin 2) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : ∀ q ∈ A, ε * (Real.pi / 2) ≤ q 2 - H (vertProj q)) (p : ℂ × ℝ) : slab H ε p ∉ A :=
  fun h => by
    have h1 := hA _ h
    rw [slab, overGraph_apply_two, add_sub_cancel_left] at h1
    exact (mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two p.2) hε).not_ge h1

/-- The slab around a graph is a chart off all sets over it. -/
theorem isChartOff_slab {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {Ψ : EuclideanSpace ℝ (Fin 3) → Y} (hΨ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Ψ) (hi : Injective Ψ)
    {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : ContDiff ℝ ∞ H) {ε : ℝ} (hε : 0 < ε) {Q : Set Y}
    (hQ : ∀ q, Ψ q ∈ Q → ε * (Real.pi / 2) ≤ q 2 - H (vertProj q)) :
    IsChartOff Q (Ψ ∘ slab H ε) where
  isLocalDiffeomorph p := (isLocalDiffeomorph_slab hH hε.ne' p).comp _ _ (hΨ _)
  injective := hi.comp (injective_slab hε.ne')
  disjoint := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ h
    exact slab_notMem (A := Ψ ⁻¹' Q) hε hQ p h

/-- **Columns to the loop beside a diagram give tubes**, if such tubes act and the groups of unlinks
are known. -/
theorem SaddleCube.IsShownBy.exists_planeTubes {N : ℕ} {X : SaddleCube N} {P : PD}
    {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3}
    {Ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΨ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Ψ) (hi : Injective Ψ)
    {L₁ R : Set (EuclideanSpace ℝ (Fin 3))} (hL₁ : IsCompact L₁) (hR : IsCompact R)
    {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : ContDiff ℝ ∞ H) {ε : ℝ} (hε : 0 < ε) {g : ℂ → ℝ}
    {b : P.Crossing → ℂ → ℝ} (h : X.IsShownBy c w (Ψ '' (L₁ ∪ R)) g b (Ψ ∘ slab H ε))
    {Q : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hQ : Q ⊆ range Ψ)
    (hεQ : ∀ q ∈ Ψ ⁻¹' Q ∪ (L₁ ∪ R), ε * (Real.pi / 2) ≤ q 2 - H (vertProj q)) {o : ℝ} (ho : o ≠ 0)
    {V : P.mirror.Edge → Set ℂ} {W : P.Crossing → Set ℂ}
    (hres : IsPlaneResolution (fun _ => o) P V (fun e => {z ∈ V e | g z = 0})
      (fun v => saddlePicture g b (resolutionTime v)) W)
    {l : P.mirror.Edge → ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hl : ∀ e, IsColumn (Ψ ⁻¹' Q ∪ R) L₁ (overGraph H) (V e) {z ∈ V e | g z = 0} (l e))
    (hd : Pairwise fun e e' => Disjoint (range (l e)) (range (l e')))
    (hlH : ∀ e p, ∃ v u, l e p = overGraph H (v, u) ∧ (0 < u ↔ 0 < p.2) ∧
      (p.2 ≤ 0 → -(ε * (Real.pi / 4)) < u ∧ l e (p.1, 0) = overGraph H (v, 0)))
    {U L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hUQ : U ⊆ Q) {v : P.Crossing → Fin 2}
    (hL : IsLink U L₀ (X.link (w (raise _ v))).link.carrier) {T : LinkGroups U L₀}
    {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} (hT : T.HasTubes part (Ψ '' L₁))
    (hN : ∀ {o f : ℂ → ℝ}, (∀ᶠ z in cocompact ℂ, o z ≠ 0) → IsPicture o f →
      IsLink U L₀ (planeLink (Ψ ∘ slab H ε) (Ψ '' (L₁ ∪ R)) (f ⁻¹' {0})) →
        Nonempty (T.Group (planeLink (Ψ ∘ slab H ε) (Ψ '' (L₁ ∪ R)) (f ⁻¹' {0})) ≃+
          (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ))) :
    ∃ 𝒯 : PlaneTubes T part (Ψ '' (L₁ ∪ R)) (Ψ ∘ slab H ε) V fun e => {z ∈ V e | g z = 0},
      𝒯.column = fun e => Ψ ∘ l e := by
  have hκ : IsChartOff U (Ψ ∘ slab H ε) :=
    isChartOff_slab hΨ hi hH hε fun q hq => hεQ q (.inl (hUQ hq))
  have hKκ : Disjoint (Ψ '' (L₁ ∪ R)) (range (Ψ ∘ slab H ε)) := disjoint_left.2 fun _ h ⟨p, hp⟩ =>
    slab_notMem hε hεQ p (.inr (hi.mem_set_image.1 (mem_of_eq_of_mem hp h)))
  have hH' (p : ℂ × ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (Ψ ∘ overGraph H) p :=
    (isLocalDiffeomorph_overGraph hH p).comp _ _ (hΨ _)
  have ho' : ∀ᶠ z in cocompact ℂ, (fun _ : ℂ => o) z ≠ 0 := .of_forall fun _ => ho
  have hK : IsLink U L₀ (Ψ '' (L₁ ∪ R)) := by
    refine IsLink.of_planeLink (Z := saddlePicture g b (resolutionTime v) ⁻¹' {0}) ?_ hκ
      ((hL₁.union hR).image hΨ.contMDiff.continuous).isClosed hKκ ((hres.isPicture v).isCompact ho')
    convert hL using 1
    ext y
    by_cases hy : y ∈ range (Ψ ∘ slab H ε)
    · obtain ⟨p, rfl⟩ := hy
      exact (mem_planeLink_iff (q := p) hκ.injective hKκ).trans (h.mem_iff v p).symm
    · exact (mem_planeLink_iff_of_notMem hy).trans (h.mem_iff_of_notMem v hy).symm
  refine hT.exists_planeTubes_of_slab (A := Ψ '' (Ψ ⁻¹' Q ∪ R)) hH' (hi.comp injective_overGraph)
    ((disjoint_closure_image hH' (hi.comp injective_overGraph)).mono_left ?_) hε hκ (fun _ => rfl)
    hK hKκ (image_mono subset_union_left)
    (image_union Ψ L₁ R ▸ union_subset_union_right _ (image_mono subset_union_right))
    (fun y hy => ?_) (fun e => (hl e).image hΨ hi) (fun e e' h => ?_) (fun e p => ?_) ho'
    (fun e => ⟨_, hres.isPicture v, (hres.areMarked v).inter_eq e⟩) fun ho hf =>
      hN ho hf (hκ.isLink_planeLink hK hKκ ho hf)
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, (mul_pos hε Real.pi_div_two_pos).trans_le (hεQ q (.inr (.inl hq))),
      congrArg Ψ (overGraph_shadow q)⟩
  · obtain ⟨q, rfl⟩ := hQ (hUQ hy)
    exact mem_image_of_mem Ψ (.inl (hUQ hy))
  · show Disjoint (range (Ψ ∘ l e)) (range (Ψ ∘ l e'))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hi).2 (hd h)
  · obtain ⟨v, u, h1, h2, h3⟩ := hlH e p
    exact ⟨v, u, congrArg Ψ h1, h2, fun hp => (h3 hp).imp_right (congrArg Ψ)⟩

/-- A disc under a chart does not separate the plane. -/
private theorem isOpen_and_isPreconnected {α : Type*} {p : Option α}
    {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hβ : ∀ e ∈ p, IsColumnChart β) :
    IsOpen {z : ℂ | ∀ e ∈ p,
        Complex.orthonormalBasisOneI.repr z ∉ planeChart β '' closedBall 0 2} ∧
      IsPreconnected {z : ℂ | ∀ e ∈ p,
        Complex.orthonormalBasisOneI.repr z ∉ planeChart β '' closedBall 0 2} := by
  cases p with
  | none => simpa using isPreconnected_univ
  | some e =>
    have hβ := hβ e rfl
    set ρ := Complex.orthonormalBasisOneI.repr
    have h1 : ContinuousOn (fun x => ρ.symm (planeChart β x)) (closedBall 0 2) :=
      (ρ.symm.continuous.comp hβ.contDiff_planeChart.continuous).continuousOn
    have h2 := (isCompact_closedBall (0 : ℝ × ℝ) 2).image_of_continuousOn h1
    have h3 : {z : ℂ | ∀ e' ∈ some e, ρ z ∉ planeChart β '' closedBall 0 2} =
        ((fun x => ρ.symm (planeChart β x)) '' closedBall 0 2)ᶜ := by
      ext z
      simp [ρ.symm_apply_eq]
    rw [h3]
    exact ⟨h2.isClosed.isOpen_compl, (Jordan.isLogTrivial_image (isCompact_closedBall _ _)
      (convex_closedBall _ _) h1 (ρ.symm.injective.comp
        hβ.injective_planeChart).injOn).isPreconnected_compl h2⟩

/-- **Tubes to the loop beside a diagram**, if such tubes act and the groups of unlinks are known.
The diagram lies on the graph of a function `H`.  The loop `L₁`, the disk across it and the closed
set `Q` lie over a slab around this graph.  If the chart `β` shows the loop beside an arc, then the
tube from this arc contains the saddle in `β`. -/
theorem SaddleCube.IsPlanarAt.exists_planeTubes {N : ℕ} {X : SaddleCube N} {P : PD}
    {C : PlanarCube P.addLoop (Sum.inr (Fin.last _))} {c : P.Crossing → Fin N}
    {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {Φ} (hX : X.IsPlanarAt C c w Φ)
    {p : Option P.mirror.Edge} {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hβ : ∀ e ∈ p, C.IsLoopBall e β) :
    ∃ (L₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (K O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ v, C.circle v (Sum.inr (Fin.last _)) = L₁) ∧
      K = Φ ∘ Knot.stereoInv '' (L₁ ∪ crossDisk C.strand '' sphere 0 1) ∧
      IsOpen O ∧ Φ ∘ Knot.stereoInv ∘ crossDisk C.strand '' closedBall 0 1 ⊆ O ∧
      ∀ Q ⊆ O, IsClosed Q →
        ∃ (H : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ)
          (κ : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (g : ℂ → ℝ)
          (b : P.Crossing → ℂ → ℝ) (o : ℝ) (V : P.mirror.Edge → Set ℂ) (W : P.Crossing → Set ℂ),
          ContDiff ℝ ∞ H ∧ 0 < ε ∧
          (∀ q ∈ L₁ ∪ crossDisk C.strand '' closedBall 0 1,
            ε * (Real.pi / 2) ≤ q 2 - H (vertProj q)) ∧
          κ = Φ ∘ Knot.stereoInv ∘ slab H ε ∧ IsChartOff Q κ ∧ X.IsShownBy c w K g b κ ∧ o ≠ 0 ∧
          IsPlaneResolution (fun _ => o) P V (fun e => {z ∈ V e | g z = 0})
            (fun v => saddlePicture g b (resolutionTime v)) W ∧
          ∀ {U L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {T : LinkGroups U L₀}
            {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {v : P.Crossing → Fin 2}, U ⊆ Q →
            IsLink U L₀ (X.link (w (raise _ v))).link.carrier →
            T.HasTubes part (Φ ∘ Knot.stereoInv '' L₁) →
            (∀ {o f : ℂ → ℝ}, (∀ᶠ z in cocompact ℂ, o z ≠ 0) → IsPicture o f →
              IsLink U L₀ (planeLink κ K (f ⁻¹' {0})) →
                Nonempty (T.Group (planeLink κ K (f ⁻¹' {0})) ≃+
                  (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ))) →
            ∃ 𝒯 : PlaneTubes T part K κ V fun e => {z ∈ V e | g z = 0},
              ∀ e ∈ p, IsSaddleBand (Φ ∘ Knot.stereoInv ∘ β) (𝒯.column e) := by
  obtain ⟨L₁, m, K, A, D, c', σ, h, hA, hAC, hL₁, hL, hst, hD⟩ :=
    C.exists_isColouredSystem_of_addLoop
  obtain ⟨G, H₀, hG⟩ := h.exists_isPlaneBase
  obtain ⟨r, o, ho, hr⟩ := hG.exists_far
  obtain ⟨M, W, hM, hM0, hMz, hV⟩ :=
    hG.exists_isPlaneResolution (P := P) h (fun x hx => (hr x hx).1) hA
  set Ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Φ ∘ Knot.stereoInv
  have hΨ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Ψ := fun x =>
    (Manifold.isLocalDiffeomorph_stereoInv x).comp _ _ (Φ.isLocalDiffeomorph _)
  have hi : Injective Ψ := Φ.injective.comp Knot.stereoInv_injective
  have hΨe : IsOpenEmbedding Ψ :=
    .of_continuous_injective_isOpenMap hΨ.contMDiff.continuous hi hΨ.isOpenMap
  set ψ := C.strand
  have hψ : IsColumnChart ψ := C.isStrandChart.toIsColumnChart
  have hψc : Continuous ψ := hψ.isOrientedBall.1.continuous
  have hL₁c : IsCompact L₁ := hL₁ 0 ▸ Knot.Link.isCompact_range_component _ _
  set R := crossDisk ψ '' sphere 0 1
  set B := crossDisk ψ '' closedBall 0 1
  have hRB : R ⊆ B := image_mono sphere_subset_closedBall
  have hBc : IsCompact B := (isCompact_closedBall 0 1).image (hψc.comp (by fun_prop))
  have hRc : IsCompact R := (isCompact_sphere 0 1).image (hψc.comp (by fun_prop))
  -- the columns go up to this point of the loop
  set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  have hBw : ∀ q ∈ B, shadow q ≠ shadow (ψ q₀) := by
    rintro _ ⟨z, -, rfl⟩ h
    exact zero_ne_one (hψ.shadow_eq_iff.1 h).1
  -- they do not stand over the disc under the chart `β`
  set ρ := Complex.orthonormalBasisOneI.repr
  set O₂ : Set ℂ := {z | ∀ e ∈ p, ρ z ∉ planeChart β '' closedBall 0 2}
  obtain ⟨hO₂, hO₂'⟩ : IsOpen O₂ ∧ IsPreconnected O₂ :=
    isOpen_and_isPreconnected fun e he => (hβ e he).toIsColumnChart
  have hO₂β {q} (h1 : |q 1| ≤ 1) (h2 : |q 2| ≤ 1) : shadow (ψ q) ∈ O₂ := by
    rintro e he ⟨x, hx, h3⟩
    have h4 := (le_abs_self _).trans ((norm_snd_le x).trans (mem_closedBall_zero_iff.1 hx))
    refine (hβ e he).vertProj_ne (q := !₂[0, x.1, x.2]) h4 h1 h2 ?_
    rw [(hβ e he).vertProj_apply]
    exact h3.trans (ρ.apply_symm_apply _)
  have hBO₂ : ∀ q ∈ B, shadow q ∈ O₂ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hO₂β (by simp) ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
  have hxO₂ (e : P.mirror.Edge) : shadow (C.corners.point (Sum.map id Fin.castSucc e)) ∈ O₂ := by
    rintro e' he' ⟨x, -, h3⟩
    obtain ⟨r, hr⟩ := (hβ e' he').exists_eq_apply (h3.trans (ρ.apply_symm_apply _)).symm
    exact (hβ e' he').point_notMem e ⟨_, hr.symm⟩
  set O₁ : Set (EuclideanSpace ℝ (Fin 3)) := {q | (∀ j s, D j s ≠ vertProj q) ∧
    vertProj q ∉ ⋃ i, planeChart (C.chart i) '' closedBall 0 2}
  have hO₁ : IsOpen O₁ := by
    have h1 := ((isClosed_diagram D).union h.isClosed_iUnion_planeChart).isOpen_compl.preimage
      vertProjL.continuous
    convert h1 using 1
    ext q
    simp only [O₁, mem_ofPred, mem_preimage, mem_compl_iff, mem_union, not_or, vertProjL_apply]
    refine and_congr_left' ?_
    push Not
    rfl
  have hDO : L₁ ∪ B ⊆ O₁ := fun q hq => ⟨(hD q hq).1, fun h1 => by
    obtain ⟨i, h1⟩ := mem_iUnion.1 h1
    exact (hD q hq).2 i (image_subset_range _ _ h1)⟩
  refine ⟨L₁, _, Ψ '' (O₁ ∩ shadow ⁻¹' (O₂ ∩ {shadow (ψ q₀)}ᶜ)), hL₁, rfl, hΨ.isOpenMap _
    (hO₁.inter ((hO₂.inter isOpen_compl_singleton).preimage continuous_shadow)), ?_,
    fun Q hQO hQc => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : crossDisk ψ z ∈ B := mem_image_of_mem _ hz
    exact mem_image_of_mem Ψ ⟨hDO (.inr h1), hBO₂ _ h1, hBw _ h1⟩
  -- the graph, under the given set
  have hQ' (q) (hq : q ∈ Ψ ⁻¹' Q) := hi.mem_set_image.1 (hQO hq)
  have hQr : Q ⊆ range Ψ := hQO.trans (image_subset_range _ _)
  have hQ'c : IsCompact (Ψ ⁻¹' Q) := (hΨe.isInducing.isCompact_preimage_iff hQr).2 hQc.isCompact
  have hQBc : IsCompact (L₁ ∪ (Ψ ⁻¹' Q ∪ B)) := hL₁c.union (hQ'c.union hBc)
  have hQBO : L₁ ∪ (Ψ ⁻¹' Q ∪ B) ⊆ O₁ := union_subset (fun q hq => hDO (.inl hq))
    (union_subset (fun q hq => (hQ' q hq).1) fun q hq => hDO (.inr hq))
  obtain ⟨H₁, hU₁, hlt⟩ :=
    hG.exists_forall_lt h hQBc (fun q hq => (hQBO hq).1) fun q hq => (hQBO hq).2
  obtain ⟨δ, hδ, hδQ⟩ := hQBc.exists_forall_le' (f := fun q => q 2 - H₁ (vertProj q))
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.sub
      (hU₁.contDiff_height.continuous.comp vertProjL.continuous)).continuousOn
    fun q hq => sub_pos.2 (hlt q hq)
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, ε * (Real.pi / 2) = δ :=
    ⟨δ / (Real.pi / 2), div_pos hδ Real.pi_div_two_pos, div_mul_cancel₀ _ Real.pi_div_two_pos.ne'⟩
  set g : ℂ → ℝ := fun z => G (ρ z)
  set b : P.Crossing → ℂ → ℝ := fun i z => planeBend (C.chart i) (σ i) (ρ z)
  simp only [edgeTime_vertexIndex] at hV hMz
  -- the column at the loop
  obtain ⟨H, hU, hδQ, hcol⟩ : ∃ H, IsPlaneBase D K c' C.chart σ G H ∧
      (∀ q ∈ L₁ ∪ (Ψ ⁻¹' Q ∪ B), ε * (Real.pi / 2) ≤ q 2 - H (vertProj q)) ∧
      ∀ e ∈ p, ∃ V l, IsOpen V ∧ V ⊆ M e \ O₂ ∧
        IsColumn (Ψ ⁻¹' Q ∪ R) L₁ (overGraph H) V {z ∈ V | g z = 0} l ∧
        (∀ p, ∃ v ∈ V, ∃ u, l p = overGraph H (v, u) ∧ (0 < u ↔ 0 < p.2) ∧
          (p.2 ≤ 0 → -(ε * (Real.pi / 4)) < u ∧ l (p.1, 0) = overGraph H (v, 0))) ∧
        IsSaddleBand β l := by
    cases p with
    | none => exact ⟨H₁, hU₁, hδQ, fun e he => (Option.not_mem_none e he).elim⟩
    | some e =>
      have hQβ : ∀ q ∈ Ψ ⁻¹' Q ∪ B, vertProj q ∉ planeChart β '' closedBall 0 2 := fun q hq h1 =>
        (hq.elim (fun hq => (hQ' q hq).2.1) (hBO₂ q)) e rfl
          (mem_of_eq_of_mem (ρ.apply_symm_apply _) h1)
      obtain ⟨H, V, l, hU, hδQ, hVo, hVz, hl, hlH, hlβ⟩ := (hβ e rfl).exists_isColumn h hL₁ hL
        (fun q hq => (hD q (.inl hq)).1) hU₁ (hQ'c.union hBc) hQβ hδ hδQ
      refine ⟨H, hU, hδQ, fun e' he' => ⟨V, l, hVo, fun z hz =>
        ⟨?_, fun h1 => h1 e rfl (hVz z hz).1⟩,
        { hl with disjoint := hl.disjoint.mono_right (union_subset_union_right _ hRB) },
        fun q => ?_, hlβ⟩⟩
      · obtain rfl : e = e' := Option.some_injective _ he'
        have hb (i) : planeBend (C.chart i) (σ i) (ρ z) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun h1 => ?_
          obtain ⟨x, -, hx⟩ := (hVz z hz).1
          obtain ⟨y, -, hy⟩ := (h.isChartSystem.isCrossingChart i).exists_of_mem_tsupport _ h1
          obtain ⟨r, hr⟩ := (h.isChartSystem.isCrossingChart i).exists_eq_apply (hx.trans hy.symm)
          exact disjoint_left.1 ((hβ e rfl).disjoint_range i) ⟨_, rfl⟩ ⟨_, hr.symm⟩
        refine (hMz e z).2 fun v => ⟨add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_), fun h1 => ?_⟩
        · exact mul_eq_zero_of_right _ (hb i)
        · exact hAC v e ▸ (hVz z hz).2 h1 v
      · obtain ⟨v, hv, u, h1, h2, h3⟩ := hlH q
        exact ⟨v, hv, u, h1, h2, fun h4 => (h3 h4).imp_left fun h5 => by
          linarith [mul_pos hε Real.pi_pos]⟩
  have hH : ContDiff ℝ ∞ H := hU.contDiff_height
  have hεR : ∀ q ∈ L₁ ∪ (Ψ ⁻¹' Q ∪ R), ε * (Real.pi / 2) ≤ q 2 - H (vertProj q) := fun q hq =>
    hδQ q (union_subset_union_right _ (union_subset_union_right _ hRB) hq)
  have hs := hX.isShownBy h hL hU hε.ne' fun p hp => slab_notMem hε hεR p (hp.imp_right .inr)
  -- the other columns
  have hg0 (e : P.mirror.Edge) :
      g (shadow (C.corners.point (Sum.map id Fin.castSucc e))) = 0 :=
    (congrArg G (ρ.apply_symm_apply _)).trans (hM0 e)
  have hf := (hV (fun e => interior (M e)) (fun e => isOpen_interior) (fun e => interior_subset)
    fun e => ⟨_, mem_interior_iff_mem_nhds.2 (hM e), hg0 e⟩).isPicture 0
  have hfg (e : P.mirror.Edge) {z : ℂ} (hz : z ∈ M e) :
      saddlePicture g b (resolutionTime 0) z = g z := ((hMz e z).1 hz 0).1
  have hAq : ∀ q ∈ Ψ ⁻¹' Q ∪ R, shadow q ≠ shadow (ψ q₀) := fun q hq =>
    hq.elim (fun hq => (hQ' q hq).2.2) fun hq => hBw q (hRB hq)
  obtain ⟨V', l', hV', hl', hd, hlH'⟩ := hψ.exists_isColumn hH hst (hQ'c.union hRc) (q₀ := q₀) rfl
    hAq hε hεR hO₂ hO₂' (hO₂β (by simp [q₀]) (by simp [q₀])) hxO₂ hf.contDiff
    (fun e => (hfg e (mem_of_mem_nhds (hM e))).trans (hg0 e)) (fun z => hf.fderiv_ne_zero) hM
  have hVS (e) : saddlePicture g b (resolutionTime 0) ⁻¹' {0} ∩ V' e = {z ∈ V' e | g z = 0} := by
    ext z
    exact ⟨fun h => ⟨h.2, (hfg e ((hV' e).2.1 h.2)).symm.trans h.1⟩,
      fun h => ⟨(hfg e ((hV' e).2.1 h.1)).trans h.2, h.1⟩⟩
  have hall (e : P.mirror.Edge) : ∃ V l, IsOpen V ∧ V ⊆ M e ∧
      IsColumn (Ψ ⁻¹' Q ∪ R) L₁ (overGraph H) V {z ∈ V | g z = 0} l ∧
      (∀ p, ∃ v u, l p = overGraph H (v, u) ∧ (0 < u ↔ 0 < p.2) ∧
        (p.2 ≤ 0 → -(ε * (Real.pi / 4)) < u ∧ l (p.1, 0) = overGraph H (v, 0))) ∧
      (∀ q, shadow (l q) ∈ O₂ ↔ e ∉ p) ∧ (e ∈ p → IsSaddleBand β l) ∧ (e ∉ p → l = l' e) := by
    by_cases he : e ∈ p
    · obtain ⟨V, l, h1, h2, h3, h4, h5⟩ := hcol e he
      refine ⟨V, l, h1, fun z hz => (h2 hz).1, h3, fun q => ?_, fun q => ?_, fun _ => h5,
        fun h => (h he).elim⟩
      · obtain ⟨v, -, h6⟩ := h4 q
        exact ⟨v, h6⟩
      · obtain ⟨v, hv, u, h6, -⟩ := h4 q
        rw [h6, shadow_overGraph]
        exact iff_of_false (h2 hv).2 (not_not.2 he)
    · refine ⟨V' e, l' e, (hV' e).1, (hV' e).2.1, hVS e ▸ hl' e, fun q => ?_, fun q => ?_,
        fun h => (he h).elim, fun _ => rfl⟩
      · obtain ⟨v, -, h6⟩ := hlH' e q
        exact ⟨v, h6⟩
      · obtain ⟨v, hv, u, h6, -⟩ := hlH' e q
        rw [h6, shadow_overGraph]
        exact iff_of_true hv he
  choose V l hVo hVM hl hlH hlO hlβ hl'' using hall
  have hres := hV V hVo hVM fun e => by
    obtain ⟨f, -, h1, -⟩ := (hl e).exists_eq
    exact ⟨f 0, h1.subset ⟨0, rfl, rfl⟩⟩
  have hdl : Pairwise fun e e' => Disjoint (range (l e)) (range (l e')) := fun e e' hee' => by
    by_cases he : e ∈ p ↔ e' ∈ p
    · have h1 (h : e ∈ p) : False := hee' (Option.mem_unique h (he.1 h))
      show Disjoint (range (l e)) (range (l e'))
      rw [hl'' e h1, hl'' e' (he.not.1 h1)]
      exact hd hee'
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨q', h⟩
      exact he (not_iff_not.1 ((hlO e q).symm.trans (h ▸ hlO e' q')))
  refine ⟨H, ε, _, g, b, o, V, W, hH, hε, fun q hq => hδQ q (hq.imp_right .inr), rfl,
    isChartOff_slab hΨ hi hH hε fun q hq => hεR q (.inr (.inl hq)), hs, ho, hres,
    fun {U' L₀ T part v} hUQ hLv hT hN => ?_⟩
  obtain ⟨𝒯, h𝒯⟩ := hs.exists_planeTubes hΨ hi hL₁c hRc hH hε hQr
    (fun q hq => hεR q (or_left_comm.1 hq)) ho hres hl hdl hlH hUQ hLv hT hN
  refine ⟨𝒯, fun e he => ?_⟩
  obtain ⟨f, hf, h1⟩ := hlβ e he
  rw [h𝒯]
  exact ⟨f, hf, fun q => (h1 q).imp fun r h => h.imp_left (congrArg Ψ)⟩

end FurtherProofs.SingularCube
