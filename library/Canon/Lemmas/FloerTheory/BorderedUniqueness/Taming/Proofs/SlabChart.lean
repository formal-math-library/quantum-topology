/-
Slabs at null circles in the boundary of a compact three-manifold.
-/
import Canon.Bridge.Proofs.KneserMilnor.SideModel
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.Fibration.Proofs.SmoothStrips

/-!
# Slabs at null circles of the boundary

A circle with an annulus about it in the boundary of a compact topological three-manifold that
bounds a singular disc there is the middle rim of a slab: an open copy of the closed disc times
the line that meets the boundary in its rims, these as near the circle as wished.

Route: the manifold is a compact side, the annulus is smoothed by a homeomorphism of the side, and
the loop theorem gives a meridian chart, thinned and pulled back.

## Main result

* `FloerTheory.BorderedUniqueness.exists_slabChart`
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- In a chart in which a compact side is the upper half the edge lies at height zero. -/
theorem halfChart_eq_zero (hs : Canon.Chartwise.IsCompactSide h)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (he : ∀ y ∈ e.source, 0 ≤ h y ↔ 0 ≤ e y 0) {y : N} (hy : y ∈ e.source) (h0 : h y = 0) :
    e y 0 = 0 := by
  refine le_antisymm (not_lt.1 fun hpos => ?_) ((he y hy).1 h0.ge)
  have hmem : y ∈ interior {x | 0 ≤ h x} := mem_interior.2 ⟨e.source ∩ e ⁻¹' {v | 0 < v 0},
    fun x hx => (he x hx.1).2 hx.2.le,
    e.continuousOn.isOpen_inter_preimage e.open_source
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)), hy, hpos⟩
  rw [hs.interior_eq] at hmem
  exact (ne_of_gt hmem) h0

/-- **A slab at a null circle.** -/
theorem exists_slabChart {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hX : TopManifold.IsTopologicalManifold 3 X) {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R)
    {β : ℂ → X} (hc : ContinuousOn β {z | ‖z‖ ∈ Ioo r R}) (hi : InjOn β {z | ‖z‖ ∈ Ioo r R})
    (hb : MapsTo β {z | ‖z‖ ∈ Ioo r R} (TopManifold.boundary 3 X))
    (D : C(closedBall (0 : ℂ) 1, X))
    (hD : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → D z = β z)
    {O : Set X} (hO : IsOpen O) (hβO : β '' sphere 0 1 ⊆ O) :
    ∃ E : closedBall (0 : ℂ) 1 × ℝ → X, IsOpenEmbedding E ∧
      (∀ p, E p ∈ TopManifold.boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1) ∧
      (∀ p, ‖(p.1 : ℂ)‖ = 1 → E p ∈ O) ∧
      E '' {p | ‖(p.1 : ℂ)‖ = 1 ∧ p.2 = 0} = β '' sphere 0 1 := by
  classical
  obtain ⟨N, _, _, _, _, _, h, hs, -, Φ, hΦ₀⟩ := KneserMilnor.exists_compactSideModel hX.toOther
  have hΦ : ∀ x, h (Φ x) = 0 ↔ x ∈ TopManifold.boundary 3 X := fun x =>
    hX.boundary_eq_other ▸ hΦ₀ x
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hs.exists_sideManifold
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hs.isCompact
  have hB : ∀ x : {x // 0 ≤ h x}, x ∈ (𝓡∂ 3).boundary {x // 0 ≤ h x} ↔ h x = 0 := fun x => by
    rw [← Canon.manifoldBoundary_eq_boundary, hbd]
    rfl
  set A : Set ℂ := {z | ‖z‖ ∈ Ioo r R}
  set K : Set ℂ := {z | ‖z‖ ∈ Icc ((1 + r) / 2) ((1 + R) / 2)}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) ((1 + R) / 2)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hKA : K ⊆ A := fun z hz =>
    ⟨by linarith [hz.1], lt_of_le_of_lt hz.2 (add_div_two_lt_right.2 hR)⟩
  obtain ⟨G, O', W', q, hG, hprop⟩ := Manifold3.exists_homeomorph_smooth_strips
    (X := {x // 0 ≤ h x}) (D := A) (isOpen_Ioo.preimage continuous_norm) hK hKA
    (fun _ : Unit => fun z => Φ (β z))
    (fun _ => Φ.continuous.comp_continuousOn hc) (fun _ => Φ.injective.comp_injOn hi)
    (fun _ z hz => (hB _).2 ((hΦ _).2 (hb hz))) (fun i j hij => absurd rfl hij)
  obtain ⟨hO'A, hO'o, hKO', hWo, -, hGe, hq, hqO, hqinv, -, -⟩ := hprop ()
  have hGb : ∀ x : X, h (G (Φ x)) = 0 ↔ x ∈ TopManifold.boundary 3 X := fun x => by
    rw [← hB, hG, hB, hΦ]
  set A' : Set ℂ := {z | ‖z‖ ∈ Ioo ((1 + r) / 2) ((1 + R) / 2)}
  have hA'K : A' ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  let a : ℂ → N := fun z => (G (Φ (β z)) : N)
  have ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a A' :=
    (hval.comp_contMDiffOn hGe).mono fun z hz => hKO' (hA'K hz)
  have hainj : InjOn a A' := fun z hz w hw e => hi (hKA (hA'K hz)) (hKA (hA'K hw))
    (Φ.injective (G.injective (Subtype.ext e)))
  have ha0 : ∀ z, z ∈ A' → h (a z) = 0 := fun z hz => (hGb _).2 (hb (hKA (hA'K hz)))
  have hleft : ∀ z : ℂ, z ∈ A' → ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (a z) ∧ ∀ᶠ v in 𝓝 z, P (a v) = v := by
    intro z hz
    set y₀ : {x // 0 ≤ h x} := G (Φ (β z))
    obtain ⟨e', hye, he', he'', hhalf⟩ := hs.exists_halfChart y₀.2
    let rt : N → {x // 0 ≤ h x} := fun x => if hx : 0 ≤ h x then ⟨x, hx⟩ else y₀
    have hrt : ∀ x : {x // 0 ≤ h x}, rt x = x := fun x => dif_pos x.2
    let flat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
      y - y 0 • EuclideanSpace.single 0 1
    have hproj : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y 0 :=
      contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))
    have hflat : ContDiff ℝ ∞ flat := contDiff_id.sub (hproj.smul contDiff_const)
    have hflat0 : ∀ y, flat y 0 = 0 := fun y => by simp [flat]
    have hfix : ∀ y, y 0 = 0 → flat y = y := fun y hy => by simp [flat, hy]
    have hye0 : e' y₀ 0 = 0 := halfChart_eq_zero hs hhalf hye (ha0 z hz)
    set V : Set N := e'.source ∩ (fun y => flat (e' y)) ⁻¹' e'.target
    have hV : IsOpen V := (hflat.continuous.comp_continuousOn e'.continuousOn).isOpen_inter_preimage
      e'.open_source e'.open_target
    have hyV : (y₀ : N) ∈ V :=
      ⟨hye, by show flat (e' y₀) ∈ e'.target; rw [hfix _ hye0]; exact e'.map_source hye⟩
    let f : N → N := fun y => e'.symm (flat (e' y))
    have hfy : f y₀ = y₀ := by
      show e'.symm (flat (e' y₀)) = _
      rw [hfix _ hye0, e'.left_inv hye]
    have hmap : MapsTo f V {x | 0 ≤ h x} := fun y hy => by
      show 0 ≤ h (f y)
      rw [hhalf _ (e'.map_target hy.2), e'.right_inv hy.2, hflat0]
    have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f V :=
      he''.comp ((hflat.contMDiff.comp_contMDiffOn he').mono inter_subset_left) fun y hy => hy.2
    have hrf : ContMDiffAt (𝓡 3) (𝓡∂ 3) ∞ (rt ∘ f) (y₀ : N) :=
      (((hinv rt hrt).comp hf hmap).contMDiffAt (hV.mem_nhds hyV))
    have hyW : y₀ ∈ W' () := (hqinv z (hKO' (hA'K hz))).1
    refine ⟨q () ∘ rt ∘ f, ContMDiffAt.comp _ ?_ hrf, ?_⟩
    · show ContMDiffAt _ _ _ (q ()) (rt (f y₀))
      rw [hfy, hrt]
      exact hq.contMDiffAt (hWo.mem_nhds hyW)
    · have hcont : ContinuousAt a z :=
        (ha.continuousOn.continuousAt ((isOpen_Ioo.preimage continuous_norm).mem_nhds hz))
      filter_upwards [(isOpen_Ioo.preimage continuous_norm).mem_nhds hz,
        hcont.eventually_mem (e'.open_source.mem_nhds hye)] with v hv hve
      have h0 := halfChart_eq_zero hs hhalf hve (ha0 v hv)
      show q () (rt (e'.symm (flat (e' (a v))))) = v
      rw [hfix _ h0, e'.left_inv hve, show rt (a v) = G (Φ (β v)) from hrt _]
      exact (hqinv v (hKO' (hA'K hv))).2
  -- the disc
  let F : ℂ → N := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then (G (Φ (D ⟨z, hz⟩)) : N) else a 1
  have hF : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp
      (G.continuous.comp (Φ.continuous.comp D.continuous))).congr fun z => ?_
    simp [F, Set.domRestrict, z.2, -mem_closedBall]
  have hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ h (F z) := fun z hz => by
    simp only [F, dif_pos hz]
    exact (G (Φ (D ⟨z, hz⟩))).2
  have hF1 : ∀ z : ℂ, ‖z‖ = 1 → F z = a z := fun z hz => by
    simp only [F, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
    exact congrArg (fun x => (G (Φ x) : N)) (hD ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz)
  obtain ⟨e, -, -, hdisc, hsign, hrim⟩ := Canon.Chartwise.exists_meridianChart_of_isCompact_zeros
    hs.contMDiff hs.regular hs.isCompact_zeros (a := a) (r := (1 + r) / 2) (R := (1 + R) / 2)
    (div_pos (add_pos zero_lt_one hr) zero_lt_two) (by linarith) (left_lt_add_div_two.2 hR) ha hainj
        hleft ha0 hF hF0 hF1
  have hside : ∀ p ∈ e.source, (0 ≤ h (e p) ↔ ‖p.1‖ ≤ 1) := fun p hp => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hsign p hp).1, eq_comm, (hsign p hp).2]
  -- thinning
  obtain ⟨V, hV, hVO⟩ := isOpen_induced_iff.1 ((G.isOpenMap.comp Φ.isOpenMap) O hO)
  have hU : IsOpen ((e.source ∩ e ⁻¹' V) ∪ e.source ∩ {p : ℂ × ℝ | ‖p.1‖ ≠ 1}) :=
    (e.continuousOn.isOpen_inter_preimage e.open_source hV).union
      (e.open_source.inter (isOpen_ne.preimage (continuous_norm.comp continuous_fst)))
  obtain ⟨τ, hτ, hslab⟩ := Canon.Chartwise.exists_slab_subset hU fun p hp => by
    by_cases hp1 : ‖p.1‖ = 1
    · refine Or.inl ⟨hdisc hp, ?_⟩
      obtain ⟨w, hw, hwe⟩ := hrim.le ⟨p.1, mem_sphere_zero_iff_norm.2 hp1, rfl⟩
      rw [mem_preimage, show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp.2]
      show (fun z => e (z, 0)) p.1 ∈ V
      rw [← hwe]
      exact hVO.ge ⟨β w, hβO (mem_image_of_mem β hw), rfl⟩
    · exact Or.inr ⟨hdisc hp, hp1⟩
  have hslabsrc : Canon.Chartwise.slab τ ⊆ e.source :=
    (hslab τ le_rfl).trans (union_subset inter_subset_left inter_subset_left)
  let φ : ℝ → ℝ := fun t => τ * OpenPartialHomeomorph.univUnitBall t
  have hφ : IsOpenEmbedding φ := (Homeomorph.mulLeft₀ τ hτ.ne').isOpenEmbedding.comp
    (OpenPartialHomeomorph.isOpenEmbedding _ OpenPartialHomeomorph.univUnitBall_source)
  have hφr : range φ = Ioo (-τ) τ := by
    show range ((fun t => τ * t) ∘ (OpenPartialHomeomorph.univUnitBall : ℝ → ℝ)) = _
    rw [range_comp, ← image_univ, ← OpenPartialHomeomorph.univUnitBall_source (E := ℝ),
      OpenPartialHomeomorph.image_source_eq_target, OpenPartialHomeomorph.univUnitBall_target,
      Real.ball_eq_Ioo, zero_sub, zero_add, image_mul_left_Ioo hτ, mul_neg, mul_one]
  let w : closedBall (0 : ℂ) 1 × ℝ → ℂ × ℝ := fun p => ((p.1 : ℂ), φ p.2)
  have hw : IsEmbedding w := IsEmbedding.subtypeVal.prodMap hφ.isEmbedding
  have hwslab : ∀ p, w p ∈ Canon.Chartwise.slab τ := fun p =>
    ⟨mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 p.1.2).trans
        (le_add_of_nonneg_right hτ.le)),
      Ioo_subset_Icc_self (hφr.le (mem_range_self p.2))⟩
  have hwsrc : ∀ p, w p ∈ e.source := fun p => hslabsrc (hwslab p)
  let E₀ : closedBall (0 : ℂ) 1 × ℝ → {x // 0 ≤ h x} := fun p =>
    ⟨e (w p), (hside _ (hwsrc p)).2 (mem_closedBall_zero_iff.1 p.1.2)⟩
  have hE₀ : IsOpenEmbedding E₀ := by
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk
      (e.continuousOn.comp_continuous hw.continuous hwsrc) _) continuous_subtype_val
      (e.isOpenEmbedding_restrict.isEmbedding.comp (hw.codRestrict _ hwsrc)), ?_⟩
    have : range E₀ = Subtype.val ⁻¹'
        (e '' (e.source ∩ (ball 0 (1 + τ) ×ˢ Ioo (-τ) τ))) := by
      ext x
      refine ⟨fun ⟨p, hp⟩ => ⟨w p, ⟨hwsrc p, mem_ball_zero_iff.2 ?_,
        hφr.le (mem_range_self p.2)⟩, congrArg Subtype.val hp⟩, ?_⟩
      · exact (mem_closedBall_zero_iff.1 p.1.2).trans_lt (lt_add_of_pos_right 1 hτ)
      · rintro ⟨⟨z, t⟩, ⟨hzt, -, ht⟩, hx⟩
        obtain ⟨s, rfl⟩ := hφr.ge ht
        exact ⟨(⟨z, mem_closedBall_zero_iff.2 ((hside _ hzt).1 (hx ▸ x.2))⟩, s), Subtype.ext hx⟩
    rw [this]
    exact (e.isOpen_image_of_subset_source (e.open_source.inter (isOpen_ball.prod isOpen_Ioo))
      inter_subset_left).preimage continuous_subtype_val
  let E : closedBall (0 : ℂ) 1 × ℝ → X := fun p => Φ.symm (G.symm (E₀ p))
  have hGE : ∀ p, G (Φ (E p)) = E₀ p := fun p => by simp [E]
  refine ⟨E, Φ.symm.isOpenEmbedding.comp (G.symm.isOpenEmbedding.comp hE₀), fun p => ?_,
    fun p hp => ?_, Subset.antisymm ?_ ?_⟩
  · rw [← hGb, hGE]
    exact (hsign _ (hwsrc p)).2
  · rcases hslab τ le_rfl (hwslab p) with h1 | h1
    · obtain ⟨x, hx, hxe⟩ := hVO.le (show (E₀ p : {x // 0 ≤ h x}) ∈ Subtype.val ⁻¹' V from h1.2)
      rwa [show E p = x by simp [E, ← hxe]]
    · exact absurd hp h1.2
  · rintro _ ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
    obtain ⟨v, hv, hve⟩ := hrim.le ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    refine ⟨v, hv, Φ.injective (G.injective (Subtype.ext ?_))⟩
    rw [hGE]
    simpa [E₀, w, φ] using hve
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz, hze⟩ := hrim.ge (mem_image_of_mem a hv)
    refine ⟨(⟨z, sphere_subset_closedBall hz⟩, 0), ⟨mem_sphere_zero_iff_norm.1 hz, rfl⟩,
      Φ.injective (G.injective (Subtype.ext ?_))⟩
    rw [hGE]
    simpa [E₀, w, φ] using hze

end FloerTheory.BorderedUniqueness

end
