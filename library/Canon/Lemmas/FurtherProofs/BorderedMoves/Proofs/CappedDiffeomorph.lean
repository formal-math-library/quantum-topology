/-
A diffeomorphism of the capped surface which carries arcs to arcs and is trivial on loops.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CoreBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CappedTorus
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.CappedClasses
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.SpokeTurns
import Canon.Lemmas.FurtherProofs.BorderedMoves.RelativeSmoothing

/-!
# The diffeomorphism of the capped surface

Let two systems have the same circles and the same lower body.  The surface of the pointed matched
circle is parametrised along the arcs of either system to the capped surface, the two
parametrisations being equal at the puncture.  One followed by the inverse of the other carries
the arcs to the arcs and is a local diffeomorphism near them, so it may be smoothed elsewhere; as
the loops along the arcs generate, it acts trivially on the fundamental group.

## Main results

* `FurtherProofs.exists_capDiffeomorph`.
-/

open scoped Manifold ContDiff Topology Real unitInterval ComplexConjugate
open Set Filter Metric Function BorderedFloer BorderedFloer.PointedMatchedCircle FloerAnalysis
  FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness Sutured.Slides

noncomputable section

namespace FurtherProofs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The map to the capped surface is a local diffeomorphism off the circles. -/
theorem isLocalDiffeomorphAt_incl {A : AlphaSystem H} (C : Capping A.2.alpha) {x : H.Surface}
    (hx : x ∉ ⋃ i, range (A.2.alpha i)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ C.incl x := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    ((eventually_mem_nhds_iff.2 (C.isClosed_circles.isOpen_compl.mem_nhds hx)).mono fun _ hy =>
      C.contMDiffOn_incl.contMDiffAt hy) (bijective_mfderiv_incl C hx)

/-- A self-map of a space acts trivially on the fundamental group when it does so on loops that
generate it. -/
theorem mapOfEq_eq_self {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (θ : X ≃ₜ Y)
    {x₀ : X} {ι : Type*} {l : ι → Path x₀ x₀} (hl : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l i))) = ⊤) {g : C(Y, Y)}
    (hg : g (θ x₀) = θ x₀)
    (h : ∀ i, ((((l i).map θ.continuous).map g.continuous).cast hg.symm hg.symm).Homotopic
      ((l i).map θ.continuous)) (a : FundamentalGroup Y (θ x₀)) :
    FundamentalGroup.mapOfEq g hg a = a := by
  have hm : (FundamentalGroup.mapOfEq g hg).comp
      (FundamentalGroup.map (⟨θ, θ.continuous⟩ : C(X, Y)) x₀) =
        FundamentalGroup.map (⟨θ, θ.continuous⟩ : C(X, Y)) x₀ := by
    refine MonoidHom.eq_of_eqOn_dense hl ?_
    rintro _ ⟨i, rfl⟩
    exact (FundamentalGroup.mapOfEq_apply g hg _).trans (Path.Homotopic.Quotient.eq.2 (h i))
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  have h1 := DFunLike.congr_fun hm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((γ.map θ.symm.continuous).cast (θ.symm_apply_apply x₀).symm (θ.symm_apply_apply x₀).symm)))
  have h2 : FundamentalGroup.map (⟨θ, θ.continuous⟩ : C(X, Y)) x₀ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((γ.map θ.symm.continuous).cast
        (θ.symm_apply_apply x₀).symm (θ.symm_apply_apply x₀).symm))) =
        Path.Homotopic.Quotient.mk γ :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => θ.apply_symm_apply (γ t)))
  rwa [MonoidHom.comp_apply, h2] at h1

/-- **The diffeomorphism of the capped surface.** -/
theorem exists_capDiffeomorph (hk : 0 < k) (hang : ∀ q, H.angle q = -midAngle q)
    {A A' : AlphaSystem H} {e : Fin H.alphaCount ≃ Fin H.alphaCount}
    (he : ∀ i, range (A'.2.alpha i) = range (A.2.alpha (e i))) (hL : HaveSameLower A A')
    (C : Capping A.2.alpha) {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Q] [IsManifold (𝓡 2) ∞ Q]
    (Φ : C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Q) :
    _root_.Surface.IsOfType C.Surface k 0 0 ∧ ∃ g : Q ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q,
      (∀ᶠ y in 𝓝 (Φ (C.incl H.puncture)), g y = y) ∧
      (∀ i, g '' (Φ '' (C.incl '' range (A.2.arc i))) = Φ '' (C.incl '' range (A'.2.arc i))) ∧
      ∃ hp : g (Φ (C.incl H.puncture)) = Φ (C.incl H.puncture),
        ∀ a, FundamentalGroup.mapOfEq (g : C(Q, Q)) hp a = a := by
  have := C.compactSpace
  have := Baer.connectedSpace_capped A C
  have : Nonempty H.Surface := ⟨H.puncture⟩
  have hU : ⋃ i, range (A'.2.alpha i) = ⋃ i, range (A.2.alpha i) :=
    (iUnion_congr he).trans (e.surjective.iUnion_comp fun j => range (A.2.alpha j))
  have hsurj : ∀ i, ∃ p, Z.matching p = i := fun i => by
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [Z.card_fiber i]; norm_num :
      0 < (Finset.univ.filter fun x => Z.matching x = i).card)
    exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  choose foot hfoot using hsurj
  obtain ⟨ε, ⟨⟨O, f, hf⟩, O', f', hf'⟩, hε⟩ := (((exists_isSpokeGerm hang A hfoot).and
    (exists_isSpokeGerm hang A' hfoot)).and (Ioo_mem_nhdsGT (lt_min A.1.2.1 A'.1.2.1))).exists
  obtain ⟨g, hg⟩ := C.exists_isOfType
  have hgk := Baer.genus_capped_le A C hg
  have hf'U : MapsTo f' O' (⋃ i, range (A.2.alpha i))ᶜ := hU ▸ hf'.mapsTo
  have hcont := C.contMDiffOn_incl.continuousOn
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_of_radii Z hg hgk hf.isOpen hf.subset (f := C.incl ∘ f)
    (hcont.comp hf.continuousOn hf.mapsTo) (C.injOn_incl.comp hf.injOn hf.mapsTo)
  obtain ⟨ψ', hψ'⟩ := exists_homeomorph_of_radii Z hg hgk hf'.isOpen hf'.subset (f := C.incl ∘ f')
    (hcont.comp hf'.continuousOn hf'U) (C.injOn_incl.comp hf'.injOn hf'U)
  have hR : ∀ {x}, x ∈ Z.radii (1 / 2) → ψ x = C.incl (f x) := fun hx =>
    hψ.self_of_nhdsSet _ hx
  have hR' : ∀ {x}, x ∈ Z.radii (1 / 2) → ψ' x = C.incl (f' x) := fun hx =>
    hψ'.self_of_nhdsSet _ hx
  refine ⟨Z.isOfType_surface.of_homeomorph ψ, ?_⟩
  let θ : Z.Surface ≃ₜ Q := ψ.trans Φ.toHomeomorph
  let θ' : Z.Surface ≃ₜ Q := ψ'.trans Φ.toHomeomorph
  let b : Q ≃ₜ Q := θ.symm.trans θ'
  have hb : ∀ x, b (θ x) = θ' x := fun x => congrArg θ' (θ.symm_apply_apply x)
  have : CompactSpace Q := Φ.toHomeomorph.compactSpace
  have : T2Space Q := Φ.toHomeomorph.t2Space
  -- near the disc nothing moves
  have hdisc : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ∀ᶠ y in 𝓝 (θ (Z.planePoint z)), b y = y := by
    intro z hz
    have hn : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)
    have hmem : Z.planePoint z ∈ Z.radii (1 / 2) := Or.inl ⟨z, hz, rfl⟩
    have h1 := hψ.filter_mono (nhds_le_nhdsSet hmem)
    have h2 := hψ'.filter_mono (nhds_le_nhdsSet hmem)
    rw [← map_nhds_planePoint Z hn, eventually_map] at h1 h2
    rw [← θ.map_nhds_eq, ← map_nhds_planePoint Z hn, eventually_map, eventually_map]
    filter_upwards [h1, h2, hf.disc.filter_mono (nhds_le_nhdsSet hz),
      hf'.disc.filter_mono (nhds_le_nhdsSet hz)] with w h1 h2 h3 h4
    rw [hb]
    show Φ (ψ' _) = Φ (ψ _)
    rw [h1, h2, comp_apply, comp_apply, h3, h4]
  -- near the cores the map is regular
  have hreg : ∀ y ∈ θ '' Z.radii (1 / 2), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [radii_half] at hx
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 2) Q ∞).isLocalDiffeomorph _) ((hdisc z hz).mono fun y hy => hy.symm)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [Z.handleCore_eq (hfoot i)] at hi
    obtain ⟨⟨w, hwb⟩, ⟨hw0 : w.im = 0, hw : |w.re| ≤ _⟩, rfl⟩ := hi
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, (s : ℂ) = w := ⟨w.re, Complex.ext rfl hw0.symm⟩
    rw [Complex.ofReal_re] at hw
    obtain ⟨γ, S, hS, hSf⟩ := hf.core i s (abs_le.1 hw)
    obtain ⟨γ', S', hS', hSf'⟩ := hf'.core i s (abs_le.1 hw)
    have hmem : Z.sideMap (foot i) s ∈ Z.radii (1 / 2) := by
      rw [radii_half]
      exact Or.inr hx
    have h1 := hψ.filter_mono (nhds_le_nhdsSet hmem)
    have h2 := hψ'.filter_mono (nhds_le_nhdsSet hmem)
    rw [← map_nhds_sideMap Z _ hwb, eventually_map] at h1 h2
    have hSs : f (Z.sideMap (foot i) s) = S s := by
      simpa only [Complex.conj_ofReal] using hSf.self_of_nhds
    have hSs' : f' (Z.sideMap (foot i) s) = S' s := by
      simpa only [Complex.conj_ofReal] using hSf'.self_of_nhds
    have hj : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (Φ ∘ (C.incl ∘ S)) s :=
      (hS.isLocalDiffeomorphAt.comp (K := 𝓘(ℝ, ℂ)) (P := C.Surface) (isLocalDiffeomorphAt_incl C
        (hSs ▸ hf.mapsTo (hf.subset hmem)))).comp (K := 𝓡 2) (P := Q) (Φ.isLocalDiffeomorph _)
    have hj' : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (Φ ∘ (C.incl ∘ S')) s :=
      (hS'.isLocalDiffeomorphAt.comp (K := 𝓘(ℝ, ℂ)) (P := C.Surface) (isLocalDiffeomorphAt_incl C
        (hSs' ▸ hf'U (hf'.subset hmem)))).comp (K := 𝓡 2) (P := Q) (Φ.isLocalDiffeomorph _)
    have hθ : θ (Z.sideEmb (foot i) ⟨s, hwb⟩) = (Φ ∘ (C.incl ∘ S)) s :=
      congrArg Φ ((hR hmem).trans (congrArg C.incl hSs))
    rw [hθ]
    refine Manifold.isLocalDiffeomorphAt_of_comp_right hj
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hj' ?_)
    filter_upwards [(Complex.continuous_conj.tendsto' (s : ℂ) s (Complex.conj_ofReal s)).eventually
      ((h1.and h2).and (hSf.and hSf'))] with v ⟨⟨h1, h2⟩, h3, h4⟩
    rw [Complex.conj_conj] at h3 h4
    have h5 := hb (Z.sideMap (foot i) (conj v))
    have h6 : θ (Z.sideMap (foot i) (conj v)) = Φ (C.incl (S v)) :=
      congrArg Φ (h1.trans (congrArg C.incl h3))
    have h7 : θ' (Z.sideMap (foot i) (conj v)) = Φ (C.incl (S' v)) :=
      congrArg Φ (h2.trans (congrArg C.incl h4))
    rw [h6, h7] at h5
    exact h5.symm
  obtain ⟨g, hg⟩ := exists_diffeomorph_eventuallyEq b
    ((Z.isClosed_radii (by norm_num)).isCompact.image θ.continuous).isClosed hreg
  have hgR : ∀ {x}, x ∈ Z.radii (1 / 2) → g (θ x) = θ' x := fun hx =>
    (hg.self_of_nhdsSet _ ⟨_, hx, rfl⟩).trans (hb _)
  have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := mem_closedBall_self (by norm_num)
  have hz0 : Z.planePoint 0 ∈ Z.radii (1 / 2) := Or.inl ⟨0, hz, rfl⟩
  have hpu : H.endChart.symm (ε * conj (0 : ℂ)) = H.puncture := by
    rw [map_zero, mul_zero, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
  have h0 : f (Z.planePoint 0) = H.puncture := (hf.disc.self_of_nhdsSet 0 hz).trans hpu
  have h0' : f' (Z.planePoint 0) = H.puncture := (hf'.disc.self_of_nhdsSet 0 hz).trans hpu
  have hp₀ : θ (Z.planePoint 0) = Φ (C.incl H.puncture) :=
    congrArg Φ ((hR hz0).trans (congrArg C.incl h0))
  have hp₀' : θ' (Z.planePoint 0) = θ (Z.planePoint 0) :=
    (congrArg Φ ((hR' hz0).trans (congrArg C.incl h0'))).trans hp₀.symm
  have hε0 : 0 < ε := hε.1
  have hT := hf.exists_turns hang hfoot hε0 (hε.2.trans_le (min_le_left _ _))
  have hT' := hf'.exists_turns hang hfoot hε0 (hε.2.trans_le (min_le_right _ _))
  rw [← hp₀]
  refine ⟨g, ?_, fun i => ?_, (hgR hz0).trans hp₀',
    mapOfEq_eq_self θ (closure_spokeLoop Z hk hfoot) _ fun i => ?_⟩
  · filter_upwards [hg.filter_mono (nhds_le_nhdsSet (mem_image_of_mem θ hz0)), hdisc 0 hz] with
      y h1 h2
    rw [h1, h2]
  · rw [← (hT i).1, ← (hT' i).1]
    simp only [image_image]
    refine image_congr fun x hx => ?_
    obtain ⟨t, rfl⟩ := hx
    have hm := spokeLoop_mem_radii Z (foot i) t
    rw [← hR hm, ← hR' hm]
    exact hgR hm
  · obtain ⟨-, s, u, hs, hu, hu0, hu1, hc⟩ := hT i
    obtain ⟨-, s', u', hs', hu', hu0', hu1', hc'⟩ := hT' i
    set l := spokeLoop Z (foot i)
    have hl : ∀ t, l t ∈ Z.radii (1 / 2) := spokeLoop_mem_radii Z (foot i)
    let c : Path H.puncture H.puncture := (l.map' (hf.continuousOn.mono
      (range_subset_iff.2 fun t => hf.subset (hl t)))).cast h0.symm h0.symm
    let c' : Path H.puncture H.puncture := (l.map' (hf'.continuousOn.mono
      (range_subset_iff.2 fun t => hf'.subset (hl t)))).cast h0'.symm h0'.symm
    have hcC : ∀ t, c t ∉ ⋃ i, range (A.2.alpha i) := fun t => hf.mapsTo (hf.subset (hl t))
    have hcC' : ∀ t, c' t ∉ ⋃ i, range (A.2.alpha i) := fun t => hf'U (hf'.subset (hl t))
    have hhom := (homotopic_capped he hL C hs hs' hu hu0 hu1 hu' hu0' hu1' (c := c) (c' := c')
      (by rw [hfoot]; exact hc) (by rw [hfoot]; exact hc') hcC hcC'
      (hcont.mono (range_subset_iff.2 hcC)) (hcont.mono (range_subset_iff.2 hcC'))).symm.map
        ⟨Φ, Φ.continuous⟩
    have hcast : ∀ {a b : Q} (_ : a = b) {p q : Path a a} {p' q' : Path b b},
        (∀ t, p t = p' t) → (∀ t, q t = q' t) → p.Homotopic q → p'.Homotopic q' := by
      rintro a _ rfl p q p' q' h1 h2 h
      rwa [← show p = p' from Path.ext (funext h1), ← show q = q' from Path.ext (funext h2)]
    refine hcast hp₀.symm (fun t => ?_) (fun t => ?_) hhom
    · exact (congrArg Φ (hR' (hl t))).symm.trans (hgR (hl t)).symm
    · exact (congrArg Φ (hR (hl t))).symm

end FurtherProofs

end
