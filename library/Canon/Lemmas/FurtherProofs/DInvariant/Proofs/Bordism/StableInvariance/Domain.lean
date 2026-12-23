import Canon.Bordism.Bend
import Canon.Bordism.Domain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.CutBoth

/-!
# Bordisms as closed domains

## Main results

* `FurtherProofs.DInvariant.BordismB.isDomain_of_collar`: a bordism mapped injectively into a
  manifold, diffeomorphically off one end and by a bicollar near that end, is a closed domain.
* `FurtherProofs.DInvariant.BordismB.exists_cut_isGluing`,
  `FurtherProofs.DInvariant.BordismB.exists_cut`: cutting along a bicollared level gives two
  domains gluing to the whole. -/

open Set Filter Topology Function

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant

variable {m : ℕ} {M N L : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- A bordism mapped injectively into a manifold, by orientation-preserving local diffeomorphisms
off one of its ends and by a bicollar near that end, is a closed domain. -/
theorem isDomain_of_collar [T2Space X] {W : BordismB M N} {o : Manifold.Orientation I X}
    {ι : W.carrier → X} (hi : Injective ι) (hs : ContMDiff (𝓡∂ (m + 1)) I ∞ ι)
    {oc : Manifold.Orientation (𝓡 m) L.carrier} {c : EuclideanHalfSpace 1 × L.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hco : (halfLine.prod oc).Preserves W.orientation c)
    {β : ℝ × L.carrier → X}
    (hβ : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β (0, y))
    (hor : ∀ y, (halfLine.prod oc).PreservesAt o
      (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) (Manifold.halfLineMk 0, y))
    (hιc : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
      ι (c p) = β (p.1.1 0, p.2))
    (hoff : ∀ w, w ∉ c '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) I ∞ ι w ∧ W.orientation.PreservesAt o ι w) :
    BordismB.IsDomain o W ι := by
  obtain ⟨ε, hε, hιc⟩ := hιc
  have hemb : IsEmbedding ι := (hs.continuous.isClosedEmbedding hi).isEmbedding
  have hzero : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 = 0 →
      p = (Manifold.halfLineMk 0, p.2) := fun p hp =>
    Prod.ext (Manifold.halfLine_ext (hp.trans
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)) rfl
  have ht : Continuous fun p : EuclideanHalfSpace 1 × L.carrier => p.1.1 0 :=
    Manifold.continuous_halfLineCoord.comp continuous_fst
  refine ⟨hi, hs, fun {E' _ _ H' _} J {S _ _} f s hf => ?_, ?_⟩
  · have hfc : ContinuousAt f s := hemb.isInducing.continuousAt_iff.2 hf.continuousAt
    by_cases hw : f s ∈ c '' {p | p.1.1 0 = 0}
    · obtain ⟨p₀, hp₀, hfs⟩ := hw
      let hc₀ := hc p₀
      have hq₀ : hc₀.localInverse (f s) = p₀ := by
        rw [← hfs]
        exact hc₀.localInverse_left_inv hc₀.localInverse_mem_target
      have hqc : ContinuousAt hc₀.localInverse (f s) := by
        rw [← hfs]
        exact hc₀.localInverse_contMDiffAt.continuousAt
      have hq : ContinuousAt (hc₀.localInverse ∘ f) s := hqc.comp hfc
      have hcq : ∀ᶠ u in 𝓝 s, c (hc₀.localInverse (f u)) = f u := by
        have h1 : ∀ᶠ z in 𝓝 (f s), c (hc₀.localInverse z) = z := by
          rw [← hfs]
          exact hc₀.localInverse_eventuallyEq_right
        exact hfc.eventually h1
      have hlt : ∀ᶠ u in 𝓝 s, (hc₀.localInverse (f u)).1.1 0 < ε := by
        refine (ht.continuousAt.comp hq).eventually (Iio_mem_nhds ?_)
        show (hc₀.localInverse (f s)).1.1 0 < ε
        rw [hq₀, hp₀]
        exact hε
      let hb := hβ p₀.2
      have hkey : (fun u => ((hc₀.localInverse (f u)).1.1 0, (hc₀.localInverse (f u)).2))
          =ᶠ[𝓝 s] hb.localInverse ∘ ι ∘ f := by
        have hr : Tendsto (fun u => ((hc₀.localInverse (f u)).1.1 0,
            (hc₀.localInverse (f u)).2)) (𝓝 s) (𝓝 (0, p₀.2)) := by
          have h1 : Tendsto (fun u => ((hc₀.localInverse (f u)).1.1 0,
              (hc₀.localInverse (f u)).2)) (𝓝 s) (𝓝 ((hc₀.localInverse (f s)).1.1 0,
              (hc₀.localInverse (f s)).2)) :=
            ((ht.continuousAt.comp hq).prodMk (continuous_snd.continuousAt.comp hq)).tendsto
          rwa [hq₀, hp₀] at h1
        filter_upwards [hr.eventually hb.localInverse_eventuallyEq_left, hcq, hlt] with u h1 h2 h3
        show _ = hb.localInverse (ι (f u))
        rw [← h2, hιc _ h3, h2]
        exact h1.symm
      have hx : ι (f s) = β (0, p₀.2) := by
        rw [← hfs, hιc p₀ (by rw [hp₀]; exact hε), hp₀]
      have hbf : ContMDiffAt J (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (hb.localInverse ∘ ι ∘ f) s := by
        refine ContMDiffAt.comp s ?_ hf
        show ContMDiffAt I (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ hb.localInverse (ι (f s))
        rw [hx]
        exact hb.localInverse_contMDiffAt
      have hpair := hbf.congr_of_eventuallyEq hkey
      have hp1 : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun u => (hc₀.localInverse (f u)).1.1 0) s :=
        hpair.fst
      have hp2 : ContMDiffAt J (𝓡 m) ∞ (fun u => (hc₀.localInverse (f u)).2) s :=
        hpair.snd
      have hqs : ContMDiffAt J ((𝓡∂ 1).prod (𝓡 m)) ∞ (hc₀.localInverse ∘ f) s :=
        (Manifold.contMDiffAt_iff_halfLineCoord_comp
          (f := fun u => (hc₀.localInverse (f u)).1).2 hp1).prodMk hp2
      refine ((hc _).contMDiffAt.comp s hqs).congr_of_eventuallyEq ?_
      filter_upwards [hcq] with u hu
      exact hu.symm
    · obtain ⟨hd, -⟩ := hoff _ hw
      refine (hd.localInverse_contMDiffAt.comp s hf).congr_of_eventuallyEq ?_
      filter_upwards [hfc.eventually hd.localInverse_eventuallyEq_left] with u hu
      exact hu.symm
  · refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun w => ?_
    by_cases hw : w ∈ c '' {p | p.1.1 0 = 0}
    · obtain ⟨p, hp, rfl⟩ := hw
      refine Manifold.Orientation.PreservesAt.of_comp_right
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hco p) ?_
        (hs.mdifferentiableAt (by simp)) ((hc p).contMDiffAt.mdifferentiableAt (by simp))
      have hp' := hor p.2
      rw [← hzero p hp] at hp'
      refine hp'.congr_of_eventuallyEq ?_
      filter_upwards [(ht.continuousAt (x := p)).eventually (Iio_mem_nhds (show p.1.1 0 < ε by
        rw [hp]; exact hε))] with q hq
      exact (hιc q hq).symm
    · exact (hoff w hw).2

variable {W W' : BordismB M N} {o : Manifold.Orientation I X} {ι : W.carrier → X}

/-- **Cutting into domains, with the gluing.**  A bicollar of the level `g = 0` cuts a bordism into
two domains whose gluing it is. -/
theorem exists_cut_isGluing (W : BordismB M N) (β : ℝ × L.carrier → W.carrier) (g : W.carrier → ℝ)
    {δ : ℝ}
    (hδ : 0 < δ) (hg : Continuous g)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p)
    (hβinj : Set.InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : ℝ × L.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt W.orientation β p)
    (hgβ : ∀ p : ℝ × L.carrier, |p.1| < δ → g (β p) = p.1)
    (hcover : ∀ x, |g x| < δ → x ∈ β '' {p | |p.1| < δ})
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      g (W.inCollar p) ≤ -δ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      δ ≤ g (W.outCollar p)) :
    ∃ (W₁ : BordismB M L) (W₂ : BordismB L N) (j₁ : W₁.carrier → W.carrier)
      (j₂ : W₂.carrier → W.carrier),
      IsGluing W₁ W₂ W j₁ j₂ ∧
      BordismB.IsDomain W.orientation W₁ j₁ ∧ BordismB.IsDomain W.orientation W₂ j₂ ∧
      range j₁ = {x | g x ≤ 0} ∧ range j₂ = {x | 0 ≤ g x} ∧
      (∀ y, j₁ (W₁.outEnd y) = β (0, y)) ∧ (∀ y, j₂ (W₂.inEnd y) = β (0, y)) ∧
      (∀ x, j₁ (W₁.inEnd x) = W.inEnd x) ∧ ∀ y, j₂ (W₂.outEnd y) = W.outEnd y := by
  obtain ⟨W₁, W₂, j₁, j₂, hG, hs₁, hs₂, hr₁, hr₂, ⟨ε₁, hε₁, hc₁⟩, ⟨ε₂, hε₂, hc₂⟩⟩ :=
    exists_isGluing_both_of_bicollar W β g hδ hg hβ hβinj hβo hgβ hcover hin hout
  have h0 : ∀ (K : ClosedOrientedManifold m) (y : K.carrier),
      ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × K.carrier).1.1 0 = 0 := fun _ _ =>
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hz : ∀ y : L.carrier, |((0 : ℝ), y).1| < δ := fun y => by rwa [abs_zero]
  refine ⟨W₁, W₂, j₁, j₂, hG, ?_, ?_, hr₁, hr₂, fun y => ?_,
    fun y => ?_, fun x => ?_, fun y => ?_⟩
  · have hσ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (Prod.map Neg.neg id : ℝ × L.carrier → ℝ × L.carrier) :=
      ((Diffeomorph.mk (Equiv.neg ℝ) contDiff_neg.contMDiff contDiff_neg.contMDiff).prodCongr
        (Diffeomorph.refl (𝓡 m) L.carrier ∞)).isLocalDiffeomorph
    refine isDomain_of_collar hG.injective_left hs₁ W₁.isLocalDiffeomorph_outCollar
      W₁.preserves_outCollar_neg (β := β ∘ Prod.map Neg.neg id) (fun y => ?_) (fun y => ?_)
      ⟨ε₁, hε₁, hc₁⟩ fun w hw => ⟨hG.isLocalDiffeomorphAt_left w hw, hG.preservesAt_left w hw⟩
    · refine IsLocalDiffeomorphAt.comp _ _ (hσ (0, y)) (hβ _ ?_)
      rw [show Prod.map Neg.neg id ((0 : ℝ), y) = (0, y) from Prod.ext neg_zero rfl]
      exact hz y
    · have hm : |((-Manifold.halfLineCoord (Manifold.halfLineMk 0)), y).1| < δ := by
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, neg_zero]
        exact hz y
      have h1 := Manifold.Orientation.PreservesAt.halfCollar_neg
        (p := (Manifold.halfLineMk 0, y)) (hβo _ hm)
        ((hβ _ hm).contMDiffAt.mdifferentiableAt (by simp))
      rw [Manifold.Orientation.prod_neg]
      have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2 h1
      rwa [Manifold.Orientation.neg_neg] at h2
  · refine isDomain_of_collar hG.injective_right hs₂ W₂.isLocalDiffeomorph_inCollar
      W₂.preserves_inCollar (β := β) (fun y => hβ _ (hz y)) (fun y => ?_)
      ⟨ε₂, hε₂, hc₂⟩ fun w hw => ⟨hG.isLocalDiffeomorphAt_right w hw, hG.preservesAt_right w hw⟩
    have hm : |((Manifold.halfLineCoord (Manifold.halfLineMk 0)), y).1| < δ := by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact hz y
    exact Manifold.Orientation.PreservesAt.halfCollar (p := (Manifold.halfLineMk 0, y)) (hβo _ hm)
      ((hβ _ hm).contMDiffAt.mdifferentiableAt (by simp))
  · change j₁ (W₁.outCollar _) = _
    rw [hc₁ _ ((h0 L y).trans_lt hε₁), h0, neg_zero]
  · change j₂ (W₂.inCollar _) = _
    rw [hc₂ _ ((h0 L y).trans_lt hε₂), h0]
  · obtain ⟨ε, hε, h⟩ := hG.exists_inCollar
    exact h _ ((h0 M x).trans_lt hε)
  · obtain ⟨ε, hε, h⟩ := hG.exists_outCollar
    exact h _ ((h0 N y).trans_lt hε)

variable [T2Space X]

omit [T2Space X] in
/-- A map into a domain which is defined and smooth in the ambient manifold on an open set is
smooth there. -/
theorem IsDomain.contMDiffOn_lift (h : BordismB.IsDomain o W ι) {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {S : Type}
    [TopologicalSpace S] [ChartedSpace H' S] {f : S → W.carrier} {U : Set S} (hU : IsOpen U)
    (hf : ContMDiffOn J I ∞ (ι ∘ f) U) : ContMDiffOn J (𝓡∂ (m + 1)) ∞ f U := by
  intro s hs
  let O : TopologicalSpace.Opens S := ⟨U, hU⟩
  have h1 : ContMDiffAt J (𝓡∂ (m + 1)) ∞ (fun x : O => f x) ⟨s, hs⟩ :=
    h.2.2.1 J _ _ (contMDiffAt_subtype_iff.2 (hf.contMDiffAt (hU.mem_nhds hs)))
  exact (contMDiffAt_subtype_iff.1 h1).contMDiffWithinAt

omit [T2Space X] in
/-- A domain is a local diffeomorphism where its image is a neighbourhood. -/
theorem IsDomain.isLocalDiffeomorphAt (h : BordismB.IsDomain o W ι) {w : W.carrier}
    (hw : range ι ∈ 𝓝 (ι w)) : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) I ∞ ι w := by
  have : Nonempty W.carrier := ⟨w⟩
  have hinv : ∀ x ∈ interior (range ι), ι (invFun ι x) = x := fun x hx =>
    invFun_eq ((interior_subset : interior (range ι) ⊆ range ι) hx)
  refine ⟨{ toFun := ι
            invFun := invFun ι
            source := ι ⁻¹' interior (range ι)
            target := interior (range ι)
            map_source' := fun u hu => hu
            map_target' := fun x hx => by
              show ι (invFun ι x) ∈ interior (range ι)
              rwa [hinv x hx]
            left_inv' := fun u _ => leftInverse_invFun h.1 u
            right_inv' := hinv
            open_source := isOpen_interior.preimage h.2.1.continuous
            open_target := isOpen_interior
            contMDiffOn_toFun := h.2.1.contMDiffOn
            contMDiffOn_invFun := h.contMDiffOn_lift isOpen_interior
              (contMDiffOn_id.congr fun x hx => hinv x hx) },
    mem_interior_iff_mem_nhds.2 hw, fun _ _ => rfl⟩

end FurtherProofs.DInvariant.BordismB
