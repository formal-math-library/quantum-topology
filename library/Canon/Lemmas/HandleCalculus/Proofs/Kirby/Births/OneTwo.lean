/-
Births of indices one and two in readings.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.DiscFamily
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.RingDisc
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SpatialDiagram
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.UnknotLinking

/-!
# Births of indices one and two in readings

The circle of such a birth gets a dot and the new loop is a meridian of it, so that the diagram
gains a cancelling pair.

## Main results

* `HandleCalculus.exists_isReading_of_isBirthOneTwo`
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink unitPoint)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F K D L : SpatialFramedLink}

/-- A pair in a pair with one component more in each part: the two new components are the ones
that are missing. -/
theorem range_sumEmbedding_castAdd (hD : D.numComponents = 1) (hL : L.numComponents = 1)
    (i₀ : Fin D.numComponents) (l₀ : Fin L.numComponents) :
    Set.range (sumEmbedding (Fin.castAddEmb D.numComponents : Fin F.numComponents ↪ _)
        (Fin.castAddEmb L.numComponents : Fin K.numComponents ↪ _)) =
      {Fin.castAdd _ (Fin.natAdd F.numComponents i₀),
        Fin.natAdd _ (Fin.natAdd K.numComponents l₀)}ᶜ := by
  ext k
  simp only [mem_range, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    · have := i.isLt
      constructor <;> intro e <;> replace e := congrArg Fin.val e <;>
        simp [sumEmbedding] at e <;> omega
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro h
    · exact ⟨Fin.castAdd _ i, by simp [sumEmbedding]⟩
    · exact absurd (Fin.ext (by simp; omega)) h.1
    · exact ⟨Fin.natAdd _ i, by simp [sumEmbedding]⟩
    · exact absurd (Fin.ext (by simp; omega)) h.2

/-- An embedding of space into the sphere keeps the transversality of a curve and a disc. -/
theorem notMem_range_mfderiv_image {φ : E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hφ : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) φ x)
    (hφi : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) {G : E3 → E3}
    {c : ℝ → E3} {r : ℂ → E3} {s : ℝ} {z : ℂ} {v : E3} (he : c s = r z)
    (hG : DifferentiableAt ℝ G (r z))
    (hGi : Injective (fderiv ℝ G (r z))) (hc : HasDerivAt c v s) (hr : DifferentiableAt ℝ r z)
    (hv : v ∉ Set.range (fderiv ℝ r z)) {f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ∀ t, f t = φ (G (c t))) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s (1 : ℝ) ∉ Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (φ ∘ G ∘ r) z) := by
  obtain rfl : f = φ ∘ G ∘ c := funext hf
  have hγ : HasDerivAt (G ∘ c) (fderiv ℝ G (r z) v) s :=
    hG.hasFDerivAt.comp_hasDerivAt_of_eq s hc he.symm
  have hδ : HasFDerivAt (G ∘ r) ((fderiv ℝ G (r z)).comp (fderiv ℝ r z)) z :=
    hG.hasFDerivAt.comp z hr.hasFDerivAt
  rintro ⟨u, hu⟩
  rw [mfderiv_comp s (hφ _)
      hγ.differentiableAt.mdifferentiableAt,
    mfderiv_comp z (hφ _)
      hδ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hu
  rw [show (G ∘ c) s = (G ∘ r) z from congrArg G he] at hu
  have h1 : fderiv ℝ (G ∘ r) z u = fderiv ℝ (G ∘ c) s 1 :=
    hφi _ hu
  refine hv ⟨u, hGi ?_⟩
  exact (DFunLike.congr_fun hδ.fderiv u).symm.trans
    (h1.trans (fderiv_apply_one_eq_deriv.trans hγ.deriv))

/-- A dotted circle with the disc `Δ` and a framed circle which meets it once transversally
form a cancelling pair. -/
theorem isCancellingPair_of_crossing {D₀ D₁ : KirbyDiagram}
    {ι : Fin D₀.numComponents ↪ Fin D₁.numComponents} {a b : Fin D₁.numComponents}
    (hab : a ≠ b) (ha : a ∈ D₁.dotted) (hb : b ∉ D₁.dotted) (hι : Set.range ι = {a, b}ᶜ)
    (hsub : D₁.link.toLink.sublink ι = D₀.link.toLink)
    (hfr : ∀ k, D₁.link.framing (ι k) = D₀.link.framing k)
    (hdot : ∀ k, ι k ∈ D₁.dotted ↔ k ∈ D₀.dotted)
    {Δ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hΔ : IsSpanningDisc D₁.link.toLink a Δ)
    (hmiss : ∀ i t z, D₁.link.toLink (ι i) t ≠ Δ z) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {s : ℝ} (hs : D₁.link.toLink b s = Δ z₀)
    (huniq : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, D₁.link.toLink b t = Δ w → w = z₀)
    (htrans : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D₁.link.toLink b) s (1 : ℝ) ∉
      Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Δ z₀)) :
    D₀.IsCancellingPair D₁ := by
  refine ⟨a, b, ι, hab, ha, hb, hι, hsub, hfr, hdot, Δ, hΔ,
    fun k hka hkb t hm => ?_, z₀, hz₀, s, hs, huniq, htrans⟩
  obtain ⟨i, rfl⟩ : k ∈ Set.range ι := hι ▸ fun hm => hm.elim hka hkb
  obtain ⟨z, -, e⟩ := hm
  exact hmiss i t z e.symm

/-- A circle on the edge of the flat disc in a ball off a pair, with a meridian of it, adds a
cancelling pair to the diagram of the pair. -/
theorem isCancellingPair_pairDiagram (hFD : F.IsApart D) (hKL : K.IsApart L) (h : F.IsApart K)
    (h' : (F.join D hFD).IsApart (K.join L hKL)) (hF : ∀ i, F.framingNumber i = 0)
    (hF' : ∀ i, (F.join D hFD).framingNumber i = 0)
    (hd : ∃ Δ, IsSpanningDiscFamily (pairLink h).toLink (pairDots h) Δ)
    (hD : D.numComponents = 1) (hL : L.numComponents = 1) {G : E3 → E3} {V : Set E3}
    (hV : IsOpen V) (h8 : closedBall 0 8 ⊆ V) (hG : ContDiffOn ℝ ∞ G V) (hGi : InjOn G V)
    (hGd : ∀ x ∈ V, Bijective (fderiv ℝ G x))
    (hB : Disjoint (G '' closedBall 0 8) (K.toFramedLink.image ∪ F.toFramedLink.image))
    (hDc : ∀ i t, D.curve i t = G (ringCoord (t, 0))) {d : ℝ} (hd1 : d = 1 ∨ d = -1)
    (hLc : ∀ l t, L.curve l t = G (ringCoord (0, (1 : ℝ) • (unitPoint (d * t) : ℂ)))) :
    ∃ hd', (pairDiagram h hF hd).IsCancellingPair (pairDiagram h' hF' hd') := by
  let i₀ : Fin D.numComponents := ⟨0, by omega⟩
  let l₀ : Fin L.numComponents := ⟨0, by omega⟩
  set ι := sumEmbedding (Fin.castAddEmb D.numComponents : Fin F.numComponents ↪ _)
    (Fin.castAddEmb L.numComponents : Fin K.numComponents ↪ _)
  obtain ⟨hsub, hfr, hdot⟩ := sublink_sumEmbedding h h'
    (Fin.castAddEmb D.numComponents : Fin F.numComponents ↪ Fin (F.join D hFD).numComponents)
    (Fin.castAddEmb L.numComponents : Fin K.numComponents ↪ Fin (K.join L hKL).numComponents)
    (fun i => ⟨SpatialFramedLink.join_curve_left hFD i,
      SpatialFramedLink.framingNumber_join_left hFD i⟩)
    fun i => ⟨SpatialFramedLink.join_curve_left hKL i,
      SpatialFramedLink.framingNumber_join_left hKL i⟩
  let a : Fin ((F.join D hFD).join (K.join L hKL) h').numComponents :=
    Fin.castAdd _ (Fin.natAdd F.numComponents i₀)
  let b : Fin ((F.join D hFD).join (K.join L hKL) h').numComponents :=
    Fin.natAdd _ (Fin.natAdd K.numComponents l₀)
  have hι : Set.range ι = {a, b}ᶜ := range_sumEmbedding_castAdd hD hL i₀ l₀
  have haι : a ∉ Set.range ι := fun hm => (hι.subset hm) (.inl rfl)
  have ha : a.val < F.numComponents + D.numComponents := (Fin.natAdd F.numComponents i₀).isLt
  -- the disc
  set δ : ℂ → E3 := G ∘ ringDisc
  have hmem : ∀ z, ringDisc z ∈ closedBall (0 : E3) 8 := fun z =>
    mem_closedBall_zero_iff.2 (norm_ringDisc_le z)
  have hδ : ContDiff ℝ ∞ δ := hG.comp_contDiff contDiff_ringDisc fun z => h8 (hmem z)
  have hδd : ∀ z v, fderiv ℝ δ z v = fderiv ℝ G (ringDisc z) (fderiv ℝ ringDisc z v) :=
    fun z v => by
      rw [(((hG.contDiffAt (hV.mem_nhds (h8 (hmem z)))).differentiableAt (by simp)).hasFDerivAt.comp
        z (contDiff_ringDisc.differentiable (by simp) z).hasFDerivAt).fderiv]
      rfl
  have hδi : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ δ z) := fun z _ u v e => by
    rw [hδd, hδd] at e
    exact (fderiv_ringDisc z).1 ((hGd _ (h8 (hmem z))).1 e)
  have hδj : InjOn δ (closedBall 0 1) := fun u _ v _ e =>
    injective_ringDisc (hGi (h8 (hmem u)) (h8 (hmem v)) e)
  have hca : ∀ t, (pairLink h').toLink a t =
      Knot.stereoInv (G (ringCoord ((2 * π)⁻¹ * t, 0))) := fun t =>
    congrArg Knot.stereoInv ((congrFun ((SpatialFramedLink.join_curve_left h' _).trans
      (SpatialFramedLink.join_curve_right hFD i₀)) _).trans (hDc i₀ _))
  have hcb : ∀ t, (pairLink h').toLink b t = Knot.stereoInv
      (G (ringCoord (0, (1 : ℝ) • (unitPoint (d * ((2 * π)⁻¹ * t)) : ℂ)))) := fun t =>
    congrArg Knot.stereoInv ((congrFun ((SpatialFramedLink.join_curve_right h' _).trans
      (SpatialFramedLink.join_curve_right hKL l₀)) _).trans (hLc l₀ _))
  have hedge : ∀ t : ℝ, Knot.stereoInv (δ (Complex.exp (t * Complex.I))) =
      (pairLink h').toLink a t := fun t => by rw [hca, ← ringDisc_exp]; rfl
  have hmiss : ∀ i t z, (pairLink h').toLink (ι i) t ≠ Knot.stereoInv (δ z) := fun i t z e => by
    rw [show (pairLink h').toLink (ι i) t = (pairLink h).toLink i t by rw [← hsub]; rfl] at e
    refine disjoint_left.1 hB (mem_image_of_mem G (hmem z)) ?_
    show δ z ∈ _
    rw [← Knot.stereoInv_injective e, image_toFramedLink F, image_toFramedLink K]
    revert e
    refine Fin.addCases (fun i _ => ?_) (fun i _ => ?_) i
    · exact .inr (mem_iUnion.2 ⟨i, (2 * π)⁻¹ * t,
        (congrFun (SpatialFramedLink.join_curve_left h i) _).symm⟩)
    · exact .inl (mem_iUnion.2 ⟨i, (2 * π)⁻¹ * t,
        (congrFun (SpatialFramedLink.join_curve_right h i) _).symm⟩)
  -- the dots
  obtain ⟨Δ, hΔ, hΔa⟩ := exists_spanningDiscFamily_insert
    (exists_discs_of_sublink_eq hd ι hsub) (a := a) (fun ⟨i, _, e⟩ => haι ⟨i, e⟩) hδ hδi hδj hedge
    fun k ⟨i, _, e⟩ t z _ => e ▸ (hmiss i t z).symm
  have hdots : insert a (ι '' pairDots h) = pairDots h' := by
    ext k
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ha
      · exact (hdot i).2 hi
    · intro (hk : k.val < F.numComponents + D.numComponents)
      by_cases hka : k = a
      · exact .inl hka
      obtain ⟨i, rfl⟩ : k ∈ Set.range ι := hι ▸ fun hm => hm.elim hka fun (e : k = b) => by
        subst e
        exact absurd hk (Nat.le_add_right _ _).not_gt
      exact .inr ⟨i, (hdot i).1 hk, rfl⟩
  have hsd : IsSpanningDisc (pairLink h').toLink a (Knot.stereoInv ∘ δ) :=
    hΔa ▸ hΔ.1 a (mem_insert _ _)
  obtain ⟨z₀, hz₀, s, v, hv, hder, hs, huniq⟩ := exists_ringDisc_crossing hd1
  have hz : ringDisc z₀ ∈ V := h8 (hmem z₀)
  refine ⟨hdots ▸ ⟨Δ, hΔ⟩, isCancellingPair_of_crossing (ι := ι) (a := a) (b := b)
    (fun e => (Nat.le_add_right _ _).not_gt ((congrArg Fin.val e).symm.trans_lt ha)) ha
    (Nat.le_add_right _ _).not_gt hι hsub hfr hdot (Δ := Knot.stereoInv ∘ δ) hsd hmiss
    hz₀ ((hcb s).trans (congrArg (Knot.stereoInv ∘ G) hs))
    (fun w hw t e => huniq w hw t (hGi
      (h8 (mem_closedBall_zero_iff.2 (norm_ringCoord_le _))) (h8 (hmem w))
      (Knot.stereoInv_injective ((hcb t).symm.trans e))))
    (notMem_range_mfderiv_image (fun x => Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      Knot.mfderiv_stereoInv_injective (G := G) hs
      ((hG.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) (hGd _ hz).1 hder
      (contDiff_ringDisc.differentiable (by simp) z₀)
      (fun ⟨u, hu⟩ => hv (hu ▸ (fderiv_ringDisc z₀).2 u)) hcb)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- **Births of indices one and two in readings.** If a diagram is read on a node, some node
isotopic to one born from it has a reading which adds a cancelling pair to an
isotopic diagram. -/
theorem exists_isReading_of_isBirthOneTwo [T2Space M] [CompactSpace M] {N N' : Cerf.Node M}
    (hN : N.IsRegular) (hN' : N'.IsRegular) (h : N.IsBirthOneTwo N')
    {o : Manifold.Orientation (𝓡 4) M} {D : KirbyDiagram} (hD : IsReading N o D) :
    ∃ (N'' : Cerf.Node M) (D₁ D₂ : KirbyDiagram), N''.IsRegular ∧ N'.IsTubeIsotopy N'' ∧
      IsReading N'' o D₂ ∧ D.IsIsotopic D₁ ∧ D₁.IsCancellingPair D₂ := by
  obtain ⟨Y, j, T, F, K, e, hFK, b, q, hj, hT, hp, hlm, hm, hq⟩ := hD
  have hF := framingNumber_eq_zero_of_linkingMatrix hlm
  obtain ⟨hd, hiso⟩ := exists_isIsotopic_pairDiagram hFK hF hm hq
  obtain ⟨N'', -, Y', j', T', C, L, hFC, hKL, e'', τC, G, V, δ, i₀, d, hN'', htub, hj', hT', hp',
    -, hC, hf, hτC, hV, h8, hG, hGi, hGd, hB, hτG, hδ, hδi, hδj, hδr, hδG, hL, hd1, hLc, -⟩ :=
    exists_pairPresentation_of_isBirthOneTwo hN hN' h o hj hT hp
  obtain ⟨hblock, hC0⟩ := linkingMatrix_join_unknot hFC hC hf hδ hδi hδj hδr
    fun z _ hz => disjoint_left.1 hB (hδG z) (.inr hz)
  have hlm' : (F.join C hFC).linkingMatrix = 0 := by
    ext i k
    obtain ⟨i, rfl⟩ := (SpatialFramedLink.joinEquiv hFC).surjective i
    obtain ⟨k, rfl⟩ := (SpatialFramedLink.joinEquiv hFC).surjective k
    have := congrFun (congrFun hblock i) k
    rw [hlm, hC0, Matrix.fromBlocks_zero] at this
    simpa using this
  have h' : (F.join C hFC).IsApart (K.join L hKL) := isApart_of_disjoint hp'.1.symm
  obtain ⟨hd', hpair⟩ := isCancellingPair_pairDiagram hFC hKL hFK h' hF
    (framingNumber_eq_zero_of_linkingMatrix hlm') hd hC hL hV h8 hG hGi hGd hB
    (fun i t => (hτC.1.core i t).symm.trans (hτG i _)) hd1 fun l t => (hLc l t).trans (hτG i₀ _)
  exact ⟨N'', _, _, hN'', htub, isReading_pairDiagram hj' hT' hp' hlm' h' hd',
    hiso, hpair⟩

end HandleCalculus

end
