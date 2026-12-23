/-
Flat annuli in a thickened surface moved to each other.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Moves
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.FlatBand
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.NormalCurveDisc
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Skein.StripGraph

/-!
# Flat annuli

In a thickened surface `F × ℝ` a flat annulus lies at one height.  Two flat annuli at the height `l`
in an open part of the surface are moved to each other, as near to this height as one likes, when
their cores are freely homotopic in this part and not null-homotopic there.  An annulus is also
moved to a thinner one with the same core.

## Main results

* `FurtherTheorems.GraphLikeBasis.isotopicB_of_loopHomotopic`: homotopic flat annuli are isotopic.
* `FurtherTheorems.GraphLikeBasis.isMoved_annulus`, `FurtherTheorems.GraphLikeBasis.isMoved_thinBand`:
  the moves.
-/

open scoped Manifold ContDiff
open Set Function Topology Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [Nonempty M]

/-- An ambient isotopy with compact support, seen through an open embedding, moves sets inside
its range. -/
theorem isMoved_of_ambientIsotopic (o : Manifold.Orientation I W) {ψ : M → W}
    (ho : IsOpenEmbedding ψ) (hs : ContMDiff J I ∞ ψ) (hd : ∀ p, Bijective (mfderiv J I ψ p))
    {S T : Set M} (h : AmbientIsotopic J S T) : IsMoved o (range ψ) (ψ '' S) (ψ '' T) := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hfix⟩, rfl⟩ := h
  obtain ⟨Θ, hΘ, hΘ0, hΘK, hΘS⟩ := IsotopyCarriesFixing.exists_diffeomorph_family (I := J)
    (Z := Kᶜ) (A := S) (f := id) (f' := fun x => (Φ (1, x)).2)
    ⟨Φ, h1, h0, ⟨K, hK, hfix⟩, fun t x hx => hfix t x hx, fun x _ => Prod.ext (h1 _) rfl⟩
  obtain ⟨Ψ, hΨ, hΨψ, hΨid, hΨK⟩ := Manifold.exists_diffeomorph_family_extend ho hs hd
    (g := fun u => Θ u) hΘ (fun u => (Θ u).bijective)
    (fun u p => ((Θ u).mfderivToContinuousLinearEquiv (by simp) p).bijective) hK
    fun u p hp => hΘK u p hp
  refine ⟨ψ '' K, Ψ 1, hK.image ho.continuous, image_subset_range _ _,
    o.preserves_of_diffeomorph_family Ψ hΨ (Diffeomorph.ext fun x => hΨid 0 (funext hΘ0) x) 1,
    fun x hx => hΨK 1 x hx, ?_⟩
  rw [image_image, image_image]
  exact image_congr fun x hx => (hΨψ 1 x).trans (congrArg ψ (hΘS x hx))

end Embedding

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- Flat annuli with freely homotopic cores, which are not null-homotopic, are isotopic in the
thickened surface. -/
theorem isotopicB_of_loopHomotopic (o : Manifold.Orientation (𝓡 2) F)
    {τ τ' : Fin 1 → ℝ × ℝ → F} (hτ : IsBandFamily (𝓡 2) τ) (hτ' : IsBandFamily (𝓡 2) τ')
    (hnull : ∀ z, ¬ Surface.LoopHomotopic (fun s => τ 0 (s, 0)) fun _ => z)
    (hh : Surface.LoopHomotopic (fun s => τ 0 (s, 0)) fun s => τ' 0 (s, 0))
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = bandSet τ ×ˢ {0})
    (hL' : (L' : Set (F × ℝ)) = bandSet τ' ×ˢ {0}) : L.IsotopicB L' := by
  -- a surface charted on the half-plane
  obtain ⟨M, _, _, _, o', Φ, -⟩ := Manifold.exists_overHalfSpace (m := 2)
    finrank_euclideanSpace_fin o
  have : T2Space M := Φ.toHomeomorph.t2Space
  have hsys : ∀ {σ : Fin 1 → ℝ × ℝ → F}, IsBandFamily (𝓡 2) σ →
      Surface.IsCurveSystem fun i s => Φ (σ i (s, 0)) := fun {σ} hσ => by
    have h : IsBandFamily (𝓡∂ 2) fun i p => Φ (σ i p) := hσ.comp_of_injOn Φ.contMDiff
      Φ.injective.injOn (fun x _ => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective)
      fun x _ => ((Φ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint
    refine ⟨fun i => h.contMDiff_level i 0, fun i => h.periodic_level i 0,
      fun i => h.mfderiv_level_ne_zero i (by simp), fun i j t t' he => ?_, fun i t =>
        h.2.2.2.2 i t 0 (by simp)⟩
    obtain ⟨h1, -, h2⟩ := h.2.2.2.1 i j t 0 t' 0 (by simp) (by simp) he
    exact ⟨h1, h2⟩
  obtain ⟨-, Ψ, hΨ1, hΨ0, hΨC⟩ := (hsys hτ).smoothIsotopic_of_forall_not_loopHomotopic o'
    (hsys hτ') (fun i y hy => hnull (Φ.symm y) (by
      have := hy.comp Φ.symm.continuous
      simpa [Function.comp_def, Subsingleton.elim i 0] using this))
    fun i => by
      rw [Subsingleton.elim i 0]
      exact hh.comp Φ.continuous
  let D : ℝ → M ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ M := fun u => SurfaceDiagram.timeDiffeo Ψ hΨ1 u
  let G : ℝ → F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F := fun u => (Φ.trans (D u)).trans Φ.symm
  have hG : ∀ u x, G u x = Φ.symm (Ψ (u, Φ x)).2 := fun _ _ => rfl
  have hband : ∀ u, IsBandFamily (𝓡 2) fun i p => G u (τ i p) := fun u =>
    hτ.comp_of_injOn (G u).contMDiff (G u).injective.injOn
      (fun x _ => ((G u).mfderivToContinuousLinearEquiv (by simp) x).injective)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  have hcore : ∀ (σ : Fin 1 → ℝ × ℝ → F), (⋃ i, range fun s => Φ (σ i (s, 0))) =
      Φ '' ⋃ i, range fun s => σ i (s, 0) := fun σ => by
    rw [image_iUnion]
    exact iUnion_congr fun i => range_comp Φ _
  let L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨bandSet (fun i p => G 1 (τ i p)) ×ˢ {0}, 1, _, isBandFamily_tilt (hband 1) 0,
      (bandSet_tilt_zero _).symm⟩
  let V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨(⋃ i, range fun s : ℝ => τ' i (s, 0)) ×ˢ Icc (-1) 1, 1, _,
      isBandFamily_tilt hτ' (Real.pi / 2), (bandSet_tilt_pi_div_two τ').symm⟩
  have h1 : L.BandIsotopic L₁ := by
    refine ⟨1, fun u i => tilt (fun p => G u (τ i p)) 0, fun i => ?_,
      fun u _ => isBandFamily_tilt (hband u) 0, ?_, ?_⟩
    · have h0 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℝ × ℝ => q.1 :=
        contMDiff_iff_contDiff.2 contDiff_fst
      have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ =>
          (q.2.1, q.2.2 * Real.cos 0) := contMDiff_iff_contDiff.2 (by fun_prop)
      exact (Φ.symm.contMDiff.comp (contMDiff_snd.comp (Ψ.contMDiff.comp (h0.prodMk
        (Φ.contMDiff.comp ((hτ.1 i).comp h1)))))).prodMk (contMDiff_iff_contDiff.2 (by fun_prop))
    · rw [bandSet_tilt_zero, hL]
      congr 2
      funext i p
      rw [hG, hΨ0, Φ.symm_apply_apply]
    · rw [bandSet_tilt_zero]
      rfl
  have h2 : L₁.BandIsotopic V := FramedLink.bandIsotopic_flat_vertical (hband 1) rfl (by
    show (⋃ i, range fun s : ℝ => τ' i (s, 0)) ×ˢ Icc (-1 : ℝ) 1 = _
    congr 1
    rw [hcore, hcore] at hΨC
    have h := congrArg (Φ.symm '' ·) hΨC
    simp only [image_image, Φ.symm_apply_apply, image_id'] at h
    rw [← h, image_iUnion]
    exact iUnion_congr fun i => (range_comp _ _).symm)
  exact .trans _ _ _ h1.isotopic (.trans _ _ _ h2.isotopic (.symm _ _
    (FramedLink.bandIsotopic_flat_vertical hτ' hL' rfl).isotopic))

/-- Flat links of an open part of the surface which are isotopic over this part are moved to each
other near any height. -/
theorem isMoved_flat (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {V : TopologicalSpace.Opens F} {S S' : Set V}
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (V × ℝ)} (hL : (L : Set (V × ℝ)) = S ×ˢ {0})
    (hL' : (L' : Set (V × ℝ)) = S' ×ˢ {0}) (h : L.IsotopicB L') (l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsMoved o ((V : Set F) ×ˢ Ioo (l - ε) (l + ε)) ((Subtype.val '' S) ×ˢ {l})
      ((Subtype.val '' S') ×ˢ {l}) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim S S']
    exact .refl _ _ _
  let a : ℝ → ℝ := fun t => l + ε / 2 * Real.arctan t
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have ha0 : a 0 = l := by simp [a]
  have hε2 : ε / 2 ≠ 0 := (half_pos hε).ne'
  have hao : IsOpenEmbedding a := by
    have h : IsOpenEmbedding Real.arctan := by
      rw [← Real.coe_tanPartialHomeomorph_symm]
      exact Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl
    exact (Homeomorph.addLeft l).isOpenEmbedding.comp
      ((Homeomorph.mulLeft₀ _ hε2).isOpenEmbedding.comp h)
  have hψ : ∀ T : Set V, Prod.map Subtype.val a '' T ×ˢ {(0 : ℝ)} = (Subtype.val '' T) ×ˢ {l} :=
    fun T => by rw [prodMap_image_prod, image_singleton, ha0]
  have := isMoved_of_ambientIsotopic (J := (𝓡 2).prod 𝓘(ℝ, ℝ)) o
    (V.isOpenEmbedding'.prodMap hao) (contMDiff_subtype_val.prodMap ha.contMDiff) (fun p => by
      rw [mfderiv_prodMap ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (ha.contMDiff.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
      have hd : HasDerivAt a (ε / 2 * (1 / (1 + p.2 ^ 2))) p.2 :=
        ((Real.hasDerivAt_arctan p.2).const_mul _).const_add _
      have hd0 : ε / 2 * (1 / (1 + p.2 ^ 2)) ≠ 0 := by positivity
      refine bijective_id.prodMap ?_
      rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]
      exact mulRight_bijective₀ _ hd0) (h.ambientIsotopic (by simp))
  rw [hL, hL', hψ, hψ] at this
  refine this.mono ?_
  rw [range_prodMap, Subtype.range_coe]
  refine prod_mono subset_rfl ?_
  rintro _ ⟨t, rfl⟩
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have h3 := Real.pi_lt_four
  constructor <;> simp only [a] <;> nlinarith

/-- A flat annulus is moved to a thinner one. -/
theorem isMoved_thinBand (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {V : TopologicalSpace.Opens F} {n : ℕ} {b : Fin n → ℝ × ℝ → F} (hb : IsBandFamily (𝓡 2) b)
    (hV : bandSet b ⊆ V) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsMoved o ((V : Set F) ×ˢ Ioo (l - ε) (l + ε)) (bandSet b ×ˢ {l})
      (bandSet (thinBand w b) ×ˢ {l}) := by
  obtain ⟨τ, hτ, hτb⟩ := hb.exists_opens (U := V) fun i s t ht => hV ⟨i, s, t, ht, rfl⟩
  have h : ∀ i s t, |t| ≤ 1 → ((thinBand w τ i (s, t) : V) : F) = thinBand w b i (s, t) :=
    fun i s t ht => by
      rw [thinBand_apply, thinBand_apply, hτb]
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_one₀ hw1 (abs_nonneg t) ht
  rw [← image_val_bandSet hτb, ← image_val_bandSet h]
  let L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (V × ℝ) :=
    ⟨bandSet τ ×ˢ {0}, n, _, isBandFamily_tilt hτ 0, (bandSet_tilt_zero _).symm⟩
  let L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (V × ℝ) :=
    ⟨bandSet (thinBand w τ) ×ˢ {0}, n, _, isBandFamily_tilt (hτ.thinBand hw hw1) 0,
      (bandSet_tilt_zero _).symm⟩
  refine isMoved_flat o (L := L) (L' := L') rfl rfl (FramedLink.bandIsotopic_thinBand
    (isBandFamily_tilt hτ 0) hw hw1 (bandSet_tilt_zero _).symm ?_).isotopic l hε
  show bandSet (thinBand w τ) ×ˢ {0} = _
  rw [← bandSet_tilt_zero]
  congr 1
  funext i p
  simp [tilt, thinBand, widthAffine]

/-- **Homotopic annuli.**  Flat annuli at one height whose cores are freely homotopic in an open
part of the surface, and not null-homotopic there, are moved to each other. -/
theorem isMoved_annulus (o : Manifold.Orientation (𝓡 2) F) {V : TopologicalSpace.Opens F}
    {b b' : Fin 1 → ℝ × ℝ → F} (hb : IsBandFamily (𝓡 2) b) (hb' : IsBandFamily (𝓡 2) b')
    (hV : bandSet b ⊆ V) (hV' : bandSet b' ⊆ V) {γ γ' : ℝ → V} (hγ : ∀ s, (γ s : F) = b 0 (s, 0))
    (hγ' : ∀ s, (γ' s : F) = b' 0 (s, 0)) (hnull : ∀ z, ¬ Surface.LoopHomotopic γ fun _ => z)
    (hh : Surface.LoopHomotopic γ γ') (l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsMoved (thickenedOrientation o) ((V : Set F) ×ˢ Ioo (l - ε) (l + ε)) (bandSet b ×ˢ {l})
      (bandSet b' ×ˢ {l}) := by
  obtain ⟨τ, hτ, hτb⟩ := hb.exists_opens (U := V) fun i s t ht => hV ⟨i, s, t, ht, rfl⟩
  obtain ⟨τ', hτ', hτb'⟩ := hb'.exists_opens (U := V) fun i s t ht => hV' ⟨i, s, t, ht, rfl⟩
  obtain rfl : (fun s => τ 0 (s, 0)) = γ :=
    funext fun s => Subtype.ext ((hτb 0 s 0 (by simp)).trans (hγ s).symm)
  obtain rfl : (fun s => τ' 0 (s, 0)) = γ' :=
    funext fun s => Subtype.ext ((hτb' 0 s 0 (by simp)).trans (hγ' s).symm)
  rw [← image_val_bandSet hτb, ← image_val_bandSet hτb']
  let L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (V × ℝ) :=
    ⟨bandSet τ ×ˢ {0}, 1, _, isBandFamily_tilt hτ 0, (bandSet_tilt_zero _).symm⟩
  let L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (V × ℝ) :=
    ⟨bandSet τ' ×ˢ {0}, 1, _, isBandFamily_tilt hτ' 0, (bandSet_tilt_zero _).symm⟩
  exact isMoved_flat _ (L := L) (L' := L') rfl rfl
    (isotopicB_of_loopHomotopic (o.restrictOpens V) hτ hτ' hnull hh rfl rfl) l hε

end FurtherTheorems.GraphLikeBasis
