/-
Moving the part of a framed link inside a tube across the core of the tube.
-/
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.FurtherProofs.SkeinFloer.FillingKernel
import Canon.Lemmas.Skein.CrossingStrips
import Canon.Lemmas.Skein.Wall.Ambient

/-!
# Links split by the boundary torus of a tube

Let `c` be the core of a tube in an oriented 3-manifold `M`, and let a framed link of `M - c` miss
the torus of radius `ρ` about `c`.  An ambient isotopy of `M` supported in the open tube of radius
`ρ` moves the part of the link inside, possibly across the core, and fixes the rest.  The
difference of the two classes in the skein module of `M - c` is a relation of the filling of the
tube: the two parts inside have the same class in the solid torus.

## Main results

* `Skein.FramedLink.exists_coe_eq_inter`: the part of a framed link in an open set.
* `Skein.bandIsotopic_of_isInteriorDiffeotopy`: an isotopy supported in the range of an embedding,
  seen in the source.
* `Skein.mk_sub_mk_mem_fillingRelations`: the difference of the classes.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- If a framed link is covered by two disjoint open sets, its part in the first one is a framed
link. -/
theorem FramedLink.exists_coe_eq_inter (K : FramedLink I M) {V W : Set M} (hV : IsOpen V)
    (hW : IsOpen W) (hVW : Disjoint V W) (hK : (K : Set M) ⊆ V ∪ W) :
    ∃ K' : FramedLink I M, (K' : Set M) = (K : Set M) ∩ V := by
  obtain ⟨n, b, hb, hKb⟩ := K.exists_bands
  have hKb : (K : Set M) = bandSet b := hKb
  have hband : ∀ i, band b i ⊆ V ∨ band b i ⊆ W := fun i => by
    refine IsPreconnected.subset_or_subset hV hW hVW ?_
      ((isPreconnected_univ.prod isPreconnected_Icc).image _ (hb.1 i).continuous.continuousOn)
    refine Subset.trans ?_ hK
    rw [hKb, bandSet_eq_iUnion]
    exact subset_iUnion (band b) i
  obtain ⟨m, b', hb', hset⟩ := hb.exists_subfamily fun i => band b i ⊆ V
  refine ⟨⟨bandSet b', m, b', hb', rfl⟩, ?_⟩
  show bandSet b' = _
  rw [hset, hKb, bandSet_eq_iUnion]
  ext x
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨⟨i, hx⟩, hi hx⟩
  · rintro ⟨⟨i, hx⟩, hxV⟩
    exact ⟨i, (hband i).resolve_right fun h => disjoint_left.1 hVW hxV (h hx), hx⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X] [BoundarylessManifold J X] [Nonempty X]
  [CompleteSpace E] [CompleteSpace E']

omit [T2Space M] in
/-- An ambient isotopy of `M` which is the identity off the range of an embedding `ψ` moves the
framed links of the source of `ψ` by isotopies of bands. -/
theorem bandIsotopic_of_isInteriorDiffeotopy {ψ : X → M} (hs : ContMDiff J I ∞ ψ)
    (hi : Injective ψ) (hd : ∀ x, Bijective (mfderiv J I ψ x)) {Φ : ℝ → M → M}
    (hΦ : IsInteriorDiffeotopy I Φ) (hid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∉ range ψ, Φ u x = x)
    {L₀ L₁ : FramedLink J X} (h : ψ '' (L₁ : Set X) = Φ 1 '' (ψ '' (L₀ : Set X))) :
    L₀.BandIsotopic L₁ := by
  have hloc : IsLocalDiffeomorph J I ∞ ψ := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hs) (hd x)
  have hinv := Manifold.contMDiffOn_invFun_of_isOpenEmbedding
    (.of_continuous_injective_isOpenMap hs.continuous hi hloc.isOpenMap) hs hd
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hmem : ∀ u x, Φ (σ u) (ψ x) ∈ range ψ := fun u x => by
    by_contra hx
    exact hx ⟨x, hΦ.injective _ (hσ u) (hid _ (hσ u) _ hx).symm⟩
  have hF : ∀ u x, ψ (invFun ψ (Φ (σ u) (ψ x))) = Φ (σ u) (ψ x) := fun u x =>
    invFun_eq (hmem u x)
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞
      fun p : ℝ × X => invFun ψ (Φ (σ p.1) (ψ p.2)) := by
    refine hinv.comp_contMDiff (hΦ.contMDiff.comp (ContMDiff.prodMk
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst) (hs.comp contMDiff_snd)))
      fun p => hmem p.1 p.2
  refine FramedLink.bandIsotopic_of_family (L := L₀)
    (fun u x => invFun ψ (Φ (σ u) (ψ x))) hFs (fun u hu x _ y _ hxy => ?_)
    (fun u hu x _ => ?_) (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) ?_ ?_
  · exact hi (hΦ.injective _ (hσ u) ((hF u x).symm.trans ((congrArg ψ hxy).trans (hF u y))))
  · have hFu : ContMDiff J J ∞ fun x => invFun ψ (Φ (σ u) (ψ x)) :=
      hFs.comp (contMDiff_const.prodMk contMDiff_id)
    have h1 : mfderiv J I (fun x => ψ (invFun ψ (Φ (σ u) (ψ x)))) x =
        (mfderiv J I ψ _).comp (mfderiv J J (fun x => invFun ψ (Φ (σ u) (ψ x))) x) :=
      mfderiv_comp x (hs.mdifferentiableAt (by simp)) (hFu.mdifferentiableAt (by simp))
    have h2 : mfderiv J I (fun x => Φ (σ u) (ψ x)) x =
        (mfderiv I I (Φ (σ u)) _).comp (mfderiv J I ψ x) :=
      mfderiv_comp x ((hΦ.contMDiff_apply _).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))
    have h3 : Injective (mfderiv J I (fun x => ψ (invFun ψ (Φ (σ u) (ψ x)))) x) := by
      rw [funext (hF u), h2]
      exact (hΦ.injective_mfderiv _ (hσ u) (ψ x)).comp (hd x).1
    rw [h1] at h3
    exact Injective.of_comp h3
  · apply hi.image_injective
    simp only [σ, Real.smoothTransition.zero, hΦ.zero, id, leftInverse_invFun hi _, image_id']
  · apply hi.image_injective
    have e1 : σ 1 = 1 := Real.smoothTransition.one
    have := hF 1
    rw [e1] at this
    rw [h, image_image, image_image, e1]
    exact (image_congr fun x _ => this x).symm

end General

section Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1} (N : Knot.Tube L)

omit [T2Space M] in
/-- The thin solid torus of a tube fills the open tube. -/
theorem range_tubeFill {c : ℝ} (hc : 0 < c) :
    range (tubeFill N c) = N 0 '' (univ ×ˢ ball (0 : ℂ) c) := by
  refine (range_tubeFill_subset N hc).antisymm ?_
  rintro _ ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩
  have hw : ‖w‖ < c := mem_ball_zero_iff.1 hw
  have hpos : 0 < c ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  set k : ℝ := (Real.sqrt (c ^ 2 - ‖w‖ ^ 2))⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 (Real.sqrt_pos.2 hpos)
  have hk2 : k ^ 2 * (c ^ 2 - ‖w‖ ^ 2) = 1 := by
    rw [hk, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨((Circle.exp (-θ), k * w.re), k * w.im), ?_⟩
  rw [tubeFill_exp, neg_neg]
  refine congrArg (fun z => N 0 (θ, z)) ?_
  have hn : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have h1 : 1 + ((k * w.re) ^ 2 + (k * w.im) ^ 2) = (c * k) ^ 2 := by
    linear_combination -hk2 + k ^ 2 * hn
  rw [discPoint, h1, Real.sqrt_sq (by positivity)]
  have h2 : c * (c * k)⁻¹ * k = 1 := by
    field_simp
  generalize c * (c * k)⁻¹ = d at h2
  apply Complex.ext
  · simp [← mul_assoc, h2]
  · simp [← mul_assoc, h2]

/-- The shell of a tube is the open tube without its core. -/
theorem mem_range_tubeShell_iff {ℓ : ℝ} {x : L.complement} :
    x ∈ range (tubeShell N ℓ) ↔ (x : M) ∈ range (tubeFill N (Real.exp (-ℓ))) := by
  refine ⟨fun ⟨y, hy⟩ => ⟨Lens.shell y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ?_⟩
  have hne : y ∈ range Lens.shell := by
    rw [Lens.range_shell]
    intro h0
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
    refine x.2 ?_
    rw [← hy, tubeFill]
    refine (N.apply_mem_carrier_iff _ _ _).2 ?_
    rw [show y.1.2 = 0 from h1, show y.2 = 0 from h2]
    simp [discPoint, Complex.ext_iff]
  obtain ⟨z, rfl⟩ := hne
  exact ⟨z, Subtype.ext hy⟩

variable [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {N}
  (hN : ∀ ℓ, (thickenedOrientation annulusOrientation).Preserves oM
    (tubeFill N (Real.exp (-ℓ))))

include hN in
/-- The shell of a positively oriented tube preserves orientation. -/
theorem preserves_tubeShell (ℓ : ℝ) :
    (thickenedOrientation Surface.torusOrientation).Preserves (oM.restrictOpens L.complement)
      (tubeShell N ℓ) := fun x =>
  Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : L.complement → M))
    (oM.restrictOpens_preserves L.complement _)
    ((hN ℓ _).comp (Lens.preserves_shell x)
      ((contMDiff_tubeFill _ _).mdifferentiableAt (by simp))
      (Lens.contMDiff_shell.mdifferentiableAt (by simp)))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_tubeShell _ _).mdifferentiableAt (by simp))

include hN in
/-- A framed link off the core of a tube which misses the boundary torus of a thin tube is the
union of a link of the shell and a link outside. -/
theorem exists_split_tubeShell {ℓ : ℝ} (K : FramedLink (𝓡 3) L.complement)
    (hd : ∀ θ w, ‖w‖ = Real.exp (-ℓ) → N 0 (θ, w) ∉ Subtype.val '' (K : Set L.complement)) :
    ∃ (J : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
      (v : FramedLink (𝓡 3) L.complement),
      tubeShell N ℓ '' (J : Set ((Circle × Circle) × ℝ)) =
        (K : Set L.complement) ∩ range (tubeShell N ℓ) ∧
      (v : Set L.complement) = (K : Set L.complement) \ range (tubeShell N ℓ) := by
  have hV : IsOpen (range (tubeShell N ℓ)) := by
    have : range (tubeShell N ℓ) =
        Subtype.val ⁻¹' (N 0 '' (univ ×ˢ ball (0 : ℂ) (Real.exp (-ℓ)))) := by
      ext x
      rw [mem_range_tubeShell_iff, range_tubeFill N (Real.exp_pos _), mem_preimage]
    rw [this]
    exact (N.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball)).preimage continuous_subtype_val
  have hcl : IsClosed (N 0 '' (univ ×ˢ closedBall (0 : ℂ) (Real.exp (-ℓ)))) := by
    have h1 : N 0 '' (univ ×ˢ closedBall (0 : ℂ) (Real.exp (-ℓ))) =
        (fun x : Circle × ℂ => N 0 (((1 : ℤ) : ℝ) * Complex.arg (x.1 : ℂ), x.2)) ''
          (univ ×ˢ closedBall (0 : ℂ) (Real.exp (-ℓ))) := by
      ext x
      constructor
      · rintro ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩
        exact ⟨(Circle.exp θ, w), ⟨mem_univ _, hw⟩, by
          simpa using N.apply_int_mul_arg_exp 0 1 θ w⟩
      · rintro ⟨⟨a, w⟩, ⟨-, hw⟩, rfl⟩
        exact ⟨_, ⟨mem_univ _, hw⟩, rfl⟩
    rw [h1]
    exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (N.continuous_apply_int_mul_arg 0 1)).isClosed
  set W : Set L.complement :=
    Subtype.val ⁻¹' (N 0 '' (univ ×ˢ closedBall (0 : ℂ) (Real.exp (-ℓ))))ᶜ with hWd
  have hW : IsOpen W := hcl.isOpen_compl.preimage continuous_subtype_val
  have hmem : ∀ x, x ∈ range (tubeShell N ℓ) ↔
      ∃ p : ℝ × ℂ, ‖p.2‖ < Real.exp (-ℓ) ∧ N 0 p = (x : M) := fun x => by
    rw [mem_range_tubeShell_iff, range_tubeFill N (Real.exp_pos _)]
    simp
  have hVW : Disjoint (range (tubeShell N ℓ)) W := disjoint_left.2 fun x hx hxW => by
    obtain ⟨p, hp, hpx⟩ := (hmem x).1 hx
    exact hxW ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.le⟩, hpx⟩
  have hK : (K : Set L.complement) ⊆ range (tubeShell N ℓ) ∪ W := fun x hx => by
    by_contra hn
    obtain ⟨hn1, hn2⟩ := not_or.1 hn
    obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, hpx⟩ := not_not.1 hn2
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · exact hn1 ((hmem x).2 ⟨(θ, w), h, hpx⟩)
    · exact hd θ w h ⟨x, hx, hpx.symm⟩
  obtain ⟨K', hK'⟩ := K.exists_coe_eq_inter hV hW hVW hK
  obtain ⟨v, hv⟩ := K.exists_coe_eq_inter hW hV hVW.symm (by rwa [union_comm])
  obtain ⟨n, b, hb, hbK⟩ := K'.exists_bands
  have hbK : (K' : Set L.complement) = bandSet b := hbK
  have ho := preserves_tubeShell hN ℓ
  obtain ⟨J, hJ⟩ := hb.exists_framedLink_image_eq (contMDiff_tubeShell N ℓ)
    (injective_tubeShell N ℓ)
    (fun y => ⟨injective_mfderiv_of_preservesAt (ho y), surjective_mfderiv_of_preservesAt (ho y)⟩)
    (by rw [← hbK, hK']; exact inter_subset_right)
  refine ⟨J, v, by rw [hJ, ← hbK, hK'], ?_⟩
  rw [hv]
  ext x
  exact ⟨fun h => ⟨h.1, fun h' => disjoint_left.1 hVW h' h.2⟩,
    fun h => ⟨h.1, (hK h.1).resolve_left h.2⟩⟩

include hN in
/-- **Moving a part of a link across the core.**  Let a framed link `K₁` off the core of a tube
miss the torus of radius `ρ`, and let `K₂` be its image under an ambient isotopy supported in the
open tube of radius `ρ`.  The difference of their classes is a relation of the filling. -/
theorem mk_sub_mk_mem_fillingRelations {ρ : ℝ} (hρ : 0 < ρ) {Φ : ℝ → M → M}
    (hΦ : IsInteriorDiffeotopy (𝓡 3) Φ)
    (hid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∉ N 0 '' (univ ×ˢ ball (0 : ℂ) ρ), Φ u x = x)
    {K₁ K₂ : FramedLink (𝓡 3) L.complement}
    (hd : ∀ θ w, ‖w‖ = ρ → N 0 (θ, w) ∉ Subtype.val '' (K₁ : Set L.complement))
    (h : Subtype.val '' (K₂ : Set L.complement) = Φ 1 '' (Subtype.val '' (K₁ : Set L.complement)))
    (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk (oM.restrictOpens L.complement) R A K₁ -
      SkeinModule.mk (oM.restrictOpens L.complement) R A K₂ ∈ fillingRelations oM N R A := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, ρ = Real.exp (-ℓ) := ⟨-Real.log ρ, by rw [neg_neg, Real.exp_log hρ]⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [← range_tubeFill N (Real.exp_pos _)] at hid
  have hd₂ : ∀ θ w, ‖w‖ = Real.exp (-ℓ) →
      N 0 (θ, w) ∉ Subtype.val '' (K₂ : Set L.complement) := fun θ w hw hx => by
    rw [h] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hfix : Φ 1 (N 0 (θ, w)) = N 0 (θ, w) := hid 1 h1 _ fun hr => by
      obtain ⟨p, ⟨-, hp⟩, hpe⟩ := range_tubeFill_subset N (Real.exp_pos _) hr
      rw [(N.injective hpe).2.1] at hp
      exact (mem_ball_zero_iff.1 hp).ne hw
    exact hd θ w hw (hΦ.injective 1 h1 (hyx.trans hfix.symm) ▸ hy)
  obtain ⟨J₁, v, hJ₁, hv⟩ := exists_split_tubeShell hN K₁ hd
  obtain ⟨J₂, v₂, hJ₂, hv₂⟩ := exists_split_tubeShell hN K₂ hd₂
  set V := range (tubeFill N (Real.exp (-ℓ))) with hV
  have hVΦ : ∀ x, Φ 1 x ∈ V ↔ x ∈ V := fun x => by
    constructor
    · intro hx
      by_contra hxV
      exact hxV (hid 1 h1 x hxV ▸ hx)
    · intro hx
      by_contra hxV
      exact hxV ((hΦ.injective 1 h1 (hid 1 h1 _ hxV)).symm ▸ hx)
  have hpre : range (tubeShell N ℓ) = Subtype.val ⁻¹' V := ext fun x => mem_range_tubeShell_iff N
  have hin : Subtype.val '' ((K₂ : Set L.complement) ∩ range (tubeShell N ℓ)) =
      Φ 1 '' (Subtype.val '' ((K₁ : Set L.complement) ∩ range (tubeShell N ℓ))) := by
    rw [hpre, image_inter_preimage, image_inter_preimage, h]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyV⟩
      exact ⟨y, ⟨hy, (hVΦ y).1 hyV⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyV⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, (hVΦ y).2 hyV⟩
  have hout : v₂ = v := by
    refine FramedLink.ext (Subtype.val_injective.image_injective ?_)
    rw [hv₂, hv, hpre, image_sdiff_preimage, image_sdiff_preimage, h]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyV⟩
      rw [hid 1 h1 y fun h' => hyV ((hVΦ y).2 h')]
      exact ⟨hy, fun h' => hyV ((hVΦ y).2 h')⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨⟨x, hx, hid 1 h1 x hxV⟩, hxV⟩
  subst hout
  have hs := contMDiff_tubeShell N ℓ
  have hi := injective_tubeShell N ℓ
  have ho := preserves_tubeShell hN ℓ
  have hdisj : Disjoint (range (tubeShell N ℓ)) (v₂ : Set L.complement) := by
    rw [hv]
    exact disjoint_sdiff_right
  have hmap : ∀ J : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      tubeFill N (Real.exp (-ℓ)) '' ((J.map Lens.shell :
        FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)) :
          Set ((Circle × ℝ) × ℝ)) = Subtype.val '' (tubeShell N ℓ '' (J : Set _)) := fun J => by
    rw [FramedLink.coe_map Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell,
      image_image, image_image]
    rfl
  refine Submodule.subset_span ⟨ℓ, v₂, SkeinModule.mk _ R A J₁ - SkeinModule.mk _ R A J₂, hdisj,
    ?_, ?_⟩
  · rw [map_sub, sub_eq_zero, solidTorusPush,
      SkeinModule.map_mk Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell,
      SkeinModule.map_mk Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell]
    refine SkeinModule.mk_eq_of_isotopic _ R A (Relation.EqvGen.rel _ _ ?_)
    refine bandIsotopic_of_isInteriorDiffeotopy (contMDiff_tubeFill N _)
      (injective_tubeFill N (Real.exp_pos _)) (bijective_mfderiv_tubeFill N (Real.exp_pos _)) hΦ hid
      ?_
    rw [hmap, hmap, hJ₁, hJ₂, hin]
  · rw [map_sub, SkeinModule.unionRight_mk_of_coe_eq hs hi ho hdisj (K := K₁),
      SkeinModule.unionRight_mk_of_coe_eq hs hi ho hdisj (K := K₂)]
    · rw [hJ₂, hv₂, inter_union_sdiff]
    · rw [hJ₁, hv, inter_union_sdiff]

end Tube

end Skein

end
