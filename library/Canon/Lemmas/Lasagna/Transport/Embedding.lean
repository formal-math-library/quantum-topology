import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Class
import Canon.Lemmas.Lasagna.Transport.ClassPiece
import Canon.Lemmas.Manifold.FamilyFollow

/-!
# Skein lasagna modules along embeddings

Let a map `f` be smooth, injective and orientation preserving on the interior of `W`, with values
in the interior of `W'`.  A filling of `W` without boundary link lies in the interior, so it has
an image, and isotopies of `W` are followed near a filling by isotopies of `W'`.  This gives a
linear map of skein lasagna modules which keeps bidegrees and, if `f` is continuous, takes the
summand of a class to that of its image.

## Main results

* `Lasagna.SkeinModule.exists_linearMap_of_embedding`: the map, with the bidegrees.
* `Lasagna.SkeinModule.exists_linearMap_classPiece_of_embedding`: the map, with the classes.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter Metric Module AlgebraicTopology CategoryTheory

noncomputable section

namespace Lasagna

universe u v w

section Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- A filling without boundary link lies in the interior. -/
theorem Filling.support_subset_interior {κ : Type} [Finite κ] {L : κ → SphereLink}
    (F : Filling o (OrientedFramedLink.empty I W) L) : F.support ⊆ I.interior W := by
  refine union_subset (fun x hx => ?_) (iUnion_subset ?_)
  · refine (I.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => ?_
    have h : x ∈ (OrientedFramedLink.empty I W).carrier := F.inter_boundary'.subset ⟨hx, hb⟩
    exact absurd h (by simp [OrientedFramedLink.empty, OrientedFramedLink.carrier])
  · rintro i _ ⟨p, hp, rfl⟩
    obtain ⟨U, -, hU, -, -, -, hint⟩ := (F.ball i).exists_open'
    exact hint p (hU hp)

end Interior

section Map

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {o : Manifold.Orientation I W}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W' : Type u} [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {o' : Manifold.Orientation I' W'} {f : W → W'}

omit [T2Space W] in
/-- An isotopy fixing the boundary is followed near a compact set of interior points by one of
the target. -/
theorem IsFixingIsotopy.exists_following [SigmaCompactSpace W']
    (hf : ContMDiffOn I I' ∞ f (I.interior W)) (hinj : InjOn f (I.interior W))
    (hor : ∀ x ∈ I.interior W, o.PreservesAt o' f x)
    (hint : ∀ x ∈ I.interior W, I'.IsInteriorPoint (f x)) {ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W}
    (hψ : IsFixingIsotopy ψ) {K : Set W} (hK : IsCompact K) (hKW : K ⊆ I.interior W) :
    ∃ θ : ℝ → W' ≃ₘ^∞⟮I', I'⟯ W', IsFixingIsotopy θ ∧
      ∀ x ∈ K, ⇑(θ 1) ∘ f =ᶠ[𝓝 x] f ∘ ⇑(ψ 1) := by
  have hU : IsOpen (I.interior W) := I.isOpen_interior (n := ∞) (by simp)
  have hmem : ∀ t, ∀ x ∈ I.interior W, ψ t x ∈ I.interior W := fun t x hx =>
    (Set.ext_iff.1 ((ψ t).preimage_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)) x).2 hx
  obtain ⟨θ, h1, h2, h3, h4⟩ := Manifold.exists_diffeomorph_family_following
    (F := fun t x => f (ψ t x)) (I := I) (J := I') hU (fun _ hx => hx) hK hKW
    (hf.comp hψ.contMDiff.contMDiffOn fun q hq => hmem q.1 q.2 hq.2)
    (fun t => hinj.comp (ψ t).injective.injOn fun x hx => hmem t x hx)
    (fun t x hx => by
      have hc := mfderiv_comp x ((hf.contMDiffAt (hU.mem_nhds (hmem t x hx))).mdifferentiableAt
        (by simp)) ((ψ t).mdifferentiable (by simp) x)
      obtain ⟨B, hB, -⟩ := hor _ (hmem t x hx)
      have hb : Bijective (mfderiv I I' f (ψ t x)) := by
        have : ⇑(mfderiv I I' f (ψ t x)) = ⇑B := funext fun v => (hB v).symm
        rw [this]
        exact B.bijective
      show Bijective (mfderiv I I' (f ∘ ψ t) x)
      rw [hc]
      exact hb.comp (((ψ t).mfderivToContinuousLinearEquiv (by simp) x).bijective))
    (fun t x hx => hint _ (hmem t x hx))
  refine ⟨θ, ⟨h1, h2, h3⟩, fun x hx => ?_⟩
  have h0 : (fun y => f (ψ 0 y)) = f := funext fun y => congrArg f (hψ.apply_zero y)
  have := h4 x hx
  rwa [h0] at this

/-- **Skein lasagna modules along an embedding.**  A map which on the interior is smooth,
injective and orientation preserving, with interior values, induces a linear map of skein lasagna
modules without boundary links, which takes a filling to its image and keeps bidegrees. -/
theorem SkeinModule.exists_linearMap_of_embedding [SigmaCompactSpace W']
    (hf : ContMDiffOn I I' ∞ f (I.interior W)) (hinj : InjOn f (I.interior W))
    (hor : ∀ x ∈ I.interior W, o.PreservesAt o' f x)
    (hint : ∀ x ∈ I.interior W, I'.IsInteriorPoint (f x)) :
    ∃ Φ : SkeinModule A o (OrientedFramedLink.empty I W) →ₗ[R]
        SkeinModule A o' (OrientedFramedLink.empty I' W'),
      (∀ (F : LabelledFilling A o (OrientedFramedLink.empty I W))
        (G : Filling o' (OrientedFramedLink.empty I' W') F.link),
        IsImageUnder f F.filling.ball F.filling.surface G.ball G.surface →
        Φ (mk F) = mk ⟨F.numBalls, F.link, G, F.labelDegree, F.label⟩) ∧
      ∀ p, (gradedPiece A o (OrientedFramedLink.empty I W) p).map Φ ≤
        gradedPiece A o' (OrientedFramedLink.empty I' W') p := by
  classical
  have hU : IsOpen (I.interior W) := I.isOpen_interior (n := ∞) (by simp)
  have hfd : ∀ x ∈ I.interior W, MDifferentiableAt I I' f x := fun x hx =>
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  choose P hP _ _ using fun n (L : Fin n → SphereLink)
      (G : Filling o (OrientedFramedLink.empty I W) L) =>
    G.exists_image_of_subset (o' := o') hU hf hinj hor hint G.support_subset_interior
  -- the image does not depend on its balls off the unit ball
  have hany : ∀ {n : ℕ} {L : Fin n → SphereLink} (G : Filling o (OrientedFramedLink.empty I W) L)
      (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i))
      (Q : Filling o' (OrientedFramedLink.empty I' W') L),
      IsImageUnder f G.ball G.surface Q.ball Q.surface →
      (mk ⟨n, L, P n L G, d, v⟩ : SkeinModule A o' (OrientedFramedLink.empty I' W')) =
        mk ⟨n, L, Q, d, v⟩ := fun {n L} G d v Q hQ =>
    mk_eq_of_eqOn_balls (fun i p hp => (hQ.1 i p hp).trans ((hP n L G).1 i p hp).symm)
      ((hP n L G).2.1.symm.trans hQ.2.1) ((hP n L G).2.2.1.symm.trans hQ.2.2.1)
      ((hP n L G).2.2.2.symm.trans hQ.2.2.2) d v
  set Ψ : (LabelledFilling A o (OrientedFramedLink.empty I W) →₀ R) →ₗ[R]
      SkeinModule A o' (OrientedFramedLink.empty I' W') :=
    Finsupp.linearCombination R fun G => mk ⟨G.numBalls, G.link, P _ _ G.filling,
      G.labelDegree, G.label⟩ with hΨ
  have hker : skeinRelations A o (OrientedFramedLink.empty I W) ≤ LinearMap.ker Ψ := by
    rw [Submodule.span_le]
    rintro r ((⟨n, L, G, d, v, i, a, b, x, y, rfl⟩ | ⟨G, G', ψ, e, σ, h1, h2, h3, hG, hlab, rfl⟩)
      | ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, hins, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hΨ, map_sub, map_add, map_zsmul,
        Finsupp.linearCombination_single, one_smul]
    · refine ((?_ : _ = (Submodule.Quotient.mk _ : SkeinModule A o' _)).trans
        ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl (Or.inl
          ⟨n, L, P n L G, d, v, i, a, b, x, y, rfl⟩)))))
      rw [← Finsupp.smul_single_one _ a, ← Finsupp.smul_single_one _ b]
      rfl
    · have hψ : IsFixingIsotopy ψ := ⟨h1, h2, h3⟩
      obtain ⟨θ, hθ, hθeq⟩ := hψ.exists_following hf hinj hor hint G.filling.isCompact_support
        G.filling.support_subset_interior
      have hcar := IsCarriedTo.map (θ := ⇑(θ 1)) hG G.filling.carrier_subset_support
        G.filling.image_subset_support (hP _ _ G.filling) (hP _ _ G'.filling)
        (fun x _ => (ψ 1).mdifferentiable (by simp) x)
        (fun x _ => (θ 1).mdifferentiable (by simp) _)
        (fun x hx => hfd x (G.filling.support_subset_interior hx))
        (fun x hx => hfd _ (G'.filling.support_subset_interior
          (hG.image_support ▸ mem_image_of_mem _ hx))) hθeq
      refine sub_eq_zero.2 (Eq.trans ?_ (map_zsmul (Submodule.mkQ (skeinRelations A o' _)) _ _))
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inr
        ⟨⟨_, _, P _ _ G.filling, G.labelDegree, G.label⟩,
          ⟨_, _, P _ _ G'.filling, G'.labelDegree, G'.label⟩, θ, e, σ,
          hθ.contMDiff, hθ.apply_zero, hθ.apply_boundary, hcar, hlab, rfl⟩)))
    · rw [sub_eq_zero]
      let _ := sumOrder (Fin n₁) (Fin n₂)
      let _ := optionOrder (Fin n₂)
      obtain ⟨Q₂, hQ₂, hQ₂e, -⟩ :=
        F₂.exists_image_of_subset (o' := o') hU hf hinj hor hint F₂.support_subset_interior
      obtain ⟨Q, hQ, -, -⟩ :=
        F.exists_image_of_subset (o' := o') hU hf hinj hor hint F.support_subset_interior
      have hre : ∀ {κ : Type} [Fintype κ] [LinearOrder κ] {L : κ → SphereLink}
          (G : Filling o (OrientedFramedLink.empty I W) L)
          (Q : Filling o' (OrientedFramedLink.empty I' W') L) (d : κ → ℤ × ℤ)
          (v : ∀ i, A.space (L i) (d i)), IsImageUnder f G.ball G.surface Q.ball Q.surface →
          (mk ⟨_, _, P _ _ (LabelledFilling.ofFilling G d v).filling,
            (LabelledFilling.ofFilling G d v).labelDegree,
            (LabelledFilling.ofFilling G d v).label⟩ :
              SkeinModule A o' (OrientedFramedLink.empty I' W')) =
            mk (LabelledFilling.ofFilling Q d v) := fun G Q d v hQ =>
        hany (G.reindex (monoEquivOfFin _ rfl).toEquiv) _ _
          (Q.reindex (monoEquivOfFin _ rfl).toEquiv)
          ⟨fun i => hQ.1 _, hQ.2.1, hQ.2.2.1, hQ.2.2.2⟩
      rw [hre F Q _ _ hQ, hre F₂ Q₂ _ _ hQ₂]
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr
        ⟨n₁, n₂, L₁, L₂, K, D, Q₂, Q, d₁, d₂, v₁, v₂, IsInsertion.map hins (hQ₂e none) hQ₂ hQ
          (fun x hx => hfd x (F₂.support_subset_interior (F₂.image_subset_support none hx))),
          rfl⟩))
  let Φ : SkeinModule A o (OrientedFramedLink.empty I W) →ₗ[R]
      SkeinModule A o' (OrientedFramedLink.empty I' W') := Submodule.liftQ _ Ψ hker
  have hΦ : ∀ F, Φ (mk F) = mk ⟨F.numBalls, F.link, P _ _ F.filling, F.labelDegree, F.label⟩ :=
    fun F => (Submodule.liftQ_apply _ _ _).trans (by
      rw [hΨ, Finsupp.linearCombination_single, one_smul])
  refine ⟨Φ, fun F G hG => (hΦ F).trans (hany F.filling _ _ G hG), fun p => ?_⟩
  rw [gradedPiece, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  refine ⟨⟨F.numBalls, F.link, P _ _ F.filling, F.labelDegree, F.label⟩, ?_, (hΦ F).symm⟩
  have hc : F.filling.surface.carrier ⊆ I.interior W :=
    F.filling.carrier_subset_support.trans F.filling.support_subset_interior
  have hcont : ContinuousOn f F.filling.surface.carrier := hf.continuousOn.mono hc
  have : CompactSpace F.filling.surface.carrier :=
    isCompact_iff_compactSpace.1 F.filling.surface.isCompact_points
  let h₀ : F.filling.surface.carrier ≃ f '' F.filling.surface.carrier :=
    Equiv.Set.imageOfInjOn f _ (hinj.mono hc)
  let h : F.filling.surface.carrier ≃ₜ (P _ _ F.filling).surface.carrier :=
    (Continuous.homeoOfEquivCompactToT2 (f := h₀)
      ((hcont.domRestrict).subtype_mk _)).trans (Homeomorph.setCongr (hP _ _ F.filling).2.1)
  have hχ := AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph h
  change _ = p
  rw [← hF]
  simp only [LabelledFilling.degree, Surface.degree]
  rw [← hχ]

end Map

section Class

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {o : Manifold.Orientation I W}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W' : Type} [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {o' : Manifold.Orientation I' W'}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The image of a filling under a map smooth and injective on the interior has the image of its
class. -/
theorem Filling.HasClass.of_isImageUnder (f : C(W, W'))
    (hf : ContMDiffOn I I' ∞ f (I.interior W)) (hinj : InjOn f (I.interior W)) {ι : Type}
    [Finite ι] {L : ι → SphereLink} {F : Filling o (OrientedFramedLink.empty I W) L}
    {G : Filling o' (OrientedFramedLink.empty I' W') L}
    (hG : IsImageUnder f F.ball F.surface G.ball G.surface)
    {x : (singularHomologyB ℤ 2).obj (TopCat.of W)} (hx : F.HasClass x) :
    G.HasClass (((singularHomologyB ℤ 2).map (TopCat.ofHom f)).hom x) := by
  obtain ⟨S, _, _, _, _, _, oS, j, z, c, hj, hji, hr, hfr, hz, hc, hcyc, rfl⟩ := hx
  have hU : IsOpen (I.interior W) := I.isOpen_interior (n := ∞) (by simp)
  have hjW : ∀ s, j s ∈ I.interior W := fun s =>
    F.support_subset_interior (F.carrier_subset_support (hr ▸ mem_range_self s))
  have hballs : ∀ p ∈ ⋃ i, (F.ball i).image, f p ∈ ⋃ i, (G.ball i).image := by
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
    exact Set.mem_iUnion.2 ⟨i, q, hq, hG.1 i q hq⟩
  change singularChainBoundary W 2 (singularChainPush 2 j z + c) = 0 at hcyc
  have hpush : singularChainPush 2 (f.comp j) z + singularChainPush 2 f c =
      singularChainPush 2 f (singularChainPush 2 j z + c) := by
    rw [map_add, singularChainPush_comp]
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oS,
    f.comp j, z, singularChainPush 2 f c, hf.comp_contMDiff hj hjW,
    fun a b h => hji (hinj (hjW a) (hjW b) h), ?_, fun s b hb => ?_, hz,
    singularChainPush_mem_singularChainsIn 2 f hballs hc, ?_, ?_⟩
  · show Set.range (f ∘ j) = G.surface.carrier
    rw [Set.range_comp, hr, hG.2.1]
  · rw [← hG.2.2.1]
    refine ⟨_, hfr s b hb, ?_⟩
    have hchain : mfderiv (𝓡∂ 2) I' (⇑f ∘ j) s =
        (mfderiv I I' f (j s)).comp (mfderiv (𝓡∂ 2) I j s) :=
      mfderiv_comp s ((hf.contMDiffAt (hU.mem_nhds (hjW s))).mdifferentiableAt (by simp))
        ((hj s).mdifferentiableAt (by simp))
    exact Prod.ext (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' =>
        (⟨f (j s), T (b 0)⟩ : TangentBundle I' W')) hchain).symm
      (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' =>
        (⟨f (j s), T (b 1)⟩ : TangentBundle I' W')) hchain).symm
  · change singularChainBoundary W' 2
      (singularChainPush 2 (f.comp j) z + singularChainPush 2 f c) = 0
    rw [hpush, singularChainBoundary_singularChainPush, hcyc, map_zero]
  · change _ = cycleClass ℤ (singularChainComplexB ℤ W') 2
      (complexChain (singularChainPush 2 (f.comp j) z + singularChainPush 2 f c))
    rw [hpush]
    simp only [complexChain_eq]
    refine Eq.trans ?_ (homologyMap_cycleClass_symm f _ hcyc)
    rfl

/-- **Classes along an embedding.**  For a continuous map which on the interior is smooth,
injective and orientation preserving, with interior values, the induced map of skein lasagna
modules takes the summand of each class to that of its image and keeps bidegrees. -/
theorem SkeinModule.exists_linearMap_classPiece_of_embedding [SigmaCompactSpace W'] (f : C(W, W'))
    (hf : ContMDiffOn I I' ∞ f (I.interior W)) (hinj : InjOn f (I.interior W))
    (hor : ∀ x ∈ I.interior W, o.PreservesAt o' f x)
    (hint : ∀ x ∈ I.interior W, I'.IsInteriorPoint (f x)) :
    ∃ Φ : SkeinModule A o (OrientedFramedLink.empty I W) →ₗ[R]
        SkeinModule A o' (OrientedFramedLink.empty I' W'),
      (∀ (F : LabelledFilling A o (OrientedFramedLink.empty I W))
        (G : Filling o' (OrientedFramedLink.empty I' W') F.link),
        IsImageUnder f F.filling.ball F.filling.surface G.ball G.surface →
        Φ (mk F) = mk ⟨F.numBalls, F.link, G, F.labelDegree, F.label⟩) ∧
      (∀ x, (classPiece o A x).map Φ ≤
        classPiece o' A (((singularHomologyB ℤ 2).map (TopCat.ofHom f)).hom x)) ∧
      ∀ p, (gradedPiece A o (OrientedFramedLink.empty I W) p).map Φ ≤
        gradedPiece A o' (OrientedFramedLink.empty I' W') p := by
  obtain ⟨Φ, hΦ, hgr⟩ := exists_linearMap_of_embedding (A := A) hf hinj hor hint
  refine ⟨Φ, hΦ, fun x => ?_, hgr⟩
  rw [classPiece, classPiece, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  obtain ⟨G, hG, -, -⟩ := F.filling.exists_image_of_subset (o' := o')
    (I.isOpen_interior (n := ∞) (by simp)) hf hinj hor hint F.filling.support_subset_interior
  exact ⟨_, hF.of_isImageUnder f hf hinj hG, (hΦ F G hG).symm⟩

end Class

end Lasagna

end
