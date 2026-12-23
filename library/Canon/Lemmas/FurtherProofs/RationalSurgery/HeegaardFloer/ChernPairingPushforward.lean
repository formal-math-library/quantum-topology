/-
The pairing with the first Chern class and admissibility carried along diffeomorphisms.
-/
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.CircleLattice.Angle
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.Integral.PreservesPullback
import Canon.Lemmas.FurtherProofs.RationalSurgery.SeibergWitten.ChernFormClosed
import Canon.Lemmas.SeibergWitten.Direction

/-!
# Pairings with Chern classes and diffeomorphisms

An orientation preserving diffeomorphism carries positive frames, fields and maps to the circle to
those of the image, keeps the degree of `(θ, n)`, and carries maps dual to a domain to maps dual
to the image domain.  So it keeps the pairing `⟨c₁(s), H(P)⟩` and both admissibilities.

## Main results

* `SeibergWitten.degree_pushforward`: the degree.
* `HeegaardFloer.HasChernPairing.IsDual.image`: the dual maps.
* `HeegaardFloer.HasChernPairing.image`: the pairing.
* `HeegaardFloer.IsWeaklyAdmissible.image`, `HeegaardFloer.IsStronglyAdmissible.image`.
-/

open scoped Manifold ContDiff
open Set Manifold FurtherProofs.RationalSurgery.Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.SeibergWitten

open _root_.SeibergWitten
open SeibergWitten.IsHalfChernClass (halfChernForm)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The direction of a pushed field in the pushed frame is the direction of the field. -/
theorem direction_eq_of_mfderiv (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (pushFrame Φ e) univ)
    {u : ∀ q : Y, TangentSpace (𝓡 3) q} {u' : ∀ q : Y', TangentSpace (𝓡 3) q}
    (huu' : ∀ q, u' (Φ q) = mfderiv (𝓡 3) (𝓡 3) Φ q (u q)) (x : Y) :
    direction he' u' (Φ x) = direction he u x := by
  have hc : ∀ i, he'.coeff i (Φ x) (u' (Φ x)) = he.coeff i x (u x) := fun i => by
    rw [he'.coeff_apply_of_mem (mem_univ _), he.coeff_apply_of_mem (mem_univ _)]
    set A := (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    have hb : he'.toBasisAt (mem_univ (Φ x)) = (he.toBasisAt (mem_univ x)).map A :=
      Module.Basis.eq_of_apply_eq fun j => by
        rw [IsLocalFrameOn.toBasisAt_coe, Module.Basis.map_apply, IsLocalFrameOn.toBasisAt_coe]
        exact pushFrame_apply Φ e j x
    rw [hb, Module.Basis.map_repr, LinearEquiv.trans_apply, huu' x]
    exact congrArg (fun v => (he.toBasisAt (mem_univ x)).repr v i) (A.symm_apply_apply (u x))
  simp only [direction, hc]

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- The angular form of a pushed map pulls back to that of the map. -/
theorem pullback_angularForm_symm (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') {θ : Y → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) :
    pullback (𝓡 3) (𝓡 3) Φ (angularForm (𝓡 3) (θ ∘ Φ.symm)) = angularForm (𝓡 3) θ := by
  funext x
  ext v
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x (v 0) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (θ ∘ Φ.symm) (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x (v 0)) := by
    have h := mfderiv_comp_apply (f := Φ) (g := θ ∘ Φ.symm) x
      ((hθ.comp Φ.symm.contMDiff).mdifferentiable (by simp) _)
      (Φ.mdifferentiable (by simp) x) (v 0)
    rwa [show ((θ ∘ Φ.symm) ∘ Φ : Y → ℂ) = θ from
      funext fun q => congrArg θ (Φ.symm_apply_apply q)] at h
  show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) ((θ ∘ Φ.symm) (Φ x)) *
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (θ ∘ Φ.symm) (Φ x)
        (mfderiv (𝓡 3) (𝓡 3) Φ x (v 0)))).im =
    (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (θ x) *
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x (v 0))).im
  rw [Function.comp_apply, Φ.symm_apply_apply]
  exact congrArg (fun w : ℂ => (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (θ x) * w).im) hd.symm

/-- The half Chern form of a pushed field pulls back to that of the field. -/
theorem pullback_halfChernForm_eq_of_mfderiv (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (pushFrame Φ e) univ)
    {u : ∀ q : Y, TangentSpace (𝓡 3) q} {u' : ∀ q : Y', TangentSpace (𝓡 3) q}
    (huu' : ∀ q, u' (Φ q) = mfderiv (𝓡 3) (𝓡 3) Φ q (u q))
    (hn : MDifferentiable (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (direction he u))
    (hn' : MDifferentiable (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (direction he' u')) :
    pullback (𝓡 3) (𝓡 3) Φ (halfChernForm he' u') = halfChernForm he u := by
  have hdir : direction he' u' ∘ Φ = direction he u :=
    funext (direction_eq_of_mfderiv Φ he he' huu')
  have key : pullback (𝓡 3) (𝓡 3) Φ
      (pullback (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (direction he' u') solidAngle) =
      pullback (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (direction he u) solidAngle := by
    rw [← hdir]
    funext x
    ext v
    simp only [pullback_apply, mfderiv_comp x (hn' (Φ x)) (Φ.mdifferentiable (by simp) x)]
    rfl
  show pullback (𝓡 3) (𝓡 3) Φ ((2 : ℝ)⁻¹ • detChernForm he' u') = (2 : ℝ)⁻¹ • detChernForm he u
  rw [detChernForm_eq_pullback he' u' hn', detChernForm_eq_pullback he u hn, pullback_smul,
    pullback_smul, key]

/-- **The degree is kept by orientation preserving diffeomorphisms.** -/
theorem degree_pushforward [T2Space Y] [CompactSpace Y] [T2Space Y'] [CompactSpace Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (pushFrame Φ e) univ)
    {u : ∀ q : Y, TangentSpace (𝓡 3) q} {u' : ∀ q : Y', TangentSpace (𝓡 3) q}
    (huu' : ∀ q, u' (Φ q) = mfderiv (𝓡 3) (𝓡 3) Φ q (u q))
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y'))) (hu'0 : ∀ x, u' x ≠ 0)
    {θ : Y → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) :
    IsTuraevClass.degree o' he' (θ ∘ Φ.symm) u' = IsTuraevClass.degree o he θ u := by
  have hn := contMDiff_direction he u hu hu0
  have hn' := contMDiff_direction he' u' hu' hu'0
  have hsm : IsSmoothForm (𝓡 3) (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (angularForm (𝓡 3) (θ ∘ Φ.symm)) (halfChernForm he' u')) :=
    IsSmoothForm.wedgeOne _
      (CircleLattice.smooth_closed_angularForm (hθ.comp Φ.symm.contMDiff) fun x => hθ1 _).1
      (isSmoothForm_halfChernForm he' u' hn')
  rw [IsTuraevClass.degree, IsTuraevClass.degree,
    ← integral_pullback_of_preserves (by simp) Φ hΦ hsm,
    pullback_wedgeOne, pullback_angularForm_symm Φ hθ,
    pullback_halfChernForm_eq_of_mfderiv Φ he he' huu' (hn.mdifferentiable (by simp))
      (hn'.mdifferentiable (by simp))]

end FurtherProofs.RationalSurgery.SeibergWitten

namespace FurtherProofs.RationalSurgery.HeegaardFloer

open _root_.HeegaardFloer
open FurtherProofs.RationalSurgery
open FloerAnalysis
  (mk_pushField_eq_of_isCarriedBy isRelativeVectorField_pushField pushField_diffeomorph_apply)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] {g : ℕ}
  {H₁ H₂ : Set Y} {α β : Fin g → Circle → Y}

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- A diffeomorphism carries disc systems to disc systems. -/
theorem HasChernPairing.IsDiscSystem.image (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') {H H' : Set Y}
    {c : Fin g → Circle → Y} {F : Fin g → Metric.closedBall (0 : ℂ) 1 → Y}
    (h : HasChernPairing.IsDiscSystem H H' c F) :
    HasChernPairing.IsDiscSystem (Φ '' H) (Φ '' H') (fun i => Φ ∘ c i) fun i => Φ ∘ F i := by
  have hinj : Function.Injective (Φ : Y → Y') := Φ.injective
  refine ⟨fun i => ⟨Φ.toHomeomorph.isEmbedding.comp (h.1 i).1, ?_, fun z => ?_, fun z u hz => ?_⟩,
    fun i j hij => ?_⟩
  · rw [range_comp]
    exact image_mono (h.1 i).2.1
  · show Φ (F i z) ∈ Φ '' H' ↔ _
    rw [hinj.mem_set_image]
    exact (h.1 i).2.2.1 z
  · exact congrArg Φ ((h.1 i).2.2.2 z u hz)
  · simp only [range_comp]
    exact (disjoint_image_iff hinj).2 (h.2 hij)

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- A diffeomorphism carries a map dual to a domain to a map dual to the image domain. -/
theorem HasChernPairing.IsDual.image (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') {φ : Y → ℤ} {θ : Y → ℂ}
    (h : HasChernPairing.IsDual H₁ H₂ α β φ θ) :
    HasChernPairing.IsDual (Φ '' H₁) (Φ '' H₂) (fun i => Φ ∘ α i) (fun i => Φ ∘ β i)
      (φ ∘ Φ.symm) (θ ∘ Φ.symm) := by
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, hθ₁, hθ₂, hd⟩ := h
  have hinj : Function.Injective (Φ : Y → Y') := Φ.injective
  have hset : ∀ {H : Set Y} {F : Fin g → Metric.closedBall (0 : ℂ) 1 → Y} {y : Y'},
      y ∈ Φ '' H \ ⋃ i, range (Φ ∘ F i) → Φ.symm y ∈ H \ ⋃ i, range (F i) := by
    rintro H F y ⟨⟨x, hx, rfl⟩, hn⟩
    rw [Φ.symm_apply_apply]
    refine ⟨hx, fun hm => hn ?_⟩
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, z, congrArg Φ hz⟩
  refine ⟨fun i => Φ ∘ F₁ i, fun i => Φ ∘ F₂ i, f₁ ∘ Φ.symm, f₂ ∘ Φ.symm, hF₁.image Φ,
    hF₂.image Φ, hc₁.comp Φ.symm.continuous.continuousOn fun y hy => hset hy,
    hc₂.comp Φ.symm.continuous.continuousOn fun y hy => hset hy,
    fun y hy => hθ₁ _ (hset hy), fun y hy => hθ₂ _ (hset hy), ?_⟩
  rintro y ⟨hy, hn⟩
  rw [← image_inter hinj] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simp only [Function.comp_apply, Φ.symm_apply_apply]
  refine hd x ⟨hx, fun hm => hn ?_⟩
  rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_union]
  exact mem_image_of_mem _ hm

variable [T2Space Y] [CompactSpace Y] [T2Space Y'] [CompactSpace Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}

/-- **An orientation preserving diffeomorphism keeps the pairing.** -/
theorem HasChernPairing.image {φ : Y → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} {k : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s k) (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (hs : FloerAnalysis.IsCarriedBy Φ s s') :
    HasChernPairing o' (Φ '' H₁) (Φ '' H₂) (fun i => Φ ∘ α i) (fun i => Φ ∘ β i)
      (φ ∘ Φ.symm) s' k := by
  obtain ⟨e, he, u, hu, θ, ho, hus, hsm, hθ, hθ1, hd, hk⟩ := h
  have hsm' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, pushField (𝓡 3) (𝓡 3) Φ u y⟩ : TangentBundle (𝓡 3) Y')) := by
    have h' := contMDiffOn_pushField Φ.injective Φ.isLocalDiffeomorph isOpen_univ hsm.contMDiffOn
    rw [image_univ, Φ.surjective.range_eq] at h'
    exact contMDiffOn_univ.1 h'
  have he' := isLocalFrameOn_pushFrame Φ he
  refine ⟨pushFrame Φ e, he', _, isRelativeVectorField_pushField Φ hu, θ ∘ Φ.symm,
    fun y => orientation_pushFrame finrank_euclideanSpace_fin finrank_euclideanSpace_fin Φ hΦ he
      he' ho y,
    mk_pushField_eq_of_isCarriedBy Φ hs hu hus, hsm', hθ.comp Φ.symm.contMDiff,
    fun y => hθ1 _, hd.image Φ, ?_⟩
  rw [hk, SeibergWitten.degree_pushforward Φ hΦ he he'
    (pushField_diffeomorph_apply Φ u) hsm hu.2.1 hsm'
    (isRelativeVectorField_pushField Φ hu).2.1 hθ hθ1]

/-- A domain of the image diagram, carried back, and its pairing. -/
theorem HasChernPairing.of_image {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} {φ' : Y' → ℤ} {k : ℤ}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : FloerAnalysis.IsCarriedBy Φ s s')
    (h : HasChernPairing o' (Φ '' H₁) (Φ '' H₂) (fun i => Φ ∘ α i) (fun i => Φ ∘ β i) φ' s' k) :
    HasChernPairing o H₁ H₂ α β (φ' ∘ Φ) s k := by
  have h' := h.image Φ.symm hΦ.diffeomorph_symm (FloerAnalysis.IsCarriedBy.symm Φ hs)
  have e : ∀ y, Φ.symm.symm y = Φ y := fun _ => rfl
  simpa [image_image, Function.comp_def, e] using h'

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] [T2Space Y] [CompactSpace Y] [T2Space Y']
  [CompactSpace Y'] in
/-- The surface off the circles is carried to the surface off the circles. -/
theorem image_surface_sdiff (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') :
    (Φ '' H₁ ∩ Φ '' H₂) \ (Manifold3.circleSet (fun i => Φ ∘ α i) ∪
      Manifold3.circleSet fun i => Φ ∘ β i) =
      Φ '' ((H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β)) := by
  have hinj : Function.Injective (Φ : Y → Y') := Φ.injective
  rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_inter hinj,
    Manifold3.image_sdiff_union hinj]

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] [T2Space Y] [CompactSpace Y] [T2Space Y']
  [CompactSpace Y'] in
/-- A periodic domain of the image diagram, carried back. -/
theorem isPeriodicDomain_comp_diffeomorph (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') {z : Y} {φ' : Y' → ℤ}
    (h : Manifold3.IsPeriodicDomain (Φ '' H₁ ∩ Φ '' H₂) (Manifold3.circleSet fun i => Φ ∘ α i)
      (Manifold3.circleSet fun i => Φ ∘ β i) {Φ z} φ') :
    Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β) {z}
      (φ' ∘ Φ) := by
  have hinj : Function.Injective (Φ : Y → Y') := Φ.injective
  rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_inter hinj,
    ← image_singleton] at h
  exact Manifold3.IsPeriodicDomain.comp Φ.toHomeomorph.isEmbedding h

variable {z : Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {s' : Manifold.VectorFieldClass (𝓡 3) Y'}

/-- An orientation preserving diffeomorphism keeps weak admissibility. -/
theorem IsWeaklyAdmissible.image (h : IsWeaklyAdmissible o H₁ H₂ α β z s)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : FloerAnalysis.IsCarriedBy Φ s s') :
    IsWeaklyAdmissible o' (Φ '' H₁) (Φ '' H₂) (fun i => Φ ∘ α i) (fun i => Φ ∘ β i) (Φ z)
      s' := by
  intro φ' hper hne hpair
  simp only [image_surface_sdiff, exists_mem_image] at hne ⊢
  exact h (φ' ∘ Φ) (isPeriodicDomain_comp_diffeomorph Φ hper) hne
    (HasChernPairing.of_image Φ hΦ hs hpair)

/-- An orientation preserving diffeomorphism keeps strong admissibility. -/
theorem IsStronglyAdmissible.image (h : IsStronglyAdmissible o H₁ H₂ α β z s)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : FloerAnalysis.IsCarriedBy Φ s s') :
    IsStronglyAdmissible o' (Φ '' H₁) (Φ '' H₂) (fun i => Φ ∘ α i) (fun i => Φ ∘ β i) (Φ z)
      s' := by
  intro φ' hper hne n hpair
  simp only [image_surface_sdiff, exists_mem_image] at hne ⊢
  exact h (φ' ∘ Φ) (isPeriodicDomain_comp_diffeomorph Φ hper) hne n
    (HasChernPairing.of_image Φ hΦ hs hpair)

end FurtherProofs.RationalSurgery.HeegaardFloer

end
