/-
Systems of orientations carried between a based diagram and its image, on selected generators.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.CarriedSystems
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedGroups
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.SelectedCounts

/-!
# Carried systems and selected generators

The systems carried between a based diagram and its image under a diffeomorphism have, for every
set of generators of the image, the same groups as on the generators that go into it.

## Main results

* `FarFloer.Sutured.nonempty_hatGroupOn_equiv_of_diskSign_eq`: equal signs give equal groups.
* `FarFloer.Sutured.exists_pushed_system_on`: to the image.
* `FarFloer.Sutured.exists_pulled_system_on`: back from it.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Orientation FloerAnalysis.SymFamily FarFloer.Based

noncomputable section

namespace FarFloer.Sutured

/-- Systems with the same signs of the discs of a path have the same groups at it. -/
theorem nonempty_hatGroupOn_equiv_of_diskSign_eq {E : BasedDiagram} {A : AnalyticData E}
    (o : Systems A)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d))}
    (õ : CoherentOrientation 𝒥 (torus (range ∘ E.lower)) (torus (range ∘ E.upper)))
    (K : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d))
    (G : Set E.Generator)
    (hs : ∀ (x y : E.Generator) φ O,
      õ.diskSign (x := x) (y := y) K φ O = o.diskSign (x := x) (y := y) K φ O) :
    Nonempty (hatGroupOn o K G ≃+ õ.signedHomology K (IsHatClass E) G) := by
  classical
  have : Finite E.Generator := E.finite_generator
  exact nonempty_signedHomology_addEquiv_of_counts o õ (Equiv.refl _) fun x y =>
    finsum_congr fun φ => if_congr Iff.rfl (finsum_congr fun O => finsum_congr fun _ =>
      hs x.1 y.1 φ O) rfl

variable (D : BasedDiagram) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
  (hh : IsOrientationPreservingOn h univ)
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}
  (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
  (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
  (hΦ : ∀ (x y : D.Generator)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
    IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y u →
      ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
        ((symmetricMap h).comp u)
        (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
          (torus (range ∘ (D.pushforward h hh).upper))
          (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))

include hA hB hΦ

omit hΦ in
/-- The generators that go back into a set. -/
theorem image_intersectionImage_symm (G : Set (D.pushforward h hh).Generator) :
    FarFloer.Sutured.intersectionImage (FarFloer.Sutured.image_symm_eq (D.image_torus_push h hA))
      (FarFloer.Sutured.image_symm_eq (D.image_torus_push h hB)) '' G =
        D.pushGenerator h hh ⁻¹' G := by
  ext x
  have key : ∀ y : (D.pushforward h hh).Generator,
      FarFloer.Sutured.intersectionImage (FarFloer.Sutured.image_symm_eq (D.image_torus_push h hA))
        (FarFloer.Sutured.image_symm_eq (D.image_torus_push h hB)) y = x ↔
          y = D.pushGenerator h hh x := by
    intro y
    refine ⟨fun e => Subtype.ext ?_, fun e => Subtype.ext ?_⟩
    · show y.1 = symmetricHomeomorph h x.1
      rw [← hA _ x.2.1, ← e]
      exact (Φ.apply_symm_apply _).symm
    · show Φ.symm y.1 = x.1
      rw [e]
      show Φ.symm (symmetricHomeomorph h x.1) = x.1
      rw [← hA _ x.2.1]
      exact Φ.symm_apply_apply _
  exact ⟨fun ⟨y, hy, e⟩ => by rwa [mem_preimage, ← (key y).1 e], fun hx =>
    ⟨_, hx, (key _).2 rfl⟩⟩

omit hΦ in
/-- The images of the generators that go into a set. -/
theorem image_intersectionImage (G : Set (D.pushforward h hh).Generator) :
    FarFloer.Sutured.intersectionImage (D.image_torus_push h hA) (D.image_torus_push h hB) ''
      (D.pushGenerator h hh ⁻¹' G) = G := by
  have key : ∀ x : D.Generator, FarFloer.Sutured.intersectionImage (D.image_torus_push h hA)
      (D.image_torus_push h hB) x = D.pushGenerator h hh x := fun x => Subtype.ext (hA _ x.2.1)
  rw [image_congr fun x _ => key x]
  exact image_preimage_eq _ (D.pushGenerator h hh).surjective

variable {A' : AnalyticData (D.pushforward h hh)}
  (hP : ∀ K, A'.IsPath K → IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (pullbackPath Φ K))

include hP

/-- **The pushed system.**  A system for all tamed paths gives one for the data on the image with
the same groups of all sets of generators. -/
theorem exists_pushed_system_on
    (õ : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :
    ∃ o' : Systems A', ∀ K, A'.IsPath K → ∀ G : Set (D.pushforward h hh).Generator,
      Nonempty (hatGroupOn o' K G ≃+ õ.signedHomology (pullbackPath Φ K) (IsHatClass D)
        (D.pushGenerator h hh ⁻¹' G)) := by
  have hα : Φ '' torus (range ∘ D.lower) = torus (range ∘ (D.pushforward h hh).lower) :=
    D.image_torus_push h hA
  have hβ : Φ '' torus (range ∘ D.upper) = torus (range ∘ (D.pushforward h hh).upper) :=
    D.image_torus_push h hB
  have hPc : ContinuousOn (pullbackPath Φ) {K | A'.IsPath K} := fun K hK =>
    (tendsto_pullbackPath Φ hK.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hPi : ∀ K ∈ {K | A'.IsPath K}, Intertwines Φ.symm K (pullbackPath Φ K) := fun K _ =>
    (intertwines_pullbackPath Φ K).symm
  have hP' : MapsTo (pullbackPath Φ) {K | A'.IsPath K}
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} :=
    fun K hK => hP K hK
  refine ⟨FarFloer.Sutured.pullbackOrientation (FarFloer.Sutured.image_symm_eq hα)
    (FarFloer.Sutured.image_symm_eq hβ) hP'
    hPc hPi õ, fun K hK G => ?_⟩
  have hC : ∀ (x' y' : (D.pushforward h hh).Generator) φ',
      IsHatClass D (FarFloer.Sutured.intersectionImage (FarFloer.Sutured.image_symm_eq hα)
        (FarFloer.Sutured.image_symm_eq hβ)
          x') (FarFloer.Sutured.intersectionImage (FarFloer.Sutured.image_symm_eq hα)
            (FarFloer.Sutured.image_symm_eq hβ) y')
        (FarFloer.Sutured.classImage (FarFloer.Sutured.image_symm_eq hα)
          (FarFloer.Sutured.image_symm_eq hβ) rfl rfl φ') ↔
      IsHatClass (D.pushforward h hh) x' y' φ' := by
    rintro x' y' ⟨u⟩
    refine (D.isHatClass_classImage_iff h hh hA hB hΦ (x' := x') (y' := y')
      (Φ.apply_symm_apply _) (Φ.apply_symm_apply _) _).symm.trans (iff_of_eq (congrArg _ ?_))
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w => Φ.apply_symm_apply _))
  obtain ⟨e⟩ := FarFloer.Sutured.nonempty_signedHomology_pullback
    (FarFloer.Sutured.image_symm_eq hα) (FarFloer.Sutured.image_symm_eq hβ) hP' hPc hPi õ
    (J := K) hK (C := IsHatClass (D.pushforward h hh))
    (C' := IsHatClass D) hC G
  rw [image_intersectionImage_symm D h hh hA hB G] at e
  exact ⟨e⟩

/-- **The pulled system.**  Every system for the data on the image has one for all tamed paths
with the same groups of all sets of generators. -/
theorem exists_pulled_system_on (o' : Systems A') :
    ∃ õ : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      ∀ K, A'.IsPath K → ∀ G : Set (D.pushforward h hh).Generator,
        Nonempty (hatGroupOn o' K G ≃+ õ.signedHomology (pullbackPath Φ K) (IsHatClass D)
          (D.pushGenerator h hh ⁻¹' G)) := by
  have : NeZero (D.pushforward h hh).d := ⟨(D.pushforward h hh).d_pos.ne'⟩
  have hα : Φ '' torus (range ∘ D.lower) = torus (range ∘ (D.pushforward h hh).lower) :=
    D.image_torus_push h hA
  have hβ : Φ '' torus (range ∘ D.upper) = torus (range ∘ (D.pushforward h hh).upper) :=
    D.image_torus_push h hB
  have hl := fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k)
  have hu := fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu
  obtain ⟨O⟩ := nonempty_coherentOrientation hF
    (P := {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) fun _ h => h
  -- the base system on the image
  let B : Set (EndomorphismPath 𝓘(ℝ, Fin (D.pushforward h hh).d → ℂ)
      (SymmetricProductSpace (D.pushforward h hh).Surface (D.pushforward h hh).d)) :=
    {K | IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) K ∧
      IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (pullbackPath Φ K)}
  have hBmaps : MapsTo (pullbackPath Φ) B
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} := fun _ hK => hK.2
  have hBc : ContinuousOn (pullbackPath Φ) B := fun K hK =>
    (tendsto_pullbackPath Φ hK.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  set Ob := FarFloer.Sutured.pullbackOrientation (FarFloer.Sutured.image_symm_eq hα)
    (FarFloer.Sutured.image_symm_eq hβ)
    hBmaps hBc (fun K _ => (intertwines_pullbackPath Φ K).symm) O with hOb
  -- the twist
  have hl' := fun k => contMDiff_circle_angle ((D.pushforward h hh).lower_isSmoothEmbedding k)
  have hu' := fun k => contMDiff_circle_angle ((D.pushforward h hh).upper_isSmoothEmbedding k)
  obtain ⟨F', hF'⟩ :=
    exists_framedTori (D.pushforward h hh).isCurveFamily_lower
      (D.pushforward h hh).isCurveFamily_upper (D.pushforward h hh).crosses hl' hu'
  have hJi := A'.toNearlySymmetricData.isPath_complexStructurePath
  have hsub : {K | A'.IsPath K} ⊆ B := fun K hK => ⟨hK.1, hP K hK⟩
  obtain ⟨o₂, ho₂⟩ := Signs.exists_extension_of_base
    (hasFlatCharts_tori (D.pushforward h hh).isCurveFamily_lower
      (D.pushforward h hh).isCurveFamily_upper (D.pushforward h hh).crosses hl' hu') hF'
    (paths_subset_tamed A') (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁) hJi
    (fun _ _ _ => rfl)
    (fun _ _ _ w hw hwx hε =>
      Signs.hasSignRatio_one_of_boundary_const F' hJi (fun _ _ _ => rfl) ⟨w, hw, rfl, hwx⟩ hε)
    Ob hsub o'
  -- carried back
  have hback : ∀ J, pullbackPath Φ (pullbackPath Φ.symm J) = J := fun J =>
    (eq_pullbackPath (intertwines_pullbackPath Φ.symm J).symm).symm
  have hQmaps : MapsTo (pullbackPath Φ.symm)
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} B := fun J hJ =>
    ⟨(isAlmostComplexPath_iff (intertwines_pullbackPath Φ.symm J)).1 hJ.1,
      (hback J).symm ▸ hJ⟩
  have hQc : ContinuousOn (pullbackPath Φ.symm)
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} := fun J hJ =>
    (tendsto_pullbackPath Φ.symm hJ.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hQi : ∀ J ∈ {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J},
      Intertwines Φ J (pullbackPath Φ.symm J) := fun J _ =>
    (intertwines_pullbackPath Φ.symm J).symm
  refine ⟨FarFloer.Sutured.pullbackOrientation hα hβ hQmaps hQc hQi o₂, fun K hK G => ?_⟩
  obtain ⟨e⟩ := FarFloer.Sutured.nonempty_signedHomology_pullback hα hβ hQmaps hQc hQi o₂
    (J := pullbackPath Φ K) (hP K hK) (C := IsHatClass D) (C' := IsHatClass (D.pushforward h hh))
    (fun x y φ => D.isHatClass_classImage_iff h hh hA hB hΦ rfl rfl φ)
    (D.pushGenerator h hh ⁻¹' G)
  rw [image_intersectionImage D h hh hA hB G,
    show pullbackPath Φ.symm (pullbackPath Φ K) = K from
      (eq_pullbackPath (intertwines_pullbackPath Φ K).symm).symm] at e
  obtain ⟨e₂⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq o' o₂ K G fun x y φ P =>
    Signs.diskSign_eq_of_sign_eq (o := o') hK (hsub hK) (fun r b hr hb => ho₂ φ K r b hK hr hb) P
  exact ⟨e₂.trans e.symm⟩

end FarFloer.Sutured

end
