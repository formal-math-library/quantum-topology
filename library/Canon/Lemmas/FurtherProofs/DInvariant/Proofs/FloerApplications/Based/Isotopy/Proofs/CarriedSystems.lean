import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.PullbackClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.SamePaths

/-!
# Systems of a diagram and of its image

Let a diffeomorphism of the symmetric products be entrywise a diffeomorphism of the surfaces on the
tori and homotopic to it on Whitney discs, and let the pullbacks of the paths of data on the image
be tamed.  A system for all tamed paths of the diagram gives one for the data on the image with the
same hat groups at corresponding paths.  Conversely every system for the data is given by one:
after a twist it is the restriction of the carried system, which is carried back.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram.nonempty_hatGroup_equiv_of_diskSign_eq`:
  equal signs give equal groups.
* `FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram.exists_pushed_system`: to the image.
* `FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram.exists_pulled_system`: back from it.
-/

open scoped Manifold ContDiff Topology

open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Orientation FloerAnalysis.SymFamily

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram

open _root_.FarFloer _root_.FarFloer.Based

open FurtherProofs.DInvariant

/-- Systems with the same signs of the discs of a path have the same hat group at it. -/
theorem nonempty_hatGroup_equiv_of_diskSign_eq {E : BasedDiagram} {A : Based.AnalyticData E}
    (o : Systems A)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d))}
    (õ : CoherentOrientation 𝒥 (torus (range ∘ E.lower)) (torus (range ∘ E.upper)))
    (K : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d))
    (hs : ∀ (x y : E.Generator) φ O,
      õ.diskSign (x := x) (y := y) K φ O = o.diskSign (x := x) (y := y) K φ O) :
    Nonempty (hatGroup o K ≃+ õ.signedHomology K (IsHatClass E) univ) := by
  classical
  refine Sutured.nonempty_cyclesModBoundaries_equiv (LinearEquiv.refl ℤ _) fun v => ?_
  refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℤ) (funext fun x =>
    finsum_congr fun y => congrArg (Finsupp.single y) (finsum_congr fun φ => ?_))) v
  exact if_congr Iff.rfl (finsum_congr fun P => finsum_congr fun _ => hs x.1 y.1 φ P) rfl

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

/-- The hat classes are matched. -/
theorem isHatClass_classImage_iff {x y : D.Generator} {x' y' : (D.pushforward h hh).Generator}
    (hx : Φ x.1 = x'.1) (hy : Φ y.1 = y'.1)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    IsHatClass (D.pushforward h hh) x' y'
        (Sutured.classImage (D.image_torus_push h hA) (D.image_torus_push h hB) hx hy φ) ↔
      IsHatClass D x y φ := by
  obtain rfl : x' = D.pushGenerator h hh x := Subtype.ext (hx.symm.trans (hA _ x.2.1))
  obtain rfl : y' = D.pushGenerator h hh y := Subtype.ext (hy.symm.trans (hA _ y.2.1))
  rw [show Sutured.classImage (D.image_torus_push h hA) (D.image_torus_push h hB) hx hy φ =
    D.pushClass h hh x.1 y.1 φ from D.classImage_eq_pushClass h hh hA hB hΦ x y φ]
  exact D.isHatClass_pushClass_iff h hh x y φ

variable {A' : Based.AnalyticData (D.pushforward h hh)}
  (hP : ∀ K, A'.IsPath K → IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (pullbackPath Φ K))

include hP

/-- **The pushed system.**  A system for all tamed paths gives one for the data on the image with
the same hat groups. -/
theorem exists_pushed_system
    (õ : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :
    ∃ o' : Systems A', ∀ K, A'.IsPath K →
      Nonempty (hatGroup o' K ≃+ õ.signedHomology (pullbackPath Φ K) (IsHatClass D) univ) := by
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
  refine ⟨Sutured.pullbackOrientation (Sutured.image_symm_eq hα) (Sutured.image_symm_eq hβ) hP'
    hPc hPi õ, fun K hK => ?_⟩
  have hC : ∀ (x' y' : (D.pushforward h hh).Generator) φ',
      IsHatClass D (Sutured.intersectionImage (Sutured.image_symm_eq hα) (Sutured.image_symm_eq hβ)
          x') (Sutured.intersectionImage (Sutured.image_symm_eq hα) (Sutured.image_symm_eq hβ) y')
        (Sutured.classImage (Sutured.image_symm_eq hα) (Sutured.image_symm_eq hβ) rfl rfl φ') ↔
      IsHatClass (D.pushforward h hh) x' y' φ' := by
    rintro x' y' ⟨u⟩
    refine (D.isHatClass_classImage_iff h hh hA hB hΦ (x' := x') (y' := y')
      (Φ.apply_symm_apply _) (Φ.apply_symm_apply _) _).symm.trans (iff_of_eq (congrArg _ ?_))
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w => Φ.apply_symm_apply _))
  obtain ⟨e⟩ := Sutured.nonempty_signedHomology_pullback (Sutured.image_symm_eq hα)
    (Sutured.image_symm_eq hβ) hP' hPc hPi õ (J := K) hK (C := IsHatClass (D.pushforward h hh))
    (C' := IsHatClass D) hC univ
  rw [image_univ, Equiv.range_eq_univ] at e
  exact ⟨e⟩

/-- **The pulled system.**  Every system for the data on the image has one for all tamed paths
with the same hat groups. -/
theorem exists_pulled_system (o' : Systems A') :
    ∃ õ : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      ∀ K, A'.IsPath K →
        Nonempty (hatGroup o' K ≃+ õ.signedHomology (pullbackPath Φ K) (IsHatClass D) univ) := by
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
  set Ob := Sutured.pullbackOrientation (Sutured.image_symm_eq hα) (Sutured.image_symm_eq hβ)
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
  refine ⟨Sutured.pullbackOrientation hα hβ hQmaps hQc hQi o₂, fun K hK => ?_⟩
  obtain ⟨e⟩ := Sutured.nonempty_signedHomology_pullback hα hβ hQmaps hQc hQi o₂
    (J := pullbackPath Φ K) (hP K hK) (C := IsHatClass D) (C' := IsHatClass (D.pushforward h hh))
    (fun x y φ => D.isHatClass_classImage_iff h hh hA hB hΦ rfl rfl φ) univ
  rw [image_univ, Equiv.range_eq_univ,
    show pullbackPath Φ.symm (pullbackPath Φ K) = K from
      (eq_pullbackPath (intertwines_pullbackPath Φ K).symm).symm] at e
  obtain ⟨e₂⟩ := nonempty_hatGroup_equiv_of_diskSign_eq o' o₂ K fun x y φ P =>
    Signs.diskSign_eq_of_sign_eq (o := o') hK (hsub hK) (fun r b hr hb => ho₂ φ K r b hK hr hb) P
  exact ⟨e₂.trans e.symm⟩

end FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram

end
