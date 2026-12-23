/-
The maps over the integers of the deformations of a diagram of genus one.
-/
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FurtherNotions.SignedEdges.DeformationIsotopy
import Canon.Lemmas.FurtherNotions.SignedEdges.IsotopySigns
import Canon.Lemmas.FurtherNotions.SignedEdges.SurfaceMaps

/-!
# Deformations of a diagram of genus one to itself

On a diagram of genus one without strips of Maslov index zero, a deformation of the analytic data
that leads back to the diagram matches each generator with itself with a sign.  The identification
of the two ends is isotopic to the identity, so the signs that it carries are the ratio of the two
coherent systems, as for a change of path.  So the maps of such deformations are unique up to sign,
compose up to sign, and from a path and a system to themselves are the identity or its negative.

## Main results

* `FurtherNotions.SignedEdges.exists_tamedSystem`: a system of the diagram extends to all tamed paths.
* `FurtherNotions.SignedEdges.hasSignRatio_of_isGenericDeformation`: the signs of a deformation.
* `FurtherNotions.SignedEdges.isMatching_of_isSignedDeformation`: its maps are signed matchings.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence FarFloer.Signs
open FarFloer.Sutured (pushRep)
open FurtherProofs.ContactClass (carriedPath intertwines_carriedPath)

noncomputable section

namespace FurtherNotions.SignedEdges

/-- On a surface the paths of a family of almost complex structures are tamed if one of them is. -/
theorem isTamedPath_of_isAlmostComplexFamily {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} (hd : d = 1)
    (F : FramedTori (d := d) Tα Tβ) {N : StripFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hN : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) N) {t₀ : ℝ}
    (h : IsTamedPath Tα Tβ fun s => N s t₀) (t : ℝ) : IsTamedPath Tα Tβ fun s => N s t := by
  refine ⟨⟨fun s hs => hN.1 s hs t, hN.2.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk
    contMDiff_snd).contMDiffOn fun a ha => ⟨⟨ha.1, mem_univ t⟩, mem_univ _⟩⟩, fun x =>
      ⟨standardForm d, isTamingForm_standardForm d, fun s hs v hv => ?_,
        isotropic_surface hd F (isTamingForm_standardForm d) x⟩⟩
  subst hd
  obtain ⟨γ, hγ, hpos, -⟩ := h.2 x
  exact (taming_pos_iff (isTamingForm_standardForm 1) hv).2 (im_div_pos hN x hv hv hs hs (t₀ := t₀)
    ((taming_pos_iff hγ hv).1 (hpos s hs v hv)))

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {o o' : D.Orientations} {J J' : D.StructurePath}

/-- The tamed paths of structures on the symmetric product of a diagram. -/
abbrev tamedPaths (D : AnalyticDiagram X.orientation) : Set D.StructurePath :=
  {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}

/-- A system of orientations of the diagram is the restriction of one for all tamed paths. -/
theorem exists_tamedSystem (hg : 0 < D.genus) (o : D.Orientations) :
    ∃ P : CoherentOrientation (tamedPaths D) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      ∀ ⦃x y : D.Generator⦄ (φ : SurfaceClass D x y) J r b, J ∈ diagramPaths D → r.IsOver φ →
        b.IsFraming (r.operator J) (stripSections _) (stripTargets _) (stripForms _) →
          P.sign φ J r b = CoherentOrientation.sign o φ J r b := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have := NeZero.mk hd.ne'
  have : CompactSpace D.SymProduct := compactSpace_symmetricProduct (AnalyticBridge.pointed D hd)
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  have hJ : complexStructurePath D.SymProduct ∈ diagramPaths D :=
    (AnalyticBridge.data D hd).isPath_complexStructurePath
  exact exists_extension (hasFlatCharts_of_analyticDiagram D) hF (fun _ h => D.isTamedPath h)
    (fun J₀ h₀ J₁ h₁ => exists_joiningPath D hg h₀ h₁) hJ (fun _ _ _ => rfl)
    (fun _ _ _ w hw hwx hε => hasSignRatio_one_of_const F hJ (fun _ _ _ => rfl)
      ⟨w, hw, rfl, hwx⟩ hε) o

section Deformation

variable {T : ℝ} {E : ℝ → AnalyticDiagram X.orientation} {F : ∀ t, D.SymProduct → (E t).SymProduct}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
  {Φ : D.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ),
    𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯ D.SymProduct}

/-- After the deformation its structures are those of the second path, pulled back. -/
theorem eq_carriedPath_of_isGenericDeformation (h : IsGenericDeformation D J D J' T E F Φ K) {t : ℝ}
    (ht : T < t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : K r t = carriedPath Φ.symm J' r := by
  obtain ⟨⟨U, -, -, -, hlate, -⟩, -⟩ := h
  have h1 : Intertwines Φ (carriedPath Φ.symm J') J' := (intertwines_carriedPath Φ.symm J').symm
  exact funext fun x => ContinuousLinearMap.ext fun v =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
      (((hlate t ht).2 r hr x v).trans (h1 r x v).symm)

/-- The family of a deformation begins at its first path. -/
theorem beginsAt_of_isGenericDeformation (h : IsGenericDeformation D J D J' T E F Φ K) :
    BeginsAt K J T := by
  have h' := h
  obtain ⟨⟨U, -, hK, hearly, -, -⟩, -⟩ := h'
  exact ⟨hK, fun t ht s hs => (hearly t ht).2 s hs, fun t ht t' ht' s hs =>
    (eq_carriedPath_of_isGenericDeformation h ht hs).trans
      (eq_carriedPath_of_isGenericDeformation h ht' hs).symm⟩

/-- **The signs of a deformation** at the generators are the ratio of the two systems. -/
theorem hasSignRatio_of_isGenericDeformation (hg : D.genus = 1) (hJ : J ∈ diagramPaths D)
    {F' : D.SymProduct → D.SymProduct} (h : IsGenericDeformation D J D J' T E F F' K)
    {ε : D.Generator → ℤˣ}
    (hc : CarriesOrientation univ F' (fun τ r => K r (sweepTime T τ)) J' o o' ε) {x y : D.Generator}
    (φ : SurfaceClass D x y) : HasSignRatio o o' φ (ε x * ε y) := by
  have hg0 : 0 < D.genus := by omega
  have hd : D.genus + 1 - 1 = 1 := by omega
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨Ψ, hΨ, h0, rfl, hfix⟩ := exists_isotopy_of_isGenericDeformation hg h
  obtain ⟨u, hu⟩ := exists_hasSignRatio_of_analyticDiagram D hg0 o o' φ
  obtain ⟨-, r, -, -, hr, -⟩ := exists_framed_operator D hg0 φ
  obtain ⟨P, hP⟩ := exists_tamedSystem hg0 o'
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  have hT : HasTransports (tamedPaths D) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) :=
    hasTransports_of_tamed hF fun _ h => h
  have hK := beginsAt_of_isGenericDeformation h
  have hj := hK.isTamedJoining hd (D.isTamedPath hJ) F
  have hJ' : J' ∈ diagramPaths D := hc.2.1
  have s0 : sweepTime T 0 < -T := by
    rw [sweepTime]
    linarith [le_abs_self T]
  have s1 : T < sweepTime T 1 := by
    rw [sweepTime]
    linarith [le_abs_self T]
  -- the paths of the family, completed off the strip
  set L : ℝ → EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct :=
    fun τ => familyPaths K J (sweepTime T τ)
  have hL : ∀ τ, EqOn (fun r => K r (sweepTime T τ)) (L τ) (Icc 0 1) := fun τ r hr => by
    simp only [L, familyPaths, if_pos hr]
  have hL0 : L 0 = J := funext fun r => by
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · rw [← hL 0 hr]
      exact hK.early _ s0 r hr
    · simp only [L, familyPaths, if_neg hr]
  have hLc : ContinuousOn L (Icc 0 1) := by
    have hc : Continuous (sweepTime T) := by
      unfold sweepTime
      fun_prop
    exact (continuousOn_smoothFamily (J := familyPaths K J) isOpen_univ hj.contDiffOn).comp
      hc.continuousOn fun _ _ => mem_univ _
  obtain ⟨f, b, σ, hf, hb, hσ⟩ := hT φ L (fun _ => r) (fun τ _ => ⟨hj.tamed _, hr⟩) hLc
    (isContinuousFamily_const hr)
  have t1 := P.sign_transport φ L (fun _ => r) f b σ (fun τ _ => ⟨hj.tamed _, hr⟩) hLc
    (isContinuousFamily_const hr) hf hb hσ
  -- the second path, pulled back along the isotopy
  have hpull : ∀ τ ∈ Icc (0 : ℝ) 1, carriedPath (Ψ τ).symm J' ∈ tamedPaths D := fun τ _ =>
    isTamedPath_of_isAlmostComplexFamily hd F (isAlmostComplexFamily_carriedPath_isotopy hΨ hJ'.1)
      (t₀ := 0) (by
        rw [h0]
        exact (carriedPath_refl J').symm ▸ D.isTamedPath hJ') τ
  have heq : EqOn (L 1) (carriedPath (Ψ 1).symm J') (Icc 0 1) := fun r hr =>
    (hL 1 hr).symm.trans (eq_carriedPath_of_isGenericDeformation h s1 hr)
  have hα : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ '' torus (range ∘ D.lower) = torus (range ∘ D.lower) :=
    fun τ _ => (image_congr fun x hx => hfix τ x (.inl hx)).trans (image_id' _)
  have hβ : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ '' torus (range ∘ D.upper) = torus (range ∘ D.upper) :=
    fun τ _ => (image_congr fun x hx => hfix τ x (.inr hx)).trans (image_id' _)
  have hx : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ x.1 = x.1 := fun τ _ => hfix τ _ (.inl x.2.1)
  have hy : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ τ y.1 = y.1 := fun τ _ => hfix τ _ (.inl y.2.1)
  have hb' := operator_congr_path heq r ▸ hb
  have hover := isOver_pushRep_isotopy hΨ (fun w => by rw [h0]; rfl) hα hβ hx hy hr
    (right_mem_Icc.2 zero_le_one)
  have t2 := sign_pushRep_isotopy hΨ P hT h0 hα hβ hx hy hJ'.1 hpull hr hb'
  have t3 := sign_congr_path P heq (hj.tamed _) (hpull 1 (right_mem_Icc.2 zero_le_one)) hr hb
  -- the signs that the identification of the ends carries
  have hop : ∀ τ, r.operator (fun r => K r (sweepTime T τ)) = r.operator (L τ) := fun τ =>
    operator_congr_path (hL τ) r
  have t4 := sign_pushRep_of_carriesOrientation (Φ := Ψ 1) hc (hx 1 (right_mem_Icc.2 zero_le_one))
    (hy 1 (right_mem_Icc.2 zero_le_one)) hr hover (fun s hs w v => ?_) (f := f) (b := b) (σ := σ)
    (by rw [hop]; exact hf) (by simp only [hop]; exact hσ) (by rw [hop]; exact hb)
  · have t5 := sign_congr_path o (hL 0) hc.1 (hL0 ▸ hJ) hr (b := f) (by rw [hop]; exact hf)
    have hop' : (pushRep (Ψ 1) r).operator J' = r.operator (carriedPath (Ψ 1).symm J') :=
      FarFloer.Sutured.operator_pushRep (intertwines_carriedPath (Ψ 1).symm J').symm r
    have t6 := hP φ J' (pushRep (Ψ 1) r) b hJ' hover (by rw [hop']; exact hb')
    have t8 := P.sign_eq_one_or φ (L 1) r b (hj.tamed _) hr hb
    rw [hL0] at t1 t5 hf
    have t7 := hP φ J r f hJ hr hf
    rw [← t5, ← t6, t2, t3, t1, t7] at t4
    rw [t1, t7] at t8
    have hσ0 : σ ≠ 0 := by
      rintro rfl
      simp at t8
    rw [mul_left_comm] at t4
    rwa [← (hu J r hJ hr).unique (isRatioAt_of_framing hJ hr hf (mul_left_cancel₀ hσ0 t4)) hJ hr hf]
  · obtain ⟨⟨U, -, -, -, hlate, -⟩, -⟩ := h
    exact (hlate _ s1).2 s hs w v

end Deformation

/-- **The maps of a deformation** of a diagram of genus one to itself are signed matchings. -/
theorem isMatching_of_isSignedDeformation (hD : IsLowDiagram D) (hJ : J ∈ diagramPaths D)
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o' J' f (D.spinGenerators s)}
    (h : IsSignedDeformation o o' f s J J' m) :
    IsMatching o o' f J J' (D.spinGenerators s) m := by
  classical
  obtain ⟨T, E, F, F', K, ε, hK, hc, hm⟩ := h
  refine ⟨ε, _, fun x y n => ?_, fun x y φ =>
    hasSignRatio_of_isGenericDeformation hD.genus hJ hK hc φ, hm⟩
  obtain ⟨Ψ, -, -, rfl, hfix⟩ := exists_isotopy_of_isGenericDeformation hD.genus hK
  have hset : {x' : D.Generator | Ψ 1 x'.1 = y.1.1} = {y.1} := by
    ext x'
    rw [mem_ofPred_eq, hfix 1 _ (.inl x'.2.1), mem_singleton_iff, Subtype.ext_iff]
  rw [hset, finsum_mem_singleton,
    signedStripCount_surface hD (beginsAt_of_isGenericDeformation hK) hJ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos ⟨congrArg Subtype.val h.1, h.2⟩, h.1, mul_one]
  · rw [if_neg fun h' => h ⟨Subtype.ext h'.1, h'.2⟩, mul_zero]

end FurtherNotions.SignedEdges

end
