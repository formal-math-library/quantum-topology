/-
Changes of the complex structure through regular choices keep the signs of a diagram.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.MarkedSigns
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Perturbation
import Canon.Lemmas.StatementNotions.StepMap.Genus

/-!
# Regular choices over the integers

Along a path of regular choices of the complex structure and the path of an embedded diagram the
signs are locally constant in the time.  So the two ends have the same signs.

## Main results

* `FurtherProofs.ContactClass.haveSameSigns_of_joined`: both directions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {D E : AnalyticDiagram X.orientation}
  {h : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct} {hd : 0 < D.genus + 1 - 1}
  {hd' : 0 < E.genus + 1 - 1}

/-- A diagram that agrees with `D` up to the complex structure is `D` on the marked surface. -/
theorem isMovedBy_markedSurface (hA : AgreeUpToStructure D E h F) :
    IsMovedBy (P := markedPlaced (placedSet D hd (D.spinGenerators s)) (markedSurface hA))
      (Q := placedSet E hd' (E.spinGenerators s)) (Homeomorph.refl X.carrier)
      (Homeomorph.refl E.Surface) := by
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hA.1
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hA.1
  obtain ⟨-, hlow, hup, hinc, -, -, hbp⟩ := hA.1
  refine ⟨fun θ => ⟨1, fun y => by simp⟩, hlow.symm, hup.symm, funext fun p => ?_,
    D.isDiagram.complexStructure.isEmbedding.comp h.symm.isEmbedding, mdifferentiable_id,
    mdifferentiable_id, ?_, ?_, fun _ _ => hbp.symm, fun x x' hx => ?_⟩
  · exact (congrArg E.inclusion (h.apply_symm_apply p)).symm.trans (congrFun hinc (h.symm p))
  · exact (π.surjective.range_comp fun i => range (h ∘ D.lower i)).symm.trans
      (congrArg range (funext fun k => (hπ k).symm))
  · exact (ρ.surjective.range_comp fun i => range (h ∘ D.upper i)).symm.trans
      (congrArg range (funext fun k => (hρ k).symm))
  · obtain ⟨z, rfl⟩ := (markedGenerator (pointed D hd) (markedSurface hA)).surjective x
    have hz : Carries h z.1 x'.1 := by
      obtain ⟨p, σ, hp, hx'⟩ := hx
      obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective z.1
      have hz : SymmetricProductSpace.mk p = SymmetricProductSpace.mk (h ∘ q) :=
        hp.trans ((congrArg (symmetricMap (markedSurface hA).map) hq).symm.trans
          (symmetricMap_mk _ q))
      obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hz.symm
      exact ⟨q, σ.trans τ, hq, hx'⟩
    refine ((markedGenerator (pointed D hd) (markedSurface hA)).injective.mem_set_image).trans
      ⟨mem_spinGenerators_of_carries hA.1 hz, fun hx' => ?_⟩
    have h1 := (he (e.symm ⟨x', hx'⟩) ⟨x', hx'⟩).2 (e.apply_symm_apply _).symm
    have h2 : z = (e.symm ⟨x', hx'⟩).1 := Subtype.ext (Carries.unique hz.symm h1.symm)
    exact h2 ▸ (e.symm ⟨x', hx'⟩).2

/-- The path on the marked surface is the path of the diagram that agrees with `D`. -/
theorem intertwinesPaths_markedPath (hA : AgreeUpToStructure D E h F) (K : E.StructurePath) :
    IntertwinesPaths (S := (markedSurface hA).Carrier) (S' := E.Surface) (Homeomorph.refl E.Surface)
      (markedPath hA K) K := by
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  exact intertwinesPaths_refl K

/-- **A diagram that agrees with `D` up to the complex structure** has the signs of `D` on the
marked surface. -/
theorem haveSameSigns_of_agreeUpToStructure (hA : AgreeUpToStructure D E h F) {K : E.StructurePath}
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K)
    {b : D.spinGenerators s → E.Generator} (hb : ∀ x, Carries h x.1.1 (b x).1) :
    HaveSameSigns (markedPlaced (placedSet D hd (D.spinGenerators s)) (markedSurface hA))
        (placedSet E hd' (E.spinGenerators s)) (markedPath hA K) K
        (fun x : D.spinGenerators s => markedGenerator (pointed D hd) (markedSurface hA) x.1) b ∧
      HaveSameSigns (placedSet E hd' (E.spinGenerators s))
        (markedPlaced (placedSet D hd (D.spinGenerators s)) (markedSurface hA)) K (markedPath hA K)
        b fun x : D.spinGenerators s => markedGenerator (pointed D hd) (markedSurface hA) x.1 := by
  have M := isMovedBy_markedSurface (s := s) (hd := hd) (hd' := hd') hA
  have h1 := FarFloer.Signs.isTamedPath_of_isPath
    (A := markedData (D := pointed D hd) (markedSurface hA) (data D hd))
    (isPath_markedPath hd hA hK)
  have h2 := FarFloer.Signs.isTamedPath_of_isPath (A := data E hd') hK
  have hcar : ∀ x : D.spinGenerators s, Carries (Homeomorph.refl E.Surface)
      (markedGenerator (pointed D hd) (markedSurface hA) x.1).1 (b x).1 := fun x => by
    obtain ⟨p, σ, hp, hx'⟩ := hb x
    exact ⟨h ∘ p, σ, (symmetricMap_mk (markedSurface hA).map p).symm.trans
      (congrArg (symmetricMap (markedSurface hA).map) hp), hx'⟩
  have hJJ := intertwinesPaths_markedPath hA K
  refine ⟨M.symm.haveSameSigns rfl rfl h2 h1 (hJJ.symm ?_) fun x => (hcar x).symm,
    M.haveSameSigns rfl rfl h1 h2 hJJ hcar⟩
  exact exists_diffeomorph_carries_of_mdifferentiable M.mdifferentiable M.mdifferentiable_symm
    (by rw [hA.1.1])

section Family

variable {E : ℝ → AnalyticDiagram X.orientation} {h : ∀ t, D.Surface ≃ₜ (E t).Surface}
  {F : ∀ t, D.SymProduct → (E t).SymProduct}

/-- **The signs are constant** along a smooth family, if its discs of low index are cut out
transversally at all times. -/
theorem haveSameSigns_perturbed (hA : ∀ t ∈ Icc (0 : ℝ) 1, AgreeUpToStructure D (E t) (h t) (F t))
    (K : ∀ t, (E t).StructurePath)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (E t).nearDiagonal (E t).metric (K t))
    (hs : DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Icc (0 : ℝ) 1) univ)
    (hsK : DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
      (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ)
    (hadm : D.IsAdmissibleFor Flavour.minus s)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, HasRegularLowDiscs (range ∘ (E t).lower)
      (range ∘ (E t).upper) (Subtype.val '' (E t).spinGenerators s) (K t)) (t t' : ℝ) :
    HaveSameSigns (markedPlaced (placedSet D hd (D.spinGenerators s)) (perturbedSurface hA t))
      (markedPlaced (placedSet D hd (D.spinGenerators s)) (perturbedSurface hA t'))
      (perturbedPath hA K t) (perturbedPath hA K t')
      (fun x : D.spinGenerators s => markedGenerator (pointed D hd) (perturbedSurface hA t) x.1)
      fun x => markedGenerator (pointed D hd) (perturbedSurface hA t') x.1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let R : ℝ → ℝ → Prop := fun t t' => HaveSameSigns
    (markedPlaced (placedSet D hd (D.spinGenerators s)) (perturbedSurface hA t))
    (markedPlaced (placedSet D hd (D.spinGenerators s)) (perturbedSurface hA t'))
    (perturbedPath hA K t) (perturbedPath hA K t')
    (fun x : D.spinGenerators s => markedGenerator (pointed D hd) (perturbedSurface hA t) x.1)
    fun x => markedGenerator (pointed D hd) (perturbedSurface hA t') x.1
  refine PreconnectedSpace.induction₂' R (fun t₀ => ?_)
    ⟨fun _ _ _ (h1 : HaveSameSigns ..) h2 => h1.trans h2 one_pos⟩ t t'
  have hloc : ∀ᶠ t in 𝓝 (0 : ℝ), R (t₀ + 0) (t₀ + t) ∧ R (t₀ + t) (t₀ + 0) :=
    eventually_haveSameSigns (P := placedSet D hd (D.spinGenerators s)) (A := data D hd)
    (isContinuousCurve_perturbed hA K hd hK hs hsK t₀)
    (fun t => isPath_markedPath hd _ (hK _ (smoothTransition_mem _))) rfl
    D.isDiagram.complexStructure.isEmbedding
    (fun x hx y hxy => (SpinClass.mem_spinGenerators_iff_joined' D hx).2 hxy)
    (hasDomainOrder_of_isStronglyAdmissible D hd (hadm.1 (show (-1 : ℤ) < 0 by norm_num)))
    (isLowRegular_markedPath hd (by norm_num) ENNReal.ofNat_ne_top _
      (hK _ (smoothTransition_mem _)) (hreg _ (smoothTransition_mem _)))
  have h2 : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa using (continuous_sub_right t₀).tendsto t₀
  filter_upwards [h2.eventually hloc] with t ht
  rwa [add_zero, add_sub_cancel] at ht

end Family

variable {D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {hD' : 0 < D'.genus + 1 - 1}

/-- **Choices that are joined by regular ones have the same signs.** -/
theorem haveSameSigns_of_joined (hp : AreJoinedByRegularChoices s D J D' J')
    {k : D.Surface ≃ₜ D'.Surface}
    (hk : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' k)
    {b : D.spinGenerators s → D'.Generator} (hb : ∀ x, Carries k x.1.1 (b x).1) :
    HaveSameSigns (placedSet D hd (D.spinGenerators s)) (placedSet D' hD' (D'.spinGenerators s)) J
        J' (fun x : D.spinGenerators s => x.1) b ∧
      HaveSameSigns (placedSet D' hD' (D'.spinGenerators s)) (placedSet D hd (D.spinGenerators s))
        J' J b fun x : D.spinGenerators s => x.1 := by
  obtain ⟨hadm, E, K, h, F, h0, h1, hall, -, hs, hsK⟩ := hp
  let P := markedPlaced (placedSet D hd (D.spinGenerators s))
    (perturbedSurface (fun t ht => (hall t ht).1) 0)
  let L := perturbedPath (fun t ht => (hall t ht).1) K 0
  let a : D.spinGenerators s → P.diagram.Generator := fun x =>
    markedGenerator (pointed D hd) (perturbedSurface (fun t ht => (hall t ht).1) 0) x.1
  let H : (C : AnalyticDiagram X.orientation) × C.StructurePath → Prop := fun C =>
    ∀ (hC : 0 < C.1.genus + 1 - 1) (k : D.Surface ≃ₜ C.1.Surface),
      IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D C.1 k →
      ∀ b : D.spinGenerators s → C.1.Generator, (∀ x, Carries k x.1.1 (b x).1) →
        HaveSameSigns P (placedSet C.1 hC (C.1.spinGenerators s)) L C.2 a b ∧
          HaveSameSigns (placedSet C.1 hC (C.1.spinGenerators s)) P C.2 L b a
  have key : ∀ t r, Real.smoothTransition t = r → H ⟨E r, K r⟩ := by
    rintro t _ rfl hC k hk b hb
    obtain rfl : h _ = k := Homeomorph.ext fun p =>
      (E _).isDiagram.complexStructure.isEmbedding.injective
        ((congrFun (hall _ (smoothTransition_mem t)).1.1.2.2.2.1 p).trans
          (congrFun hk.2.2.2.1 p).symm)
    have h1 := haveSameSigns_of_agreeUpToStructure (s := s) (hd := hd) (hd' := hC)
      (hall _ (smoothTransition_mem t)).1 (hall _ (smoothTransition_mem t)).2.1 hb
    have h2 := haveSameSigns_perturbed (hd := hd) (fun t ht => (hall t ht).1) K
      (fun t ht => (hall t ht).2.1) hs hsK hadm fun t ht => (hall t ht).2.2
    exact ⟨(h2 0 t).trans h1.1 one_pos, h1.2.trans (h2 t 0) one_pos⟩
  have hP0 := key 0 0 (Real.smoothTransition.zero_of_nonpos le_rfl)
  have hP1 := key 1 1 (Real.smoothTransition.one_of_one_le le_rfl)
  rw [h0] at hP0
  rw [h1] at hP1
  have hid := hP0 hd (Homeomorph.refl _) (StatementNotions.isImageDiagram_refl D) (fun x => x.1)
    fun x => (SymmetricProductSpace.mk_surjective x.1.1).imp fun _ hp => ⟨Equiv.refl _, hp, hp⟩
  have h' := hP1 hD' k hk b hb
  exact ⟨hid.2.trans h'.1 one_pos, h'.2.trans hid.1 one_pos⟩

end FurtherProofs.ContactClass

end
