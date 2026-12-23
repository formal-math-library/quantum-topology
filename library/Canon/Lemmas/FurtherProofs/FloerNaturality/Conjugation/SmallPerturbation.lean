/-
Regular choices of the analytic data under conjugation.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.LongNeck
import Canon.Lemmas.HeegaardFloer.Conjugation.MapTransfer
import Canon.Lemmas.HeegaardFloer.Conjugation.Tautological
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FurtherNotions.JoinedChoices.Agreement
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily

/-!
# Conjugates of regular choices

The conjugates of the choices along a smooth path of regular choices form a smooth path of regular
choices for the conjugate diagram.  So the conjugates of choices that regular ones join are joined
as well.

## Main results

* `FurtherProofs.FloerNaturality.dependsSmoothly_conjugate`: smooth dependence of the negatives
  of the images.
* `FurtherProofs.FloerNaturality.areJoinedByRegularChoices_conjugate`: conjugate choices.
-/

open Set Bundle
open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The opposites of tangent vectors that depend smoothly on a parameter do so too. -/
theorem contMDiffOn_tangent_neg {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {H N Z : Type*} [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ P H} [TopologicalSpace Z]
    [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z] {f : N → TangentBundle 𝓘(ℝ, E) Z} {s : Set N}
    (hf : ContMDiffOn I 𝓘(ℝ, E).tangent ∞ f s) :
    ContMDiffOn I 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨(f x).1, -(f x).2⟩ : TangentBundle 𝓘(ℝ, E) Z)) s := by
  intro x₀ hx₀
  have h := hf x₀ hx₀
  rw [contMDiffWithinAt_totalSpace] at h ⊢
  refine ⟨h.1, ?_⟩
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f x₀).1
  have key : ∀ x, (f x).1 ∈ e.baseSet →
      (e (⟨(f x).1, -(f x).2⟩ : TangentBundle 𝓘(ℝ, E) Z)).2 = -(e (f x)).2 := fun x hx => by
    have h2 : ∀ w : TangentSpace 𝓘(ℝ, E) (f x).1,
        (e (⟨(f x).1, w⟩ : TangentBundle 𝓘(ℝ, E) Z)).2 = e.linearMapAt ℝ (f x).1 w := fun w => by
      rw [Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hx]
    exact (h2 _).trans ((map_neg _ _).trans (congrArg Neg.neg (h2 _).symm))
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : Z → Type _)) (f x₀).1
  refine h.2.neg.congr_of_eventuallyEq ?_ (key x₀ hb)
  filter_upwards [h.1.continuousWithinAt (e.open_baseSet.mem_nhds hb)] with x hx using key x hx

/-- **Smooth dependence of conjugate fields.**  Let the maps `F' p` be the maps `F p` read through
diffeomorphisms, which carry the fields `N p` to the negatives of the fields `N' p`.  If the first
depend smoothly on the parameter, so do the second. -/
theorem dependsSmoothly_conjugate {P E Z Z' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold 𝓘(ℝ, E) ∞ Z] [TopologicalSpace Z'] [ChartedSpace E Z'] [IsManifold 𝓘(ℝ, E) ∞ Z']
    {E' Y Y' : P → Type*} [∀ p, NormedAddCommGroup (E' p)] [∀ p, NormedSpace ℝ (E' p)]
    [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace (E' p) (Y p)]
    [∀ p, TopologicalSpace (Y' p)] [∀ p, ChartedSpace (E' p) (Y' p)]
    {F : ∀ p, Z → Y p} {F' : ∀ p, Z' → Y' p}
    {N : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y}
    {N' : ∀ p (y : Y' p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y}
    {T : Set P} {A : Set Z} (h : DependsSmoothly (E := E) (E' := E') F N T A)
    (Φ : Z ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Z') (Ψ : ∀ p, Y p ≃ₘ^∞⟮𝓘(ℝ, E' p), 𝓘(ℝ, E' p)⟯ Y' p)
    (hF : ∀ p z, F' p (Φ z) = Ψ p (F p z))
    (hN : ∀ p y (v : E' p), (show E' p from
      N' p (Ψ p y) (mfderiv 𝓘(ℝ, E' p) 𝓘(ℝ, E' p) (Ψ p) y v)) =
        -(show E' p from mfderiv 𝓘(ℝ, E' p) 𝓘(ℝ, E' p) (Ψ p) y (N p y v))) :
    DependsSmoothly (E := E) (E' := E') F' N' T (Φ '' A) := by
  obtain ⟨K, hK, hKs⟩ := h
  refine ⟨fun p y => -((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y)).comp
    ((K p (Φ.symm y)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y))), ?_, ?_⟩
  · rintro p hp y hy (v' : E)
    have hy' : Φ.symm y ∈ A := by
      obtain ⟨z, hz, rfl⟩ := hy
      rwa [Φ.symm_apply_apply]
    have hΦ : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
    let D : Z' → E → E' p := fun w u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F' p) w u
    let M : Y' p → E' p → E' p := fun w u => N' p w u
    have e1 : ∀ u : E, D y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y) u) = _ := fun u =>
      (congrArg (fun w => D w (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y) u)) hΦ.symm).trans
        (mfderiv_conjugate Φ (Ψ p) (hF p) (Φ.symm y) u)
    have e2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y v') : E) = v' :=
      ModuliTransport.mfderiv_mfderiv_symm Φ y v'
    show D y (-(show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm y) (K p (Φ.symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y v')))) = M (F' p y) (D y v')
    have e3 := e1 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm y v')
    rw [e2] at e3
    have e4 : F' p y = Ψ p (F p (Φ.symm y)) := (congrArg (F' p) hΦ.symm).trans (hF p _)
    rw [e3, e4]
    refine (map_neg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F' p) y) _).trans ?_
    refine (congrArg Neg.neg ((e1 _).trans ?_)).trans (hN p _ _).symm
    exact congrArg (mfderiv 𝓘(ℝ, E' p) 𝓘(ℝ, E' p) (Ψ p) (F p (Φ.symm y))) (hK p hp _ hy' _)
  · have h1 : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) ∞
        fun q : P × TangentBundle 𝓘(ℝ, E) Z' => (q.1, tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q.2) :=
      contMDiff_fst.prodMk ((Φ.symm.contMDiff.contMDiff_tangentMap (by simp)).comp contMDiff_snd)
    have h2 := contMDiffOn_tangent_neg
      ((Φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
        (hKs.comp h1.contMDiffOn (s := T ×ˢ {v | v.1 ∈ Φ '' A}) fun q hq => ⟨hq.1, by
          obtain ⟨z, hz, e⟩ := hq.2
          show Φ.symm q.2.1 ∈ A
          rw [← e, Φ.symm_apply_apply]
          exact hz⟩))
    refine h2.congr fun q _ => ?_
    have key : ∀ {a b : Z'} (_ : a = b) (u : E),
        (⟨a, u⟩ : TangentBundle 𝓘(ℝ, E) Z') = ⟨b, u⟩ := by
      rintro a _ rfl u
      rfl
    exact key (Φ.apply_symm_apply q.2.1).symm _

/-- A homeomorphism of surfaces carries the tuples with a repeated point to those. -/
theorem image_repeatedTuples {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (h : S ≃ₜ S') (d : ℕ) : symHomeomorph h d '' repeatedTuples S d = repeatedTuples S' d := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨h ∘ p, fun h' => hp h'.of_comp, (symHomeomorph_mk h p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, ⟨h.symm ∘ p, fun h' => hp h'.of_comp, rfl⟩, (symHomeomorph_mk h _).trans ?_⟩
    exact congrArg SymmetricProductSpace.mk (funext fun i => h.apply_symm_apply (p i))

variable {X : BasedThreeManifold}

/-- The map between the conjugate symmetric products of two diagrams that a map between their
symmetric products gives. -/
def conjMap {D C : AnalyticDiagram X.orientation} (F : D.SymProduct → C.SymProduct) :
    (conjugateDiagram D).SymProduct → (conjugateDiagram C).SymProduct :=
  fun y => symHomeomorph (conjugateHomeomorph C) (C.genus + 1 - 1)
    (F ((symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)).symm y))

/-- The map between conjugate symmetric products at the image of a point. -/
theorem conjMap_apply {D C : AnalyticDiagram X.orientation}
    (F : D.SymProduct → C.SymProduct) (x : D.SymProduct) :
    conjMap F (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) x) =
      symHomeomorph (conjugateHomeomorph C) (C.genus + 1 - 1) (F x) :=
  congrArg (fun z => symHomeomorph (conjugateHomeomorph C) (C.genus + 1 - 1) (F z))
    ((symHomeomorph _ _).symm_apply_apply x)

/-- The conjugates of two records of one embedded diagram are two records of one. -/
theorem agreeUpToStructure_conjugate {D E : AnalyticDiagram X.orientation}
    {h : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct}
    (H : AgreeUpToStructure D E h F) :
    AgreeUpToStructure (conjugateDiagram D) (conjugateDiagram E)
      (conjugateSurfaceMap h (conjugateHomeomorph D) (conjugateHomeomorph E)) (conjMap F) := by
  obtain ⟨himg, hcar, hmark, hnear, harea⟩ := H
  have ha := isAntiBiholomorphic_conjugateHomeomorph D
  have hb := isAntiBiholomorphic_conjugateHomeomorph E
  refine ⟨himg.conjugate (isConjugateDiagram_conjugateDiagram D)
    (isConjugateDiagram_conjugateDiagram E), fun y => ?_, ?_, ?_, fun y v w => ?_⟩
  · obtain ⟨x, rfl⟩ := (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)).surjective y
    rw [conjMap_apply]
    exact (carries_conjugateSurfaceMap_iff ((carries_iff_eq _ _ _).2 rfl)
      ((carries_iff_eq _ _ _).2 rfl)).2 (hcar x)
  · rw [(isConjugateTriple_conjugateDiagram D).marked_eq,
      (isConjugateTriple_conjugateDiagram E).marked_eq, ← hmark, image_image, image_image]
    exact image_congr fun q _ =>
      congrArg (fun r => conjugateHomeomorph E (h r)) ((conjugateHomeomorph D).symm_apply_apply q)
  · ext y
    obtain ⟨x, rfl⟩ := (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)).surjective y
    have hV : ∀ {C : AnalyticDiagram X.orientation} (z : C.SymProduct),
        symHomeomorph (conjugateHomeomorph C) (C.genus + 1 - 1) z ∈
          (conjugateDiagram C).nearDiagonal ↔ z ∈ C.nearDiagonal :=
      fun z => (symHomeomorph _ _).injective.mem_set_image
    exact (iff_of_eq (congrArg (· ∈ (conjugateDiagram E).nearDiagonal) (conjMap_apply F x))).trans
      ((hV (F x)).trans ((Set.ext_iff.1 hnear x).trans (hV x).symm))
  · obtain ⟨x, rfl⟩ := (conjugateHomeomorph D).surjective y
    obtain ⟨v, rfl⟩ := surjective_surfaceDeriv ha x v
    obtain ⟨w, rfl⟩ := surjective_surfaceDeriv ha x w
    have hI : ∀ {C : AnalyticDiagram X.orientation} (q : C.Surface) (u : ℂ),
        Complex.I * surfaceDeriv (conjugateHomeomorph C) q u =
          surfaceDeriv (conjugateHomeomorph C) q (-(Complex.I * u)) := fun q u => by
      rw [map_neg]
      exact (neg_neg _).symm.trans (congrArg Neg.neg
        ((isAntiBiholomorphic_conjugateHomeomorph _).apply.2 q u)).symm
    have hD : ∀ u : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjugateSurfaceMap h (conjugateHomeomorph D)
        (conjugateHomeomorph E)) (conjugateHomeomorph D x)
          (surfaceDeriv (conjugateHomeomorph D) x u) : ℂ) =
        surfaceDeriv (conjugateHomeomorph E) (h x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x u) :=
      mfderiv_conjugate (surfaceDiffeomorph ha) (surfaceDiffeomorph hb) (fun q => congrArg
        (fun r => conjugateHomeomorph E (h r)) ((conjugateHomeomorph D).symm_apply_apply q)) x
    let m : (conjugateDiagram E).Surface → ℂ → ℂ → ℝ := fun q u u' =>
      (conjugateDiagram E).metric.inner q u u'
    have hm : ∀ (C : AnalyticDiagram X.orientation) (q : C.Surface) (u u' : ℂ),
        (conjugateDiagram C).metric.inner (conjugateHomeomorph C q)
          (Complex.I * surfaceDeriv (conjugateHomeomorph C) q u)
          (surfaceDeriv (conjugateHomeomorph C) q u') = -(C.metric.inner q (Complex.I * u) u') := by
      intro C q u u'
      rw [hI]
      refine ((isConjugateTriple_conjugateDiagram C).metric_eq q _ _).trans ?_
      exact congrArg (fun L : ℂ →L[ℝ] ℝ => L u') (map_neg (C.metric.inner q) (Complex.I * u))
    refine Eq.trans ?_ (hm D x v w).symm
    rw [← harea x v w]
    refine Eq.trans ?_ (hm E (h x) _ _)
    show m _ (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjugateSurfaceMap h
      (conjugateHomeomorph D) (conjugateHomeomorph E)) (conjugateHomeomorph D x)
        (surfaceDeriv (conjugateHomeomorph D) x v))) (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (conjugateSurfaceMap h (conjugateHomeomorph D) (conjugateHomeomorph E))
        (conjugateHomeomorph D x) (surfaceDeriv (conjugateHomeomorph D) x w)) = m _ _ _
    rw [hD, hD]
    exact congrArg (fun q => m (conjugateHomeomorph E (h q)) _ _)
      ((conjugateHomeomorph D).symm_apply_apply x)

/-- The conjugate of a path with regular discs of low index has regular discs of low index. -/
theorem hasRegularLowDiscs_conjugate {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hs : SmoothEulerStructure.conj s = s')
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (H : HasRegularLowDiscs (range ∘ D.lower) (range ∘ D.upper)
      (Subtype.val '' D.spinGenerators s) J) :
    HasRegularLowDiscs (range ∘ (conjugateDiagram D).lower)
      (range ∘ (conjugateDiagram D).upper)
      (Subtype.val '' (conjugateDiagram D).spinGenerators s')
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) := by
  subst hs
  have := X.compactSpace
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨x, rfl⟩ := (conjugateGenerator D).surjective x
  obtain ⟨y, rfl⟩ := (conjugateGenerator D).surjective y
  exact areLowDiscsRegular_conjPath (isConjugateCurves_conjugateDiagram D) hJ
    (H _ ⟨x, (mem_spinGenerators_conjugate_iff D s x).1 hx, rfl⟩ _
      ⟨y, (mem_spinGenerators_conjugate_iff D s y).1 hy, rfl⟩)

/-- **Conjugates of regular choices.**  The conjugates of choices that regular ones join are joined
for the conjugate structure. -/
theorem areJoinedByRegularChoices_conjugate {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (hs : SmoothEulerStructure.conj s = s') {D D' : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {J' : D'.StructurePath} (H : AreJoinedByRegularChoices s D J D' J') :
    AreJoinedByRegularChoices s' (conjugateDiagram D)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) (conjugateDiagram D')
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') := by
  obtain ⟨hadm, E, K, h, F, h0, h1, hK, -, hj, hJ⟩ := H
  have ha := isAntiBiholomorphic_conjugateHomeomorph D
  let c : ((C : AnalyticDiagram X.orientation) × C.StructurePath) →
      (C : AnalyticDiagram X.orientation) × C.StructurePath := fun P =>
    ⟨conjugateDiagram P.1, conjPath (isAntiBiholomorphic_conjugateHomeomorph P.1) P.2⟩
  refine ⟨hs ▸ isAdmissibleFor_conjugateDiagram D hadm, fun t => conjugateDiagram (E t),
    fun t => conjPath (isAntiBiholomorphic_conjugateHomeomorph (E t)) (K t),
    fun t => conjugateSurfaceMap (h t) (conjugateHomeomorph D) (conjugateHomeomorph (E t)),
    fun t => conjMap (F t), congrArg c h0, congrArg c h1, fun t ht => ?_, fun t ht =>
      FurtherNotions.isLocalDiffeomorph_of_agree (agreeUpToStructure_conjugate (hK t ht).1), ?_, ?_⟩
  · obtain ⟨hagree, hnear, hreg⟩ := hK t ht
    exact ⟨agreeUpToStructure_conjugate hagree,
      (isConjugateTriple_conjugateDiagram (E t)).isNearlySymmetricPathFor_conjPath hnear,
      hasRegularLowDiscs_conjugate hs hnear.1 hreg⟩
  · have h2 := dependsSmoothly_conjugate hj (surfaceDiffeomorph ha)
      (fun t => surfaceDiffeomorph (isAntiBiholomorphic_conjugateHomeomorph (E t)))
      (F' := fun t => conjugateSurfaceMap (h t) (conjugateHomeomorph D) (conjugateHomeomorph (E t)))
      (N' := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ)
      (fun t z => congrArg (fun r => conjugateHomeomorph (E t) (h t r))
        ((conjugateHomeomorph D).symm_apply_apply z))
      fun t y v => (neg_neg _).symm.trans (congrArg Neg.neg
        ((isAntiBiholomorphic_conjugateHomeomorph (E t)).apply.2 y v).symm)
    rw [image_univ] at h2
    exact (surfaceDiffeomorph ha).toEquiv.surjective.range_eq ▸ h2
  · have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 1 - p.2) :=
      contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
    have h1 := hJ.comp_param hφ (T' := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun p hp =>
      ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
    have h2 := dependsSmoothly_conjugate (E := Fin (D.genus + 1 - 1) → ℂ)
      (Z' := SymmetricProductSpace (conjugateDiagram D).Surface (D.genus + 1 - 1))
      (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
      (Y := fun p => (E p.1).SymProduct) (Y' := fun p => SymmetricProductSpace
        (conjugateDiagram (E p.1)).Surface ((E p.1).genus + 1 - 1))
      (F := fun p => F p.1) (N := fun p => K p.1 (1 - p.2))
      (F' := fun p => conjMap (F p.1))
      (N' := fun p => conjPath (isAntiBiholomorphic_conjugateHomeomorph (E p.1)) (K p.1) p.2) h1
      (symDiffeomorph ha _)
      (fun p => symDiffeomorph (isAntiBiholomorphic_conjugateHomeomorph (E p.1)) _)
      (fun p => conjMap_apply (F p.1)) fun p y v => conjPath_symDeriv _ _ _ y v
    have h3 := image_compl_eq (s := repeatedTuples D.Surface (D.genus + 1 - 1))
      (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)).bijective
    rw [image_repeatedTuples] at h3
    exact h3 ▸ h2

end FurtherProofs.FloerNaturality

end
