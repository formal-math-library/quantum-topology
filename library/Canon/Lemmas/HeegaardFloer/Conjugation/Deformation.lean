/-
Deformation moves under conjugation.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.ContinuationModuli
import Canon.Lemmas.HeegaardFloer.Conjugation.MapTransfer
import Canon.Lemmas.HeegaardFloer.Conjugation.SphereFree
import Canon.Lemmas.HeegaardFloer.Conjugation.Stabilisation
import Canon.Lemmas.Manifold.TangentSection

/-!
# Conjugation carries deformations to deformations

From a generic deformation between two records of a diagram one between the conjugate records is
made: at every time the conjugate diagram, the trivialisation read on the conjugate symmetric
products, and the conjugate family.  The conjugate family is regular and has the same counts of
strips, so that its map commutes with `η`.

## Main results

* `FloerAnalysis.IsJoinedByDeformation.conjugate`: conjugate deformations.
* `FloerAnalysis.exists_chainMove_deformation`: equivariance for deformations.
-/

open Set
open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold}

/-- The map between the conjugate symmetric products of two diagrams that a map between their
symmetric products gives. -/
private def conjMap {D C : AnalyticDiagram X.orientation} (F : D.SymProduct → C.SymProduct) :
    (conjugateDiagram D).SymProduct → (conjugateDiagram C).SymProduct :=
  fun y => symHomeomorph (conjugateHomeomorph C) (C.genus + 1 - 1)
    (F ((symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)).symm y))

/-- The map between conjugate symmetric products at the image of a point. -/
private theorem conjMap_apply {D C : AnalyticDiagram X.orientation}
    (F : D.SymProduct → C.SymProduct) (x : D.SymProduct) :
    conjMap F (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) x) =
      symHomeomorph (conjugateHomeomorph C) (C.genus + 1 - 1) (F x) :=
  congrArg (fun z => symHomeomorph (conjugateHomeomorph C) (C.genus + 1 - 1) (F z))
    ((symHomeomorph _ _).symm_apply_apply x)

/-- The identity is read as the identity. -/
private theorem conjMap_id (D : AnalyticDiagram X.orientation) :
    conjMap (D := D) (C := D) id = id :=
  funext (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)).apply_symm_apply

/-- A trivialisation, read on the conjugate symmetric products, trivialises the conjugate
diagrams. -/
private theorem isTrivialisation_conjugate {D : AnalyticDiagram X.orientation}
    {E : ℝ → AnalyticDiagram X.orientation} {h : ∀ t, D.Surface → (E t).Surface}
    {F : ∀ t, D.SymProduct → (E t).SymProduct} (hF : IsTrivialisation D E h F) :
    IsTrivialisation (conjugateDiagram D) (fun t => conjugateDiagram (E t))
      (fun t y => conjugateHomeomorph (E t) (h t ((conjugateHomeomorph D).symm y)))
      (fun t => conjMap (F t)) := by
  obtain ⟨G, hG, hGc, hGs⟩ := hF
  set a := conjugateHomeomorph D
  have ha := isAntiBiholomorphic_conjugateHomeomorph D
  set Φ := symHomeomorph a (D.genus + 1 - 1) with hΦ
  have hΦs : ContMDiff 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞ Φ :=
    contMDiff_symHomeomorph ha
  have hΦs' : ContMDiff 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞
      Φ.symm := contMDiff_symHomeomorph ha.symm
  have htor : torus (range ∘ (conjugateDiagram D).lower) ∪
      torus (range ∘ (conjugateDiagram D).upper) =
      Φ '' (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) :=
    (isConjugateTriple_conjugateDiagram D).torus_eq
  have hdiv : ∀ x, Φ x ∈ pointDivisor _ (conjugateDiagram D).basepoint ↔
      x ∈ pointDivisor _ D.basepoint := fun x => by
    constructor
    · rintro ⟨p, ⟨k, hk⟩, hp⟩
      refine ⟨a.symm ∘ p, ⟨k, ?_⟩, Φ.injective (((symHomeomorph_mk a _).trans ?_).trans hp)⟩
      · exact a.symm_apply_eq.2 hk
      · exact congrArg SymmetricProductSpace.mk (funext fun i => a.apply_symm_apply (p i))
    · rintro ⟨p, ⟨k, hk⟩, rfl⟩
      exact ⟨a ∘ p, ⟨k, congrArg a hk⟩, (symHomeomorph_mk a p).symm⟩
  have hrep : ∀ x, x ∈ repeatedTuples _ _ → Φ x ∈ repeatedTuples (conjugateDiagram D).Surface _ :=
    fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨a ∘ p, fun h' => hp (Function.Injective.of_comp h'), (symHomeomorph_mk a p).symm⟩
  refine ⟨fun t y => Φ (G t (Φ.symm y)), fun t => ?_, ?_, ?_⟩
  · obtain ⟨hs, hb, hd, hc, hfix, hz⟩ := hG t
    have hb' := isAntiBiholomorphic_conjugateHomeomorph (E t)
    refine ⟨(contMDiff_symHomeomorph hb').comp (hs.comp hΦs'),
      (symHomeomorph (conjugateHomeomorph (E t)) _).bijective.comp (hb.comp Φ.symm.bijective),
      fun y => ?_, fun y => ?_, fun y hy => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := Φ.surjective y
      refine (Function.Bijective.of_comp_iff _
        (bijective_mfderiv_diffeomorph (symDiffeomorph ha (D.genus + 1 - 1)) x)).1 ?_
      have e := funext fun v => mfderiv_conjugate (symDiffeomorph ha (D.genus + 1 - 1))
        (symDiffeomorph hb' ((E t).genus + 1 - 1)) (conjMap_apply (F t)) x v
      exact (congrArg Function.Bijective e).mpr
        ((bijective_mfderiv_diffeomorph (symDiffeomorph hb' _) _).comp (hd x))
    · refine (((carries_iff_eq a (G t (Φ.symm y)) _).2 rfl).symm.comp (hc _)).comp
        ((carries_iff_eq (conjugateHomeomorph (E t)) _ _).2 rfl)
    · rw [htor] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      show Φ (G t (Φ.symm (Φ x))) = Φ x
      rw [Φ.symm_apply_apply, hfix x hx]
    · obtain ⟨x, rfl⟩ := Φ.surjective y
      show Φ (G t (Φ.symm (Φ x))) ∈ _ ↔ _
      rw [Φ.symm_apply_apply]
      exact (hdiv (G t x)).trans ((hz x).trans (hdiv x).symm)
  · exact Φ.continuous.comp
      (hGc.comp (continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd)))
  · have hmap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)) ∞
        (fun p : ℝ × SymmetricProductSpace (conjugateDiagram D).Surface (D.genus + 1 - 1) =>
          (p.1, Φ.symm p.2)) :=
      contMDiff_fst.prodMk (hΦs'.comp contMDiff_snd)
    refine hΦs.comp_contMDiffOn (hGs.comp hmap.contMDiffOn fun p hp => ⟨fun h' => hp.1 ?_,
      fun h' => hp.2 (hrep _ h')⟩)
    exact (Φ.apply_symm_apply p.2) ▸ hrep _ h'

variable {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- A generic deformation, read on the conjugate symmetric products, is one of the conjugate
records. -/
private theorem isGenericDeformation_conjugate {T : ℝ} {E : ℝ → AnalyticDiagram X.orientation}
    {F : ∀ t, D.SymProduct → (E t).SymProduct} {F' : D.SymProduct → D'.SymProduct}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hgen : IsGenericDeformation D J D' J' T E F F' K) :
    IsGenericDeformation (conjugateDiagram D)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) (conjugateDiagram D')
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') T
      (fun t => conjugateDiagram (E t)) (fun t => conjMap (F t)) (conjMap F')
      (conjFamily (isAntiBiholomorphic_conjugateHomeomorph D) K) := by
  obtain ⟨⟨U, hU, hK, hlo, hhi, h, himg, htriv, hcont, hns⟩, hreg⟩ := hgen
  choose U' hU' hUU' using fun t => (hU t).conjugate
  set a := conjugateHomeomorph D
  have ha := isAntiBiholomorphic_conjugateHomeomorph D
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨⟨U', hU', isAlmostComplexFamily_conjFamily ha hK, fun t ht => ?_, fun t ht => ?_,
      fun t y => conjugateHomeomorph (E t) (h t (a.symm y)), fun t => ?_,
      isTrivialisation_conjugate htriv, ?_, fun t s hs => ?_⟩,
    (isConjugateCurves_conjugateDiagram D).isRegularStripFamily_conjFamily hK hreg⟩
  · obtain ⟨e, he⟩ := hlo t ht
    refine ⟨?_, fun s hs => congrArg (conjField ha) (he (1 - s) (hmem s hs))⟩
    refine (congrArg (fun P : (C : AnalyticDiagram X.orientation) ×
      (D.SymProduct → C.SymProduct) => (⟨conjugateDiagram P.1, conjMap P.2⟩ :
        (C : AnalyticDiagram X.orientation) × ((conjugateDiagram D).SymProduct → C.SymProduct)))
      e).trans ?_
    exact congrArg (Sigma.mk (conjugateDiagram D)) (conjMap_id D)
  · obtain ⟨e, he⟩ := hhi t ht
    refine ⟨congrArg (fun P : (C : AnalyticDiagram X.orientation) ×
      (D.SymProduct → C.SymProduct) => (⟨conjugateDiagram P.1, conjMap P.2⟩ :
        (C : AnalyticDiagram X.orientation) × ((conjugateDiagram D).SymProduct → C.SymProduct)))
      e, fun s hs y w => ?_⟩
    exact intertwines_conjField ha (isAntiBiholomorphic_conjugateHomeomorph D')
      (conjMap_apply F') (he (1 - s) (hmem s hs)) y w
  · obtain ⟨e, he, he'⟩ := himg t
    refine ⟨conjugateSurfaceMap e a (conjugateHomeomorph (E t)), ?_,
      he'.conjugate (isConjugateDiagram_conjugateDiagram D)
        (isConjugateDiagram_conjugateDiagram (E t))⟩
    funext y
    exact congrArg (conjugateHomeomorph (E t)) (congrFun he (a.symm y))
  · have hS : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a.symm := ha.contMDiff_symm
    have hmap : Continuous fun p : ℝ × TangentBundle 𝓘(ℝ, ℂ) (conjugateDiagram D).Surface =>
        (p.1, tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a.symm p.2) :=
      continuous_fst.prodMk ((hS.continuous_tangentMap (by simp)).comp continuous_snd)
    refine (Manifold.continuous_tangent_neg (hcont.comp hmap)).congr fun p => ?_
    obtain ⟨t, y, v⟩ := p
    obtain ⟨x, rfl⟩ := a.surjective y
    obtain ⟨w, rfl⟩ := surjective_surfaceDeriv ha x v
    have key : ∀ {p q : X.carrier} (_ : p = q) (u u' : EuclideanSpace ℝ (Fin 3)), u = u' →
        (⟨p, u⟩ : TangentBundle (𝓡 3) X.carrier) = ⟨q, u'⟩ := by
      rintro p _ rfl u u' rfl
      rfl
    refine key rfl _ _ ?_
    have hb := isAntiBiholomorphic_conjugateHomeomorph (E t)
    have e1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a.symm (a x) (surfaceDeriv a x w) : ℂ) = w :=
      ha.symm.mfderiv_mfderiv_symm x w
    have e2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => conjugateHomeomorph (E t) (h t (a.symm y)))
        (a x) (surfaceDeriv a x w) : ℂ) =
        surfaceDeriv (conjugateHomeomorph (E t)) (h t x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x w) :=
      mfderiv_conjugate (surfaceDiffeomorph ha) (surfaceDiffeomorph hb)
        (fun q => congrArg (fun r => conjugateHomeomorph (E t) (h t r)) (a.symm_apply_apply q))
        x w
    set u : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x w
    have e3 : Complex.I • surfaceDeriv (conjugateHomeomorph (E t)) (h t x) u =
        surfaceDeriv (conjugateHomeomorph (E t)) (h t x) (-(Complex.I • u)) := by
      rw [map_neg, smul_eq_mul, smul_eq_mul]
      exact (neg_neg _).symm.trans (congrArg Neg.neg (hb.apply.2 (h t x) u)).symm
    have e4 : ∀ u : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (conjugateDiagram (E t)).inclusion
        (conjugateHomeomorph (E t) (h t x))
        (surfaceDeriv (conjugateHomeomorph (E t)) (h t x) u) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (E t).inclusion (h t x) u := fun u => by
      have h1 := mfderiv_comp_apply (g := (conjugateDiagram (E t)).inclusion)
        (f := conjugateHomeomorph (E t)) (h t x)
        (((conjugateDiagram (E t)).isDiagram.complexStructure.contMDiff _).mdifferentiableAt
          (by simp)) ((hb.apply.1 _).mdifferentiableAt (by simp)) u
      rw [(isConjugateDiagram_conjugateDiagram (E t)).2.2.2.1] at h1
      exact h1.symm
    show -(show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (E t).inclusion
        (h t (a.symm (a x))) (Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t)
          (a.symm (a x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a.symm (a x) (surfaceDeriv a x w))))) =
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡 3)
        (conjugateDiagram (E t)).inclusion (conjugateHomeomorph (E t) (h t (a.symm (a x))))
        (Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (fun y => conjugateHomeomorph (E t) (h t (a.symm y))) (a x) (surfaceDeriv a x w))))
    rw [e1, e2, a.symm_apply_apply, e3, e4]
    exact (map_neg _ _).symm
  · obtain ⟨N, hNU, hN, hFN⟩ := hns t (1 - s) (hmem s hs)
    exact ⟨conjField (isAntiBiholomorphic_conjugateHomeomorph (E t)) N, hUU' t N hNU,
      (isConjugateTriple_conjugateDiagram (E t)).isNearlySymmetric_conjField hN,
      intertwines_conjField ha (isAntiBiholomorphic_conjugateHomeomorph (E t))
        (conjMap_apply (F t)) hFN⟩

/-- **Deformations of the conjugates.**  Records joined by a generic deformation have conjugates
joined by one. -/
theorem IsJoinedByDeformation.conjugate (hDD : IsJoinedByDeformation D J D' J') :
    IsJoinedByDeformation (conjugateDiagram D)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) (conjugateDiagram D')
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') :=
  let ⟨_, _, _, _, _, hgen⟩ := hDD
  ⟨_, _, _, _, _, isGenericDeformation_conjugate hgen⟩

/-- The conjugate of a deformation has the counts of the deformation. -/
private theorem deformationCount_conjugate {F' : D.SymProduct → D'.SymProduct}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K)
    {x : D.Generator} {y : D'.Generator} {x' : (conjugateDiagram D).Generator}
    {y' : (conjugateDiagram D').Generator} (hx : Carries (conjugateHomeomorph D) x.1 x'.1)
    (hy : Carries (conjugateHomeomorph D') y.1 y'.1) (n : ℤ) :
    deformationCount (conjMap F') (conjFamily (isAntiBiholomorphic_conjugateHomeomorph D) K) x' y'
        n = deformationCount F' K x y n := by
  have ha := isAntiBiholomorphic_conjugateHomeomorph D
  set Φ := symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) with hΦ
  have hx' : x'.1 = Φ x.1 := ((carries_iff_eq _ _ _).1 hx).symm
  have hy' : y'.1 = symHomeomorph (conjugateHomeomorph D') (D'.genus + 1 - 1) y.1 :=
    ((carries_iff_eq _ _ _).1 hy).symm
  refine (finsum_mem_eq_of_bijOn Φ ⟨fun v hv => ?_, Φ.injective.injOn, fun w hw => ?_⟩
    fun v _ => ?_).symm
  · show conjMap F' (Φ v) = y'.1
    rw [conjMap_apply, hy', show F' v = y.1 from hv]
  · obtain ⟨v, rfl⟩ := Φ.surjective w
    exact ⟨v, (symHomeomorph (conjugateHomeomorph D') _).injective
      ((conjMap_apply F' v).symm.trans ((show conjMap F' (Φ v) = y'.1 from hw).trans hy')), rfl⟩
  · rw [hx', ← (isConjugateDiagram_conjugateDiagram D).2.2.2.2.2.2.2]
    exact (continuationCount_symHomeomorph (isConjugateCurves_conjugateDiagram D) D.basepoint hK
      (isAlmostComplexFamily_conjFamily ha hK) (intertwinesConjugateFamily_conjFamily ha K)
      x.1 v n).symm

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **Conjugation carries deformations to deformations**: between the conjugate vertices on the
conjugate diagrams there is a deformation move whose map commutes with `η`. -/
theorem exists_chainMove_deformation (hs : SmoothEulerStructure.conj s = s)
    {n m : FloerVertex X f s}
    {joined : IsJoinedByDeformation n.diagram n.path m.diagram m.path}
    {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hφ : (ElementaryMove.deformation n m joined).IsChainMap φ)
    (hadm : (conjugateDiagram n.diagram).IsAdmissibleFor f s)
    (hP : conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
      GenericPaths (conjugateDiagram n.diagram))
    (hadm' : (conjugateDiagram m.diagram).IsAdmissibleFor f s)
    (hP' : conjPath (isAntiBiholomorphic_conjugateHomeomorph m.diagram) m.path ∈
      GenericPaths (conjugateDiagram m.diagram)) :
    ∃ ψ, IsChainMoveComposite (n.conjugate hadm hP) (m.conjugate hadm' hP') ψ ∧
      n.AreHomotopic (m.conjugate hadm' hP')
        (ψ ∘ₗ n.conjugationIso (n.conjugate hadm hP) (conjugateHomeomorph n.diagram))
        (m.conjugationIso (m.conjugate hadm' hP') (conjugateHomeomorph m.diagram) ∘ₗ φ) := by
  obtain ⟨T, E, F, F', K, hgen, hφ⟩ := hφ
  have hn := n.isConjugate_conjugate hadm hP
  have hm := m.isConjugate_conjugate hadm' hP'
  have key := hn.homotopic_levelMap (c' := fun x' y' => deformationCount (conjMap F')
    (conjFamily (isAntiBiholomorphic_conjugateHomeomorph n.diagram) K) x'.1 y'.1) hm hs hs hs hs
    (fun x y x' y' hx hy i => deformationCount_conjugate hgen.1.choose_spec.2.1 hx hy i) hφ
  exact ⟨_, .move (.deformation (n.conjugate hadm hP) (m.conjugate hadm' hP') joined.conjugate) _
    ⟨_, _, _, _, _, isGenericDeformation_conjugate hgen, key.1⟩, key.2⟩

end FloerAnalysis
