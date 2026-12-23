/-
Properties of images of diagrams and of their tautological maps.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.Naturality.IsotopyPushforward
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso

/-!
# Images of diagrams: fixed generators, transported paths and gradings

## Main results

* `FloerTheory.Naturality.isTautologicalMap_iff_eq_id`: a diffeomorphism isotopic to the identity
  that fixes the points in which the circles of the two kinds meet acts as the identity.
* `FloerTheory.Naturality.isTransport_path_unique`: a path has only one transport between the times
  zero and one.
* `FloerTheory.Naturality.exists_classEquiv`: on an image by a biholomorphism the classes of Whitney
  disks correspond, with their Maslov indices and multiplicities at the basepoint.
* `FloerTheory.Naturality.levelCount_eq`: carried generators have the same coefficients in the
  differentials.
* `FloerTheory.Naturality.isRelativeGrading_iff`: relative gradings correspond.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis

noncomputable section

namespace FloerTheory.Naturality

variable {X X' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}

/-! ### Diffeomorphisms fixing the generators -/

/-- A diffeomorphism isotopic to the identity carries every `Spin^c` structure to itself. -/
theorem pushesForward_self {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    (s : X.SpinClass) : d.PushesForward s s := by
  obtain ⟨i, hi, hiso⟩ := hd
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  exact hiso.pushesForward (BasedDiffeomorphism.pushesForward_id s)

/-- An identification of surfaces over a map that fixes the points in which the circles of the two
kinds meet carries every generator to itself. -/
theorem carries_self {D : AnalyticDiagram X.orientation} {φ : X.carrier → X.carrier}
    {h : D.Surface ≃ₜ D.Surface} (hh : D.inclusion ∘ h = φ ∘ D.inclusion)
    (hfix : ∀ i j, ∀ p ∈ range (D.lower i) ∩ range (D.upper j),
      φ (D.inclusion p) = D.inclusion p) (x : D.Generator) : Carries h x.1 x.1 := by
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
  have e : h ∘ p = p := funext fun i => D.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hh (p i)).trans (hfix i (τ.symm i) (p i) ⟨hp i, by simpa using hq (τ.symm i)⟩))
  exact ⟨p, Equiv.refl _, hpx, by rw [Equiv.coe_refl, Function.comp_id, e, hpx]⟩

/-- **A diffeomorphism isotopic to the identity that fixes the intersection points of the circles
acts as the identity** on the Floer groups of a diagram with a path that it transports to
themselves. -/
theorem isTautologicalMap_iff_eq_id {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    {D : AnalyticDiagram X.orientation} {J : D.StructurePath} {h : D.Surface ≃ₜ D.Surface}
    (ht : IsTransport d.toDiffeomorph D J D J h)
    (hfix : ∀ i j, ∀ p ∈ range (D.lower i) ∩ range (D.upper j),
      d (D.inclusion p) = D.inclusion p)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J f (D.spinGenerators s)) :
    IsTautologicalMap d f s s D J D J m ↔ m = LinearMap.id := by
  have hcar := carries_self ht.1.2.2.2.1 hfix
  have he : levelMap (pointCoefficient fun x y : D.spinGenerators s => Carries h x.1.1 y.1.1)
      f.levels = LinearMap.id := by
    rw [levelMap_pointCoefficient_equiv (Equiv.refl _) fun x y => ⟨fun hy =>
      Subtype.ext (Subtype.ext (Carries.unique hy (hcar x.1))), fun hy => hy ▸ hcar x.1⟩,
      Equiv.coe_refl, Prod.map_id, Finsupp.lmapDomain_id]
  have hid : IsTautologicalMap d f s s D J D J LinearMap.id :=
    ⟨pushesForward_self hd s, h, ht, (congrArg (InducesOnHomology · (LinearMap.id :
      D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]] D.homology J f (D.spinGenerators s)))
      he).mpr InducesOnHomology.id⟩
  exact ⟨fun hm => hm.unique hid, fun hm => hm ▸ hid⟩

/-! ### Uniqueness of transported paths -/

/-- **A path has only one transport** between the times zero and one. -/
theorem isTransport_path_unique {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier}
    {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {D' : AnalyticDiagram X'.orientation} {J' J'' : D'.StructurePath}
    {h k : D.Surface ≃ₜ D'.Surface} (hJ' : IsTransport d D J D' J' h)
    (hJ'' : IsTransport d D J D' J'' k) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : J' r = J'' r := by
  obtain rfl : h = k := Homeomorph.ext fun p =>
    D'.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hJ'.1.2.2.2.1 p).trans (congrFun hJ''.1.2.2.2.1 p).symm)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_carries_of_mdifferentiable hJ'.2.1 hJ'.2.2.1
    (n := D.genus + 1 - 1) (n' := D'.genus + 1 - 1) (by rw [hJ'.1.1])
  obtain ⟨F, hF, hFJ⟩ := hJ'.2.2.2
  obtain ⟨G, hG, hGJ⟩ := hJ''.2.2.2
  obtain rfl : F = Φ := eq_of_forall_carries hF hΦ
  obtain rfl : G = Φ := eq_of_forall_carries hG hΦ
  funext y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) x).surjective w
  exact (hFJ r hr x v).symm.trans (hGJ r hr x v)

/-! ### Classes of disks and gradings -/

section Classes

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n n' : ℕ}

/-- A map of surfaces carries every tuple to some tuple of an equal length. -/
theorem exists_carries (h : S → S') (e : n' = n) (x : SymmetricProductSpace S n) :
    ∃ y : SymmetricProductSpace S' n', Carries h x y := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨_, p, finCongr e, rfl, rfl⟩

/-- The classes of disks between tuples carried by an antiholomorphic homeomorphism correspond,
with their Maslov indices and their multiplicities at a point and at its image. -/
theorem exists_classEquiv_carries [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {h : S ≃ₜ S'} (hn : n = n')
    (hh : IsAntiBiholomorphic h) {a b : Fin n → Set S} {a' b' : Fin n' → Set S'}
    (τ σ : Fin n' ≃ Fin n) (hτ : ∀ i, a' i = h '' b (τ i)) (hσ : ∀ i, b' i = h '' a (σ i))
    (hac : ∀ i, IsClosed (a i)) (hbc : ∀ i, IsClosed (b i))
    (had : Pairwise fun i j => Disjoint (a i) (a j))
    (hbd : Pairwise fun i j => Disjoint (b i) (b j)) (z : S)
    {x y : SymmetricProductSpace S n} {x' y' : SymmetricProductSpace S' n'}
    (hx : Carries h x x') (hy : Carries h y y') :
    ∃ e : WhitneyClass (torus a) (torus b) x y ≃ WhitneyClass (torus a') (torus b') x' y',
      ∀ φ, (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a' b' (e φ) μ ↔
          HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ) ∧
        ∀ k, HasClassMultiplicity SymmetricProductSpace.mk a' b' (h z) (e φ) k ↔
          HasClassMultiplicity SymmetricProductSpace.mk a b z φ k := by
  subst hn
  obtain rfl := (carries_iff_eq h x x').1 hx
  obtain rfl := (carries_iff_eq h y y').1 hy
  have H : IsConjugateCurves h a b a' b' := ⟨hh, ⟨τ, hτ⟩, ⟨σ, hσ⟩, hac, hbc, had, hbd⟩
  exact ⟨H.classEquiv x y, fun φ => ⟨fun μ => hasClassMaslovIndex_classEquiv_iff H φ μ,
    fun k => hasClassMultiplicity_classEquiv_iff H z φ k⟩⟩

end Classes

/-- The classes of disks of conjugate diagrams correspond at carried tuples. -/
theorem exists_classEquiv_conjugate {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsConjugateDiagram D D' h) {x y : D.SymProduct} {x' y' : D'.SymProduct}
    (hx : Carries h x x') (hy : Carries h y y') :
    ∃ e : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y ≃
        WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) x' y',
      ∀ φ, (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D'.lower)
            (range ∘ D'.upper) (e φ) μ ↔
          HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ) ∧
        ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper)
            D'.basepoint (e φ) k ↔
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
            D.basepoint φ k := by
  obtain ⟨τ, hτ⟩ := hh.exists_lower_equiv
  obtain ⟨σ, hσ⟩ := hh.exists_upper_equiv
  have P := D.isDiagram.isPointed
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hclosed : ∀ c : Circle → D.Surface, Continuous (D.inclusion ∘ c) → IsClosed (range c) :=
    fun c hc => (isCompact_range (hι.continuous_iff.2 hc)).isClosed
  have hdisj : ∀ c c' : Circle → D.Surface,
      Disjoint (range (D.inclusion ∘ c)) (range (D.inclusion ∘ c')) →
        Disjoint (range c) (range c') := fun c c' hcc => by
    rw [range_comp, range_comp] at hcc
    exact (Set.disjoint_image_iff hι.injective).1 hcc
  rw [← hh.2.2.2.2.2.2.2]
  exact exists_classEquiv_carries (by rw [hh.1]) hh.isAntiBiholomorphic τ σ
    (fun i => hh.range_eq_image (hτ i)) (fun i => hh.range_eq_image (hσ i))
    (fun i => hclosed _ (D.isDiagram.lower_isSmoothEmbedding i).contMDiff.continuous)
    (fun i => hclosed _ (D.isDiagram.upper_isSmoothEmbedding i).contMDiff.continuous)
    (fun i j hij => hdisj _ _ (P.lower_disjoint hij))
    (fun i j hij => hdisj _ _ (P.upper_disjoint hij)) D.basepoint hx hy

variable {d : BasedDiffeomorphism X X'} {D : AnalyticDiagram X.orientation}
  {D' : AnalyticDiagram X'.orientation} {h : D.Surface ≃ₜ D'.Surface}

/-- An image by a biholomorphism is a conjugate of the conjugate of the carried diagram. -/
theorem isConjugateDiagram_conjugate_carried (hI : IsImageDiagram d.toDiffeomorph D D' h)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    IsConjugateDiagram (conjugateDiagram (carriedDiagram d D)) D'
      ((conjugateHomeomorph (carriedDiagram d D)).symm.trans h) :=
  ((isImageDiagram_carriedDiagram_iff (e := BasedDiffeomorphism.id X')).2
    (by rw [BasedDiffeomorphism.id_comp]; exact hI)).isConjugateDiagram hh

/-- A tuple carried by the identification is carried in two steps through the conjugate of the
carried diagram. -/
theorem exists_carries_conjugate (hI : IsImageDiagram d.toDiffeomorph D D' h)
    {x : D.SymProduct} {x' : D'.SymProduct} (hx : Carries h x x') :
    ∃ u : (conjugateDiagram (carriedDiagram d D)).SymProduct,
      Carries (conjugateHomeomorph (carriedDiagram d D)) x u ∧
        Carries ((conjugateHomeomorph (carriedDiagram d D)).symm.trans h) u x' := by
  obtain ⟨u, hu⟩ := exists_carries (conjugateHomeomorph (carriedDiagram d D))
    (n := D.genus + 1 - 1) (n' := (conjugateDiagram (carriedDiagram d D)).genus + 1 - 1) rfl x
  obtain ⟨y, hy⟩ := exists_carries ((conjugateHomeomorph (carriedDiagram d D)).symm.trans h)
    (n := (conjugateDiagram (carriedDiagram d D)).genus + 1 - 1) (n' := D'.genus + 1 - 1)
    (by rw [hI.1]; rfl) u
  have e : ((conjugateHomeomorph (carriedDiagram d D)).symm.trans h) ∘
      (conjugateHomeomorph (carriedDiagram d D)) = h :=
    funext fun q => congrArg h ((conjugateHomeomorph (carriedDiagram d D)).symm_apply_apply q)
  have hxy := hu.trans hy
  rw [e] at hxy
  exact ⟨u, hu, (Carries.unique hx hxy).symm ▸ hy⟩

/-- **The classes of Whitney disks of an image correspond**, with their Maslov indices and their
multiplicities at the basepoints. -/
theorem exists_classEquiv (hI : IsImageDiagram d.toDiffeomorph D D' h)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) {x y : D.SymProduct} {x' y' : D'.SymProduct}
    (hx : Carries h x x') (hy : Carries h y y') :
    ∃ e : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y ≃
        WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) x' y',
      ∀ φ, (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D'.lower)
            (range ∘ D'.upper) (e φ) μ ↔
          HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ) ∧
        ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper)
            D'.basepoint (e φ) k ↔
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
            D.basepoint φ k := by
  obtain ⟨u, hu, hu'⟩ := exists_carries_conjugate hI hx
  obtain ⟨v, hv, hv'⟩ := exists_carries_conjugate hI hy
  obtain ⟨e₁, he₁⟩ :=
    exists_classEquiv_conjugate (isConjugateDiagram_conjugateDiagram (carriedDiagram d D)) hu hv
  obtain ⟨e₂, he₂⟩ :=
    exists_classEquiv_conjugate (isConjugateDiagram_conjugate_carried hI hh) hu' hv'
  exact ⟨e₁.trans e₂, fun φ => ⟨fun μ => ((he₂ _).1 μ).trans ((he₁ φ).1 μ),
    fun k => ((he₂ _).2 k).trans ((he₁ φ).2 k)⟩⟩

/-- **Carried tuples have the same coefficients in the differentials**, for a transported path. -/
theorem levelCount_eq {J : D.StructurePath} {J' : D'.StructurePath}
    (ht : IsTransport d.toDiffeomorph D J D' J' h)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) J')
    {x y : D.SymProduct} {x' y' : D'.SymProduct} (hx : Carries h x x') (hy : Carries h y y')
    (k : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
        x' y' k =
      levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        x y k := by
  have hc := isConjugateDiagram_conjugateDiagram (carriedDiagram d D)
  have hk := isConjugateDiagram_conjugate_carried ht.1 ht.2.1
  let A := isAntiBiholomorphic_conjugateHomeomorph (carriedDiagram d D)
  have hJ₁ := intertwinesPaths_conjPath A (J := J)
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries A (n := D.genus + 1 - 1)
    (n' := (conjugateDiagram (carriedDiagram d D)).genus + 1 - 1) rfl
  have hJ₂ : IntertwinesPaths ((conjugateHomeomorph (carriedDiagram d D)).symm.trans h)
      (conjPath A J) fun r x => -J' (1 - r) x := by
    have hG := exists_diffeomorph_carries_of_mdifferentiable (n := D.genus + 1 - 1)
      (n' := D'.genus + 1 - 1) ht.2.1 ht.2.2.1 (by rw [ht.1.1])
    have := (hJ₁.symm ⟨F, hF⟩).reverse.comp ht.2.2.2.reverse ⟨F.symm, fun w => by
      have e := (hF (F.symm w)).symm
      rwa [show F (F.symm w) = w from F.apply_symm_apply w] at e⟩ hG
    simp only [neg_neg, sub_sub_cancel] at this
    exact this
  have hacp := isAlmostComplexPath_conjPath A hJ
  obtain ⟨u, hu, hu'⟩ := exists_carries_conjugate ht.1 hx
  obtain ⟨v, hv, hv'⟩ := exists_carries_conjugate ht.1 hy
  exact (hk.levelCount_eq hacp hJ' hJ₂ hu' hv' k).trans (hc.levelCount_eq hJ hacp hJ₁ hu hv k)

/-- On an image by a biholomorphism the generators of `s` correspond to those of `d_* s`. -/
theorem exists_equiv_spinGenerators (hs : d.PushesForward s s')
    (hI : IsImageDiagram d.toDiffeomorph D D' h) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    ∃ e : D.spinGenerators s ≃ D'.spinGenerators s', ∀ x, Carries h x.1.1 (e x).1.1 := by
  obtain ⟨e₁, he₁⟩ := (isConjugateDiagram_conjugateDiagram (carriedDiagram d D)).exists_matching
    (s := s') rfl (conj_conj_class s')
  obtain ⟨e₂, he₂⟩ := (isConjugateDiagram_conjugate_carried hI hh).exists_matching
    (s := SmoothEulerStructure.conj s') (conj_conj_class s') rfl
  let e₀ : D.spinGenerators s ≃ (carriedDiagram d D).spinGenerators s' :=
    Equiv.setCongr (spinGenerators_pushforwardDiagram D d.toDiffeomorph d.preserves hs).symm
  refine ⟨e₀.trans (e₁.trans e₂), fun x => ?_⟩
  have := ((he₁ (e₀ x) _).2 rfl).trans ((he₂ (e₁ (e₀ x)) _).2 rfl)
  have e : ((conjugateHomeomorph (carriedDiagram d D)).symm.trans h) ∘
      (conjugateHomeomorph (carriedDiagram d D)) = h :=
    funext fun q => congrArg h ((conjugateHomeomorph (carriedDiagram d D)).symm_apply_apply q)
  rwa [e] at this

/-- **The relative grading is natural**: functions on the generators that agree at carried
generators of `s` and of `d_* s` are relative gradings of them together. -/
theorem isRelativeGrading_iff (hs : d.PushesForward s s')
    (hI : IsImageDiagram d.toDiffeomorph D D' h) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    {M : D.Generator → ℤ} {M' : D'.Generator → ℤ}
    (hM : ∀ x ∈ D.spinGenerators s, ∀ y : D'.Generator, Carries h x.1 y.1 → M' y = M x) :
    D'.IsRelativeGrading (D'.spinGenerators s') M' ↔
      D.IsRelativeGrading (D.spinGenerators s) M := by
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators hs hI hh
  have hd : gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D'.lower)
        (range ∘ D'.upper) D'.basepoint (D'.spinGenerators s') =
      gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint (D.spinGenerators s) := by
    unfold gradingIndeterminacyModel
    congr 3
    ext k
    constructor
    · rintro ⟨y, hy, ψ, μ, m, h1, h2, rfl⟩
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      have hxy : Carries h x.1.1 y.1 := by simpa only [hx] using he x
      obtain ⟨E, hE⟩ := exists_classEquiv hI hh hxy hxy
      obtain ⟨φ, rfl⟩ := E.surjective ψ
      exact ⟨x.1, x.2, φ, μ, m, ((hE φ).1 μ).1 h1, ((hE φ).2 m).1 h2, rfl⟩
    · rintro ⟨x, hx, ψ, μ, m, h1, h2, rfl⟩
      obtain ⟨E, hE⟩ := exists_classEquiv hI hh (he ⟨x, hx⟩) (he ⟨x, hx⟩)
      exact ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, E ψ, μ, m, ((hE ψ).1 μ).2 h1, ((hE ψ).2 m).2 h2, rfl⟩
  unfold AnalyticDiagram.IsRelativeGrading HasGradingDifferences
  rw [hd]
  constructor
  · intro H x hx y hy φ μ m h1 h2
    obtain ⟨E, hE⟩ := exists_classEquiv hI hh (he ⟨x, hx⟩) (he ⟨y, hy⟩)
    rw [← hM x hx _ (he ⟨x, hx⟩), ← hM y hy _ (he ⟨y, hy⟩)]
    exact H _ (e ⟨x, hx⟩).2 _ (e ⟨y, hy⟩).2 (E φ) μ m (((hE φ).1 μ).2 h1) (((hE φ).2 m).2 h2)
  · intro H x hx y hy φ μ m h1 h2
    obtain ⟨x₀, hx₀⟩ := e.surjective ⟨x, hx⟩
    obtain ⟨y₀, hy₀⟩ := e.surjective ⟨y, hy⟩
    have hxc : Carries h x₀.1.1 x.1 := by simpa only [hx₀] using he x₀
    have hyc : Carries h y₀.1.1 y.1 := by simpa only [hy₀] using he y₀
    obtain ⟨E, hE⟩ := exists_classEquiv hI hh hxc hyc
    rw [hM _ x₀.2 _ hxc, hM _ y₀.2 _ hyc]
    obtain ⟨ψ, rfl⟩ := E.surjective φ
    exact H _ x₀.2 _ y₀.2 ψ μ m (((hE ψ).1 μ).1 h1) (((hE ψ).2 m).1 h2)

end FloerTheory.Naturality
