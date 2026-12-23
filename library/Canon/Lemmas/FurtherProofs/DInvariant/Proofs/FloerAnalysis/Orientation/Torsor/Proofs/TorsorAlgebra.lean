import Canon.HeegaardFloer.OrientationClass
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Domains
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Twist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.Duality

/-!
# The torsor of systems of orientations

Periodic domains on the surface of a diagram go with maps to the circle, so a sign of maps twists
a system of orientations, and every system is the twist of every other.  If the ratio of two
systems multiplies under juxtaposition and is one on constant domains, it depends on a class only
through its domain up to a constant, and so is a homomorphism of the maps to the circle: this is
the action of `Hom(H¹(Y; ℤ), ℤ/2)` of Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, §3.6.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Orientation.existsUnique_hasOrientationDifference`: two
  systems have one difference.
* `FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_hasOrientationDifference`: every
  homomorphism is a difference.
*
  `FurtherProofs.DInvariant.FloerAnalysis.Orientation.areEquivalent_iff_hasOrientationDifference_one`:
  equivalence is difference one. -/

open Set Function Topology Manifold

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Orientation

open _root_.FloerAnalysis _root_.FloerAnalysis.Orientation

open _root_.HeegaardFloer _root_.HeegaardFloer.HasChernPairing HeegaardFloer.WhitneyPath Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

omit [CompactSpace M] in
/-- The Heegaard surface off the circles is the image of the surface off the curves. -/
theorem offCircles_eq_image :
    (D.lowerBody ∩ D.upperBody) \ (circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        circleSet fun i => D.inclusion ∘ D.upper i) =
      D.inclusion '' offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  rw [circleSet_comp, circleSet_comp, ← D.isDiagram.complexStructure.range_eq, ← image_univ,
    ← image_sdiff_union D.isDiagram.complexStructure.isEmbedding.injective, offCurves_eq_diff]

omit [CompactSpace M] in
/-- The basepoint lies off the curves. -/
theorem basepoint_mem_offCurves :
    D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  have h := fun j => DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 j
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

omit [CompactSpace M] in
/-- A periodic domain in the manifold is one on the surface. -/
theorem isPeriodicDomain_comp_inclusion {P : M → ℤ}
    (h : IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (circleSet fun i => D.inclusion ∘ D.lower i) (circleSet fun i => D.inclusion ∘ D.upper i)
      {D.inclusion D.basepoint} P) :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint}
      (P ∘ D.inclusion) := by
  refine IsPeriodicDomain.comp D.isDiagram.complexStructure.isEmbedding ?_
  rw [image_univ, D.isDiagram.complexStructure.range_eq, image_singleton, ← circleSet_comp,
    ← circleSet_comp]
  exact h

/-- A periodic domain on the surface extends to the manifold and there has a dual map. -/
theorem exists_isDual_of_surface {f : D.Surface → ℤ}
    (hf : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} f) :
    ∃ (P : M → ℤ) (θ : C(M, Circle)), (∀ p, P (D.inclusion p) = f p) ∧
      IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) P fun y => (θ y : ℂ) := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have he : extend D.inclusion f 0 ∘ D.inclusion = f :=
    funext fun p => hι.injective.extend_apply f 0 p
  have h := Diag.isPeriodicDomain_image hι (φ := extend D.inclusion f 0) (by rw [he]; exact hf)
  rw [image_univ, D.isDiagram.complexStructure.range_eq, ← circleSet_comp, ← circleSet_comp,
    image_singleton] at h
  obtain ⟨θ, hθ⟩ := exists_isDual_of_isPeriodicDomain o D.isDiagram.isPointed h
  exact ⟨_, θ, congrFun he, hθ⟩

omit [CompactSpace M] in
/-- A function that gives the multiplicities of a class is its domain. -/
theorem isDomain_of_hasClassMultiplicity {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {f : D.Surface → ℤ}
    (h : ∀ p, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ
        (f p)) :
    FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f := fun p hp n => by
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hp
  exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hpa hpb hn (h p hp),
    fun hn => hn ▸ h p hp⟩

omit [CompactSpace M] in
/-- The domain of a class at a generator is a periodic domain and a constant. -/
theorem isPeriodicDomain_domain {x : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x}
    {f : D.Surface → ℤ} (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint}
      fun p => f p - f D.basepoint := by
  have : T2Space D.Surface := D.isDiagram.complexStructure.isEmbedding.t2Space
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact hf.isPeriodicDomain_sub_const (fun k => (isCompact_range (ha.continuous k)).isClosed)
    (fun k => (isCompact_range (hb.continuous k)).isClosed)
    fun p hp => by rw [mem_singleton_iff.1 hp]

omit [CompactSpace M] in
/-- A periodic domain is, up to a constant, the domain of a compared class at every generator. -/
theorem exists_comparedClass (x : D.Generator) {f : D.Surface → ℤ}
    (hf : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} f) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
      (c : ℤ), D.IsComparedClass x φ ∧
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => f p + c := by
  rcases lt_trichotomy (D.genus + 1 - 1) 1 with hd | hd | hd
  · have hC := D.isDiagram.complexStructure
    have : PreconnectedSpace D.Surface := by
      refine ⟨hC.isEmbedding.isInducing.isPreconnected_image.1 ?_⟩
      rw [image_univ, hC.range_eq]
      exact D.isDiagram.isPointed.isHeegaardSplitting.isConnected_inter.isPreconnected
    have he : ∀ c : Fin (D.genus + 1 - 1) → Circle → D.Surface, circleSet c = ∅ := fun c =>
      iUnion_eq_empty.2 fun i => absurd i.2 (by omega)
    have h0 : ∀ p, f p = 0 := fun p => by
      rw [hf.1 D.basepoint (by simp [he]) p (by
        rw [he, he, union_self, sdiff_empty]
        exact isPreconnected_univ.subset_connectedComponentIn (mem_univ _) Subset.rfl
          (mem_univ _))]
      exact hf.2.1 _ rfl
    set φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x :=
      (classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) with hφ
    obtain ⟨g, hg⟩ := exists_isDomain φ
    have h2 := isDomain_juxtapose x.2 x.2 x.2 hg hg
    rw [hφ, (juxtapose_refl x.2 x.2 _).1] at h2
    have hg0 : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g p = 0 := fun p hp => by
      have := h2.eqOn hg hp
      rw [Pi.add_apply] at this
      linarith
    refine ⟨φ, 0, Or.inl ?_, fun p hp n => ?_⟩
    · exact ((hg _ (basepoint_mem_offCurves D)) 0).2 (hg0 _ (basepoint_mem_offCurves D)).symm
    · simp only [hg p hp n, hg0 p hp, h0 p, add_zero]
  · obtain ⟨φ, c, h⟩ := PointedDiagram.exists_isDomain_add_of_isPeriodicDomain
      (D := AnalyticBridge.pointed D (by omega)) hd x.2 hf
    exact ⟨φ, c, Or.inr (by omega), h⟩
  · obtain ⟨φ, h⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain
      (D := AnalyticBridge.pointed D (by omega)) hd x hf
    refine ⟨φ, 0, Or.inl ?_, by simpa only [add_zero] using h⟩
    exact (h _ (basepoint_mem_offCurves D) 0).2 (hf.2.1 _ rfl).symm

omit [CompactSpace M] in
/-- Maps with one dual domain have one sign. -/
theorem map_eq_of_isDual (δ : C(M, Circle) →* ℤˣ) {P : M → ℤ} {θ θ' : C(M, Circle)}
    (h : IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) P fun y => (θ y : ℂ))
    (h' : IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) P fun y => (θ' y : ℂ)) : δ θ = δ θ' := by
  obtain ⟨f, hf, he⟩ := SpinAdmissible.exists_lift_of_isDual D.isDiagram.isPointed
    (by fun_prop) (by fun_prop) (fun x => Circle.norm_coe _) (fun x => Circle.norm_coe _) h h'
  let u : C(M, Circle) := ⟨fun x => Circle.exp (π * f x), by fun_prop⟩
  rw [show θ = θ' * (u * u) from ContinuousMap.ext fun x => Subtype.ext (by
      rw [he x]
      simp only [u, ContinuousMap.mul_apply, ContinuousMap.coe_mk, Circle.coe_mul, Circle.coe_exp,
        ← Complex.exp_add]
      push_cast
      ring_nf),
    map_mul, map_mul, Int.units_mul_self, mul_one]

/-- **Every homomorphism is the difference from a given system**, on any set of generators. -/
theorem exists_hasOrientationDifference (or : D.Orientations) (G : Set D.Generator)
    (δ : C(M, Circle) →* ℤˣ) :
    ∃ or₂ : D.Orientations, AnalyticDiagram.HasOrientationDifference or or₂ G δ := by
  classical
  choose P θ hP hθ using fun f : {f : D.Surface → ℤ // IsPeriodicDomain univ (circleSet D.lower)
    (circleSet D.upper) {D.basepoint} f} => exists_isDual_of_surface D f.2
  let g : (D.Surface → ℤ) → ℤˣ := fun f =>
    if h : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} f then
      δ (θ ⟨f, h⟩) else 1
  have key : ∀ (f : D.Surface → ℤ)
      (_ : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} f)
      (Q : M → ℤ) (τ : C(M, Circle)),
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), Q (D.inclusion p) = f p) →
      IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) Q (fun y => (τ y : ℂ)) → g f = δ τ := by
    intro f hf Q τ hQ hτ
    show dite _ _ _ = _
    rw [dif_pos hf]
    refine map_eq_of_isDual D δ (hθ ⟨f, hf⟩) (isDual_congr hτ fun y hy => ?_)
    rw [offCircles_eq_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    rw [hP ⟨f, hf⟩ p, hQ p hp]
  obtain ⟨χ, hglue, hsphere, hχ⟩ := exists_class_character D g
    (fun f h hf hh => by
      have hs : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint}
          (f + h) := IsPeriodicDomain.add (hf.mono (empty_subset _)) (hh.mono (empty_subset _))
        fun y hy => by rw [hf.2.1 y hy, hh.2.1 y hy, add_zero]
      rw [key _ hs (fun y => P ⟨f, hf⟩ y + P ⟨h, hh⟩ y) (θ ⟨f, hf⟩ * θ ⟨h, hh⟩)
          (fun p _ => by rw [hP ⟨f, hf⟩ p, hP ⟨h, hh⟩ p, Pi.add_apply])
          (isDual_mul o D.isDiagram.isPointed (hθ ⟨f, hf⟩) (hθ ⟨h, hh⟩)),
        map_mul, key f hf _ _ (fun p _ => hP ⟨f, hf⟩ p) (hθ ⟨f, hf⟩),
        key h hh _ _ (fun p _ => hP ⟨h, hh⟩ p) (hθ ⟨h, hh⟩)])
    (fun f h hf hh e => by
      rw [key h hh _ _ (fun p _ => hP ⟨h, hh⟩ p) (hθ ⟨h, hh⟩),
        key f hf (P ⟨h, hh⟩) (θ ⟨h, hh⟩) (fun p hp => by
          rw [hP ⟨h, hh⟩ p, e (offCurves_eq_diff D ▸ hp)]) (hθ ⟨h, hh⟩)])
  refine ⟨twist or χ hglue hsphere, fun x _ φ Q τ _ hQ hτ J _ r _ b _ => ?_⟩
  show (χ φ : ℤ) * _ = _
  have hf := isDomain_of_hasClassMultiplicity D hQ
  rw [hχ φ _ _ (Q (D.inclusion D.basepoint)) hf (isPeriodicDomain_domain D hf)
      fun p _ => (sub_add_cancel _ _).symm,
    key _ (isPeriodicDomain_domain D hf) (fun y => Q y + -Q (D.inclusion D.basepoint)) τ
      (fun p _ => (sub_eq_add_neg _ _).symm) (isDual_add_const hτ _)]

/-- **Equivalence is difference one.** -/
theorem areEquivalent_iff_hasOrientationDifference_one (or or₂ : D.Orientations)
    (G : Set D.Generator) :
    D.AreEquivalent or or₂ G ↔ AnalyticDiagram.HasOrientationDifference or or₂ G 1 := by
  refine ⟨fun h x hx φ _ θ h0 _ _ J h3 r h4 b h5 => ?_, fun h x hx φ J r b h0 h3 h4 h5 => ?_⟩
  · rw [MonoidHom.one_apply, Units.val_one, one_mul]
    exact (h x hx φ J r b h0 h3 h4 h5).symm
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨P, θ, hP, hθ⟩ := exists_isDual_of_surface D (isPeriodicDomain_domain D hf)
  have e := h x hx φ _ θ h0 (fun p hp => (hf p hp _).2 (by rw [hP p, sub_add_cancel]))
    (isDual_add_const hθ (f D.basepoint)) J h3 r h4 b h5
  rw [MonoidHom.one_apply, Units.val_one, one_mul] at e
  exact e.symm

variable (hframe : ∀ ⦃x y : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y),
    ∃ (J : D.StructurePath) (r : StripRep (D.genus + 1 - 1) D.SymProduct)
      (b : StripBorder (D.genus + 1 - 1)),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧ r.IsOver φ ∧
        b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
          (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1)))
  (hratio : ∀ (or or₂ : D.Orientations) ⦃x y : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y),
    ∃ ε : ℤˣ, HasSignRatio or or₂ φ ε)
  (hmul : ∀ (or or₂ : D.Orientations) ⦃x y z : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z)
    (ε ε' : ℤˣ), HasSignRatio or or₂ φ ε → HasSignRatio or or₂ φ' ε' →
      HasSignRatio (x := x) (y := z) or or₂ (juxtapose φ φ') (ε * ε'))
  (hconst : ∀ (or or₂ : D.Orientations) ⦃x : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
    (f : D.Surface → ℤ) (c : ℤ), FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = c) →
      HasSignRatio or or₂ φ 1)

omit [CompactSpace M] in
include hframe in
/-- A class has one ratio. -/
theorem hasSignRatio_unique {or or₂ : D.Orientations} {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {ε ε' : ℤˣ} (h : HasSignRatio or or₂ φ ε) (h' : HasSignRatio or or₂ φ ε') : ε = ε' := by
  obtain ⟨J, r, b, hJ, hr, hb⟩ := hframe φ
  exact (h J r hJ hr).unique (h' J r hJ hr) hJ hr hb

omit [CompactSpace M] in
include hframe hratio hmul hconst in
/-- **Classes whose domains differ by a constant have one ratio**, also at joined generators. -/
theorem hasSignRatio_eq_of_isDomain {or or₂ : D.Orientations} {x y : D.Generator}
    (η : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x}
    {φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) y}
    {f f' : D.Surface → ℤ} {c : ℤ} {ε ε' : ℤˣ}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f')
    (hc : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = f' p + c)
    (h : HasSignRatio or or₂ φ ε) (h' : HasSignRatio or or₂ φ' ε') : ε = ε' := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have huniq := @hasSignRatio_unique
  obtain ⟨g, hg⟩ := exists_isDomain η
  obtain ⟨η', -, -, hη', -⟩ := exists_inverse_class ha hb hab x.2 y.2 η
  obtain ⟨e, he⟩ := hratio or or₂ η
  obtain ⟨e', he'⟩ := hratio or or₂ η'
  have hee : e * e' = 1 := huniq D hframe (hmul _ _ η η' _ _ he he')
    (hconst _ _ _ _ 0 (isDomain_juxtapose x.2 y.2 x.2 hg (hη' g hg)) fun p _ => add_neg_cancel _)
  -- the class at `x` with the domain of `φ'`
  have hχ := hmul _ _ _ η' _ _ (hmul _ _ η φ' _ _ he h') he'
  have hχd := isDomain_juxtapose x.2 y.2 x.2 (isDomain_juxtapose x.2 y.2 y.2 hg hf') (hη' g hg)
  rw [mul_right_comm, hee, one_mul] at hχ
  set χ := juxtapose (juxtapose η φ') η'
  obtain ⟨χ', -, -, hχ', -⟩ := exists_inverse_class ha hb hab x.2 x.2 χ
  obtain ⟨u, hu⟩ := hratio or or₂ χ'
  have h1 : ε * u = 1 := huniq D hframe (hmul _ _ φ χ' _ _ h hu)
    (hconst _ _ _ _ c (isDomain_juxtapose x.2 x.2 x.2 hf (hχ' _ hχd)) fun p hp => by
      simp only [Pi.add_apply, Pi.neg_apply, hc p hp]
      ring)
  have h2 : ε' * u = 1 := huniq D hframe (hmul _ _ χ χ' _ _ hχ hu)
    (hconst _ _ _ _ 0 (isDomain_juxtapose x.2 x.2 x.2 hχd (hχ' _ hχd)) fun p _ => add_neg_cancel _)
  exact mul_right_cancel (h1.trans h2.symm)

include hframe hratio hmul hconst in
/-- **Two systems have one difference** on a non-empty set of joined generators. -/
theorem existsUnique_hasOrientationDifference {G : Set D.Generator} (hG : G.Nonempty)
    (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y))
    (or or₂ : D.Orientations) :
    ∃! δ : C(M, Circle) →* ℤˣ, AnalyticDiagram.HasOrientationDifference or or₂ G δ := by
  obtain ⟨x₀, hx₀⟩ := hG
  choose P hP hPd using exists_isPeriodicDomain_isDual o D.isDiagram.isPointed
  choose φ c hφ hφd using fun θ => exists_comparedClass D x₀
    (isPeriodicDomain_comp_inclusion D (hP θ))
  choose δ hδ using fun θ => hratio or or₂ (φ θ)
  -- the ratio of any class dual to `θ` is `δ θ`
  have key : ∀ x ∈ G, ∀ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) x) (f : D.Surface → ℤ) (Q : M → ℤ) (θ : C(M, Circle)) (k : ℤ) (ε : ℤˣ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = Q (D.inclusion p) + k) →
      IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) Q (fun y => (θ y : ℂ)) →
      HasSignRatio or or₂ ψ ε → ε = δ θ := by
    intro x hx ψ f Q θ k ε hf he hQ hε
    obtain ⟨n, hn⟩ := exists_eq_add_of_isDual D.isDiagram.isPointed (hPd θ) hQ
    refine hasSignRatio_eq_of_isDomain D hframe hratio hmul hconst (hjoin x hx x₀ hx₀).some hf
      (hφd θ) (c := n + k - c θ) (fun p hp => ?_) hε (hδ θ)
    rw [he p hp, hn _ (offCircles_eq_image D ▸ mem_image_of_mem _ hp), comp_apply]
    ring
  let δ' : C(M, Circle) →* ℤˣ := MonoidHom.mk' δ fun θ τ => Eq.symm <|
    key x₀ hx₀ (juxtapose (φ θ) (φ τ)) _ (fun y => P θ y + P τ y) (θ * τ) (c θ + c τ) _
      (isDomain_juxtapose x₀.2 x₀.2 x₀.2 (hφd θ) (hφd τ))
      (fun p _ => by simp only [Pi.add_apply, comp_apply]; ring)
      (isDual_mul o D.isDiagram.isPointed (hPd θ) (hPd τ))
      (hmul _ _ _ _ _ _ (hδ θ) (hδ τ))
  refine ⟨δ', fun x hx ψ Q θ _ hQ hQd J hJ r hr b hb => ?_, fun δ₁ h₁ => ?_⟩
  · obtain ⟨ε, hε⟩ := hratio or or₂ ψ
    obtain rfl := key x hx ψ _ Q θ 0 ε (isDomain_of_hasClassMultiplicity D hQ)
      (fun p _ => (add_zero _).symm) hQd hε
    exact hε J r hJ hr b hb
  · refine MonoidHom.ext fun θ => ?_
    obtain ⟨J, r, b, hJ, hr, hb⟩ := hframe (φ θ)
    have e := h₁ x₀ hx₀ (φ θ) _ θ (hφ θ)
      (fun p hp => ((hφd θ) p hp _).2 rfl) (isDual_add_const (hPd θ) (c θ)) J hJ r hr b hb
    exact (isRatioAt_of_framing hJ hr hb e).unique (hδ θ J r hJ hr) hJ hr hb

end FurtherProofs.DInvariant.FloerAnalysis.Orientation

end
