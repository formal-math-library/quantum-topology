/-
Functoriality of analytic points, and the points of closed subschemes of affine space.
-/
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Maps of analytic points

A morphism of schemes over a topological field `K` induces a continuous map of their points; for an
open immersion it is an open embedding, for a closed immersion a closed embedding.  The points of
the closed subscheme of affine space cut out by an ideal are its zeros, with the topology of the
coordinates.

## Main definitions

* `FurtherTheory.AnalyticPoints.map f`: the map of points of a morphism.
* `FurtherTheory.AnalyticPoints.zeros I`: the closed subscheme of affine space of an ideal.
* `FurtherTheory.AnalyticPoints.zerosHomeomorph I`: its points are the zeros of the ideal.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StatementNotions.SchemePoints

noncomputable section

namespace FurtherTheory.AnalyticPoints

variable {K : Type u} [Field K] [TopologicalSpace K] {X Y : Over (Spec (CommRingCat.of K))}

/-- The map of points of a morphism of schemes over `K`. -/
def map (f : X ⟶ Y) (p : analyticPoints X) : analyticPoints Y :=
  ⟨p.1 ≫ f.left, by rw [Category.assoc, Over.w]; exact p.2⟩

/-- A point maps into an open if it lies in the preimage. -/
theorem map_mem_pointsIn {f : X ⟶ Y} {p : analyticPoints X} {V : Y.left.Opens} :
    map f p ∈ pointsIn V ↔ p ∈ pointsIn (f.left ⁻¹ᵁ V) :=
  Iff.rfl

/-- The value of a regular function at the image of a point is the value of its pullback. -/
theorem evalHom_map (f : X ⟶ Y) (p : analyticPoints X) {V : Y.left.Opens} (h : map f p ∈ pointsIn V)
    (g : Γ(Y.left, V)) :
    evalHom (map f p) h g = evalHom p (map_mem_pointsIn.1 h) (f.left.app V g) := by
  have e : (toHom (map f p)).appLE V ⊤ (le_preimage h) =
      f.left.app V ≫ (toHom p).appLE (f.left ⁻¹ᵁ V) ⊤ (le_preimage (map_mem_pointsIn.1 h)) :=
    Scheme.Hom.comp_appLE (toHom p) f.left V ⊤ _
  rw [evalHom, e, Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply]
  rfl

/-- The map of points of a morphism is continuous. -/
theorem continuous_map (f : X ⟶ Y) : Continuous (map f) := by
  refine continuous_of_isOpen fun V g O hO => ?_
  have := isOpen_setOf_evalHom (f.left.app V g) hO
  convert this using 1
  ext p
  exact ⟨fun ⟨h, hg⟩ => ⟨h, evalHom_map f p h g ▸ hg⟩, fun ⟨h, hg⟩ =>
    ⟨h, (evalHom_map f p h g).symm ▸ hg⟩⟩

/-- The map of points of a monomorphism is injective. -/
theorem injective_map (f : X ⟶ Y) [Mono f.left] : Function.Injective (map f) := fun _ _ h =>
  toHom_injective ((cancel_mono f.left).1 (congrArg toHom h))

/-- A point that factors through a monomorphism is the image of a point. -/
theorem mem_range_map (f : X ⟶ Y) {q : analyticPoints Y} (φ : Spec (CommRingCat.of K) ⟶ X.left)
    (h : φ ≫ f.left = toHom q) : q ∈ Set.range (map f) :=
  ⟨⟨φ, by rw [← Over.w f, ← Category.assoc, h]; exact q.2⟩, toHom_injective h⟩

/-- The points of an open subscheme are those in the open. -/
theorem range_map_eq_pointsIn (f : X ⟶ Y) [IsOpenImmersion f.left] :
    Set.range (map f) = pointsIn f.left.opensRange := by
  ext q
  refine ⟨?_, fun h => mem_range_map f (IsOpenImmersion.lift f.left (toHom q) ?_)
    (IsOpenImmersion.lift_fac f.left (toHom q) _)⟩
  · rintro ⟨p, rfl⟩
    exact mem_pointsIn_iff.2 ⟨basePoint p, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact le_preimage h (show x ∈ (⊤ : (Spec (CommRingCat.of K)).Opens) from trivial)

/-- The map of points of an open immersion is an open embedding: the points of an open subscheme
have the subspace topology. -/
theorem isOpenEmbedding_map (f : X ⟶ Y) [IsOpenImmersion f.left] :
    Topology.IsOpenEmbedding (map f) := by
  refine ⟨⟨⟨le_antisymm (continuous_map f).le_induced ?_⟩, injective_map f⟩, ?_⟩
  · refine le_generateFrom ?_
    rintro _ ⟨V, g, O, hO, rfl⟩
    refine ⟨_, isOpen_setOf_evalHom ((f.left.appIso V).inv g) hO, ?_⟩
    ext p
    have hmem : map f p ∈ pointsIn (f.left ''ᵁ V) ↔ p ∈ pointsIn V := by
      rw [map_mem_pointsIn, Scheme.Hom.preimage_image_eq]
    have hval (h : map f p ∈ pointsIn (f.left ''ᵁ V)) :
        evalHom (map f p) h ((f.left.appIso V).inv g) = evalHom p (hmem.1 h) g := by
      rw [evalHom_map]
      have := congrArg (fun φ => evalHom p (map_mem_pointsIn.1 h) (φ.hom g))
        (Scheme.Hom.appIso_inv_app f.left V)
      refine this.trans ?_
      exact evalHom_res (f.left.preimage_image_eq V).le p _ g
    exact ⟨fun ⟨h, hg⟩ => ⟨hmem.1 h, (hval h).subst hg⟩,
      fun ⟨h, hg⟩ => ⟨hmem.2 h, (hval (hmem.2 h)).symm.subst hg⟩⟩
  · rw [range_map_eq_pointsIn]
    exact isOpen_pointsIn _

/-- The points of a closed subscheme are those lying on it. -/
theorem range_map_eq_compl (f : X ⟶ Y) [IsClosedImmersion f.left] :
    Set.range (map f) =
      (pointsIn ⟨(Set.range f.left)ᶜ, f.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩)ᶜ := by
  ext q
  rw [Set.mem_compl_iff, mem_pointsIn_iff]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨p, rfl⟩ h
    exact h ⟨basePoint p, rfl⟩
  · obtain ⟨x, hx⟩ : basePoint q ∈ Set.range f.left := not_not.1 h
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := toHom q) x
      default hx
    have : Surjective (pullback.snd f.left (toHom q)) :=
      ⟨fun y => ⟨z, @Subsingleton.elim (PrimeSpectrum K) _ _ y⟩⟩
    have := isIso_of_isClosedImmersion_of_surjective (pullback.snd f.left (toHom q))
    refine mem_range_map f (inv (pullback.snd f.left (toHom q)) ≫ pullback.fst _ _) ?_
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

/-- The map of points of a closed immersion is a closed embedding: the points of a closed subscheme
have the subspace topology. -/
theorem isClosedEmbedding_map (f : X ⟶ Y) [IsClosedImmersion f.left] :
    Topology.IsClosedEmbedding (map f) := by
  refine ⟨⟨⟨le_antisymm (continuous_map f).le_induced ?_⟩, injective_map f⟩, ?_⟩
  · refine le_generateFrom ?_
    rintro _ ⟨V, g, O, hO, rfl⟩
    refine ⟨⋃ (U : Y.left.Opens) (hUV : f.left ⁻¹ᵁ U ≤ V) (g' : Γ(Y.left, U))
      (_ : f.left.app U g' = X.left.presheaf.map (homOfLE hUV).op g),
      {q | ∃ h : q ∈ pointsIn U, evalHom q h g' ∈ O},
      isOpen_iUnion fun U => isOpen_iUnion fun _ => isOpen_iUnion fun g' => isOpen_iUnion fun _ =>
        isOpen_setOf_evalHom g' hO, ?_⟩
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨U, hUV, g', e, h, hg⟩
      rw [evalHom_map, e, evalHom_res] at hg
      exact ⟨_, hg⟩
    · rintro ⟨hp, hg⟩
      obtain ⟨V', hV', hVV'⟩ := f.left.isClosedEmbedding.isInducing.isOpen_iff.1 V.2
      have hmem : basePoint (map f p) ∈ V' := by
        show basePoint p ∈ f.left ⁻¹' V'
        rw [hVV']
        exact mem_pointsIn_iff.1 hp
      obtain ⟨U, hU, hpU, hUV'⟩ := exists_isAffineOpen_mem_and_subset
        (X := Y.left) (x := basePoint (map f p)) (U := ⟨V', hV'⟩) hmem
      have hUV : f.left ⁻¹ᵁ U ≤ V := fun x hx => by
        rw [← SetLike.mem_coe, ← Opens.carrier_eq_coe, ← hVV']
        exact hUV' hx
      obtain ⟨g', hg'⟩ := f.left.app_surjective U hU (X.left.presheaf.map (homOfLE hUV).op g)
      refine ⟨U, hUV, g', hg', mem_pointsIn_iff.2 hpU, ?_⟩
      rw [evalHom_map, hg', evalHom_res]
      exact hg
  · rw [range_map_eq_compl]
    exact (isOpen_pointsIn _).isClosed_compl

/-- The points of an open cover determine the topology. -/
theorem isOpen_iff_of_cover {ι : Type*} {U : ι → X.left.Opens} (hU : ⨆ i, U i = ⊤)
    (S : Set (analyticPoints X)) : IsOpen S ↔ ∀ i, IsOpen (S ∩ pointsIn (U i)) := by
  refine ⟨fun h i => h.inter (isOpen_pointsIn _), fun h => ?_⟩
  rw [← Set.inter_univ S, ← iUnion_pointsIn hU, Set.inter_iUnion]
  exact isOpen_iUnion h

/-- The closed subscheme of affine space cut out by an ideal of polynomials. -/
abbrev zeros {σ : Type u} (I : Ideal (MvPolynomial σ K)) : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial σ K ⧸ I))))

/-- The regular function on the closed subscheme given by a polynomial. -/
def restrict {σ : Type u} (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K →+* Γ((zeros I).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (MvPolynomial σ K ⧸ I))).inv.hom.comp (Ideal.Quotient.mk I)

omit [TopologicalSpace K] in
/-- Every regular function on the closed subscheme is given by a polynomial. -/
theorem restrict_surjective {σ : Type u} (I : Ideal (MvPolynomial σ K)) :
    Function.Surjective (restrict I) :=
  (Scheme.ΓSpecIso (.of (MvPolynomial σ K ⧸ I))).commRingCatIsoToRingEquiv.symm.surjective.comp
    Ideal.Quotient.mk_surjective

omit [TopologicalSpace K] in
/-- The polynomials that vanish on the closed subscheme are those in the ideal. -/
theorem ker_restrict {σ : Type u} (I : Ideal (MvPolynomial σ K)) :
    RingHom.ker (restrict I) = I := by
  ext q
  rw [RingHom.mem_ker, restrict, RingHom.comp_apply, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _
    (Scheme.ΓSpecIso (.of (MvPolynomial σ K ⧸ I))).commRingCatIsoToRingEquiv.symm.injective

omit [TopologicalSpace K] in
/-- Constant polynomials give constants. -/
theorem restrict_comp_C {σ : Type u} (I : Ideal (MvPolynomial σ K)) :
    (restrict I).comp MvPolynomial.C = constHom (X := zeros I) ⊤ := by
  have h := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap K (MvPolynomial σ K ⧸ I))))
  have e : (zeros I).hom.appLE ⊤ ⊤ (le_preimage_top ⊤) = (zeros I).hom.appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [constHom, e]
  exact h

/-- **The points of a closed subscheme of affine space** are the zeros of its ideal, with the topology
of the coordinates. -/
def zerosHomeomorph [IsTopologicalDivisionRing K] [T1Space K] {σ : Type u}
    (I : Ideal (MvPolynomial σ K)) :
    analyticPoints (zeros I) ≃ₜ {a : σ → K | ∀ q ∈ I, MvPolynomial.eval a q = 0} :=
  (Homeomorph.Set.univ _).symm.trans <| (Homeomorph.setCongr pointsIn_top.symm).trans <|
    (chart (@isAffineOpen_top _ (inferInstanceAs (IsAffine (Spec _)))) (restrict_surjective I)
      (restrict_comp_C I)).trans <|
      Homeomorph.setCongr (by rw [ker_restrict])

/-- Every point lies in the whole scheme. -/
theorem le_preimage_top_of (p : analyticPoints X) : p ∈ pointsIn (⊤ : X.left.Opens) :=
  fun _ _ => trivial

/-- The coordinates of a point are the values of the variables. -/
theorem zerosHomeomorph_apply [IsTopologicalDivisionRing K] [T1Space K] {σ : Type u}
    (I : Ideal (MvPolynomial σ K)) (p : analyticPoints (zeros I)) (i : σ) :
    (zerosHomeomorph I p).1 i =
      evalHom p (le_preimage_top_of p) (restrict I (MvPolynomial.X i)) :=
  rfl

/-- A common zero of an ideal as a point of its closed subscheme: evaluation at the zero. -/
def ofZero {σ : Type u} (I : Ideal (MvPolynomial σ K))
    (a : {a : σ → K | ∀ q ∈ I, MvPolynomial.eval a q = 0}) : analyticPoints (zeros I) :=
  ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I (MvPolynomial.eval a.1) a.2)), by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => MvPolynomial.eval_C c)⟩

/-- The value of a polynomial at the point of a zero is its value at the zero. -/
theorem evalHom_ofZero {σ : Type u} (I : Ideal (MvPolynomial σ K))
    (a : {a : σ → K | ∀ q ∈ I, MvPolynomial.eval a q = 0}) (h : ofZero I a ∈ pointsIn ⊤)
    (q : MvPolynomial σ K) : evalHom (ofZero I a) h (restrict I q) = MvPolynomial.eval a.1 q := by
  let φ := CommRingCat.ofHom (Ideal.Quotient.lift I (MvPolynomial.eval a.1) a.2)
  have e : (toHom (ofZero I a)).appLE ⊤ ⊤ (le_preimage h) = (Spec.map φ).appTop :=
    Scheme.Hom.appLE_eq_app _
  have e' := congrArg (fun ψ => ψ.hom (restrict I q)) (Scheme.ΓSpecIso_naturality φ)
  rw [evalHom, e]
  refine e'.trans ?_
  show φ.hom ((Scheme.ΓSpecIso (.of (MvPolynomial σ K ⧸ I))).hom.hom
    ((Scheme.ΓSpecIso (.of (MvPolynomial σ K ⧸ I))).inv.hom (Ideal.Quotient.mk I q))) = _
  have e₂ := congrArg (fun ψ => ψ.hom (Ideal.Quotient.mk I q))
    (Scheme.ΓSpecIso (.of (MvPolynomial σ K ⧸ I))).inv_hom_id
  exact congrArg φ.hom e₂

/-- The inverse of the homeomorphism sends a zero to the evaluation at it. -/
theorem zerosHomeomorph_symm_apply [IsTopologicalDivisionRing K] [T1Space K] {σ : Type u}
    (I : Ideal (MvPolynomial σ K)) (a : {a : σ → K | ∀ q ∈ I, MvPolynomial.eval a q = 0}) :
    (zerosHomeomorph I).symm a = ofZero I a := by
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext (funext fun i => ?_)
  rw [zerosHomeomorph_apply, evalHom_ofZero, MvPolynomial.eval_X]

/-- The chart of an affine open of a scheme locally of finite type, as an open immersion of a closed
subscheme of affine space. -/
theorem exists_openImmersion_zeros {K : Type} [Field K] {X : Over (Spec (CommRingCat.of K))}
    [LocallyOfFiniteType X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)) (f : zeros I ⟶ X) (_ : IsOpenImmersion f.left),
      f.left.opensRange = U := by
  obtain ⟨n, π, hπ, hC⟩ := exists_presentation hU
  let e : MvPolynomial (Fin n) K ⧸ RingHom.ker π ≃+* Γ(X.left, U) :=
    RingHom.quotientKerEquivOfSurjective hπ
  let ε : CommRingCat.of (MvPolynomial (Fin n) K ⧸ RingHom.ker π) ≅ Γ(X.left, U) :=
    e.toCommRingCatIso
  have hw : (Spec.map ε.inv ≫ hU.fromSpec) ≫ X.hom = (zeros (RingHom.ker π)).hom := by
    rw [Category.assoc, fromSpec_comp_hom, ← Spec.map_comp, ← hC]
    show Spec.map _ = Spec.map _
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact e.symm_apply_apply (Ideal.Quotient.mk _ (MvPolynomial.C c))
  refine ⟨n, RingHom.ker π, Over.homMk (Spec.map ε.inv ≫ hU.fromSpec) hw,
    inferInstanceAs (IsOpenImmersion (Spec.map ε.inv ≫ hU.fromSpec)), ?_⟩
  show (Spec.map ε.inv ≫ hU.fromSpec).opensRange = U
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact hU.opensRange_fromSpec

/-- Two topologies for which a jointly surjective family of maps are open embeddings agree. -/
theorem topology_eq_of_isOpenEmbedding {P ι : Type*} {Q : ι → Type*} [∀ i, TopologicalSpace (Q i)]
    (φ : ∀ i, Q i → P) (hφ : ∀ p, ∃ i q, φ i q = p) (s t : TopologicalSpace P)
    (hs : ∀ i, @Topology.IsOpenEmbedding _ _ _ s (φ i))
    (ht : ∀ i, @Topology.IsOpenEmbedding _ _ _ t (φ i)) : s = t := by
  have key : ∀ s t : TopologicalSpace P, (∀ i, @Topology.IsOpenEmbedding _ _ _ s (φ i)) →
      (∀ i, @Topology.IsOpenEmbedding _ _ _ t (φ i)) → s ≤ t := by
    intro s t hs ht S hS
    have : S = ⋃ i, φ i '' (φ i ⁻¹' S) := by
      ext p
      simp only [Set.mem_iUnion]
      constructor
      · intro hp
        obtain ⟨i, q, rfl⟩ := hφ p
        exact ⟨i, q, hp, rfl⟩
      · rintro ⟨i, q, hq, rfl⟩
        exact hq
    rw [this]
    exact @isOpen_iUnion _ _ s _ fun i => @Topology.IsOpenEmbedding.isOpenMap _ _ _ _ s (hs i) _
      ((@Topology.IsOpenEmbedding.continuous _ _ _ _ t (ht i)).isOpen_preimage S hS)
  exact le_antisymm (key s t hs ht) (key t s ht hs)

/-- The points of a closed subscheme of affine space have the subspace topology of the coordinates. -/
theorem isInducing_zerosHomeomorph [IsTopologicalDivisionRing K] [T1Space K] {σ : Type u}
    (I : Ideal (MvPolynomial σ K)) :
    Topology.IsInducing fun p : analyticPoints (zeros I) => (zerosHomeomorph I p).1 :=
  Topology.IsInducing.subtypeVal.comp (zerosHomeomorph I).isInducing

/-- The same as an equation of topologies. -/
theorem str_zeros [IsTopologicalDivisionRing K] [T1Space K] {σ : Type u}
    (I : Ideal (MvPolynomial σ K)) : (analyticPoints (zeros I)).str =
      TopologicalSpace.induced (fun p => (zerosHomeomorph I p).1) Pi.topologicalSpace :=
  (isInducing_zerosHomeomorph I).eq_induced

/-- **The construction by gluing closed subschemes of affine spaces gives the analytic topology**: it
is the only choice of topologies for which closed subschemes of affine spaces have the subspace
topology and open subschemes are open subspaces. -/
theorem eq_analyticTopology_of_glued {K : Type} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T1Space K]
    (t : ∀ X : Over (Spec (CommRingCat.of K)), TopologicalSpace (analyticPoints X))
    (hclosed : ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)), t (zeros I) =
      TopologicalSpace.induced (fun p => (zerosHomeomorph I p).1) Pi.topologicalSpace)
    (hopen : ∀ {X Y : Over (Spec (CommRingCat.of K))} (f : X ⟶ Y) [IsOpenImmersion f.left],
      @Topology.IsOpenEmbedding _ _ (t X) (t Y) (map f))
    (X : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType X.hom] :
    t X = (analyticPoints X).str := by
  choose n I f hf hU using fun U : X.left.affineOpens => exists_openImmersion_zeros (X := X) U.2
  have hI : ∀ U, t (zeros (I U)) = (analyticPoints (zeros (I U))).str := fun U =>
    (hclosed _ (I U)).trans (str_zeros (I U)).symm
  refine @topology_eq_of_isOpenEmbedding _ _ _ (fun U => (analyticPoints (zeros (I U))).str)
    (fun U => map (f U)) (fun p => ?_) _ _ (fun U => ?_) fun U => isOpenEmbedding_map (f U)
  · obtain ⟨U, hU', hpU, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := X.left) (x := basePoint p) (U := ⊤) trivial
    have : p ∈ Set.range (map (f ⟨U, hU'⟩)) := by
      rw [range_map_eq_pointsIn, hU]
      exact mem_pointsIn_iff.2 hpU
    exact ⟨_, this⟩
  · rw [← hI]
    exact hopen (f U)

end FurtherTheory.AnalyticPoints
