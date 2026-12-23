import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal
import Canon.Lemmas.LanglandsSpectral.SL.GoodSubfamily
import Canon.Lemmas.LanglandsSpectral.SL.SectionsPostcomp

/-!
# Left adjoints on commutative algebras with underlying objects in a monoidal class

Let `f` be a symmetric monoidal functor whose functor of underlying infinity-categories has a left
adjoint, and `G` a class of objects on which that left adjoint is monoidal.  A commutative algebra
with underlying object in `G` has a universal arrow to the image of one, with universal underlying
arrow (Lurie, *Higher algebra*, Proposition 7.3.2.6 and Corollary 7.3.2.7).

## Main definitions and results

* `LanglandsSpectral.algebrasMap hf`: the functor between commutative algebras.
* `LanglandsSpectral.exists_isUniversalArrow_algebrasMap`: universal arrows exist.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace LanglandsSpectral

/-- An edge with the simplex of a universal arrow is universal to an equal functor. -/
theorem isUniversalArrow_of_edge_eq {C D : SSet.{u}} {G G' : D ⟶ C} {c c' : C _⦋0⦌}
    {d d' : D _⦋0⦌} {e : Edge c (G.app _ d)} {e' : Edge c' (G'.app _ d')}
    (he : InfinityCat.IsUniversalArrow G e) (hG : G' = G) (hd : d' = d) (h : e'.edge = e.edge) :
    InfinityCat.IsUniversalArrow G' e' := by
  subst hd hG
  obtain rfl : c' = c := e'.src_eq.symm.trans ((congrArg _ h).trans e.src_eq)
  rwa [Edge.ext h]

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)

include hf in
/-- A symmetric monoidal functor carries algebras to algebras. -/
theorem isOperadMap_comp_functor {s : NFin.{u} ⟶ C.total} (hs : IsOperadMap (𝟙 _) C.proj s) :
    IsOperadMap (𝟙 _) D.proj (s ≫ f) := by
  refine ⟨by rw [Category.assoc, hf.1, hs.1], fun e he => ⟨?_, ?_⟩⟩
  · have h : D.proj.app _ ((s ≫ f).app _ e) = C.proj.app _ (s.app _ e) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hf.1 _) (s.app _ e)
    rw [h]
    exact (hs.2 e he).1
  · exact hf.2 _ (hs.2 e he).2

/-- A map over pointed finite sets that keeps coCartesian edges carries algebras with values in
a full part to algebras. -/
theorem isOperadMap_comp_leftAdjoint {P : Set (D.total _⦋0⦌)}
    {F : (InfinityCat.fullSubcomplex D.total P : SSet.{u}) ⟶ C.total}
    (hover : F ≫ C.proj = (InfinityCat.fullSubcomplex D.total P).ι ≫ D.proj)
    (hF : ∀ e, IsCoCartesianEdge ((InfinityCat.fullSubcomplex D.total P).ι ≫ D.proj) e →
      IsCoCartesianEdge C.proj (F.app _ e))
    {t : NFin.{u} ⟶ (InfinityCat.fullSubcomplex D.total P : SSet.{u})}
    (ht : t ≫ (InfinityCat.fullSubcomplex D.total P).ι ≫ D.proj = 𝟙 _)
    (hP : IsOperadMap (𝟙 _) D.proj (t ≫ (InfinityCat.fullSubcomplex D.total P).ι)) :
    IsOperadMap (𝟙 _) C.proj (t ≫ F) := by
  have hp : (t ≫ F) ≫ C.proj = 𝟙 _ := by rw [Category.assoc, hover, ht]
  refine ⟨hp, fun e he => ⟨?_, ?_⟩⟩
  · rw [show C.proj.app _ ((t ≫ F).app _ e) = e from
      ConcreteCategory.congr_hom (NatTrans.congr_app hp _) e]
    exact he.1
  · exact hF _ (isCoCartesianEdge_fullSubcomplex_ι_comp D.proj _ (t.app _ e) (hP.2 e he).2)

/-- The functor between commutative algebras of a symmetric monoidal functor. -/
noncomputable def algebrasMap :
    (commutativeAlgebras C.proj : SSet.{u}) ⟶ (commutativeAlgebras D.proj : SSet.{u}) :=
  sectionsPostcomposition (π := C.proj) (π' := D.proj) (m := 𝟙 NFin.{u})
    (P := IsOperadMap (𝟙 _) C.proj) (Q := IsOperadMap (𝟙 _) D.proj) hf.1
    fun _ _ h => isOperadMap_comp_functor hf h

/-- It is compatible with the underlying objects. -/
theorem algebrasMap_comp_forget :
    algebrasMap hf ≫ commutativeAlgebraForget D.proj =
      commutativeAlgebraForget C.proj ≫ underlyingMap f hf.1 := by
  ext d x
  rfl

/-- The underlying object of the image of an algebra. -/
theorem algebrasMap_forget_app (Y : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌) :
    (commutativeAlgebraForget D.proj).app _ ((algebrasMap hf).app _ Y) =
      (underlyingMap f hf.1).app _ ((commutativeAlgebraForget C.proj).app _ Y) := by
  have h := algebrasMap_comp_forget hf
  generalize commutativeAlgebraForget D.proj = pD, commutativeAlgebraForget C.proj = pC,
    algebrasMap hf = Φ, underlyingMap f hf.1 = g at h Y ⊢
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) Y

/-- The value at a vertex of an edge of sections is its component. -/
theorem evalVertex_edge {K E B : SSet.{u}} {π : E ⟶ B} {m : K ⟶ B} {P : (K ⟶ E) → Prop}
    {x y : (sectionsWith π m P : SSet.{u}) _⦋0⦌} (e : Edge x y) (k : K _⦋0⦌) :
    (evalVertex E k).app _ e.edge.1 = (edgeComponent e k).edge := by
  have h : lift (SSet.const k) (𝟙 Δ[1]) ≫ edgeFamily e =
      SSet.yonedaEquiv.symm e.edge ≫ (sectionsWith π m P).ι ≫ evalVertex E k := by
    rw [edgeFamily, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp,
      evalVertex, comp_lift_assoc, comp_lift_assoc, Category.comp_id, comp_const, comp_const]
  show _ = SSet.yonedaEquiv _
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Composition with a full inclusion is a full inclusion of sections. -/
theorem isFullInclusion_sectionsPostcomposition {K E E' B : SSet.{u}} {π : E' ⟶ B} {m : K ⟶ B}
    {i : E ⟶ E'} (hi : IsFullInclusion i) (Q : (K ⟶ E') → Prop) :
    IsFullInclusion (sectionsPostcomposition (π := i ≫ π) (π' := π) (m := m)
      (P := fun t => Q (t ≫ i)) (Q := Q) rfl fun _ _ h => h) := by
  let ST := sectionsWith (i ≫ π) m fun t => Q (t ≫ i)
  let J := sectionsPostcomposition (π := i ≫ π) (π' := π) (m := m) (P := fun t => Q (t ≫ i))
    (Q := Q) rfl fun _ _ h => h
  have hJi : J ≫ (sectionsWith π m Q).ι = ST.ι ≫ (ihom K).map i := Subcomplex.lift_ι _ _
  have hi' := hi.ihom (K := K)
  have := hi'.mono
  refine ⟨mono_of_mono_fac hJi, fun {S} h hh => ?_⟩
  obtain ⟨h₀, hh₀⟩ := hi'.exists_lift (h ≫ (sectionsWith π m Q).ι) fun v => by
    obtain ⟨w, hw⟩ := hh v
    exact ⟨ST.ι.app _ w, (ConcreteCategory.congr_hom (NatTrans.congr_app hJi _) w).symm.trans
      (congrArg ((sectionsWith π m Q).ι.app _) hw)⟩
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (π := i ≫ π) (m := m) (P := fun t => Q (t ≫ i))
    (MonoidalClosed.uncurry h₀) (by
      rw [← Category.assoc, ← MonoidalClosed.uncurry_natural_right, hh₀]
      exact uncurry_sections_comp
        (h ≫ Subcomplex.homOfLE (inf_le_left : sectionsWith π m Q ≤ sections π m)))
    (fun v => by
      rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, hh₀, lift_const_uncurry_ι]
      exact (sectionsWith_vertex _).2)
  refine ⟨g, (cancel_mono (sectionsWith π m Q).ι).1 ?_⟩
  show (g ≫ J) ≫ _ = _
  rw [Category.assoc, hJi, ← hh₀, ← Category.assoc, MonoidalClosed.uncurry_injective hg]

/-- **An adjunction over the base on a full part gives universal arrows to composition of
sections with the composite.**  A section with values in the part has composition with the unit as
a universal arrow. -/
theorem exists_isUniversalArrow_fullPart {K B E : SSet.{u}} {M₀ N₀ : SSet.QCat.{u}} {π : E ⟶ B}
    [InnerFibration π] {i : M₀.obj ⟶ E} (hi : IsFullInclusion i) [InnerFibration (i ≫ π)]
    {n₀ : N₀.obj ⟶ B} [InnerFibration n₀] {F : M₀ ⟶ N₀} {U : N₀ ⟶ M₀}
    {adj : InfinityCat.Adjunction F U} (hover : adj.IsOver (i ≫ π) n₀) {m : K ⟶ B}
    {Q : (K ⟶ E) → Prop} {Q' : (K ⟶ N₀.obj) → Prop}
    (hF : ∀ t, t ≫ i ≫ π = m → Q (t ≫ i) → Q' (t ≫ F.hom)) {g : N₀.obj ⟶ E}
    (hg : g ≫ π = n₀) (hQ : ∀ t, t ≫ n₀ = m → Q' t → Q (t ≫ g)) (hU : U.hom ≫ i = g)
    (x : (sectionsWith π m Q : SSet.{u}) _⦋0⦌) (t : K ⟶ M₀.obj)
    (ht : t ≫ i = (homVertexEquiv K E).symm x.1) :
    ∃ (y : (sectionsWith n₀ m Q' : SSet.{u}) _⦋0⦌)
      (e : Edge x ((sectionsPostcomposition hg hQ).app _ y)),
      InfinityCat.IsUniversalArrow (sectionsPostcomposition hg hQ) e ∧
        (homVertexEquiv K N₀.obj).symm y.1 = t ≫ F.hom ∧
        edgeFamily e = (t ▷ Δ[1]) ≫ adj.unit ≫ i := by
  subst hU
  have hUP : ∀ t, t ≫ n₀ = m → Q' t → Q ((t ≫ U.hom) ≫ i) := fun t h₁ h₂ => by
    rw [Category.assoc]
    exact hQ t h₁ h₂
  let J := sectionsPostcomposition (π := i ≫ π) (π' := π) (m := m) (P := fun t => Q (t ≫ i))
    (Q := Q) rfl fun _ _ h => h
  let x' : (sectionsWith (i ≫ π) m fun t => Q (t ≫ i) : SSet.{u}) _⦋0⦌ := sectionVertex t
    (by rw [← Category.assoc, ht]; exact (sectionsWith_vertex x).1)
    ((congrArg Q ht).mpr (sectionsWith_vertex x).2)
  have hx : J.app _ x' = x := by
    refine Subtype.ext ((homVertexEquiv K E).symm.injective ?_)
    exact (homVertexEquiv_symm_sectionsPostcomposition rfl (fun _ _ h => h) x').trans
      ((congrArg (· ≫ i) (homVertexEquiv_symm_sectionVertex _ _ _)).trans ht)
  obtain ⟨e₀, he₀, hfam⟩ := exists_isUniversalArrow_postcomposition hover hF hUP x'
  have hGU : sectionsPostcomposition hover.2.1 hUP ≫ J = sectionsPostcomposition hg hQ := by
    refine (cancel_mono (sectionsWith π m Q).ι).1 ?_
    dsimp only [J, sectionsPostcomposition]
    rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
      ← (ihom K).map_comp, Subcomplex.lift_ι]
  have he₁ := isUniversalArrow_map_fullyFaithful he₀
    (isFullyFaithful_of_isFullInclusion (isFullInclusion_sectionsPostcomposition hi Q))
  let y := (sectionsPostcomposition hover.1 hF).app _ x'
  let e : Edge x ((sectionsPostcomposition hg hQ).app _ y) :=
    Edge.mk (e₀.map J).edge ((e₀.map J).src_eq.trans hx)
      ((e₀.map J).tgt_eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hGU _) y))
  refine ⟨y, e, ?_, ?_, ?_⟩
  · exact isUniversalArrow_of_edge_eq he₁ hGU.symm rfl rfl
  · exact (homVertexEquiv_symm_sectionsPostcomposition hover.1 hF x').trans
      (congrArg (· ≫ F.hom) (homVertexEquiv_symm_sectionVertex _ _ _))
  · refine (edgeFamily_map_sectionsPostcomposition rfl (fun _ _ h => h) e₀).trans ?_
    rw [hfam, homVertexEquiv_symm_sectionVertex, Category.assoc]

/-- A morphism of commutative algebras with invertible underlying morphism is invertible. -/
theorem isIso_of_isIso_forget (C : SymmetricMonoidalInfinityCategory.{u})
    {x y : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌} (γ : Edge x y)
    (h : IsIso (HomotopyCategory.homMk
      (γ.map (commutativeAlgebraForget C.proj)).toTruncated)) :
    IsIso (HomotopyCategory.homMk γ.toTruncated) := by
  have := C.isSymmetricMonoidal
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_commutativeAlgebras (q := C.proj)
  have hv : IsIso (edgeClass C
      ((γ.map (commutativeAlgebraForget C.proj)).map (underlying C.proj).ι)) :=
    isIso_edgeClass_fibre C _ h
  refine (InfinityCat.isInvertibleEdge_iff_isIso_class γ).1
    (InfinityCat.isInvertibleEdge_operadAlgebras γ ?_)
  exact (SSet.isInvertibleEdge_iff_isIso_homMk _).2 hv

variable {L : underlyingQCat D ⟶ underlyingQCat C}
  (adj : InfinityCat.Adjunction L (underlyingFunctor hf))
  {G : Colour (homotopyIndex D.proj) → Prop}
  (hG : IsMonoidalClass (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
    (ofSymMon hf) G)

/-- The colour of the underlying object of a commutative algebra. -/
noncomputable abbrev algebraColour (X : (commutativeAlgebras D.proj : SSet.{u}) _⦋0⦌) :
    Colour (homotopyIndex D.proj) :=
  ⟨fibreObj D ((commutativeAlgebraForget D.proj).app _ X),
    (mem_fibre_iff D _).1 ((commutativeAlgebraForget D.proj).app _ X).2⟩

include hG in
/-- An algebra with underlying object in the class is a family of tuples in the class. -/
theorem mem_classVertices_of_algebra (X : (commutativeAlgebras D.proj : SSet.{u}) _⦋0⦌)
    (hX : G (algebraColour X)) (b : NFin.{u} _⦋0⦌) :
    ((homVertexEquiv NFin.{u} D.total).symm X.1).app _ b ∈ classVertices G := by
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective b
  let s := (homVertexEquiv NFin.{u} D.total).symm X.1
  have hs : IsOperadMap (𝟙 _) D.proj s := (sectionsWith_vertex X).2
  have hb : ∀ m, (homotopyIndex D.proj).obj
      (HomotopyCategory.mk (V := (truncation 2).obj D.total) (s.app _ (NFin.pt m))) =
        FinPtd.of m := fun m =>
    (mem_fibre_iff D _).1 ((vertex_mem_fibre_iff _ _ _).2
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 _) (NFin.pt m)))
  have h1 : G ⟨HomotopyCategory.mk (V := (truncation 2).obj D.total) (s.app _ (NFin.pt 1)), hb 1⟩ :=
    by
    refine (congrArg G (Subtype.ext (congrArg HomotopyCategory.mk ?_))).mp hX
    exact (congrArg _ (Equiv.apply_symm_apply _ X.1).symm).trans
      (evalVertex_homVertexEquiv s (NFin.pt 1))
  refine hasTargetsIn_of_tuple hG (hb n) (d := fun _ : Fin n => ⟨_, hb 1⟩)
    (π' := fun i => edgeClass D ((NFin.rho n i).map s)) (fun i => ?_) fun _ => h1
  have hinert : IsInertEdgeOver D.proj (s.app _ (NFin.rho n i).edge) :=
    hs.2 _ ⟨NFin.isInertEdge_rho n i, isCoCartesianEdge_id _⟩
  exact IsCoCartesianEdge.isStronglyCocartesian_homMk (p := projNerve D)
    (e := (NFin.rho n i).map s) hinert.2 (FinPtd.rho n i)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 _) (NFin.rho n i).edge)

include adj hG in
/-- **Commutative algebras with underlying object in the class have universal arrows**, with
universal underlying arrows. -/
theorem exists_isUniversalArrow_algebrasMap (X : (commutativeAlgebras D.proj : SSet.{u}) _⦋0⦌)
    (hX : G (algebraColour X)) :
    ∃ (Y : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌) (e : Edge X ((algebrasMap hf).app _ Y))
      (a : Edge ((commutativeAlgebraForget D.proj).app _ X)
        ((underlyingMap f hf.1).app _ ((commutativeAlgebraForget C.proj).app _ Y))),
      a.edge = (e.map (commutativeAlgebraForget D.proj)).edge ∧
        InfinityCat.IsUniversalArrow (underlyingMap f hf.1) a ∧
        InfinityCat.IsUniversalArrow (algebrasMap hf) e := by
  obtain ⟨U, hp', F, adj', hU, hover, hF, hunit⟩ := exists_adjunction_classSubfamily adj hG
  let T := InfinityCat.fullSubcomplex D.total (classVertices G)
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  have : InnerFibration D.proj := hD.1
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : InnerFibration (T.ι ≫ D.proj) :=
    (isCoCartesianFibration_fullSubfamily hD (isPushforwardClosed_classVertices G)).1
  let s := (homVertexEquiv NFin.{u} D.total).symm X.1
  let t : NFin.{u} ⟶ (T : SSet.{u}) :=
    Subcomplex.lift s (range_le_fullSubcomplex s (mem_classVertices_of_algebra hf hG X hX))
  have htι : t ≫ T.ι = s := Subcomplex.lift_ι _ _
  obtain ⟨Y₁, e₁, he₁, hY₁, hfam⟩ := exists_isUniversalArrow_fullPart
    (isFullInclusion_infinityCat_fullSubcomplex (X := D.total) (classVertices G))
    (adj := adj') hover (Q := IsOperadMap (𝟙 NFin.{u}) D.proj) (Q' := IsOperadMap (𝟙 _) C.proj)
    (fun t ht hP => isOperadMap_comp_leftAdjoint hover.1 hF ht hP) hf.1
    (fun _ _ h => isOperadMap_comp_functor hf h) hU X t htι
  have hy : t.app _ (NFin.pt 1) ∈ (fibre (T.ι ≫ D.proj) (NFin.pt 1)).obj _ := by
    rw [vertex_mem_fibre_iff]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.proj) htι).trans
        (sectionsWith_vertex X).1) : t ≫ T.ι ≫ D.proj = 𝟙 _) _) (NFin.pt 1)
  obtain ⟨x, a, ha, hx, hau⟩ := hunit (NFin.pt 1) ⟨t.app _ (NFin.pt 1), hy⟩
  obtain ⟨θ, hθ, hθ'⟩ := exists_isIso_fibre_fullSubfamily D.proj (classVertices G) (NFin.pt 1)
  let j := fibreMap (p := T.ι ≫ D.proj) (q := D.proj) T.ι rfl (NFin.pt 1)
  have hj : InfinityCat.IsFullyFaithful j :=
    isFullyFaithful_of_lifting (F := j) θ
      ((cancel_mono (fibre D.proj (NFin.pt 1)).ι).1 ((Category.assoc _ _ _).trans hθ'))
      fun _ _ => inferInstance
  have hb := isUniversalArrow_map_fullyFaithful hau hj
  have hmap : fibreMap U.hom hp' (NFin.pt 1) ≫ j = underlyingMap f hf.1 := by
    refine (cancel_mono (underlying D.proj).ι).1 ?_
    rw [underlyingMap_ι, ← hU]
    rfl
  have hval : (evalVertex D.total (NFin.pt 1)).app _ e₁.edge.1 = a.edge.1.1 := by
    refine (evalVertex_edge e₁ (NFin.pt 1)).trans ?_
    show SSet.yonedaEquiv _ = _
    rw [hfam, lift_whiskerRight_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp, ha]
    rfl
  have hd : (commutativeAlgebraForget C.proj).app _ Y₁ = x := by
    refine Subtype.ext (Eq.trans ?_ hx)
    refine Eq.trans ?_ (congrArg (fun k : NFin.{u} ⟶ C.total => k.app _ (NFin.pt 1)) hY₁)
    exact (congrArg _ (Equiv.apply_symm_apply _ Y₁.1).symm).trans
      (evalVertex_homVertexEquiv _ (NFin.pt 1))
  let a₁ : Edge ((commutativeAlgebraForget D.proj).app _ X)
      ((underlyingMap f hf.1).app _ ((commutativeAlgebraForget C.proj).app _ Y₁)) :=
    Edge.mk (e₁.map (commutativeAlgebraForget D.proj)).edge
      (e₁.map (commutativeAlgebraForget D.proj)).src_eq
      ((e₁.map (commutativeAlgebraForget D.proj)).tgt_eq.trans (algebrasMap_forget_app hf Y₁))
  have ha₁ : a₁.edge = (a.map j).edge := Subtype.ext hval
  exact ⟨Y₁, e₁, a₁, rfl, isUniversalArrow_of_edge_eq hb hmap.symm hd ha₁, he₁⟩

end LanglandsSpectral
