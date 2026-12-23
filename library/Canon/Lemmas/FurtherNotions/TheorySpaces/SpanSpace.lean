import Canon.Lemmas.CategoryTheory.PositivitySpan
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.FurtherNotions.TheorySpaces.ConeAction
import Canon.Lemmas.FurtherNotions.TheorySpaces.IdentityVertex

/-!
# The homotopy pullback of positivity for spans of spectra of simplicial sets

-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
open FurtherNotions.TheorySpaces

noncomputable section

namespace CobordismProgram

variable (G : Type) [Group G]

/-- The trivial action on spectra of simplicial sets. -/
def trivialAction : SSet.Spectrum.{0} ⥤ Action SSet.Spectrum.{0} G where
  obj := Action.trivial G
  map f :=
    { hom := f
      comm := fun _ => (Category.id_comp f).trans (Category.comp_id f).symm }

variable {G} {F : Action SSet.Spectrum.{0} G} (hF : ∀ g, F.ρ g = 𝟙 F.V)

/-- Every coherent map between spectra with the trivial action is fixed. -/
def fixedMaps (Q : SSet.Spectrum.{0}) : Action.trivial G (coherentMapsSpace Q F.V) ⟶
    conjugationAction ((trivialAction G).obj Q) F where
  hom := 𝟙 _
  comm g := (Category.comp_id _).trans (Eq.symm ((Category.id_comp _).trans
    ((congrArg (fun f => coherentMapsSpace.restriction (𝟙 Q) F.V ≫ coherentMapsSpace.map Q f)
      (hF g)).trans (restriction_map_id Q F.V))))

/-- The inclusion of the coherent maps in the homotopy fixed points, for trivial actions. -/
def constantSpace (Q : SSet.Spectrum.{0}) :
    coherentMapsSpace Q F.V ⟶ equivariantSpace ((trivialAction G).obj Q) F :=
  (fixedPointsAdjunction G).homEquiv _ _ (universalProjection G _ ≫ fixedMaps hF Q)

/-- The coherent maps from `K` to the coherent maps out of a spectrum `Q`, restricted along an
equivariant map to `Q`. -/
def fixedFamily {E : Action SSet.Spectrum.{0} G} {Q : SSet.Spectrum.{0}}
    (q : E ⟶ (trivialAction G).obj Q) {K : SSet.{0}} (b : K ⟶ coherentMapsSpace Q F.V) :
    Action.trivial G K ⟶ conjugationAction E F :=
  { hom := b, comm := fun _ => (Category.id_comp b).trans (Category.comp_id b).symm :
    Action.trivial G K ⟶ Action.trivial G (coherentMapsSpace Q F.V) } ≫
      fixedMaps hF Q ≫ conjugationAction.map q (𝟙 F)

theorem fixedFamily_hom {E : Action SSet.Spectrum.{0} G} {Q : SSet.Spectrum.{0}}
    (q : E ⟶ (trivialAction G).obj Q) {K : SSet.{0}} (b : K ⟶ coherentMapsSpace Q F.V) :
    (fixedFamily hF q b).hom = b ≫ coherentMapsSpace.restriction q.hom F.V :=
  congrArg (b ≫ ·) ((Category.id_comp _).trans (conjugationAction.map_hom q))

/-- A family of coherent maps as a family of constant homotopy fixed points. -/
theorem comp_constantSpace {E : Action SSet.Spectrum.{0} G} {Q : SSet.Spectrum.{0}}
    (q : E ⟶ (trivialAction G).obj Q) {K : SSet.{0}} (b : K ⟶ coherentMapsSpace Q F.V) :
    b ≫ constantSpace hF Q ≫ equivariantSpace.map q (𝟙 F) =
      (fixedPointsAdjunction G).homEquiv _ _ (universalProjection G K ≫ fixedFamily hF q b) := by
  refine Eq.trans ?_ (((fixedPointsAdjunction G).homEquiv_naturality_right
    ((universalAction G).map b ≫ universalProjection G _ ≫ fixedMaps hF Q)
      (conjugationAction.map q (𝟙 F))).symm.trans ?_)
  · rw [(fixedPointsAdjunction G).homEquiv_naturality_left, Category.assoc]
    rfl
  · rfl

/-- Restriction commutes with the inclusion of the constant maps. -/
theorem constantSpace_naturality {Q Q' : SSet.Spectrum.{0}} (f : Q' ⟶ Q) :
    constantSpace hF Q ≫ equivariantSpace.map ((trivialAction G).map f) (𝟙 F) =
      coherentMapsSpace.restriction f F.V ≫ constantSpace hF Q' := by
  refine (Category.id_comp _).symm.trans ((comp_constantSpace hF _ (𝟙 _)).trans ?_)
  refine Eq.trans ?_ ((fixedPointsAdjunction G).homEquiv_naturality_left _ _)
  refine congrArg _ (Action.hom_ext _ _ ?_)
  exact congrArg (fst _ _ ≫ ·) ((fixedFamily_hom hF _ _).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm))

variable (i : F ⟶ F) (X : PositivitySpan (trivialAction G))

/-- The homotopy pullback of `Map_G(B, F) → Map_G(C, F) ← Map(Q, F)` for a span `B ← C → Q`, where
`i` is the identity of `F`. -/
def spanSpace : SSet.{0} :=
  hoPullback (equivariantSpace.map X.incl i)
    (constantSpace hF X.positive ≫ equivariantSpace.map X.proj i)

variable {i X} {X' X'' : PositivitySpan (trivialAction G)} (hi : i = 𝟙 F)

theorem equivariantSpace_map_comm {A B B' C : Action SSet.Spectrum.{0} G} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ B'} {g' : B' ⟶ C} (h : f ≫ g = f' ≫ g') :
    equivariantSpace.map g i ≫ equivariantSpace.map f i =
      equivariantSpace.map g' i ≫ equivariantSpace.map f' i := by
  rw [← equivariantSpace.map_comp, ← equivariantSpace.map_comp, h]

/-- Restriction along a map of spans. -/
def spanSpace.map (f : X ⟶ X') : spanSpace hF i X' ⟶ spanSpace hF i X :=
  hoPullback.map (equivariantSpace.map f.bulk i) (coherentMapsSpace.restriction f.positive F.V)
    (equivariantSpace.map f.boundary i) (equivariantSpace_map_comm f.incl_comm.symm) (by
      subst hi
      rw [Category.assoc, equivariantSpace_map_comm f.proj_comm.symm, ← Category.assoc,
        constantSpace_naturality, Category.assoc])

/-- The bulk part of a restriction. -/
theorem spanSpace.map_fst (f : X ⟶ X') :
    map hF hi f ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ equivariantSpace.map f.bulk i :=
  hoPullback.map_fst _ _ _ _ _

/-- The positive part of a restriction. -/
theorem spanSpace.map_snd (f : X ⟶ X') : map hF hi f ≫ hoPullback.snd _ _ =
    hoPullback.snd _ _ ≫ coherentMapsSpace.restriction f.positive F.V :=
  hoPullback.map_snd _ _ _ _ _

theorem spanSpace.map_id : map hF hi (𝟙 X) = 𝟙 _ := by
  subst hi
  have h : ∀ E : Action SSet.Spectrum.{0} G, equivariantSpace.map (𝟙 E) (𝟙 F) = 𝟙 _ := fun _ =>
    equivariantSpace.map_id
  refine (hoPullback.hom_ext ?_ ?_ ?_)
  · exact (hoPullback.map_fst _ _ _ _ _).trans ((congrArg (_ ≫ ·) (h _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact (hoPullback.map_snd _ _ _ _ _).trans ((congrArg (_ ≫ ·)
      (coherentMapsSpace.restriction_id _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact (hoPullback.map_path _ _ _ _ _).trans ((congrArg (fun γ => _ ≫ (ihom Δ[1]).map γ)
      (h _)).trans ((congrArg (_ ≫ ·) ((ihom Δ[1]).map_id _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))

theorem spanSpace.map_comp (f : X ⟶ X') (f' : X' ⟶ X'') :
    map hF hi (f ≫ f') = map hF hi f' ≫ map hF hi f := by
  subst hi
  refine Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm
  unfold map
  congr 1

/-- The homotopy pullbacks of spans, as a functor. -/
def spanFunctor : PositivitySpan (trivialAction G) ⥤ SSet.{0}ᵒᵖ where
  obj X := op (spanSpace hF i X)
  map f := (spanSpace.map hF hi f).op
  map_id _ := congrArg Quiver.Hom.op (spanSpace.map_id hF hi)
  map_comp f f' := congrArg Quiver.Hom.op (spanSpace.map_comp hF hi f f')

/-- The families with trivial parameters have the trivial action. -/
def trivialFamily (K : SSet.{0}) :
    familyAction F (Action.trivial G K) ⟶ (trivialAction G).obj (familySpectrum K F.V) where
  hom := 𝟙 (familySpectrum K F.V)
  comm g := (Category.comp_id _).trans (((congrArg (familySpectrum.map (𝟙 K)) (hF g)).trans
    familySpectrum.map_id).trans (Category.id_comp _).symm)

/-- The span that represents the families of elements of the homotopy pullback. -/
def familySpan (K : SSet.{0}) : PositivitySpan (trivialAction G) where
  bulk := familyAction F ((universalAction G).obj K)
  boundary := familyAction F (coneAction G K)
  positive := familySpectrum K F.V
  incl := familyAction.map F ((universalAction G).map (pathSpace.incl K 0) ≫
    coneAction.cylinder G K)
  proj := familyAction.map F (coneAction.base G K) ≫ trivialFamily hF K

namespace familySpan

variable {hF} {K : SSet.{0}}

/-- The map on the end of the cone that a map of spans gives. -/
theorem base_comp (g : X ⟶ familySpan hF K) :
    coneAction.base G K ≫ familyAction.homEquiv g.boundary =
      fixedFamily hF X.proj (familySpectrum.homEquiv g.positive) := by
  refine Action.hom_ext _ _ (Eq.trans ?_ (fixedFamily_hom hF _ _).symm)
  have h := congrArg (fun f => familySpectrum.homEquiv (Action.Hom.hom f)) g.proj_comm
  refine Eq.trans ?_ ((h.symm).trans (familySpectrum.homEquiv_comp _ _))
  refine (congrArg Action.Hom.hom (familyAction.homEquiv_comp_map g.boundary _)).symm.trans ?_
  exact congrArg familySpectrum.homEquiv (congrArg (g.boundary.hom ≫ ·) (Category.comp_id _)).symm

/-- The paths that a map of spans gives. -/
def paths (g : X ⟶ familySpan hF K) : K ⟶ pathSpace (equivariantSpace X.boundary F) :=
  MonoidalClosed.curry (equivariantSpace.homEquiv (Δ[1] ⊗ K) X.boundary F
    (g.boundary ≫ familyAction.map F (coneAction.cylinder G K)))

theorem paths_ev (g : X ⟶ familySpan hF K) (j : Fin 2) : paths g ≫ pathSpace.ev _ j =
    (fixedPointsAdjunction G).homEquiv K _ ((universalAction G).map (pathSpace.incl K j) ≫
      coneAction.cylinder G K ≫ familyAction.homEquiv g.boundary) := by
  refine (pathSpace.comp_ev _ _).trans ((congrArg (pathSpace.incl K j ≫ ·)
    (MonoidalClosed.uncurry_curry _)).trans ?_)
  refine Eq.trans ?_ ((fixedPointsAdjunction G).homEquiv_naturality_left _ _).symm
  exact congrArg (fun φ => pathSpace.incl K j ≫ (fixedPointsAdjunction G).homEquiv _ _ φ)
    (familyAction.homEquiv_comp_map g.boundary _)

include hi in
/-- The start of the paths. -/
theorem start_comm (g : X ⟶ familySpan hF K) :
    equivariantSpace.homEquiv K X.bulk F g.bulk ≫ equivariantSpace.map X.incl i =
      paths g ≫ pathSpace.ev _ 0 := by
  subst hi
  refine (equivariantSpace.homEquiv_comp K X.incl g.bulk).symm.trans
    (Eq.trans ?_ (paths_ev g 0).symm)
  refine congrArg ((fixedPointsAdjunction G).homEquiv K _) ?_
  exact (congrArg familyAction.homEquiv g.incl_comm).trans
    ((familyAction.homEquiv_comp_map g.boundary _).trans (Category.assoc _ _ _))

include hi in
/-- The end of the paths. -/
theorem end_comm (g : X ⟶ familySpan hF K) :
    familySpectrum.homEquiv g.positive ≫ constantSpace hF X.positive ≫
      equivariantSpace.map X.proj i = paths g ≫ pathSpace.ev _ 1 := by
  subst hi
  refine (comp_constantSpace hF X.proj _).trans (Eq.trans ?_ (paths_ev g 1).symm)
  refine congrArg ((fixedPointsAdjunction G).homEquiv K _) ?_
  rw [← base_comp, ← Category.assoc, ← Category.assoc, (coneAction.isPushout G K).w]

/-- The family of elements of the homotopy pullback that a map of spans gives. -/
def toFamily (g : X ⟶ familySpan hF K) : K ⟶ spanSpace hF i X :=
  hoPullback.mk (equivariantSpace.homEquiv K X.bulk F g.bulk) (familySpectrum.homEquiv g.positive)
    (paths g) (start_comm hi g) (end_comm hi g)

theorem injective_toFamily : Function.Injective (toFamily hi : (X ⟶ familySpan hF K) → _) := by
  intro g g' h
  have hb : g.bulk = g'.bulk := (equivariantSpace.homEquiv K X.bulk F).injective
    ((hoPullback.mk_fst _ _ _ _ _).symm.trans ((congrArg (· ≫ hoPullback.fst _ _) h).trans
      (hoPullback.mk_fst _ _ _ _ _)))
  have hp : g.positive = g'.positive := familySpectrum.homEquiv.injective
    ((hoPullback.mk_snd _ _ _ _ _).symm.trans ((congrArg (· ≫ hoPullback.snd _ _) h).trans
      (hoPullback.mk_snd _ _ _ _ _)))
  have hc := (equivariantSpace.homEquiv (Δ[1] ⊗ K) X.boundary F).injective
    (MonoidalClosed.curry_injective ((hoPullback.mk_path _ _ _ _ _).symm.trans
      ((congrArg (· ≫ hoPullback.path _ _) h).trans (hoPullback.mk_path _ _ _ _ _))))
  refine PositivitySpan.Hom.ext hb (familyAction.homEquiv.injective
    ((coneAction.isPushout G K).hom_ext ?_ ?_)) hp
  · exact (familyAction.homEquiv_comp_map g.boundary _).symm.trans
      ((congrArg familyAction.homEquiv hc).trans (familyAction.homEquiv_comp_map g'.boundary _))
  · exact (base_comp g).trans ((congrArg (fun f => fixedFamily hF X.proj
      (familySpectrum.homEquiv f)) hp).trans (base_comp g').symm)

theorem surjective_toFamily : Function.Surjective (toFamily hi : (X ⟶ familySpan hF K) → _) := by
  subst hi
  intro φ
  let a := φ ≫ hoPullback.fst _ _
  let b := φ ≫ hoPullback.snd _ _
  let p := φ ≫ hoPullback.path _ _
  have h₀ : a ≫ equivariantSpace.map X.incl (𝟙 F) = p ≫ pathSpace.ev _ 0 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₀ _ _)).trans
      (Category.assoc _ _ _).symm)
  have h₁ : b ≫ constantSpace hF X.positive ≫ equivariantSpace.map X.proj (𝟙 F) =
      p ≫ pathSpace.ev _ 1 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₁ _ _)).trans
      (Category.assoc _ _ _).symm)
  let q := ((fixedPointsAdjunction G).homEquiv _ (conjugationAction X.boundary F)).symm
    (MonoidalClosed.uncurry p)
  have hq : ∀ j, (fixedPointsAdjunction G).homEquiv K (conjugationAction X.boundary F)
      ((universalAction G).map (pathSpace.incl K j) ≫ q) = p ≫ pathSpace.ev _ j := fun j => by
    rw [(fixedPointsAdjunction G).homEquiv_naturality_left, Equiv.apply_symm_apply,
      pathSpace.comp_ev]
    rfl
  let c : coneAction G K ⟶ conjugationAction X.boundary F :=
    (coneAction.isPushout G K).desc q (fixedFamily hF X.proj b)
      (((fixedPointsAdjunction G).homEquiv K _).injective ((hq 1).trans
        (h₁.symm.trans (comp_constantSpace hF X.proj b))))
  have hcq : coneAction.cylinder G K ≫ c = q := (coneAction.isPushout G K).inl_desc _ _ _
  have hcb : coneAction.base G K ≫ c = fixedFamily hF X.proj b :=
    (coneAction.isPushout G K).inr_desc _ _ _
  have hc : familyAction.homEquiv (familyAction.homEquiv.symm c) = c :=
    familyAction.homEquiv.apply_symm_apply c
  let g : X ⟶ familySpan hF K :=
    { bulk := (equivariantSpace.homEquiv K X.bulk F).symm a
      boundary := familyAction.homEquiv.symm c
      positive := familySpectrum.homEquiv.symm b
      incl_comm := (equivariantSpace.homEquiv K X.boundary F).injective (by
        refine (equivariantSpace.homEquiv_comp K X.incl _).trans
          ((congrArg (· ≫ equivariantSpace.map X.incl (𝟙 F))
            ((equivariantSpace.homEquiv K X.bulk F).apply_symm_apply a)).trans
              (h₀.trans ((hq 0).symm.trans ?_)))
        refine congrArg ((fixedPointsAdjunction G).homEquiv K _) (Eq.symm
          ((familyAction.homEquiv_comp_map _ _).trans ((Category.assoc _ _ _).trans ?_)))
        exact congrArg ((universalAction G).map (pathSpace.incl K 0) ≫ ·)
          ((congrArg (coneAction.cylinder G K ≫ ·) hc).trans hcq))
      proj_comm := Action.hom_ext _ _ (familySpectrum.homEquiv.injective (by
        refine (familySpectrum.homEquiv_comp X.proj.hom _).trans
          ((congrArg (· ≫ coherentMapsSpace.restriction X.proj.hom F.V)
            (familySpectrum.homEquiv.apply_symm_apply b)).trans
              ((fixedFamily_hom hF X.proj b).symm.trans (Eq.symm ?_)))
        refine (congrArg familySpectrum.homEquiv (congrArg ((familyAction.homEquiv.symm c).hom ≫ ·)
          (Category.comp_id (familyAction.map F (coneAction.base G K)).hom))).trans ?_
        exact congrArg Action.Hom.hom ((familyAction.homEquiv_comp_map _ _).trans
          ((congrArg (coneAction.base G K ≫ ·) hc).trans hcb)))) }
  refine ⟨g, hoPullback.hom_ext ?_ ?_ ?_⟩
  · exact (hoPullback.mk_fst _ _ _ _ _).trans
      ((equivariantSpace.homEquiv K X.bulk F).apply_symm_apply a)
  · exact (hoPullback.mk_snd _ _ _ _ _).trans (familySpectrum.homEquiv.apply_symm_apply b)
  · refine (hoPullback.mk_path _ _ _ _ _).trans (Eq.trans ?_ (MonoidalClosed.curry_uncurry p))
    refine congrArg MonoidalClosed.curry (Eq.trans (congrArg ((fixedPointsAdjunction G).homEquiv _
      (conjugationAction X.boundary F)) ?_) (Equiv.apply_symm_apply _ _))
    exact (familyAction.homEquiv_comp_map _ _).trans
      ((congrArg (coneAction.cylinder G K ≫ ·) hc).trans hcq)

/-- **Families of elements of the homotopy pullback** are maps of spans. -/
def homEquiv : (X ⟶ familySpan hF K) ≃ (K ⟶ spanSpace hF i X) :=
  Equiv.ofBijective (toFamily hi) ⟨injective_toFamily hi, surjective_toFamily hi⟩

/-- The bulk part of a family. -/
theorem homEquiv_fst (g : X ⟶ familySpan hF K) :
    homEquiv hi g ≫ hoPullback.fst _ _ = equivariantSpace.homEquiv K X.bulk F g.bulk :=
  hoPullback.mk_fst _ _ _ (start_comm hi g) (end_comm hi g)

/-- The positive part of a family. -/
theorem homEquiv_snd (g : X ⟶ familySpan hF K) :
    homEquiv hi g ≫ hoPullback.snd _ _ = familySpectrum.homEquiv g.positive :=
  hoPullback.mk_snd _ _ _ (start_comm hi g) (end_comm hi g)

/-- The paths of a family. -/
theorem homEquiv_path (g : X ⟶ familySpan hF K) :
    homEquiv hi g ≫ hoPullback.path _ _ = paths g :=
  hoPullback.mk_path _ _ _ (start_comm hi g) (end_comm hi g)

/-- The bijection is natural in the span. -/
theorem homEquiv_comp (f : X ⟶ X') (g : X' ⟶ familySpan hF K) :
    homEquiv hi (f ≫ g) = homEquiv hi g ≫ spanSpace.map hF hi f := by
  subst hi
  refine hoPullback.hom_ext ((homEquiv_fst rfl _).trans ?_) ((homEquiv_snd rfl _).trans ?_)
    ((homEquiv_path rfl _).trans ?_)
  · refine (equivariantSpace.homEquiv_comp K f.bulk g.bulk).trans ?_
    rw [← homEquiv_fst rfl g]
    exact (Category.assoc _ _ _).trans ((congrArg (homEquiv rfl g ≫ ·)
      (hoPullback.map_fst _ _ _ _ _).symm).trans (Category.assoc _ _ _).symm)
  · refine (familySpectrum.homEquiv_comp f.positive g.positive).trans ?_
    rw [← homEquiv_snd rfl g]
    exact (Category.assoc _ _ _).trans ((congrArg (homEquiv rfl g ≫ ·)
      (hoPullback.map_snd _ _ _ _ _).symm).trans (Category.assoc _ _ _).symm)
  · refine Eq.trans (b := paths g ≫ (ihom Δ[1]).map (equivariantSpace.map f.boundary (𝟙 F))) ?_ ?_
    · refine Eq.trans ?_ (MonoidalClosed.curry_natural_right _ _)
      exact congrArg MonoidalClosed.curry ((congrArg (equivariantSpace.homEquiv _ _ F)
        (Category.assoc f.boundary g.boundary _)).trans (equivariantSpace.homEquiv_comp _ _ _))
    · rw [← homEquiv_path rfl g]
      exact (Category.assoc _ _ _).trans ((congrArg (homEquiv rfl g ≫ ·)
        (hoPullback.map_path _ _ _ _ _).symm).trans (Category.assoc _ _ _).symm)

end familySpan

/-- The constant span on a spectrum with the trivial action. -/
def identitySpan : PositivitySpan (trivialAction G) where
  bulk := F
  boundary := F
  positive := F.V
  incl := 𝟙 F
  proj :=
    { hom := 𝟙 F.V
      comm := fun g => congrArg (· ≫ 𝟙 F.V) (hF g) }

/-- The constant families, as a map of spans. -/
def unitSpan (K : SSet.{0}) : identitySpan hF ⟶ familySpan hF K where
  bulk := familyAction.unit _ F
  boundary := familyAction.unit _ F
  positive := familySpectrum.unit K F.V
  incl_comm := (Category.id_comp _).trans (familyAction.unit_map _).symm
  proj_comm := Action.hom_ext _ _ ((Category.id_comp _).trans (Eq.symm
    ((congrArg ((familyAction.unit (coneAction G K) F).hom ≫ ·) (Category.comp_id _)).trans
      (congrArg Action.Hom.hom (familyAction.unit_map (coneAction.base G K))))))

/-- The identity, as a vertex of the homotopy pullback. -/
def identityElement : (spanSpace hF i (identitySpan hF)) _⦋0⦌ :=
  SSet.yonedaEquiv (familySpan.homEquiv hi (unitSpan hF Δ[0]))

theorem homEquiv_unitSpan_fst (K : SSet.{0}) :
    familySpan.homEquiv hi (unitSpan hF K) ≫ hoPullback.fst _ _ =
      SSet.const (identityVertex F) :=
  (familySpan.homEquiv_fst hi _).trans (homEquiv_unit K)

theorem homEquiv_unitSpan_snd (K : SSet.{0}) :
    familySpan.homEquiv hi (unitSpan hF K) ≫ hoPullback.snd _ _ =
      SSet.const (coherentMapsSpace.ofHom (𝟙 F.V)) :=
  (familySpan.homEquiv_snd hi _).trans familySpectrum.homEquiv_unit

theorem homEquiv_unitSpan_path (K : SSet.{0}) :
    familySpan.homEquiv hi (unitSpan hF K) ≫ hoPullback.path _ _ =
      MonoidalClosed.curry (SSet.const (identityVertex F)) :=
  (familySpan.homEquiv_path hi _).trans (congrArg MonoidalClosed.curry
    ((congrArg (equivariantSpace.homEquiv (Δ[1] ⊗ K) F F) (familyAction.unit_map _)).trans
      (homEquiv_unit _)))

/-- The bulk part of the identity. -/
theorem fst_identityElement :
    (hoPullback.fst _ _).app _ (identityElement hF hi) = identityVertex F :=
  (congrArg SSet.yonedaEquiv (homEquiv_unitSpan_fst hF hi Δ[0])).trans (SSet.yonedaEquiv_const _)

/-- The positive part of the identity. -/
theorem snd_identityElement :
    (hoPullback.snd _ _).app _ (identityElement hF hi) = coherentMapsSpace.ofHom (𝟙 F.V) :=
  (congrArg SSet.yonedaEquiv (homEquiv_unitSpan_snd hF hi Δ[0])).trans (SSet.yonedaEquiv_const _)

/-- Two maps into a homotopy pullback agree when one is the composite of the other with a map and
the components are. -/
theorem eq_comp_of_components {A B C L K : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} {k : K ⟶ L}
    {φ : K ⟶ hoPullback f g} {ψ : L ⟶ hoPullback f g} {a : K ⟶ A} {a' : L ⟶ A} {b : K ⟶ B}
    {b' : L ⟶ B} {p : K ⟶ pathSpace C} {p' : L ⟶ pathSpace C} (ha : φ ≫ hoPullback.fst f g = a)
    (ha' : ψ ≫ hoPullback.fst f g = a') (hb : φ ≫ hoPullback.snd f g = b)
    (hb' : ψ ≫ hoPullback.snd f g = b') (hp : φ ≫ hoPullback.path f g = p)
    (hp' : ψ ≫ hoPullback.path f g = p') (h₁ : a = k ≫ a') (h₂ : b = k ≫ b') (h₃ : p = k ≫ p') :
    φ = k ≫ ψ :=
  hoPullback.hom_ext (by rw [ha, h₁, Category.assoc, ha']) (by rw [hb, h₂, Category.assoc, hb'])
    (by rw [hp, h₃, Category.assoc, hp'])

/-- The constant families give the identity. -/
theorem homEquiv_unitSpan (K : SSet.{0}) :
    familySpan.homEquiv hi (unitSpan hF K) = SSet.const (identityElement hF hi) := by
  let k : K ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have h : familySpan.homEquiv hi (unitSpan hF K) =
      k ≫ familySpan.homEquiv hi (unitSpan hF Δ[0]) :=
    eq_comp_of_components (homEquiv_unitSpan_fst hF hi K) (homEquiv_unitSpan_fst hF hi Δ[0])
      (homEquiv_unitSpan_snd hF hi K) (homEquiv_unitSpan_snd hF hi Δ[0])
      (homEquiv_unitSpan_path hF hi K) (homEquiv_unitSpan_path hF hi Δ[0])
      (SSet.comp_const _ _).symm (SSet.comp_const _ _).symm
      ((congrArg MonoidalClosed.curry (SSet.comp_const _ _).symm).trans
        (MonoidalClosed.curry_natural_left _ _))
  rw [h, ← SSet.yonedaEquiv.symm_apply_apply (familySpan.homEquiv hi (unitSpan hF Δ[0])),
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rfl

end CobordismProgram
