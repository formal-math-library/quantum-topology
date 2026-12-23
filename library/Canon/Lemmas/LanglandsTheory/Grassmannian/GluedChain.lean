import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OfCocycle
import Canon.Lemmas.LanglandsTheory.CartanPosition.Disc
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Trivial bundles glued off one point of the curve

At a point of the curve with values in a field the disc is that of power series in a variable `ϖ`.
For a family `c` of points of the group at units, natural in the algebra, trivial bundles at all
nodes glued off the point by left translation with `c(ϖ)` for every step made form a chain; its
relative determinants of runs are free over a field.

## Main results

* `LanglandsTheory.Grassmannian.glueChain`: the chain.
* `LanglandsTheory.Grassmannian.nonempty_runDet_equiv`: its relative determinants are free.
* `LanglandsTheory.Grassmannian.testHom_comp_liftPoint`: the values at units through a map to the
  Laurent polynomials are natural.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open scoped MonObj TensorProduct LaurentPolynomial PowerSeries LaurentSeries

namespace LanglandsTheory.Grassmannian

section Translation

variable {k : Type u} [CommRing k] {G Y Y' Y'' : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- Left translation by a point of the group, as a map of trivial bundles. -/
def translateMap (f : Y' ⟶ Y) (c : Y' ⟶ G) :
    SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y) where
  hom := lift (fst Y' G ≫ f) ((fst Y' G ≫ c) * snd Y' G)
  isPullback := isPullback_leftTranslate f c
  act_hom := by
    change lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫
        lift (fst Y' G ≫ f) ((fst Y' G ≫ c) * snd Y' G) =
      lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ f) ((fst Y' G ≫ c) * snd Y' G))
          (snd (Y' ⊗ G) G) ≫
        lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc]

/-- Translation by the unit over an identity is the identity. -/
theorem translateMap_one {f : Y ⟶ Y} (hf : f = 𝟙 Y) {c : Y ⟶ G} (hc : c = 1) :
    (translateMap f c).hom = 𝟙 _ := by
  subst hf hc
  change lift (fst Y G ≫ 𝟙 Y) ((fst Y G ≫ 1) * snd Y G) = 𝟙 _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]

/-- Translations compose to the translation by the product. -/
theorem translateMap_comp {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} {h : Y'' ⟶ Y} (e : g ≫ f = h)
    {c : Y' ⟶ G} {c' c'' : Y'' ⟶ G} (hc : (g ≫ c) * c' = c'') :
    (translateMap g c').hom ≫ (translateMap f c).hom = (translateMap h c'').hom := by
  subst e hc
  change lift (fst Y'' G ≫ g) ((fst Y'' G ≫ c') * snd Y'' G) ≫
      lift (fst Y' G ≫ f) ((fst Y' G ≫ c) * snd Y' G) =
    lift (fst Y'' G ≫ g ≫ f) ((fst Y'' G ≫ ((g ≫ c) * c')) * snd Y'' G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc]

/-- A section translated to the unit section. -/
theorem lift_comp_translateMap (f : Y' ⟶ Y) {c d : Y' ⟶ G} (h : c * d = 1) :
    lift (𝟙 Y') d ≫ (translateMap f c).hom = f ≫ lift (𝟙 Y) 1 := by
  change lift (𝟙 Y') d ≫ lift (fst Y' G ≫ f) ((fst Y' G ≫ c) * snd Y' G) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, h]

/-- A section of a trivial bundle moved by a point. -/
theorem lift_act (d a : Y ⟶ G) :
    lift (lift (𝟙 Y) d) a ≫ (SchemeTorsor.trivial G Y).act = lift (𝟙 Y) (d * a) := by
  change lift (lift (𝟙 Y) d) a ≫
    lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Composition with a map keeps integral powers. -/
theorem comp_zpow (g : Y'' ⟶ Y') (c : Y' ⟶ G) (z : ℤ) : g ≫ c ^ z = (g ≫ c) ^ z :=
  map_zpow ({ toFun := fun c => g ≫ c
              map_one' := MonObj.comp_one g
              map_mul' := fun _ _ => MonObj.comp_mul g _ _ } : (Y' ⟶ G) →* (Y'' ⟶ G)) c z

end Translation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]

omit [IsAlgClosed k] in
/-- The values at units through a map to the Laurent polynomials are natural in the algebra. -/
theorem testHom_comp_liftPoint (τ : H →ₐ[k] k[T;T⁻¹]) {R R' : CommAlgCat.{u} k} (φ : R ⟶ R')
    (v : (R : Type u)ˣ) :
    testHom φ ≫ (testHom (CommAlgCat.ofHom ((AddMonoidAlgebra.lift k R ℤ
        ((Units.coeHom R).comp (zpowersHom (R : Type u)ˣ v))).comp τ) : CommAlgCat.of k H ⟶ R) :
          testScheme R ⟶ hopfGroup k H) =
      testHom (CommAlgCat.ofHom ((AddMonoidAlgebra.lift k R' ℤ
        ((Units.coeHom R').comp (zpowersHom (R' : Type u)ˣ
          (Units.map (φ.hom : (R : Type u) →* R') v)))).comp τ) : CommAlgCat.of k H ⟶ R') := by
  refine (PuncturedDiscData.testHom_comp _ φ).symm.trans ?_
  refine congrArg testHom (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  have key : φ.hom.comp (AddMonoidAlgebra.lift k R ℤ
      ((Units.coeHom R).comp (zpowersHom (R : Type u)ˣ v))) =
      AddMonoidAlgebra.lift k R' ℤ ((Units.coeHom R').comp
        (zpowersHom (R' : Type u)ˣ (Units.map (φ.hom : (R : Type u) →* R') v))) := by
    refine AddMonoidAlgebra.algHom_ext (fun z => ?_) ?_
    · change φ.hom (AddMonoidAlgebra.lift k R ℤ _ (AddMonoidAlgebra.single z 1)) =
        AddMonoidAlgebra.lift k R' ℤ _ (AddMonoidAlgebra.single z 1)
      rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, map_smul]
      refine congrArg _ ?_
      exact congrArg Units.val (map_zpow (Units.map (φ.hom : (R : Type u) →* R')) v z)
    · ext
  exact AlgHom.congr_fun key (τ x)

variable (c : ∀ {R : CommAlgCat.{u} k}, (R : Type u)ˣ → (testScheme R ⟶ hopfGroup k H))
  (hc : ∀ {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (v : (R : Type u)ˣ),
    testHom φ ≫ c v = c (Units.map (φ.hom : (R : Type u) →* R') v))

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Chain

variable (R : Type u) [Field R] [Algebra k R] (x : testScheme (CommAlgCat.of k R) ⟶ X)

/-- The operation of the Grassmannian of one point. -/
abbrev oneStep : FactorisationOperation.{u + 1} :=
  identity (FactorisationColour.whole 0 true)

/-- The tuple of the one point. -/
abbrev tupleOf : Label oneStep.{u} → (testScheme (CommAlgCat.of k R) ⟶ X) :=
  fun _ => x

/-- The disc around the point. -/
abbrev pointDisc : PuncturedDiscData X where
  algebra := CommAlgCat.of k R
  points := ChainNode.pointsAt (tupleOf R x) Set.univ
  punctured := ChainNode.pointsAt (tupleOf R x) ∅
  punctured_subset q hq := by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi.elim

/-- The disc punctured at the point. -/
abbrev offDisc : PuncturedDiscData X where
  algebra := CommAlgCat.of k R
  points := ChainNode.pointsAt (tupleOf R x) Set.univ
  punctured := ChainNode.pointsAt (tupleOf R x) Set.univ
  punctured_subset := subset_rfl

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The tuple has one point. -/
theorem subsingleton_points : Subsingleton {p // p ∈ (offDisc R x).points} :=
  ⟨fun p q => Subtype.ext (((ChainNode.mem_pointsAt _).1 p.2).choose_spec.2.symm.trans
    ((ChainNode.mem_pointsAt _).1 q.2).choose_spec.2)⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A node whose labels are punctured restricts from the punctured disc. -/
theorem exists_fromOff {n : ChainNode oneStep.{u}} (hn : n.support ⊆ n.punctured) :
    ∃ f : offDisc R x ⟶ n.disc (tupleOf R x), f.map = 𝟙 _ := by
  have he : ∀ q : testScheme (CommAlgCat.of k R) ⟶ X, testHom (𝟙 _) ≫ q = q := fun q =>
    (congrArg (· ≫ q) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)
  refine ⟨⟨𝟙 _, fun q hq => ⟨q, ?_, he q⟩, fun p hp => ?_⟩, rfl⟩
  · obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact (ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩
  · obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    rw [he]
    by_cases h : n.support.Nonempty
    · obtain ⟨j, hj⟩ := h
      exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨j, hn hj, rfl⟩)
    · refine Or.inr fun t q => ?_
      obtain ⟨j, hj, -⟩ := (ChainNode.mem_pointsAt _).1 q.2
      exact absurd ⟨j, hj⟩ h

omit [IsAlgClosed k] in
/-- Restrictions with the same map of algebras take one function to one function. -/
theorem functionsMap_congr {D D' : PuncturedDiscData X} {f g : D ⟶ D'} (e : f.map = g.map) :
    PuncturedDiscData.functionsFunctor.map f = PuncturedDiscData.functionsFunctor.map g := by
  rw [show f = g from PuncturedDiscData.Hom.ext e]

/-- A generator of the ideal of the point that is invertible on the punctured disc. -/
theorem exists_generator :
    ∃ (ϖ : discRing (pointDisc R x).tuple)
      (w : (PuncturedDiscData.functionsFunctor.obj (offDisc R x) : Type u)ˣ),
      (∀ i, pointDiscIdeal (offDisc R x).tuple i = Ideal.span {ϖ}) ∧
      w.val = (toPuncturedAt (offDisc R x).tuple (offDisc R x).puncturedLabels).hom ϖ := by
  have := subsingleton_points R x
  let i : {p // p ∈ (offDisc R x).points} := ⟨x, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩⟩
  obtain ⟨ϖ, e, h, he⟩ := LanglandsTheory.exists_algEquiv_powerSeries_discRing
    (R := R) (offDisc R x).tuple i
  have hi : i ∈ (offDisc R x).puncturedLabels := i.2
  obtain ⟨e', he'⟩ := LanglandsTheory.exists_ringEquiv_laurentSeries
    (R := R) (offDisc R x).tuple i hi e h he
  have hX : IsUnit (algebraMap R⟦X⟧ R⸨X⸩ (e ϖ)) := by
    rw [he, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R⟦X⟧ R⸨X⸩)).2 PowerSeries.X_ne_zero
  have hu : IsUnit ((toPuncturedAt (offDisc R x).tuple (offDisc R x).puncturedLabels).hom ϖ) :=
    (isUnit_map_iff e' _).1 ((he' ϖ).symm ▸ hX)
  exact ⟨ϖ, hu.unit, fun j => Subsingleton.elim i j ▸ h, rfl⟩

omit [IsAlgClosed k] in
/-- A function on the disc, seen on a less punctured one. -/
theorem functionsMap_toPuncturedAt {D D' : PuncturedDiscData X} (f : D ⟶ D')
    (r : discRing D.tuple) :
    (PuncturedDiscData.functionsFunctor.map f).hom
        ((toPuncturedAt D.tuple D.puncturedLabels).hom r) =
      (toPuncturedAt D'.tuple D'.puncturedLabels).hom
        ((PuncturedDiscData.isSubtuple f).discMap.hom r) :=
  congrArg (fun φ => φ.hom r)
    (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
      (PuncturedDiscData.puncturedAt_le f))

omit [IsAlgClosed k] in
/-- Successive restrictions of a function. -/
theorem map_map_eq {D D' D'' : PuncturedDiscData X} (f : D ⟶ D') (g : D' ⟶ D'') (h : D ⟶ D'')
    (e : h.map = f.map ≫ g.map) (a : PuncturedDiscData.functionsFunctor.obj D) :
    (PuncturedDiscData.functionsFunctor.map h).hom a =
      (PuncturedDiscData.functionsFunctor.map g).hom
        ((PuncturedDiscData.functionsFunctor.map f).hom a) := by
  rw [show h = f ≫ g from PuncturedDiscData.Hom.ext e, Functor.map_comp]
  rfl

omit [IsAlgClosed k] in
/-- Puncturing more of the same points keeps a function on the disc. -/
theorem map_toPuncturedAt_eq {R : CommAlgCat.{u} k} {S P P' : Finset (testScheme R ⟶ X)}
    {hP : P ⊆ S} {hP' : P' ⊆ S}
    (f : (⟨R, S, P, hP⟩ : PuncturedDiscData X) ⟶ ⟨R, S, P', hP'⟩) (hf : f.map = 𝟙 R)
    (r : discRing (⟨R, S, P, hP⟩ : PuncturedDiscData X).tuple) :
    (PuncturedDiscData.functionsFunctor.map f).hom
      ((toPuncturedAt (⟨R, S, P, hP⟩ : PuncturedDiscData X).tuple _).hom r) =
        (toPuncturedAt (⟨R, S, P', hP'⟩ : PuncturedDiscData X).tuple _).hom r := by
  refine (functionsMap_toPuncturedAt f r).trans ?_
  refine congrArg (toPuncturedAt (⟨R, S, P', hP'⟩ : PuncturedDiscData X).tuple _).hom ?_
  exact congrArg (fun φ => φ.hom r) ((PuncturedDiscData.isSubtuple f).discMap_id
    (by rw [hf]; exact PuncturedDiscData.testHom_id _))

section Glue

variable (ϖ : discRing (pointDisc R x).tuple)

/-- The restriction from the disc around the point to that of a node. -/
def fromPoint (n : ChainNode oneStep.{u}) : pointDisc R x ⟶ n.disc (tupleOf R x) :=
  ChainNode.discHom (x := tupleOf R x) (fun _ _ h => absurd trivial h)
    (show n.around Set.univ ≤ n from
      ⟨Set.subset_univ _, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩)

/-- The restriction from the disc to the disc punctured at the point. -/
def toOff : pointDisc R x ⟶ offDisc R x where
  map := 𝟙 _
  exists_eq q hq := ⟨q, hq,
    (congrArg (· ≫ q) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)⟩
  mem_punctured p hp := by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact hi.elim

/-- The image of a function on the disc at a node. -/
abbrev valueAt (n : ChainNode oneStep.{u}) :
    (PuncturedDiscData.functionsFunctor.obj (n.disc (tupleOf R x)) : Type u) :=
  (PuncturedDiscData.functionsFunctor.map (fromPoint R x n)).hom
    ((toPuncturedAt (pointDisc R x).tuple (pointDisc R x).puncturedLabels).hom ϖ)

open scoped Classical in
/-- The image where it is invertible, and one elsewhere. -/
def unitAt (n : ChainNode oneStep.{u}) :
    (PuncturedDiscData.functionsFunctor.obj (n.disc (tupleOf R x)) : Type u)ˣ :=
  if h : IsUnit (valueAt R x ϖ n) then h.unit else 1

omit [IsAlgClosed k] in
/-- Where the image is invertible it is the value of the unit. -/
theorem unitAt_val {n : ChainNode oneStep.{u}} (h : IsUnit (valueAt R x ϖ n)) :
    (unitAt R x ϖ n).val = valueAt R x ϖ n := by
  rw [unitAt, dif_pos h]
  rfl

variable {n n' : ChainNode oneStep.{u}} (h : n ≤ n')

/-- The restriction of the discs of nodes. -/
abbrev nodeHom : n.disc (tupleOf R x) ⟶ n'.disc (tupleOf R x) :=
  ChainNode.discHom (x := tupleOf R x) (fun _ _ h => absurd trivial h) h

omit [IsAlgClosed k] in
/-- The images restrict to each other. -/
theorem map_valueAt :
    (PuncturedDiscData.functionsFunctor.map (nodeHom R x h)).hom (valueAt R x ϖ n) =
      valueAt R x ϖ n' := by
  have e : fromPoint R x n ≫ nodeHom R x h = fromPoint R x n' :=
    PuncturedDiscData.Hom.ext (Category.id_comp _)
  have := congrArg (fun f => (PuncturedDiscData.functionsFunctor.map f).hom
    ((toPuncturedAt (pointDisc R x).tuple (pointDisc R x).puncturedLabels).hom ϖ)) e
  rw [Functor.map_comp] at this
  exact this

omit [IsAlgClosed k] in
/-- Invertible images restrict to each other as units. -/
theorem map_unitAt (hu : IsUnit (valueAt R x ϖ n)) :
    Units.map ((PuncturedDiscData.functionsFunctor.map (nodeHom R x h)).hom :
      _ →* (PuncturedDiscData.functionsFunctor.obj (n'.disc (tupleOf R x)) : Type u))
        (unitAt R x ϖ n) = unitAt R x ϖ n' := by
  have hu' : IsUnit (valueAt R x ϖ n') := map_valueAt R x ϖ h ▸ hu.map _
  refine Units.ext ?_
  rw [unitAt_val R x ϖ hu']
  refine Eq.trans ?_ (map_valueAt R x ϖ h)
  exact congrArg (PuncturedDiscData.functionsFunctor.map (nodeHom R x h)).hom
    (unitAt_val R x ϖ hu)

open scoped Classical in
/-- The number of steps made at a node. -/
def stepsAt (n : ChainNode oneStep.{u}) : ℤ :=
  if (0 : Fin 1) ∈ n.inputs then 1 else 0

/-- The value of the family at a node. -/
abbrev valuePointAt (n : ChainNode oneStep.{u}) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc (tupleOf R x))) ⟶ hopfGroup k H :=
  c (unitAt R x ϖ n)

include h in
omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Between nodes with different steps the smaller disc is punctured at all its labels. -/
theorem support_subset_punctured (hne : stepsAt n' - stepsAt n ≠ 0) :
    n'.support ⊆ n'.punctured := by
  intro j hj
  refine h.2.2 (0 : Fin 1) (fun e => hne ?_) j
    ⟨rfl, (0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩
    ⟨j, hj, trivial⟩
  classical
  rw [stepsAt, stepsAt]
  split_ifs with h₁ h₂ h₂
  exacts [sub_self _, absurd (e.2 h₁) h₂, absurd (e.1 h₂) h₁, sub_self _]

variable (hϖ : ∃ w : (PuncturedDiscData.functionsFunctor.obj (offDisc R x) : Type u)ˣ,
  w.val = (toPuncturedAt (offDisc R x).tuple (offDisc R x).puncturedLabels).hom ϖ)

include hϖ in
omit [IsAlgClosed k] in
/-- The image is invertible on discs punctured at all their labels. -/
theorem isUnit_valueAt (hn : n.support ⊆ n.punctured) : IsUnit (valueAt R x ϖ n) := by
  obtain ⟨w, hw⟩ := hϖ
  obtain ⟨g, hg⟩ := exists_fromOff R x hn
  have e : valueAt R x ϖ n = (PuncturedDiscData.functionsFunctor.map g).hom w.val := by
    rw [hw, ← map_toPuncturedAt_eq (toOff R x) rfl ϖ]
    exact map_map_eq (toOff R x) g (fromPoint R x n) ((Category.id_comp g.map).trans hg).symm _
  exact e ▸ w.isUnit.map _

include h hc hϖ in
omit [IsAlgClosed k] in
/-- The translations along two restrictions multiply to that along their composite. -/
theorem comp_valuePointAt_zpow {n'' : ChainNode oneStep.{u}} (h' : n' ≤ n'') :
    (functionsTestHom X (nodeHom R x h') ≫
        valuePointAt c R x ϖ n' ^ (stepsAt n' - stepsAt n)) *
      valuePointAt c R x ϖ n'' ^ (stepsAt n'' - stepsAt n') =
        valuePointAt c R x ϖ n'' ^ (stepsAt n'' - stepsAt n) := by
  rw [comp_zpow]
  rcases eq_or_ne (stepsAt n' - stepsAt n) 0 with e | e
  · rw [e, zpow_zero, one_mul, show stepsAt n'' - stepsAt n' = stepsAt n'' - stepsAt n by omega]
  · rw [valuePointAt, hc,
      map_unitAt R x ϖ h' (isUnit_valueAt R x ϖ hϖ (support_subset_punctured h e)), ← zpow_add]
    exact congrArg _ (by omega)

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- The restriction of trivial bundles along nodes, moved by the cocharacter. -/
def glueMap {n n' : ChainNode oneStep.{u}} (h : n ≤ n') :
    SchemeTorsor.MapOver (functionsTestHom X (nodeHom R x h))
      (SchemeTorsor.trivial (hopfGroup k H) _) (SchemeTorsor.trivial (hopfGroup k H) _) :=
  translateMap (functionsTestHom X (nodeHom R x h))
    (valuePointAt c R x ϖ n' ^ (stepsAt n' - stepsAt n))

include hc hϖ in
omit [IsAlgClosed k] in
/-- Successive restrictions compose. -/
theorem glueMap_comp {n n' n'' : ChainNode oneStep.{u}} (h : n ≤ n') (h' : n' ≤ n'') :
    (glueMap c R x ϖ h').hom ≫ (glueMap c R x ϖ h).hom =
      (glueMap c R x ϖ (h.trans h')).hom := by
  have hj : functionsTestHom X (nodeHom R x h') ≫ functionsTestHom X (nodeHom R x h) =
      functionsTestHom X (nodeHom R x (h.trans h')) :=
    ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)
  have hm := translateMap_comp hj (comp_valuePointAt_zpow c hc R x ϖ h hϖ h')
  unfold glueMap
  with_reducible exact hm

omit [IsAlgClosed k] in
/-- Restriction to the same node is the identity. -/
theorem glueMap_refl (n : ChainNode oneStep.{u}) :
    (glueMap c R x ϖ (le_refl n)).hom = 𝟙 _ :=
  translateMap_one
    (((congrArg testHom (functionsMap_congr (g := 𝟙 _) rfl)).trans
      (congrArg testHom (PuncturedDiscData.functionsFunctor.map_id _))).trans
        (PuncturedDiscData.testHom_id _))
    (by rw [sub_self, zpow_zero])

/-- Trivial bundles glued off the point by the family. -/
abbrev glueChain : ChainPoint.{u, u + 1} X (hopfGroup k H) where
  operation := oneStep
  algebra := CommAlgCat.of k R
  points := tupleOf R x
  disjoint _ _ h := absurd trivial h
  torsor n := SchemeTorsor.trivial (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc (tupleOf R x))))
  restrict h := glueMap c R x ϖ h
  restrict_refl n := glueMap_refl c R x ϖ n
  restrict_trans {n n' n''} h h' := by
    with_reducible exact glueMap_comp c hc R x ϖ hϖ (n := n) (n' := n') (n'' := n'') h h'

end Glue

end Chain

/-- An invertible module over a local ring is the ring. -/
theorem nonempty_linearEquiv_self (K : Type u) [CommRing K] [IsLocalRing K] (M : Type u)
    [AddCommGroup M] [Module K M] [Module.Invertible K M] : Nonempty (M ≃ₗ[K] K) :=
  Module.Invertible.free_iff_linearEquiv.1 Module.free_of_flat_of_isLocalRing

section GluedPoint

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)
  (x : testScheme (CommAlgCat.of k k) ⟶ X) (ϖ : discRing (pointDisc k x).tuple)
  (hϖ : ∃ w : (PuncturedDiscData.functionsFunctor.obj (offDisc k x) : Type u)ˣ,
    w.val = (toPuncturedAt (offDisc k x).tuple (offDisc k x).puncturedLabels).hom ϖ)

include hH in
/-- The relative determinants of runs of the glued chain are free. -/
theorem nonempty_runDet_equiv (D : RootSet (glueChain c hc k x ϖ hϖ).operation) :
    Nonempty ((glueChain c hc k x ϖ hϖ).RunDet D ≃ₗ[(glueChain c hc k x ϖ hϖ).algebra]
      (glueChain c hc k x ϖ hϖ).algebra) :=
  haveI := LanglandsSpectral.invertible_runDet_chainPoint hH (glueChain c hc k x ϖ hϖ) D
  haveI : IsLocalRing (glueChain c hc k x ϖ hϖ).algebra := inferInstanceAs (IsLocalRing k)
  nonempty_linearEquiv_self _ _

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The operation of one point has no split run. -/
theorem not_isSplit_oneStep {D₁ D₂ D₃ : RootSet oneStep.{u}} : ¬ RootSet.IsSplit D₁ D₂ D₃ :=
    fun h => by
  obtain ⟨a, ha⟩ := D₁.nonempty
  obtain ⟨b, hb⟩ := D₂.nonempty
  obtain rfl : a = b := Subsingleton.elim (α := Fin 1) _ _
  exact Set.disjoint_left.1 h.disjoint ha hb

end GluedPoint

end LanglandsTheory.Grassmannian

end
