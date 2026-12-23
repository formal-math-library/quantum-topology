/-
Continuous maps and maps of singular complexes.
-/
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.ProductRealization
import Canon.Lemmas.FurtherNotions.OverLink.ManifoldSection
import Canon.Lemmas.FurtherNotions.OverLink.Points

/-!
# The space of continuous maps as the mapping space of the singular complexes

Let `X` be a locally compact space with a map `q` to the realisation of its singular complex whose
composite with the counit is homotopic to the identity.  Then for every space `T` the map from the
singular complex of the space of continuous maps from `X` to `T` to the mapping space of the
singular complexes is a weak homotopy equivalence.

## Main definitions and results

* `FurtherNotions.OverLink.hat`: a simplex of maps as a continuous map on the realisation.
* `FurtherNotions.OverLink.isWeakEquivalence_familyMap_evaluationMap`: the theorem.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite Topology MonoidalCategory
open InfinityCat.SpacesProduct
open CobordismLurie.TopEq (Simplex simplexMap simplexMap_comp exists_realisation_prod_map
  realisation_prod_surjective)

noncomputable section

namespace FurtherNotions.OverLink

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {d e : SimplexCategoryᵒᵖ}

/-- The realisation of the singular complex of a space. -/
abbrev Hull (X : Type) [TopologicalSpace X] : TopCat.{0} :=
  SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of X))

/-- A face or degeneracy of a singular simplex. -/
theorem simplexFun_map (θ : d ⟶ e) (s : (TopCat.toSSet.obj (TopCat.of X)).obj d)
    (z : Simplex e.unop.len) :
    simplexFun ((TopCat.toSSet.obj (TopCat.of X)).map θ s) z =
      simplexFun s (simplexMap θ.unop z) :=
  rfl

/-- The maps of a simplex of maps of singular complexes are natural. -/
theorem app_map (b : (sHom (singular X) (singular T)).obj d) {c c' : SimplexCategoryᵒᵖ}
    (θ : c ⟶ c') (f : d ⟶ c) (x : (TopCat.toSSet.obj (TopCat.of X)).obj c) :
    b.app c' (f ≫ θ) ((TopCat.toSSet.obj (TopCat.of X)).map θ x) =
      (TopCat.toSSet.obj (TopCat.of T)).map θ (b.app c f x) :=
  ConcreteCategory.congr_hom (b.naturality θ f) x

/-- A simplex of maps of singular complexes is a continuous map on the realisation. -/
theorem exists_hat (b : (sHom (singular X) (singular T)).obj d) :
    ∃ h : C(Hull X × Simplex d.unop.len, T), ∀ (c : SimplexCategoryᵒᵖ)
      (x : (TopCat.toSSet.obj (TopCat.of X)).obj c) (f : d ⟶ c) (z : Simplex c.unop.len),
        h (SSet.toTopSimplexMap x z, simplexMap f.unop z) = simplexFun (b.app c f x) z :=
  exists_realisation_prod_map _ d (fun c x f => simplexFun (b.app c f x)) fun θ x f z =>
    (congrArg (fun s => simplexFun s z) (app_map b θ f x)).trans (simplexFun_map θ _ z)

/-- Continuous maps out of the product of the realisation and a simplex are determined by their
values on simplices. -/
theorem hat_ext {h h' : C(Hull X × Simplex d.unop.len, T)} (H : ∀ (c : SimplexCategoryᵒᵖ)
      (x : (TopCat.toSSet.obj (TopCat.of X)).obj c) (f : d ⟶ c) (z : Simplex c.unop.len),
        h (SSet.toTopSimplexMap x z, simplexMap f.unop z) =
          h' (SSet.toTopSimplexMap x z, simplexMap f.unop z)) : h = h' := by
  refine ContinuousMap.ext fun q => ?_
  obtain ⟨c, x, f, z, rfl⟩ := realisation_prod_surjective _ d q
  exact H c x f z

/-- The continuous map on the realisation of a simplex of maps of singular complexes. -/
def hat (b : (sHom (singular X) (singular T)).obj d) : C(Hull X × Simplex d.unop.len, T) :=
  (exists_hat b).choose

/-- The values of the continuous map of a simplex of maps. -/
theorem hat_apply (b : (sHom (singular X) (singular T)).obj d) {c : SimplexCategoryᵒᵖ}
    (x : (TopCat.toSSet.obj (TopCat.of X)).obj c) (f : d ⟶ c) (z : Simplex c.unop.len) :
    hat b (SSet.toTopSimplexMap x z, simplexMap f.unop z) = simplexFun (b.app c f x) z :=
  (exists_hat b).choose_spec c x f z

/-- The continuous map of a face or degeneracy of a simplex of maps. -/
theorem hat_map (θ : d ⟶ e) (b : (sHom (singular X) (singular T)).obj d) (y : Hull X)
    (t : Simplex e.unop.len) :
    hat ((sHom (singular X) (singular T)).map θ b) (y, t) =
      hat b (y, simplexMap θ.unop t) := by
  let h : C(Hull X × Simplex e.unop.len, T) :=
    (hat b).comp ((ContinuousMap.id _).prodMap (simplexMap θ.unop))
  have H : hat ((sHom (singular X) (singular T)).map θ b) = h :=
    hat_ext fun c x f z => (hat_apply _ x f z).trans ((hat_apply b x (θ ≫ f) z).symm.trans
      (congrArg (fun t => hat b (SSet.toTopSimplexMap x z, t)) (simplexMap_comp f.unop θ.unop z)))
  exact DFunLike.congr_fun H (y, t)

/-- A simplex of maps of singular complexes as a simplex of continuous maps, along a map to the
realisation. -/
def continuousPart (q : C(X, Hull X)) :
    (sHom (singular X) (singular T) : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of C(X, T)) where
  app d := ↾fun b => (TopCat.toSSetObjEquiv (TopCat.of C(X, T)) d).symm
    (ContinuousMap.curry ((hat b).comp ⟨fun p => (q p.2, p.1), by fun_prop⟩))
  naturality d e θ := by
    ext b
    exact simplexFun_injective (ContinuousMap.ext fun t => ContinuousMap.ext fun x =>
      hat_map θ b (q x) t)

/-- A simplex of maps of singular complexes, on the singular complex of the realisation. -/
def extend (X T : Type) [TopologicalSpace X] [TopologicalSpace T] :
    (sHom (singular X) (singular T) : SSet.{0}) ⟶ sHom (singular (Hull X)) (singular T) where
  app d := ↾fun b =>
    { app c f := ↾fun τ => (TopCat.toSSetObjEquiv (TopCat.of T) c).symm
        ((hat b).comp ((simplexFun τ).prodMk (simplexMap f.unop)))
      naturality θ f := by
        ext τ
        refine simplexFun_injective (ContinuousMap.ext fun z => ?_)
        exact congrArg (fun t => hat b (simplexFun τ (simplexMap θ.unop z), t))
          (simplexMap_comp θ.unop f.unop z) }
  naturality d e θ := by
    ext b
    refine Functor.functorHom_ext fun c f => ?_
    ext τ
    refine simplexFun_injective (ContinuousMap.ext fun z => ?_)
    refine (hat_map θ b (simplexFun τ z) (simplexMap f.unop z)).trans ?_
    exact congrArg (fun t => hat b (simplexFun τ z, t)) (simplexMap_comp f.unop θ.unop z).symm

/-- The unit of the realisation on a singular complex. -/
def unitMap (X : Type) [TopologicalSpace X] : singular X ⟶ singular (Hull X) :=
  ObjectProperty.homMk (sSetTopAdj.unit.app (TopCat.toSSet.obj (TopCat.of X)))

/-- The extension to the realisation restricts to the given simplex of maps. -/
theorem extend_comp_unit :
    extend X T ≫ eHomWhiskerRight SSet (unitMap X) (singular T) = 𝟙 _ := by
  ext d b
  refine Functor.functorHom_ext fun c f => ?_
  ext x
  refine simplexFun_injective (ContinuousMap.ext fun z => ?_)
  exact hat_apply b x f z

/-- The values of continuous maps. -/
def evaluationMap (X T : Type) [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace T] :
    C(C(X, T) × X, T) :=
  ⟨fun p => p.1 p.2, ContinuousEval.continuous_eval⟩

/-- The continuous maps of the continuous part are the extension along the map to the
realisation. -/
theorem continuousPart_comp_familyMap [LocallyCompactSpace X] (q : C(X, Hull X)) :
    continuousPart (T := T) q ≫ familyMap (evaluationMap X T) =
      extend X T ≫ eHomWhiskerRight SSet (singularMap q) (singular T) := by
  ext d b
  refine Functor.functorHom_ext fun c f => ?_
  ext x
  refine simplexFun_injective (ContinuousMap.ext fun z => ?_)
  rfl

/-- Homotopic maps of Kan complexes have homotopic restrictions of mapping spaces. -/
theorem homotopy_eHomWhiskerRight {K K' : Kan.{0}} {f g : K ⟶ K'} (H : SSet.Homotopy f.hom g.hom)
    (L : Kan.{0}) :
    Nonempty (SSet.Homotopy (eHomWhiskerRight SSet f L) (eHomWhiskerRight SSet g L)) := by
  let h : (sHom K' L : SSet.{0}) ⊗ Δ[1] ⟶ sHom K L :=
    { app d := ↾fun p =>
        { app c θ := ↾fun x => p.1.app c θ (H.h.app c (x, (Δ[1] : SSet.{0}).map θ p.2))
          naturality := fun {c c'} θ a => by
            ext x
            refine Eq.trans ?_ (ConcreteCategory.congr_hom (p.1.naturality θ a)
              (H.h.app c (x, (Δ[1] : SSet.{0}).map a p.2)))
            refine congrArg (p.1.app c' (a ≫ θ)) (Eq.trans ?_ (NatTrans.naturality_apply H.h θ _))
            exact congrArg (fun y => H.h.app c' (_, y)) (Functor.map_comp_apply _ _ _ _) }
      naturality := fun d e θ => by
        ext p
        refine Functor.functorHom_ext fun c a => ?_
        ext x
        exact congrArg (fun y => p.1.app c (θ ≫ a) (H.h.app c (x, y)))
          (Functor.map_comp_apply _ _ _ _).symm }
  refine ⟨SSet.RelativeMorphism.Homotopy.mk h ?_ ?_ ?_⟩
  · ext d b
    refine Functor.functorHom_ext fun c a => ?_
    ext x
    exact congrArg (b.app c a) (congrArg (fun φ => φ.app c x) H.h₀)
  · ext d b
    refine Functor.functorHom_ext fun c a => ?_
    ext x
    exact congrArg (b.app c a) (congrArg (fun φ => φ.app c x) H.h₁)
  · ext _ ⟨⟨_, h⟩, _⟩
    exact h.elim

variable [LocallyCompactSpace X]

/-- The continuous maps of a simplex of continuous maps, along a map to the realisation, are their
composites with the map to the realisation and the counit. -/
theorem familyMap_comp_continuousPart (q : C(X, Hull X)) :
    familyMap (evaluationMap X T) ≫ continuousPart q = TopCat.toSSet.map (TopCat.ofHom
      ⟨fun g => g.comp ((sSetTopAdj.counit.app (TopCat.of X)).hom.comp q),
        ContinuousMap.continuous_precomp _⟩) := by
  ext d a
  refine simplexFun_injective (ContinuousMap.ext fun t => ContinuousMap.ext fun x => ?_)
  let a' : C(Simplex d.unop.len, C(X, T)) := simplexFun a
  let h : C(Hull X × Simplex d.unop.len, T) :=
    ⟨fun p => a' p.2 (sSetTopAdj.counit.app (TopCat.of X) p.1), by fun_prop⟩
  have H : hat (familySimplex (evaluationMap X T) a) = h := hat_ext fun c x f z =>
    (hat_apply _ x f z).trans (congrArg (a' (simplexMap f.unop z))
      (CobordismProgram.Realization.counit_toTopSimplexMap x z).symm)
  exact DFunLike.congr_fun H (q x, t)

/-- Homotopic maps have homotopic restrictions of continuous maps. -/
theorem homotopic_precomp {Y : Type} [TopologicalSpace Y] {f g : C(Y, X)} (h : f.Homotopic g) :
    ContinuousMap.Homotopic (⟨fun a => a.comp f, ContinuousMap.continuous_precomp f⟩ :
      C(C(X, T), C(Y, T))) ⟨fun a => a.comp g, ContinuousMap.continuous_precomp g⟩ := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun p => p.2.comp (H.curry p.1), ?_⟩, fun a => ?_, fun a => ?_⟩⟩
  · exact ContinuousMap.continuous_comp'.comp
      ((H.curry.continuous.comp continuous_fst).prodMk continuous_snd)
  · ext y
    exact congrArg a (H.apply_zero y)
  · ext y
    exact congrArg a (H.apply_one y)

/-- **Continuous maps and maps of singular complexes.**  For a locally compact space that is
dominated by the realisation of its singular complex, the singular complex of the space of
continuous maps is the mapping space of the singular complexes, up to weak homotopy equivalence. -/
theorem isWeakEquivalence_familyMap_evaluationMap {q : C(X, Hull X)}
    (hq : ((sSetTopAdj.counit.app (TopCat.of X)).hom.comp q).Homotopic (ContinuousMap.id X)) :
    HigherCat.IsWeakEquivalence (familyMap (evaluationMap X T)) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (continuousPart q) ?_ ?_
  · rw [familyMap_comp_continuousPart]
    exact (CobordismProgram.mk_toSSet_eq_of_homotopic (homotopic_precomp (X := X) hq)).trans
      (congrArg HigherCat.HomotopyClass.mk (TopCat.toSSet.map_id _))
  · obtain ⟨H⟩ := HigherCat.nonempty_homotopy_of_mk_eq
      (mk_toSSet_map_section (q := TopCat.ofHom q) hq)
    obtain ⟨H'⟩ := homotopy_eHomWhiskerRight (f := singularMap q) (g := unitMap X) H (singular T)
    rw [continuousPart_comp_familyMap]
    exact (HigherCat.HomotopyClass.mk_comp_congr_right _
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H')).trans
        (congrArg HigherCat.HomotopyClass.mk extend_comp_unit)

end FurtherNotions.OverLink
