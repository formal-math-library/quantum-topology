import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart
import Canon.Lemmas.LanglandsSpectral.HK.Family.Relabelling

/-!
# Maps into the incidences

The incidences over the tuples are the full part of all pairs of a tuple and a point on the
vertices where the point lies in the graphs. So a map into them is a map to the tuples and a map
to the points, over the same algebras, that is an incidence at each vertex.

## Main results

* `LanglandsSpectral.exists_incidence_lift`, `LanglandsSpectral.incidence_hom_ext`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement ClassicalLanglands

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {M : SSet.{u + 1}}

variable (X) in
/-- The chains of pairs of the incidences. -/
abbrev incidencePairs : (operationIncidence X).left ⟶ nerve (operationPairFunctor X).Elements :=
  pullback.snd _ _ ≫ nerveMap (operationIncidenceProperty X).ι

variable (X) in
/-- The points of the incidences. -/
abbrev incidencePoints : (operationIncidence X).left ⟶
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  incidencePairs X ≫ nerveMap (pairPointFunctor X)

variable (X) in
/-- The chains of tuples of the tuples. -/
abbrev tupleChains : (operationTuples X).left ⟶ nerve (operationTupleFunctor X).Elements :=
  pullback.snd _ _

variable (X) in
/-- The incidences have the chains of tuples of their pairs. -/
theorem incidencePairs_tuple :
    incidencePairs X ≫ nerveMap (NatTrans.mapElements (operationPairTuple X)) =
      (operationIncidence X).hom ≫ tupleChains X :=
  ((pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm).symm

variable (X) in
/-- The chain of a tuple lies over its operations and algebras. -/
theorem tupleChains_π :
    tupleChains X ≫ nerveMap (CategoryOfElements.π (operationTupleFunctor X)) =
      (operationTuples X).hom ≫ reducedChains :=
  pullback.condition.symm

variable (X) in
/-- The chain of pairs of an incidence lies over its operations and algebras. -/
theorem incidencePairs_π :
    incidencePairs X ≫ nerveMap (CategoryOfElements.π (operationPairFunctor X)) =
      (operationIncidence X).hom ≫ (operationTuples X).hom ≫ reducedChains := by
  have h : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  refine Eq.trans ?_ ((congrArg (· ≫ reducedChains) h).symm.trans (Category.assoc _ _ _))
  exact ((pullback.condition (f := reducedChains (k := k)) (g := nerveMap
    ((operationIncidenceProperty X).ι ⋙ CategoryOfElements.π (operationPairFunctor X)))).trans
      rfl).symm

/-- The vertices of a simplex of the nerve of a category are its objects. -/
theorem vertexOf_nerve {C : Type*} [Category C] {n : SimplexCategory}
    (c : (nerve C).obj (op n)) (i : Fin (n.len + 1)) :
    nerveEquiv (vertexOf c i) = (c : ComposableArrows C n.len).obj i :=
  rfl

/-- A chain of elements is determined by its image and its first element, whatever the universe
of the values. -/
theorem elements_chain_ext {C : Type*} [Category C] {F : C ⥤ Type*} {n : ℕ}
    {c c' : ComposableArrows F.Elements n}
    (h : c ⋙ CategoryOfElements.π F = c' ⋙ CategoryOfElements.π F) (h₀ : c.obj 0 = c'.obj 0) :
    c = c' := by
  have hobj : ∀ i, c.obj i = c'.obj i := fun i => by
    have aux : ∀ (τ τ' : ComposableArrows C n), τ = τ' → ∀ (a : F.obj (τ.obj 0))
        (a' : F.obj (τ'.obj 0)), (⟨τ.obj 0, a⟩ : F.Elements) = ⟨τ'.obj 0, a'⟩ →
        (⟨τ.obj i, F.map (τ.map (homOfLE (Fin.zero_le i))) a⟩ : F.Elements) =
          ⟨τ'.obj i, F.map (τ'.map (homOfLE (Fin.zero_le i))) a'⟩ := by
      rintro τ _ rfl a a' e
      obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj e).2
      rfl
    exact (congrArg (Sigma.mk (c.obj i).1) (c.map (homOfLE (Fin.zero_le i))).2.symm).trans
      ((aux _ _ h (c.obj 0).2 (c'.obj 0).2 h₀).trans
        (congrArg (Sigma.mk (c'.obj i).1) (c'.map (homOfLE (Fin.zero_le i))).2))
  refine CategoryTheory.Functor.ext hobj fun i j f => CategoryOfElements.ext _ _ _ ?_
  have e : ∀ {x y : F.Elements} (q : x = y), (eqToHom q).1 = eqToHom (congrArg Sigma.fst q) := by
    rintro x _ rfl
    rfl
  refine (Functor.congr_hom h f).trans ?_
  change _ ≫ _ ≫ _ = (eqToHom (hobj i) : c.obj i ⟶ c'.obj i).1 ≫ (c'.map f).1 ≫
    (eqToHom (hobj j).symm : c'.obj j ⟶ c.obj j).1
  rw [e (hobj i), e (hobj j).symm]
  rfl

/-- Maps into the incidences with the same tuples and points are equal. -/
theorem incidence_hom_ext {f g : M ⟶ (operationIncidence X).left}
    (h : f ≫ (operationIncidence X).hom = g ≫ (operationIncidence X).hom)
    (h' : f ≫ incidencePoints X = g ≫ incidencePoints X) : f = g := by
  have hfst : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have hι : f ≫ incidencePairs X = g ≫ incidencePairs X := by
    refine (isDiscreteLeftFibration_nerveMap_π _).hom_ext ?_ fun v => ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (incidencePairs_π X)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
          ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (incidencePairs_π X)).symm.trans
            (Category.assoc _ _ _).symm)))))
    · refine ComposableArrows.ext₀ (pair_ext ?_ ?_)
      · have e := congrArg (fun c : M ⟶ (operationTuples X).left =>
          ((c ≫ tupleChains X).app _ v : ComposableArrows _ 0).obj 0) h
        simp only [Category.assoc, ← incidencePairs_tuple] at e
        exact e
      · exact congrArg (fun c : M ⟶ nerve _ => (c.app _ v : ComposableArrows _ 0).obj 0) h'
  refine pullback.hom_ext ?_ (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _
    fun m => ?_))
  · exact (congrArg (f ≫ ·) hfst).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) hfst))))
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app hι d) m
    change ((f ≫ pullback.snd _ _).app d m : ComposableArrows _ _) ⋙ _ =
      ((g ≫ pullback.snd _ _).app d m : ComposableArrows _ _) ⋙ _ at e
    change ((f ≫ pullback.snd _ _).app d m : ComposableArrows _ _) =
      ((g ≫ pullback.snd _ _).app d m : ComposableArrows _ _)
    generalize ((f ≫ pullback.snd _ _).app d m : ComposableArrows _ _) = c at e ⊢
    generalize ((g ≫ pullback.snd _ _).app d m : ComposableArrows _ _) = c' at e ⊢
    have h₁ : ∀ (c : ComposableArrows (operationIncidenceProperty X).FullSubcategory d.unop.len),
        c = (operationIncidenceProperty X).lift
          (c ⋙ (operationIncidenceProperty X).ι) fun i => (c.obj i).2 := fun _ => rfl
    refine (h₁ c).trans (Eq.trans ?_ (h₁ c').symm)
    congr 1

/-- A map to chains of tuples and a map to chains of points over the same algebras that is an
incidence at each vertex is a map to the chains of incident pairs. -/
theorem exists_incident_chains (T : M ⟶ nerve (operationTupleFunctor X).Elements)
    (z : M ⟶ nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
    (hz : z ≫ nerveMap (CategoryOfElements.π _) = T ≫ nerveMap (CategoryOfElements.π _) ≫
      nerveMap (CategoryTheory.Prod.snd _ _))
    (h : ∀ m : M _⦋0⦌, ∃ e : (operationPairFunctor X).Elements, operationIncidenceProperty X e ∧
      (NatTrans.mapElements (operationPairTuple X)).obj e = nerveEquiv (T.app _ m) ∧
      (pairPointFunctor X).obj e = nerveEquiv (z.app _ m)) :
    ∃ c : M ⟶ nerve (operationIncidenceProperty X).FullSubcategory,
      c ≫ nerveMap ((operationIncidenceProperty X).ι ⋙
        NatTrans.mapElements (operationPairTuple X)) = T ∧
      c ≫ nerveMap ((operationIncidenceProperty X).ι ⋙ pairPointFunctor X) = z := by
  choose e he het hez using h
  have hp := isDiscreteLeftFibration_nerveMap_π.{u, u + 1} (operationPairFunctor X)
  let e' : M _⦋0⦌ → (nerve.{u, u + 1} (operationPairFunctor X).Elements) _⦋0⦌ :=
    fun m => nerveEquiv.symm (e m)
  have he' : ∀ m, (nerveMap (CategoryOfElements.π (operationPairFunctor X))).app _ (e' m) =
      (T ≫ nerveMap (CategoryOfElements.π _)).app _ m := fun m =>
    ComposableArrows.ext₀ (congrArg Sigma.fst (het m))
  let μ : ∀ {n : SimplexCategory}, M.obj (op n) →
      (nerve.{u, u + 1} (operationPairFunctor X).Elements).obj (op n) :=
    fun {_} m => hp.liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
  have hT : ∀ {n : SimplexCategory} (m : M.obj (op n)),
      (nerveMap (NatTrans.mapElements (operationPairTuple X))).app _ (μ m) = T.app _ m := by
    intro n m
    have hl := hp.app_liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
    have h₀ := hp.start_liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
    change vertexOf (μ m) 0 = _ at h₀
    refine (isDiscreteLeftFibration_nerveMap_π _).simplex_ext ?_ ?_
    · exact hl
    · rw [vertexOf_app, h₀, vertexOf_app]
      exact ComposableArrows.ext₀ (het _)
  have hZ : ∀ {n : SimplexCategory} (m : M.obj (op n)),
      (nerveMap (pairPointFunctor X)).app _ (μ m) = z.app _ m := by
    intro n m
    have hl := hp.app_liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
    have h₀ := hp.start_liftSimplex (T ≫ nerveMap (CategoryOfElements.π _)) e' he' m
    change vertexOf (μ m) 0 = _ at h₀
    refine elements_chain_ext ?_ ?_
    · exact (congrArg ((nerveMap (CategoryTheory.Prod.snd FactorisationOperation.{u + 1}
        (CommAlgCat.{u} k))).app (op n)) hl).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hz _) m).symm
    · have h₀' := congrArg (fun x : (nerve.{u, u + 1} (operationPairFunctor X).Elements) _⦋0⦌ =>
        (pairPointFunctor X).obj (nerveEquiv x)) h₀
      refine h₀'.trans ((hez _).trans ?_)
      rw [← vertexOf_app]
      rfl
  have hE : ∀ f : M _⦋1⦌, vertexOf (μ f) 1 = e' (vertexOf f 1) := fun f => by
    refine ComposableArrows.ext₀ (pair_ext ?_ ?_)
    · exact (congrArg nerveEquiv (((vertexOf_app _ (μ f) 1).symm.trans
        (congrArg (fun c => vertexOf c (1 : Fin 2)) (hT f))).trans
        (vertexOf_app T f 1))).trans (het _).symm
    · exact (congrArg nerveEquiv (((vertexOf_app _ (μ f) 1).symm.trans
        (congrArg (fun c => vertexOf c (1 : Fin 2)) (hZ f))).trans
        (vertexOf_app z f 1))).trans (hez _).symm
  have hmem : ∀ {n : SimplexCategory} (m : M.obj (op n)) (i : Fin (n.len + 1)),
      operationIncidenceProperty X ((μ m : ComposableArrows _ _).obj i) := by
    intro n m i
    have e₁ := congrArg nerveEquiv (hp.vertex_liftSimplex _ e' he' hE m i)
    rw [vertexOf_nerve, Equiv.apply_symm_apply] at e₁
    exact e₁.symm ▸ he _
  refine ⟨{
      app := fun d => ↾fun m => (operationIncidenceProperty X).lift (μ (n := d.unop) m) (hmem m)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun m => ?_ },
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun m => hT m),
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun m => hZ m)⟩
  have e₁ := ConcreteCategory.congr_hom ((hp.liftMap _ e' he' hE).naturality θ) m
  change μ (M.map θ m) = (nerve _).map θ (μ m) at e₁
  change (operationIncidenceProperty X).lift (μ (n := d'.unop) (M.map θ m)) _ =
    (operationIncidenceProperty X).lift ((nerve _).map θ (μ (n := d.unop) m)) _
  congr 1

/-- A map to the tuples and a map to the points over the same algebras that is an incidence at
each vertex is a map into the incidences. -/
theorem exists_incidence_lift (t : M ⟶ (operationTuples X).left)
    (z : M ⟶ nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
    (hz : z ≫ nerveMap (CategoryOfElements.π _) = t ≫ tupleChains X ≫
      nerveMap (CategoryOfElements.π _) ≫ nerveMap (CategoryTheory.Prod.snd _ _))
    (h : ∀ m : M _⦋0⦌, ∃ e : (operationPairFunctor X).Elements, operationIncidenceProperty X e ∧
      (NatTrans.mapElements (operationPairTuple X)).obj e =
        nerveEquiv ((t ≫ tupleChains X).app _ m) ∧
      (pairPointFunctor X).obj e = nerveEquiv (z.app _ m)) :
    ∃ ν : M ⟶ (operationIncidence X).left,
      ν ≫ (operationIncidence X).hom = t ∧ ν ≫ incidencePoints X = z := by
  obtain ⟨c, hcT, hcz⟩ := exists_incident_chains (t ≫ tupleChains X) z
    (hz.trans (Category.assoc _ _ _).symm) h
  let ν : M ⟶ (operationIncidence X).left := pullback.lift (t ≫ (operationTuples X).hom) c
    ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (tupleChains_π X).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcT.symm).trans
        ((Category.assoc _ _ _).trans rfl)))))
  refine ⟨ν, pullback.hom_ext ?_ ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (ν ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg (ν ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
        hcT)))
  · refine Eq.trans ?_ hcz
    exact (congrArg (ν ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ nerveMap _ ≫ _) (pullback.lift_snd _ _ _)))

end LanglandsSpectral
