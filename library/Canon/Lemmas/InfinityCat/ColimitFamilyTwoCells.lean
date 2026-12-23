import Canon.Lemmas.InfinityCat.ColimitFamilyUnique

/-!
# The universal property of a family of colimits, for transformations

Let `G` be a family of colimit cocones under diagrams `K ⟶ E` parametrised by `X`, with vertices
`a : X ⟶ E`.  A transformation from the family of diagrams to a map `f : X ⟶ E` that does not
depend on `K` factors through `G`, and two transformations `a ⟶ f` with the same composite with
`G` are equal in the homotopy category of maps.  So `a` is the left Kan extension of the family
of diagrams along the projection (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.exists_prism_colimitFamily`: the factorisation.
* `InfinityCat.cls_eq_of_prism_colimitFamily`: its uniqueness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X E T T' : SSet.{u}} [Quasicategory E]

open MapEdge (cls mapVertex)

/-- The interchange of the parameter with the diagram variable. -/
noncomputable abbrev parameterToShape (K X T : SSet.{u}) : X ⊗ (K ⊗ T) ⟶ (K ⊗ X) ⊗ T :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)

/-- The inverse interchange. -/
noncomputable abbrev parameterLast (K X T : SSet.{u}) : (K ⊗ X) ⊗ T ⟶ X ⊗ (K ⊗ T) :=
  lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _))

omit [Quasicategory E] in
/-- Restriction in the last variable commutes with currying a family. -/
theorem whiskerLeft_curry_parameterToShape (d : T' ⟶ T) (σ : (K ⊗ X) ⊗ T ⟶ E) :
    (K ◁ d) ≫ MonoidalClosed.curry (parameterToShape K X T ≫ σ) =
      MonoidalClosed.curry (parameterToShape K X T' ≫ ((K ⊗ X) ◁ d) ≫ σ) := by
  rw [← MonoidalClosed.curry_natural_left, ← Category.assoc, ← Category.assoc]
  rfl

omit [Quasicategory E] in
/-- Restriction in the last variable commutes with uncurrying a family. -/
theorem whiskerLeft_parameterLast_uncurry (d : T' ⟶ T) (σ : K ⊗ T ⟶ (ihom X).obj E) :
    ((K ⊗ X) ◁ d) ≫ parameterLast K X T ≫ MonoidalClosed.uncurry σ =
      parameterLast K X T' ≫ MonoidalClosed.uncurry ((K ◁ d) ≫ σ) := by
  rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  rfl

omit [Quasicategory E] in
/-- Currying and uncurrying a family are inverse. -/
theorem parameterLast_uncurry_curryFamily (c : (K ⊗ X) ⊗ Δ[1] ⟶ E) :
    parameterLast K X Δ[1] ≫ MonoidalClosed.uncurry (curryFamily c) = c := by
  rw [curryFamily, MonoidalClosed.uncurry_curry, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp c]
  rfl

omit [Quasicategory E] in
/-- The vertex of a curried family, at an end given by a vertex. -/
theorem curryFamily_end (G : (K ⊗ X) ⊗ Δ[1] ⟶ E) {a : X ⟶ E} (i : Fin 2)
    (hG : lift (𝟙 (K ⊗ X)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G = snd K X ≫ a) :
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ curryFamily G =
      SSet.const (homVertexEquiv X E a) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, curryFamily, MonoidalClosed.uncurry_curry]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_
  exact congrArg (fun φ : K ⊗ X ⟶ E => φ.app d (p.2, p.1)) hG

/-- A transformation from a family of diagrams to a map of the parameter factors through a family
of colimit cocones. -/
theorem exists_prism_colimitFamily {G : (K ⊗ X) ⊗ Δ[1] ⟶ E} {a f : X ⟶ E}
    (hG₁ : ι₁ ≫ G = snd K X ≫ a)
    (hG : ∀ x : X _⦋0⦌,
      IsColimitCocone (lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ G) (a.app _ x))
    (c : (K ⊗ X) ⊗ Δ[1] ⟶ E) (hc₀ : ι₀ ≫ c = ι₀ ≫ G) (hc₁ : ι₁ ≫ c = snd K X ≫ f) :
    ∃ v : X ⊗ Δ[1] ⟶ E, ι₀ ≫ v = a ∧ ι₁ ≫ v = f ∧
      ∃ σ : (K ⊗ X) ⊗ Δ[2] ⟶ E, ((K ⊗ X) ◁ stdSimplex.δ 2) ≫ σ = G ∧
        ((K ⊗ X) ◁ stdSimplex.δ 0) ≫ σ = (snd K X ▷ Δ[1]) ≫ v ∧
        ((K ⊗ X) ◁ stdSimplex.δ 1) ≫ σ = c := by
  have hs : (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ curryFamily c = ι₀ ≫ curryFamily G := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, curryFamily,
      curryFamily, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_
    exact congrArg (fun φ : K ⊗ X ⟶ E => φ.app d (p.2, p.1)) hc₀
  have hcG := curryFamily_end G 1 hG₁
  have hcc := curryFamily_end c 1 hc₁
  obtain ⟨e, he⟩ := (isColimitCocone_curryFamily hG₁ hG).exists_cls_comp_constCls_eq rfl hcG
    (cls (curryFamily c) hs hcc)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 he
  let v : X ⊗ Δ[1] ⟶ E := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)
  have hv : ∀ (i : Fin 2) (b : X ⟶ E),
      SSet.const (X := Δ[0]) (homVertexEquiv X E b) =
        SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ SSet.yonedaEquiv.symm e.edge →
      lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ v = b := by
    intro i b hb
    have h := congrArg MonoidalClosed.uncurry hb
    rw [MonoidalClosed.uncurry_natural_left] at h
    have h' := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫= h
    rw [← Category.assoc] at h'
    refine Eq.trans ?_ (Eq.trans h'.symm ?_)
    · refine congrArg (· ≫ v) ?_
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => rfl
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => rfl
  have hedge : ∀ (j : Fin 2) (y : ((ihom X).obj E) _⦋0⦌),
      ((ihom X).obj E).δ j.rev e.edge = y →
      SSet.const (X := Δ[0]) y =
        SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ SSet.yonedaEquiv.symm e.edge := by
    intro j y hy
    rw [const_comp, ← hy]
    refine congrArg SSet.const ?_
    refine congrArg (((ihom X).obj E).map · e.edge) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))))
    obtain rfl := Subsingleton.elim (α := Fin 1) l 0
    fin_cases j <;> rfl
  refine ⟨v, hv 0 a (hedge 0 _ e.src_eq), hv 1 f (hedge 1 _ e.tgt_eq),
    parameterLast K X Δ[2] ≫ MonoidalClosed.uncurry σ, ?_, ?_, ?_⟩
  · rw [whiskerLeft_parameterLast_uncurry, h₂, parameterLast_uncurry_curryFamily]
  · rw [whiskerLeft_parameterLast_uncurry, h₀, constEdge, MonoidalClosed.uncurry_natural_left,
      ← Category.assoc]
    rfl
  · rw [whiskerLeft_parameterLast_uncurry, h₁, parameterLast_uncurry_curryFamily]

/-- Transformations out of the vertices of a family of colimit cocones with the same composite
with it are equal in the homotopy category of maps. -/
theorem cls_eq_of_prism_colimitFamily {G : (K ⊗ X) ⊗ Δ[1] ⟶ E} {a f : X ⟶ E}
    (hG₁ : ι₁ ≫ G = snd K X ≫ a)
    (hG : ∀ x : X _⦋0⦌,
      IsColimitCocone (lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ G) (a.app _ x))
    (c : (K ⊗ X) ⊗ Δ[1] ⟶ E) (hc₀ : ι₀ ≫ c = ι₀ ≫ G) (hc₁ : ι₁ ≫ c = snd K X ≫ f)
    (v : Fin 2 → (X ⊗ Δ[1] ⟶ E)) (v₀ : ∀ i, ι₀ ≫ v i = a) (v₁ : ∀ i, ι₁ ≫ v i = f)
    (hσ : ∀ i, ∃ σ : (K ⊗ X) ⊗ Δ[2] ⟶ E, ((K ⊗ X) ◁ stdSimplex.δ 2) ≫ σ = G ∧
        ((K ⊗ X) ◁ stdSimplex.δ 0) ≫ σ = (snd K X ▷ Δ[1]) ≫ v i ∧
        ((K ⊗ X) ◁ stdSimplex.δ 1) ≫ σ = c) :
    cls (v 0) (v₀ 0) (v₁ 0) = cls (v 1) (v₀ 1) (v₁ 1) := by
  have hs : (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ curryFamily c = ι₀ ≫ curryFamily G := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, curryFamily,
      curryFamily, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_
    exact congrArg (fun φ : K ⊗ X ⟶ E => φ.app d (p.2, p.1)) hc₀
  have hcG := curryFamily_end G 1 hG₁
  have hcc := curryFamily_end c 1 hc₁
  have hedge : ∀ i, ∃ u : SSet.Edge (homVertexEquiv X E a) (homVertexEquiv X E f),
      u.edge = TwoCells.funSimplex (v i) := fun i =>
    ⟨SSet.Edge.mk (X := (ihom X).obj E) (TwoCells.funSimplex (v i))
      (MapEdge.mapEdge (v i) (v₀ i) (v₁ i)).src_eq
      (MapEdge.mapEdge (v i) (v₀ i) (v₁ i)).tgt_eq, rfl⟩
  choose u hu using hedge
  have key : ∀ i, cls (curryFamily G) rfl hcG ≫ constCls K (u i) =
      cls (curryFamily c) hs hcc := fun i => by
    obtain ⟨σ, h₂, h₀, h₁⟩ := hσ i
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨MonoidalClosed.curry (parameterToShape K X Δ[2] ≫ σ), ?_, ?_, ?_⟩
    · rw [whiskerLeft_curry_parameterToShape, h₂]
      rfl
    · rw [whiskerLeft_curry_parameterToShape, h₀, constEdge]
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
      have e : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (u i).edge) = v i := by
        rw [hu]
        refine MonoidalClosed.curry_injective ?_
        rw [MonoidalClosed.curry_uncurry]
        refine (Equiv.symm_apply_eq _).2 ?_
        apply Functor.functorHom_ext
        intro d p
        ext x
        refine congrArg ((v i).app d) (Prod.ext rfl ?_)
        exact SSet.stdSimplex.ext _ _ fun l => rfl
      rw [e, ← Category.assoc]
      rfl
    · rw [whiskerLeft_curry_parameterToShape, h₁]
      rfl
  have h := (isColimitCocone_curryFamily hG₁ hG).homMk_eq_of_cls_comp_eq rfl hcG (u 0) (u 1)
    ((key 0).trans (key 1).symm)
  have e : ∀ i, (MapEdge.mapEdge (v i) (v₀ i) (v₁ i)).toTruncated = (u i).toTruncated :=
    fun i => Truncated.Edge.ext (hu i).symm
  exact (congrArg (fun d => Truncated.HomotopyCategory.homMk d) (e 0)).trans
    (h.trans (congrArg (fun d => Truncated.HomotopyCategory.homMk d) (e 1)).symm)

end InfinityCat
