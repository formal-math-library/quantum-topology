import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.FibrantSheaf
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.FirstVertex
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingUnit
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.PowerCategory
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The mapping spaces of families as fibrant sheaves

Let `C` be a simplicial category with Kan complexes as mapping objects, with objects `a` and `b`.
The mapping objects from `a` to `b` of the simplicial categories of families `Power K C`, and the
mapping spaces of their coherent nerves, are presheaves in the simplicial set `K`.  Both are
fibrant sheaves and do not change along the first vertex of a simplex.

## Main definitions and results

* `FurtherTheory.AnimatedEquivalence.Power.homs`,
  `FurtherTheory.AnimatedEquivalence.Power.nerveHoms`: the two presheaves.
* `FurtherTheory.AnimatedEquivalence.Power.unit`: the map between them.
* `FurtherTheory.AnimatedEquivalence.Power.isFibrantSheaf_homs`,
  `FurtherTheory.AnimatedEquivalence.Power.isFibrantSheaf_nerveHoms`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SSet InfinityCat SimplicialCategory CoherentNerve

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

section Objects

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The object of a vertex of the coherent nerve. -/
def objOf (x : (SimplicialNerve C) _⦋0⦌) : C :=
  (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C from x).obj ⟨⟨0⟩⟩

/-- The object of a vertex of a simplex. -/
theorem objOf_map {d : SimplexCategoryᵒᵖ} (S : (SimplicialNerve C).obj d)
    (i : ULift.{v} (Fin (d.unop.len + 1))) :
    objOf ((SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ d.unop i.down).op S) =
      (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C
        from S).obj ⟨i⟩ :=
  rfl

/-- The objects of a simplex of a map to the coherent nerve are those of its vertices. -/
theorem obj_eq_objOf {M : SSet.{max u v}} (F : M ⟶ SimplicialNerve C) {d : SimplexCategoryᵒᵖ}
    (σ : M.obj d) (i : ULift.{v} (Fin (d.unop.len + 1))) :
    (F.app d σ).obj ⟨i⟩ =
      objOf (F.app _ (M.map (SimplexCategory.const ⦋0⦌ d.unop i.down).op σ)) := by
  rw [NatTrans.naturality_apply]
  exact (objOf_map (F.app d σ) i).symm

section Family

variable {X Y : C} {M : SSet.{max u v}}
  (φ : M ⟶ SSet.mapSpace (SimplicialNerve C) (vertexOf X) (vertexOf Y))

/-- A family of edges starts at its source. -/
theorem objOf_family_zero (x : M _⦋0⦌) :
    objOf ((MapSpace.family φ).app _ (x, SSet.stdSimplex.obj₀Equiv.symm 0)) = X := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (MapSpace.ι₀_family φ) (op ⦋0⦌)) x
  rw [SSet.const_app_vertex] at h
  refine (congrArg (fun z => objOf ((MapSpace.family φ).app _ (x, z))) ?_).trans
    (congrArg objOf h)
  exact (SSet.const_app_vertex _ x).symm

/-- A family of edges ends at its target. -/
theorem objOf_family_one (x : M _⦋0⦌) :
    objOf ((MapSpace.family φ).app _ (x, SSet.stdSimplex.obj₀Equiv.symm 1)) = Y := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (MapSpace.ι₁_family φ) (op ⦋0⦌)) x
  rw [SSet.const_app_vertex] at h
  refine (congrArg (fun z => objOf ((MapSpace.family φ).app _ (x, z))) ?_).trans
    (congrArg objOf h)
  exact (SSet.const_app_vertex _ x).symm

/-- The objects of a family of edges are its ends. -/
theorem family_obj {d : SimplexCategoryᵒᵖ} (σ : (M ⊗ Δ[1]).obj d)
    (i : ULift.{v} (Fin (d.unop.len + 1))) :
    ((MapSpace.family φ).app d σ).obj ⟨i⟩ =
      if thr.{v, max u v} (snd M Δ[1]) σ i = 0 then X else Y := by
  refine (obj_eq_objOf (MapSpace.family φ) σ i).trans ?_
  have hσ : ∀ ε : Fin 2, thr.{v, max u v} (snd M Δ[1]) σ i = ε →
      (M ⊗ Δ[1]).map (SimplexCategory.const ⦋0⦌ d.unop i.down).op σ =
        (M.map (SimplexCategory.const ⦋0⦌ d.unop i.down).op σ.1,
          SSet.stdSimplex.obj₀Equiv.symm ε) := fun ε hε =>
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => hε)
  rcases Fin.exists_fin_two.1 ⟨thr.{v, max u v} (snd M Δ[1]) σ i, rfl⟩ with h | h
  · rw [if_pos h, hσ 0 h]
    exact objOf_family_zero φ _
  · rw [if_neg (by rw [h]; decide), hσ 1 h]
    exact objOf_family_one φ _

end Family

end Objects

namespace Power

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (a b : C)

/-- The mapping objects of the simplicial categories of families. -/
def homs : SSet.{v}ᵒᵖ ⥤ SSet.{max u v} where
  obj K := liftedHom (C := Power K.unop C) ⟨a⟩ ⟨b⟩
  map φ := SSet.uliftFunctor.{u, v}.map (restrictMap φ.unop (sHom a b))
  map_id _ := rfl
  map_comp _ _ := rfl

omit a b in
/-- The vertex of an object is restricted to its vertex. -/
theorem restrict_vertexOf {K K' : SSet.{v}} (f : K' ⟶ K) (X : C) :
    (mapOfEnriched (restrict f)).app _ (vertexOf (⟨X⟩ : Power K C)) =
      vertexOf (⟨X⟩ : Power K' C) :=
  mapOfEnriched_vertexOf (restrict f) ⟨X⟩

/-- The mapping spaces of the coherent nerves of the simplicial categories of families. -/
def nerveHoms : SSet.{v}ᵒᵖ ⥤ SSet.{max u v} where
  obj K := SSet.mapSpace (SimplicialNerve (Power K.unop C)) (vertexOf ⟨a⟩) (vertexOf ⟨b⟩)
  map φ := push (mapOfEnriched (restrict φ.unop)) (restrict_vertexOf φ.unop a)
    (restrict_vertexOf φ.unop b)
  map_id K := MapSpace.hom_ext_family ((family_push_id _ _ _).trans
    ((congrArg (_ ≫ mapOfEnriched ·) (rfl : restrict (𝟙 K.unop) = EnrichedFunctor.id _ _)).trans
      ((congrArg (_ ≫ ·) mapOfEnriched_id).trans (Category.comp_id _))))
  map_comp φ ψ := MapSpace.hom_ext_family ((family_push_id _ _ _).trans (by
    refine Eq.trans ?_ (family_push _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (· ≫ _) (family_push_id _ _ _).symm)
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
    exact mapOfEnriched_comp (restrict φ.unop) (restrict ψ.unop)))

/-- The mapping objects of families, in the mapping spaces of the coherent nerves. -/
def unit : homs a b ⟶ nerveHoms a b where
  app K := mappingUnit (C := Power K.unop C) ⟨a⟩ ⟨b⟩
  naturality _ _ φ := (mappingUnit_push (restrict φ.unop) ⟨a⟩ ⟨b⟩).symm

/-- Families of maps are glued from their members at simplices. -/
theorem exists_glue_homs (K : SSet.{v}) (M : SSet.{v}) (m : SimplexCategoryᵒᵖ)
    (e : ∀ (c : SimplexCategoryᵒᵖ), K.obj c → ((ihom (SSet.stdSimplex.obj c.unop)).obj M).obj m)
    (he : ∀ {c c' : SimplexCategoryᵒᵖ} (f : c ⟶ c') (x : K.obj c), e c' (K.map f x) =
      (restrictMap (SSet.stdSimplex.map f.unop) M).app m (e c x)) :
    ∃ y : ((ihom K).obj M).obj m, ∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      (restrictMap (SSet.yonedaEquiv (n := c.unop).symm x) M).app m y = e c x := by
  refine ⟨{ app := fun c θ => ↾fun x => (e c x).app c θ (SSet.stdSimplex.objEquiv.symm (𝟙 _))
            naturality := fun {c c'} f θ => ConcreteCategory.hom_ext _ _ fun x => ?_ },
    fun c x => ?_⟩
  · refine (congrArg (fun p => p.app c' (θ ≫ f) (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      (he f x)).trans (Eq.trans ?_ (map_app (e c x) f θ (SSet.stdSimplex.objEquiv.symm (𝟙 _))))
    exact congrArg ((e c x).app c' (θ ≫ f)) (congrArg SSet.stdSimplex.objEquiv.symm
      ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm))
  · refine space_ext fun d θ z => ?_
    obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective z
    change (e d ((SSet.yonedaEquiv (n := c.unop).symm x).app d
      (SSet.stdSimplex.objEquiv.symm g))).app d θ (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = _
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    exact (congrArg (fun p => p.app d θ (SSet.stdSimplex.objEquiv.symm (𝟙 _))) (he g.op x)).trans
      (congrArg ((e c x).app d θ) (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp g)))

/-- Families of maps are known by their members at simplices. -/
theorem homs_ext (K : SSet.{v}) (M : SSet.{v}) (m : SimplexCategoryᵒᵖ)
    (y y' : ((ihom K).obj M).obj m) (h : ∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      (restrictMap (SSet.yonedaEquiv (n := c.unop).symm x) M).app m y =
        (restrictMap (SSet.yonedaEquiv (n := c.unop).symm x) M).app m y') : y = y' := by
  refine space_ext fun c θ x => ?_
  have hx : (SSet.yonedaEquiv (n := c.unop).symm x).app c
      (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = x := by
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    exact K.map_id_apply c x
  exact (congrArg (y.app c θ) hx).symm.trans ((congrArg
    (fun p => p.app c θ (SSet.stdSimplex.objEquiv.symm (𝟙 _))) (h c x)).trans
      (congrArg (y'.app c θ) hx))

/-- The mapping objects of families are a fibrant sheaf. -/
theorem isFibrantSheaf_homs [∀ X Y : C, KanComplex (sHom X Y)] : IsFibrantSheaf (homs a b) where
  glue K m e he := by
    obtain ⟨y, hy⟩ := exists_glue_homs K (sHom a b) m (fun c x => (e c x).down)
      fun f x => congrArg ULift.down (he f x)
    exact ⟨⟨y⟩, fun c x => congrArg ULift.up (hy c x)⟩
  ext K m y y' h := congrArg ULift.up (homs_ext K (sHom a b) m y.down y'.down fun c x =>
    congrArg ULift.down (h c x))
  lift n m y z h := by
    have := HigherCat.fibration_pre_app (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι (sHom a b)
    rw [← restrictMap_eq_pre] at this
    obtain ⟨x, hx, hx'⟩ := exists_lift_firstVertex
      (restrictMap (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι (sHom a b)) m y.down z.down
      (congrArg ULift.down h)
    exact ⟨⟨x⟩, congrArg ULift.up hx, congrArg ULift.up hx'⟩

/-- Restriction along the first vertex of a simplex is a trivial fibration of families. -/
theorem rlp_restrictMap_firstVertex (M : SSet.{v}) [KanComplex M] (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{v}).rlp
      (restrictMap (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) M) := by
  intro A B j hj
  have : Mono j := hj
  rw [restrictMap_eq_pre]
  exact HigherCat.hasLiftingProperty_pre_app_of_anodyneExtensions j
    (anodyneExtensions_firstVertex n) M

/-- The mapping objects of families do not see the first vertex of a simplex. -/
theorem isWeakEquivalence_homs_firstVertex [∀ X Y : C, KanComplex (sHom X Y)] (n : ℕ) :
    HigherCat.IsWeakEquivalence ((homs a b).map
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op) :=
  (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 ((SSet.Ulift.isWeakEquivalence_map_iff _).2
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      (HigherCat.isWeakEquivalence_of_rlp_monomorphisms
        (rlp_restrictMap_firstVertex (sHom a b) n))))

/-- The restriction of a family of edges of the coherent nerve of families. -/
theorem family_restrict {K K' : SSet.{v}} (f : K' ⟶ K) {M : SSet.{max u v}}
    (φ : M ⟶ SSet.mapSpace (SimplicialNerve (Power K C)) (vertexOf ⟨a⟩) (vertexOf ⟨b⟩)) :
    MapSpace.family (C := SimplicialNerve (Power K' C)) (a := vertexOf ⟨a⟩) (b := vertexOf ⟨b⟩)
      (φ ≫ (nerveHoms a b).map f.op) = MapSpace.family φ ≫ mapOfEnriched (restrict f) :=
  family_push _ (restrict_vertexOf f a) (restrict_vertexOf f b) φ

/-- The objects of a family of edges of the coherent nerve of families. -/
theorem family_obj_mk {K : SSet.{v}} {M : SSet.{max u v}}
    (φ : M ⟶ SSet.mapSpace (SimplicialNerve (Power K C)) (vertexOf ⟨a⟩) (vertexOf ⟨b⟩))
    {d : SimplexCategoryᵒᵖ} (σ : (M ⊗ Δ[1]).obj d) (i : ULift.{v} (Fin (d.unop.len + 1))) :
    ((MapSpace.family φ).app d σ).obj ⟨i⟩ =
      ⟨if thr.{v, max u v} (snd M Δ[1]) σ i = 0 then a else b⟩ :=
  (family_obj φ σ i).trans (apply_ite Power.mk _ a b).symm

/-- Families of edges of the coherent nerve of families are known by their restrictions. -/
theorem nerveHoms_ext {K : SSet.{v}} {M : SSet.{max u v}} {φ φ' : M ⟶ (nerveHoms a b).obj (op K)}
    (h : ∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      φ ≫ (nerveHoms a b).map (SSet.yonedaEquiv (n := c.unop).symm x).op =
        φ' ≫ (nerveHoms a b).map (SSet.yonedaEquiv (n := c.unop).symm x).op) : φ = φ' :=
  MapSpace.hom_ext_family (nerve_hom_ext
    (fun _ σ => funext fun i => (family_obj_mk a b φ σ i.as).trans
      (family_obj_mk a b φ' σ i.as).symm)
    fun c x => (family_restrict a b _ φ).symm.trans ((congrArg MapSpace.family (h c x)).trans
      (family_restrict a b _ φ')))

/-- Families of edges of the coherent nerve of families are glued from their restrictions. -/
theorem exists_glue_nerveHoms {K : SSet.{v}} {M : SSet.{max u v}}
    (e : ∀ (c : SimplexCategoryᵒᵖ), K.obj c →
      (M ⟶ (nerveHoms a b).obj (op (SSet.stdSimplex.obj c.unop))))
    (he : ∀ {c c' : SimplexCategoryᵒᵖ} (f : c ⟶ c') (x : K.obj c), e c' (K.map f x) =
      e c x ≫ (nerveHoms a b).map (SSet.stdSimplex.map f.unop).op) :
    ∃ φ : M ⟶ (nerveHoms a b).obj (op K), ∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      φ ≫ (nerveHoms a b).map (SSet.yonedaEquiv (n := c.unop).symm x).op = e c x := by
  obtain ⟨G, hG, hG'⟩ := exists_nerve_glue (K := K) (T := M ⊗ Δ[1])
    (fun d σ i => if thr.{v, max u v} (snd M Δ[1]) σ i = 0 then a else b)
    (fun θ σ i => by rw [thr_map.{v, max u v, v}]; rfl) (fun c x => MapSpace.family (e c x))
    (fun f x => (congrArg MapSpace.family (he f x)).trans (family_restrict a b _ (e _ x)))
    (fun c x d σ i => family_obj_mk a b (e c x) σ i)
  have h₀ : ι₀ ≫ G = SSet.const (vertexOf ⟨a⟩) := by
    refine nerve_hom_ext (fun d σ => funext fun i => (hG d _ i.as).trans ?_) fun c x => ?_
    · exact congrArg Power.mk (if_pos rfl)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hG' c x)).trans ?_)
      refine (MapSpace.ι₀_family (e c x)).trans (Eq.trans ?_ (const_comp _ _).symm)
      exact congrArg SSet.const (restrict_vertexOf _ a).symm
  have h₁ : ι₁ ≫ G = SSet.const (vertexOf ⟨b⟩) := by
    refine nerve_hom_ext (fun d σ => funext fun i => (hG d _ i.as).trans ?_) fun c x => ?_
    · exact congrArg Power.mk (if_neg (show ¬(1 : Fin 2) = 0 by decide))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hG' c x)).trans ?_)
      refine (MapSpace.ι₁_family (e c x)).trans (Eq.trans ?_ (const_comp _ _).symm)
      exact congrArg SSet.const (restrict_vertexOf _ b).symm
  obtain ⟨φ, hφ⟩ := MapSpace.exists_family_eq G h₀ h₁
  refine ⟨φ, fun c x => MapSpace.hom_ext_family ?_⟩
  exact (family_restrict a b _ φ).trans ((congrArg (· ≫ _) hφ).trans (hG' c x))

/-- The coherent nerve of families is a quasicategory. -/
theorem quasicategory_nerve [∀ X Y : C, KanComplex (sHom X Y)] (K : SSet.{v}) :
    Quasicategory (SimplicialNerve (Power K C)) := by
  have (X Y : Power K C) : KanComplex (sHom X Y) :=
    inferInstanceAs (KanComplex ((ihom K).obj (sHom X.obj Y.obj)))
  infer_instance

/-- Restriction of families along a monomorphism is an inner fibration of coherent nerves. -/
theorem isInnerFibration_restrict [∀ X Y : C, KanComplex (sHom X Y)] {K K' : SSet.{v}}
    (f : K' ⟶ K) [Mono f] : InnerFibration (mapOfEnriched (restrict (C := C) f)) :=
  innerFibration_mapOfEnriched _ fun X Y => by
    have h := HigherCat.fibration_pre_app f (sHom X.obj Y.obj)
    rw [← restrictMap_eq_pre] at h
    exact h

/-- The mapping spaces of the coherent nerves of families are a fibrant sheaf. -/
theorem isFibrantSheaf_nerveHoms [∀ X Y : C, KanComplex (sHom X Y)] :
    IsFibrantSheaf (nerveHoms a b) where
  glue K m e he := by
    obtain ⟨φ, hφ⟩ := exists_glue_nerveHoms a b
      (fun c x => SSet.yonedaEquiv (n := m.unop).symm (e c x))
      (fun f x => (congrArg _ (he f x)).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
    exact ⟨SSet.yonedaEquiv φ, fun c x => (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg _ (hφ c x)).trans (SSet.yonedaEquiv.apply_symm_apply _))⟩
  ext K m y y' h := SSet.yonedaEquiv.symm.injective (nerveHoms_ext a b fun c x =>
    (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg _ (h c x)).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm))
  lift n m y z h := by
    have hq := isInnerFibration_restrict (C := C) (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι
    have hc := const_eq_map_const.{max u v} m
    have := quasicategory_nerve (C := C) (∂Δ[n] : SSet.{v})
    obtain ⟨l, hl, hl'⟩ := exists_lift_push
      (mapOfEnriched (restrict (C := C) (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι))
      (restrict_vertexOf _ a) (restrict_vertexOf _ b) hq m (SSet.yonedaEquiv.symm z)
      (SSet.yonedaEquiv.symm y) ((congrArg (· ≫ _) hc).trans
        ((SSet.yonedaEquiv_symm_naturality_left _ _).trans ((congrArg _ h.symm).trans
          (SSet.yonedaEquiv_symm_comp _ _).symm)))
    refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg _ hl').trans
        (SSet.yonedaEquiv.apply_symm_apply _))
    · rw [hc] at hl
      exact (SSet.yonedaEquiv_naturality _ _).trans ((congrArg _ hl).trans
        (SSet.yonedaEquiv.apply_symm_apply _))

/-- The mapping spaces of the coherent nerves of families do not see the first vertex of a
simplex. -/
theorem isWeakEquivalence_nerveHoms_firstVertex [∀ X Y : C, KanComplex (sHom X Y)] (n : ℕ) :
    HigherCat.IsWeakEquivalence ((nerveHoms a b).map
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op) := by
  have := quasicategory_nerve (C := C) (Δ[n] : SSet.{v})
  have := quasicategory_nerve (C := C) (Δ[0] : SSet.{v})
  exact isWeakEquivalence_push _ (restrict_vertexOf _ a) (restrict_vertexOf _ b)
    (rlp_monomorphisms_mapOfEnriched _ (fun X => ⟨⟨X.obj⟩, rfl⟩)
      fun X Y => rlp_restrictMap_firstVertex (sHom X.obj Y.obj) n)

/-- The constant families over the point are all families. -/
theorem bijective_constant_map (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (((constant (Δ[0] : SSet.{v})).map a b).app d) := by
  let o (c : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{v}).obj c :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  refine ⟨fun p q h => ?_, fun q => ⟨q.app d (𝟙 d) (o d), space_ext fun c θ x => ?_⟩⟩
  · have h' := congrArg (fun r => r.app d (𝟙 d) (o d)) h
    exact ((sHom a b).map_id_apply d p).symm.trans (h'.trans ((sHom a b).map_id_apply d q))
  · refine (map_app q θ (𝟙 d) (o d)).symm.trans ?_
    have hx : (Δ[0] : SSet.{v}).map θ (o d) = x :=
      SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    rw [hx, Category.id_comp]

end Power

end FurtherTheory.AnimatedEquivalence
