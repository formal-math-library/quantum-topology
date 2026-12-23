import Canon.Lemmas.SatakeTheory.Tori.Localisation.LabelledReading

/-!
# Points over operations with a map to their target

Let `g : D ⥤ O` be a functor to a category of operators, and let `P` be a contravariant diagram on
`D`.  If for each object `b` of `D` the points over the images of operations of `D` with a map from
`b` to their target map to the value of `P` at `b`, naturally in `b`, then the points over the parts
of the images of chains map to the replacement of `P`, over their levels: the target of a part is
not before its level.

## Main definitions

* `FurtherNotions.OperationUnder`: the operations with a map from an object to their target.
* `FurtherNotions.TargetPoints`: the maps from the points over them.
* `FurtherNotions.TargetPoints.labelledPoints`: the maps to the replacement.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat InfinityCat.replacement
  LanglandsSpectral SatakeTheory

noncomputable section

namespace FurtherNotions

variable {D O : Type w} [Category.{0} D] [Category.{0} O]

/-- An operation with a map from an object to its target. -/
structure OperationUnder (F : D ⥤ FinPtd.{w}) (b : D) : Type w where
  /-- The operation. -/
  operation : Operation F
  /-- The map. -/
  map : b ⟶ operation.tgt

namespace OperationUnder

variable {F : D ⥤ FinPtd.{w}} {b b' : D}

/-- The maps are the maps to parts that keep the map to the target. -/
instance : Category.{0} (OperationUnder F b) where
  Hom x y := {f : x.operation ⟶ y.operation // y.map ≫ f.post = x.map}
  id _ := ⟨𝟙 _, Category.comp_id _⟩
  comp f g := ⟨f.1 ≫ g.1,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.1.post) g.2).trans f.2)⟩

variable (F b) in
/-- The operation. -/
def forget : OperationUnder F b ⥤ Operation F where
  obj x := x.operation
  map f := f.1

/-- The maps from an object before. -/
def precomp (f : b' ⟶ b) : OperationUnder F b ⥤ OperationUnder F b' where
  obj x := ⟨x.operation, f ≫ x.map⟩
  map h := ⟨h.1, (Category.assoc _ _ _).trans (congrArg (f ≫ ·) h.2)⟩

/-- Operations with compatible maps to their targets. -/
def lift {C : Type*} [Category C] (H : C ⥤ Operation F) (m : ∀ c, b ⟶ (H.obj c).tgt)
    (hm : ∀ {c c' : C} (f : c ⟶ c'), m c' ≫ (H.map f).post = m c) : C ⥤ OperationUnder F b where
  obj c := ⟨H.obj c, m c⟩
  map f := ⟨H.map f, hm f⟩
  map_id c := Subtype.ext (H.map_id c)
  map_comp f f' := Subtype.ext (H.map_comp f f')

/-- They depend on the operations and the maps alone. -/
theorem lift_congr {C : Type*} [Category C] {H : C ⥤ Operation F} {m m' : ∀ c, b ⟶ (H.obj c).tgt}
    (h : ∀ c, m c = m' c) (hm : ∀ {c c' : C} (f : c ⟶ c'), m' c' ≫ (H.map f).post = m' c) :
    lift H m (fun {c c'} f => (congrArg (· ≫ _) (h c')).trans ((hm f).trans (h c).symm)) =
      lift H m' hm := by
  obtain rfl : m = m' := funext h
  rfl

end OperationUnder

variable {π : O ⥤ FinPtd.{w}} (g : D ⥤ O) {W K : SSet.{w}} (ω : W ⟶ nerve (Operation π))

/-- The points over the images of operations with a map from an object to their target. -/
abbrev underPoints (b : D) : SSet.{w} :=
  pullback (nerveMap (OperationUnder.forget (g ⋙ π) b ⋙ Operation.along g π)) ω

namespace underPoints

variable {g} {b b' : D}

/-- Forgetting the map. -/
def toImage (b : D) : underPoints g ω b ⟶ imagePoints g ω :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (OperationUnder.forget (g ⋙ π) b)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- The maps from an object before. -/
def precomp (f : b' ⟶ b) : underPoints g ω b ⟶ underPoints g ω b' :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (OperationUnder.precomp f)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

end underPoints

variable {g ω} {ζ : imagePoints g ω ⟶ K} {P : (ULiftHom.{w} D)ᵒᵖ ⥤ SSet.{w}}
  {ε : P ⟶ (Functor.const _).obj K} {n : ℕ} {r : SimplexCategory}

variable (ζ ε) in
/-- Maps to the values of a diagram from the points over operations with a map to their target. -/
structure TargetPoints where
  /-- The maps. -/
  map (b : D) : underPoints g ω b ⟶ P.obj (op (ULiftHom.objUp b))
  precomp_map {b b' : D} (f : b' ⟶ b) : underPoints.precomp ω f ≫ map b' =
    map b ≫ P.map (ULiftHom.up.map f).op
  map_desc (b : D) : map b ≫ ε.app _ = underPoints.toImage ω b ≫ ζ

namespace TargetPoints

section Simplex

variable {σ : ComposableArrows D n} (F : ComposableArrows (SubOperation π (σ ⋙ g)) r.len)

/-- The levels of a chain of parts. -/
def levels : Fin (r.len + 1) ⥤ Fin (n + 1) where
  obj i := (F.obj i).level
  map f := homOfLE (F.map f).level_le

/-- The level of the last part is not after the targets. -/
theorem level_le_last (i : Fin (r.len + 1)) : (F.obj (Fin.last r.len)).level ≤ (F.obj i).last :=
  (F.obj _).le_last.trans (F.map (homOfLE (Fin.le_last i))).last_le

/-- The operations of a chain of parts, under the level of the last part. -/
def underChain : ComposableArrows (OperationUnder (g ⋙ π) (σ.obj (F.obj (Fin.last r.len)).level))
    r.len :=
  OperationUnder.lift (F ⋙ imageParts g σ ⋙ SubOperation.toOperation σ)
    (fun i => σ.map (homOfLE (level_le_last F i))) fun _ => SubOperation.map_map _ _

variable {F} {z : SSet.stdSimplex.obj r ⟶ partPoints ω (σ ⋙ g)}
  (hF : z ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm F)

/-- The points over a chain of parts, under the level of the last part. -/
def underSimplex :
    SSet.stdSimplex.obj r ⟶ underPoints g ω (σ.obj (F.obj (Fin.last r.len)).level) :=
  pullback.lift (SSet.yonedaEquiv.symm (underChain F)) (z ≫ pullback.snd _ _) (by
    refine Eq.trans ?_ ((congrArg (· ≫ nerveMap (SubOperation.toOperation (σ ⋙ g))) hF).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm)))
    exact (SSet.yonedaEquiv_symm_comp (X := nerve _) (underChain F) _).trans
      (SSet.yonedaEquiv_symm_comp (X := nerve _) F
        (nerveMap (SubOperation.toOperation (σ ⋙ g)))).symm)

/-- They are points of the images. -/
theorem underSimplex_toImage :
    underSimplex hF ≫ underPoints.toImage ω _ = z ≫ toImagePoints ω σ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (underSimplex hF ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (pullback.lift_fst _ _ _)).trans ?_)))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (z ≫ ·)
      (pullback.lift_fst _ _ _))).symm
    refine Eq.trans ?_ ((congrArg (· ≫ nerveMap (imageParts g σ ⋙ SubOperation.toOperation σ))
      hF).symm.trans (Category.assoc _ _ _))
    exact (SSet.yonedaEquiv_symm_comp (X := nerve _) (underChain F) _).trans
      (SSet.yonedaEquiv_symm_comp (X := nerve _) F
        (nerveMap (imageParts g σ ⋙ SubOperation.toOperation σ))).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (underSimplex hF ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (z ≫ ·) (pullback.lift_snd _ _ _))).symm))

/-- The level of the last part of a face is not after that of the last part. -/
theorem level_face_le {r' : SimplexCategory} (θ : r' ⟶ r) :
    (F.obj (θ.toOrderHom (Fin.last r'.len))).level ≤ (F.obj (Fin.last r.len)).level :=
  (F.map (homOfLE (Fin.le_last _))).level_le

/-- **Faces** have the points of the simplex, under an earlier level. -/
theorem underSimplex_face {r' : SimplexCategory} (θ : r' ⟶ r)
    (hF' : (SSet.stdSimplex.map θ ≫ z) ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm (F.whiskerLeft θ.toOrderHom.monotone.functor)) :
    SSet.stdSimplex.map θ ≫ underSimplex hF ≫
      underPoints.precomp ω (σ.map (homOfLE (level_face_le θ))) = underSimplex hF' := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (SSet.stdSimplex.map θ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (underSimplex hF ≫ ·)
        (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (pullback.lift_fst _ _ _)))))).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    refine (congrArg (SSet.stdSimplex.map θ ≫ ·)
      (SSet.yonedaEquiv_symm_comp (X := nerve _) (underChain F) _)).trans ?_
    refine (SSet.yonedaEquiv_symm_naturality_left (X := nerve _) θ _).trans
      (congrArg SSet.yonedaEquiv.symm ?_)
    exact OperationUnder.lift_congr (H := F.whiskerLeft θ.toOrderHom.monotone.functor ⋙
      imageParts g σ ⋙ SubOperation.toOperation σ) (fun _ => SubOperation.map_map _ _)
        fun _ => SubOperation.map_map _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (SSet.stdSimplex.map θ ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (underSimplex hF ≫ ·)
        (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (pullback.lift_snd _ _ _).symm

end Simplex

section Restrict

variable {l : ℕ} {σ : ComposableArrows D n} (τ : Fin (l + 1) →o Fin (n + 1))
  {F : ComposableArrows (SubOperation π (σ.whiskerLeft τ.monotone.functor ⋙ g)) r.len}
  {z : SSet.stdSimplex.obj r ⟶ partPoints ω (σ.whiskerLeft τ.monotone.functor ⋙ g)}
  (hF : z ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm F)

/-- **Restricted chains.** -/
theorem underSimplex_restrict
    (hF' : (z ≫ partPoints.restrict ω (σ ⋙ g) τ) ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm (F ⋙ SubOperation.restrict (σ ⋙ g) τ)) :
    underSimplex hF' = underSimplex hF := by
  refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm) ?_
  refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
  exact (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (pullback.lift_snd _ _ _))

end Restrict

variable (Λ : TargetPoints ζ ε)

section Replacement

variable {σ : ComposableArrows D n} {F F' : ComposableArrows (SubOperation π (σ ⋙ g)) r.len}
  {z z' : SSet.stdSimplex.obj r ⟶ partPoints ω (σ ⋙ g)}

/-- The points over a chain of parts at their levels. -/
def partSimplex (hF : z ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm F) : ReplacementSimplex P r where
  chain := levels F ⋙ liftChain σ
  value := SSet.yonedaEquiv (underSimplex hF ≫ Λ.map _)

/-- They depend on the points alone. -/
theorem partSimplex_congr (hz : z = z') (hF : z ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm F)
    (hF' : z' ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm F') :
    Λ.partSimplex hF = Λ.partSimplex hF' := by
  subst hz
  obtain rfl : F = F' := SSet.yonedaEquiv.symm.injective (hF.symm.trans hF')
  rfl

/-- Faces. -/
theorem partSimplex_face (hF : z ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm F)
    {r' : SimplexCategory} (θ : r' ⟶ r)
    (hF' : (SSet.stdSimplex.map θ ≫ z) ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm (F.whiskerLeft θ.toOrderHom.monotone.functor)) :
    (Λ.partSimplex hF).face θ = Λ.partSimplex hF' := by
  refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
  let f := σ.map (homOfLE (level_face_le (F := F) θ))
  refine (congrArg ((P.map (ULiftHom.up.map f).op).app _)
    (SSet.yonedaEquiv_naturality θ (underSimplex hF ≫ Λ.map _))).trans ?_
  refine (SSet.yonedaEquiv_comp _ (P.map (ULiftHom.up.map f).op)).symm.trans
    (congrArg SSet.yonedaEquiv ?_)
  refine Eq.trans ?_ (congrArg (· ≫ Λ.map _) (underSimplex_face hF θ hF'))
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (SSet.stdSimplex.map θ ≫ ·) ?_)
    (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).trans ((congrArg (underSimplex hF ≫ ·)
    (Λ.precomp_map f).symm).trans (Category.assoc _ _ _).symm)

/-- The parts of a point over the parts of a chain. -/
theorem parts_eq {s : SimplexCategoryᵒᵖ} (x : (partPoints ω (σ ⋙ g)).obj s) :
    (SSet.yonedaEquiv.symm x : SSet.stdSimplex.obj s.unop ⟶ _) ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm
        ((pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ g))) ω).app s x) :=
  SSet.yonedaEquiv_symm_comp _ _

variable (σ) in
/-- **The points over the parts of a chain**, at their levels. -/
def toReplacement : partPoints ω (σ ⋙ g) ⟶ replacement P where
  app r := ↾fun x => Λ.partSimplex (parts_eq x)
  naturality {r r'} θ := ConcreteCategory.hom_ext _ _ fun x => by
    have h := parts_eq x
    have hF : (SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x) ≫ pullback.fst _ _ =
        SSet.yonedaEquiv.symm (((pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ g))) ω).app
          r x : ComposableArrows (SubOperation π (σ ⋙ g)) r.unop.len).whiskerLeft
            θ.unop.toOrderHom.monotone.functor) :=
      (Category.assoc _ _ _).trans ((congrArg (SSet.stdSimplex.map θ.unop ≫ ·) h).trans
        (SSet.yonedaEquiv_symm_naturality_left (X := nerve _) θ.unop _))
    exact (Λ.partSimplex_congr (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm _ hF).trans
      (Λ.partSimplex_face h θ.unop hF).symm

end Replacement

/-- They are natural in the chain. -/
private theorem restrict_toReplacement {r r' : SimplexCategory} (θ : r ⟶ r')
    (σ : ComposableArrows D r'.len) :
    partPoints.restrict ω (σ ⋙ g) θ.toOrderHom ≫ Λ.toReplacement σ =
      Λ.toReplacement (σ.whiskerLeft θ.toOrderHom.monotone.functor) := by
  refine SSet.hom_ext fun s => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h := parts_eq (σ := σ.whiskerLeft θ.toOrderHom.monotone.functor) x
  have hF : (SSet.yonedaEquiv.symm x ≫ partPoints.restrict ω (σ ⋙ g) θ.toOrderHom) ≫
      pullback.fst _ _ = SSet.yonedaEquiv.symm (((pullback.fst (nerveMap
        (SubOperation.toOperation _)) ω).app s x : ComposableArrows _ s.unop.len) ⋙
          SubOperation.restrict (σ ⋙ g) θ.toOrderHom) := by
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.yonedaEquiv.symm x ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ nerveMap (SubOperation.restrict (σ ⋙ g) θ.toOrderHom)) h).trans
      (SSet.yonedaEquiv_symm_comp (X := nerve _) _ (nerveMap _))
  refine (Λ.partSimplex_congr (SSet.yonedaEquiv_symm_comp x _).symm _ hF).trans ?_
  exact ReplacementSimplex.ext rfl (heq_of_eq (congrArg (fun u => SSet.yonedaEquiv (u ≫ Λ.map _))
    (underSimplex_restrict θ.toOrderHom h hF)))

/-- They are points over the base. -/
private theorem toReplacement_desc (σ : ComposableArrows D n) :
    Λ.toReplacement σ ≫ replacement.desc ε = toImagePoints ω σ ≫ ζ := by
  refine SSet.hom_ext fun s => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h := (congrArg (underSimplex (parts_eq x) ≫ ·) (Λ.map_desc _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ζ)
      (underSimplex_toImage (parts_eq x))).trans (Category.assoc _ _ _)))
  refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans h)).trans
    ((SSet.yonedaEquiv_comp _ (toImagePoints ω σ ≫ ζ)).trans ?_)
  exact congrArg ((toImagePoints ω σ ≫ ζ).app s) (SSet.yonedaEquiv.apply_symm_apply x)

/-- **Points over operations with a map to their target are labelled.** -/
def labelledPoints : LabelledPoints ζ ε where
  map σ := Λ.toReplacement σ
  map_proj _ := rfl
  restrict_map θ σ := Λ.restrict_toReplacement θ σ
  map_desc σ := Λ.toReplacement_desc σ

end TargetPoints

end FurtherNotions

end
