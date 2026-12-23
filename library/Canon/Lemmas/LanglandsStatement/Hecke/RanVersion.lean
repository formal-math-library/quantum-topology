import Canon.ClassicalLanglands.BunStack
import Canon.DerivedGeometry.RanFunctor
import Canon.LanglandsStatement.Hecke.Stack
import Canon.RingTheory.ReducedQuotient
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# The Ran version of the Hecke stack

A point over an algebra `R` of the Ran version of the Hecke stack is a non-empty finite set of
points of `X` over the reduced quotient of `R`, two `G`-torsors on `X_R` and an isomorphism of
these off the graphs of the set.

## Main definitions

* `LanglandsStatement.ranHeckeStack X G`: the Ran version of the Hecke stack.
* `LanglandsStatement.ranHeckeFirst`, `LanglandsStatement.ranHeckeSecond`: its maps to bundles.
* `LanglandsStatement.ranHeckePoints`: its map to the Ran space `LanglandsStatement.ranStack X`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry

namespace LanglandsStatement

section Points

variable {k : CommRingCat.{u}}

/-- The spectrum of the reduced quotient of an algebra. -/
abbrev redSpec (R : CommAlgCat.{u} k) : Over (Spec k) :=
  (algSpec k).obj (op ((CommAlgCat.nilradicalReduction k).obj R))

/-- Its inclusion in the spectrum. -/
abbrev redSpecι (R : CommAlgCat.{u} k) : redSpec R ⟶ (algSpec k).obj (op R) :=
  (algSpec k).map ((CommAlgCat.toReduction k).app R).op

instance (R : CommAlgCat.{u} k) : IsClosedImmersion (redSpecι R).left :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mkₐ k (nilradical R)).toRingHom)
    (Ideal.Quotient.mkₐ_surjective k (nilradical R))

instance (R : CommAlgCat.{u} k) : Surjective (redSpecι R).left :=
  ⟨(PrimeSpectrum.isHomeomorph_comap (Ideal.Quotient.mkₐ k (nilradical R)).toRingHom
    (fun x => ⟨1, one_pos, (Ideal.Quotient.mkₐ_surjective k (nilradical R) x).imp
      fun _ h => h.trans (pow_one x).symm⟩)
    fun _ ha => mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 ha)).surjective⟩

variable (X G : Over (Spec k))

/-- The points of the Ran space of `X` over algebras: the non-empty finite sets of points of `X`
over the reduced quotient. -/
abbrev ranPoints : CommAlgCat.{u} k ⥤ Type u :=
  CommAlgCat.nilradicalReduction k ⋙ finiteSubsets ((algSpec k).rightOp ⋙ yoneda.obj X)

/-- A property of morphisms that is stable under composition and base change passes to products
with `X`. -/
theorem whiskerLeft_mem {P : MorphismProperty Scheme.{u}} [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] {S T : Over (Spec k)} {f : S ⟶ T} (h : P f.left) :
    P (X ◁ f).left :=
  MorphismProperty.pullbackMap (P.id_mem X.left) h (Category.id_comp _).symm (Over.w f).symm

instance (R : CommAlgCat.{u} k) : IsClosedImmersion (X ◁ redSpecι R).left :=
  whiskerLeft_mem X (P := @IsClosedImmersion) inferInstance

instance (R : CommAlgCat.{u} k) : Surjective (X ◁ redSpecι R).left :=
  whiskerLeft_mem X (P := @Surjective) inferInstance

variable {X} {R R' : CommAlgCat.{u} k}

/-- The graph of a point of `X` over the reduced quotient, as a map to `X_R`. -/
abbrev redGraph (x : redSpec R ⟶ X) : redSpec R ⟶ X ⊗ (algSpec k).obj (op R) :=
  lift x (redSpecι R)

/-- A point of `X` over the reduced quotient passes through the image of a point exactly when its
graph does. -/
theorem mem_range_redGraph (x : redSpec R ⟶ X) (y : (X ⊗ redSpec R).left) :
    (X ◁ redSpecι R).left y ∈ Set.range (redGraph x).left ↔
      y ∈ Set.range (lift x (𝟙 _) : redSpec R ⟶ X ⊗ redSpec R).left := by
  have h : redGraph x = lift x (𝟙 _) ≫ X ◁ redSpecι R := by simp
  rw [h, Over.comp_left]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, (X ◁ redSpecι R).left.isClosedEmbedding.injective hs⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩

/-- The inclusions of the reduced spectra are natural. -/
theorem redSpecι_naturality (f : R ⟶ R') : redSpecι R' ≫ (algSpec k).map f.op =
    (algSpec k).map ((CommAlgCat.nilradicalReduction k).map f).op ≫ redSpecι R :=
  ((algSpec k).map_comp _ _).symm.trans ((congrArg (fun g : R ⟶ _ => (algSpec k).map g.op)
    ((CommAlgCat.toReduction k).naturality f)).trans ((algSpec k).map_comp _ _))

/-- The graphs pull back to those of the composed points. -/
theorem mem_range_redGraph_map (f : R ⟶ R') (x : redSpec R ⟶ X)
    (y : (X ⊗ (algSpec k).obj (op R')).left) :
    (X ◁ (algSpec k).map f.op).left y ∈ Set.range (redGraph x).left ↔
      y ∈ Set.range (redGraph
        ((algSpec k).map ((CommAlgCat.nilradicalReduction k).map f).op ≫ x)).left := by
  obtain ⟨y, rfl⟩ := (X ◁ redSpecι R').left.surjective y
  have h : (X ◁ redSpecι R').left ≫ (X ◁ (algSpec k).map f.op).left =
      (X ◁ (algSpec k).map ((CommAlgCat.nilradicalReduction k).map f).op).left ≫
        (X ◁ redSpecι R).left := by
    rw [← Over.comp_left, ← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, redSpecι_naturality]
  rw [mem_range_redGraph, ← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, mem_range_redGraph]
  exact (Set.ext_iff.1 (range_graph_comp (X := X)
    ((algSpec k).map ((CommAlgCat.nilradicalReduction k).map f).op) x) y).symm

variable [IsSeparated X.hom]

instance (x : redSpec R ⟶ X) : IsClosedImmersion (redGraph x).left :=
  have h : (redGraph x).left ≫ (snd X ((algSpec k).obj (op R))).left = (redSpecι R).left := by
    rw [← Over.comp_left, lift_snd]
  have : IsClosedImmersion ((redGraph x).left ≫ (snd X ((algSpec k).obj (op R))).left) :=
    h ▸ inferInstance
  have : IsSeparated (snd X ((algSpec k).obj (op R))).left :=
    inferInstanceAs (IsSeparated (pullback.snd X.hom ((algSpec k).obj (op R)).hom))
  IsClosedImmersion.of_comp _ (snd X ((algSpec k).obj (op R))).left

/-- The open complement of the graphs of a point of the Ran space. -/
def ranOffOpens (T : (ranPoints X).obj R) : (X ⊗ (algSpec k).obj (op R)).left.Opens where
  carrier := {y | ∀ x : redSpec R ⟶ X, x ∈ T.1 → y ∉ Set.range (redGraph x).left}
  is_open' := by
    have h : {y | ∀ x : redSpec R ⟶ X, x ∈ T.1 → y ∉ Set.range (redGraph x).left} =
        (⋃ x : redSpec R ⟶ X, ⋃ _ : x ∈ T.1, Set.range (redGraph x).left)ᶜ := by
      ext
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    rw [h]
    exact (T.2.1.isClosed_biUnion fun (x : redSpec R ⟶ X) _ =>
      (redGraph x).left.isClosedEmbedding.isClosed_range).isOpen_compl

/-- The complement of the graphs as a scheme over the base. -/
def ranOff (T : (ranPoints X).obj R) : Over (Spec k) :=
  Over.mk ((ranOffOpens T).ι ≫ (X ⊗ (algSpec k).obj (op R)).hom)

/-- The inclusion of the complement of the graphs in `X_R`. -/
def ranOffι (T : (ranPoints X).obj R) : ranOff T ⟶ X ⊗ (algSpec k).obj (op R) :=
  Over.homMk (ranOffOpens T).ι rfl

instance (T : (ranPoints X).obj R) : Mono (ranOffι T) :=
  have : Mono (ranOffι T).left := inferInstanceAs (Mono (ranOffOpens T).ι)
  Over.mono_of_mono_left _

/-- The complements of the graphs pull back. -/
theorem ranOffOpens_map (f : R ⟶ R') (T : (ranPoints X).obj R) :
    (X ◁ (algSpec k).map f.op).left ⁻¹ᵁ ranOffOpens T = ranOffOpens ((ranPoints X).map f T) := by
  ext y
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ hy
    exact h x hx ((mem_range_redGraph_map f x y).2 hy)
  · exact fun h x hx hy => h _ ⟨x, hx, rfl⟩ ((mem_range_redGraph_map f x y).1 hy)

/-- The map of complements over a map of algebras. -/
def ranOffMap (f : R ⟶ R') {T : (ranPoints X).obj R} {T' : (ranPoints X).obj R'}
    (h : T' = (ranPoints X).map f T) : ranOff T' ⟶ ranOff T :=
  Over.homMk ((X ◁ (algSpec k).map f.op).left.resLE (ranOffOpens T) (ranOffOpens T')
    (h ▸ (ranOffOpens_map f T).ge)) (by
      change _ ≫ (ranOffOpens T).ι ≫ _ = (ranOffOpens T').ι ≫ _
      rw [Scheme.Hom.resLE_comp_ι_assoc, Over.w])

@[reassoc]
theorem ranOffMap_ι (f : R ⟶ R') {T : (ranPoints X).obj R} {T' : (ranPoints X).obj R'}
    (h : T' = (ranPoints X).map f T) :
    ranOffMap f h ≫ ranOffι T = ranOffι T' ≫ X ◁ (algSpec k).map f.op :=
  Over.OverMorphism.ext (Scheme.Hom.resLE_comp_ι _ _)

end Points

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G] [IsSeparated X.hom]

/-- A point of the Ran version of the Hecke stack over an algebra `R`: a non-empty finite set of
points of `X` over the reduced quotient of `R`, two torsors on `X_R` and an isomorphism of these off
the graphs. -/
structure RanHeckePoint : Type (u + 1) where
  /-- The algebra over which the point is defined. -/
  algebra : CommAlgCat.{u} k
  /-- The finite set of points of the curve. -/
  points : (ranPoints X).obj algebra
  /-- The first torsor. -/
  source : SchemeTorsor G (X ⊗ (algSpec k).obj (op algebra))
  /-- The second torsor. -/
  target : SchemeTorsor G (X ⊗ (algSpec k).obj (op algebra))
  /-- The isomorphism off the graphs. -/
  modification : source.pullback (ranOffι points) ≅ target.pullback (ranOffι points)

namespace RanHeckePoint

variable {X G}

/-- A morphism of points over a map of algebras: cartesian maps of the torsors that commute with
the isomorphisms off the graphs. -/
structure Hom (A C : RanHeckePoint X G) where
  /-- The map of algebras. -/
  map : A.algebra ⟶ C.algebra
  points_eq : C.points = (ranPoints X).map map A.points
  /-- The map of the first torsors. -/
  source : SchemeTorsor.MapOver (X ◁ (algSpec k).map map.op) C.source A.source
  /-- The map of the second torsors. -/
  target : SchemeTorsor.MapOver (X ◁ (algSpec k).map map.op) C.target A.target
  modification_comm :
    C.modification.hom.hom ≫ C.target.pullbackFst (ranOffι C.points) ≫ target.hom =
      (source.restrict (ranOffMap map points_eq) (ranOffMap_ι map points_eq)).hom ≫
        A.modification.hom.hom ≫ A.target.pullbackFst (ranOffι A.points)

/-- A morphism is determined by its three maps. -/
theorem Hom.ext {A C : RanHeckePoint X G} {m n : Hom A C} (h : m.map = n.map)
    (hs : m.source.hom = n.source.hom) (ht : m.target.hom = n.target.hom) : m = n := by
  obtain ⟨f, pf, S, T, w⟩ := m
  obtain ⟨f', pf', S', T', w'⟩ := n
  obtain rfl : f = f' := h
  obtain rfl : S = S' := SchemeTorsor.MapOver.ext hs
  obtain rfl : T = T' := SchemeTorsor.MapOver.ext ht
  rfl

/-- Restriction along the identity of a point of the Ran space is the identity. -/
theorem restrict_idMap {R : CommAlgCat.{u} k} {T : (ranPoints X).obj R}
    (P : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))) (h : T = (ranPoints X).map (𝟙 R) T)
    (hf : X ◁ (algSpec k).map (𝟙 R).op = 𝟙 _) :
    ((SchemeTorsor.MapOver.idMap P hf).restrict (ranOffMap (𝟙 R) h) (ranOffMap_ι _ _)).hom =
      𝟙 _ := by
  have e : ranOffMap (𝟙 R) h = 𝟙 _ := by
    rw [← cancel_mono (ranOffι T), ranOffMap_ι, hf, Category.comp_id, Category.id_comp]
  apply (P.isPullback_pullbackFst _).hom_ext
  · rw [SchemeTorsor.MapOver.restrict_hom_fst]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [SchemeTorsor.MapOver.restrict_hom_proj, e, Category.comp_id, Category.id_comp]

/-- The restrictions over a composite of maps of algebras compose. -/
theorem restrict_compOver {R S S' : CommAlgCat.{u} k} {f : R ⟶ S} {g : S ⟶ S'}
    {T : (ranPoints X).obj R} {T' : (ranPoints X).obj S} {T'' : (ranPoints X).obj S'}
    {P : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))}
    {Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op S))}
    {Q' : SchemeTorsor G (X ⊗ (algSpec k).obj (op S'))}
    (m : SchemeTorsor.MapOver (X ◁ (algSpec k).map f.op) Q P)
    (n : SchemeTorsor.MapOver (X ◁ (algSpec k).map g.op) Q' Q)
    (h : T' = (ranPoints X).map f T) (h' : T'' = (ranPoints X).map g T')
    {e : R ⟶ S'} (h'' : T'' = (ranPoints X).map e T)
    (w : (X ◁ (algSpec k).map g.op) ≫ (X ◁ (algSpec k).map f.op) = X ◁ (algSpec k).map e.op) :
    ((n.compOver m w).restrict (ranOffMap e h'') (ranOffMap_ι _ _)).hom =
      (n.restrict (ranOffMap g h') (ranOffMap_ι _ _)).hom ≫
        (m.restrict (ranOffMap f h) (ranOffMap_ι _ _)).hom :=
  SchemeTorsor.MapOver.restrict_compOver n m w _ _ _
    (by rw [← cancel_mono (ranOffι T), Category.assoc, ranOffMap_ι, ranOffMap_ι_assoc,
      ranOffMap_ι, w]) _ _ _

instance category : Category.{u} (RanHeckePoint X G) where
  Hom := Hom
  id A :=
    { map := 𝟙 A.algebra
      points_eq := by simp
      source := .idMap A.source (by simp)
      target := .idMap A.target (by simp)
      modification_comm := by
        rw [restrict_idMap, Category.id_comp]
        exact congrArg (_ ≫ ·) (Category.comp_id _) }
  comp m n :=
    { map := m.map ≫ n.map
      points_eq := by rw [n.points_eq, m.points_eq, Functor.map_comp]; rfl
      source := n.source.compOver m.source (by simp)
      target := n.target.compOver m.target (by simp)
      modification_comm := by
        rw [restrict_compOver m.source n.source m.points_eq n.points_eq]
        refine Eq.trans ?_ ((congrArg (_ ≫ ·) m.modification_comm).trans
          (Category.assoc _ _ _).symm)
        exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) n.modification_comm).trans (by simp only [Category.assoc]))) }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm
    (Category.assoc _ _ _).symm

variable (X G) in
/-- The algebra under a point. -/
def toAlgebra : RanHeckePoint X G ⥤ CommAlgCat.{u} k where
  obj A := A.algebra
  map m := m.map
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The point obtained by pushing a point forward along a map of algebras. -/
def push (A : RanHeckePoint X G) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    RanHeckePoint X G where
  algebra := R
  points := (ranPoints X).map f A.points
  source := A.source.pullback (X ◁ (algSpec k).map f.op)
  target := A.target.pullback (X ◁ (algSpec k).map f.op)
  modification := (SchemeTorsor.MapOver.ofPullback A.source _).pullIso
    (SchemeTorsor.MapOver.ofPullback A.target _) (ranOffMap f rfl) (ranOffMap_ι _ _) A.modification

/-- The morphism from a point to its push forward. -/
def toPush (A : RanHeckePoint X G) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) : A ⟶ A.push f where
  map := f
  points_eq := rfl
  source := .ofPullback _ _
  target := .ofPullback _ _
  modification_comm := SchemeTorsor.MapOver.pullIso_hom_fst _ _ _ _ _

theorem isStronglyCocartesian {A C : RanHeckePoint X G} (m : A ⟶ C) :
    (toAlgebra X G).IsStronglyCocartesian ((toAlgebra X G).map m) m :=
  ClassicalPrestack.isStronglyCocartesian_of_unique _ m
    fun {D} (g : C.algebra ⟶ D.algebra) n h => by
    replace h : n.map = m.map ≫ g := h
    have hp : D.points = (ranPoints X).map g C.points := by
      rw [n.points_eq, m.points_eq, h, Functor.map_comp]
      rfl
    have hw : (X ◁ (algSpec k).map g.op) ≫ X ◁ (algSpec k).map m.map.op =
        X ◁ (algSpec k).map n.map.op := by simp [h]
    let χs := m.source.lift n.source _ hw
    let χt := m.target.lift n.target _ hw
    have hs : χs.compOver m.source hw = n.source :=
      SchemeTorsor.MapOver.ext (SchemeTorsor.MapOver.lift_hom_fst _ _ _ _)
    have hr := restrict_compOver m.source χs m.points_eq hp n.points_eq hw
    rw [hs] at hr
    refine ⟨⟨g, hp, χs, χt, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
    · apply m.target.isPullback.hom_ext
      · simp only [Category.assoc, χt, SchemeTorsor.MapOver.lift_hom_fst]
        rw [n.modification_comm, hr, Category.assoc]
        exact congrArg (_ ≫ ·) m.modification_comm.symm
      · simp only [Category.assoc, χt.isPullback.w, SchemeTorsor.pullbackFst_proj_assoc,
          SchemeTorsor.pullbackFst_proj, SchemeTorsor.Hom.hom_proj_assoc,
          SchemeTorsor.MapOver.restrict_hom_proj_assoc, ranOffMap_ι]
    · exact Hom.ext h.symm (SchemeTorsor.MapOver.lift_hom_fst m.source n.source _ hw)
        (SchemeTorsor.MapOver.lift_hom_fst m.target n.target _ hw)
    · rintro χ ⟨hχ, hc⟩
      replace hχ : χ.map = g := hχ
      refine Hom.ext hχ (m.source.isPullback.hom_ext ?_ ?_) (m.target.isPullback.hom_ext ?_ ?_)
      · exact (congrArg (fun z => z.source.hom) hc).trans
          (SchemeTorsor.MapOver.lift_hom_fst m.source n.source _ hw).symm
      · rw [χ.source.isPullback.w, χs.isPullback.w]
        simp only [hχ]
      · exact (congrArg (fun z => z.target.hom) hc).trans
          (SchemeTorsor.MapOver.lift_hom_fst m.target n.target _ hw).symm
      · rw [χ.target.isPullback.w, χt.isPullback.w]
        simp only [hχ]

end RanHeckePoint

/-- The Ran version of the Hecke stack, as a prestack in groupoids on algebras. -/
def ranHeckeStack : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (RanHeckePoint.toAlgebra X G)
  exists_lift A _ f :=
    ⟨A.push f, A.toPush f, IsHomLift.map (RanHeckePoint.toAlgebra X G) (A.toPush f)⟩
  isStronglyCocartesian m := RanHeckePoint.isStronglyCocartesian m

/-- The map of the Ran version of the Hecke stack to bundles that forgets all but the first one. -/
def ranHeckeFirst : (ranHeckeStack X G).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory where
  obj A := ⟨A.algebra, A.source⟩
  map m := ⟨m.map, m.source⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The map of the Ran version of the Hecke stack to bundles that forgets all but the second one. -/
def ranHeckeSecond : (ranHeckeStack X G).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory where
  obj A := ⟨A.algebra, A.target⟩
  map m := ⟨m.map, m.target⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The Ran space of `X`, as a prestack on algebras. -/
abbrev ranStack (X : Over (Spec k)) : ClassicalPrestack k :=
  .ofFunctor (ranPoints X)

/-- The projection of the Ran version of the Hecke stack to the Ran space. -/
def ranHeckePoints : (ranHeckeStack X G).toBasedCategory ⥤ᵇ (ranStack X).toBasedCategory where
  obj A := ⟨A.algebra, A.points⟩
  map m := ⟨m.map, m.points_eq.symm⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl
  w := rfl

end LanglandsStatement

end
