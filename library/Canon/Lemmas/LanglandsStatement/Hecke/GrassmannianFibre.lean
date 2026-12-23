import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints

/-!
# The fibres of the Hecke stack are affine Grassmannians

A modification of the trivial bundle at a tuple of points is a torsor with a section off their
graphs.  So the isomorphism classes of the fibre of the Hecke stack over the trivial bundle are the
points of the Beilinson–Drinfeld Grassmannian.

## Main results

* `LanglandsStatement.GrassmannianFibre.full_toGrassmannian`, `essSurj_toGrassmannian`: the map of
  the fibre to the Grassmannian is full and essentially surjective.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands AlgebraicGeometry.BeilinsonDrinfeld
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace LanglandsStatement.GrassmannianFibre

section Torsors

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' U U' : Over B} {P Q : SchemeTorsor G Y}
  {P' Q' : SchemeTorsor G Y'} {j : U ⟶ Y} {j' : U' ⟶ Y'}

/-- The inverse image of a section along a map of torsors. -/
def pullSection {f : Y' ⟶ Y} (e : MapOver f P' P) {s : Y ⟶ P.tot} (hs : s ≫ P.proj = 𝟙 Y) :
    Y' ⟶ P'.tot :=
  e.isPullback.lift (f ≫ s) (𝟙 Y')
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

theorem pullSection_hom {f : Y' ⟶ Y} (e : MapOver f P' P) {s : Y ⟶ P.tot}
    (hs : s ≫ P.proj = 𝟙 Y) : pullSection e hs ≫ e.hom = f ≫ s :=
  e.isPullback.lift_fst _ _ _

theorem pullSection_proj {f : Y' ⟶ Y} (e : MapOver f P' P) {s : Y ⟶ P.tot}
    (hs : s ≫ P.proj = 𝟙 Y) : pullSection e hs ≫ P'.proj = 𝟙 Y' :=
  e.isPullback.lift_snd _ _ _

theorem pullSection_comp {Y'' : Over B} {P'' : SchemeTorsor G Y''} {f : Y' ⟶ Y} {f' : Y'' ⟶ Y}
    {g : Y'' ⟶ Y'} (a : MapOver f P' P) (c : MapOver f' P'' P) (p : MapOver g P'' P')
    (h : p.hom ≫ a.hom = c.hom) (hf : g ≫ f = f') {s : Y ⟶ P.tot} (hs : s ≫ P.proj = 𝟙 Y) :
    pullSection c hs ≫ p.hom = g ≫ pullSection a hs := by
  refine a.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, h, pullSection_hom, Category.assoc, pullSection_hom, ← hf, Category.assoc]
  · rw [Category.assoc, p.isPullback.w, ← Category.assoc, pullSection_proj, Category.assoc,
      pullSection_proj, Category.id_comp, Category.comp_id]

/-- The section that a modification of a torsor with a section gives on its part. -/
def modified (β : P.pullback j ≅ Q.pullback j) {s : Y ⟶ P.tot} (hs : s ≫ P.proj = 𝟙 Y) :
    TrivialisedTorsor G j where
  torsor := Q
  triv := pullSection (MapOver.ofPullback P j) hs ≫ β.hom.hom ≫ Q.pullbackFst j
  triv_proj := by
    rw [Category.assoc, Category.assoc, SchemeTorsor.pullbackFst_proj,
      SchemeTorsor.Hom.hom_proj_assoc, ← Category.assoc, pullSection_proj, Category.id_comp]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- Maps of torsors with a section are determined by its image. -/
theorem hom_eq_of_section {f f' : Y' ⟶ Y} {m : MapOver f P' P} {m' : MapOver f' P' P}
    {s : Y' ⟶ P'.tot} (hs : s ≫ P'.proj = 𝟙 Y') (h : s ≫ m.hom = s ≫ m'.hom) :
    m.hom = m'.hom := by
  let e : MapOver (𝟙 Y') (SchemeTorsor.trivial G Y') P' := P'.ofPoint s hs
  have : IsIso e.hom := e.isPullback.isIso_fst_of_isIso
  have hu : lift (𝟙 Y') (1 : Y' ⟶ G) ≫ e.hom = s := P'.unit_ofPoint s hs
  exact (cancel_epi e.hom).1 (SchemeTorsor.eq_of_unit_comp_eq P
    (m := e.compOver m (Category.id_comp _)) (m' := e.compOver m' (Category.id_comp _))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.hom) hu).trans (h.trans
      ((congrArg (· ≫ m'.hom) hu).symm.trans (Category.assoc _ _ _))))))

/-- Every torsor with a section on a part is a modification of a torsor with a section. -/
theorem exists_modified_eq {s : Y ⟶ P.tot} (hs : s ≫ P.proj = 𝟙 Y) (b : TrivialisedTorsor G j) :
    ∃ β : P.pullback j ≅ b.torsor.pullback j, (modified β hs).triv = b.triv := by
  let σ := pullSection (MapOver.ofPullback P j) hs
  have hσ : σ ≫ (P.pullback j).proj = 𝟙 U := pullSection_proj _ _
  let τ : U ⟶ (b.torsor.pullback j).tot := (b.torsor.isPullback_pullbackFst j).lift b.triv (𝟙 U)
    (by rw [b.triv_proj, Category.id_comp])
  have hτ : τ ≫ (b.torsor.pullback j).proj = 𝟙 U := IsPullback.lift_snd _ _ _ _
  let e := ((P.pullback j).ofPoint σ hσ).toIso rfl
  let e' := ((b.torsor.pullback j).ofPoint τ hτ).toIso rfl
  have h : σ ≫ (e.symm ≪≫ e').hom.hom = τ := by
    refine (congrArg (· ≫ (e.inv ≫ e'.hom).hom) ((P.pullback j).unit_ofPoint σ hσ)).symm.trans ?_
    refine Eq.trans ?_ ((b.torsor.pullback j).unit_ofPoint τ hτ)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact congrArg SchemeTorsor.Hom.hom (e.hom_inv_id_assoc e'.hom)
  refine ⟨e.symm ≪≫ e', (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)⟩
  exact IsPullback.lift_fst _ _ _ _

variable {f : Y' ⟶ Y} (p : MapOver f P' P) (q : MapOver f Q' Q) {g : U' ⟶ U} (w : g ≫ j = j' ≫ f)
  {β : P.pullback j ≅ Q.pullback j} {β' : P'.pullback j' ≅ Q'.pullback j'} {s : Y ⟶ P.tot}
  {s' : Y' ⟶ P'.tot} (hs : s ≫ P.proj = 𝟙 Y) (hs' : s' ≫ P'.proj = 𝟙 Y') (h : s' ≫ p.hom = f ≫ s)
include h

/-- Maps of torsors commute with modifications exactly when they carry the sections off the graphs
to each other. -/
theorem comm_iff : β'.hom.hom ≫ Q'.pullbackFst j' ≫ q.hom =
      (p.restrict g w).hom ≫ β.hom.hom ≫ Q.pullbackFst j ↔
    (modified β' hs').triv ≫ q.hom = g ≫ (modified β hs).triv := by
  let σ := pullSection (MapOver.ofPullback P j) hs
  let σ' := pullSection (MapOver.ofPullback P' j') hs'
  have hσ : σ' ≫ (p.restrict g w).hom = g ≫ σ := by
    refine (P.isPullback_pullbackFst j).hom_ext ?_ ?_
    · rw [Category.assoc, MapOver.restrict_hom_fst, Category.assoc]
      refine (reassoc_of% (pullSection_hom (MapOver.ofPullback P' j') hs')) p.hom |>.trans ?_
      rw [h, ← Category.assoc, ← w, Category.assoc]
      exact congrArg (g ≫ ·) (pullSection_hom (MapOver.ofPullback P j) hs).symm
    · rw [Category.assoc, MapOver.restrict_hom_proj, Category.assoc]
      refine (reassoc_of% (pullSection_proj (MapOver.ofPullback P' j') hs')) g |>.trans ?_
      exact (Category.comp_id g).symm.trans
        (congrArg (g ≫ ·) (pullSection_proj (MapOver.ofPullback P j) hs).symm)
  have h₁ : (modified β' hs').triv ≫ q.hom = σ' ≫ β'.hom.hom ≫ Q'.pullbackFst j' ≫ q.hom := by
    simp only [modified, Category.assoc, σ']
  have h₂ : g ≫ (modified β hs).triv =
      σ' ≫ (p.restrict g w).hom ≫ β.hom.hom ≫ Q.pullbackFst j := by
    rw [reassoc_of% hσ]
    rfl
  rw [h₁, h₂]
  refine ⟨fun e => congrArg (σ' ≫ ·) e, fun e => ?_⟩
  exact (Category.assoc _ _ _).symm.trans (hom_eq_of_section
    (m := ((MapOver.ofIso β').compOver (MapOver.ofPullback Q' j') rfl).comp q)
    (m' := (p.restrict g w).comp ((MapOver.ofIso β).compOver (MapOver.ofPullback Q j) rfl))
    (pullSection_proj (MapOver.ofPullback P' j') hs')
    ((congrArg (σ' ≫ ·) (Category.assoc _ _ _)).trans e))

end Torsors

section Points

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  {I : Type u} [Fintype I] {S S' : Over (Spec k)}

omit [GrpObj G] in
theorem offGraphs_tuple (x : I → (S ⟶ X)) : offGraphs (tuple x) = graphsComplementOpens x :=
  TopologicalSpace.Opens.ext (Set.ext fun y => by
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_offGraphs, mem_graphsComplementOpens]
    exact forall_congr' fun i => by rw [coord_tuple]; rfl)

omit [GrpObj G] in
theorem offGraphs_le (x : I → (S ⟶ X)) :
    offGraphs (tuple x) ≤ (𝟙 (X ⊗ S) : X ⊗ S ⟶ X ⊗ S).left ⁻¹ᵁ graphsComplementOpens x :=
  (offGraphs_tuple x).le

omit [GrpObj G] in
theorem le_offGraphs (x : I → (S ⟶ X)) :
    graphsComplementOpens x ≤ (𝟙 (X ⊗ S) : X ⊗ S ⟶ X ⊗ S).left ⁻¹ᵁ offGraphs (tuple x) :=
  (offGraphs_tuple x).ge

omit [IsSeparated X.hom] in
theorem pullbackOpen_back {Y : Over (Spec k)} {U V : Y.left.Opens}
    (c : TrivialisedTorsor.Class G (openInclusion U)) (h : V ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ U)
    (h' : U ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ V) : (c.pullbackOpen (𝟙 Y) h).pullbackOpen (𝟙 Y) h' = c :=
  (c.pullbackOpen_pullbackOpen _ _ _ _).trans ((c.pullbackOpen_congr (Category.comp_id _) _).trans
    (c.pullbackOpen_id _))

/-- A torsor with a section off the graphs of a tuple. -/
abbrev Framed (G : Over (Spec k)) [GrpObj G] (x : I → (S ⟶ X)) : Type (u + 1) :=
  TrivialisedTorsor G (openInclusion (Y := X ⊗ S) (graphsComplementOpens x))

/-- The point of the Grassmannian of a torsor trivialised off the graphs of a tuple. -/
def point (x : I → (S ⟶ X)) (a : Framed G x) : Point X G I S :=
  ⟨tuple x, a.toClass.pullbackOpen (𝟙 _) (offGraphs_le x)⟩

theorem point_eq_iff {x : I → (S ⟶ X)} {a b : Framed G x} :
    point x a = point x b ↔ ∃ e : a.torsor ≅ b.torsor, a.triv ≫ e.hom.hom = b.triv := by
  rw [← TrivialisedTorsor.toClass_eq_iff]
  refine ⟨fun h => ?_, fun h => congrArg (fun c : TrivialisedTorsor.Class G _ =>
    (⟨tuple x, c.pullbackOpen (𝟙 _) (offGraphs_le x)⟩ : Point X G I S)) h⟩
  exact (pullbackOpen_back a.toClass (offGraphs_le x) (le_offGraphs x)).symm.trans
    ((congrArg (fun c => TrivialisedTorsor.Class.pullbackOpen c (𝟙 _) (le_offGraphs x))
      (eq_of_heq (Point.mk.inj h).2)).trans (pullbackOpen_back b.toClass _ _))

theorem exists_point_eq (p : Point X G I S) : ∃ x a, point x a = p := by
  obtain ⟨y, c⟩ := p
  obtain ⟨x, rfl⟩ : ∃ x, tuple x = y := ⟨coord y, power_hom_ext fun i => coord_tuple _ i⟩
  obtain ⟨a, ha⟩ := TrivialisedTorsor.exists_toClass_eq (c.pullbackOpen (𝟙 _) (le_offGraphs x))
  exact ⟨x, a, congrArg (Point.mk _) ((congrArg (fun c => TrivialisedTorsor.Class.pullbackOpen c
    (𝟙 _) (offGraphs_le x)) ha).trans (pullbackOpen_back c _ _))⟩

theorem map_point (f : S' ⟶ S) (x : I → (S ⟶ X)) (x' : I → (S' ⟶ X)) (h : ∀ i, x' i = f ≫ x i)
    (h' : graphsComplementOpens x' ≤ (X ◁ f).left ⁻¹ᵁ graphsComplementOpens x) (a : Framed G x) :
    (point x a).map f = point x' (a.pullback (X ◁ f) (openRestriction (X ◁ f) h')
      (openRestriction_comp_inclusion _ _)) := by
  refine Point.ext_of_pullbackOpen (power_hom_ext fun i => ?_) ?_
  · change coord (f ≫ tuple x) i = coord (tuple x') i
    rw [coord_comp, coord_tuple, coord_tuple, h]
  · refine ((a.toClass.pullbackOpen (𝟙 _) (offGraphs_le x)).pullbackOpen_pullbackOpen
      _ _ _ _).trans ?_
    refine (a.toClass.pullbackOpen_pullbackOpen _ _ _ _).trans ?_
    refine Eq.trans ?_
      (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen a.toClass _ h' _ _).symm
    exact TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _

/-- The inverse image of a point is another one exactly when a map of torsors carries the
sections. -/
theorem map_point_eq_iff (f : S' ⟶ S) {x : I → (S ⟶ X)} {x' : I → (S' ⟶ X)}
    (h : ∀ i, x' i = f ≫ x i) (a : Framed G x) (b : Framed G x') :
    (point x a).map f = point x' b ↔ ∃ q : MapOver (X ◁ f) b.torsor a.torsor,
      b.triv ≫ q.hom = graphsComplementMap f x x' h ≫ a.triv := by
  have h' : graphsComplementOpens x' ≤ (X ◁ f).left ⁻¹ᵁ graphsComplementOpens x := by
    rw [preimage_graphsComplementOpens, funext h]
  have hr : openRestriction (X ◁ f) h' = graphsComplementMap f x x' h :=
    hom_ext_openInclusion ((openRestriction_comp_inclusion _ _).trans
      (graphsComplementMap_ι f x x' h).symm)
  rw [map_point f x x' h h', point_eq_iff, ← TrivialisedTorsor.toClass_eq_iff, ← hr]
  refine ⟨fun e => ?_, fun ⟨q, hq⟩ =>
    (TrivialisedTorsor.toClass_eq_pullback _ q.hom q.isPullback q.act_hom hq).symm⟩
  obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 e.symm
  refine ⟨(MapOver.ofIso e).compOver (MapOver.ofPullback a.torsor _) (Category.id_comp _), ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans
    (a.pullback_triv_fst _ _ _))

end Points

section Fibre

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G] [IsSeparated X.hom] (I : Type u)
  [Fintype I] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The trivial bundle over the base. -/
abbrev trivialBundle : BunPoint X G :=
  ⟨CommAlgCat.of k k, SchemeTorsor.trivial G _⟩

/-- The bundle before the modification. -/
abbrev firstBundle : HeckePoint X G I ⥤ BunPoint X G :=
  (heckeSource X G I).toFunctor

/-- The fibre of the Hecke stack over the trivial bundle: the modifications of bundles with a
trivialisation. -/
abbrev Fibre : Type (u + 1) :=
  StructuredArrow (trivialBundle X G) (firstBundle X G I)

variable {X G I}

theorem unit_proj (Y : Over (Spec k)) :
    (lift (𝟙 Y) 1 : Y ⟶ (SchemeTorsor.trivial G Y).tot) ≫ (SchemeTorsor.trivial G Y).proj = 𝟙 Y :=
  lift_fst _ _

/-- The point of the Hecke stack. -/
abbrev heckePoint (A : Fibre X G I) : HeckePoint X G I :=
  A.right

/-- The map of the first bundle to the trivial one. -/
abbrev frameMap (A : Fibre X G I) :
    MapOver (X ◁ (algSpec k).map (BunPoint.Hom.map A.hom).op) (heckePoint A).source
      (trivialBundle X G).torsor :=
  BunPoint.Hom.torsor A.hom

/-- The trivialisation as a section of the first bundle. -/
def frame (A : Fibre X G I) :=
  pullSection (frameMap A) (unit_proj _)

theorem frame_proj (A : Fibre X G I) : frame A ≫ (heckePoint A).source.proj = 𝟙 _ :=
  pullSection_proj (frameMap A) _

/-- The second bundle with its section off the graphs. -/
def framed (A : Fibre X G I) : Framed G (heckePoint A).points :=
  modified (heckePoint A).modification (frame_proj A)

section Maps

variable {A C : Fibre X G I}

omit [GrpObj G] [IsSeparated X.hom] [Fintype I] [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
theorem whisker_comp {R S T : CommAlgCat.{u} k} {a : R ⟶ S} {b : S ⟶ T} {c : R ⟶ T}
    (h : a ≫ b = c) :
    (X ◁ (algSpec k).map b.op) ≫ (X ◁ (algSpec k).map a.op) = X ◁ (algSpec k).map c.op := by
  rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp, h]

/-- Maps of the first bundles that commute with the trivialisations carry the sections. -/
theorem frame_comm {g : (heckePoint A).algebra ⟶ (heckePoint C).algebra}
    {p : MapOver (X ◁ (algSpec k).map g.op) (heckePoint C).source (heckePoint A).source}
    (h : p.hom ≫ (frameMap A).hom = (frameMap C).hom) :
    frame C ≫ p.hom = (X ◁ (algSpec k).map g.op) ≫ frame A :=
  pullSection_comp (frameMap A) (frameMap C) p h
    (whisker_comp (CommAlgCat.isInitialSelf.hom_ext _ _)) _

/-- Maps of the points of the Hecke stack that commute with the trivialisations are maps of the
points of the Grassmannian. -/
theorem map_eq (m : A ⟶ C) :
    (point (heckePoint A).points (framed A)).map
        ((algSpec k).map (HeckePoint.Hom.map m.right).op) =
      point (heckePoint C).points (framed C) := by
  have h : (HeckePoint.Hom.source m.right).hom ≫ (frameMap A).hom = (frameMap C).hom :=
    congrArg (fun q : BunPoint.Hom _ _ => q.torsor.hom) (StructuredArrow.w m)
  exact (map_point_eq_iff _ (HeckePoint.Hom.points_eq m.right) _ _).2
    ⟨HeckePoint.Hom.target m.right, (comm_iff _ _ (graphsComplementMap_ι _ _ _ _) (frame_proj A)
      (frame_proj C) (frame_comm h)).1 (HeckePoint.Hom.modification_comm m.right)⟩

end Maps

variable (X G I)

/-- The map of the fibre to the Grassmannian. -/
def toGrassmannian : Fibre X G I ⥤ (grassmannian X G I).Elements where
  obj A := ⟨(heckePoint A).algebra, point (heckePoint A).points (framed A)⟩
  map m := ⟨HeckePoint.Hom.map m.right, map_eq m⟩

theorem full_toGrassmannian : (toGrassmannian X G I).Full where
  map_surjective {A C} m := by
    obtain ⟨g, hg⟩ := m
    have hx (i : I) : (heckePoint C).points i = (algSpec k).map g.op ≫ (heckePoint A).points i := by
      have h := congrArg (fun P => coord (Point.x P) i) hg
      exact (coord_tuple _ i).symm.trans (h.symm.trans ((coord_comp _ _ i).trans
        (congrArg (_ ≫ ·) (coord_tuple _ i))))
    obtain ⟨q, hq⟩ := (map_point_eq_iff _ hx (framed A) (framed C)).1 hg
    have hw := whisker_comp (X := X) (CommAlgCat.isInitialSelf.hom_ext
      (BunPoint.Hom.map A.hom ≫ g) (BunPoint.Hom.map C.hom))
    let p := (frameMap A).lift (frameMap C) (X ◁ (algSpec k).map g.op) hw
    have hp : p.hom ≫ (frameMap A).hom = (frameMap C).hom := MapOver.lift_hom_fst _ _ _ _
    let n : heckePoint A ⟶ heckePoint C :=
      { map := g
        points_eq := hx
        source := p
        target := q
        modification_comm := (comm_iff _ _ (graphsComplementMap_ι _ _ _ _) (frame_proj A)
          (frame_proj C) (frame_comm hp)).2 hq }
    exact ⟨StructuredArrow.homMk n (BunPoint.Hom.ext (CommAlgCat.isInitialSelf.hom_ext _ _) hp),
      Subtype.ext rfl⟩

theorem essSurj_toGrassmannian : (toGrassmannian X G I).EssSurj where
  mem_essImage P := by
    obtain ⟨R, P⟩ := P
    obtain ⟨x, a, rfl⟩ := exists_point_eq P
    let f : CommAlgCat.of k k ⟶ R := CommAlgCat.isInitialSelf.to R
    let m : MapOver (X ◁ (algSpec k).map f.op) (SchemeTorsor.trivial G _)
      (trivialBundle X G).torsor := SchemeTorsor.ofPoint _ (lift (X ◁ (algSpec k).map f.op) 1)
        (lift_fst _ _)
    obtain ⟨β, hβ⟩ := exists_modified_eq (pullSection_proj m (unit_proj _)) a
    let H : HeckePoint X G I := ⟨R, x, SchemeTorsor.trivial G _, a.torsor, β⟩
    let t : trivialBundle X G ⟶ (firstBundle X G I).obj H := BunPoint.Hom.mk f m
    refine ⟨StructuredArrow.mk t, ⟨eqToIso (congrArg (fun P => (⟨R, P⟩ :
      (grassmannian X G I).Elements)) ?_)⟩⟩
    exact point_eq_iff.2 ⟨Iso.refl _, (Category.comp_id _).trans hβ⟩

end Fibre

end LanglandsStatement.GrassmannianFibre

end
