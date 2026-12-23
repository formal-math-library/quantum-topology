import Canon.Lemmas.HigherFusion.Ribbon.Regions.Homotopies
import Canon.Lemmas.HigherFusion.Ribbon.Regions.LiftMotions

/-!
# The space of solid framings

The constructible bundles over the 1-simplex with a lift of their fibrewise tangent classifier, in
families over a simplex and with further parameters, form a simplicial set over the simplex.  It is
homotopy equivalent over the simplex to the space of framed maps of regions: the homotopies of
frames are the solid framings of Ayala and Francis, Definition 2.33.

## Main definitions

* `HigherFusion.Region.liftSSet R K E`, `HigherFusion.Region.liftProj R K E`: the simplicial set and
  its map to the simplex.
* `HigherFusion.Region.toLifts R K E`: the lift of a framed map.

## Main results

* `HigherFusion.Region.isFibreHomotopyEquivalence_toLifts`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherBord Set
open scoped ContDiff Matrix unitInterval

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (simplex)

section

variable {P Q : ParameterSpace} {R K : Region P} {U : Set P.Space} {ψ : P.Space → Fin 3 → ℝ}
  {D : P.Space → Matrix (Fin 3) (Fin 3) ℝ} {L : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ}

/-- Link maps with a lift pull back along smooth maps of the parameters. -/
theorem IsTangentLift.isLinkMap_pull {R K : Region Q} {U : Set Q.Space} {ψ : Q.Space → Fin 3 → ℝ}
    {D : Q.Space → Matrix (Fin 3) (Fin 3) ℝ} {L : Q.Space → I → Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsTangentLift K U ψ D L) (h : IsLinkMap R K U ψ D) {g : P.Point → Q.Point}
    (hg : ParameterSpace.IsSmooth g) :
    IsLinkMap (R.pull g) (K.pull g) {x | (x.1, g x.2) ∈ U} (fun x => ψ (x.1, g x.2))
      fun x => D (x.1, g x.2) := by
  have hF := hL.isFrameHomotopy_liftFrames h
  have h1 := (isFramedMap_iff.1 (Map.isFramedMap_pull ⟨_, _, _, hF.isFramedMap h⟩ hg)).1
  exact (congrArg (fun D' : Q.Space → Matrix (Fin 3) (Fin 3) ℝ => IsLinkMap (R.pull g) (K.pull g)
    {x | (x.1, g x.2) ∈ U} (fun x => ψ (x.1, g x.2)) fun x => D' (x.1, g x.2)) (hF.zero_eq h)).mp h1

/-- Lifts pull back along continuous maps of the parameters. -/
theorem IsTangentLift.pull {K : Region Q} {U : Set Q.Space} {ψ : Q.Space → Fin 3 → ℝ}
    {D : Q.Space → Matrix (Fin 3) (Fin 3) ℝ} {L : Q.Space → I → Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsTangentLift K U ψ D L) {g : P.Point → Q.Point} (hg : Continuous g) :
    IsTangentLift (K.pull g) {x | (x.1, g x.2) ∈ U} (fun x => ψ (x.1, g x.2))
      (fun x => D (x.1, g x.2)) fun x => L (x.1, g x.2) where
  eq_zero x hx := hL.eq_zero _ hx
  wall x hx := hL.wall _ hx
  continuousOn v := (hL.continuousOn v).comp (f := fun z : P.Space × I => ((z.1.1, g z.1.2), z.2))
    (by fun_prop) fun z hz => ⟨hz.1, hz.2⟩
  injective x hx := hL.injective _ hx
  zero x hx := hL.zero _ hx
  one x hx := hL.one _ hx

end

variable {l p q r : ℕ}

/-- A constructible bundle over the 1-simplex, from a region to a family of regions over a simplex,
with a lift of its fibrewise tangent classifier, over a simplex of the parameters and a space `E` of
further parameters. -/
@[ext]
structure LiftSimplex (R : Region (simplex l)) (K : Region (simplex 0)) (E : ParameterSpace)
    (p : ℕ) where
  /-- The operator on the parameters. -/
  param : Fin (p + 1) →o Fin (l + 1)
  /-- The open part. -/
  U : Set ((simplex p).prod E).Space
  /-- The map. -/
  ψ : ((simplex p).prod E).Space → Fin 3 → ℝ
  /-- Its derivative. -/
  D : ((simplex p).prod E).Space → Matrix (Fin 3) (Fin 3) ℝ
  /-- The lift. -/
  L : ((simplex p).prod E).Space → I → Matrix (Fin 3) (Fin 3) ℝ
  isLinkMap : IsLinkMap (R.pull (overSimplex E param))
    (K.pull (overSimplex E (OrderHom.const _ 0))) U ψ D
  isTangentLift : IsTangentLift (K.pull (overSimplex E (p := p) (OrderHom.const _ 0))) U ψ D L

variable (R : Region (simplex l)) (K : Region (simplex 0)) (E : ParameterSpace)

namespace LiftSimplex

variable {R K E}

/-- The restriction along an operator. -/
def restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : LiftSimplex R K E p) : LiftSimplex R K E q where
  param := a.param.comp α
  U := {x | (x.1, mapParam E α x.2) ∈ a.U}
  ψ x := a.ψ (x.1, mapParam E α x.2)
  D x := a.D (x.1, mapParam E α x.2)
  L x := a.L (x.1, mapParam E α x.2)
  isLinkMap := by
    rw [overSimplex_comp, show OrderHom.const (Fin (q + 1)) (0 : Fin 1) =
      (OrderHom.const (Fin (p + 1)) 0).comp α from rfl, overSimplex_comp]
    exact a.isTangentLift.isLinkMap_pull a.isLinkMap (isSmooth_mapParam E α)
  isTangentLift := by
    rw [show OrderHom.const (Fin (q + 1)) (0 : Fin 1) =
      (OrderHom.const (Fin (p + 1)) 0).comp α from rfl, overSimplex_comp]
    exact a.isTangentLift.pull (isSmooth_mapParam E α).continuous

/-- Restriction along the identity changes nothing. -/
theorem restrict_id (a : LiftSimplex R K E p) : a.restrict OrderHom.id = a := by
  have h : ∀ x : ((simplex p).prod E).Space, (x.1, mapParam E OrderHom.id x.2) = x := fun x =>
    Prod.ext rfl (Prod.ext (ExtSimplex.map_id x.2.1) rfl)
  refine LiftSimplex.ext rfl (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_)
    (funext fun x => ?_)
  · exact iff_of_eq (congrArg (· ∈ a.U) (h x))
  · exact congrArg a.ψ (h x)
  · exact congrArg a.D (h x)
  · exact congrArg a.L (h x)

/-- Restriction in two steps is restriction along the composite. -/
theorem restrict_comp (α : Fin (q + 1) →o Fin (p + 1)) (β : Fin (r + 1) →o Fin (q + 1))
    (a : LiftSimplex R K E p) : a.restrict (α.comp β) = (a.restrict α).restrict β := by
  have h : ∀ x : ((simplex r).prod E).Space, (x.1, mapParam E (α.comp β) x.2) =
      (x.1, mapParam E α (mapParam E β x.2)) := fun x =>
    Prod.ext rfl (Prod.ext (ExtSimplex.map_comp β α x.2.1) rfl)
  refine LiftSimplex.ext rfl (Set.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_)
    (funext fun x => ?_)
  · exact iff_of_eq (congrArg (· ∈ a.U) (h x))
  · exact congrArg a.ψ (h x)
  · exact congrArg a.D (h x)
  · exact congrArg a.L (h x)

end LiftSimplex

/-- The space of constructible bundles with a lift of their fibrewise tangent classifier. -/
def liftSSet : SSet.{0} where
  obj L := LiftSimplex R K E L.unop.len
  map f := TypeCat.ofHom (LiftSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact a.restrict_id
  map_comp f g := by
    ext a : 3
    exact a.restrict_comp f.unop.toOrderHom g.unop.toOrderHom

/-- The parameters of a bundle with a lift. -/
def liftProj : liftSSet R K E ⟶ Δ[l] where
  app _ := TypeCat.ofHom fun a => SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom a.param)
  naturality _ _ _ := rfl

variable {R K E}

/-- The bundle of a framed map with the lift that its frames give. -/
def MapSimplex.toLift (a : MapSimplex R K E p) : LiftSimplex R K E p where
  param := a.param
  U := a.U
  ψ := a.ψ
  D x := a.frame x 0
  L := a.U.indicator (overWalls (K.pull (overSimplex E (OrderHom.const _ 0))) a.ψ a.frame)
  isLinkMap := (isFramedMap_iff.1 a.isFramedMap).1
  isTangentLift := (isFramedMap_iff.1 a.isFramedMap).2.isTangentLift
    (isFramedMap_iff.1 a.isFramedMap).1

/-- The framed map with the frames that a lift gives. -/
def LiftSimplex.toMap (a : LiftSimplex R K E p) : MapSimplex R K E p where
  param := a.param
  U := a.U
  ψ := a.ψ
  frame := liftFrames a.U a.D a.L
  isFramedMap := (a.isTangentLift.isFrameHomotopy_liftFrames a.isLinkMap).isFramedMap a.isLinkMap

variable (R K E)

/-- Every homotopy of frames gives a lift. -/
def toLifts : mapSSet R K E ⟶ liftSSet R K E where
  app _ := TypeCat.ofHom MapSimplex.toLift
  naturality L L' f := by
    ext a : 3
    have e : overSimplex E (OrderHom.const (Fin (L'.unop.len + 1)) (0 : Fin 1)) = _ :=
      overSimplex_comp E (OrderHom.const (Fin (L.unop.len + 1)) 0) f.unop.toOrderHom
    exact LiftSimplex.ext rfl rfl rfl rfl (congrArg (fun g => indicator _
      (overWalls (K.pull g) (a.restrict f.unop.toOrderHom).ψ
        (a.restrict f.unop.toOrderHom).frame)) e)

/-- Every lift gives a homotopy of frames. -/
def toFrames : liftSSet R K E ⟶ mapSSet R K E where
  app _ := TypeCat.ofHom LiftSimplex.toMap
  naturality L L' f := by
    ext a : 3
    rfl

/-- The time of a simplex of the interval, as a function of the parameters of a simplex. -/
def timeAt (E : ParameterSpace) (β : (Δ[1] : SSet.{0}) _⦋p⦌) (s : ((simplex p).prod E).Point) : ℝ :=
  clock β s.1

/-- This time is continuous. -/
theorem continuous_timeAt (E : ParameterSpace) (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    Continuous (timeAt E β) :=
  (continuous_clock β).comp continuous_fst

/-- This time lies between zero and one. -/
theorem timeAt_mem (E : ParameterSpace) (β : (Δ[1] : SSet.{0}) _⦋p⦌)
    (s : ((simplex p).prod E).Point) : timeAt E β s ∈ Icc 0 1 :=
  ⟨clock_nonneg β s.1, clock_le_one β s.1⟩

/-- This time is natural in operators. -/
theorem timeAt_map (E : ParameterSpace) (β : (Δ[1] : SSet.{0}) _⦋p⦌)
    (α : Fin (q + 1) →o Fin (p + 1)) :
    timeAt E ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) =
      timeAt E β ∘ mapParam E α :=
  funext fun s => clock_map α β s.1

variable {R K E}

/-- The framed maps on the way to those of the lifts. -/
def MapSimplex.mix (a : MapSimplex R K E p) {u : ((simplex p).prod E).Point → ℝ}
    (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1) : MapSimplex R K E p where
  param := a.param
  U := a.U
  ψ := a.ψ
  frame := a.U.indicator (mixMatrix (a.frame · 0) a.frame u)
  isFramedMap :=
    have h := isFramedMap_iff.1 a.isFramedMap
    (h.2.mix h.1 hu hu').isFramedMap h.1

/-- The lifts on the way to those of the frames. -/
def LiftSimplex.mix (a : LiftSimplex R K E p) {u : ((simplex p).prod E).Point → ℝ}
    (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1) : LiftSimplex R K E p where
  param := a.param
  U := a.U
  ψ := a.ψ
  D := a.D
  L := a.U.indicator
    (overWalls (K.pull (overSimplex E (OrderHom.const _ 0))) a.ψ (mixMatrix a.D a.L u))
  isLinkMap := a.isLinkMap
  isTangentLift := a.isTangentLift.mix a.isLinkMap hu hu'

/-- Restriction of a framed map on the way. -/
theorem MapSimplex.restrict_mix (α : Fin (q + 1) →o Fin (p + 1)) (a : MapSimplex R K E p)
    {u : ((simplex p).prod E).Point → ℝ} (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1)
    {v : ((simplex q).prod E).Point → ℝ} (hv : Continuous v) (hv' : ∀ s, v s ∈ Icc 0 1)
    (h : v = u ∘ mapParam E α) : (a.restrict α).mix hv hv' = (a.mix hu hu').restrict α := by
  subst h
  rfl

/-- Restriction of a lift on the way. -/
theorem LiftSimplex.restrict_mix (α : Fin (q + 1) →o Fin (p + 1)) (a : LiftSimplex R K E p)
    {u : ((simplex p).prod E).Point → ℝ} (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1)
    {v : ((simplex q).prod E).Point → ℝ} (hv : Continuous v) (hv' : ∀ s, v s ∈ Icc 0 1)
    (h : v = u ∘ mapParam E α) : (a.restrict α).mix hv hv' = (a.mix hu hu').restrict α := by
  subst h
  have e : overSimplex E (OrderHom.const (Fin (q + 1)) (0 : Fin 1)) = _ :=
    overSimplex_comp E (OrderHom.const (Fin (p + 1)) 0) α
  exact LiftSimplex.ext rfl rfl rfl rfl (congrArg (fun g => indicator _
    (overWalls (K.pull g) (a.restrict α).ψ (mixMatrix (a.restrict α).D (a.restrict α).L _))) e)

/-- The way starts at the framed map. -/
theorem MapSimplex.mix_zero (a : MapSimplex R K E p) {u : ((simplex p).prod E).Point → ℝ}
    (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1) (h : ∀ s, u s = 0) : a.mix hu hu' = a := by
  refine MapSimplex.ext rfl rfl rfl ((congrArg (indicator a.U) (mixMatrix_zero h)).trans ?_)
  exact indicator_eq_self.2 fun x hx => by_contra fun h => hx (a.isFramedMap.eq_zero x h).2

/-- The way ends at the framed map of the lift. -/
theorem MapSimplex.mix_one (a : MapSimplex R K E p) {u : ((simplex p).prod E).Point → ℝ}
    (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1) (h : ∀ s, u s = 1) :
    a.mix hu hu' = a.toLift.toMap := by
  refine MapSimplex.ext rfl rfl rfl (indicator_congr fun x hx => funext fun t => ?_)
  have e : planeRows (a.toLift.L x t) = planeRows (a.frame x t) :=
    (congrArg planeRows (congrFun (indicator_of_mem hx _) t)).trans (planeRows_overWalls x t)
  rw [mixMatrix_one h, e, liftRow_congr e]
  rfl

/-- The way starts at the lift. -/
theorem LiftSimplex.mix_zero (a : LiftSimplex R K E p) {u : ((simplex p).prod E).Point → ℝ}
    (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1) (h : ∀ s, u s = 0) : a.mix hu hu' = a := by
  have hL := a.isTangentLift
  refine LiftSimplex.ext rfl rfl rfl rfl (funext fun x => ?_)
  by_cases hx : x ∈ a.U
  · refine (indicator_of_mem hx _).trans (funext fun t => ?_)
    rw [mixMatrix_zero h]
    by_cases hw : (a.ψ x, x.2) ∈ (K.pull (overSimplex E (p := p) (OrderHom.const _ 0))).wall
    · rw [overWalls_of_mem hw, ← hL.wall x hx hw t, frameMatrix_planeRows]
    · rw [overWalls_of_notMem hw]
  · exact (indicator_of_notMem hx _).trans (hL.eq_zero x hx).symm

/-- The way ends at the lift of the frames. -/
theorem LiftSimplex.mix_one (a : LiftSimplex R K E p) {u : ((simplex p).prod E).Point → ℝ}
    (hu : Continuous u) (hu' : ∀ s, u s ∈ Icc 0 1) (h : ∀ s, u s = 1) :
    a.mix hu hu' = a.toMap.toLift := by
  refine LiftSimplex.ext rfl rfl rfl
    ((a.isTangentLift.isFrameHomotopy_liftFrames a.isLinkMap).zero_eq a.isLinkMap).symm
    (indicator_congr fun x hx => funext fun t => overWalls_congr ?_)
  exact (mixMatrix_one h x t).trans (liftFrames_of_mem hx t).symm

/-- A homotopy from the identity to the frames of the lifts. -/
def frameHomotopy : mapSSet R K E ⊗ Δ[1] ⟶ mapSSet R K E where
  app L := TypeCat.ofHom fun z => MapSimplex.mix z.1 (continuous_timeAt E z.2) (timeAt_mem E z.2)
  naturality L L' f := by
    ext z : 3
    exact z.1.restrict_mix f.unop.toOrderHom (continuous_timeAt E z.2) (timeAt_mem E z.2)
      (continuous_timeAt E _) (timeAt_mem E _) (timeAt_map E z.2 f.unop.toOrderHom)

/-- A homotopy from the identity to the lifts of the frames. -/
def liftHomotopy : liftSSet R K E ⊗ Δ[1] ⟶ liftSSet R K E where
  app L := TypeCat.ofHom fun z => LiftSimplex.mix z.1 (continuous_timeAt E z.2) (timeAt_mem E z.2)
  naturality L L' f := by
    ext z : 3
    exact z.1.restrict_mix f.unop.toOrderHom (continuous_timeAt E z.2) (timeAt_mem E z.2)
      (continuous_timeAt E _) (timeAt_mem E _) (timeAt_map E z.2 f.unop.toOrderHom)

/-- **The homotopies of frames of constructible bundles are their solid framings**: the framed maps
are, up to homotopy over the parameters, the constructible bundles over the 1-simplex with a lift of
their fibrewise tangent classifier to the vector spaces with an injection to `ℝ³`. -/
theorem isFibreHomotopyEquivalence_toLifts :
    IsFibreHomotopyEquivalence (mapProj R K E) (liftProj R K E) (toLifts R K E) := by
  refine ⟨rfl, toFrames R K E, rfl, .symm _ _ (.rel _ _ ⟨frameHomotopy, rfl, ?_, ?_⟩),
    .symm _ _ (.rel _ _ ⟨liftHomotopy, rfl, ?_, ?_⟩)⟩ <;> ext L a : 5
  · exact MapSimplex.mix_zero a (continuous_timeAt E _) (timeAt_mem E _) fun s =>
      clock_const_zero s.1
  · exact MapSimplex.mix_one a (continuous_timeAt E _) (timeAt_mem E _) fun s =>
      clock_const_one s.1
  · exact LiftSimplex.mix_zero a (continuous_timeAt E _) (timeAt_mem E _) fun s =>
      clock_const_zero s.1
  · exact LiftSimplex.mix_one a (continuous_timeAt E _) (timeAt_mem E _) fun s =>
      clock_const_one s.1

end HigherFusion.Region

end
