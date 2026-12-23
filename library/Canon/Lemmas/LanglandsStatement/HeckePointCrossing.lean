import Canon.LanglandsStatement.CrossChain
import Canon.LanglandsStatement.SatakeFunctor.RootSet
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures
import Canon.Lemmas.LanglandsStatement.GlobalCutFixtures
import Mathlib.Algebra.Field.Rat

/-!
# A crossing map of a Hecke colour at a rational point

With the point over `ℚ` in place of the curve, one acting Hecke colour has a run on its discs, and
trivial bundles give a map of chains to it.  As the punctured disc of the point is empty, the maps
of bases exist at every node.  The algebra on both sides is `ℚ`, so this is a closed example for
tests about runs.
-/

noncomputable section

namespace LanglandsStatement.HeckePointCrossing

universe w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat

/-- The colour by itself. -/
abbrev colourStep : ColourOperation.{w} :=
  ⟨HeckeExamples.obj 1 true 0 0, HeckeExamples.obj 1 true 0 0, 𝟙 _, (0 : Fin 1)⟩

/-- The colour is the part of its action that is run through. -/
def part : CrossMap GlobalCutFixtures.oneStep.{w} colourStep where
  pre := 𝟙 _
  post := HeckeExamples.hecke
  fac := by simp [GlobalCutFixtures.oneStep]
  map_root := rfl

/-- The run of the one step. -/
def run : RootSet (ColourOperation.toFactorisation.obj colourStep.{w}) where
  carrier := Set.univ
  subset_heckeInputs _ _ := ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  nonempty := ⟨(0 : Fin 1), trivial⟩
  mem_of_between := fun _ _ _ _ => trivial

/-- The point in place of the curve. -/
abbrev point : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))

instance isProper_point : IsProper point.hom :=
  inferInstanceAs (IsProper (𝟙 (Spec (CommRingCat.of ℚ))))

/-- The algebra of both chains. -/
abbrev testAlgebra : CommAlgCat.{0} ℚ :=
  CommAlgCat.of ℚ ℚ

/-- The only point of the point. -/
abbrev onlyPoint {T : Over (Spec (CommRingCat.of ℚ))} : T ⟶ point :=
  Over.homMk T.hom (Category.comp_id _)

/-- Any map to the point is the only one. -/
theorem eq_onlyPoint {T : Over (Spec (CommRingCat.of ℚ))} (f : T ⟶ point) : f = onlyPoint :=
  Over.OverMorphism.ext ((Category.comp_id _).symm.trans (Over.w f))

/-- Maps of schemes to the point times a rational point agree. -/
theorem left_unique {Z : Scheme.{0}} (f g : Z ⟶ (point ⊗ testScheme testAlgebra).left) :
    f = g := by
  have : ∀ f g : Z ⟶ Spec (CommRingCat.of ℚ), f = g := fun f g =>
    (ΓSpec.adjunction.homEquiv Z (op (CommRingCat.of ℚ))).symm.injective
      (Quiver.Hom.unop_inj (CommRingCat.hom_ext (Subsingleton.elim _ _)))
  exact pullback.hom_ext (this _ _) (this _ _)

/-- The graph of a map to the point is everything. -/
theorem ker_graph {T : Over (Spec (CommRingCat.of ℚ))} (p : T ⟶ point)
    [IsIso (pullback.snd point.hom T.hom)] :
    (pullback.lift p.left (𝟙 T.left) (by simpa using Over.w p) :
      T.left ⟶ pullback point.hom T.hom).ker = ⊥ :=
  have : IsIso (pullback.lift p.left (𝟙 T.left) (by simpa using Over.w p) :
      T.left ⟶ pullback point.hom T.hom) :=
    IsIso.of_isIso_fac_right (pullback.lift_snd p.left (𝟙 T.left) (by simpa using Over.w p))
  Scheme.Hom.ker_eq_bot_of_isIso _

/-- The disc data with the only point punctured. -/
def puncturedPoint : PuncturedDiscData point :=
  ⟨testAlgebra, {onlyPoint}, {onlyPoint}, Finset.Subset.refl _⟩

/-- The punctured disc of the only point is empty. -/
theorem puncturedPoint_eq_bot :
    puncturedAt puncturedPoint.tuple puncturedPoint.puncturedLabels = ⊥ := by
  refine eq_bot_iff.2 fun q hq => (hq ?_).elim
  refine Set.mem_iUnion₂.2 ⟨⟨_, Finset.mem_singleton_self _⟩, Finset.mem_singleton_self _, ?_⟩
  intro r hr
  have : IsIso (pullback.snd point.hom (testScheme puncturedPoint.algebra).hom) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec (CommRingCat.of ℚ))) _))
  have comap_bot : ∀ {Z : Scheme.{0}} [IsAffine Z]
      (f : Z ⟶ pullback point.hom (testScheme puncturedPoint.algebra).hom),
      ((⊥ : Scheme.IdealSheafData _).comap f).ideal ⟨⊤, isAffineOpen_top Z⟩ = ⊥ := fun f => by
    rw [(Scheme.IdealSheafData.map_gc f).l_bot]
    exact congrFun Scheme.IdealSheafData.ideal_bot _
  change r ∈ pointDiscIdeal _ _ at hr
  rw [pointDiscIdeal, Ideal.mem_comap, pointNbhdIdeal, ker_graph] at hr
  erw [comap_bot] at hr
  obtain rfl : r = 0 := by
    refine eq_zero_of_forall_mem_discKer _ r fun n => ?_
    have : Subsingleton {p // p ∈ puncturedPoint.points} :=
      ⟨fun a b => Subtype.ext ((eq_onlyPoint a.1).trans (eq_onlyPoint b.1).symm)⟩
    have h₀ : graphsIdeal puncturedPoint.tuple = ⊥ :=
      (Fintype.prod_subsingleton _ (⟨_, Finset.mem_singleton_self _⟩ :
        {p // p ∈ puncturedPoint.points})).trans (ker_graph _)
    have hn : nbhdIdeal puncturedPoint.tuple n = ⊥ :=
      (congrArg (fun I : Scheme.IdealSheafData _ => Scheme.IdealSheafData.ideal
        (X := (graphsNeighbourhood puncturedPoint.tuple).obj n)
        (I.comap (graphsIdeal puncturedPoint.tuple ^ (n + 1)).subschemeι) ⟨⊤, isAffineOpen_top
          ((graphsNeighbourhood puncturedPoint.tuple).obj n)⟩) h₀).trans
        (comap_bot (Z := (graphsNeighbourhood puncturedPoint.tuple).obj n) _)
    have hk := discKer_le_pow_sup puncturedPoint.tuple (Nat.zero_le n)
    refine (sup_le ?_ le_rfl : _ ≤ discKer puncturedPoint.tuple n) (hk ((mem_discKer _).2 hr))
    rw [pow_one]
    intro s hs
    rw [mem_discKer]
    have hm := Ideal.mem_map_of_mem (discRestrict puncturedPoint.tuple n) hs
    rw [map_discKer_zero, hn] at hm
    exact hm
  exact zero_mem _

/-- Any punctured disc over the rational point is empty. -/
theorem puncturedAt_eq_bot (D : PuncturedDiscData point) (hD : D.algebra = testAlgebra)
    (hp : D.punctured.Nonempty) : puncturedAt D.tuple D.puncturedLabels = ⊥ := by
  obtain ⟨R, P, Q, hQP⟩ := D
  dsimp only at hD
  subst hD
  have h : ∀ S : Finset (testScheme testAlgebra ⟶ point), S.Nonempty → S = {onlyPoint} :=
    fun S hS => Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hS, fun x _ => eq_onlyPoint x⟩
  obtain rfl := h Q hp
  obtain rfl := h P (hp.mono hQP)
  exact puncturedPoint_eq_bot

/-- The functions of a disc map to the curve away from points that are punctured in it. -/
theorem nonempty_base (D : PuncturedDiscData point) (hD : D.algebra = testAlgebra) {ι : Type}
    [Fintype ι] (x : ι → (testScheme testAlgebra ⟶ point))
    (h : Nonempty ι → D.punctured.Nonempty) :
    Nonempty (testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ graphsComplement x) := by
  generalize hF : PuncturedDiscData.functionsFunctor.obj D = F
  let g : testScheme F ⟶ point ⊗ testScheme testAlgebra :=
    CartesianMonoidalCategory.lift onlyPoint (testHom (CommAlgCat.ofHom (Algebra.ofId ℚ F)))
  refine ⟨Over.homMk (IsOpenImmersion.lift (graphsComplementι x).left g.left ?_) ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine (Set.ext_iff.mp (Scheme.Opens.range_ι (graphsComplementOpens x)) _).mpr ?_
    refine (mem_graphsComplementOpens x _).2 fun i _ => ?_
    have : Subsingleton F := by
      subst hF
      change Subsingleton Γ(_, puncturedAt _ _)
      rw [puncturedAt_eq_bot D hD (h ⟨i⟩)]
      infer_instance
    exact (PrimeSpectrum.isEmpty_iff_subsingleton.2 this).false y
  · exact (IsOpenImmersion.lift_fac_assoc _ _ _ (point ⊗ testScheme testAlgebra).hom).trans
      (Over.w g)

variable (G : Over (Spec (CommRingCat.of ℚ))) [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- Trivial bundles on the point at the nodes of an operation. -/
def globalAt (ρ : ModuleOperation.{w}) (x : Fin ρ.tgt.size → (testScheme testAlgebra ⟶ point)) :
    GlobalChain.{0, w} point G where
  operation := ρ
  algebra := testAlgebra
  points := x
  torsor _ := SchemeTorsor.trivial G _
  restrict h := ChainPoint.Sanity.trivialMap (GlobalNode.restrictDomain x h)
  restrict_refl n :=
    ChainPoint.Sanity.trivialMap_self (GlobalCutFixtures.restrictDomain_refl x n)
  restrict_trans h h' :=
    ChainPoint.Sanity.trivialMap_comp (GlobalCutFixtures.restrictDomain_trans x h h')

/-- Trivial bundles on the discs of an operation with a colour as output. -/
def discsAt (τ : ColourOperation.{w})
    (y : FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ) →
      (testScheme testAlgebra ⟶ point))
    (hy : IsClusterDisjoint point (FactorisationOperation.colour
      (ColourOperation.toFactorisation.obj τ)) y) : ColourChain.{0, w} point G :=
  ⟨τ, ChainPoint.Sanity.trivialPoint _ y hy, rfl⟩

/-- Maps of bases at the nodes give a map between the chains of trivial bundles: all squares
commute, maps to the point being unique. -/
def trivialCrossing {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}} (f : CrossMap ρ τ)
    (x : Fin ρ.tgt.size → (testScheme testAlgebra ⟶ point))
    (y : FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ) →
      (testScheme testAlgebra ⟶ point))
    (hy : IsClusterDisjoint point (FactorisationOperation.colour
      (ColourOperation.toFactorisation.obj τ)) y)
    (b : ∀ m : ChainNode (ColourOperation.toFactorisation.obj τ),
      testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc y)) ⟶ (f.lift m).domain x) :
    CrossChain.{0, w} (globalAt G ρ x) (discsAt G τ y hy) where
  operation := f
  map := 𝟙 _
  points_eq _ := (eq_onlyPoint _).trans (eq_onlyPoint _).symm
  restriction m := ⟨b m, ⟨discToTest _ ≫ inv (pullback.snd (𝟙 _) _),
    fun _ => left_unique _ _, left_unique _ _⟩, ChainPoint.Sanity.trivialMap (b m)⟩
  naturality {m m' : ChainNode (ColourOperation.toFactorisation.obj τ)} le hn :=
    ChainPoint.Sanity.trivialMap_square (G := G)
      (a := functionsTestHom point (ChainNode.discHom hy le))
      (b := b m) (c := b m') (d := GlobalNode.restrictDomain x (f.lift_mono le hn))
      (graphsComplement.hom_ext (Over.OverMorphism.ext (left_unique _ _)))

/-- Trivial bundles on the point at the nodes of one acting colour. -/
abbrev global : GlobalChain.{0, w} point G :=
  globalAt G GlobalCutFixtures.oneStep fun _ => onlyPoint

/-- Trivial bundles on the discs of the colour. -/
abbrev discs : ColourChain.{0, w} point G :=
  discsAt G colourStep (fun _ => onlyPoint) fun _ _ hn => absurd trivial hn

/-- Maps of bases exist at every node of the colour. -/
theorem nonempty_stepBase (m : ChainNode (ColourOperation.toFactorisation.obj colourStep.{w})) :
    Nonempty (testScheme (PuncturedDiscData.functionsFunctor.obj
        (m.disc (fun _ => (onlyPoint : testScheme testAlgebra ⟶ point)))) ⟶
      (part.lift m).domain fun _ => (onlyPoint : testScheme testAlgebra ⟶ point)) :=
  nonempty_base _ rfl _ fun ⟨p, hp⟩ => by
    obtain ⟨_, ⟨i, hi, rfl⟩, -⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩⟩

/-- A chosen crossing map. -/
def crossing : CrossChain.{0, w} (global G) (discs G) :=
  trivialCrossing G part _ _ _ fun m => (nonempty_stepBase m).some

end LanglandsStatement.HeckePointCrossing

end
