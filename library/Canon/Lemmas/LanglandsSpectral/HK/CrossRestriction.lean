import Canon.LanglandsStatement.CrossChain
import Canon.Lemmas.LanglandsSpectral.HK.ChainPointPush
import Canon.Lemmas.LanglandsSpectral.HK.DiscToDomain
import Canon.Lemmas.LanglandsSpectral.HK.EmptyBaseTorsor
import Canon.Lemmas.LanglandsSpectral.HK.EmptyDisc
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts

/-!
# Chains on the curve restrict to the discs of colours that act

For a smooth projective curve a chain on the curve restricts to a chain on discs along every map
of its operation to a part with a colour that acts as output and every map of algebras: the
bundles are the inverse images along the inclusions of the discs.  An acting colour has one
cluster, so the points need not be disjoint.

## Main definitions and results

* `LanglandsSpectral.CrossChain.restrictChain`, `LanglandsSpectral.CrossChain.toRestrict`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral.CrossChain

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (A : GlobalChain.{u, w} X G) {τ : ColourOperation.{w}} (o : CrossMap A.operation τ)
  {R : CommAlgCat.{u} k} (φ : A.algebra ⟶ R)

/-- The points of the restriction. -/
def restrictPoints :
    FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ) → (testScheme R ⟶ X) :=
  fun i => testHom φ ≫ A.points (o.labelMap i)

/-- A colour that acts has one cluster. -/
theorem restrictPoints_disjoint :
    IsClusterDisjoint X (FactorisationOperation.colour (ColourOperation.toFactorisation.obj τ))
      (restrictPoints A o φ) :=
  fun i j h => absurd (o.post.cluster_of_act τ.root o.isSome_act i j) h

/-- The punctured points of a node on the curve go to those of the disc. -/
theorem mem_punctured_restrict (n : ChainNode (ColourOperation.toFactorisation.obj τ))
    (p : testScheme A.algebra ⟶ X) (hp : p ∈ (o.lift n).puncturedPoints A.points) :
    testHom φ ≫ p ∈ (n.disc (restrictPoints A o φ)).punctured := by
  obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
  exact (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩

/-- The inclusion of the disc of a node. -/
def restrictBase (n : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc (restrictPoints A o φ))) ⟶
      (o.lift n).domain A.points :=
  (exists_discToDomain A.points (o.lift n) (n.disc (restrictPoints A o φ)) φ
    (mem_punctured_restrict A o φ n)).choose

/-- The inclusion of the disc is one. -/
theorem isDiscToCurve_restrictBase (n : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    IsDiscToCurve (n.disc (restrictPoints A o φ)) φ
      (restrictBase A o φ n ≫ graphsComplementι _) :=
  (exists_discToDomain A.points (o.lift n) (n.disc (restrictPoints A o φ)) φ
    (mem_punctured_restrict A o φ n)).choose_spec

/-- The bundle of the restriction at a node. -/
def restrictTorsor (n : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    SchemeTorsor G
      (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc (restrictPoints A o φ)))) :=
  (A.torsor (o.lift n)).pullback (restrictBase A o φ n)

/-- The map from the bundle of the restriction to that on the curve. -/
def restrictMap (n : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    MapOver (restrictBase A o φ n) (restrictTorsor A o φ n) (A.torsor (o.lift n)) :=
  MapOver.ofPullback _ _

/-- The inclusions of the discs commute with restriction. -/
theorem functionsTestHom_restrictBase {n n' : ChainNode (ColourOperation.toFactorisation.obj τ)}
    (h : n ≤ n') (hn : n'.support.Nonempty) :
    functionsTestHom X (ChainNode.discHom (restrictPoints_disjoint A o φ) h) ≫
        restrictBase A o φ n =
      restrictBase A o φ n' ≫ GlobalNode.restrictDomain A.points (o.lift_mono h hn) := by
  refine graphsComplement.hom_ext ?_
  have h₁ := (isDiscToCurve_restrictBase A o φ n).functionsTestHom_comp
    (ChainNode.discHom (restrictPoints_disjoint A o φ) h)
  have h₂ := (isDiscToCurve_restrictBase A o φ n').comp_testHom (𝟙 A.algebra)
  rw [Category.assoc, Category.assoc, GlobalNode.restrictDomain, GlobalNode.domainHom_ι]
  refine discToCurve_eq (D := n'.disc (restrictPoints A o φ)) (φ := φ) ?_ ?_
  · simpa [functionsTestHom, ChainNode.discHom] using h₁
  · simpa [testHom, Category.assoc] using h₂

/-- The disc around no label is empty. -/
theorem isEmpty_disc {ρ : FactorisationOperation.{w}} (x : FactorisationOperation.Label ρ →
      (testScheme R ⟶ X)) (n : ChainNode ρ) (hn : ¬ n.support.Nonempty) :
    IsEmpty (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))).left :=
  isEmpty_testScheme_functions _ (Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hn ⟨i, hi⟩)

/-- The restriction of the bundles of the restriction exists. -/
theorem exists_restrictRestrict (n n' : ChainNode (ColourOperation.toFactorisation.obj τ))
    (h : n ≤ n') :
    ∃ r : MapOver (functionsTestHom X (ChainNode.discHom (restrictPoints_disjoint A o φ) h))
        (restrictTorsor A o φ n') (restrictTorsor A o φ n),
      ∀ hn : n'.support.Nonempty, r.hom ≫ (restrictMap A o φ n).hom =
        (restrictMap A o φ n').hom ≫ (A.restrict (o.lift_mono h hn)).hom := by
  by_cases hn : n'.support.Nonempty
  · exact ⟨(restrictMap A o φ n).lift ((restrictMap A o φ n').comp (A.restrict (o.lift_mono h hn)))
      _ (functionsTestHom_restrictBase A o φ h hn), fun _ => MapOver.lift_hom_fst _ _ _ _⟩
  · have := isEmpty_disc (restrictPoints A o φ) n' hn
    exact ⟨(exists_mapOver_of_isEmpty (restrictTorsor A o φ n) (restrictTorsor A o φ n') _).some,
      fun h' => absurd h' hn⟩

/-- The restriction of the bundles of the restriction. -/
def restrictRestrict (n n' : ChainNode (ColourOperation.toFactorisation.obj τ)) (h : n ≤ n') :
    MapOver (functionsTestHom X (ChainNode.discHom (restrictPoints_disjoint A o φ) h))
      (restrictTorsor A o φ n') (restrictTorsor A o φ n) :=
  (exists_restrictRestrict A o φ n n' h).choose

/-- It is that on the curve. -/
theorem restrictRestrict_hom_fst {n n' : ChainNode (ColourOperation.toFactorisation.obj τ)}
    (h : n ≤ n') (hn : n'.support.Nonempty) :
    (restrictRestrict A o φ n n' h).hom ≫ (restrictMap A o φ n).hom =
      (restrictMap A o φ n').hom ≫ (A.restrict (o.lift_mono h hn)).hom :=
  (exists_restrictRestrict A o φ n n' h).choose_spec hn

/-- Along a reflexive step it is the identity. -/
theorem restrictRestrict_refl (n : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    (restrictRestrict A o φ n n (le_refl n)).hom = 𝟙 _ := by
  by_cases hn : n.support.Nonempty
  · apply (restrictMap A o φ n).isPullback.hom_ext
    · rw [restrictRestrict_hom_fst A o φ _ hn, A.restrict_refl, Category.comp_id, Category.id_comp]
    · refine (restrictRestrict A o φ n n (le_refl n)).isPullback.w.trans ?_
      rw [Category.id_comp, functionsTestHom,
        show ChainNode.discHom (restrictPoints_disjoint A o φ) (le_refl n) = 𝟙 _ from
          PuncturedDiscData.Hom.ext rfl,
        CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id, Category.comp_id]
  · have := isEmpty_disc (restrictPoints A o φ) n hn
    exact hom_ext_of_isEmpty (restrictTorsor A o φ n).proj _ _

/-- They compose. -/
theorem restrictRestrict_trans (n n' n'' : ChainNode (ColourOperation.toFactorisation.obj τ))
    (h : n ≤ n') (h' : n' ≤ n'') :
    (restrictRestrict A o φ n' n'' h').hom ≫ (restrictRestrict A o φ n n' h).hom =
      (restrictRestrict A o φ n n'' (h.trans h')).hom := by
  by_cases hn : n''.support.Nonempty
  · have hn' : n'.support.Nonempty := hn.mono h'.1
    apply (restrictMap A o φ n).isPullback.hom_ext
    · rw [Category.assoc, restrictRestrict_hom_fst A o φ h hn', ← Category.assoc,
        restrictRestrict_hom_fst A o φ h' hn, Category.assoc, A.restrict_trans,
        restrictRestrict_hom_fst A o φ (h.trans h') hn]
    · refine Eq.trans ?_ (restrictRestrict A o φ n n'' (h.trans h')).isPullback.w.symm
      rw [Category.assoc, (restrictRestrict A o φ n n' h).isPullback.w, ← Category.assoc,
        (restrictRestrict A o φ n' n'' h').isPullback.w, Category.assoc]
      exact congrArg (_ ≫ ·) (ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))
  · have := isEmpty_disc (restrictPoints A o φ) n'' hn
    exact hom_ext_of_isEmpty (restrictTorsor A o φ n'').proj _ _

/-- A chain at the points of the restriction, given by its bundles and restrictions. -/
def pointOf (T : (n : ChainNode (ColourOperation.toFactorisation.obj τ)) → SchemeTorsor G
      (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc (restrictPoints A o φ)))))
    (r : ∀ (n n' : ChainNode (ColourOperation.toFactorisation.obj τ)) (h : n ≤ n'),
      MapOver (functionsTestHom X (ChainNode.discHom (restrictPoints_disjoint A o φ) h))
        (T n') (T n))
    (hr : ∀ n, (r n n (le_refl n)).hom = 𝟙 _)
    (ht : ∀ (n n' n'' : ChainNode (ColourOperation.toFactorisation.obj τ)) (h : n ≤ n')
      (h' : n' ≤ n''), (r n' n'' h').hom ≫ (r n n' h).hom = (r n n'' (h.trans h')).hom) :
    ChainPoint.{u, w} X G :=
  ChainPoint.ofRestrictions (restrictPoints A o φ) (restrictPoints_disjoint A o φ) T r hr ht

/-- The chain of the restriction. -/
def restrictPoint : ChainPoint.{u, w} X G :=
  pointOf A o φ (restrictTorsor A o φ) (restrictRestrict A o φ) (restrictRestrict_refl A o φ)
    (restrictRestrict_trans A o φ)

/-- The chain on discs of the restriction. -/
def restrictChain : ColourChain.{u, w} X G :=
  ⟨τ, restrictPoint A o φ, rfl⟩

/-- The map from a chain on the curve to its restriction. -/
def toRestrict : CrossChain A (restrictChain A o φ) where
  operation := o
  map := φ
  points_eq _ := rfl
  restriction n := ⟨restrictBase A o φ n, isDiscToCurve_restrictBase A o φ n, restrictMap A o φ n⟩
  naturality h hn := restrictRestrict_hom_fst A o φ h hn

end LanglandsSpectral.CrossChain
