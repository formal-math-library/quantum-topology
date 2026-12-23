import Canon.Lemmas.LanglandsTheory.DetRatio.RunDiscSquare
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines

/-!
# Maps of the bundles over the algebras of the discs

A map of chains on the curve with a compatible map of the algebras of two chains on discs takes
the bundle under a node over the second algebra to that under a node over the first, compatibly
with the morphism of the bundles on the curve.  So maps of the values of a line carried by the
morphisms on the curve are carried by those over the algebras of the discs.

## Main definitions

* `LanglandsTheory.baseCutMap`, `LanglandsTheory.baseCutHom`

## Main results

* `LanglandsTheory.carries_baseCutHom`, `LanglandsTheory.existsUnique_carries_toBaseCut`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Pulled

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {O O' O₁ O₁' : (bunStack X G).obj} {R R' : CommAlgCat.{u} k}
  (φ : BunPoint.algebra O ⟶ R) (φ' : BunPoint.algebra O' ⟶ R')
  (φ₁ : BunPoint.algebra O₁ ⟶ R) (φ₁' : BunPoint.algebra O₁' ⟶ R') (ν : R ⟶ R')
  (ψ : O ⟶ O') (ψ₁ : O₁ ⟶ O₁')

/-- A point pulled back along a map of algebras. -/
abbrev pulledPoint : (bunStack X G).obj :=
  (⟨R, (BunPoint.torsor O).pullback (X ◁ testHom φ)⟩ : BunPoint X G)

/-- The morphism to it. -/
abbrev toPulled : O ⟶ pulledPoint φ :=
  { map := φ, torsor := MapOver.ofPullback _ _ }

/-- A commuting square of maps of algebras, on the product with the curve. -/
theorem whiskerLeft_comm {R₀ R₁ S S' : CommAlgCat.{u} k} {a : R₀ ⟶ S} {b : S ⟶ S'} {c : R₀ ⟶ R₁}
    {d : R₁ ⟶ S'} (h : a ≫ b = c ≫ d) :
    X ◁ testHom b ≫ X ◁ testHom a = X ◁ testHom d ≫ X ◁ testHom c := by
  rw [← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, h,
    PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp]

variable (hν : φ ≫ ν = BunPoint.Hom.map ψ ≫ φ') (hν₁ : φ₁ ≫ ν = BunPoint.Hom.map ψ₁ ≫ φ₁')

/-- A morphism of points, on the points pulled back. -/
def pulledMap : MapOver (X ◁ testHom ν) (BunPoint.torsor (pulledPoint φ'))
    (BunPoint.torsor (pulledPoint φ)) :=
  (MapOver.ofPullback _ _).lift ((MapOver.ofPullback _ _).comp (BunPoint.Hom.torsor ψ))
    (X ◁ testHom ν) (whiskerLeft_comm hν)

/-- It lies over the morphism. -/
theorem pulledMap_fst :
    (pulledMap φ φ' ν ψ hν).hom ≫ (BunPoint.torsor O).pullbackFst _ =
      (BunPoint.torsor O').pullbackFst _ ≫ (BunPoint.Hom.torsor ψ).hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- On points that are inverse images it lies over the map between the torsors. -/
theorem pulledMap_comp {R₀ R₁ : CommAlgCat.{u} k} {Z Z' : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor G Z} {P' : SchemeTorsor G Z'} {w : X ⊗ testScheme R₀ ⟶ Z}
    {w' : X ⊗ testScheme R₁ ⟶ Z'} (α : R₀ ⟶ R) (α' : R₁ ⟶ R') (ν : R ⟶ R')
    (χ : ((⟨R₀, P.pullback w⟩ : BunPoint X G) : (bunStack X G).obj) ⟶
      (⟨R₁, P'.pullback w'⟩ : BunPoint X G))
    (hχ : α ≫ ν = BunPoint.Hom.map χ ≫ α') {h : P'.tot ⟶ P.tot}
    (he : (BunPoint.Hom.torsor χ).hom ≫ P.pullbackFst w = P'.pullbackFst w' ≫ h) :
    (pulledMap (O := (⟨R₀, P.pullback w⟩ : BunPoint X G))
        (O' := (⟨R₁, P'.pullback w'⟩ : BunPoint X G)) α α' ν χ hχ).hom ≫ (P.pullback w).pullbackFst (X ◁ testHom α) ≫ P.pullbackFst w =
      ((P'.pullback w').pullbackFst (X ◁ testHom α') ≫ P'.pullbackFst w') ≫ h :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.pullbackFst w)
    (pulledMap_fst (O := (⟨R₀, P.pullback w⟩ : BunPoint X G))
      (O' := (⟨R₁, P'.pullback w'⟩ : BunPoint X G)) α α' ν χ hχ)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans (Category.assoc _ _ _).symm)))

/-- The morphism of the points pulled back. -/
abbrev pulledHom : pulledPoint φ ⟶ pulledPoint φ' :=
  { map := ν, torsor := pulledMap φ φ' ν ψ hν }

/-- It commutes with the morphisms to them. -/
theorem toPulled_pulledHom : toPulled φ ≫ pulledHom φ φ' ν ψ hν = ψ ≫ toPulled φ' :=
  BunPoint.Hom.ext hν (pulledMap_fst φ φ' ν ψ hν)

/-- **Maps of values carried by two morphisms are carried by those of the points pulled back.** -/
theorem carries_pulledHom {L : StackLine (bunStack X G)}
    {a : L.module O → L.module O₁} {a' : L.module O' → L.module O₁'}
    {b : L.module (pulledPoint φ) →ₗ[R] L.module (pulledPoint φ₁)}
    {b' : L.module (pulledPoint φ') →ₗ[R'] L.module (pulledPoint φ₁')}
    (hb : L.Carries (toPulled φ) (toPulled φ₁) a b)
    (hb' : L.Carries (toPulled φ') (toPulled φ₁') a' b') (ha : L.Carries ψ ψ₁ a a') :
    L.Carries (pulledHom φ φ' ν ψ hν) (pulledHom φ₁ φ₁' ν ψ₁ hν₁) b b' := by
  intro x
  have hx : x ∈ Submodule.span ((bunStack X G).p.obj (pulledPoint φ))
      (Set.range (L.map (toPulled φ))) := by
    rw [L.span_range_map]; trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, rfl⟩ := hz
    rw [← L.map_comp, toPulled_pulledHom φ φ' ν ψ hν, L.map_comp, hb', ha, hb, ← L.map_comp,
      ← L.map_comp, toPulled_pulledHom φ₁ φ₁' ν ψ₁ hν₁]
  | zero => simp only [map_zero]
  | add z z' _ _ h h' => simp only [map_add, h, h']
  | smul r z _ h =>
    rw [L.map_smul]
    refine (b'.map_smul _ _).trans ?_
    rw [h]
    exact (L.map_smul (pulledHom φ₁ φ₁' ν ψ₁ hν₁) r (b z)).symm.trans
      (congrArg (fun y => L.map (pulledHom φ₁ φ₁' ν ψ₁ hν₁) y) (b.map_smul r z).symm)

omit ψ ψ₁ in
/-- Between two bundles over one algebra a map of values extends once to the values pulled back. -/
theorem existsUnique_carries_toPulled {R₀ : CommAlgCat.{u} k}
    {P P₁ : SchemeTorsor G (X ⊗ testScheme R₀)} (φ : R₀ ⟶ R) (L : StackLine (bunStack X G))
    (a : L.module (⟨R₀, P⟩ : BunPoint X G) →ₗ[R₀] L.module (⟨R₀, P₁⟩ : BunPoint X G)) :
    ∃! b : L.module (pulledPoint (O := (⟨R₀, P⟩ : BunPoint X G)) φ) →ₗ[R]
        L.module (pulledPoint (O := (⟨R₀, P₁⟩ : BunPoint X G)) φ),
      L.Carries (toPulled (O := (⟨R₀, P⟩ : BunPoint X G)) φ)
        (toPulled (O := (⟨R₀, P₁⟩ : BunPoint X G)) φ) a b := by
  have : Module.Invertible R₀ (L.module (⟨R₀, P⟩ : BunPoint X G)) :=
    L.invertible (⟨R₀, P⟩ : BunPoint X G)
  have : Module.Invertible R (L.module (pulledPoint (O := (⟨R₀, P⟩ : BunPoint X G)) φ)) :=
    L.invertible (pulledPoint (O := (⟨R₀, P⟩ : BunPoint X G)) φ)
  let i : L.module (⟨R₀, P⟩ : BunPoint X G) →ₛₗ[φ.hom.toRingHom]
      L.module (pulledPoint (O := (⟨R₀, P⟩ : BunPoint X G)) φ) :=
    { toFun := L.map (toPulled (O := (⟨R₀, P⟩ : BunPoint X G)) φ)
      map_add' := map_add _
      map_smul' := fun r x => L.map_smul (toPulled (O := (⟨R₀, P⟩ : BunPoint X G)) φ) r x }
  let j : L.module (⟨R₀, P₁⟩ : BunPoint X G) →ₛₗ[φ.hom.toRingHom]
      L.module (pulledPoint (O := (⟨R₀, P₁⟩ : BunPoint X G)) φ) :=
    { toFun := L.map (toPulled (O := (⟨R₀, P₁⟩ : BunPoint X G)) φ)
      map_add' := map_add _
      map_smul' := fun r x => L.map_smul (toPulled (O := (⟨R₀, P₁⟩ : BunPoint X G)) φ) r x }
  exact existsUnique_semilinear_extension (τ := RingHom.id R) (i := i) (L.span_range_map _)
    (fun _ => rfl) (j.comp a)

end Pulled

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B) (f' : CrossChain A' B') (g : A ⟶ A')
  (ν : B.chain.algebra ⟶ B'.chain.algebra) (hν : f.map ≫ ν = GlobalChain.Hom.map g ≫ f'.map)
  {n n₁ : ChainNode B.chain.operation} {n' n₁' : ChainNode B'.chain.operation}
  {hn : n.punctured = ∅} {hn' : n'.punctured = ∅} {hn₁ : n₁.punctured = ∅}
  {hn₁' : n₁'.punctured = ∅}
  (hD : f.operation.lift (B.node n) ≤
    (f'.operation.lift (B'.node n')).lift (GlobalChain.Hom.operation g))
  (hD₁ : f.operation.lift (B.node n₁) ≤
    (f'.operation.lift (B'.node n₁')).lift (GlobalChain.Hom.operation g))

/-- The morphism of the bundles on the curve. -/
abbrev cutHom (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    f.cutPoint n hn ⟶ f'.cutPoint n' hn' :=
  GlobalChain.cutMap g (D := f.cut n hn) (c := f'.cut n' hn') hD

/-- The map of the bundles over the algebras of the discs. -/
def baseCutMap (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    MapOver (X ◁ testHom ν) (baseCut f' n' hn') (baseCut f n hn) :=
  pulledMap (O := f.cutPoint n hn) (O' := f'.cutPoint n' hn') f.map f'.map ν
    (cutHom f f' g hD hn hn') hν

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The map to the bundle of the chain is that to the bundle on the curve and that of it. -/
theorem baseCutFst_hom (hn : n.punctured = ∅) :
    (baseCutFst f n hn).hom =
      (BunPoint.torsor (f.cutPoint n hn)).pullbackFst (X ◁ testHom f.map) ≫
        (A.torsor (f.operation.lift (B.node n))).pullbackFst
          (GlobalNode.wholeCurve A.points _ (f.lift_punctured_eq_empty hn)) :=
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- On the bundles of the chains it is the map of chains followed by restriction. -/
theorem baseCutMap_fst :
    (baseCutMap f f' g ν hν hD hn hn').hom ≫ (baseCutFst f n hn).hom =
      (baseCutFst f' n' hn').hom ≫ (GlobalChain.Hom.torsor g _).hom ≫ (A.restrict hD).hom := by
  rw [baseCutFst_hom, baseCutFst_hom, baseCutMap]
  exact pulledMap_comp (R₀ := A.algebra) (R₁ := A'.algebra) f.map f'.map ν
    (cutHom f f' g hD hn hn') hν
    (GlobalChain.cutMap_pullbackFst g (D := f.cut n hn) (c := f'.cut n' hn') hD)

/-- It as a morphism of points of the stack of bundles. -/
def baseCutHom (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    baseCutPoint f n hn ⟶ baseCutPoint f' n' hn' :=
  { map := ν, torsor := baseCutMap f f' g ν hν hD hn hn' }

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- **Maps of values carried on the curve are carried over the algebras of the discs.** -/
theorem carries_baseCutHom {L : StackLine (bunStack X (hopfGroup k H))}
    {a : f.LineRatio L n n₁ hn hn₁} {a' : f'.LineRatio L n' n₁' hn' hn₁'}
    {b : L.module (baseCutPoint f n hn) →ₗ[B.chain.algebra] L.module (baseCutPoint f n₁ hn₁)}
    {b' : L.module (baseCutPoint f' n' hn') →ₗ[B'.chain.algebra]
      L.module (baseCutPoint f' n₁' hn₁')}
    (hb : L.Carries (toBaseCut f n hn) (toBaseCut f n₁ hn₁) a b)
    (hb' : L.Carries (toBaseCut f' n' hn') (toBaseCut f' n₁' hn₁') a' b')
    (ha : L.Carries (cutHom f f' g hD hn hn') (cutHom f f' g hD₁ hn₁ hn₁') a a') :
    L.Carries (baseCutHom f f' g ν hν hD hn hn') (baseCutHom f f' g ν hν hD₁ hn₁ hn₁') b b' :=
  carries_pulledHom (O := f.cutPoint n hn) (O' := f'.cutPoint n' hn')
    (O₁ := f.cutPoint n₁ hn₁) (O₁' := f'.cutPoint n₁' hn₁') f.map f'.map f.map f'.map ν
    (cutHom f f' g hD hn hn') (cutHom f f' g hD₁ hn₁ hn₁') hν hν hb hb' ha

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- **A map of values on the curve extends once to the values over the algebra of the discs.** -/
theorem existsUnique_carries_toBaseCut (L : StackLine (bunStack X (hopfGroup k H)))
    (a : f.LineRatio L n n₁ hn hn₁) :
    ∃! b : L.module (baseCutPoint f n hn) →ₗ[B.chain.algebra] L.module (baseCutPoint f n₁ hn₁),
      L.Carries (toBaseCut f n hn) (toBaseCut f n₁ hn₁) a b :=
  existsUnique_carries_toPulled (R₀ := A.algebra) (P := BunPoint.torsor (f.cutPoint n hn))
    (P₁ := BunPoint.torsor (f.cutPoint n₁ hn₁)) f.map L a

end LanglandsTheory

end
