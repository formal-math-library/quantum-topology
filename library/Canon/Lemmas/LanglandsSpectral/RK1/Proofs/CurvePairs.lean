import Canon.Lemmas.LanglandsSpectral.RK1.CurveTransport
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TransportedProduct
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.RestrictTransport

/-!
# The torsors of a formal section along a curve are those of the pulled back connection

A point of `V` over `R` and a classical point of the de Rham space of a curve `X` over `B` give a
pair over `R ⊗ B`.  Along `f : X ⟶ A` the torsors of a formal section at these pairs are those of
the bundles with connection of the inverse image of the torsor along `f × V`, by the transports.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main definitions

* `LanglandsSpectral.tensorPairs`: the pairs over the tensor products.

## Main results

* `LanglandsSpectral.exists_natTrans_pairTorsors`: the comparison of the torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat DeRhamCrystal
open LanglandsStatement LanglandsStatement.RankOne
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open LanglandsStatement.CentralTwistFixtures
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open scoped MonObj TensorProduct

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

section Pairs

variable (V X : Over (Spec (CommRingCat.of k)))

/-- A point read through an isomorphism of functors is natural along a commutative square. -/
theorem map_pointThrough {D N : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (e : D ≅ N)
    {B B' T T' : CommAlgCat.{u} k} (i : B ⟶ T) (i' : B' ⟶ T') (g : T ⟶ T') (h : B ⟶ B')
    (w : i ≫ g = h ≫ i') {x : (algSpec (CommRingCat.of k)).obj (op (N.obj B)) ⟶ X}
    {x' : (algSpec (CommRingCat.of k)).obj (op (N.obj B')) ⟶ X}
    (hx : (algSpec (CommRingCat.of k)).map (N.map h).op ≫ x = x') :
    (algSpec (CommRingCat.of k)).map (D.map g).op ≫ (algSpec (CommRingCat.of k)).map (D.map i).op ≫
        (algSpec (CommRingCat.of k)).map (e.inv.app B).op ≫ x =
      (algSpec (CommRingCat.of k)).map (D.map i').op ≫
        (algSpec (CommRingCat.of k)).map (e.inv.app B').op ≫ x' := by
  subst hx
  have h' : e.inv.app B ≫ D.map i ≫ D.map g = N.map h ≫ e.inv.app B' ≫ D.map i' := by
    rw [← D.map_comp, w, D.map_comp, e.inv.naturality_assoc]
  simp only [← Functor.map_comp_assoc, ← op_comp, Category.assoc, h']

/-- A point read through an isomorphism of functors and back. -/
theorem hom_pointThrough {D N : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (e : D ≅ N)
    {B T : CommAlgCat.{u} k} (i : B ⟶ T)
    (x : (algSpec (CommRingCat.of k)).obj (op (N.obj B)) ⟶ X) :
    (algSpec (CommRingCat.of k)).map (e.hom.app T).op ≫
        (algSpec (CommRingCat.of k)).map (D.map i).op ≫
          (algSpec (CommRingCat.of k)).map (e.inv.app B).op ≫ x =
      (algSpec (CommRingCat.of k)).map (N.map i).op ≫ x := by
  have h' : e.inv.app B ≫ D.map i ≫ e.hom.app T = N.map i := by
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp_assoc, ← op_comp, Category.assoc, h']

/-- The point of `X` of a tensor pair. -/
abbrev tensorPairSnd (a : SchemePoint V × ReductionPoint X) :
    (algSpec (CommRingCat.of k)).obj
      (op ((discreteReduction k).obj (pointValues a.2 a.1.1))) ⟶ X :=
  (algSpec (CommRingCat.of k)).map
      ((discreteReduction k).map (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeRight : a.2.1.obj →ₐ[k] a.1.1 ⊗[k] a.2.1.obj))).op ≫
    (algSpec (CommRingCat.of k)).map ((discreteReductionIso k).inv.app a.2.1.obj).op ≫ a.2.2

/-- The points of `V` of the tensor pairs are natural. -/
theorem map_tensorPairFst {a b : SchemePoint V × ReductionPoint X} (φ : a ⟶ b) :
    algHomEquivSpec (Algebra.TensorProduct.map φ.1.1.hom φ.2.1.hom.hom) ≫
        algHomEquivSpec Algebra.TensorProduct.includeLeft ≫ pointMap a.1 =
      algHomEquivSpec Algebra.TensorProduct.includeLeft ≫ pointMap b.1 := by
  rw [← algHomEquivSpec_comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    algHomEquivSpec_comp_assoc]
  exact congrArg (_ ≫ ·) φ.1.2

/-- The points of `X` of the tensor pairs are natural. -/
theorem map_tensorPairSnd {a b : SchemePoint V × ReductionPoint X} (φ : a ⟶ b) :
    (algSpec (CommRingCat.of k)).map ((discreteReduction k).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.map φ.1.1.hom φ.2.1.hom.hom))).op ≫
      tensorPairSnd V X a = tensorPairSnd V X b :=
  map_pointThrough X (discreteReductionIso k) _ _ _ φ.2.1.hom
    (CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeRight _ _)) φ.2.2

/-- **The pairs over the tensor products.** -/
def tensorPairs : SchemePoint V × ReductionPoint X ⥤ PairPoints V X where
  obj a := ⟨⟨pointValues a.2 a.1.1,
      algHomEquivSpec Algebra.TensorProduct.includeLeft ≫ pointMap a.1⟩, tensorPairSnd V X a⟩
  map φ := ⟨⟨CommAlgCat.ofHom (Algebra.TensorProduct.map φ.1.1.hom φ.2.1.hom.hom),
      map_tensorPairFst V X φ⟩, map_tensorPairSnd V X φ⟩
  map_id _ := CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _
    (CommAlgCat.hom_ext Algebra.TensorProduct.map_id))
  map_comp _ _ := CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _
    (CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp _ _ _ _)))

/-- They lie over the tensor products. -/
theorem tensorPairs_alg :
    tensorPairs V X ⋙ PairPoints.alg =
      (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V)).prod
        (ReductionPoint.forget X) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) :=
  rfl

/-- The reduced point of a tensor pair is the classical point. -/
theorem reducedPoint_tensorPairs (a : SchemePoint V × ReductionPoint X) :
    reducedPoint ((tensorPairs V X).obj a) =
      (algSpec (CommRingCat.of k)).map ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeRight : a.2.1.obj →ₐ[k] a.1.1 ⊗[k] a.2.1.obj))).op ≫ a.2.2 :=
  hom_pointThrough X (discreteReductionIso k) _ _

end Pairs

variable {A V X : Over (Spec (CommRingCat.of k))}

/-- The reduced point of a pair moved by a morphism. -/
theorem reducedPoint_pairMap {A' : Over (Spec (CommRingCat.of k))} (f : A ⟶ A')
    (c : PairPoints V A) : reducedPoint ((pairMap f).obj c) = reducedPoint c ≫ f :=
  (Category.assoc _ _ _).symm

/-- A lift moved along a map of algebras lifts the moved point. -/
theorem reductionInclusion_map_comp {B T : CommAlgCat.{u} k} (i : B ⟶ T)
    {l : (algSpec (CommRingCat.of k)).obj (op B) ⟶ X}
    {x : (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj B)) ⟶ X}
    (hl : ReductionPoint.reductionInclusion B ≫ l = x) (g : X ⟶ A) :
    ReductionPoint.reductionInclusion T ≫ (algSpec (CommRingCat.of k)).map i.op ≫ l ≫ g =
      (algSpec (CommRingCat.of k)).map ((CommAlgCat.nilradicalReduction k).map i).op ≫ x ≫ g := by
  subst hl
  rw [← reassoc_of% (ReductionPoint.reductionInclusion_naturality i), Category.assoc]

/-- Close points, the second read along the identity. -/
theorem isCloseFst_id_comp {T : Type u} [CommRing T] [Algebra k T]
    {p q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V} (h : IsCloseFst T p q) :
    IsCloseFst T p (algHomEquivSpec (AlgHom.id k T) ≫ q) := by
  rwa [algHomEquivSpec_id, Category.id_comp]

/-- A transported map of restrictions is a transport along maps to a torsor that carry one transport
to the other. -/
theorem isTransportHom_alongMap {H : Type u} [CommRing H] [HopfAlgebra k H]
    {R R' : CommAlgCat.{u} k} {Y : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
    {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R')}
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {S S' : Type u} [CommRing S]
    [Algebra k S] [CommRing S'] [Algebra k S']
    {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R'}
    {g : parameters R' ⟶ parameters R} {n : SchemeTorsor.MapOver (X ◁ g) Q' Q}
    {τ₀ : Transport Q.proj fun T _ _ a b => IsParameterClose T a b}
    {r : SchemeTorsor.AffineRestriction Q j} {r' : SchemeTorsor.AffineRestriction Q' j'}
    {ψ : S →ₐ[k] S'} {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor}
    (hφ : IsTransported τ₀ n r r' φ)
    (hj : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ ≫ j))
    {h₁ : X ⊗ parameters R ⟶ Y} {h₂ : X ⊗ parameters R' ⟶ Y} {s : SchemeTorsor.MapOver h₁ Q E}
    {s' : SchemeTorsor.MapOver h₂ Q' E} (hs : n.hom ≫ s.hom = s'.hom)
    {Rel : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) →
        ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) → Prop}
    {τ : Transport E.proj Rel}
    (hτ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) (q)
      (h : IsParameterClose T (p ≫ Q.proj) q),
      ∃ h', τ₀.map p q h ≫ s.hom = τ.map (p ≫ s.hom) (q ≫ h₁) h') :
    IsTransportHom τ (r.alongMap s) (r'.alongMap s') (ψ := ψ)
      ⟨φ.toAlgHom, φ.isEquivariant, φ.map_algebraMap⟩ := by
  intro h
  have h₀ := isParameterClose_point (m := n) hj r'
  obtain ⟨h', ht⟩ := hτ _ _ h₀
  refine (congrArg (algHomEquivSpec _ ≫ ·) (r.alongMap_point s)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.hom) (hφ h₀))).trans ?_
  refine ht.trans (τ.map_congr ?_ ?_)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hs).trans (r'.alongMap_point s').symm)
  · simp only [Category.assoc]
    rfl

variable [CharZero k] [IsAlgClosed k] [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  [Smooth A.hom] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  {S : Φ.FormalSection} (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
  {f : X ⟶ A} {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ V)}
  {m : SchemeTorsor.MapOver (f ▷ V) P E} {c : P.ConnectionAlongFst}

/-- The lift of a tensor pair moved by `f`. -/
abbrev tensorPairLift (a : SchemePoint V × ReductionPoint X) :
    (Spec (.of (pointValues a.2 a.1.1))).asOver (Spec (.of k)) ⟶ A ⊗ V :=
  pairLift ((pairMap f).obj ((tensorPairs V X).obj a))

omit [CharZero k] [IsAlgClosed k] [IsCommMonObj A] in
/-- The lift of a tensor pair moved by `f` is close to the lift with parameters. -/
theorem isCloseFst_pairLift_tensorPairs (a : SchemePoint V × ReductionPoint X) :
    IsCloseFst (pointValues a.2 a.1.1)
      (parameterLift a.2 a.1.1 ≫ X ◁ pointMap a.1 ≫ f ▷ V)
      (pairLift ((pairMap f).obj ((tensorPairs V X).obj a))) := by
  let i := CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight : a.2.1.obj →ₐ[k] a.1.1 ⊗[k] a.2.1.obj)
  have h₁ : ReductionPoint.reductionInclusion (pointValues a.2 a.1.1) ≫
      (algSpec (CommRingCat.of k)).map i.op ≫ pointLift a.2 ≫ f =
      (algSpec (CommRingCat.of k)).map ((CommAlgCat.nilradicalReduction k).map i).op ≫
        a.2.2 ≫ f :=
    reductionInclusion_map_comp i (reductionInclusion_pointLift a.2) f
  have r₁ := reductionInclusion_pointOfPair ((pairMap f).obj ((tensorPairs V X).obj a))
  have r₂ : reducedPoint ((pairMap f).obj ((tensorPairs V X).obj a)) =
      (algSpec (CommRingCat.of k)).map ((CommAlgCat.nilradicalReduction k).map i).op ≫
        a.2.2 ≫ f := by
    rw [reducedPoint_pairMap, reducedPoint_tensorPairs]
    exact Category.assoc _ _ _
  have h₂ := r₁.trans r₂
  have e₁ : (parameterLift a.2 a.1.1 ≫ X ◁ pointMap a.1 ≫ f ▷ V) ≫ fst A V =
      (algSpec (CommRingCat.of k)).map i.op ≫ pointLift a.2 ≫ f := by
    simp only [parameterLift, Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc,
      lift_fst_assoc]
    rfl
  have e₂ : (parameterLift a.2 a.1.1 ≫ X ◁ pointMap a.1 ≫ f ▷ V) ≫ snd A V =
      algHomEquivSpec Algebra.TensorProduct.includeLeft ≫ pointMap a.1 := by
    simp only [parameterLift, Category.assoc, whiskerRight_snd, whiskerLeft_snd, lift_snd_assoc]
  have e₃ : pairLift ((pairMap f).obj ((tensorPairs V X).obj a)) ≫ fst A V =
      pointOfPair ((pairMap f).obj ((tensorPairs V X).obj a)) := lift_fst _ _
  have e₄ : pairFst ((pairMap f).obj ((tensorPairs V X).obj a)) =
      algHomEquivSpec Algebra.TensorProduct.includeLeft ≫ pointMap a.1 := rfl
  have e₅ : pairLift ((pairMap f).obj ((tensorPairs V X).obj a)) ≫ snd A V =
      pairFst ((pairMap f).obj ((tensorPairs V X).obj a)) := lift_snd _ _
  unfold IsCloseFst IsClose
  constructor
  · rw [e₁, e₃]
    exact h₁.trans h₂.symm
  · exact e₂.trans (e₄.symm.trans e₅.symm)

omit [IsAlgClosed k] [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A] [Smooth A.hom] in
/-- The map of torsors on the universal point, with the closeness it needs. -/
theorem exists_transportedMap_point
    {B B' : LocalSystemPoint X (multiplicativeGroup k)} (n : B ⟶ B')
    {x x' : ReductionPoint X} (g : x ⟶ x') :
    ∃ h, algHomEquivSpec (transportedMap n g).toAlgHom ≫ (pointRestriction B x).point =
      (connectionTransport B).map ((pointRestriction B' x').point ≫ n.toBunHom.torsor.hom)
        (algHomEquivSpec (IsScalarTower.toAlgHom k (pointValues x' B'.toBunPoint.algebra)
            (pointRestriction B' x').torsor.A) ≫
          algHomEquivSpec (Algebra.TensorProduct.map n.toBunHom.map.hom g.1.hom.hom) ≫
            parameterLift x B.toBunPoint.algebra) h :=
  ⟨isParameterClose_point (isParameterClose_parameterLift _ n.toBunHom.map g) _,
    isTransported_transportedMap n g _⟩

include he₀ in
/-- **The torsors of the formal section at the tensor pairs are those of the connection.** -/
theorem exists_natTrans_pairTorsors (hc : IsCurveConnection S m c) :
    ∃ α : tensorPairs V X ⋙ pairMap f ⋙ pairTorsors S he₀ ⟶
        (pullbackPoints P c).prod (𝟭 (ReductionPoint X)) ⋙
          connectionTorsors k (LaurentPolynomial k) X,
      ∀ a, (α.app a).base = 𝟙 _ := by
  let τ := S.transport he₀
  let r := fun a => (SchemeTorsor.exists_affineRestriction E (tensorPairLift (f := f) a)).some
  let r' := fun a : SchemePoint V × ReductionPoint X =>
    (pointRestriction (pullbackPoint P c a.1) a.2).alongMap (pointToTorsor m a.1)
  choose θ hθt using fun a : SchemePoint V × ReductionPoint X =>
    (existsUnique_isTransportHom (ψ := AlgHom.id k (pointValues a.2 a.1.1))
      (Rel := IsCloseFst (A := A) (V := V)) (fun χ h => h.comp χ) (τ := τ)
      (isCloseFst_id_comp (isCloseFst_pairLift_tensorPairs (A := A) (V := V) (f := f) a))
      (fun p g b h h' => S.transport_act he₀ p g b h h') (r a) (r' a)).exists
  -- the maps of bundles with connection are transports
  have hconn : ∀ {a b : SchemePoint V × ReductionPoint X} (φ : a ⟶ b),
      IsTransportHom τ (r' a) (r' b)
        (ψ := Algebra.TensorProduct.map φ.1.1.hom φ.2.1.hom.hom)
        ⟨(transportedMap ((pullbackPoints P c).map φ.1) φ.2).toAlgHom,
          (transportedMap ((pullbackPoints P c).map φ.1) φ.2).isEquivariant,
          (transportedMap ((pullbackPoints P c).map φ.1) φ.2).map_algebraMap⟩ :=
    fun {a b} φ => isTransportHom_alongMap
      (isTransported_transportedMap ((pullbackPoints P c).map φ.1) φ.2)
      (isParameterClose_parameterLift _ φ.1.1 φ.2) (s := pointToTorsor m a.1)
      (s' := pointToTorsor m b.1) (pullbackPointBunHom_pointToTorsor m φ.1)
      fun p q h => ⟨isCloseFst_pointToTorsor m a.1 h,
        hc.transport_comp he₀ a.1 p q h (isCloseFst_pointToTorsor m a.1 h)⟩
  have hF := fun {a b : SchemePoint V × ReductionPoint X} (φ : a ⟶ b) =>
    isTransportHom_pairTorsors S he₀ ((pairMap f).map ((tensorPairs V X).map φ))
  have hj : ∀ {a b : SchemePoint V × ReductionPoint X} (φ : a ⟶ b),
      IsCloseFst _ (parameterLift b.2 b.1.1 ≫ X ◁ LanglandsSpectral.pointMap b.1 ≫ f ▷ V)
        (algHomEquivSpec (Algebra.TensorProduct.map φ.1.1.hom φ.2.1.hom.hom) ≫
          parameterLift a.2 a.1.1 ≫ X ◁ LanglandsSpectral.pointMap a.1 ≫ f ▷ V) := fun {a b} φ => by
    have h := isCloseFst_comp_whisker (V := V) f (LanglandsSpectral.pointMap a.1)
      (isParameterClose_parameterLift (R := a.1.1) φ.1.1 φ.2)
    simp only [Category.assoc] at h
    rw [← pointMap_comp φ.1 X, Category.assoc]
    exact h
  have hrel : ∀ {a b : SchemePoint V × ReductionPoint X} (φ : a ⟶ b),
      IsCloseFst _ (parameterLift b.2 b.1.1 ≫ X ◁ LanglandsSpectral.pointMap b.1 ≫ f ▷ V)
        (algHomEquivSpec (Algebra.TensorProduct.map φ.1.1.hom φ.2.1.hom.hom) ≫
          tensorPairLift (f := f) a) := fun {a b} φ =>
    (hj φ).trans ((isCloseFst_pairLift_tensorPairs a).comp _)
  have key : ∀ {a b : SchemePoint V × ReductionPoint X} (φ : a ⟶ b),
      (θ b).toAlgHom.comp
          ((pairTorsors S he₀).map ((pairMap f).map ((tensorPairs V X).map φ))).map.toAlgHom =
        (transportedMap ((pullbackPoints P c).map φ.1) φ.2).toAlgHom.comp (θ a).toAlgHom :=
    fun {a b} φ => congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
      ((existsUnique_isTransportHom (ψ := Algebra.TensorProduct.map φ.1.1.hom φ.2.1.hom.hom)
          (Rel := IsCloseFst (A := A) (V := V)) (fun χ h => h.comp χ) (τ := τ) (hrel φ)
          (fun p g b h h' => S.transport_act he₀ p g b h h') (r a) (r' b)).unique
        (IsTransportHom.comp (fun χ h => h.comp χ)
          (isCloseFst_pairLift ((pairMap f).map ((tensorPairs V X).map φ)))
          (isCloseFst_id_comp (isCloseFst_pairLift_tensorPairs (A := A) (V := V) (f := f) b))
          (fun s => rfl) (hF φ) (hθt b))
        (IsTransportHom.comp (fun χ h => h.comp χ)
          (isCloseFst_id_comp (isCloseFst_pairLift_tensorPairs (A := A) (V := V) (f := f) a))
          (hj φ) (fun s => rfl) (hθt a) (hconn φ)))
  exact ⟨{
    app := fun a => ⟨𝟙 _, θ a⟩
    naturality := fun a b φ => LocallyTrivialTorsor.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) (key φ) }, fun a => rfl⟩

end LanglandsSpectral

end
