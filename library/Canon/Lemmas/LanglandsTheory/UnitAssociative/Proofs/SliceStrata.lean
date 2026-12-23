import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Proofs.SliceDimension
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SlicePositions

/-!
# Strata of the chains of two steps over a point of their whole

Let a point of the whole of two steps have position `ν` at its rational points.  A family of the
chains of steps over it over a domain of finite type has an open part where the steps have shapes
`l₀`, `l₁`, and families of rational points there over one point of the whole, pairwise not
isomorphic, have dimension at most half of `⟨2ρ, l₀ + l₁ - ν⟩`.  So bounds on the values of a
crystal at points with steps of given shapes give the strata of the injectivity in the top degree.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 5.1.4.

## Main results

* `LanglandsTheory.UnitAssociative.exists_ringKrullDim_le_of_fibreFamily`: dimensions in one fibre.
* `LanglandsTheory.UnitAssociative.exists_open_stratum_of_stepSlice`: the open part and its bound.
* `LanglandsTheory.UnitAssociative.exists_strata_of_stepSlice`: the strata.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation DerivedGeometry LanglandsSpectral HopfAlgebra
open LanglandsTheory.Translations (stepsOperation stepSlice stepSliceParams isHecke_stepsOperation
  isHecke_outputPart)
open LanglandsTheory.Hecke
open LanglandsTheory.LoopFamilies (HasStepPosition nodeAt firstStepNode)
open DerivedGeometry.Prestack (dgPoints valueTuple)
open SatakeTheory.PointFibre (constantPoint)
open scoped TensorProduct Simplicial

noncomputable section

namespace LanglandsTheory.UnitAssociative

/-- If rational points of a family with a morphism between their objects are equal, so are
points read through isomorphisms of the algebras of their objects with the field. -/
theorem map_eq_of_nonempty_hom {k : Type u} [Field k] {W : ClassicalPrestack k} {b : W.obj}
    (h : ∀ (z z' : W.obj) (ψ : b ⟶ z) (ψ' : b ⟶ z') (e : W.p.obj z = CommAlgCat.of k k)
      (e' : W.p.obj z' = CommAlgCat.of k k), Nonempty (z ⟶ z') →
      W.p.map ψ ≫ eqToHom e = W.p.map ψ' ≫ eqToHom e')
    {y y' : W.obj} (φ : b ⟶ y) (φ' : b ⟶ y') (e : W.p.obj y ≅ CommAlgCat.of k k)
    (e' : W.p.obj y' ≅ CommAlgCat.of k k) (χ : y ⟶ y') :
    W.p.map φ ≫ e.hom = W.p.map φ' ≫ e'.hom := by
  have hlift : ∀ {y : W.obj} (φ : b ⟶ y) (e : W.p.obj y ≅ CommAlgCat.of k k),
      ∃ (z : W.obj) (ψ : b ⟶ z) (hz : W.p.obj z = CommAlgCat.of k k),
        W.p.map ψ ≫ eqToHom hz = W.p.map φ ≫ e.hom ∧ Nonempty (z ⟶ y) ∧ Nonempty (y ⟶ z) := by
    intro y φ e
    obtain ⟨z, ψ, hψ⟩ := W.exists_lift b (W.p.map φ ≫ e.hom)
    have hz : W.p.obj z = CommAlgCat.of k k := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hψ
    have hm : W.p.map ψ = (W.p.map φ ≫ e.hom) ≫ eqToHom hz.symm :=
      (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hψ).trans (by simp)
    have := W.isStronglyCocartesian φ
    have := W.isStronglyCocartesian ψ
    have := IsHomLift.map W.p φ
    have := IsHomLift.map W.p ψ
    obtain ⟨θ, -, -⟩ := Functor.IsStronglyCocartesian.universal_property W.p (W.p.map ψ) ψ
      (eqToHom hz ≫ e.inv) _ (show W.p.map φ = _ by rw [hm]; simp) φ
    obtain ⟨θ', -, -⟩ := Functor.IsStronglyCocartesian.universal_property W.p (W.p.map φ) φ
      (e.hom ≫ eqToHom hz.symm) _ (show W.p.map ψ = _ by rw [hm]; simp) ψ
    exact ⟨z, ψ, hz, by rw [hm]; simp, ⟨θ⟩, ⟨θ'⟩⟩
  obtain ⟨z, ψ, hz, hψ, ⟨θ⟩, -⟩ := hlift φ e
  obtain ⟨z', ψ', hz', hψ', -, ⟨θ'⟩⟩ := hlift φ' e'
  rw [← hψ, ← hψ']
  exact h z z' ψ ψ' hz hz' ⟨θ ≫ χ ≫ θ'⟩

section Slice

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : IsReductive k H) (T : BorelTorus k H Λ)

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- A point over an algebra isomorphic to the field is a rational point. -/
theorem exists_eq_constantPoint {A : CommAlgCat.{u} k} (e : A ≅ CommAlgCat.of k k)
    (P : testScheme A ⟶ X) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, P = constantPoint x (A : Type u) := by
  have hleft : (testHom e.inv).left = Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
    congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => e.inv.hom.commutes c))
  have hP : testHom e.inv ≫ testHom e.hom ≫ P = P := by
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, e.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp]
  refine ⟨Over.homMk (testHom e.hom ≫ P).left ((Over.w (testHom e.hom ≫ P)).trans ?_), ?_⟩
  · exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => rfl))).trans
      (Spec.map_id _)
  refine Over.OverMorphism.ext ((congrArg CommaMorphism.left hP).symm.trans ?_)
  exact congrArg (· ≫ (testHom e.hom ≫ P).left) hleft

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- A chain over the field is at one rational point of the curve. -/
theorem exists_points_eq_constantPoint (V : ChainFibre k H X (outputPart (stepsOperation 1)))
    (e : V.1.algebra ≅ CommAlgCat.of k k) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
      ∀ i, V.1.points i = constantPoint x (V.1.algebra : Type u) := by
  have hop : V.1.operation = outputPart (stepsOperation 1) := V.2
  have : Subsingleton (Label V.1.operation) := by rw [hop]; infer_instance
  obtain ⟨i₀⟩ : Nonempty (Label V.1.operation) := by rw [hop]; infer_instance
  obtain ⟨x, hx⟩ := exists_eq_constantPoint e (V.1.points i₀)
  exact ⟨x, fun i => Subsingleton.elim i₀ i ▸ hx⟩

variable (v : ChainFibre k H X (outputPart (stepsOperation 1)))

include hH in
/-- **A family of rational points of the chains of steps in one fibre has dimension at most half
of the difference of the positions.** -/
theorem exists_ringKrullDim_le_of_fibreFamily {ν : Λ →+ ℤ} (hν : T.IsDominant ν)
    (hwhole : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
      (V : ChainFibre k H X (outputPart (stepsOperation 1))) (_ : v ⟶ V)
      (hV : ∀ i, V.1.points i = constantPoint x (V.1.algebra : Type u))
      (e : V.1.algebra ≅ CommAlgCat.of k k),
        HasStepPosition ht T hV e
          (nodeAt V.2.symm (ChainPoint.startNode (isHecke_outputPart 1)))
          (nodeAt V.2.symm (ChainPoint.endNode (isHecke_outputPart 1))) ν)
    {l : Fin 2 → (Λ →+ ℤ)} (hl : ∀ i, T.IsDominant (l i)) (b : (stepSlice 1 v).obj)
    [Algebra.FiniteType k b.1.1.algebra] [_root_.IsReduced (b.1.1.algebra : Type u)]
    [Nontrivial b.1.1.algebra]
    (hfib : ∀ s s' : (stepSlice 1 v).p.obj b ⟶ CommAlgCat.of k k,
      ClassicalPrestack.valueAt (stepSliceParams 1 v) b ≫ s =
        ClassicalPrestack.valueAt (stepSliceParams 1 v) b ≫ s')
    (hsep : ∀ (z z' : (stepSlice 1 v).obj) (ψ : b ⟶ z) (ψ' : b ⟶ z')
      (e : (stepSlice 1 v).p.obj z = CommAlgCat.of k k)
      (e' : (stepSlice 1 v).p.obj z' = CommAlgCat.of k k), Nonempty (z ⟶ z') →
      (stepSlice 1 v).p.map ψ ≫ eqToHom e = (stepSlice 1 v).p.map ψ' ≫ eqToHom e')
    (hsteps : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
      (y : (stepSlice 1 v).obj) (_ : b ⟶ y)
      (hy : ∀ i, y.1.1.points i = constantPoint x (y.1.1.algebra : Type u))
      (e : y.1.1.algebra ≅ CommAlgCat.of k k),
        HasStepPosition ht T hy e
          (nodeAt y.1.2.symm (ChainPoint.startNode (isHecke_stepsOperation 1)))
          (nodeAt y.1.2.symm firstStepNode) (l 0) ∧
        HasStepPosition ht T hy e (nodeAt y.1.2.symm firstStepNode)
          (nodeAt y.1.2.symm (ChainPoint.endNode (isHecke_stepsOperation 1))) (l 1)) :
    ∃ d : ℕ, 2 * (d : ℤ) ≤ (l 0 + l 1 - ν) T.twoRho ∧ ringKrullDim b.1.1.algebra ≤ d := by
  let o := toOutputPart (stepsOperation.{u} 1)
  let param :=
    sliceParam (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor o v b
  obtain ⟨φ₀⟩ := exists_algHom_of_finiteType (k := k) (B := (b.1.1.algebra : Type u))
  let s₀ : b.1.1.algebra ⟶ CommAlgCat.of k k := CommAlgCat.ofHom φ₀
  let u₀ : v.1.algebra ⟶ CommAlgCat.of k k := param ≫ s₀
  have hu : ∀ s, param ≫ s = u₀ := fun s =>
    (congrArg (· ≫ s) (valueAt_sliceParams _ _ _ _ _ b).symm).trans
      ((hfib s s₀).trans (congrArg (· ≫ s₀) (valueAt_sliceParams _ _ _ _ _ b)))
  -- the specialisation of `v` at the point under the family
  obtain ⟨V, g, hg⟩ := (operationFibre (chainBase k H X) chainBase_exists_lift
    chainBase_existsUnique_factor (outputPart (stepsOperation 1))).exists_lift v u₀
  have hVk : V.1.algebra = CommAlgCat.of k k := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ u₀ g hg
  let e₀ := eqToIso hVk
  have hge : g.1.map ≫ e₀.hom = u₀ :=
    LoopFamilies.map_comp_eqToHom (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ u₀ g hg) hVk
  obtain ⟨x, hV⟩ := exists_points_eq_constantPoint V e₀
  obtain ⟨t, ht⟩ := LoopFamilies.exists_uniformizer x
  let W := LoopFamilies.wholeOf b.1
  let τ := transportObj_snd (chainBase k H X) chainBase_exists_lift o b.1
  have hp : param = u₀ ≫ CommAlgCat.ofHom (Algebra.ofId k b.1.1.algebra) :=
    LoopFamilies.hom_eq_of_points (B := b.1.1.algebra) fun z => (hu z).trans
      ((Category.comp_id u₀).symm.trans
        ((congrArg (u₀ ≫ ·) (CommAlgCat.hom_ext (Subsingleton.elim _ _))).trans
          (Category.assoc _ _ _).symm))
  obtain ⟨χ₀, ⟨hχ₀, hgχ⟩, -⟩ := chainBase_existsUnique_factor g.1 b.2.1
    (Prod.mkHom (eqToHom (V.2.trans W.2.symm))
      (e₀.hom ≫ CommAlgCat.ofHom (Algebra.ofId k b.1.1.algebra) ≫ eqToHom τ))
    (Prod.ext ((congrArg (· ≫ eqToHom (V.2.trans W.2.symm))
        (fiber_map_fst (chainBase k H X) g)).trans
        ((eqToHom_trans _ _).trans (fiber_map_fst (chainBase k H X) b.2).symm)) (by
      change g.1.map ≫ e₀.hom ≫ _ = b.2.1.map
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hge)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp.symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)))))))
  let χ : V ⟶ W := ⟨χ₀, IsHomLift.of_fac' _ _ _ V.2 W.2
    ((congrArg Prod.fst hχ₀).trans ((congrArg _ (Category.id_comp _)).trans
      (eqToHom_trans _ _)).symm)⟩
  let F := operationTransport (chainBase k H X) chainBase_exists_lift
    chainBase_existsUnique_factor o
  let b' : (stepSlice 1 V).obj :=
    (⟨b.1, χ⟩ : (F.toFunctor ⋙ coyoneda.obj (op V)).Elements)
  -- points under it are points under `b`
  let toV : (stepSlice 1 V).obj → (stepSlice 1 v).obj := fun y =>
    (⟨y.1, g ≫ y.2⟩ : (F.toFunctor ⋙ coyoneda.obj (op v)).Elements)
  have hgχ' : g ≫ χ = b.2 := Functor.Fiber.hom_ext hgχ
  let under : ∀ {y : (stepSlice 1 V).obj}, (b' ⟶ y) → (b ⟶ toV y) := fun {y} φ =>
    CategoryOfElements.homMk b (toV y) φ.1
      (((congrArg (· ≫ F.map φ.1) hgχ'.symm).trans (Category.assoc _ _ _)).trans
        (congrArg (g ≫ ·) φ.2))
  have : Algebra.FiniteType k b'.1.1.algebra := ‹Algebra.FiniteType k b.1.1.algebra›
  have : _root_.IsReduced (b'.1.1.algebra : Type u) :=
    ‹_root_.IsReduced (b.1.1.algebra : Type u)›
  have : Nontrivial b'.1.1.algebra := ‹Nontrivial b.1.1.algebra›
  refine LoopFamilies.exists_ringKrullDim_le_of_stepSlice ht T hH V hV b' e₀.hom
    (fun z => LoopFamilies.hom_eq_of_ground e₀ _ _) (hl 0) (hl 1) hν
    (fun V' g' hV' e _ => hwhole ht V' (g ≫ g') hV' e)
    (fun y φ hy e => hsteps ht (toV y) (under φ) hy e)
    fun y y' φ φ' e e' η _ => ?_
  exact map_eq_of_nonempty_hom hsep (under φ) (under φ') e e'
    (CategoryOfElements.homMk (toV y) (toV y') η.1
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) η.2)))

variable
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)
  (w : RootedFibre k H X (outputPart (stepsOperation 1))) {ν : Λ →+ ℤ} (hν : T.IsDominant ν)
  (hwhole : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    (V : ChainFibre k H X (outputPart (stepsOperation 1))) (_ : forgetObj w ⟶ V)
    (hV : ∀ i, V.1.points i = constantPoint x (V.1.algebra : Type u))
    (e : V.1.algebra ≅ CommAlgCat.of k k),
      HasStepPosition ht T hV e
        (nodeAt V.2.symm (ChainPoint.startNode (isHecke_outputPart 1)))
        (nodeAt V.2.symm (ChainPoint.endNode (isHecke_outputPart 1))) ν)
  (hbridge : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    (y : ChainFibre k H X (stepsOperation 1)) (Y : RootedFibre k H X (stepsOperation 1))
    (_ : y ⟶ forgetObj Y) (hy : ∀ i, y.1.points i = constantPoint x (y.1.algebra : Type u))
    (e : y.1.algebra ≅ CommAlgCat.of k k), (Y.1.chain.algebra ≅ CommAlgCat.of k k) →
    ∀ l : Fin 2 → (Λ →+ ℤ), (∀ i, ∃ G : (grassmannianGerbe k H X 0).obj,
      IsStep i Y.1 G.obj.point ∧ G.obj.HasPosition T (l i)) →
      HasStepPosition ht T hy e
        (nodeAt y.2.symm (ChainPoint.startNode (isHecke_stepsOperation 1)))
        (nodeAt y.2.symm firstStepNode) (l 0) ∧
      HasStepPosition ht T hy e (nodeAt y.2.symm firstStepNode)
        (nodeAt y.2.symm (ChainPoint.endNode (isHecke_stepsOperation 1))) (l 1))
  (hlift : ∀ a : (stepSlice 1 (forgetObj w)).obj,
    IsDomain ((stepSlice 1 (forgetObj w)).p.obj a) →
    Algebra.FiniteType k ((stepSlice 1 (forgetObj w)).p.obj a) →
      ∃ (z : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
          (toOutputPart (stepsOperation 1))) w).obj)
        (m : a ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
          (toOutputPart (stepsOperation 1)) w).obj z),
        IsDomain z.1.1.chain.algebra ∧ Algebra.FiniteType k z.1.1.chain.algebra ∧
          Function.Injective ((stepSlice 1 (forgetObj w)).p.map m).hom)

include hH hinv hpush hmul hcomp hν hwhole hbridge hlift in
/-- **The open part of a family of chains of two steps, with the bound of its fibres.** -/
theorem exists_open_stratum_of_stepSlice (a : (stepSlice 1 (forgetObj w)).obj)
    [IsDomain ((stepSlice 1 (forgetObj w)).p.obj a)]
    [Algebra.FiniteType k ((stepSlice 1 (forgetObj w)).p.obj a)] :
    ∃ g : (stepSlice 1 (forgetObj w)).p.obj a, g ≠ 0 ∧
      ∃ (l : Fin 2 → (Λ →+ ℤ)) (r : ℕ), (∀ i, T.IsDominant (l i)) ∧
        2 * (r : ℤ) ≤ (l 0 + l 1 - ν) T.twoRho ∧
        (∀ {z : (stepSlice 1 (forgetObj w)).obj} (φ : a ⟶ z) (K : Type u) [Field K]
          [Algebra k K] [IsAlgClosed K]
          (τ : (stepSlice 1 (forgetObj w)).p.obj z ⟶ CommAlgCat.of k K),
          τ.hom (((stepSlice 1 (forgetObj w)).p.map φ).hom g) ≠ 0 →
            ∃ (z' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
                (toOutputPart (stepsOperation 1))) w).obj)
              (j : z ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
                (toOutputPart (stepsOperation 1)) w).obj z')
              (e : z'.1.1.chain.algebra ≅ CommAlgCat.of k K),
              (stepSlice 1 (forgetObj w)).p.map j ≫ e.hom = τ ∧
              ∀ i, ∃ G : (grassmannianGerbe k H X 0).obj, IsStep i z'.1.1 G.obj.point ∧
                HasPositionShape G.obj T (l i) ∧
                (Nonempty (z'.1.1.chain.algebra ≅ CommAlgCat.of k k) →
                  G.obj.HasPosition T (l i))) ∧
        ∀ b : (stepSlice 1 (forgetObj w)).obj,
          Algebra.FiniteType k ((stepSlice 1 (forgetObj w)).p.obj b) →
          _root_.IsReduced ((stepSlice 1 (forgetObj w)).p.obj b) →
          (∀ s : (stepSlice 1 (forgetObj w)).p.obj b ⟶ CommAlgCat.of k k,
            ∃ (z : (stepSlice 1 (forgetObj w)).obj) (φ : a ⟶ z) (ψ : b ⟶ z)
              (e : (stepSlice 1 (forgetObj w)).p.obj z = CommAlgCat.of k k),
              (stepSlice 1 (forgetObj w)).p.map ψ ≫ eqToHom e = s ∧
                ((stepSlice 1 (forgetObj w)).p.map φ).hom g ≠ 0) →
          (∀ s s' : (stepSlice 1 (forgetObj w)).p.obj b ⟶ CommAlgCat.of k k,
            ClassicalPrestack.valueAt (stepSliceParams 1 (forgetObj w)) b ≫ s =
              ClassicalPrestack.valueAt (stepSliceParams 1 (forgetObj w)) b ≫ s') →
          (∀ (z z' : (stepSlice 1 (forgetObj w)).obj) (ψ : b ⟶ z) (ψ' : b ⟶ z')
            (e : (stepSlice 1 (forgetObj w)).p.obj z = CommAlgCat.of k k)
            (e' : (stepSlice 1 (forgetObj w)).p.obj z' = CommAlgCat.of k k), Nonempty (z ⟶ z') →
            (stepSlice 1 (forgetObj w)).p.map ψ ≫ eqToHom e =
              (stepSlice 1 (forgetObj w)).p.map ψ' ≫ eqToHom e') →
          ringKrullDim ((stepSlice 1 (forgetObj w)).p.obj b) ≤ r := by
  let S := stepSlice 1 (forgetObj w)
  obtain ⟨z₀, m, hd, hft, hm⟩ := hlift a ‹_› ‹_›
  obtain ⟨g, hg, l, hl, hshape⟩ :=
    exists_open_sliceStepPositions hR @hR' hH T hinv @hpush hmul @hcomp w m hm
  -- families of rational points on the open part in one fibre
  have hdim : ∀ b : S.obj, Algebra.FiniteType k (S.p.obj b) → _root_.IsReduced (S.p.obj b) →
      Nontrivial (S.p.obj b) →
      (∀ s : S.p.obj b ⟶ CommAlgCat.of k k, ∃ (z : S.obj) (φ : a ⟶ z) (ψ : b ⟶ z)
        (e : S.p.obj z = CommAlgCat.of k k),
        S.p.map ψ ≫ eqToHom e = s ∧ (S.p.map φ).hom g ≠ 0) →
      (∀ s s' : S.p.obj b ⟶ CommAlgCat.of k k,
        ClassicalPrestack.valueAt (stepSliceParams 1 (forgetObj w)) b ≫ s =
          ClassicalPrestack.valueAt (stepSliceParams 1 (forgetObj w)) b ≫ s') →
      (∀ (z z' : S.obj) (ψ : b ⟶ z) (ψ' : b ⟶ z') (e : S.p.obj z = CommAlgCat.of k k)
        (e' : S.p.obj z' = CommAlgCat.of k k), Nonempty (z ⟶ z') →
        S.p.map ψ ≫ eqToHom e = S.p.map ψ' ≫ eqToHom e') →
      ∃ d : ℕ, 2 * (d : ℤ) ≤ (l 0 + l 1 - ν) T.twoRho ∧ ringKrullDim (S.p.obj b) ≤ d := by
    intro b hb hb' hb'' hspec hfib hsep
    have : Algebra.FiniteType k b.1.1.algebra := hb
    have : _root_.IsReduced (b.1.1.algebra : Type u) := hb'
    have : Nontrivial b.1.1.algebra := hb''
    refine exists_ringKrullDim_le_of_fibreFamily hH T (forgetObj w) hν @hwhole hl b hfib hsep
      fun ht y φb hy e => ?_
    let ey : S.p.obj y ≅ CommAlgCat.of k k := e
    obtain ⟨z, φ, ψ, ez, hz, hne⟩ := hspec (S.p.map φb ≫ ey.hom)
    have := S.isStronglyCocartesian ψ
    have := IsHomLift.map S.p φb
    obtain ⟨θ, ⟨hθ, -⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property S.p (S.p.map ψ) ψ
      (eqToHom ez ≫ ey.inv) _
      (show S.p.map φb = _ by rw [← Category.assoc, hz]; simp) φb
    have hθ' : eqToHom ez ≫ ey.inv = S.p.map θ :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ _ _ _ _ _ hθ
    obtain ⟨z', -, j, e', -, -, hpos⟩ := hshape (φ ≫ θ) k ey.hom (by
      have hh : S.p.map (φ ≫ θ) ≫ ey.hom = S.p.map φ ≫ eqToHom ez := by
        rw [Functor.map_comp, ← hθ']
        simp
      intro h0
      apply hne
      have h1 : (S.p.map φ ≫ eqToHom ez).hom g = 0 := by
        rw [← hh]
        exact h0
      exact (ConcreteCategory.bijective_of_isIso (eqToHom ez)).1
        (h1.trans (map_zero (eqToHom ez).hom).symm))
    exact hbridge ht y.1 z'.1 j.1 hy e e' l fun i => (hpos i).imp fun G hG => ⟨hG.1, hG.2.2 ⟨e'⟩⟩
  -- one rational point of the open part
  obtain ⟨s, hs⟩ : ∃ s : S.p.obj a ⟶ CommAlgCat.of k k, s.hom g ≠ 0 := by
    by_contra hno
    refine hg (IsNilpotent.eq_zero ?_)
    exact @HopfPoint.isNilpotent_of_forall_algHom_eq_zero k _ (S.p.obj a) _ _ ‹_› k _ _ _ _
      fun φ => by_contra fun hφ => hno ⟨CommAlgCat.ofHom φ, hφ⟩
  obtain ⟨b₀, ψ₀, hψ₀⟩ := S.exists_lift a s
  have hb₀ : S.p.obj b₀ = CommAlgCat.of k k := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hψ₀
  have hψ₀' : S.p.map ψ₀ = s ≫ eqToHom hb₀.symm :=
    (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hψ₀).trans (by simp)
  have hgroundEq : ∀ f f' : S.p.obj b₀ ⟶ CommAlgCat.of k k, f = f' :=
    LoopFamilies.hom_eq_of_ground (eqToIso hb₀)
  have hne₀ : (S.p.map ψ₀).hom g ≠ 0 := by
    rw [hψ₀']
    exact (map_ne_zero_iff _ (CommAlgCat.algEquivOfIso (eqToIso hb₀.symm)).injective).2 hs
  let E := (CommAlgCat.algEquivOfIso (eqToIso hb₀)).symm
  obtain ⟨d, hd₀, -⟩ := hdim b₀ (Algebra.FiniteType.equiv inferInstance E)
    (isReduced_of_injective E.symm.toAlgHom.toRingHom E.symm.injective)
    E.symm.toEquiv.nontrivial
    (fun s' => ⟨b₀, ψ₀, 𝟙 b₀, hb₀, hgroundEq _ _, hne₀⟩)
    (fun s' s'' => congrArg (_ ≫ ·) (hgroundEq s' s''))
    fun z z' ψ ψ' e e' _ => hgroundEq _ _
  refine ⟨g, hg, l, ((l 0 + l 1 - ν) T.twoRho / 2).toNat, hl, by omega, ?_, ?_⟩
  · intro z φ K _ _ _ τ hτ
    obtain ⟨z', -, j, e, -, he, hpos⟩ := hshape φ K τ hτ
    exact ⟨z', j, e, he, hpos⟩
  intro b hb hb' hspec hfib hsep
  rcases subsingleton_or_nontrivial (S.p.obj b) with hsub | hnt
  · rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  obtain ⟨d', hd', hle⟩ := hdim b hb hb' hnt hspec hfib hsep
  exact hle.trans (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega)))

include hH hinv hpush hmul hcomp hν hwhole hbridge hlift in
/-- **The strata of the chains of two steps over a point of their whole**: if the values of a
crystal at field points with steps of shapes `l` vanish above `-⟨2ρ, l₀ + l₁⟩` at the points with a
property `Q`, then they are strata for the injectivity in degree `-⟨2ρ, ν⟩`. -/
theorem exists_strata_of_stepSlice
    {M : Prestack.qcohHo.obj (op (stepSlice 1 (forgetObj w)).deRham)}
    (Q : (stepSlice 1 (forgetObj w)).obj → Prop)
    (hvals : ∀ l : Fin 2 → (Λ →+ ℤ), (∀ i, T.IsDominant (l i)) →
      ∀ z : (stepSlice 1 (forgetObj w)).obj, IsField ((stepSlice 1 (forgetObj w)).p.obj z) →
      ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
        (z' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
          (toOutputPart (stepsOperation 1))) w).obj)
        (_ : z ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
          (toOutputPart (stepsOperation 1)) w).obj z')
        (_ : z'.1.1.chain.algebra ≅ CommAlgCat.of k K),
        (∀ i, ∃ G : (grassmannianGerbe k H X 0).obj, IsStep i z'.1.1 G.obj.point ∧
          HasPositionShape G.obj T (l i) ∧
          (Nonempty (z'.1.1.chain.algebra ≅ CommAlgCat.of k k) → G.obj.HasPosition T (l i))) →
        Q z →
        ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
          (y : (dgPoints (stepSlice 1 (forgetObj w)).deRham : SSet.{u + 1}) _⦋0⦌),
          (dgPoints.algebra (stepSlice 1 (forgetObj w)).deRham).app _ y = algebraVertex R' →
            IsFieldAlgebra R' → ClassicalPrestack.classicalPointAt y = z →
              ∀ n, -((l 0 + l 1) T.twoRho) < n → ∀ i, ((valueTuple
                (stepSlice 1 (forgetObj w)).deRham M.as.as y).obj
                  i).toDGModule.HomologyVanishes n) :
    ∀ a : (stepSlice 1 (forgetObj w)).obj, IsDomain ((stepSlice 1 (forgetObj w)).p.obj a) →
      Algebra.FiniteType k ((stepSlice 1 (forgetObj w)).p.obj a) →
      ∃ (g₀ : (stepSlice 1 (forgetObj w)).p.obj a) (r : ℕ), g₀ ≠ 0 ∧
        (∀ (z : (stepSlice 1 (forgetObj w)).obj) (φ : a ⟶ z),
          IsField ((stepSlice 1 (forgetObj w)).p.obj z) →
          ((stepSlice 1 (forgetObj w)).p.map φ).hom g₀ ≠ 0 → Q z →
          ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
            (y : (dgPoints (stepSlice 1 (forgetObj w)).deRham : SSet.{u + 1}) _⦋0⦌),
            (dgPoints.algebra (stepSlice 1 (forgetObj w)).deRham).app _ y = algebraVertex R' →
              IsFieldAlgebra R' → ClassicalPrestack.classicalPointAt y = z →
                ∀ n, -(ν T.twoRho) - 2 * (r : ℤ) < n → ∀ i, ((valueTuple
                  (stepSlice 1 (forgetObj w)).deRham M.as.as y).obj
                    i).toDGModule.HomologyVanishes n) ∧
        ∀ b : (stepSlice 1 (forgetObj w)).obj,
          Algebra.FiniteType k ((stepSlice 1 (forgetObj w)).p.obj b) →
          _root_.IsReduced ((stepSlice 1 (forgetObj w)).p.obj b) →
          (∀ s : (stepSlice 1 (forgetObj w)).p.obj b ⟶ CommAlgCat.of k k,
            ∃ (z : (stepSlice 1 (forgetObj w)).obj) (φ : a ⟶ z) (ψ : b ⟶ z)
              (e : (stepSlice 1 (forgetObj w)).p.obj z = CommAlgCat.of k k),
              (stepSlice 1 (forgetObj w)).p.map ψ ≫ eqToHom e = s ∧
                ((stepSlice 1 (forgetObj w)).p.map φ).hom g₀ ≠ 0) →
          (∀ s s' : (stepSlice 1 (forgetObj w)).p.obj b ⟶ CommAlgCat.of k k,
            ClassicalPrestack.valueAt (stepSliceParams 1 (forgetObj w)) b ≫ s =
              ClassicalPrestack.valueAt (stepSliceParams 1 (forgetObj w)) b ≫ s') →
          (∀ (z z' : (stepSlice 1 (forgetObj w)).obj) (ψ : b ⟶ z) (ψ' : b ⟶ z')
            (e : (stepSlice 1 (forgetObj w)).p.obj z = CommAlgCat.of k k)
            (e' : (stepSlice 1 (forgetObj w)).p.obj z' = CommAlgCat.of k k), Nonempty (z ⟶ z') →
            (stepSlice 1 (forgetObj w)).p.map ψ ≫ eqToHom e =
              (stepSlice 1 (forgetObj w)).p.map ψ' ≫ eqToHom e') →
          ringKrullDim ((stepSlice 1 (forgetObj w)).p.obj b) ≤ r := by
  intro a ha ha'
  obtain ⟨g, hg, l, r, hl, hr, hshape, hdim⟩ := exists_open_stratum_of_stepSlice hH T hR @hR' hinv
    @hpush hmul @hcomp w hν @hwhole @hbridge hlift a
  refine ⟨g, r, hg, fun z φ hz hne hQ R' y hy hR'' hyz n hn => ?_, hdim⟩
  let S := stepSlice 1 (forgetObj w)
  let _ : Field (S.p.obj z) := hz.toField
  let K := AlgebraicClosure (S.p.obj z)
  let τ : S.p.obj z ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (S.p.obj z) K)
  obtain ⟨z', j, e, -, hpos⟩ := hshape φ K τ
    ((map_ne_zero_iff _ (algebraMap (S.p.obj z) K).injective).2 hne)
  refine hvals l hl z hz K z' j e hpos hQ R' y hy hR'' hyz n (lt_of_le_of_lt ?_ hn)
  simp only [AddMonoidHom.sub_apply] at hr
  omega

end Slice

end LanglandsTheory.UnitAssociative

end
