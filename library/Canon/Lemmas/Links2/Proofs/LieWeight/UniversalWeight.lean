import Canon.Lemmas.Links2.Proofs.LieAlgebra.Symmetrisation
import Canon.Lemmas.Links2.Proofs.LieWeight.Numbered
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.BaseChange

/-!
# The universal weight system

The proofs evaluate Jacobi diagrams with structure constants that are variables.  These are the
structure constants of a Lie algebra with an invariant form in an orthonormal basis
(`Published2.Links.LieWeight.exists_lieAlgebra`), and the values are those of the official weight
systems of this Lie algebra.  On an interval the products are read in the other direction, so that
the values differ by the antipode of the enveloping algebra; for open diagrams with legs of one
colour the basis vectors are read as minus the variables of the legs.

## Main results

* `Published2.Links.LieWeight.exists_wordValue_eq`: the value for any values of the words of labels.
* `Published2.Links.LieWeight.exists_algEquiv_evalIntervalMap`: the value in the enveloping algebra.
* `Published2.Links.LieWeight.evalOpenMap_eq`: the value of open diagrams.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.UniversalWeight Canon.FiniteType.JacobiDiagram
open Published2.Links.Jacobi Jacobi Jacobi.Diagram Jacobi.TangleDiagram Published2.LieWeight

namespace Published2.Links.LieWeight

section Word

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type} {β : Type*} [Fintype β] [DecidableEq β]
  {L : Type*} [LieRing L] [LieAlgebra (Coeff R C β) L] {b : Module.Basis β (Coeff R C β) L}
  {B : LinearMap.BilinForm (Coeff R C β) L} {M : Type*} [AddCommGroup M] [Module (Coeff R C β) M]

/-- **The value of a diagram for any values of words of labels** is the image of the official tensor
of the diagram, with its univalent vertices in any order on a line, under the linear map given by
the values of the words and the variables of the legs; the sign is that of the number of trivalent
vertices. -/
theorem exists_wordValue_eq (hs : B.IsSymm) (hi : B.lieInvariant L)
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hf : ∀ i j k, B ⁅b i, b j⁆ (b k) = (constants R C β).f i j k) {T : TangleDiagram Unit}
    {D : JacobiDiagram X C} (σ : T.V ≃ Fin D.numVertices) (τ : T.L ≃ Tip D)
    (hm : ∀ a, D.mate (halfEdgeEquiv σ τ a) = halfEdgeEquiv σ τ (T.graph.pair a))
    (W : (X.Component → List β) → M) :
    ∃ F : TensorAlgebra (Coeff R C β) L →ₗ[Coeff R C β] M,
      (∀ a : Tip D → β,
        F ((T.legs ()).map fun x => TensorAlgebra.ι (Coeff R C β) (b (a (τ x)))).prod =
          (∏ j, legVar (R := R) (D.colour j) (a (.inr j))) •
            W fun x => List.ofFn fun p => a (.inl ⟨x, p⟩)) ∧
        wordValue (R := R) W D = (-1 : ℤ) ^ D.numVertices • F (tensor B b T) := by
  obtain ⟨F, hF⟩ := exists_linearMap_legs b τ fun a =>
    (∏ j, legVar (R := R) (D.colour j) (a (.inr j))) •
      W fun x => List.ofFn fun p => a (.inl ⟨x, p⟩)
  exact ⟨F, hF, sum_labelling_smul hs hi hB hf σ τ hm (legVar (R := R)) W F hF⟩

end Word

section Extension

variable {R A E U : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup E] [Module R E]
  [Module A E] [IsScalarTower R A E] [AddCommGroup U] [Module A U] {X : Skeleton} {C S : Type}
  {κ : S → SiteKind}

/-- A linear map on the space of diagrams is given, after the change of coefficients, by a linear
map on the official space with more coefficients, if this holds for the diagrams. -/
theorem apply_eq_baseChange (f : StarredSpace R X C →ₗ[R] E) (e : E →ₗ[A] U)
    (q : StarredSpace R X C →ₗ[R] TangleSpace R κ) (u : TangleSpace A κ →ₗ[A] U)
    (h : ∀ D hD, e (f (JacobiModule.mk D hD)) =
      u (SkeinStructure.LoopExpansion.baseChange (algebraMap R A) κ (q (JacobiModule.mk D hD))))
    (x : StarredSpace R X C) :
    e (f x) = u (SkeinStructure.LoopExpansion.baseChange (algebraMap R A) κ (q x)) := by
  let _ : Module R U := Module.compHom U (algebraMap R A)
  have : IsScalarTower R A U := .of_algebraMap_smul fun _ _ => rfl
  let G : StarredSpace R X C →ₗ[R] U :=
    { toFun := fun x => u (SkeinStructure.LoopExpansion.baseChange (algebraMap R A) κ (q x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by
        rw [map_smul, map_smulₛₗ, map_smul, algebraMap_smul, RingHom.id_apply] }
  exact LinearMap.congr_fun (f := e.restrictScalars R ∘ₗ f) (g := G)
    (JacobiModule.linearMap_ext h) x

end Extension

section Line

variable {R : Type*} [CommRing R] {β : Type*} [Fintype β] [DecidableEq β]
  {L : Type*} [LieRing L] [LieAlgebra (Coeff R Empty β) L] {b : Module.Basis β (Coeff R Empty β) L}
  {B : LinearMap.BilinForm (Coeff R Empty β) L}

/-- The only site of a diagram on an interval. -/
def lineSites : Unit ≃ Skeleton.interval.Component ⊕ Empty where
  toFun _ := .inl (.inr 0)
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    rintro ((x | x) | x)
    exacts [x.elim0, congrArg (Sum.inl ∘ Sum.inr) (Subsingleton.elim 0 x), x.elim]

variable (R) in
/-- The space of diagrams on an interval. -/
def lineSpaceEquiv : StarredSpace R Skeleton.interval Empty ≃ₗ[R] LineSpace R :=
  spaceEquiv R lineSites fun _ => rfl

/-- The value of a diagram on an interval is its official value in the enveloping algebra of the Lie
algebra, followed by the antipode. -/
theorem algHom_evalInterval (hs : B.IsSymm) (hi : B.lieInvariant L)
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hf : ∀ i j k, B ⁅b i, b j⁆ (b k) = (constants R Empty β).f i j k)
    (e : (constants R Empty β).Env →ₐ[Coeff R Empty β]
      UniversalEnvelopingAlgebra (Coeff R Empty β) L)
    (he : ∀ i, e ((constants R Empty β).gen i) = UniversalEnvelopingAlgebra.ι _ (b i))
    {T : TangleDiagram Unit} {D : JacobiDiagram Skeleton.interval Empty}
    (m : Matching (T.embedSites (isPartialInv_equiv lineSites)) D) :
    e (evalInterval R β D) = UniversalEnvelopingAlgebra.hopfAlgebra.antipode (Coeff R Empty β) L
      (universal B hs hi b (isUnit_det_toMatrix hB) (TangleSpace.of _ _ T)) := by
  have h0 : IsEmpty (Fin D.numLegs) := ⟨fun j => (D.colour j).elim⟩
  rw [universal_of]
  refine (map_sum e _ _).trans ((Finset.sum_congr rfl fun ℓ _ => ?_).trans
    (antipode_tensor hs hi hB hf m.vertex m.leg m.mate_apply (legs_map_leg m)).symm)
  refine (map_smul e _ _).trans (congrArg₂ (· • ·) ?_ ?_)
  · exact (congrArg _ (Finset.prod_of_isEmpty _)).trans (mul_one _)
  · rw [map_list_prod, List.map_reverse, List.map_ofFn]
    exact congrArg (fun v => (List.ofFn v).reverse.prod) (funext fun p => he _)

/-- **The value of diagrams on an interval** is the official weight system of the Lie algebra,
followed by the antipode, when the algebra of the structure constants is taken as the enveloping
algebra. -/
theorem exists_algEquiv_evalIntervalMap [Algebra ℚ R] (hs : B.IsSymm) (hi : B.lieInvariant L)
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hf : ∀ i j k, B ⁅b i, b j⁆ (b k) = (constants R Empty β).f i j k) :
    ∃ e : (constants R Empty β).Env ≃ₐ[Coeff R Empty β]
        UniversalEnvelopingAlgebra (Coeff R Empty β) L,
      (∀ i, e ((constants R Empty β).gen i) = UniversalEnvelopingAlgebra.ι _ (b i)) ∧
        ∀ x : StarredSpace R Skeleton.interval Empty, e (evalIntervalMap R β x) =
          UniversalEnvelopingAlgebra.hopfAlgebra.antipode (Coeff R Empty β) L
            (universal B hs hi b (isUnit_det_toMatrix hB)
              (SkeinStructure.LoopExpansion.baseChange (algebraMap R (Coeff R Empty β)) _
                (lineSpaceEquiv R x))) := by
  obtain ⟨e, he⟩ := MetrisedConstants.exists_algEquiv (constants R Empty β) b fun i j =>
    (lie_eq_sum hB i j).trans (Finset.sum_congr rfl fun k _ => by rw [hf])
  refine ⟨e, he, apply_eq_baseChange (evalIntervalMap R β) e.toLinearMap
    (lineSpaceEquiv R).toLinearMap
    (UniversalEnvelopingAlgebra.hopfAlgebra.antipode (Coeff R Empty β) L ∘ₗ
      universal B hs hi b (isUnit_det_toMatrix hB)) fun D hD => ?_⟩
  obtain ⟨T, ⟨m⟩⟩ := exists_matching_embedSites lineSites D hD
  have h : lineSpaceEquiv R (JacobiModule.mk D hD) = TangleSpace.of R _ T := spaceEquiv_mk R _ m hD
  refine (congrArg e (evalIntervalMap_mk R β D hD)).trans
    ((algHom_evalInterval hs hi hB hf e he m).trans ?_)
  refine congrArg (fun y => UniversalEnvelopingAlgebra.hopfAlgebra.antipode (Coeff R Empty β) L
    (universal B hs hi b (isUnit_det_toMatrix hB) y)) ?_
  exact ((congrArg _ h).trans (SkeinStructure.LoopExpansion.baseChange_of _ _ T)).symm

end Line

section Open

variable {R : Type*} [CommRing R] {β : Type*} [Fintype β] [DecidableEq β]
  {L : Type*} [LieRing L] [LieAlgebra (Coeff R Unit β) L] {b : Module.Basis β (Coeff R Unit β) L}
  {B : LinearMap.BilinForm (Coeff R Unit β) L}

/-- The value of an open diagram with legs of one colour is its official value in the symmetric
algebra, with the basis vectors read as minus the variables of the legs. -/
theorem evalOpen_eq (hs : B.IsSymm) (hi : B.lieInvariant L)
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hf : ∀ i j k, B ⁅b i, b j⁆ (b k) = (constants R Unit β).f i j k) {T : TangleDiagram Unit}
    {D : JacobiDiagram (Skeleton.circles 0) Unit}
    (m : Matching (T.embedSites (isPartialInv_equiv openSites)) D) :
    evalOpen R β D = SymmetricAlgebra.lift (b.constr (Coeff R Unit β) fun a => -legVar () a)
      (symmetric B hs hi b (isUnit_det_toMatrix hB) (TangleSpace.of _ _ T)) := by
  rw [symmetric_of]
  exact (lift_tensor (legVar ()) hs hi hB hf m.vertex m.leg m.mate_apply).symm

/-- **The value of open diagrams with legs of one colour** is the official weight system of open
diagrams, with the basis vectors read as minus the variables of the legs. -/
theorem evalOpenMap_eq [Algebra ℚ R] (hs : B.IsSymm) (hi : B.lieInvariant L)
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hf : ∀ i j k, B ⁅b i, b j⁆ (b k) = (constants R Unit β).f i j k)
    (x : OpenJacobiSpace R Unit) :
    evalOpenMap R β x = SymmetricAlgebra.lift (b.constr (Coeff R Unit β) fun a => -legVar () a)
      (symmetric B hs hi b (isUnit_det_toMatrix hB)
        (SkeinStructure.LoopExpansion.baseChange (algebraMap R (Coeff R Unit β)) _
          (openSpaceEquiv R x))) := by
  refine apply_eq_baseChange (evalOpenMap R β) LinearMap.id (openSpaceEquiv R).toLinearMap
    ((SymmetricAlgebra.lift (b.constr (Coeff R Unit β) fun a => -legVar () a)).toLinearMap ∘ₗ
      symmetric B hs hi b (isUnit_det_toMatrix hB)) (fun D hD => ?_) x
  obtain ⟨T, ⟨m⟩⟩ := exists_matching_embedSites openSites D hD
  refine (evalOpenMap_mk R β D hD).trans ((evalOpen_eq hs hi hB hf m).trans ?_)
  refine congrArg (fun y => SymmetricAlgebra.lift (b.constr (Coeff R Unit β) fun a => -legVar () a)
    (symmetric B hs hi b (isUnit_det_toMatrix hB) y)) ?_
  exact ((congrArg _ (openSpaceEquiv_mk R m hD)).trans
    (SkeinStructure.LoopExpansion.baseChange_of _ _ T)).symm

end Open

end Published2.Links.LieWeight

