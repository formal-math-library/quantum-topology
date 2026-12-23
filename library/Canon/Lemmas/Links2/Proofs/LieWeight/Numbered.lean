import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Links2.LieWeight.Labelling
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Linear
import Mathlib.LinearAlgebra.TensorAlgebra.Basis

/-!
# The tensor of a numbered Jacobi diagram

In an orthonormal basis the tensor of a Jacobi diagram in a metrized Lie algebra is a sum over the
labellings of the ends of its edges by basis vectors that are constant on the edges.  In the
enveloping algebra and in the symmetric algebra such a sum is a value of the weight systems of the
proofs, which have the structure constants themselves, without a sign, at the trivalent vertices.

## Main results

* `Published2.Links.LieWeight.exists_tangleDiagram`: every diagram without closed components is a
  diagram on a line.
* `Published2.Links.LieWeight.map_tensor_eq_sum_labelling`: the tensor as a sum over labellings.
* `Published2.Links.LieWeight.antipode_tensor`: its image in the enveloping algebra.
* `Published2.Links.LieWeight.lift_tensor`: its image in a commutative algebra.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.UniversalWeight Canon.FiniteType.JacobiDiagram
open Published2.Links.Jacobi Jacobi Jacobi.Diagram Jacobi.TangleDiagram Published2.LieWeight

namespace Published2.Links.LieWeight

variable {A L β M : Type*} [CommRing A] [LieRing L] [LieAlgebra A L] [Fintype β] [DecidableEq β]
  [AddCommGroup M] [Module A M] {b : Module.Basis β A L} {B : LinearMap.BilinForm A L}

/-- The matrix of a form in an orthonormal basis is invertible. -/
theorem isUnit_det_toMatrix (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    IsUnit (LinearMap.BilinForm.toMatrix b B).det := by
  have h : LinearMap.BilinForm.toMatrix b B = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hB, Matrix.one_apply]
  rw [h, Matrix.det_one]
  exact isUnit_one

/-- A bracket of basis vectors in an orthonormal basis. -/
theorem lie_eq_sum (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (i j : β) :
    ⁅b i, b j⁆ = ∑ k, B ⁅b i, b j⁆ (b k) • b k := by
  have h : ∀ x k, B x (b k) = b.repr x k := fun x k => by
    have h := congrArg (fun y => B y (b k)) (b.sum_repr x)
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hB] at h
    simpa using h.symm
  simp only [h, b.sum_repr]

variable {X : Skeleton} {C : Type} {T : TangleDiagram Unit} {D : JacobiDiagram X C}

/-- The tensor of a diagram in an orthonormal basis is a sum over the labellings of its ends that
are constant on the edges. -/
theorem map_tensor_eq_sum_labelling {inst : Fintype (Labelling D β)} (hs : B.IsSymm)
    (hi : B.lieInvariant L) (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (σ : T.V ≃ Fin D.numVertices)
    (τ : T.L ≃ Tip D)
    (hm : ∀ a, D.mate (halfEdgeEquiv σ τ a) = halfEdgeEquiv σ τ (T.graph.pair a))
    (F : TensorAlgebra A L →ₗ[A] M) :
    F (tensor B b T) = ∑ ℓ : Labelling D β,
      (∏ v, -B ⁅b (ℓ.1 (vertexEnd v 0)), b (ℓ.1 (vertexEnd v 1))⁆ (b (ℓ.1 (vertexEnd v 2)))) •
        F ((T.legs ()).map fun x => TensorAlgebra.ι A (b (ℓ.1 (.inr (τ x))))).prod := by
  have hb := isUnit_det_toMatrix hB
  have h : tensor B b T = _ :=
    map_tensor_eq_sum (AlgHom.id _ _) (isMetrized_ofLieAlgebra hs hi hb) hb T
  let e : (HalfEdge T.V T.L → β) ≃ (D.Ends → β) := (halfEdgeEquiv σ τ).arrowCongr (Equiv.refl β)
  have he : ∀ l a, e l (halfEdgeEquiv σ τ a) = l a := fun l a =>
    congrArg l ((halfEdgeEquiv σ τ).symm_apply_apply a)
  have hc : ∀ l, T.graph.IsColoring l ↔ ∀ a, e l (D.mate a) = e l a := fun l => by
    constructor
    · intro h a
      obtain ⟨a, rfl⟩ := (halfEdgeEquiv σ τ).surjective a
      rw [hm, he, he, h]
    · intro h a
      have := h (halfEdgeEquiv σ τ a)
      rwa [hm, he, he] at this
  rw [h, map_sum]
  simp only [labellingWeight_of_orthonormal hB T, ite_smul, zero_smul, apply_ite F, map_smul,
    map_zero]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  refine Fintype.sum_equiv (e.subtypeEquiv hc) _ _ fun l => ?_
  refine congrArg₂ (· • ·) ?_ ?_
  · rw [← σ.prod_comp]
    exact Finset.prod_congr rfl fun v _ => by
      simp only [Equiv.subtypeEquiv_apply]
      rw [show (vertexEnd (σ v) 0 : D.Ends) = halfEdgeEquiv σ τ (.inl (v, 0)) from rfl,
        show (vertexEnd (σ v) 1 : D.Ends) = halfEdgeEquiv σ τ (.inl (v, 1)) from rfl,
        show (vertexEnd (σ v) 2 : D.Ends) = halfEdgeEquiv σ τ (.inl (v, 2)) from rfl, he, he, he]
  · refine congrArg (fun w => F (List.map w (T.legs ())).prod) (funext fun x => ?_)
    exact congrArg (fun i => TensorAlgebra.ι A (b i)) (he l (.inr x)).symm

/-- The sum over the labellings of the products of structure constants and values of the legs, times
a value of the words of labels, is the image of the tensor of the diagram. -/
theorem sum_labelling_smul {inst : Fintype (Labelling D β)} (hs : B.IsSymm) (hi : B.lieInvariant L)
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {g : Weil.MetrisedConstants A β}
    (hf : ∀ i j k, B ⁅b i, b j⁆ (b k) = g.f i j k) (σ : T.V ≃ Fin D.numVertices)
    (τ : T.L ≃ Tip D)
    (hm : ∀ a, D.mate (halfEdgeEquiv σ τ a) = halfEdgeEquiv σ τ (T.graph.pair a)) (y : C → β → A)
    (W : (X.Component → List β) → M) (F : TensorAlgebra A L →ₗ[A] M)
    (hF : ∀ a : Tip D → β, F ((T.legs ()).map fun x => TensorAlgebra.ι A (b (a (τ x)))).prod =
      (∏ j, y (D.colour j) (a (.inr j))) • W fun x => List.ofFn fun p => a (.inl ⟨x, p⟩)) :
    ∑ ℓ : Labelling D β, ((∏ v, g.f (ℓ.1 (vertexEnd v 0)) (ℓ.1 (vertexEnd v 1))
        (ℓ.1 (vertexEnd v 2))) * ∏ j, y (D.colour j) (ℓ.1 (legEnd j))) •
          (W fun x => List.ofFn fun p => ℓ.1 (pointEnd x p)) =
      (-1 : ℤ) ^ D.numVertices • F (tensor B b T) := by
  rw [← Int.cast_smul_eq_zsmul A, Int.cast_pow, Int.cast_neg, Int.cast_one,
    map_tensor_eq_sum_labelling hs hi hB σ τ hm F, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [hF fun x => ℓ.1 (.inr x)]
  simp only [hf]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, smul_smul, smul_smul, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

omit [Fintype β] [DecidableEq β] in
/-- A word of basis vectors, as a basis vector of the tensor algebra. -/
theorem tensorAlgebra_ofList (b : Module.Basis β A L) (l : List β) :
    b.tensorAlgebra (FreeMonoid.ofList l) = (l.map fun i => TensorAlgebra.ι A (b i)).prod := by
  have h : (FreeAlgebra.basisFreeMonoid A β) (FreeMonoid.ofList l) =
      (l.map (FreeAlgebra.ι A)).prod := by
    refine (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm_apply_eq).2 ?_
    rw [map_list_prod, List.map_map]
    have e : (FreeAlgebra.equivMonoidAlgebraFreeMonoid ∘ FreeAlgebra.ι A : β → _) =
        fun i => MonoidAlgebra.of A (FreeMonoid β) (.of i) := by
      funext i
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    rw [e]
    have e' : (l.map fun i => MonoidAlgebra.of A (FreeMonoid β) (.of i)).prod =
        MonoidAlgebra.of A (FreeMonoid β) (FreeMonoid.ofList l) := by
      induction l with
      | nil => exact (map_one _).symm
      | cons i l ih => rw [List.map_cons, List.prod_cons, ih, ← map_mul]; rfl
    exact e'.symm
  refine (congrArg (TensorAlgebra.equivFreeAlgebra b).symm h).trans ?_
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ =>
    TensorAlgebra.equivFreeAlgebra_symm_ι b i)

omit [Fintype β] [DecidableEq β] in
/-- Any values of the labellings of the univalent vertices are those of a linear map of the tensor
algebra. -/
theorem exists_linearMap_legs (b : Module.Basis β A L) (τ : T.L ≃ Tip D) (v : (Tip D → β) → M) :
    ∃ F : TensorAlgebra A L →ₗ[A] M, ∀ a : Tip D → β,
      F ((T.legs ()).map fun x => TensorAlgebra.ι A (b (a (τ x)))).prod = v a := by
  classical
  let w : (Tip D → β) → List β := fun a => (T.legs ()).map fun x => a (τ x)
  have hw : Function.Injective w := fun a a' h => funext fun t => by
    have h' := List.map_inj_left.1 h (τ.symm t) (T.legs_cover _).choose_spec
    simpa using h'
  refine ⟨b.tensorAlgebra.constr A fun l => Function.extend w v 0 (FreeMonoid.toList l),
    fun a => ?_⟩
  have h := tensorAlgebra_ofList b (w a)
  rw [List.map_map] at h
  refine (congrArg _ h).symm.trans ((b.tensorAlgebra.constr_basis A _ _).trans ?_)
  exact hw.extend_apply v 0 a

/-- The univalent vertices of a diagram without closed components can be put on a line. -/
theorem exists_tangleDiagram (h : D.HasNoClosedComponent) :
    ∃ (T : TangleDiagram Unit) (σ : T.V ≃ Fin D.numVertices) (τ : T.L ≃ Tip D),
      ∀ a, D.mate (halfEdgeEquiv σ τ a) = halfEdgeEquiv σ τ (T.graph.pair a) := by
  classical
  let T : TangleDiagram Unit :=
    { toTangle D h with
      legs := fun _ => (Finset.univ : Finset (Tip D)).toList
      legs_nodup := fun _ => Finset.nodup_toList _
      legs_disjoint := fun _ _ h => absurd rfl h
      legs_cover := fun l => ⟨(), Finset.mem_toList.2 (Finset.mem_univ _)⟩ }
  exact ⟨T, .refl _, .refl _, (matchingToTangle D h).mate_apply⟩

/-- The antipode of a product of elements of the Lie algebra. -/
theorem antipode_prod (l : List L) :
    UniversalEnvelopingAlgebra.hopfAlgebra.antipode A L
        (l.map (UniversalEnvelopingAlgebra.ι A)).prod =
      (-1 : ℤ) ^ l.length • (l.map (UniversalEnvelopingAlgebra.ι A)).reverse.prod := by
  induction l with
  | nil => simp [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, UniversalEnvelopingAlgebra.hopfAlgebra.antipode_mul, ih,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι]
    simp [pow_succ, mul_assoc]

/-- The legs of a diagram on an interval are its points. -/
theorem legs_map_leg {D : JacobiDiagram Skeleton.interval Empty}
    {e : Unit ≃ Skeleton.interval.Component ⊕ Empty}
    (m : Matching (T.embedSites (isPartialInv_equiv e)) D) :
    (T.legs ()).map m.leg = List.ofFn fun p => .inl ⟨.inr 0, p⟩ := by
  refine Eq.trans ?_ (m.point (.inr 0))
  obtain ⟨u, hu⟩ := e.surjective (.inl (.inr 0))
  rw [← hu]
  exact congrArg (List.map m.leg) (T.embedSites_legs_apply (isPartialInv_equiv e) u).symm

/-- The official value of a diagram on a line in the enveloping algebra, after the antipode, as a
sum over labellings. -/
theorem antipode_tensor (hs : B.IsSymm) (hi : B.lieInvariant L)
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {g : Weil.MetrisedConstants A β}
    (hf : ∀ i j k, B ⁅b i, b j⁆ (b k) = g.f i j k) {D : JacobiDiagram Skeleton.interval Empty}
    {inst : Fintype (Labelling D β)} (σ : T.V ≃ Fin D.numVertices) (τ : T.L ≃ Tip D)
    (hm : ∀ a, D.mate (halfEdgeEquiv σ τ a) = halfEdgeEquiv σ τ (T.graph.pair a))
    (hl : (T.legs ()).map τ = List.ofFn fun p => .inl ⟨.inr 0, p⟩) :
    UniversalEnvelopingAlgebra.hopfAlgebra.antipode A L
        (UniversalEnvelopingAlgebra.mkAlgHom A L (tensor B b T)) =
      ∑ ℓ : Labelling D β, (∏ v, g.f (ℓ.1 (vertexEnd v 0)) (ℓ.1 (vertexEnd v 1))
        (ℓ.1 (vertexEnd v 2))) • (List.ofFn fun p =>
          UniversalEnvelopingAlgebra.ι A (b (ℓ.1 (pointEnd (.inr 0) p)))).reverse.prod := by
  refine (map_tensor_eq_sum_labelling (inst := inst) hs hi hB σ τ hm
    (UniversalEnvelopingAlgebra.hopfAlgebra.antipode A L ∘ₗ
      (UniversalEnvelopingAlgebra.mkAlgHom A L).toLinearMap)).trans ?_
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h : ((T.legs ()).map fun x => TensorAlgebra.ι A (b (ℓ.1 (.inr (τ x))))) =
      (List.ofFn fun p => b (ℓ.1 (pointEnd (.inr 0) p))).map (TensorAlgebra.ι A) := by
    have h := congrArg (List.map fun x => TensorAlgebra.ι A (b (ℓ.1 (.inr x)))) hl
    rw [List.map_map, List.map_ofFn] at h
    rw [List.map_ofFn]
    exact h
  have hd : Even (D.numVertices + D.numPoints (.inr 0)) := by
    have h := D.two_mul_degree
    have h0 : D.numLegs = 0 := by
      by_contra h0
      exact (D.colour ⟨0, Nat.pos_of_ne_zero h0⟩).elim
    have h1 : ∑ x, D.numPoints x = D.numPoints (.inr 0) := by
      refine (Fintype.sum_sum_type _).trans ?_
      exact (congrArg₂ (· + ·) (Finset.sum_of_isEmpty _) (Fin.sum_univ_one _)).trans (zero_add _)
    exact ⟨D.degree, by omega⟩
  rw [h, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
  refine (congrArg _ (antipode_prod _)).trans ?_
  simp only [hf]
  rw [List.length_ofFn, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    ← Int.cast_smul_eq_zsmul A, smul_smul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    mul_right_comm, ← pow_add, hd.neg_one_pow, one_mul, List.map_ofFn]
  rfl

omit [Fintype β] [DecidableEq β] in
/-- The product over the legs in their order is the product over the numbered legs. -/
theorem prod_map_legs {S : Type*} [CommMonoid S] {D : JacobiDiagram (Skeleton.circles 0) C}
    (τ : T.L ≃ Tip D) (f : Tip D → S) :
    ((T.legs ()).map fun x => f (τ x)).prod = ∏ j, f (.inr j) := by
  have h : (T.legs ()).toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun l =>
    List.mem_toFinset.2 (T.legs_cover l).choose_spec
  rw [← List.prod_toFinset _ (T.legs_nodup ()), h, τ.prod_comp f, Fintype.prod_sum_type]
  have : IsEmpty (Σ x, Fin (D.numPoints x)) :=
    ⟨fun p => p.1.elim (fun i => i.elim0) fun i => i.elim0⟩
  rw [Finset.prod_of_isEmpty, one_mul]

/-- The official value in the symmetric algebra of an open diagram, read in any commutative algebra,
as a sum over labellings. -/
theorem lift_tensor {S : Type*} [CommRing S] [Algebra A S] (y : β → S) (hs : B.IsSymm)
    (hi : B.lieInvariant L) (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    {g : Weil.MetrisedConstants A β} (hf : ∀ i j k, B ⁅b i, b j⁆ (b k) = g.f i j k)
    {D : JacobiDiagram (Skeleton.circles 0) C} {inst : Fintype (Labelling D β)}
    (σ : T.V ≃ Fin D.numVertices) (τ : T.L ≃ Tip D)
    (hm : ∀ a, D.mate (halfEdgeEquiv σ τ a) = halfEdgeEquiv σ τ (T.graph.pair a)) :
    SymmetricAlgebra.lift (b.constr A fun a => -y a)
        (SymmetricAlgebra.algHom A L (tensor B b T)) =
      ∑ ℓ : Labelling D β, (∏ v, g.f (ℓ.1 (vertexEnd v 0)) (ℓ.1 (vertexEnd v 1))
        (ℓ.1 (vertexEnd v 2))) • ∏ j, y (ℓ.1 (legEnd j)) := by
  refine (map_tensor_eq_sum_labelling (inst := inst) hs hi hB σ τ hm
    ((SymmetricAlgebra.lift (b.constr A fun a => -y a)).toLinearMap ∘ₗ
      (SymmetricAlgebra.algHom A L).toLinearMap)).trans ?_
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hd : Even (D.numVertices + D.numLegs) := by
    have h := D.two_mul_degree
    have h1 : ∑ x, D.numPoints x = 0 := (Fintype.sum_sum_type _).trans
      (congrArg₂ (· + ·) (Finset.sum_of_isEmpty _) (Finset.sum_of_isEmpty _))
    exact ⟨D.degree, by omega⟩
  have hy : ∀ a, SymmetricAlgebra.lift (b.constr A fun a => -y a)
      (SymmetricAlgebra.algHom A L (TensorAlgebra.ι A (b a))) = -y a := fun a =>
    (SymmetricAlgebra.lift_ι_apply _ _).trans (b.constr_basis A _ a)
  have h : (SymmetricAlgebra.lift (b.constr A fun a => -y a)).toLinearMap.comp
      (SymmetricAlgebra.algHom A L).toLinearMap
      ((T.legs ()).map fun x => TensorAlgebra.ι A (b (ℓ.1 (.inr (τ x))))).prod =
        (-1 : ℤ) ^ D.numLegs • ∏ j, y (ℓ.1 (legEnd j)) := by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_list_prod,
      map_list_prod, List.map_map, List.map_map]
    refine (congrArg List.prod (List.map_congr_left fun x _ => hy _)).trans ?_
    refine (prod_map_legs τ fun t => -y (ℓ.1 (.inr t))).trans ?_
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, zsmul_eq_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
  rw [h]
  simp only [hf]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← Int.cast_smul_eq_zsmul A, smul_smul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, mul_right_comm, ← pow_add, hd.neg_one_pow, one_mul]

end Published2.Links.LieWeight
