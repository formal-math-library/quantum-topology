import Canon.Published2.LieWeight.Tensor
import Canon.Jacobi.TangleLift
import Canon.Lemmas.LieSuper.IntervalDescent
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The tensor of a Jacobi diagram respects the relations of diagrams

The tensor of a Jacobi diagram in a metrized Lie algebra is mapped to an algebra.  The image
respects the relations AS and IHX.  It respects STU if the commutator of the images of two elements
is the image of their bracket, and it does not depend on the order of the legs if the images
commute.

The sums over the labellings of a diagram are known in a commutative ring.  An algebra `A` over `R`
is a submodule of the commutative ring `R ⊕ A` in which the product of two elements of `A` is zero.
-/

noncomputable section

namespace Published2.LieWeight

open Jacobi Jacobi.Diagram LieSuperalgebraB

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] {ι : Type*} [Fintype ι]

/-- The signed state sum of a diagram under a homomorphism of the coefficients. -/
theorem superStateSum_ringHom {S : Type*} [CommRing S] (φ : R →+* S) (p : ι → ZMod 2)
    (Ω : ι → ι → R) (F : ι → ι → ι → R) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    superStateSum p (fun i j => φ (Ω i j)) (fun i j k => φ (F i j k)) D a =
      φ (superStateSum p Ω F D a) := by
  simp only [superStateSum, edgeWeight, koszul, map_sum, map_mul, map_prod, apply_ite φ, map_neg,
    map_one]

/-- If all degrees are even and the factor of the labels of the legs does not depend on their
order, then the state sum does not depend on the order of the legs. -/
theorem loopSum_perm {V L : Type*} [DecidableEq L] [DecidableEq V] [Fintype V] [Fintype L] {n : ℕ}
    {Ω : ι → ι → R} (hΩ : ∀ i j, Ω j i = Ω i j) (F : ι → ι → ι → R) {w : List ι → R}
    (hw : ∀ l l', l.Perm l' → w l = w l') (G : Diagram V L) (e : V ≃ Fin n) {ls ls' : List L}
    (hc : ∀ l, l ∈ ls) (h : ls.Perm ls') :
    loopSum (fun _ => 0) Ω F w G e ls' = loopSum (fun _ => 0) Ω F w G e ls := by
  have hk : ∀ (s t : HalfEdge V L → ℕ), koszul R s t (fun _ => 0) = 1 := fun s t =>
    Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => if_neg (by simp)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hw _ _ (h.symm.map fun x => l (Sum.inr x)),
    edgeWeight_reorder (listRank_injective e hc)
      (listRank_injective e fun l => h.mem_iff.1 (hc l)) G.pair G.pair_pair G.pair_ne (fun _ => 0) Ω
      (fun i j hij => absurd rfl hij) (fun i j => by simp [hΩ i j, ksgn]) l, hk, one_mul]

variable [DecidableEq ι] {B : LinearMap.BilinForm R g} {b : Module.Basis ι R g}

/-- A symmetric invariant form with an invertible matrix metrizes the Lie algebra, read as a Lie
superalgebra. -/
theorem isMetrized_ofLieAlgebra (hs : B.IsSymm) (hi : B.lieInvariant g)
    (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det) :
    (LieSuper.ofLieAlgebra R g).IsMetrized B where
  nondegenerate := by
    have h : ∀ x, (∀ y, B y x = 0) → x = 0 := fun x hx => b.repr.injective <| Finsupp.ext fun c => by
      rw [← sum_casimirMatrix_mul_form hb x c, map_zero, Finsupp.zero_apply]
      exact Finset.sum_eq_zero fun a _ => by rw [hx, mul_zero]
    exact ⟨fun x hx => h x fun y => by rw [hs.eq]; exact hx y, h⟩
  even x _ y hy := by
    obtain rfl : y = 0 := by simpa [LieSuper.ofLieAlgebra] using hy
    simp
  supersymmetric i j x y hx hy := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [LieSuper.ofLieAlgebra]
    exact hs.eq x y
  invariant x y z := by
    change B ⁅x, y⁆ z = B x ⁅y, z⁆
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hi, neg_neg]

section Image

variable {A : Type*} [Ring A] [Algebra R A] (Φ : TensorAlgebra R g →ₐ[R] A)

/-- The image of the tensor of a diagram in an algebra: the factors are mapped and multiplied. -/
theorem map_tensor (D : TangleDiagram Unit) :
    Φ (tensor B b D) =
      ∑ a : Fin (D.legs ()).length → ι,
        superStateSum (fun _ => 0) (fun i j => casimirMatrix B b i j)
          (fun i j k => -B ⁅b i, b j⁆ (b k)) (D.graph.map <| Equiv.sumCongr
            (Equiv.prodCongr (Fintype.equivFin D.V) (Equiv.refl (Fin 3))) D.legIndex) a •
          (List.ofFn fun i => Φ (TensorAlgebra.ι R (b (a i)))).prod := by
  rw [tensor, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_list_prod, List.map_ofFn]
  rfl

variable [Module Rᵐᵒᵖ A] [IsCentralScalar R A] (hm : (LieSuper.ofLieAlgebra R g).IsMetrized B)
  (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det)

/-- The Casimir coefficients in the ring `R ⊕ A`. -/
def extEdge (A : Type*) [Ring A] [Algebra R A] [Module Rᵐᵒᵖ A] [IsCentralScalar R A]
    (B : LinearMap.BilinForm R g) (b : Module.Basis ι R g) (i j : ι) : TrivSqZeroExt R A :=
  TrivSqZeroExt.inlHom R A (casimirMatrix B b i j)

/-- The weight of a trivalent vertex in the ring `R ⊕ A`: minus the structure constant
`B ⁅b i, b j⁆ (b k)`, the sign that a vertex has in `tensor`. -/
def extVertex (A : Type*) [Ring A] [Algebra R A] [Module Rᵐᵒᵖ A] [IsCentralScalar R A]
    (B : LinearMap.BilinForm R g) (b : Module.Basis ι R g) (i j k : ι) : TrivSqZeroExt R A :=
  TrivSqZeroExt.inlHom R A (-B ⁅b i, b j⁆ (b k))

/-- The factor of a list of labels in the ring `R ⊕ A`. -/
def extWord (Φ : TensorAlgebra R g →ₐ[R] A) (b : Module.Basis ι R g) (m : List ι) :
    TrivSqZeroExt R A :=
  TrivSqZeroExt.inr (m.map fun i => Φ (TensorAlgebra.ι R (b i))).prod

include hm hb in
theorem extEdge_symm (i j : ι) :
    extEdge A B b j i = ksgn (TrivSqZeroExt R A) 0 0 * extEdge A B b i j := by
  have h := casimirMatrix_symm hm (p := fun _ => 0) (fun i => by simp [LieSuper.ofLieAlgebra]) hb i j
  rw [ksgn_zero_right, one_mul] at h ⊢
  exact congrArg _ h

include hm hb in
/-- The image of the tensor of a diagram in an algebra `A` as a state sum in the commutative ring
`R ⊕ A`. -/
theorem inr_map_tensor (D : TangleDiagram Unit) :
    TrivSqZeroExt.inr (Φ (tensor B b D)) =
      TangleDiagram.closedSum (fun _ => 0) (extEdge A B b) (extVertex A B b) (extWord Φ b) D := by
  rw [TangleDiagram.closedSum_eq_sum_superStateSum _ _ _ _ (fun i j h => absurd rfl h)
    (extEdge_symm hm hb) (fun i j k h => absurd rfl h) D (Fintype.equivFin D.V), map_tensor,
    TrivSqZeroExt.inr_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (congrArg (· * extWord Φ b (List.ofFn a))
    (superStateSum_ringHom (TrivSqZeroExt.inlHom R A) (fun _ => 0) (casimirMatrix B b)
      (fun i j k => -B ⁅b i, b j⁆ (b k)) _ a).symm)
  rw [extWord, List.map_ofFn]
  exact (TrivSqZeroExt.inl_mul_inr _ _).symm

include hm hb in
/-- The exchange of two neighbouring legs is the contraction with the bracket, if the commutator of
the images in `A` is the image of the bracket. -/
theorem stuOn_extWord (hΦ : ∀ x y, Φ (TensorAlgebra.ι R ⁅x, y⁆) =
      Φ (TensorAlgebra.ι R x) * Φ (TensorAlgebra.ι R y) -
        Φ (TensorAlgebra.ι R y) * Φ (TensorAlgebra.ι R x)) (k r : ℕ) :
    StuOn (fun _ => 0) (extEdge A B b) (extVertex A B b) (extWord Φ b) k r := by
  intro m₁ x y m₂ _ _
  set f : g →ₗ[R] A := Φ.toLinearMap ∘ₗ TensorAlgebra.ι R with hf
  set P₁ := (m₁.map fun i => f (b i)).prod with hP₁
  set P₂ := (m₂.map fun i => f (b i)).prod with hP₂
  have hw1 : ∀ j, extWord Φ b (m₁ ++ j :: m₂) = TrivSqZeroExt.inr (P₁ * (f (b j) * P₂)) :=
    fun j => by
      rw [extWord, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      rfl
  have hw2 : ∀ u v, extWord Φ b (m₁ ++ u :: v :: m₂) =
      TrivSqZeroExt.inr (P₁ * (f (b u) * (f (b v) * P₂))) := fun u v => by
    rw [extWord, List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons]
    rfl
  have hr : ∀ j, ∑ i, casimirMatrix B b i j * -B ⁅b i, b y⁆ (b x) = b.repr ⁅b x, b y⁆ j := by
    intro j
    rw [← sum_casimirMatrix_mul_form hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := casimirMatrix_symm hm (p := fun _ => 0)
      (fun i => by simp [LieSuper.ofLieAlgebra]) hb j i
    rw [ksgn_zero_right, one_mul] at h1
    have h2 : B ⁅b i, b y⁆ (b x) = B (b i) ⁅b y, b x⁆ := hm.invariant (b i) (b y) (b x)
    rw [h1, h2, ← map_neg, lie_skew]
  have hj : ∀ j, ∑ i, extEdge A B b i j * extVertex A B b i y x *
      TrivSqZeroExt.inr (P₁ * (f (b j) * P₂)) =
      TrivSqZeroExt.inr (b.repr ⁅b x, b y⁆ j • (P₁ * (f (b j) * P₂))) := fun j => by
    rw [← Finset.sum_mul, ← hr, ← TrivSqZeroExt.inl_mul_inr]
    exact congrArg (· * _) ((map_sum (TrivSqZeroExt.inlHom R A) _ _).trans <|
      Finset.sum_congr rfl fun i _ => map_mul _ _ _).symm
  have hx : ∑ j, b.repr ⁅b x, b y⁆ j • (P₁ * (f (b j) * P₂)) =
      P₁ * (f ⁅b x, b y⁆ * P₂) := by
    conv_rhs => rw [← b.sum_repr ⁅b x, b y⁆]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]
  simp only [ksgn_zero_right, one_mul, hw1, hw2, hj]
  rw [← TrivSqZeroExt.inr_sum, hx, show f ⁅b x, b y⁆ = f (b x) * f (b y) - f (b y) * f (b x) from
    hΦ _ _, ← TrivSqZeroExt.inr_sub]
  simp only [sub_mul, mul_sub, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- The weight of a vertex in `R ⊕ A` changes sign when the first two indices are exchanged. -/
theorem extVertex_swap_left (i j k : ι) :
    extVertex A B b j i k = -(ksgn (TrivSqZeroExt R A) 0 0 * extVertex A B b i j k) := by
  have h := structure_swap_left (g := LieSuper.ofLieAlgebra R g) (B := B) (b := b)
    (p := fun _ => 0) (fun i => by simp [LieSuper.ofLieAlgebra]) i j k
  rw [ksgn_zero_right, one_mul] at h ⊢
  exact (congrArg (TrivSqZeroExt.inlHom R A) h).trans (map_neg _ _)

include hm in
omit [Fintype ι] [DecidableEq ι] in
/-- The weight of a vertex in `R ⊕ A` changes sign when the last two indices are exchanged. -/
theorem extVertex_swap_right (i j k : ι) :
    extVertex A B b i k j = -(ksgn (TrivSqZeroExt R A) 0 0 * extVertex A B b i j k) := by
  have h := structure_swap_right hm (b := b) (p := fun _ => 0)
    (fun i => by simp [LieSuper.ofLieAlgebra]) i j k
  rw [ksgn_zero_right, one_mul] at h ⊢
  exact (congrArg (TrivSqZeroExt.inlHom R A) h).trans (map_neg _ _)

include hm hb in
/-- The Jacobi identity for the weights of the vertices in `R ⊕ A`, contracted with the Casimir
tensor. -/
theorem ext_jacobi (i j k l : ι) :
    ∑ a, ∑ e, ksgn (TrivSqZeroExt R A) 0 0 * ksgn (TrivSqZeroExt R A) 0 0 * extEdge A B b a e *
      (extVertex A B b a i j * extVertex A B b e k l -
        ksgn (TrivSqZeroExt R A) 0 0 * ksgn (TrivSqZeroExt R A) 0 0 *
          ksgn (TrivSqZeroExt R A) 0 0 * (extVertex A B b a i k * extVertex A B b e j l) -
        ksgn (TrivSqZeroExt R A) 0 0 * (ksgn (TrivSqZeroExt R A) 0 0 *
          ksgn (TrivSqZeroExt R A) 0 0 * ksgn (TrivSqZeroExt R A) 0 0) *
          ksgn (TrivSqZeroExt R A) 0 0 * (extVertex A B b a i l * extVertex A B b e k j)) = 0 := by
  have h := structure_jacobi hm (b := b) (p := fun _ => 0)
    (fun i => by simp [LieSuper.ofLieAlgebra]) hb i j k l
  simp only [ksgn_zero_right, one_mul] at h ⊢
  have h' := congrArg (TrivSqZeroExt.inlHom R A) h
  simp only [map_sum, map_mul, map_sub, map_zero] at h'
  exact h'

end Image

section Relations

variable {A : Type*} [Ring A] [Algebra R A] (Φ : TensorAlgebra R g →ₐ[R] A)
  (hm : (LieSuper.ofLieAlgebra R g).IsMetrized B)
  (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det)

include hm hb

/-- The image of the tensor does not depend on the names of the vertices. -/
theorem map_tensor_iso {D E : TangleDiagram Unit}
    (h : TangleDiagram.Iso (fun _ => SiteKind.interval) D E) :
    Φ (tensor B b E) = Φ (tensor B b D) := by
  let : Module Rᵐᵒᵖ A := Module.compHom A ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R A := ⟨fun _ _ => rfl⟩
  refine TrivSqZeroExt.inr_injective (R := R) ?_
  rw [inr_map_tensor Φ hm hb, inr_map_tensor Φ hm hb]
  exact TangleDiagram.closedSum_iso_interval _ _ _ _ (fun i j h => absurd rfl h)
    (extEdge_symm hm hb) (fun i j k h => absurd rfl h) h

/-- The image of the tensor respects the relation AS. -/
theorem map_tensor_swapSlots (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    Φ (tensor B b (D.swapSlots v i j)) = -Φ (tensor B b D) := by
  let : Module Rᵐᵒᵖ A := Module.compHom A ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R A := ⟨fun _ _ => rfl⟩
  refine TrivSqZeroExt.inr_injective (R := R) ?_
  rw [TrivSqZeroExt.inr_neg, inr_map_tensor Φ hm hb, inr_map_tensor Φ hm hb]
  exact TangleDiagram.closedSum_swapSlots _ _ _ _ (fun i j h => absurd rfl h) (extEdge_symm hm hb)
    extVertex_swap_left (extVertex_swap_right hm) D v hij

/-- The image of the tensor respects the relation IHX. -/
theorem map_tensor_ihx (D : TangleDiagram Unit) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    Φ (tensor B b D) = Φ (tensor B b (D.ihxSwap v w 1 hD (by decide))) +
      Φ (tensor B b (D.ihxSwap v w 2 hD (by decide))) := by
  let : Module Rᵐᵒᵖ A := Module.compHom A ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R A := ⟨fun _ _ => rfl⟩
  refine TrivSqZeroExt.inr_injective (R := R) ?_
  rw [TrivSqZeroExt.inr_add, inr_map_tensor Φ hm hb, inr_map_tensor Φ hm hb,
    inr_map_tensor Φ hm hb]
  exact TangleDiagram.closedSum_ihx _ _ _ _ (fun i j h => absurd rfl h) (extEdge_symm hm hb)
    (fun i j k h => absurd rfl h) (ext_jacobi hm hb) D hD hvw

/-- The image of the tensor respects the relation STU, if the image of a bracket is the commutator
of the images. -/
theorem map_tensor_fuse (hΦ : ∀ x y, Φ (TensorAlgebra.ι R ⁅x, y⁆) =
      Φ (TensorAlgebra.ι R x) * Φ (TensorAlgebra.ι R y) -
        Φ (TensorAlgebra.ι R y) * Φ (TensorAlgebra.ι R x))
    (D : TangleDiagram Unit) {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    Φ (tensor B b (D.fuse p q hpq)) =
      Φ (tensor B b D) - Φ (tensor B b (D.permLegs (Equiv.swap p q))) := by
  let : Module Rᵐᵒᵖ A := Module.compHom A ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R A := ⟨fun _ _ => rfl⟩
  refine TrivSqZeroExt.inr_injective (R := R) ?_
  rw [TrivSqZeroExt.inr_sub, inr_map_tensor Φ hm hb, inr_map_tensor Φ hm hb,
    inr_map_tensor Φ hm hb]
  exact TangleDiagram.closedSum_fuse_of_stuOn _ _ _ _ (fun i j h => absurd rfl h)
    (extEdge_symm hm hb) (fun i j k h => absurd rfl h) D hpq hl (stuOn_extWord Φ hm hb hΦ _ _)

/-- The image of the tensor does not depend on the order of the legs, if the images of the elements
commute. -/
theorem map_tensor_iso_of_commute (hΦ : ∀ x y, Commute (Φ (TensorAlgebra.ι R x))
      (Φ (TensorAlgebra.ι R y))) {D E : TangleDiagram Unit}
    (h : TangleDiagram.Iso (fun _ => SiteKind.asterisk) D E) :
    Φ (tensor B b E) = Φ (tensor B b D) := by
  let : Module Rᵐᵒᵖ A := Module.compHom A ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R A := ⟨fun _ _ => rfl⟩
  refine TrivSqZeroExt.inr_injective (R := R) ?_
  rw [inr_map_tensor Φ hm hb, inr_map_tensor Φ hm hb]
  obtain ⟨e, g', hg, hlegs⟩ := h
  have hl : (E.legs ()).Perm ((D.legs ()).map g') := hlegs ()
  have hw : ∀ l l' : List ι, l.Perm l' → extWord Φ b l = extWord Φ b l' := fun l l' hl =>
    congrArg TrivSqZeroExt.inr <| (hl.map fun i => Φ (TensorAlgebra.ι R (b i))).prod_eq' <|
      List.pairwise_map.2 <| List.pairwise_of_forall fun _ _ => hΦ _ _
  have hs : ∀ i j, extEdge A B b j i = extEdge A B b i j := fun i j => by
    rw [extEdge_symm hm hb, ksgn_zero_right, one_mul]
  unfold TangleDiagram.closedSum
  rw [loopSum_perm hs _ hw E.graph _ (fun l => hl.mem_iff.1 (E.mem_legs_unit l)) hl.symm, hg,
    loopSum_map]
  exact loopSum_numbering _ _ _ _ (fun i j h => absurd rfl h) (extEdge_symm hm hb)
    (fun i j k h => absurd rfl h) D.graph _ _ (D.legs_nodup ()) D.mem_legs_unit

end Relations

omit [Fintype ι] [DecidableEq ι] in
/-- The bracket becomes the commutator in the universal enveloping algebra. -/
theorem mkAlgHom_lie (x y : g) :
    UniversalEnvelopingAlgebra.mkAlgHom R g (TensorAlgebra.ι R ⁅x, y⁆) =
      UniversalEnvelopingAlgebra.mkAlgHom R g (TensorAlgebra.ι R x) *
          UniversalEnvelopingAlgebra.mkAlgHom R g (TensorAlgebra.ι R y) -
        UniversalEnvelopingAlgebra.mkAlgHom R g (TensorAlgebra.ι R y) *
          UniversalEnvelopingAlgebra.mkAlgHom R g (TensorAlgebra.ι R x) :=
  letI := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra R g)
  (UniversalEnvelopingAlgebra.ι R).map_lie x y

end Published2.LieWeight
