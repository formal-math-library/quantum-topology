/-
The rank of the state sum of a triangulated cylinder under a change of the bases.
-/
import Canon.CraneYetter.StateSpace
import Canon.Lemmas.CraneYetter.BasisIndependence
import Canon.Lemmas.LatticeConjectures.CraneYetter.CylinderRoles
import Canon.Lemmas.LatticeConjectures.CraneYetter.RelativeStateSum
import Canon.Lemmas.LatticeConjectures.CraneYetter.StateSpaceRank

/-!
# Changing the bases of the fusion spaces on a cylinder

In the state sum of a triangulated cylinder in which every tetrahedron lies on at most two
4-simplices, the sum over the indices of an inner tetrahedron is the contraction of a basis
with its dual family, and the tetrahedra of the two ends carry one vector each, of the basis or
of its dual family. A change of the bases therefore multiplies the operator by one matrix on
each side, and the dimension of its image does not depend on the bases.

* `LatticeConjectures.sum_prod_mul_exchange`: exchanging the families of a weighted sum one
  coordinate at a time.
* `LatticeConjectures.cylinderOperator_eq_changeMatrix_mul`: the two matrices.
* `LatticeConjectures.finrank_stateSpace_eq_of_bases`: the dimension of the state space is
  independent of the bases.
-/

namespace LatticeConjectures

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex CraneYetter
open CraneYetter.IsInvariantValue

universe w v u

section Exchange

variable {R : Type*} [CommSemiring R]

/-- A weighted sum over the choices at `n + 1` coordinates, split off at the first one. -/
private theorem sum_prod_mul_succ {n : ℕ} {A : Fin (n + 1) → Type*} {κ : Fin (n + 1) → Type*}
    [∀ j, Fintype (κ j)] (y : ∀ j, κ j → A j) (v : ∀ j, κ j → R) (F : (∀ j, A j) → R) :
    ∑ b : ∀ j, κ j, (∏ j, v j (b j)) * F (fun j => y j (b j)) =
      ∑ i, v 0 i * ∑ b : ∀ j : Fin n, κ j.succ,
        (∏ j, v j.succ (b j)) * F (Fin.cons (y 0 i) fun j => y j.succ (b j)) := by
  rw [← (Fin.consEquiv κ).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  congr 3
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- `sum_prod_mul_exchange` for coordinates numbered by `Fin n`. -/
private theorem sum_prod_mul_exchange_fin : ∀ {n : ℕ} {A : Fin n → Type*} [∀ j, Nonempty (A j)]
    {ι ι' : Fin n → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (ι' j)] (x : ∀ j, ι j → A j)
    (x' : ∀ j, ι' j → A j) (w : ∀ j, ι j → R) (w' : ∀ j, ι' j → R) (F : (∀ j, A j) → R),
    (∀ j a, ∑ i, w' j i * F (Function.update a j (x' j i)) =
      ∑ i, w j i * F (Function.update a j (x j i))) →
    ∑ b : ∀ j, ι' j, (∏ j, w' j (b j)) * F (fun j => x' j (b j)) =
      ∑ b : ∀ j, ι j, (∏ j, w j (b j)) * F (fun j => x j (b j)) := by
  intro n
  induction n with
  | zero =>
    intro A _ ι ι' _ _ x x' w w' F _
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg F (funext fun j => j.elim0)
  | succ n ih =>
    intro A _ ι ι' _ _ x x' w w' F h
    rw [sum_prod_mul_succ x' w' F, sum_prod_mul_succ x w F]
    have hstep : ∀ a : A 0, ∑ b : ∀ j : Fin n, ι' j.succ,
        (∏ j, w' j.succ (b j)) * F (Fin.cons a fun j => x' j.succ (b j)) =
        ∑ b : ∀ j : Fin n, ι j.succ,
          (∏ j, w j.succ (b j)) * F (Fin.cons a fun j => x j.succ (b j)) := fun a =>
      ih (fun j => x j.succ) (fun j => x' j.succ) (fun j => w j.succ) (fun j => w' j.succ)
        (fun c => F (Fin.cons a c)) fun j c => by
          simpa only [Fin.cons_update] using h j.succ (Fin.cons a c)
    simp only [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h0 := h 0 (Fin.cons (Classical.arbitrary (A 0)) fun j => x j.succ (b j))
    simp only [Fin.update_cons_zero] at h0
    simp only [mul_left_comm _ (∏ j : Fin n, w j.succ (b j)), ← Finset.mul_sum, h0]

/-- A weighted sum over the choices at the coordinates `J`, numbered by `Fin`. -/
private theorem sum_prod_mul_reindex {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ}
    (e : Fin n ≃ J) {A : J → Type*} {κ : J → Type*} [∀ j, Fintype (κ j)] (y : ∀ j, κ j → A j)
    (v : ∀ j, κ j → R) (F : (∀ j, A j) → R) :
    ∑ b : ∀ j, κ j, (∏ j, v j (b j)) * F (fun j => y j (b j)) =
      ∑ b : ∀ i, κ (e i), (∏ i, v (e i) (b i)) *
        F (e.piCongrLeft A fun i => y (e i) (b i)) := by
  rw [← (e.piCongrLeft κ).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  congr 2
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp only [Equiv.piCongrLeft_apply_apply]

/-- A sum over the choices `b` of one index at every coordinate of `(∏ w (b j)) F (x ∘ b)` is
unchanged by exchanging the families and weights, if this is so in every single coordinate,
whatever the other coordinates hold. -/
theorem sum_prod_mul_exchange {J : Type*} [Fintype J] [DecidableEq J] {A : J → Type*}
    [∀ j, Nonempty (A j)] {ι ι' : J → Type*} [∀ j, Fintype (ι j)] [∀ j, Fintype (ι' j)]
    (x : ∀ j, ι j → A j) (x' : ∀ j, ι' j → A j) (w : ∀ j, ι j → R) (w' : ∀ j, ι' j → R)
    (F : (∀ j, A j) → R)
    (h : ∀ j a, ∑ i, w' j i * F (Function.update a j (x' j i)) =
      ∑ i, w j i * F (Function.update a j (x j i))) :
    ∑ b : ∀ j, ι' j, (∏ j, w' j (b j)) * F (fun j => x' j (b j)) =
      ∑ b : ∀ j, ι j, (∏ j, w j (b j)) * F (fun j => x j (b j)) := by
  set e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  rw [sum_prod_mul_reindex e x' w' F, sum_prod_mul_reindex e x w F]
  refine sum_prod_mul_exchange_fin (fun i => x (e i)) (fun i => x' (e i)) (fun i => w (e i))
    (fun i => w' (e i)) (fun a => F (e.piCongrLeft A a)) fun i a => ?_
  have hupd : ∀ v, e.piCongrLeft A (Function.update a i v) =
      Function.update (e.piCongrLeft A a) (e i) v := fun v => by
    funext j
    obtain ⟨m, rfl⟩ := e.surjective j
    rcases eq_or_ne m i with rfl | hm
    · simp only [Equiv.piCongrLeft_apply_apply, Function.update_self]
    · simp only [Equiv.piCongrLeft_apply_apply, Function.update_of_ne hm,
        Function.update_of_ne (e.injective.ne hm)]
  simpa only [hupd] using h (e i) (e.piCongrLeft A a)

end Exchange

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {I : Type*}
  {ι : I → I → I → I → Type*} {ι' : I → I → I → I → Type*}

/-- An index of a basis together with the four labels of its fusion space. -/
abbrev LabelledIndex (ι : I → I → I → I → Type*) : Type _ :=
  Σ q : I × I × I × I, ι q.1 q.2.1 q.2.2.1 q.2.2.2

open Classical in
/-- The coordinates of the vectors of `B'` in the basis `B` of the same fusion space, and `0`
between different fusion spaces. -/
noncomputable def basisCoeff (S : I → C)
    (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (B' : ∀ a b c d, Module.Basis (ι' a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (p' : LabelledIndex ι') (p : LabelledIndex ι) : k :=
  if h : p.1 = p'.1 then
    (B p'.1.1 p'.1.2.1 p'.1.2.2.1 p'.1.2.2.2).repr
      (B' p'.1.1 p'.1.2.1 p'.1.2.2.1 p'.1.2.2.2 p'.2) (h ▸ p.2)
  else 0

open Classical in
/-- The coordinates of the dual vectors of `B'` in the dual family of `B`: their traces against
the vectors of `B`, and `0` between different fusion spaces. -/
noncomputable def dualCoeff (θ : 𝟭 C ≅ 𝟭 C) (S : I → C)
    (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (B' : ∀ a b c d, Module.Basis (ι' a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (p' : LabelledIndex ι') (p : LabelledIndex ι) : k :=
  if h : p.1 = p'.1 then
    endScalar k (ribbonTrace θ (B p'.1.1 p'.1.2.1 p'.1.2.2.1 p'.1.2.2.2 (h ▸ p.2) ≫
      dualVector k θ (B' p'.1.1 p'.1.2.1 p'.1.2.2.1 p'.1.2.2.2) p'.2))
  else 0

open Classical in
/-- In a ribbon fusion category the dual vectors of a second basis are the combinations of
the dual family of the first by their traces against its vectors. -/
theorem dualVector_eq_sum {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) {X Y : C} {κ κ' : Type*}
    [Fintype κ] (b : Module.Basis κ k (X ⟶ Y)) (b' : Module.Basis κ' k (X ⟶ Y)) (i : κ') :
    dualVector k θ b' i =
      ∑ j, endScalar k (ribbonTrace θ (b j ≫ dualVector k θ b' i)) • dualVector k θ b j := by
  have := hθ.1.monoidalPreadditiveB
  have := hθ.1.monoidalLinear
  have hunit := hθ.1.unit_end
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_trace_comp_eq_zero_of_isPremodular hθ hend _ fun v => ?_
  have hflip : (tracePairing hunit θ X Y).flip (dualVector k θ b' i -
      ∑ j, endScalar k (ribbonTrace θ (b j ≫ dualVector k θ b' i)) • dualVector k θ b j) = 0 := by
    refine b.ext fun m => ?_
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.zero_apply, tracePairing,
      LinearMap.mk₂_apply, smul_eq_mul, trace_comp_dualVector_of_isPremodular hθ hend b, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
  exact LinearMap.congr_fun hflip v

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The index of a state at a tetrahedron, with the labels of its four faces in one quadruple
(`ComplexState.index` has them one by one). -/
def labelledIndex (s : State T ι) (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    LabelledIndex ι :=
  ⟨(s.1 τ.face3, s.1 τ.face1, s.1 τ.face2, s.1 τ.face0), s.2 τ⟩

/-- A sum over the states of a triangulation, labels first. -/
theorem sum_states {R : Type*} [AddCommMonoid R] [Fintype (State T ι)]
    [Fintype (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)]
    [∀ l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I,
      Fintype (∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0))] (f : State T ι → R) :
    ∑ s, f s = ∑ l, ∑ b, f ⟨l, b⟩ :=
  (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans
    (Finset.sum_sigma Finset.univ (fun _ => Finset.univ) f)

/-- Two states are equal when they have the same labels and the same index at every
tetrahedron. -/
theorem state_eq_iff {s t : State T ι} :
    s = t ↔ s.1 = t.1 ∧ ∀ τ, labelledIndex s τ = labelledIndex t τ := by
  refine ⟨fun h => h ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨h, h'⟩ => ?_⟩
  obtain ⟨l, b⟩ := s
  obtain ⟨l', b'⟩ := t
  obtain rfl : l = l' := h
  exact congrArg _ (funext fun τ => eq_of_heq (Sigma.mk.inj_iff.1 (h' τ)).2)

open Classical in
/-- The matrix between the states for two families of bases with the coefficients `e τ` at the
tetrahedron `τ`, which keeps the labels. -/
noncomputable def changeMatrix
    (e : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron →
      LabelledIndex ι' → LabelledIndex ι → k) :
    Matrix (State T ι') (State T ι) k :=
  Matrix.of fun s' s =>
    if s'.1 = s.1 then ∏ᶠ τ, e τ (labelledIndex s' τ) (labelledIndex s τ) else 0

omit [BraidedCategory C] [RightRigidCategory C] in
open Classical in
/-- Singling out an index of `B'` is the expansion of its vector in the basis `B`. -/
theorem sum_ite_eq_basisCoeff (S : I → C)
    (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (B' : ∀ a b c d, Module.Basis (ι' a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (q : I × I × I × I) [Fintype (ι q.1 q.2.1 q.2.2.1 q.2.2.2)]
    [Fintype (ι' q.1 q.2.1 q.2.2.1 q.2.2.2)]
    (L : (S q.1 ⊗ S q.2.1 ⟶ S q.2.2.1 ⊗ S q.2.2.2) →ₗ[k] k) (p' : LabelledIndex ι')
    (hp : p'.1 = q) :
    ∑ i, (if p' = ⟨q, i⟩ then 1 else 0) * L (B' q.1 q.2.1 q.2.2.1 q.2.2.2 i) =
      ∑ j, basisCoeff S B B' p' ⟨q, j⟩ * L (B q.1 q.2.1 q.2.2.1 q.2.2.2 j) := by
  obtain ⟨q', i₀⟩ := p'
  obtain rfl : q' = q := hp
  simp only [basisCoeff, dif_pos, Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  conv_lhs => rw [← (B q'.1 q'.2.1 q'.2.2.1 q'.2.2.2).sum_repr
    (B' q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 i₀)]
  simp only [map_sum, map_smul, smul_eq_mul]

open Classical in
/-- Singling out an index of `B'` is the expansion of its dual vector in the dual family of
`B`. -/
theorem sum_ite_eq_dualCoeff {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) (S : I → C)
    (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (B' : ∀ a b c d, Module.Basis (ι' a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (q : I × I × I × I) [Fintype (ι q.1 q.2.1 q.2.2.1 q.2.2.2)]
    [Fintype (ι' q.1 q.2.1 q.2.2.1 q.2.2.2)]
    (L : (S q.2.2.1 ⊗ S q.2.2.2 ⟶ S q.1 ⊗ S q.2.1) →ₗ[k] k) (p' : LabelledIndex ι')
    (hp : p'.1 = q) :
    ∑ i, (if p' = ⟨q, i⟩ then 1 else 0) *
        L (dualVector k θ (B' q.1 q.2.1 q.2.2.1 q.2.2.2) i) =
      ∑ j, dualCoeff θ S B B' p' ⟨q, j⟩ *
        L (dualVector k θ (B q.1 q.2.1 q.2.2.1 q.2.2.2) j) := by
  obtain ⟨q', i₀⟩ := p'
  obtain rfl : q' = q := hp
  simp only [dualCoeff, dif_pos, Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  conv_lhs => rw [dualVector_eq_sum hθ hend (B q'.1 q'.2.1 q'.2.2.1 q'.2.2.2)]
  simp only [map_sum, map_smul, smul_eq_mul]

section Cylinder

variable (θ : 𝟭 C ≅ 𝟭 C) (S : I → C) (Z : T.Cylinder) {o : T.Orientation 3}
  (ε : Z.Orientation o)

/-- A 4-simplex of the cylinder is positive. -/
abbrev IsPositiveSimplex
    (ξ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) : Prop :=
  ∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1

variable (k) in
/-- The product of the symbols of the 4-simplices of a cylinder on arbitrary coupons. -/
noncomputable def couponValue
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    (a : ∀ τ, FusionSpace S l τ × CoFusionSpace S l τ) : k :=
  ∏ᶠ ξ, symbolHom k θ S l ξ (IsPositiveSimplex Z ε ξ) (fun τ => (a τ).1) (fun τ => (a τ).2)

open Classical in
/-- The coefficients of the change from `B` to `B'` at the copy under `φ` of a tetrahedron of
`T`: those of the vectors or those of the dual vectors, as the tetrahedron carries the one or
the other. -/
noncomputable def endCoeff
    (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (B' : ∀ a b c d, Module.Basis (ι' a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
    (φ : Fin T.numVertices ↪o Fin Z.toTriangulationB.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ Z.toTriangulationB.faces)
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    LabelledIndex ι' → LabelledIndex ι → k :=
  if ∃ ξ, IsBasisFace (IsPositiveSimplex Z ε ξ) (mapTetrahedron φ hφ τ) ξ then basisCoeff S B B'
  else dualCoeff θ S B B'

/-- A tetrahedron that carries a basis vector in a 4-simplex is one of its faces. -/
theorem isFaceOf_of_isBasisFace {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    {P : Prop} {τ : K.OrdTetrahedron} {ξ : K.OrdFourSimplex} (h : IsBasisFace P τ ξ) :
    IsFaceOf τ ξ := by
  unfold IsBasisFace at h
  unfold IsFaceOf
  tauto

open Classical in
/-- Two products over the tetrahedra of a triangulation, collected at their images. -/
theorem prod_mul_prod_fiberwise {α β : Type*} [Fintype α] [Fintype β] {Q : Type*}
    (f f' : α → β) (g g' : α → Q → k) (J : β → Q) :
    (∏ τ, g τ (J (f τ))) * ∏ τ, g' τ (J (f' τ)) =
      ∏ σ : β, (∏ τ ∈ Finset.univ.filter (f · = σ), g τ (J σ)) *
        ∏ τ ∈ Finset.univ.filter (f' · = σ), g' τ (J σ) := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise Finset.univ f fun τ => g τ (J (f τ)),
    ← Finset.prod_fiberwise Finset.univ f' fun τ => g' τ (J (f' τ))]
  congr 1 <;> refine Finset.prod_congr rfl fun σ _ => Finset.prod_congr rfl fun τ hτ => ?_ <;>
    rw [(Finset.mem_filter.1 hτ).2]

open Classical in
/-- The product of the symbols after replacing the coupons at one tetrahedron, in the symbols of
the replaced vectors and dual vectors. -/
theorem couponValue_update
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    (σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (a : ∀ τ, FusionSpace S l τ × CoFusionSpace S l τ)
    (x : FusionSpace S l σ × CoFusionSpace S l σ) :
    couponValue k θ S Z ε l (Function.update a σ x) =
      ∏ᶠ ξ, symbolHom k θ S l ξ (IsPositiveSimplex Z ε ξ)
        (Function.update (fun τ => (a τ).1) σ x.1) (Function.update (fun τ => (a τ).2) σ x.2) :=
  finprod_congr fun ξ => congrArg₂ (fun u g => symbolHom k θ S l ξ (IsPositiveSimplex Z ε ξ) u g)
    (funext (Function.apply_update (fun _ => Prod.fst) a σ x))
    (funext (Function.apply_update (fun _ => Prod.snd) a σ x))

open Classical in
/-- Replacing the coupons of a tetrahedron that is a face of no 4-simplex changes nothing. -/
theorem couponValue_update_of_forall_not_isFaceOf
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    {σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    (h : ∀ ξ, ¬ IsFaceOf σ ξ) (a : ∀ τ, FusionSpace S l τ × CoFusionSpace S l τ)
    (x : FusionSpace S l σ × CoFusionSpace S l σ) :
    couponValue k θ S Z ε l (Function.update a σ x) = couponValue k θ S Z ε l a := by
  rw [couponValue_update]
  exact finprod_congr fun ξ => symbolHom_update_of_not_isFaceOf θ S l ξ _ (h ξ) _ _ x.1 x.2

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {θ}

open Classical in
include hunit in
/-- At a tetrahedron that is a face of one 4-simplex only, where it carries a vector of a
basis, the product of the symbols is linear in that vector. -/
theorem exists_couponValue_update_of_isBasisFace (hθ : IsRibbon θ)
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    {σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    {ξ₀ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex}
    (hb : IsBasisFace (IsPositiveSimplex Z ε ξ₀) σ ξ₀) (h : ∀ ξ, ξ ≠ ξ₀ → ¬ IsFaceOf σ ξ)
    (a : ∀ τ, FusionSpace S l τ × CoFusionSpace S l τ) :
    ∃ L : FusionSpace S l σ →ₗ[k] k, ∀ x,
      couponValue k θ S Z ε l (Function.update a σ x) = L x.1 := by
  have := Fintype.ofFinite Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex
  set u := fun τ => (a τ).1
  set g := fun τ => (a τ).2
  obtain ⟨L, hL⟩ := exists_linearMap_symbolHom_update_of_isBasisFace hunit hθ S l ξ₀ _ hb u g
  refine ⟨(∏ ξ ∈ Finset.univ.erase ξ₀, symbolHom k θ S l ξ (IsPositiveSimplex Z ε ξ) u g) • L,
    fun x => ?_⟩
  rw [couponValue_update, finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ξ₀), hL,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun ξ hξ =>
    symbolHom_update_of_not_isFaceOf θ S l ξ _ (h ξ (Finset.mem_erase.1 hξ).1) u g x.1 x.2

open Classical in
include hunit in
/-- At a tetrahedron that is a face of one 4-simplex only, where it carries a dual vector, the
product of the symbols is linear in that vector. -/
theorem exists_couponValue_update_of_isDualFace (hθ : IsRibbon θ)
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    {σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    {ξ₀ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex}
    (hd : IsDualFace (IsPositiveSimplex Z ε ξ₀) σ ξ₀) (h : ∀ ξ, ξ ≠ ξ₀ → ¬ IsFaceOf σ ξ)
    (a : ∀ τ, FusionSpace S l τ × CoFusionSpace S l τ) :
    ∃ L : CoFusionSpace S l σ →ₗ[k] k, ∀ x,
      couponValue k θ S Z ε l (Function.update a σ x) = L x.2 := by
  have := Fintype.ofFinite Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex
  set u := fun τ => (a τ).1
  set g := fun τ => (a τ).2
  obtain ⟨L, hL⟩ := exists_linearMap_symbolHom_update_of_isDualFace hunit hθ S l ξ₀ _ hd u g
  refine ⟨(∏ ξ ∈ Finset.univ.erase ξ₀, symbolHom k θ S l ξ (IsPositiveSimplex Z ε ξ) u g) • L,
    fun x => ?_⟩
  rw [couponValue_update, finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ξ₀), hL,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun ξ hξ =>
    symbolHom_update_of_not_isFaceOf θ S l ξ _ (h ξ (Finset.mem_erase.1 hξ).1) u g x.1 x.2

open Classical in
include hunit in
/-- At a tetrahedron that is a face of two 4-simplices, carrying a vector of a basis in one and
a dual vector in the other, the product of the symbols is bilinear in the two. -/
theorem exists_couponValue_update_of_pair (hθ : IsRibbon θ)
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    {σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    {ξ₁ ξ₂ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex}
    (hne : ξ₁ ≠ ξ₂) (hb : IsBasisFace (IsPositiveSimplex Z ε ξ₁) σ ξ₁)
    (hd : IsDualFace (IsPositiveSimplex Z ε ξ₂) σ ξ₂)
    (h : ∀ ξ, ξ ≠ ξ₁ → ξ ≠ ξ₂ → ¬ IsFaceOf σ ξ)
    (a : ∀ τ, FusionSpace S l τ × CoFusionSpace S l τ) :
    ∃ β : FusionSpace S l σ →ₗ[k] CoFusionSpace S l σ →ₗ[k] k, ∀ x,
      couponValue k θ S Z ε l (Function.update a σ x) = β x.1 x.2 := by
  have := Fintype.ofFinite Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex
  set u := fun τ => (a τ).1
  set g := fun τ => (a τ).2
  obtain ⟨L₁, hL₁⟩ := exists_linearMap_symbolHom_update_of_isBasisFace hunit hθ S l ξ₁ _ hb u g
  obtain ⟨L₂, hL₂⟩ := exists_linearMap_symbolHom_update_of_isDualFace hunit hθ S l ξ₂ _ hd u g
  refine ⟨L₁.smulRight ((∏ ξ ∈ (Finset.univ.erase ξ₁).erase ξ₂,
    symbolHom k θ S l ξ (IsPositiveSimplex Z ε ξ) u g) • L₂), fun x => ?_⟩
  rw [couponValue_update, finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ξ₁),
    ← Finset.mul_prod_erase (Finset.univ.erase ξ₁) _
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ ξ₂⟩), hL₁, hL₂, LinearMap.smulRight_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [mul_comm (L₂ x.2)]
  congr 2
  refine Finset.prod_congr rfl fun ξ hξ => ?_
  exact symbolHom_update_of_not_isFaceOf θ S l ξ _
    (h ξ (Finset.mem_erase.1 (Finset.mem_erase.1 hξ).2).1 (Finset.mem_erase.1 hξ).1) u g x.1 x.2

end Cylinder

section Exchanged

variable [Finite I] {θ : 𝟭 C ≅ 𝟭 C} [∀ a b c d, Finite (ι a b c d)] [∀ a b c d, Finite (ι' a b c d)]
  (hθ : IsPremodular k θ) (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1)
  {S : I → C} (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
  (B' : ∀ a b c d, Module.Basis (ι' a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d))
  (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o)
  (h2 : ∀ t : Z.toTriangulationB.Simplex 3,
    Nat.card {s : Z.toTriangulationB.Simplex 4 // t.1 ⊆ s.1} ≤ 2)

/-- The coupons of a state: the vectors and dual vectors of the bases at its indices. -/
noncomputable def stateCoupon (θ : 𝟭 C ≅ 𝟭 C)
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    (σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (i : ι (l σ.face3) (l σ.face1) (l σ.face2) (l σ.face0)) :
    FusionSpace S l σ × CoFusionSpace S l σ :=
  (B _ _ _ _ i, dualVector k θ (B _ _ _ _) i)

omit [Finite I] [∀ a b c d, Finite (ι a b c d)] [∀ a b c d, Finite (ι' a b c d)] in
include hθ hend h2 in
open Classical in
/-- At the copy of a tetrahedron at an end, singling out an index of `B'` is the weighted sum
over the indices of `B` with the coefficients of the change of basis there. -/
theorem sum_update_end
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    (φ : Fin T.numVertices ↪o Fin Z.toTriangulationB.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ Z.toTriangulationB.faces)
    {σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    (hσ : σ ∈ Set.range (mapTetrahedron Z.top Z.top_mem) ∪
      Set.range (mapTetrahedron Z.bottom Z.bottom_mem))
    {τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    (hτ : mapTetrahedron φ hφ τ = σ) (a : ∀ σ, FusionSpace S l σ × CoFusionSpace S l σ)
    (p' : LabelledIndex ι') (hp' : p'.1 = (l σ.face3, l σ.face1, l σ.face2, l σ.face0))
    [∀ a b c d, Fintype (ι a b c d)] [∀ a b c d, Fintype (ι' a b c d)] :
    ∑ i, (if p' = ⟨(l σ.face3, l σ.face1, l σ.face2, l σ.face0), i⟩ then (1 : k) else 0) *
        couponValue k θ S Z ε l (Function.update a σ (stateCoupon B' Z θ l σ i)) =
      ∑ j, endCoeff θ S Z ε B B' φ hφ τ p' ⟨(l σ.face3, l σ.face1, l σ.face2, l σ.face0), j⟩ *
        couponValue k θ S Z ε l (Function.update a σ (stateCoupon B Z θ l σ j)) := by
  have := hθ.1.monoidalPreadditiveB
  have := hθ.1.monoidalLinear
  have hunit := hθ.1.unit_end
  obtain ⟨ξ, hξ, hothers⟩ := exists_cofaces_end Z ε h2 hσ
  unfold endCoeff
  rw [hτ]
  by_cases hb : ∃ ζ, IsBasisFace (IsPositiveSimplex Z ε ζ) σ ζ
  · obtain ⟨ζ, hζ⟩ := hb
    have hζξ : ζ = ξ := by_contra fun hne => hothers ζ hne (isFaceOf_of_isBasisFace hζ)
    obtain ⟨L, hL⟩ := exists_couponValue_update_of_isBasisFace S Z ε hunit hθ.2 l
      (hζξ ▸ hζ) hothers a
    rw [if_pos ⟨ζ, hζ⟩]
    simp only [hL, stateCoupon]
    exact sum_ite_eq_basisCoeff S B B' _ L p' hp'
  · obtain ⟨L, hL⟩ := exists_couponValue_update_of_isDualFace S Z ε hunit hθ.2 l
      (hξ.resolve_left fun h => hb ⟨ξ, h⟩) hothers a
    rw [if_neg hb]
    simp only [hL, stateCoupon]
    exact sum_ite_eq_dualCoeff hθ hend S B B' _ L p' hp'

omit [Finite I] [∀ a b c d, Finite (ι a b c d)] [∀ a b c d, Finite (ι' a b c d)] in
include hθ hend h2 in
open Classical in
/-- At an inner tetrahedron the sum over the indices does not depend on the basis. -/
theorem sum_update_inner
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    {σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron}
    (hσ : σ ∉ Set.range (mapTetrahedron Z.top Z.top_mem) ∪
      Set.range (mapTetrahedron Z.bottom Z.bottom_mem))
    (a : ∀ σ, FusionSpace S l σ × CoFusionSpace S l σ)
    [∀ a b c d, Fintype (ι a b c d)] [∀ a b c d, Fintype (ι' a b c d)] :
    ∑ i, couponValue k θ S Z ε l (Function.update a σ (stateCoupon B' Z θ l σ i)) =
      ∑ j, couponValue k θ S Z ε l (Function.update a σ (stateCoupon B Z θ l σ j)) := by
  have := hθ.1.monoidalPreadditiveB
  have := hθ.1.monoidalLinear
  have hunit := hθ.1.unit_end
  rcases exists_cofaces_inner Z ε h2 hσ with hnone | ⟨ξ₁, ξ₂, hne, hb, hd, hothers⟩
  · simp only [couponValue_update_of_forall_not_isFaceOf θ S Z ε l hnone, Finset.sum_const,
      Finset.card_univ]
    rw [Fintype.card_congr ((B' _ _ _ _).indexEquiv (B _ _ _ _))]
  · obtain ⟨β, hβ⟩ := exists_couponValue_update_of_pair S Z ε hunit hθ.2 l hne hb hd hothers a
    simp only [hβ, stateCoupon]
    exact LinearMap.sum_basis_dual_eq (tracePairing hunit θ _ _) β
      (fun w hw => eq_zero_of_forall_trace_comp_eq_zero_of_isPremodular hθ hend w hw)
      (B' _ _ _ _) (dualVector k θ (B' _ _ _ _))
      (fun i j => trace_comp_dualVector_of_isPremodular hθ hend _ i j)
      (B _ _ _ _) (dualVector k θ (B _ _ _ _))
      (fun i j => trace_comp_dualVector_of_isPremodular hθ hend _ i j)

omit [Finite I] [∀ a b c d, Finite (ι a b c d)] [∀ a b c d, Finite (ι' a b c d)] in
include hθ hend h2 in
open Classical in
/-- For fixed labels, the sum over the indices with those of the ends held at states for `B'` is
the sum over the indices for `B` weighted by the coefficients of the change of basis. -/
theorem sum_index_exchange (γ' β' : State T ι')
    (l : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle → I)
    (hγ : (fun t => l (mapTriangle Z.top Z.top_mem t)) = γ'.1)
    (hβ : (fun t => l (mapTriangle Z.bottom Z.bottom_mem t)) = β'.1)
    [Fintype T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron]
    [Fintype Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron]
    [∀ a b c d, Fintype (ι a b c d)] [∀ a b c d, Fintype (ι' a b c d)] :
    ∑ b : ∀ σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        ι' (l σ.face3) (l σ.face1) (l σ.face2) (l σ.face0),
      (∏ τ, if labelledIndex γ' τ = labelledIndex (restrictState Z.top Z.top_mem ⟨l, b⟩) τ
          then (1 : k) else 0) *
        (∏ τ, if labelledIndex β' τ = labelledIndex (restrictState Z.bottom Z.bottom_mem ⟨l, b⟩) τ
          then (1 : k) else 0) *
        couponValue k θ S Z ε l (fun σ => stateCoupon B' Z θ l σ (b σ)) =
    ∑ b : ∀ σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        ι (l σ.face3) (l σ.face1) (l σ.face2) (l σ.face0),
      (∏ τ, endCoeff θ S Z ε B B' Z.top Z.top_mem τ (labelledIndex γ' τ)
          (labelledIndex (restrictState Z.top Z.top_mem ⟨l, b⟩) τ)) *
        (∏ τ, endCoeff θ S Z ε B B' Z.bottom Z.bottom_mem τ (labelledIndex β' τ)
          (labelledIndex (restrictState Z.bottom Z.bottom_mem ⟨l, b⟩) τ)) *
        couponValue k θ S Z ε l (fun σ => stateCoupon B Z θ l σ (b σ)) := by
  have : ∀ σ, Nonempty (FusionSpace S l σ × CoFusionSpace S l σ) := fun σ => ⟨(0, 0)⟩
  obtain ⟨γl, γb⟩ := γ'
  obtain ⟨βl, βb⟩ := β'
  subst hγ hβ
  -- the label quadruple and the two ends at a tetrahedron of the cylinder
  set Q := fun σ : Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
    (l σ.face3, l σ.face1, l σ.face2, l σ.face0)
  set tp := mapTetrahedron Z.top Z.top_mem
  set bt := mapTetrahedron Z.bottom Z.bottom_mem
  simp only [show ∀ (κ : I → I → I → I → Type _) (b : ∀ σ, κ (l (OrdTetrahedron.face3 σ))
      (l (OrdTetrahedron.face1 σ)) (l (OrdTetrahedron.face2 σ)) (l (OrdTetrahedron.face0 σ))) τ,
    labelledIndex (restrictState Z.top Z.top_mem (⟨l, b⟩ : State Z.toTriangulationB κ)) τ =
      (⟨Q (tp τ), b (tp τ)⟩ : LabelledIndex κ) from fun _ _ _ => rfl,
    show ∀ (κ : I → I → I → I → Type _) (b : ∀ σ, κ (l (OrdTetrahedron.face3 σ))
      (l (OrdTetrahedron.face1 σ)) (l (OrdTetrahedron.face2 σ)) (l (OrdTetrahedron.face0 σ))) τ,
    labelledIndex (restrictState Z.bottom Z.bottom_mem (⟨l, b⟩ : State Z.toTriangulationB κ)) τ =
      (⟨Q (bt τ), b (bt τ)⟩ : LabelledIndex κ) from fun _ _ _ => rfl]
  simp only [fun b : ∀ σ, ι' (Q σ).1 (Q σ).2.1 (Q σ).2.2.1 (Q σ).2.2.2 =>
      prod_mul_prod_fiberwise tp bt
        (fun τ p => if labelledIndex (⟨fun t => l (mapTriangle Z.top Z.top_mem t), γb⟩ :
          State T ι') τ = p then (1 : k) else 0)
        (fun τ p => if labelledIndex (⟨fun t => l (mapTriangle Z.bottom Z.bottom_mem t), βb⟩ :
          State T ι') τ = p then (1 : k) else 0)
        (fun σ => (⟨Q σ, b σ⟩ : LabelledIndex ι')),
    fun b : ∀ σ, ι (Q σ).1 (Q σ).2.1 (Q σ).2.2.1 (Q σ).2.2.2 =>
      prod_mul_prod_fiberwise tp bt
        (fun τ => endCoeff θ S Z ε B B' Z.top Z.top_mem τ
          (labelledIndex (⟨fun t => l (mapTriangle Z.top Z.top_mem t), γb⟩ : State T ι') τ))
        (fun τ => endCoeff θ S Z ε B B' Z.bottom Z.bottom_mem τ
          (labelledIndex (⟨fun t => l (mapTriangle Z.bottom Z.bottom_mem t), βb⟩ : State T ι') τ))
        (fun σ => (⟨Q σ, b σ⟩ : LabelledIndex ι))]
  refine sum_prod_mul_exchange (fun σ i => stateCoupon B Z θ l σ i)
    (fun σ i => stateCoupon B' Z θ l σ i)
    (fun σ i => (∏ τ ∈ Finset.univ.filter (tp · = σ), endCoeff θ S Z ε B B' Z.top Z.top_mem τ
        (labelledIndex (⟨fun t => l (mapTriangle Z.top Z.top_mem t), γb⟩ : State T ι') τ)
        ⟨Q σ, i⟩) *
      ∏ τ ∈ Finset.univ.filter (bt · = σ), endCoeff θ S Z ε B B' Z.bottom Z.bottom_mem τ
        (labelledIndex (⟨fun t => l (mapTriangle Z.bottom Z.bottom_mem t), βb⟩ : State T ι') τ)
        ⟨Q σ, i⟩)
    (fun σ i => (∏ τ ∈ Finset.univ.filter (tp · = σ),
        if labelledIndex (⟨fun t => l (mapTriangle Z.top Z.top_mem t), γb⟩ : State T ι') τ =
          ⟨Q σ, i⟩ then 1 else 0) *
      ∏ τ ∈ Finset.univ.filter (bt · = σ),
        if labelledIndex (⟨fun t => l (mapTriangle Z.bottom Z.bottom_mem t), βb⟩ : State T ι') τ =
          ⟨Q σ, i⟩ then 1 else 0)
    (couponValue k θ S Z ε l) fun σ a => ?_
  by_cases hσ : σ ∈ Set.range tp ∪ Set.range bt
  · rcases id hσ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
    · rw [show Finset.univ.filter (tp · = tp τ) = {τ} by
          ext τ'; simpa using (show Function.Injective tp from tetrahedronMap_injective
            (L := T.complex.toPreAbstractSimplicialComplex) Z.top Z.top_mem).eq_iff,
        show Finset.univ.filter (bt · = tp τ) = ∅ by
          ext τ'; simp [tp, bt, Ne.symm (mapTetrahedron_top_ne_bottom Z τ τ')]]
      simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
      exact sum_update_end hθ hend B B' Z ε h2 l Z.top Z.top_mem hσ rfl a _ rfl
    · rw [show Finset.univ.filter (tp · = bt τ) = ∅ by
          ext τ'; simp [tp, bt, mapTetrahedron_top_ne_bottom Z τ' τ],
        show Finset.univ.filter (bt · = bt τ) = {τ} by
          ext τ'; simpa using (show Function.Injective bt from tetrahedronMap_injective
            (L := T.complex.toPreAbstractSimplicialComplex) Z.bottom Z.bottom_mem).eq_iff]
      simp only [Finset.prod_singleton, Finset.prod_empty, one_mul]
      exact sum_update_end hθ hend B B' Z ε h2 l Z.bottom Z.bottom_mem hσ rfl a _ rfl
  · rw [Finset.filter_eq_empty_iff.2 fun τ _ h => hσ (Or.inl ⟨τ, h⟩),
      Finset.filter_eq_empty_iff.2 fun τ _ h => hσ (Or.inr ⟨τ, h⟩)]
    simp only [Finset.prod_empty, mul_one, one_mul]
    exact sum_update_inner hθ hend B B' Z ε h2 l hσ a

/-- The power of the sum of the squared dimensions in the state sum of a cylinder. -/
noncomputable abbrev cylinderScalar (θ : 𝟭 C ≅ 𝟭 C) (S : I → C) : k :=
  (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
    (((Z.toTriangulationB.numVertices : ℤ) - T.numVertices) -
      ((Nat.card Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ) -
        Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge))

/-- The term of a state of the cylinder in its relative state sum. -/
noncomputable abbrev stateWeight (θ : 𝟭 C ≅ 𝟭 C) (s : State Z.toTriangulationB ι) : k :=
  relWeight (L := T.complex.toPreAbstractSimplicialComplex)
    (K := Z.toTriangulationB.complex.toPreAbstractSimplicialComplex) k θ S B
    (fun f => ∃ t : Z.toTriangulationB.Simplex 4, (∀ i, t.vertex i = f i) ∧ ε.sign t = 1)
    Z.top Z.top_mem s

omit [Finite I] [∀ a b c d, Finite (ι a b c d)] in
open Classical in
/-- The term of a state is the product of the dimensions of the triangles below the top and of
the symbols on the coupons of the state. -/
theorem stateWeight_eq (s : State Z.toTriangulationB ι) :
    stateWeight B Z ε θ s =
      (∏ᶠ t, if t ∈ Set.range (mapTriangle Z.top Z.top_mem) then (1 : k)
        else ribbonScalarDim k θ (S (s.1 t))) *
        couponValue k θ S Z ε s.1 (fun σ => stateCoupon B Z θ s.1 σ (s.2 σ)) :=
  rfl

omit [Finite I] [∀ a b c d, Finite (ι a b c d)] in
open Classical in
/-- An entry of the state sum of a cylinder as a sum over the states. -/
theorem cylinderOperator_apply_eq_sum [Fintype (State Z.toTriangulationB ι)] (γ β : State T ι) :
    cylinderOperator k θ S B Z ε γ β = cylinderScalar Z θ S *
      ∑ s, if restrictState Z.top Z.top_mem s = γ ∧ restrictState Z.bottom Z.bottom_mem s = β
        then stateWeight B Z ε θ s else 0 := by
  rw [cylinderOperator_eq_relStateSum]
  exact congrArg _ (finsum_eq_sum_of_fintype _)

omit [∀ a b c d, Finite (ι' a b c d)] in
open Classical in
/-- The state sum of a cylinder between two matrices of changes of bases, as a sum over the
states. -/
theorem changeMatrix_mul_cylinderOperator_mul_apply [Fintype (State Z.toTriangulationB ι)]
    (e e' : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron →
      LabelledIndex ι' → LabelledIndex ι → k) (γ' β' : State T ι') :
    (changeMatrix e * cylinderOperator k θ S B Z ε * (changeMatrix e').transpose) γ' β' =
      cylinderScalar Z θ S * ∑ s, changeMatrix e γ' (restrictState Z.top Z.top_mem s) *
        changeMatrix e' β' (restrictState Z.bottom Z.bottom_mem s) * stateWeight B Z ε θ s := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cylinderOperator_apply_eq_sum B Z ε,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun β _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  ring

include hθ hend h2 in
open Classical in
/-- **Change of bases.** The state sum of a cylinder for the bases `B'` is the state sum for the
bases `B` between the matrices of the change of basis at the two ends. -/
theorem cylinderOperator_eq_changeMatrix_mul :
    cylinderOperator k θ S B' Z ε =
      changeMatrix (endCoeff θ S Z ε B B' Z.top Z.top_mem) * cylinderOperator k θ S B Z ε *
        (changeMatrix (endCoeff θ S Z ε B B' Z.bottom Z.bottom_mem)).transpose := by
  have : ∀ a b c d, Fintype (ι a b c d) := fun _ _ _ _ => Fintype.ofFinite _
  have : ∀ a b c d, Fintype (ι' a b c d) := fun _ _ _ _ => Fintype.ofFinite _
  have := Fintype.ofFinite I
  have : Fintype Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Fintype.ofFinite _
  have : Fintype Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    Fintype.ofFinite _
  have : Fintype T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Fintype.ofFinite _
  ext γ' β'
  rw [changeMatrix_mul_cylinderOperator_mul_apply, cylinderOperator_apply_eq_sum, sum_states,
    sum_states]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  by_cases hl : (fun t => l (mapTriangle Z.top Z.top_mem t)) = γ'.1 ∧
      (fun t => l (mapTriangle Z.bottom Z.bottom_mem t)) = β'.1
  · set W : k := ∏ᶠ t, if t ∈ Set.range (mapTriangle Z.top Z.top_mem) then (1 : k)
      else ribbonScalarDim k θ (S (l t))
    have h := congrArg (W * ·) (sum_index_exchange hθ hend B B' Z ε h2 γ' β' l hl.1 hl.2)
    simp only [Finset.mul_sum] at h
    refine ((Finset.sum_congr rfl fun b _ => ?_).trans h).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    · have ht : γ'.1 = (restrictState Z.top Z.top_mem (⟨l, b⟩ : State _ ι')).1 := hl.1.symm
      have hb : β'.1 = (restrictState Z.bottom Z.bottom_mem (⟨l, b⟩ : State _ ι')).1 := hl.2.symm
      simp only [eq_comm (b := γ'), eq_comm (b := β'), state_eq_iff (s := γ'),
        state_eq_iff (s := β'), ← ht, ← hb, true_and, Finset.prod_boole, Finset.mem_univ,
        true_imp_iff, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, stateWeight_eq]
      split_ifs <;> first | rfl | simp_all
    · have ht : γ'.1 = (restrictState Z.top Z.top_mem (⟨l, b⟩ : State _ ι)).1 := hl.1.symm
      have hb : β'.1 = (restrictState Z.bottom Z.bottom_mem (⟨l, b⟩ : State _ ι)).1 := hl.2.symm
      simp only [changeMatrix, Matrix.of_apply, if_pos ht, if_pos hb, finprod_eq_prod_of_fintype,
        stateWeight_eq, W]
      ring
  · refine (Finset.sum_eq_zero fun b _ => if_neg ?_).trans (Finset.sum_eq_zero fun b _ => ?_).symm
    · exact fun h => hl ⟨congrArg Sigma.fst h.1, congrArg Sigma.fst h.2⟩
    · rcases not_and_or.1 hl with h | h <;>
        simp only [changeMatrix, Matrix.of_apply, if_neg (Ne.symm h), zero_mul, mul_zero,
          restrictState]

include hθ hend h2 in
/-- The rank of the state sum of a cylinder for one family of bases bounds that for another. -/
theorem rank_cylinderOperator_le :
    (cylinderOperator k θ S B' Z ε).rank ≤ (cylinderOperator k θ S B Z ε).rank := by
  rw [cylinderOperator_eq_changeMatrix_mul hθ hend B B' Z ε h2]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

include hθ hend h2 in
/-- **The dimension of the Crane–Yetter state space does not depend on the bases**, for a
cylinder in which every tetrahedron lies on at most two 4-simplices. -/
theorem finrank_stateSpace_eq_of_bases (hl : IsSimpleLabelling k θ S) :
    Module.finrank k (stateSpace k θ S hl B Z ε) =
      Module.finrank k (stateSpace k θ S hl B' Z ε) := by
  rw [finrank_stateSpace_eq_rank, finrank_stateSpace_eq_rank]
  exact le_antisymm (rank_cylinderOperator_le hθ hend B' B Z ε h2)
    (rank_cylinderOperator_le hθ hend B B' Z ε h2)

end Exchanged

end LatticeConjectures
