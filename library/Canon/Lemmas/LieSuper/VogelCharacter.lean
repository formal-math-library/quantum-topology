import Canon.Jacobi.VogelRing
import Canon.Lemmas.LieSuper.DiagramTensor
import Canon.Lemmas.LieSuper.KillingTensor
import Canon.Lemmas.LieSuper.Ladder.Basic
import Canon.Lemmas.LieSuper.MercedesWeight
import Canon.Lemmas.LieSuper.TensorParity
import Canon.Lemmas.LieSuper.TreeInsert

/-!
# The character of Vogel's algebra for a metrized Lie superalgebra

An element `u` of Vogel's algebra `Λ` acts on the space of connected diagrams with a trivalent
vertex by insertion at a vertex. The character of a metrized Lie superalgebra sends `u` to the
scalar by which this action multiplies the tensors of all such diagrams, when there is exactly
one such scalar. This file collects what is needed to compute it.

The tensor of a class of diagrams does not depend on the homogeneous basis: its coordinates in
two bases are related by the change of coordinates of tensors. So the scalar can be found in the
coordinates of one basis, and when the bracket is not zero it is read off from the tensor with
three factors: if the tensor of `u` is `c` times the tensor of the tripod, the character is `c`
at `u`. For a simple metrized Lie superalgebra of finite dimension over an algebraically closed
field the tensor of every element of `Λ` is a multiple of the tensor of the tripod, so the
character is a homomorphism of rings defined on all of `Λ`, and it multiplies the weight systems
of the representations.

## Main definitions

* `LieSuperalgebraB.coordChange`: the change of the coordinates of a tensor with `m` factors
  between two bases.

## Main results

* `LieSuperalgebraB.tensorCoeff_eq_stateSum`: for all basis vectors even and an orthonormal
  basis, the tensor of a diagram is the plain state sum of the structure constants.
* `LieSuperalgebraB.coordChange_diagramTensor`: the tensor of a class of diagrams in two
  homogeneous bases.
* `LieSuperalgebraB.vogelCharacter_eq_of_forall`, `LieSuperalgebraB.vogelCharacter_eq_of_tripod`:
  the value of the character from one homogeneous basis, and from the tensor with three factors.
* `LieSuperalgebraB.vogelCharacter_one`, `LieSuperalgebraB.vogelCharacter_mul`,
  `LieSuperalgebraB.vogelCharacter_smul_add`: the character is multiplicative and linear.
* `LieSuperalgebraB.diagramTensor_eq_zero_of_odd`,
  `LieSuperalgebraB.diagramTensor_relabelLegs_swap`: the tensor is even, and exchanging two
  neighbouring legs exchanges two factors with the sign of the super vector spaces.
* `LieSuperalgebraB.exists_diagramTensor_val_eq_smul_tripod_of_isSimple`: for a simple metrized
  Lie superalgebra the tensor of an element of `Λ` is a multiple of the tensor of the tripod.
* `LieSuperalgebraB.diagramTensor_act_eq_vogelCharacter_smul_of_isSimple`,
  `LieSuperalgebraB.exists_ringHom_vogelCharacter_of_isSimple`: the character of a simple
  metrized Lie superalgebra is defined on all of `Λ` and is a homomorphism of rings.
* `LieSuperalgebraB.weightSystem_mercedesAct_of_isSimple`: it multiplies the weight systems.
* `LieSuperalgebraB.vogelCharacter_triangle_of_orthonormal`,
  `LieSuperalgebraB.vogelCharacter_triangle_of_isSimple`: the value at the triangle, half the
  ratio of the Killing form to the form.
-/

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

section General

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the form does not metrize the Lie superalgebra, the tensor is the zero
map. -/
theorem diagramTensor_eq_zero_of_not_isMetrized (k : Type*) [CommRing k] [Algebra k K]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (hB : ¬ g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (m : ℕ) : g.diagramTensor k B b m = 0 := by
  unfold diagramTensor
  rw [dif_neg hB]

end General

section BasisChange

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
  {b : g.HomogeneousBasis ι} {b' : g.HomogeneousBasis ι'}

/-- The change of the coordinates of a tensor with `m` factors from a basis `b'` to a basis `b`:
the coordinate at `a` is the sum of the coordinates at `a'`, each multiplied at every factor by
the coordinate in `b` of the vector of `b'`. -/
noncomputable def coordChange (b : Module.Basis ι R L) (b' : Module.Basis ι' R L) (m : ℕ) :
    ((Fin m → ι') → R) →ₗ[R] ((Fin m → ι) → R) where
  toFun f a := ∑ a' : Fin m → ι', f a' * ∏ l : Fin m, b.repr (b' (a' l)) (a l)
  map_add' f f' := by
    funext a
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext a
    simp [Finset.mul_sum, mul_assoc]

/-- The coordinates of the tensor of a numbered diagram in two homogeneous bases are
related by the change of coordinates. -/
theorem coordChange_tensorCoeff {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    coordChange b.basis b'.basis m (g.tensorCoeff B b' D) = g.tensorCoeff B b D :=
  funext fun a => sum_tensorCoeff_mul_prod_repr b b' D a

end BasisChange

section BasisChangeTensor

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {b : g.HomogeneousBasis ι} {b' : g.HomogeneousBasis ι'}

/-- The tensor does not depend on the basis: the coordinates of the tensor of a class
of diagrams in two homogeneous bases are related by the change of coordinates of
tensors; nothing is asked of the form. -/
theorem coordChange_diagramTensor (k : Type*) [CommRing k] [Algebra k K]
    (m : ℕ) (x : Space k (Fin m)) :
    coordChange b.basis b'.basis m (g.diagramTensor k B b' m x) = g.diagramTensor k B b m x := by
  by_cases h : g.IsMetrized B
  · have e : (coordChange b.basis b'.basis m).restrictScalars k ∘ₗ g.diagramTensor k B b' m =
        g.diagramTensor k B b m := by
      refine Space.hom_ext fun n D => ?_
      rw [LinearMap.comp_apply, diagramTensor_of_isMetrized k h,
        LinearMap.restrictScalars_apply, coordChange_tensorCoeff,
        diagramTensor_of_isMetrized k h]
    exact LinearMap.congr_fun e x
  · rw [diagramTensor_eq_zero_of_not_isMetrized k h, diagramTensor_eq_zero_of_not_isMetrized k h,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- A scalar by which the vertex action of `u` multiplies the tensors in the coordinates of a
homogeneous basis `b'` does so in the coordinates of a homogeneous basis `b`. -/
theorem diagramTensor_act_eq_smul_of_basis [Algebra ℚ K]
    (u : Lambda) (c : K)
    (h : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b' m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b' m (Space.of ℚ n D))
    (m n : ℕ) (D : Diagram (Fin n) (Fin m)) (hD : D.Connected) (hn : 0 < n) :
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
      c • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  rw [← coordChange_diagramTensor ℚ (b := b) (b' := b'),
    ← coordChange_diagramTensor ℚ (b := b) (b' := b') m (Space.of ℚ n D), h m n D hD hn, map_smul]

end BasisChangeTensor

section Character

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {b : g.HomogeneousBasis ι}

/-- An element of `Λ` sends the class of a connected diagram with a trivalent vertex to a
combination of classes of connected diagrams with a trivalent vertex. -/
theorem act_of_mem_span (u : Lambda) {m n : ℕ} (D : Diagram (Fin n) (Fin m))
    (hD : D.Connected) (hn : 0 < n) :
    Lambda.act (Fin m) u (Space.of ℚ n D) ∈ Submodule.span ℚ
      {x | ∃ (n' : ℕ) (D' : Diagram (Fin n') (Fin m)),
        D'.Connected ∧ 0 < n' ∧ x = Space.of ℚ n' D'} := by
  rw [← Diagram.cls_fin (R := ℚ), Lambda.act_cls u D hD ⟨0, hn⟩]
  refine Submodule.span_induction (p := fun x _ => D.insertAt ℚ ⟨0, hn⟩ x ∈ Submodule.span ℚ
      {x | ∃ (n' : ℕ) (D' : Diagram (Fin n') (Fin m)),
        D'.Connected ∧ 0 < n' ∧ x = Space.of ℚ n' D'}) ?_ ?_ ?_ ?_
    (Lambda.val_mem_conn u)
  · rintro x ⟨nE, E, hE, rfl⟩
    rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices D _ hE.legsOnVertices]
    have := Lambda.nonempty_of_connected_three hE
    exact Submodule.subset_span ⟨_, _, (hD.replaceVertex _ hE).relabel _, Fintype.card_pos, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

/-- If the vertex action of `u` multiplies the tensors of the connected diagrams with a trivalent
vertex by `c`, it multiplies by `c` the tensor of every combination of such diagrams. -/
theorem diagramTensor_act_of_mem_span {u : Lambda} {c : K}
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    {m : ℕ} {y : Space ℚ (Fin m)}
    (hy : y ∈ Submodule.span ℚ {x | ∃ (n' : ℕ) (D' : Diagram (Fin n') (Fin m)),
        D'.Connected ∧ 0 < n' ∧ x = Space.of ℚ n' D'}) :
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u y) = c • g.diagramTensor ℚ B b m y := by
  refine Submodule.span_induction (p := fun y _ =>
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u y) = c • g.diagramTensor ℚ B b m y)
    ?_ ?_ ?_ ?_ hy
  · rintro x ⟨n', D', hD', hn', rfl⟩
    exact hc m n' D' hD' hn'
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, map_add, hx, hy, smul_add]
  · intro r x _ hx
    rw [map_smul, map_smul, map_smul, hx, smul_comm]

/-- The character is read off in one homogeneous basis: if, in its coordinates, the
vertex action of `u` multiplies the tensors of all connected diagrams with a trivalent vertex by
`c` and by no other scalar, then the value of the character at `u` is `c`. The scalar `c` works
in every homogeneous basis, and no other scalar does. -/
theorem vogelCharacter_eq_of_unique {u : Lambda} {c : K}
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    (hc' : ∀ c' : K, (∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c' • g.diagramTensor ℚ B b m (Space.of ℚ n D)) → c' = c) :
    g.vogelCharacter B u = c := by
  have huniq : ∀ c' : K, (∀ (d : ℕ) (b' : g.HomogeneousBasis (Fin d)) (m n : ℕ)
      (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b' m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c' • g.diagramTensor ℚ B b' m (Space.of ℚ n D)) → c' = c := fun c' h =>
    hc' c' (diagramTensor_act_eq_smul_of_basis (b := b) u c'
      (h _ (b.reindex (Fintype.equivFin ι))))
  have hex : ∃! c : K, ∀ (d : ℕ) (b' : g.HomogeneousBasis (Fin d)) (m n : ℕ)
      (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b' m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b' m (Space.of ℚ n D) :=
    ⟨c, fun _ b' => diagramTensor_act_eq_smul_of_basis (b := b') u c hc, huniq⟩
  have hB : g.IsMetrized B := by
    by_contra hB
    have h0 : ∀ c' : K, ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
        g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
          c' • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
      intro c' m n D _ _
      rw [diagramTensor_eq_zero_of_not_isMetrized ℚ hB, LinearMap.zero_apply,
        LinearMap.zero_apply, smul_zero]
    exact zero_ne_one ((hc' 0 (h0 0)).trans (hc' 1 (h0 1)).symm)
  unfold vogelCharacter
  rw [dif_pos ⟨hB, hex⟩]
  exact huniq _ hex.choose_spec.1

/-- If, in the coordinates of one homogeneous basis, the vertex action of `u`
multiplies the tensors of all connected diagrams with a trivalent vertex by `c`, and one of these
tensors is not zero, then the value of the character at `u` is `c`. -/
theorem vogelCharacter_eq_of_forall {u : Lambda} {c : K}
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    {m₀ n₀ : ℕ} {D₀ : Diagram (Fin n₀) (Fin m₀)} (hD₀ : D₀.Connected) (hn₀ : 0 < n₀)
    (hne : g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) ≠ 0) :
    g.vogelCharacter B u = c := by
  refine vogelCharacter_eq_of_unique hc fun c' hc' => ?_
  have h1 := hc' m₀ n₀ D₀ hD₀ hn₀
  rw [hc m₀ n₀ D₀ hD₀ hn₀] at h1
  have h2 : (c - c') • g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact (sub_eq_zero.mp h3).symm
  · exact absurd h3 hne

/-- The character sends the unit of `Λ` to `1`, as soon as the tensor of some
connected diagram with a trivalent vertex is not zero. -/
theorem vogelCharacter_one {m₀ n₀ : ℕ} {D₀ : Diagram (Fin n₀) (Fin m₀)} (hD₀ : D₀.Connected)
    (hn₀ : 0 < n₀) (hne : g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) ≠ 0) :
    g.vogelCharacter B 1 = 1 := by
  refine vogelCharacter_eq_of_forall (fun m n D hD hn => ?_) hD₀ hn₀ hne
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Diagram.cls_fin (R := ℚ), Lambda.act_one_cls D hD, one_smul]

/-- The character is multiplicative: if the vertex actions of `u` and `u'` multiply
the tensors of connected diagrams by `c` and `c'`, the value of the character at the product
`u * u'` in `Λ` is `c * c'`, the product of the values at `u` and `u'`. -/
theorem vogelCharacter_mul {u u' : Lambda} {c c' : K}
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    (hc' : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u' (Space.of ℚ n D)) =
        c' • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    {m₀ n₀ : ℕ} {D₀ : Diagram (Fin n₀) (Fin m₀)} (hD₀ : D₀.Connected) (hn₀ : 0 < n₀)
    (hne : g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) ≠ 0) :
    g.vogelCharacter B (u * u') = g.vogelCharacter B u * g.vogelCharacter B u' := by
  rw [vogelCharacter_eq_of_forall hc hD₀ hn₀ hne, vogelCharacter_eq_of_forall hc' hD₀ hn₀ hne]
  refine vogelCharacter_eq_of_forall (fun m n D hD hn => ?_) hD₀ hn₀ hne
  rw [Lambda.act_mul, diagramTensor_act_of_mem_span hc (act_of_mem_span u' D hD hn),
    hc' m n D hD hn, smul_smul]

/-- The character is additive and compatible with rational scalars: if the vertex
actions of `u` and `u'` multiply the tensors of connected diagrams by `c` and `c'`, the value at
`q • u + u'` is `q * c + c'`. -/
theorem vogelCharacter_smul_add {u u' : Lambda} {c c' : K} (q : ℚ)
    (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    (hc' : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u' (Space.of ℚ n D)) =
        c' • g.diagramTensor ℚ B b m (Space.of ℚ n D))
    {m₀ n₀ : ℕ} {D₀ : Diagram (Fin n₀) (Fin m₀)} (hD₀ : D₀.Connected) (hn₀ : 0 < n₀)
    (hne : g.diagramTensor ℚ B b m₀ (Space.of ℚ n₀ D₀) ≠ 0) :
    g.vogelCharacter B (q • u + u') = algebraMap ℚ K q * c + c' := by
  refine vogelCharacter_eq_of_forall (fun m n D hD hn => ?_) hD₀ hn₀ hne
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    hc m n D hD hn, hc' m n D hD hn, add_smul, mul_smul, algebraMap_smul]

end Character

section Orthonormal

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The tensor of the class of a diagram on any finite set of trivalent vertices, for a metrized
Lie superalgebra with an orthonormal basis of even vectors: the state sum of the structure
constants `-B([b i, b j], b k)`. -/
theorem diagramTensor_cls_eq_stateSum (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0)
    {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (D : Diagram V (Fin m)) (a : Fin m → ι) :
    g.diagramTensor ℚ B b m (D.cls ℚ) a =
      D.stateSum (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) a := by
  rw [Diagram.cls, diagramTensor_of_isMetrized ℚ h,
    tensorCoeff_eq_stateSum _ _ _ hp hB, stateSum_relabel]

/-- The tensor of the tripod of a metrized Lie superalgebra whose bracket is not zero, in an
orthonormal basis of even vectors, is not zero. -/
theorem diagramTensor_tripod_ne_zero (h : g.IsMetrized B) (hbr : ∃ x y : L, g.bracket x y ≠ 0)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0) :
    g.diagramTensor ℚ B b 3 (Space.of ℚ 1 tripod) ≠ 0 := by
  obtain ⟨i, j, k, hijk⟩ := h.exists_structure_ne_zero hbr b.basis
  intro h0
  have h1 := congrFun h0 ![i, j, k]
  rw [diagramTensor_of_isMetrized ℚ h, tensorCoeff_eq_stateSum _ _ _ hp hB, stateSum_tripod,
    Pi.zero_apply, neg_eq_zero] at h1
  exact hijk h1

/-- The triangle. For a metrized Lie superalgebra with an orthonormal basis of even
vectors whose Killing form `Tr(ad x ∘ ad y)` is `c` times the form, a triangle in place of a
trivalent vertex multiplies the tensor of a diagram by `c / 2`, half the value of the Casimir
element in the adjoint representation. -/
theorem diagramTensor_replaceVertex_triangle_of_orthonormal (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0) {c : K}
    (hc : ∀ x y : L, LinearMap.trace K L (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (v : Fin n) :
    g.diagramTensor ℚ B b m ((D.replaceVertex v triangle triangle_legsOnVertices).cls ℚ) =
      (c / 2) • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  have : CharZero K := algebraRat.charZero K
  funext a
  rw [diagramTensor_cls_eq_stateSum h b hp hB, Pi.smul_apply, diagramTensor_of_isMetrized ℚ h,
    tensorCoeff_eq_stateSum _ _ _ hp hB,
    stateSum_replaceVertex_of_forall _ D v triangle triangle_legsOnVertices (c / 2)
      (stateSum_structure_triangle h (b.part_one_eq_bot_of_forall_degree hp) b.basis hB
        two_ne_zero hc), smul_eq_mul]

/-- The character at the triangle. For a metrized Lie superalgebra with an orthonormal
basis of even vectors and a bracket that is not zero, whose Killing form `Tr(ad x ∘ ad y)` is
`c` times the form, the character sends the class of the triangle, the element `t` of `Λ`, to
`c / 2`: to `1 / 2` when the form is the Killing form itself. -/
theorem vogelCharacter_triangle_of_orthonormal (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0)
    (hbr : ∃ x y : L, g.bracket x y ≠ 0) {c : K}
    (hc : ∀ x y : L, LinearMap.trace K L (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (u : Lambda) (hu : Lambda.val u = triangle.cls ℚ) :
    g.vogelCharacter B u = c / 2 := by
  refine vogelCharacter_eq_of_forall (b := b) (fun m n D hD hn => ?_) tripod_connected
    Nat.zero_lt_one (diagramTensor_tripod_ne_zero h hbr b hp hB)
  rw [← Diagram.cls_fin (R := ℚ), Lambda.act_cls u D hD ⟨0, hn⟩, hu, insertAt_cls,
    insertCls_of_legsOnVertices _ _ triangle_legsOnVertices,
    diagramTensor_replaceVertex_triangle_of_orthonormal h b hp hB hc, Diagram.cls_fin]

end Orthonormal

section Gluing

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- Gluing, for every metrized Lie superalgebra over a field in every homogeneous basis: each
coefficient of the tensor of a diagram `D` with an element `x` of the connected part of the space
of diagrams with three legs inserted at its first trivalent vertex, which no edge of `D` joins
to itself, is a linear form of the tensor of `x`. -/
theorem exists_linearMap_diagramTensor_insertAt (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {n m : ℕ} (D : Diagram (Fin (n + 1)) (Fin m))
    (hloop : ∀ i j : Fin 3, D.pair (Sum.inl (0, i)) ≠ Sum.inl (0, j)) (a : Fin m → ι) :
    ∃ Φ : ((Fin 3 → ι) → K) →ₗ[K] K, ∀ x ∈ connSubmodule ℚ (Fin 3),
      g.diagramTensor ℚ B b m (D.insertAt ℚ 0 x) a = Φ (g.diagramTensor ℚ B b 3 x) := by
  refine ⟨g.tensorInsert B b D a, fun x hx => ?_⟩
  have hle : connSubmodule ℚ (Fin 3) ≤ LinearMap.eqLocus
      ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin m → ι => K) a) ∘ₗ
        (g.diagramTensor ℚ B b m) ∘ₗ D.insertAt ℚ 0)
      ((g.tensorInsert B b D a).restrictScalars ℚ ∘ₗ g.diagramTensor ℚ B b 3) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨nE, E, hE, rfl⟩
    have := Lambda.nonempty_of_connected_three hE
    show g.diagramTensor ℚ B b m (D.insertAt ℚ 0 (Space.of ℚ nE E)) a =
      g.tensorInsert B b D a (g.diagramTensor ℚ B b 3 (Space.of ℚ nE E))
    rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices D 0 hE.legsOnVertices,
      Diagram.cls_eq_of _ (insertEquiv nE n), diagramTensor_of_isMetrized ℚ h,
      diagramTensor_of_isMetrized ℚ h,
      tensorCoeff_replaceVertex h b (h.isUnit_det_toMatrix b.basis) D hloop E hE.legsOnVertices a]
  exact hle hx

/-- For every metrized Lie superalgebra over a field: if the tensor of an element `u`
of `Λ` is `c` times the tensor of the tripod, in the coordinates of a homogeneous basis, then
the vertex action of `u` multiplies the tensors of all connected diagrams with a trivalent
vertex by `c`. -/
theorem diagramTensor_act_eq_smul_of_tripod (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {u : Lambda} {c : K}
    (hu : g.diagramTensor ℚ B b 3 (Lambda.val u) =
      c • g.diagramTensor ℚ B b 3 (Diagram.tripod.cls ℚ))
    (m n : ℕ) (D : Diagram (Fin n) (Fin m)) (hD : D.Connected) (hn : 0 < n) :
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
      c • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases hloop : ∀ i j : Fin 3, D.pair (Sum.inl (0, i)) ≠ Sum.inl (0, j)
  · funext a
    obtain ⟨Φ, hΦ⟩ := exists_linearMap_diagramTensor_insertAt h b D hloop a
    have htri : Diagram.tripod.cls ℚ ∈ connSubmodule ℚ (Fin 3) :=
      Lambda.val_one ▸ Lambda.val_mem_conn 1
    rw [← Diagram.cls_fin (R := ℚ), Lambda.act_cls u D hD 0, hΦ _ (Lambda.val_mem_conn u), hu,
      map_smul, ← hΦ _ htri, Diagram.insertAt_tripod, Pi.smul_apply]
  · simp only [not_forall, not_not] at hloop
    obtain ⟨i, j, hij⟩ := hloop
    have h0 : Space.of ℚ (k + 1) D = 0 := by
      rw [← Diagram.cls_fin (R := ℚ)]
      exact Diagram.cls_eq_zero_of_loop D hij
    rw [h0, map_zero, map_zero, smul_zero]

/-- The tensor of the tripod of a metrized Lie superalgebra over a field whose bracket is not
zero is not zero, in every homogeneous basis. -/
theorem diagramTensor_tripod_ne_zero_of_isMetrized (h : g.IsMetrized B)
    (hbr : ∃ x y : L, g.bracket x y ≠ 0) (b : g.HomogeneousBasis ι) :
    g.diagramTensor ℚ B b 3 (Space.of ℚ 1 tripod) ≠ 0 := by
  obtain ⟨i, j, k, hijk⟩ := h.exists_structure_ne_zero hbr b.basis
  rw [diagramTensor_of_isMetrized ℚ h]
  exact tensorCoeff_tripod_ne_zero h b (h.isUnit_det_toMatrix b.basis) hijk

/-- The character is read off from the tensor with three factors, for every metrized
Lie superalgebra over a field whose bracket is not zero: if the tensor of an element `u` of `Λ`
is `c` times the tensor of the tripod, in the coordinates of one homogeneous basis, then the
value of the character at `u` is `c`. -/
theorem vogelCharacter_eq_of_tripod (h : g.IsMetrized B) (hbr : ∃ x y : L, g.bracket x y ≠ 0)
    (b : g.HomogeneousBasis ι) {u : Lambda} {c : K}
    (hu : g.diagramTensor ℚ B b 3 (Lambda.val u) =
      c • g.diagramTensor ℚ B b 3 (Diagram.tripod.cls ℚ)) :
    g.vogelCharacter B u = c :=
  vogelCharacter_eq_of_forall (b := b) (diagramTensor_act_eq_smul_of_tripod h b hu)
    tripod_connected Nat.zero_lt_one (diagramTensor_tripod_ne_zero_of_isMetrized h hbr b)

/-- The tensor is even: for every metrized Lie superalgebra over a field, the tensor of
an element of the space of diagrams has no coefficient at basis vectors of a homogeneous basis
whose degrees do not add up to zero. -/
theorem diagramTensor_eq_zero_of_odd (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) {m : ℕ}
    (x : Space ℚ (Fin m)) (a : Fin m → ι) (ha : ∑ l, b.degree (a l) ≠ 0) :
    g.diagramTensor ℚ B b m x a = 0 := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [diagramTensor_of_isMetrized ℚ h]
    exact tensorCoeff_eq_zero_of_odd h b (h.isUnit_det_toMatrix b.basis) D a ha
  | hadd x y hx hy => rw [map_add, Pi.add_apply, hx, hy, add_zero]
  | hsmul c x hx => rw [map_smul, Pi.smul_apply, hx, Algebra.smul_def, mul_zero]

/-- The symmetric group acts on the tensors as on the tensor powers of a super vector
space: for every metrized Lie superalgebra over a field, exchanging two neighbouring legs of an
element of the space of diagrams exchanges the two factors of its tensor, with the sign `-1`
when the two basis vectors are odd. -/
theorem diagramTensor_relabelLegs_swap (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) {m : ℕ}
    {i j : Fin m} (hij : (j : ℕ) = i + 1) (x : Space ℚ (Fin m)) (a : Fin m → ι) :
    g.diagramTensor ℚ B b m (Space.relabelLegs ℚ (Equiv.swap i j) x) a =
      (if b.degree (a i) = 1 ∧ b.degree (a j) = 1 then -1 else 1) *
        g.diagramTensor ℚ B b m x (a ∘ Equiv.swap i j) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [Space.relabelLegs_of, diagramTensor_of_isMetrized ℚ h, diagramTensor_of_isMetrized ℚ h]
    exact tensorCoeff_relabelLegs_swap h b (h.isUnit_det_toMatrix b.basis) D hij a
  | hadd x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, mul_add]
  | hsmul c x hx =>
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hx, mul_smul_comm]

end Gluing

section Simple

variable {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K] {L : Type*} [AddCommGroup L]
  [Module K L] [FiniteDimensional K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

omit [FiniteDimensional K L] in
/-- For a simple metrized Lie superalgebra of finite dimension over an algebraically closed
field, the tensor of every element of `Λ` is a multiple of the tensor of the tripod, in the
coordinates of every homogeneous basis. The tensor of the element is even and antisymmetric in
the graded sense, and it can be moved across the bracket, because the element may be inserted at
either vertex of the tree with four legs; such tensors are the multiples of one tensor by Schur's
lemma. -/
theorem exists_diagramTensor_val_eq_smul_tripod_of_isSimple (h : g.IsMetrized B)
    (hs : g.IsSimple) (b : g.HomogeneousBasis ι) (u : Lambda) :
    ∃ c : K, g.diagramTensor ℚ B b 3 (Lambda.val u) =
      c • g.diagramTensor ℚ B b 3 (Diagram.tripod.cls ℚ) := by
  obtain ⟨S₀, hS⟩ := exists_forall_eq_smul_of_isSimple h hs b
  have hG := h.isUnit_det_toMatrix b.basis
  have hzero : ∀ (x : Space ℚ (Fin 3)), x ∈ connSubmodule ℚ (Fin 3) → ∀ a : Fin 4 → ι,
      g.diagramTensor ℚ B b 4 (treeGraph.insertAt ℚ 0 x) a =
        ksgn K (b.degree (a 2)) (b.degree (a 3)) *
          ∑ e, g.diagramTensor ℚ B b 3 x ![a 0, a 1, e] *
            -B (g.bracket (b.basis e) (dualVec B b.basis (a 2))) (dualVec B b.basis (a 3)) := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∀ a : Fin 4 → ι,
      g.diagramTensor ℚ B b 4 (treeGraph.insertAt ℚ 0 x) a =
        ksgn K (b.degree (a 2)) (b.degree (a 3)) *
          ∑ e, g.diagramTensor ℚ B b 3 x ![a 0, a 1, e] *
            -B (g.bracket (b.basis e) (dualVec B b.basis (a 2))) (dualVec B b.basis (a 3)))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨nE, E, hE, rfl⟩ a
      have := Lambda.nonempty_of_connected_three hE
      rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices _ 0 hE.legsOnVertices,
        Diagram.cls_eq_of _ (insertEquiv nE 1), diagramTensor_of_isMetrized ℚ h,
        diagramTensor_of_isMetrized ℚ h,
        tensorCoeff_replaceVertex_treeGraph h b hG E hE.legsOnVertices a]
    · intro a
      simp
    · intro x y _ _ hx hy a
      simp only [map_add, Pi.add_apply, hx a, hy a, add_mul, Finset.sum_add_distrib, mul_add]
    · intro r x _ hx a
      simp only [map_smul, Pi.smul_apply, hx a, Algebra.smul_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
  have hone : ∀ (x : Space ℚ (Fin 3)), x ∈ connSubmodule ℚ (Fin 3) → ∀ a : Fin 4 → ι,
      g.diagramTensor ℚ B b 4 (treeGraph.insertAt ℚ 1 x) a =
        -ksgn K (b.degree (a 0) + 1) (b.degree (a 1) + 1) *
          ∑ e, g.diagramTensor ℚ B b 3 x ![e, a 2, a 3] *
            -B (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1))) (b.basis e) := by
    intro x hx
    have e1 : treeGraph.insertAt ℚ 1 =
        (treeGraph.relabel (Equiv.swap 0 1)).insertAt ℚ 0 :=
      (Diagram.insertAt_relabel (R := ℚ) treeGraph (Equiv.swap 0 1) 1).symm
    rw [e1]
    refine Submodule.span_induction (p := fun x _ => ∀ a : Fin 4 → ι,
      g.diagramTensor ℚ B b 4 ((treeGraph.relabel (Equiv.swap 0 1)).insertAt ℚ 0 x) a =
        -ksgn K (b.degree (a 0) + 1) (b.degree (a 1) + 1) *
          ∑ e, g.diagramTensor ℚ B b 3 x ![e, a 2, a 3] *
            -B (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1))) (b.basis e))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨nE, E, hE, rfl⟩ a
      have := Lambda.nonempty_of_connected_three hE
      rw [Diagram.insertAt_of, Diagram.insertCls_of_legsOnVertices _ 0 hE.legsOnVertices,
        Diagram.cls_eq_of _ (insertEquiv nE 1), diagramTensor_of_isMetrized ℚ h,
        diagramTensor_of_isMetrized ℚ h,
        tensorCoeff_replaceVertex_treeGraph_swap h b hG E hE.legsOnVertices a]
    · intro a
      simp
    · intro x y _ _ hx hy a
      simp only [map_add, Pi.add_apply, hx a, hy a, add_mul, Finset.sum_add_distrib, mul_add]
    · intro r x _ hx a
      simp only [map_smul, Pi.smul_apply, hx a, Algebra.smul_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
  have key : ∀ v : Lambda, ∃ c : K, g.diagramTensor ℚ B b 3 (Lambda.val v) = c • S₀ := by
    intro v
    refine hS _ (fun a ha => diagramTensor_eq_zero_of_odd h b _ a ha) ?_ ?_ ?_
    · intro a
      have h1 := diagramTensor_relabelLegs_swap h b (i := (0 : Fin 3)) (j := 1) rfl
        (Lambda.val v) a
      rw [Lambda.relabelLegs_val, Equiv.Perm.sign_swap (by decide), Units.smul_def, map_zsmul,
        Pi.smul_apply] at h1
      have hk := ksgn_mul_self (R := K) (b.degree (a 0)) (b.degree (a 1))
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
      unfold ksgn at hk ⊢
      linear_combination
        (-(if b.degree (a 0) = 1 ∧ b.degree (a 1) = 1 then (-1 : K) else 1)) * h1 -
          g.diagramTensor ℚ B b 3 (Lambda.val v) (a ∘ Equiv.swap 0 1) * hk
    · intro a
      have h1 := diagramTensor_relabelLegs_swap h b (i := (1 : Fin 3)) (j := 2) rfl
        (Lambda.val v) a
      rw [Lambda.relabelLegs_val, Equiv.Perm.sign_swap (by decide), Units.smul_def, map_zsmul,
        Pi.smul_apply] at h1
      have hk := ksgn_mul_self (R := K) (b.degree (a 1)) (b.degree (a 2))
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
      unfold ksgn at hk ⊢
      linear_combination
        (-(if b.degree (a 1) = 1 ∧ b.degree (a 2) = 1 then (-1 : K) else 1)) * h1 -
          g.diagramTensor ℚ B b 3 (Lambda.val v) (a ∘ Equiv.swap 1 2) * hk
    · intro a
      rw [← hzero _ (Lambda.val_mem_conn v) a, ← hone _ (Lambda.val_mem_conn v) a,
        ← Lambda.act_cls v treeGraph treeGraph_connected 0,
        ← Lambda.act_cls v treeGraph treeGraph_connected 1]
  obtain ⟨c, hc⟩ := key u
  obtain ⟨c₀, hc₀⟩ := key 1
  rw [Lambda.val_one] at hc₀
  have hne : c₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul, Diagram.cls_fin] at hc₀
    exact diagramTensor_tripod_ne_zero_of_isMetrized h hs.1 b hc₀
  refine ⟨c / c₀, ?_⟩
  rw [hc, hc₀, smul_smul, div_mul_cancel₀ c hne]

omit [FiniteDimensional K L] in
/-- For a simple metrized Lie superalgebra of finite dimension over an algebraically closed
field, every element of `Λ` multiplies the tensors of all connected diagrams with a trivalent
vertex by a scalar, in the coordinates of every homogeneous basis: the tensor of the element is a
multiple of the tensor of the tripod, and inserting the element at a vertex contracts its tensor
with the rest. -/
theorem exists_diagramTensor_act_eq_smul_of_isSimple (h : g.IsMetrized B) (hs : g.IsSimple)
    (b : g.HomogeneousBasis ι) (u : Lambda) :
    ∃ c : K, ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  obtain ⟨c, hc⟩ := exists_diagramTensor_val_eq_smul_tripod_of_isSimple h hs b u
  exact ⟨c, diagramTensor_act_eq_smul_of_tripod h b hc⟩

omit [FiniteDimensional K L] in
/-- The character is defined on all of `Λ` for the simple Lie superalgebras: for a
simple metrized Lie superalgebra of finite dimension over an algebraically closed field, the
vertex action of every element `u` of `Λ` multiplies the tensors of all connected diagrams with
a trivalent vertex, in the coordinates of every homogeneous basis, by the value of the character
at `u`. The default value does not occur. -/
theorem diagramTensor_act_eq_vogelCharacter_smul_of_isSimple (h : g.IsMetrized B)
    (hs : g.IsSimple) (b : g.HomogeneousBasis ι) (u : Lambda) (m n : ℕ)
    (D : Diagram (Fin n) (Fin m)) (hD : D.Connected) (hn : 0 < n) :
    g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
      g.vogelCharacter B u • g.diagramTensor ℚ B b m (Space.of ℚ n D) := by
  obtain ⟨c, hc⟩ := exists_diagramTensor_act_eq_smul_of_isSimple h hs b u
  rw [vogelCharacter_eq_of_forall (b := b) hc tripod_connected Nat.zero_lt_one
    (diagramTensor_tripod_ne_zero_of_isMetrized h hs.1 b)]
  exact hc m n D hD hn

/-- For a simple metrized Lie superalgebra of finite dimension over an algebraically
closed field, the character is a homomorphism of rings from `Λ` to the field: it is additive,
multiplicative and sends the unit to `1`. -/
theorem exists_ringHom_vogelCharacter_of_isSimple (h : g.IsMetrized B) (hs : g.IsSimple) :
    ∃ χ : Lambda →+* K, ∀ u, χ u = g.vogelCharacter B u := by
  obtain ⟨d, ⟨w⟩⟩ := nonempty_homogeneousBasis g
  have hne := diagramTensor_tripod_ne_zero_of_isMetrized h hs.1 w
  have hc := diagramTensor_act_eq_vogelCharacter_smul_of_isSimple h hs w
  refine ⟨{ toFun := fun u => g.vogelCharacter B u
            map_one' := vogelCharacter_one (b := w) tripod_connected Nat.zero_lt_one hne
            map_mul' := fun u u' => vogelCharacter_mul (b := w) (hc u) (hc u') tripod_connected
              Nat.zero_lt_one hne
            map_zero' := vogelCharacter_eq_of_forall (b := w) (fun m n D _ _ => by
              rw [map_zero, LinearMap.zero_apply, map_zero, zero_smul]) tripod_connected
              Nat.zero_lt_one hne
            map_add' := fun u u' => by
              have h1 := vogelCharacter_smul_add (b := w) 1 (hc u) (hc u') tripod_connected
                Nat.zero_lt_one hne
              rwa [one_smul, map_one, one_mul] at h1 }, fun _ => rfl⟩

/-- For a simple metrized Lie superalgebra of finite dimension over an algebraically
closed field, the character multiplies the weight systems: the weight system of every
representation takes on `u · t₁` the value of the character at `u` times its value on the
Mercedes-Benz diagram `t₁`. -/
theorem weightSystem_mercedesAct_of_isSimple {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ε : κ → ZMod 2} {ρ : L →ₗ[K] Matrix κ κ K} (h : g.IsMetrized B) (hs : g.IsSimple)
    (hρ : g.IsRepresentation ε ρ) (u : Lambda) :
    g.weightSystem ℚ B ε ρ (mercedesAct u) =
      g.vogelCharacter B u * g.weightSystem ℚ B ε ρ (mercedesAct 1) := by
  obtain ⟨d, ⟨w⟩⟩ := nonempty_homogeneousBasis g
  exact weightSystem_mercedesAct_of_forall h w hρ
    (diagramTensor_act_eq_vogelCharacter_smul_of_isSimple h hs w u)

/-- The character at the triangle for the simple Lie algebras. For a simple metrized Lie
superalgebra with zero odd part, of finite dimension over an algebraically closed field, whose
Killing form `Tr(ad x ∘ ad y)` is `c` times the form, the character sends the class of the
triangle, the element `t` of `Λ`, to `c / 2`: to `1 / 2` when the form is the Killing form. -/
theorem vogelCharacter_triangle_of_isSimple (h : g.IsMetrized B) (hs : g.IsSimple)
    (hodd : g.part 1 = ⊥) {c : K}
    (hc : ∀ x y : L, LinearMap.trace K L (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (u : Lambda) (hu : Lambda.val u = triangle.cls ℚ) :
    g.vogelCharacter B u = c / 2 := by
  obtain ⟨d, w, hp, hB⟩ := h.exists_orthonormal_homogeneousBasis hodd
  exact vogelCharacter_triangle_of_orthonormal h w hp hB hs.1 hc u hu

end Simple

end LieSuperalgebraB
