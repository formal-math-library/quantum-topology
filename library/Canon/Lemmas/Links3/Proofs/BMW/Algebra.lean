import Canon.BMW.Braid
import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.BMW.MinusForm
import Canon.Lemmas.Braid.ExponentSum
import Canon.Other.Proofs.DiagramAlgebra.BMWTrace

/-!
# The Birman–Murakami–Wenzl algebras of the proofs

Some proofs use an algebra `Canon.BMWAlgebra p n` presented by crossings `g i`, their inverses and
cup-caps `e i`, with the skein relation `g + g⁻¹ = z (1 + e)`.  If `z` is a unit, it is the official
algebra `BMWAlgebraB` of Birman and Wenzl.  For any `z`, over a ring with a square root `j` of `-1`,
it is the official algebra `BWMAlgebra` of Goodman and Hauschild, whose skein relation is
`g - g⁻¹ = z (e - 1)`.

## Main results

* `Published3.Links.exists_equiv_bmwAlgebraB`: the isomorphism with `BMWAlgebraB`; it matches the
  crossings, the cup-caps and the images of the braids.
* `Published3.Links.exists_equiv_bwmAlgebra`: the isomorphism with `BWMAlgebra`.
-/

noncomputable section

open Canon (BMWParameters)

namespace Published3.Links

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The relations of the algebra of the proofs, for units `G i` and elements `E i` of an algebra. -/
structure PlusRelations (p : BMWParameters R) {A : Type*} [Ring A] [Algebra R A]
    (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A) : Prop where
  e_mul_e : ∀ i, E i * E i = p.δ • E i
  braid : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j → (G i : A) * G j * G i = G j * G i * G j
  g_comm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → (G i : A) * G j = G j * G i
  g_e_comm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → (G i : A) * E j = E j * G i
  e_comm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → E i * E j = E j * E i
  e_e_e : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → E i * E j * E i = E i
  g_g_e : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → (G i : A) * G j * E i = E j * E i
  e_g_g : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → E i * (G j : A) * G i = E i * E j
  skein : ∀ i, (G i : A) + ((G i)⁻¹ : Aˣ) = p.z • (1 + E i)
  g_mul_e : ∀ i, (G i : A) * E i = ((p.a⁻¹ : Rˣ) : R) • E i
  e_mul_g : ∀ i, E i * (G i : A) = ((p.a⁻¹ : Rˣ) : R) • E i
  e_g_e : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
    E i * (G j : A) * E i = (p.a : R) • E i

/-- The generators satisfy the relations. -/
theorem plusRelations (p : BMWParameters R) :
    PlusRelations p (Canon.BMWAlgebra.g p (n := n)) (Canon.BMWAlgebra.e p) where
  e_mul_e i := Canon.BMWAlgebra.e_mul_self i
  braid i j h := by simpa using congrArg Units.val (Canon.BMWAlgebra.braid (p := p) i j h)
  g_comm i j h := by simpa using congrArg Units.val (Canon.BMWAlgebra.g_comm (p := p) i j h)
  g_e_comm i j h := by
    simpa [Canon.BMWAlgebra.g, Canon.BMWAlgebra.e, Canon.BMWAlgebra.of] using
      Canon.BMWAlgebra.mk_rel (.g_e_comm (p := p) i j h)
  e_comm i j h := by
    simpa [Canon.BMWAlgebra.e, Canon.BMWAlgebra.of] using
      Canon.BMWAlgebra.mk_rel (.e_comm (p := p) i j h)
  e_e_e i j h := by
    simpa [Canon.BMWAlgebra.e, Canon.BMWAlgebra.of] using
      Canon.BMWAlgebra.mk_rel (.e_mul_e_mul_e (p := p) i j h)
  g_g_e i j h := by
    simpa [Canon.BMWAlgebra.g, Canon.BMWAlgebra.e, Canon.BMWAlgebra.of] using
      Canon.BMWAlgebra.mk_rel (.g_mul_g_mul_e (p := p) i j h)
  e_g_g i j h := by
    simpa [Canon.BMWAlgebra.g, Canon.BMWAlgebra.e, Canon.BMWAlgebra.of] using
      Canon.BMWAlgebra.mk_rel (.e_mul_g_mul_g (p := p) i j h)
  skein i := Canon.BMWAlgebra.g_add_inv i
  g_mul_e i := Canon.BMWAlgebra.g_mul_e i
  e_mul_g i := Canon.BMWAlgebra.e_mul_g i
  e_g_e i j h := by
    simpa [Canon.BMWAlgebra.g, Canon.BMWAlgebra.e, Canon.BMWAlgebra.of] using
      Canon.BMWAlgebra.mk_rel (.e_mul_g_mul_e (p := p) i j h)

variable {A : Type*} [Ring A] [Algebra R A]

/-- Units and elements with the relations are the images of the generators under a homomorphism. -/
theorem PlusRelations.exists_algHom {p : BMWParameters R} {G : Fin (n - 1) → Aˣ}
    {E : Fin (n - 1) → A} (h : PlusRelations p G E) : ∃ φ : Canon.BMWAlgebra p n →ₐ[R] A,
      (∀ i, φ (Canon.BMWAlgebra.g p i) = G i) ∧ ∀ i, φ (Canon.BMWAlgebra.e p i) = E i := by
  let f : Canon.BMWGenerator n → A := fun
    | .g i => G i
    | .gInv i => ((G i)⁻¹ : Aˣ)
    | .e i => E i
  refine ⟨Canon.BMWAlgebra.lift f fun x y hxy => ?_,
    fun i => Canon.BMWAlgebra.lift_of f _ (.g i), fun i => Canon.BMWAlgebra.lift_of f _ (.e i)⟩
  induction hxy with
  | g_mul_inv i => simp [f]
  | inv_mul_g i => simp [f]
  | e_mul_self i => simpa [f] using h.e_mul_e i
  | braid i j hij => simpa [f] using h.braid i j hij
  | g_comm i j hij => simpa [f] using h.g_comm i j hij
  | g_e_comm i j hij => simpa [f] using h.g_e_comm i j hij
  | e_comm i j hij => simpa [f] using h.e_comm i j hij
  | e_mul_e_mul_e i j hij => simpa [f] using h.e_e_e i j hij
  | g_mul_g_mul_e i j hij => simpa [f] using h.g_g_e i j hij
  | e_mul_g_mul_g i j hij => simpa [f] using h.e_g_g i j hij
  | skein i => simpa [f] using h.skein i
  | g_mul_e i => simpa [f] using h.g_mul_e i
  | e_mul_g i => simpa [f] using h.e_mul_g i
  | e_mul_g_mul_e i j hij => simpa [f] using h.e_g_e i j hij

/-- Homomorphisms that agree on the crossings and the cup-caps are equal. -/
theorem algHom_ext {p : BMWParameters R} {f f' : Canon.BMWAlgebra p n →ₐ[R] A}
    (hg : ∀ i : Fin (n - 1), f (Canon.BMWAlgebra.g p i) = f' (Canon.BMWAlgebra.g p i))
    (he : ∀ i : Fin (n - 1), f (Canon.BMWAlgebra.e p i) = f' (Canon.BMWAlgebra.e p i)) :
    f = f' := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun l => ?_))
  rcases l with i | i | i
  · exact hg i
  · have hu : Units.map (f : Canon.BMWAlgebra p n →* A) (Canon.BMWAlgebra.g p i) =
        Units.map (f' : Canon.BMWAlgebra p n →* A) (Canon.BMWAlgebra.g p i) := Units.ext (hg i)
    exact congrArg (fun u : Aˣ => ((u⁻¹ : Aˣ) : A)) hu
  · exact he i

/-- **The algebra of Birman, Murakami and Wenzl.** If the skein parameter is a unit, the algebra of
the proofs is the official one: there is an isomorphism that matches the crossings, the cup-caps and
the images of the braids. -/
theorem exists_equiv_bmwAlgebraB (p : BMWParameters R) (z : Rˣ) (hz : (z : R) = p.z) (n : ℕ) :
    ∃ φ : Canon.BMWAlgebra p n ≃ₐ[R] BMWAlgebraB R p.a z n,
      (∀ i : Fin (n - 1), φ (Canon.BMWAlgebra.g p i) = BMWAlgebraB.g p.a z i) ∧
      (∀ i : Fin (n - 1), φ (Canon.BMWAlgebra.e p i) = BMWAlgebraB.e p.a z i) ∧
      ∀ β : Braid.BraidGroup n,
        φ (Canon.BMWAlgebra.braidHom p n (Bridge.Braid.groupEquiv n β)) =
          BMWAlgebraB.ofBraid p.a z n β := by
  have hδ : BMWAlgebraB.delta p.a z = p.δ := by
    rw [BMWAlgebraB.delta, p.a_add_inv, ← hz, mul_right_comm, Units.mul_inv, one_mul,
      add_sub_cancel_right]
  have h : PlusRelations p (BMWAlgebraB.g p.a z (n := n)) (BMWAlgebraB.e p.a z) :=
    { e_mul_e := fun i => hδ ▸ BMWAlgebraB.e_mul_e p.a z i
      braid := fun i j hij => BMWAlgebraB.g_braid p.a z i j hij.symm
      g_comm := fun i j hij => hij.elim (BMWAlgebraB.g_comm p.a z i j)
        fun h => (BMWAlgebraB.g_comm p.a z j i h).symm
      g_e_comm := fun i j hij => hij.elim (BMWAlgebraB.g_e_comm p.a z i j)
        fun h => (BMWAlgebraB.e_g_comm p.a z j i h).symm
      e_comm := fun i j hij => hij.elim (BMWAlgebraB.e_comm p.a z i j)
        fun h => (BMWAlgebraB.e_comm p.a z j i h).symm
      e_e_e := fun i j hij => BMWAlgebraB.e_e_e p.a z i j (by omega)
      g_g_e := fun i j hij => BMWAlgebraB.g_g_e p.a z i j (by omega)
      e_g_g := fun i j hij => BMWAlgebraB.e_g_g p.a z i j (by omega)
      skein := fun i => hz ▸ BMWAlgebraB.skein p.a z i
      g_mul_e := BMWAlgebraB.g_mul_e p.a z
      e_mul_g := BMWAlgebraB.e_mul_g p.a z
      e_g_e := fun i j hij => BMWAlgebraB.e_g_e p.a z i j (by omega) }
  obtain ⟨φ, hg, he⟩ := h.exists_algHom
  have hp := plusRelations p (n := n)
  let ψ : BMWAlgebraB R p.a z n →ₐ[R] Canon.BMWAlgebra p n :=
    BMWAlgebraB.lift p.a z (Canon.BMWAlgebra.g p) (Canon.BMWAlgebra.e p)
      (fun i => hz ▸ hp.skein i) (fun i j hij => hp.braid i j hij.symm)
      (fun i j hij => hp.g_comm i j (.inl hij)) (fun i j hij => hp.e_e_e i j (by omega))
      (fun i j hij => hp.g_g_e i j (by omega)) (fun i j hij => hp.e_g_g i j (by omega))
      hp.g_mul_e hp.e_mul_g fun i j hij => hp.e_g_e i j (by omega)
  have hψg : ∀ i : Fin (n - 1), ψ (BMWAlgebraB.g p.a z i) = Canon.BMWAlgebra.g p i := fun i =>
    BMWAlgebraB.lift_g ..
  have hψe : ∀ i : Fin (n - 1), ψ (BMWAlgebraB.e p.a z i) = Canon.BMWAlgebra.e p i := fun i =>
    BMWAlgebraB.lift_e ..
  refine ⟨AlgEquiv.ofAlgHom φ ψ
    (BMWAlgebraB.algHom_ext p.a z (fun i => by simp [hψg, hg]) fun i => by simp [hψe, he])
    (algHom_ext (fun i => by simp [hψg, hg]) fun i => by simp [hψe, he]), hg, he, fun β => ?_⟩
  have hβ : (Units.map (φ : Canon.BMWAlgebra p n →* _)).comp ((Canon.BMWAlgebra.braidHom p n).comp
      (Bridge.Braid.groupEquiv n).toMonoidHom) = BMWAlgebraB.ofBraid p.a z n :=
    Braid.BraidGroup.hom_ext fun i => Units.ext (by simp [BMWAlgebraB.ofBraid, hg])
  exact congrArg Units.val (DFunLike.congr_fun hβ β)

section SquareRoot

variable {p : BMWParameters R} {j : Rˣ} (hj : (j : R) * j = -1) {G : Fin (n - 1) → Aˣ}
  {E : Fin (n - 1) → A}

include hj

/-- The inverse of a square root of `-1` is its negative. -/
theorem val_inv_of_mul_self : ((j⁻¹ : Rˣ) : R) = -j :=
  Units.inv_eq_of_mul_eq_one_right (by rw [mul_neg, hj, neg_neg])

/-- Units and elements with the relations for one sign, multiplied by `j⁻¹` and by `-1`, satisfy the
relations for the other sign. -/
theorem plusRelations_of_relations
    (hr : BWMAlgebra.Relations (j⁻¹ * p.a) (-p.δ) ((j⁻¹ : Rˣ) * p.z) G E) :
    PlusRelations p (fun i => j⁻¹ • G i) (fun i => -E i) := by
  have hinv := val_inv_of_mul_self hj
  have hd : ∀ i k : Fin (n - 1), (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i → 2 ≤ Nat.dist i k :=
    fun i k h => by unfold Nat.dist; omega
  have hd' : ∀ i k : Fin (n - 1), (i : ℕ) + 1 = k ∨ (k : ℕ) + 1 = i → Nat.dist i k = 1 :=
    fun i k h => by unfold Nat.dist; omega
  have hG : ∀ i, ((j⁻¹ • G i : Aˣ) : A) = -(j : R) • (G i : A) := fun i => by
    rw [Units.val_smul, Units.smul_def, hinv]
  have hG' : ∀ i, (((j⁻¹ • G i)⁻¹ : Aˣ) : A) = (j : R) • (((G i)⁻¹ : Aˣ) : A) := fun i => by
    rw [Units.smul_inv, inv_inv, Units.val_smul, Units.smul_def]
  refine ⟨fun i => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_,
    fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i k h => ?_⟩
  · rw [neg_mul_neg, hr.e_mul_e]
    module
  · simp only [hG, smul_mul_assoc, mul_smul_comm, hr.braid i k h]
  · simp only [hG, smul_mul_assoc, mul_smul_comm, hr.g_comm_of_dist i k (hd i k h)]
  · simp only [hG, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, smul_neg,
      hr.g_e_comm i k (hd i k h)]
  · rw [neg_mul_neg, neg_mul_neg, hr.e_comm_of_dist i k (hd i k h)]
  · rw [neg_mul_neg, mul_neg, hr.e_e_e i k (hd' i k h)]
  · rw [hG, hG, smul_mul_smul_comm, neg_mul_neg, hj, neg_smul, one_smul, neg_mul_neg,
      hr.g_g_e i k (hd' i k h), neg_mul_neg]
  · rw [hG, hG, mul_assoc, smul_mul_smul_comm, neg_mul_neg, hj, neg_smul, one_smul, neg_mul_neg,
      ← mul_assoc, hr.e_g_g i k (hd' i k h), neg_mul_neg]
  · rw [hG, hG', show -(j : R) • (G i : A) + (j : R) • (((G i)⁻¹ : Aˣ) : A) =
      -(j : R) • ((G i : A) - ((G i)⁻¹ : Aˣ)) by module, hr.skein, hinv]
    match_scalars
    exacts [by linear_combination p.z * hj, by linear_combination -p.z * hj]
  · rw [hG, smul_mul_assoc, mul_neg, hr.g_mul_e, mul_inv_rev, inv_inv, Units.val_mul]
    match_scalars
    linear_combination ((p.a⁻¹ : Rˣ) : R) * hj
  · rw [hG, mul_smul_comm, neg_mul, hr.e_mul_g, mul_inv_rev, inv_inv, Units.val_mul]
    match_scalars
    linear_combination ((p.a⁻¹ : Rˣ) : R) * hj
  · rw [hG, mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul_neg, hr.e_g_e i k (hd' i k h),
      Units.val_mul, hinv]
    match_scalars
    linear_combination (p.a : R) * hj

/-- Units and elements with the relations of the proofs, multiplied by `j` and by `-1`, satisfy the
relations of Goodman and Hauschild. -/
theorem relations_of_plusRelations (hr : PlusRelations p G E) :
    BWMAlgebra.Relations (j⁻¹ * p.a) (-p.δ) ((j⁻¹ : Rˣ) * p.z) (fun i => j • G i)
      (fun i => -E i) := by
  have hinv := val_inv_of_mul_self hj
  have hd : ∀ i k : Fin (n - 1), Nat.dist i k = 1 → (i : ℕ) + 1 = k ∨ (k : ℕ) + 1 = i :=
    fun i k h => by unfold Nat.dist at h; omega
  have hG : ∀ i, ((j • G i : Aˣ) : A) = (j : R) • (G i : A) := fun i => by
    rw [Units.val_smul, Units.smul_def]
  have hG' : ∀ i, (((j • G i)⁻¹ : Aˣ) : A) = -(j : R) • (((G i)⁻¹ : Aˣ) : A) := fun i => by
    rw [Units.smul_inv, Units.val_smul, Units.smul_def, hinv]
  refine ⟨fun i => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_,
    fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i k h => ?_⟩
  · rw [neg_mul_neg, hr.e_mul_e]
    module
  · simp only [hG, smul_mul_assoc, mul_smul_comm, hr.braid i k h]
  · simp only [hG, smul_mul_assoc, mul_smul_comm, hr.g_comm i k (.inl h)]
  · simp only [hG, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, smul_neg,
      hr.g_e_comm i k (by unfold Nat.dist at h; omega)]
  · rw [neg_mul_neg, neg_mul_neg, hr.e_comm i k (.inl h)]
  · rw [neg_mul_neg, mul_neg, hr.e_e_e i k (hd i k h)]
  · rw [hG, hG, smul_mul_smul_comm, hj, neg_smul, one_smul, neg_mul_neg, hr.g_g_e i k (hd i k h),
      neg_mul_neg]
  · rw [hG, hG, mul_assoc, smul_mul_smul_comm, hj, neg_smul, one_smul, neg_mul_neg, ← mul_assoc,
      hr.e_g_g i k (hd i k h), neg_mul_neg]
  · rw [hG, hG', show (j : R) • (G i : A) - -(j : R) • (((G i)⁻¹ : Aˣ) : A) =
      (j : R) • ((G i : A) + ((G i)⁻¹ : Aˣ)) by module, hr.skein, hinv]
    module
  · rw [hG, smul_mul_assoc, mul_neg, hr.g_mul_e, mul_inv_rev, inv_inv, Units.val_mul]
    module
  · rw [hG, mul_smul_comm, neg_mul, hr.e_mul_g, mul_inv_rev, inv_inv, Units.val_mul]
    module
  · rw [hG, mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul_neg, hr.e_g_e i k (hd i k h),
      Units.val_mul, hinv]
    module

end SquareRoot

/-- **The other sign of the skein relation.** Over a ring with a square root `j` of `-1` the algebra
of the proofs is the official algebra with the skein relation `g - g⁻¹ = z (e - 1)`, for the
parameters `j⁻¹ a`, `-δ` and `j⁻¹ z`: there is an isomorphism that sends `g i` to `j⁻¹ g i` and
`e i` to `-e i`.  The images of a braid correspond up to a power of `j`. -/
theorem exists_equiv_bwmAlgebra (p : BMWParameters R) (j : Rˣ) (hj : (j : R) * j = -1) (n : ℕ) :
    ∃ φ : Canon.BMWAlgebra p n ≃ₐ[R] BWMAlgebra R (j⁻¹ * p.a) (-p.δ) ((j⁻¹ : Rˣ) * p.z) n,
      (∀ i : Fin (n - 1), φ (Canon.BMWAlgebra.g p i) = j⁻¹ • (BWMAlgebra.g _ _ _ i).1) ∧
      (∀ i : Fin (n - 1), φ (Canon.BMWAlgebra.e p i) = -BWMAlgebra.e _ _ _ i) ∧
      ∀ β : Braid.BraidGroup n,
        φ (Canon.BMWAlgebra.braidHom p n (Bridge.Braid.groupEquiv n β)) =
          j⁻¹ ^ (Braid.BraidGroup.exponentSum n β).toAdd • (BWMAlgebra.ofBraid _ _ _ n β).1 := by
  have hr := BWMAlgebra.relations (j⁻¹ * p.a) (-p.δ) ((j⁻¹ : Rˣ) * p.z) (n := n)
  obtain ⟨φ, hg, he⟩ := (plusRelations_of_relations hj hr).exists_algHom
  let ψ := BWMAlgebra.lift (relations_of_plusRelations hj (plusRelations p (n := n)))
  refine ⟨AlgEquiv.ofAlgHom φ ψ (BWMAlgebra.algHom_ext (fun i => ?_) fun i => ?_)
    (algHom_ext (fun i => ?_) fun i => ?_), fun i => (hg i).trans ?_, he, fun β => ?_⟩
  · rw [AlgHom.comp_apply, BWMAlgebra.lift_g, Units.val_smul, Units.smul_def, map_smul, hg,
      Units.val_smul, ← Units.smul_def, smul_inv_smul, AlgHom.id_apply]
  · simp [ψ, he]
  · rw [AlgHom.comp_apply, hg, Units.val_smul, Units.smul_def, map_smul, BWMAlgebra.lift_g,
      Units.val_smul, ← Units.smul_def, inv_smul_smul, AlgHom.id_apply]
  · simp [ψ, he]
  · rw [Units.val_smul]
  · let f : Braid.BraidGroup n →* (BWMAlgebra R (j⁻¹ * p.a) (-p.δ) ((j⁻¹ : Rˣ) * p.z) n)ˣ :=
      MonoidHom.mk' (fun β => j⁻¹ ^ (Braid.BraidGroup.exponentSum n β).toAdd •
        BWMAlgebra.ofBraid _ _ _ n β) fun β γ => by
          rw [map_mul (Braid.BraidGroup.exponentSum n), map_mul (BWMAlgebra.ofBraid _ _ _ n),
            toAdd_mul, zpow_add]
          ext
          simp only [Units.val_mul, Units.val_smul, smul_mul_smul_comm]
    have hβ : (Units.map (φ : Canon.BMWAlgebra p n →* _)).comp
        ((Canon.BMWAlgebra.braidHom p n).comp (Bridge.Braid.groupEquiv n).toMonoidHom) = f :=
      Braid.BraidGroup.hom_ext fun i => Units.ext (by simp [f, BWMAlgebra.ofBraid, hg])
    exact (congrArg Units.val (DFunLike.congr_fun hβ β)).trans (Units.val_smul ..)

end Published3.Links
