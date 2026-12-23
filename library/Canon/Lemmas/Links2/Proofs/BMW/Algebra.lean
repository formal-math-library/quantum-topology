import Canon.BMW.Tower
import Canon.Lemmas.BMW.MinusPlus
import Canon.Other.Proofs.DiagramAlgebra.BMWAlgebra

/-!
# The Birman–Murakami–Wenzl algebras of the proofs and the official ones

The proofs present the algebra on `n` strands by a unit `a` and elements `z`, `δ` of the ground
ring with `a + a⁻¹ = z (δ + 1)`, and by the skein relation `g + g⁻¹ = z (1 + e)`. The official
version takes two units `a` and `z`, from which `δ` follows, and lists more relations. Both give the
same algebra whenever `z` is a unit, which is the case of the source. For every other `z` the
algebra of the proofs agrees with the official minus form, which has the skein relation
`g - g⁻¹ = z (e - 1)`, over each ring with a square root of `-1`.

## Main results

* `algebraEquiv`: the algebras agree when `z` is a unit. The generators correspond
  (`algebraEquiv_g`, `algebraEquiv_e`), and so do the maps that add a strand (`algebraEquiv_incl`).
* `minusEquiv`, `minusEquiv_g`, `minusEquiv_e`: the same for the minus form and every `z`.
-/

noncomputable section

namespace Published2.Links.BMW

open Canon

variable {R : Type*} [CommRing R]

/-- The value of a free loop that the proofs carry along is the official one as soon as the
parameter `z` is a unit. -/
theorem delta_eq (p : BMWParameters R) (z : Rˣ) (hz : (z : R) = p.z) :
    BMWAlgebraB.delta p.a z = p.δ := by
  have h := p.a_add_inv
  rw [← hz] at h
  rw [BMWAlgebraB.delta, h, mul_comm (z : R), mul_assoc, Units.mul_inv, mul_one,
    add_sub_cancel_right]

/-! ### The relations in the algebra of the proofs -/

section relations

variable (p : BMWParameters R) {n : ℕ}

/-- Two related elements of the free algebra have the same class in the algebra of the proofs. -/
private theorem relation {x y : FreeAlgebra R (BMWGenerator n)} (h : BMWRel p n x y) :
    RingQuot.mkAlgHom R (BMWRel p n) x = RingQuot.mkAlgHom R (BMWRel p n) y :=
  RingQuot.mkAlgHom_rel R h

/-- In the algebra of the proofs a crossing commutes with a distant cup-cap. -/
theorem g_e_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (BMWAlgebra.g p i : BMWAlgebra p n) * BMWAlgebra.e p j =
      BMWAlgebra.e p j * BMWAlgebra.g p i := by
  simpa [BMWAlgebra.g, BMWAlgebra.e, BMWAlgebra.of] using relation p (BMWRel.g_e_comm i j h)

/-- In the algebra of the proofs distant cup-caps commute. -/
theorem e_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    BMWAlgebra.e p i * BMWAlgebra.e p j = BMWAlgebra.e p j * BMWAlgebra.e p i := by
  simpa [BMWAlgebra.g, BMWAlgebra.e, BMWAlgebra.of] using relation p (BMWRel.e_comm i j h)

/-- The first tangle relation in the algebra of the proofs. -/
theorem e_e_e (i j : Fin (n - 1)) (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    BMWAlgebra.e p i * BMWAlgebra.e p j * BMWAlgebra.e p i = BMWAlgebra.e p i := by
  simpa [BMWAlgebra.g, BMWAlgebra.e, BMWAlgebra.of] using relation p (BMWRel.e_mul_e_mul_e i j (h.imp Eq.symm Eq.symm))

/-- The second tangle relation in the algebra of the proofs. -/
theorem g_g_e (i j : Fin (n - 1)) (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    (BMWAlgebra.g p i : BMWAlgebra p n) * BMWAlgebra.g p j * BMWAlgebra.e p i =
      BMWAlgebra.e p j * BMWAlgebra.e p i := by
  simpa [BMWAlgebra.g, BMWAlgebra.e, BMWAlgebra.of] using relation p (BMWRel.g_mul_g_mul_e i j (h.imp Eq.symm Eq.symm))

/-- The third tangle relation in the algebra of the proofs. -/
theorem e_g_g (i j : Fin (n - 1)) (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    BMWAlgebra.e p i * (BMWAlgebra.g p j : BMWAlgebra p n) * BMWAlgebra.g p i =
      BMWAlgebra.e p i * BMWAlgebra.e p j := by
  simpa [BMWAlgebra.g, BMWAlgebra.e, BMWAlgebra.of] using relation p (BMWRel.e_mul_g_mul_g i j (h.imp Eq.symm Eq.symm))

/-- Untwisting between neighbours in the algebra of the proofs. -/
theorem e_g_e (i j : Fin (n - 1)) (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    BMWAlgebra.e p i * (BMWAlgebra.g p j : BMWAlgebra p n) * BMWAlgebra.e p i =
      (p.a : R) • BMWAlgebra.e p i := by
  simpa [BMWAlgebra.g, BMWAlgebra.e, BMWAlgebra.of] using
    relation p (BMWRel.e_mul_g_mul_e i j (h.imp Eq.symm Eq.symm))

/-- Two algebra maps out of the algebra of the proofs agree if they agree on the crossings and on
the cup-caps. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra R A] {f f' : BMWAlgebra p n →ₐ[R] A}
    (hg : ∀ i : Fin (n - 1), f (BMWAlgebra.g p i : BMWAlgebra p n) =
      f' (BMWAlgebra.g p i : BMWAlgebra p n))
    (he : ∀ i : Fin (n - 1), f (BMWAlgebra.e p i) = f' (BMWAlgebra.e p i)) : f = f' := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun l => ?_))
  cases l with
  | g i => exact hg i
  | gInv i =>
    have hu : Units.map (f : BMWAlgebra p n →* A) (BMWAlgebra.g p i) =
        Units.map (f' : BMWAlgebra p n →* A) (BMWAlgebra.g p i) := Units.ext (hg i)
    exact congrArg (fun u : Aˣ => ((u⁻¹ : Aˣ) : A)) hu
  | e i => exact he i

/-- Adding a strand in the algebra of the proofs keeps the crossings. -/
theorem incl_g (i : Fin (n - 1)) :
    BMWAlgebra.incl p n (BMWAlgebra.g p i : BMWAlgebra p n) =
      (BMWAlgebra.g p (⟨i, by omega⟩ : Fin (n + 1 - 1)) : BMWAlgebra p (n + 1)) :=
  BMWAlgebra.lift_of _ _ _

/-- Adding a strand in the algebra of the proofs keeps the cup-caps. -/
theorem incl_e (i : Fin (n - 1)) :
    BMWAlgebra.incl p n (BMWAlgebra.e p i) =
      BMWAlgebra.e p (⟨i, by omega⟩ : Fin (n + 1 - 1)) :=
  BMWAlgebra.lift_of _ _ _

end relations

/-! ### The plus form -/

section plus

variable (p : BMWParameters R) (z : Rˣ) (hz : (z : R) = p.z) (n : ℕ)

/-- The official image of a symbol that generates the algebra of the proofs. -/
def letterImage : BMWGenerator n → BMWAlgebraB R p.a z n
  | .g i => BMWAlgebraB.g p.a z i
  | .gInv i => ((BMWAlgebraB.g p.a z i)⁻¹ : (BMWAlgebraB R p.a z n)ˣ)
  | .e i => BMWAlgebraB.e p.a z i

/-- The algebra map from the algebra of the proofs to the official one that keeps the names of the
generators. -/
def toOfficial : BMWAlgebra p n →ₐ[R] BMWAlgebraB R p.a z n :=
  BMWAlgebra.lift (letterImage p z n) fun x y h => by
    induction h with
    | g_mul_inv i => simp [letterImage]
    | inv_mul_g i => simp [letterImage]
    | e_mul_self i => simpa [letterImage, delta_eq p z hz] using BMWAlgebraB.e_mul_e p.a z i
    | braid i j h => simpa [letterImage] using BMWAlgebraB.g_braid p.a z i j h.symm
    | g_comm i j h =>
      simpa [letterImage] using h.elim (BMWAlgebraB.g_comm p.a z i j)
        fun h => (BMWAlgebraB.g_comm p.a z j i h).symm
    | g_e_comm i j h =>
      simpa [letterImage] using h.elim (BMWAlgebraB.g_e_comm p.a z i j)
        fun h => (BMWAlgebraB.e_g_comm p.a z j i h).symm
    | e_comm i j h =>
      simpa [letterImage] using h.elim (BMWAlgebraB.e_comm p.a z i j)
        fun h => (BMWAlgebraB.e_comm p.a z j i h).symm
    | e_mul_e_mul_e i j h =>
      simpa [letterImage] using BMWAlgebraB.e_e_e p.a z i j (h.imp Eq.symm Eq.symm)
    | g_mul_g_mul_e i j h =>
      simpa [letterImage] using BMWAlgebraB.g_g_e p.a z i j (h.imp Eq.symm Eq.symm)
    | e_mul_g_mul_g i j h =>
      simpa [letterImage] using BMWAlgebraB.e_g_g p.a z i j (h.imp Eq.symm Eq.symm)
    | skein i => simpa [letterImage, hz] using BMWAlgebraB.skein p.a z i
    | g_mul_e i => simpa [letterImage] using BMWAlgebraB.g_mul_e p.a z i
    | e_mul_g i => simpa [letterImage] using BMWAlgebraB.e_mul_g p.a z i
    | e_mul_g_mul_e i j h =>
      simpa [letterImage] using BMWAlgebraB.e_g_e p.a z i j (h.imp Eq.symm Eq.symm)

theorem toOfficial_g (i : Fin (n - 1)) :
    toOfficial p z hz n (BMWAlgebra.g p i : BMWAlgebra p n) = BMWAlgebraB.g p.a z i :=
  BMWAlgebra.lift_of _ _ _

theorem toOfficial_e (i : Fin (n - 1)) :
    toOfficial p z hz n (BMWAlgebra.e p i) = BMWAlgebraB.e p.a z i :=
  BMWAlgebra.lift_of _ _ _

/-- The algebra map from the official algebra to that of the proofs that keeps the names of the
generators. -/
def ofOfficial : BMWAlgebraB R p.a z n →ₐ[R] BMWAlgebra p n :=
  BMWAlgebraB.lift p.a z (BMWAlgebra.g p) (BMWAlgebra.e p)
    (fun i => by rw [hz]; exact BMWAlgebra.g_add_inv i)
    (fun i j h => by exact_mod_cast congrArg Units.val (BMWAlgebra.braid (p := p) i j h.symm))
    (fun i j h => by exact_mod_cast congrArg Units.val (BMWAlgebra.g_comm (p := p) i j (.inl h)))
    (e_e_e p) (g_g_e p) (e_g_g p) BMWAlgebra.g_mul_e BMWAlgebra.e_mul_g (e_g_e p)

theorem ofOfficial_g (i : Fin (n - 1)) :
    ofOfficial p z hz n (BMWAlgebraB.g p.a z i : BMWAlgebraB R p.a z n) = BMWAlgebra.g p i :=
  BMWAlgebraB.lift_g ..

theorem ofOfficial_e (i : Fin (n - 1)) :
    ofOfficial p z hz n (BMWAlgebraB.e p.a z i) = BMWAlgebra.e p i :=
  BMWAlgebraB.lift_e ..

/-- The Birman–Murakami–Wenzl algebra of the proofs is the official one, for every number of
strands and all parameters for which `z` is a unit. -/
def algebraEquiv : BMWAlgebra p n ≃ₐ[R] BMWAlgebraB R p.a z n :=
  AlgEquiv.ofAlgHom (toOfficial p z hz n) (ofOfficial p z hz n)
    (BMWAlgebraB.algHom_ext p.a z
      (fun i => by rw [AlgHom.comp_apply, ofOfficial_g, toOfficial_g, AlgHom.id_apply])
      fun i => by rw [AlgHom.comp_apply, ofOfficial_e, toOfficial_e, AlgHom.id_apply])
    (algHom_ext p
      (fun i => by rw [AlgHom.comp_apply, toOfficial_g, ofOfficial_g, AlgHom.id_apply])
      fun i => by rw [AlgHom.comp_apply, toOfficial_e, ofOfficial_e, AlgHom.id_apply])

/-- The crossings of the two algebras correspond, as units. -/
theorem algebraEquiv_g (i : Fin (n - 1)) :
    Units.map (algebraEquiv p z hz n : BMWAlgebra p n →* BMWAlgebraB R p.a z n)
      (BMWAlgebra.g p i) = BMWAlgebraB.g p.a z i :=
  Units.ext (toOfficial_g p z hz n i)

/-- The cup-caps of the two algebras correspond. -/
theorem algebraEquiv_e (i : Fin (n - 1)) :
    algebraEquiv p z hz n (BMWAlgebra.e p i) = BMWAlgebraB.e p.a z i :=
  toOfficial_e p z hz n i

/-- Adding a strand on the right in the algebra of the proofs is the official map to the next
algebra of the tower. -/
theorem algebraEquiv_incl (x : BMWAlgebra p n) :
    algebraEquiv p z hz (n + 1) (BMWAlgebra.incl p n x) =
      BMWAlgebraB.incl p.a z n.le_succ (algebraEquiv p z hz n x) := by
  have h : (toOfficial p z hz (n + 1)).comp (BMWAlgebra.incl p n) =
      (BMWAlgebraB.incl p.a z n.le_succ).comp (toOfficial p z hz n) := by
    refine algHom_ext p (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_g, toOfficial_g, toOfficial_g,
        BMWAlgebraB.incl, BMWAlgebraB.lift_g]
      rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_e, toOfficial_e, toOfficial_e,
        BMWAlgebraB.incl, BMWAlgebraB.lift_e]
      rfl
  exact DFunLike.congr_fun h x

end plus

/-! ### The minus form -/

section minus

variable (p : BMWParameters R) (j : Rˣ) (n : ℕ)

/-- In every algebra to which the algebra of the proofs maps, the multiples by `j` of the images of
the crossings and the negatives of the images of the cup-caps satisfy the relations of the minus
form, for a unit `j` of square `-1`. -/
theorem minusRelations (hj : (j : R) * j = -1) {A : Type*} [Ring A] [Algebra R A]
    (f : BMWAlgebra p n →ₐ[R] A) :
    BWMAlgebra.Relations (j⁻¹ * p.a) (-p.δ) (((j⁻¹ : Rˣ) : R) * p.z)
      (fun i : Fin (n - 1) => j • Units.map (f : BMWAlgebra p n →* A) (BMWAlgebra.g p i))
      fun i => -f (BMWAlgebra.e p i) := by
  have hinv := BWMAlgebra.val_inv_of_mul_self j hj
  have hG : ∀ i : Fin (n - 1),
      ((j • Units.map (f : BMWAlgebra p n →* A) (BMWAlgebra.g p i) : Aˣ) : A) =
        (j : R) • f (BMWAlgebra.g p i : BMWAlgebra p n) := fun i => by
    rw [Units.val_smul, Units.smul_def]
    rfl
  have hGinv : ∀ i : Fin (n - 1),
      (((j • Units.map (f : BMWAlgebra p n →* A) (BMWAlgebra.g p i))⁻¹ : Aˣ) : A) =
        -(j : R) • f (((BMWAlgebra.g p i)⁻¹ : (BMWAlgebra p n)ˣ) : BMWAlgebra p n) := fun i => by
    rw [Units.smul_inv, Units.val_smul, Units.smul_def, hinv]
    rfl
  have hlam : (((j⁻¹ * p.a)⁻¹ : Rˣ) : R) = (j : R) * ((p.a⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm]
  have hlam' : ((j⁻¹ * p.a : Rˣ) : R) = -(j : R) * (p.a : R) := by rw [Units.val_mul, hinv]
  refine ⟨fun i => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_,
    fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i k h => ?_⟩
  · rw [neg_mul_neg, ← map_mul, BMWAlgebra.e_mul_self, map_smul]
    module
  · have hb : (BMWAlgebra.g p i : BMWAlgebra p n) * BMWAlgebra.g p k * BMWAlgebra.g p i =
        BMWAlgebra.g p k * BMWAlgebra.g p i * BMWAlgebra.g p k := by
      exact_mod_cast congrArg Units.val (BMWAlgebra.braid (p := p) i k h)
    simp only [hG, smul_mul_assoc, mul_smul_comm, ← map_mul, hb]
  · have hb : (BMWAlgebra.g p i : BMWAlgebra p n) * BMWAlgebra.g p k =
        BMWAlgebra.g p k * BMWAlgebra.g p i := by
      exact_mod_cast congrArg Units.val (BMWAlgebra.g_comm (p := p) i k (.inl h))
    simp only [hG, smul_mul_assoc, mul_smul_comm, ← map_mul, hb]
  · simp only [hG, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_neg, ← map_mul,
      g_e_comm p i k (BMWAlgebraB.two_le_dist_iff.1 h)]
  · rw [neg_mul_neg, neg_mul_neg, ← map_mul, e_comm p i k (.inl h), map_mul]
  · rw [neg_mul_neg, mul_neg, ← map_mul, ← map_mul, e_e_e p i k (BMWAlgebraB.dist_eq_one_iff.1 h)]
  · simp only [hG, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_smul, hj, neg_neg,
      ← map_mul, g_g_e p i k (BMWAlgebraB.dist_eq_one_iff.1 h)]
    module
  · simp only [hG, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_smul, hj, neg_neg,
      ← map_mul, e_g_g p i k (BMWAlgebraB.dist_eq_one_iff.1 h)]
    module
  · rw [hG, hGinv, hinv, neg_smul, sub_neg_eq_add, ← smul_add, ← map_add, BMWAlgebra.g_add_inv,
      map_smul, map_add, map_one]
    module
  · rw [hG, hlam, smul_mul_assoc, mul_neg, ← map_mul, BMWAlgebra.g_mul_e, map_smul]
    module
  · rw [hG, hlam, mul_smul_comm, neg_mul, ← map_mul, BMWAlgebra.e_mul_g, map_smul]
    module
  · rw [hG, hlam', mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul_neg, ← map_mul, ← map_mul,
      e_g_e p i k (BMWAlgebraB.dist_eq_one_iff.1 h), map_smul]
    module

/-- The official minus form for the parameters `j⁻¹ a`, `-δ` and `j⁻¹ z`. -/
abbrev MinusForm : Type _ := BWMAlgebra R (j⁻¹ * p.a) (-p.δ) (((j⁻¹ : Rˣ) : R) * p.z) n

/-- The crossings of the official minus form for the parameters `j⁻¹ a`, `-δ` and `j⁻¹ z`. -/
abbrev minusG (i : Fin (n - 1)) : (MinusForm p j n)ˣ :=
  BWMAlgebra.g (j⁻¹ * p.a) (-p.δ) (((j⁻¹ : Rˣ) : R) * p.z) i

/-- The cup-caps of the official minus form for the parameters `j⁻¹ a`, `-δ` and `j⁻¹ z`. -/
abbrev minusE (i : Fin (n - 1)) : MinusForm p j n :=
  BWMAlgebra.e (j⁻¹ * p.a) (-p.δ) (((j⁻¹ : Rˣ) : R) * p.z) i

/-- The image in the official minus form of a symbol that generates the algebra of the proofs. -/
def minusLetterImage : BMWGenerator n → MinusForm p j n
  | .g i => -(j : R) • (minusG p j n i : MinusForm p j n)
  | .gInv i => (j : R) • (((minusG p j n i)⁻¹ : (MinusForm p j n)ˣ) : MinusForm p j n)
  | .e i => -minusE p j n i

variable (hj : (j : R) * j = -1)

/-- The algebra map from the algebra of the proofs to the official minus form that sends a crossing
to `-j` times the crossing, and a cup-cap to its negative. -/
def toMinus : BMWAlgebra p n →ₐ[R] MinusForm p j n :=
  BMWAlgebra.lift (minusLetterImage p j n) fun x y h => by
    have hinv := BWMAlgebra.val_inv_of_mul_self j hj
    have hlam : (((j⁻¹ * p.a)⁻¹ : Rˣ) : R) = (j : R) * ((p.a⁻¹ : Rˣ) : R) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm]
    have hlam' : ((j⁻¹ * p.a : Rˣ) : R) = -(j : R) * (p.a : R) := by rw [Units.val_mul, hinv]
    have hr := BWMAlgebra.relations (j⁻¹ * p.a) (-p.δ) (((j⁻¹ : Rˣ) : R) * p.z) (n := n)
    have hd : ∀ {i k : Fin (n - 1)}, ((i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i) →
        2 ≤ Nat.dist i.val k.val := BMWAlgebraB.two_le_dist_iff.2
    have hd' : ∀ {i k : Fin (n - 1)}, ((i : ℕ) + 1 = k ∨ (k : ℕ) + 1 = i) →
        Nat.dist i.val k.val = 1 := fun h =>
      BMWAlgebraB.dist_eq_one_iff.2 (h.imp Eq.symm Eq.symm)
    have hjj : -(j : R) * -(j : R) = -1 := by rw [neg_mul_neg, hj]
    induction h with
    | g_mul_inv i =>
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, minusLetterImage, smul_mul_smul_comm,
        Units.mul_inv, neg_mul, hj, neg_neg, one_smul]
    | inv_mul_g i =>
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, minusLetterImage, smul_mul_smul_comm,
        Units.inv_mul, mul_neg, hj, neg_neg, one_smul]
    | e_mul_self i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, minusLetterImage, neg_mul_neg,
        hr.e_mul_e i, neg_smul, smul_neg]
    | braid i k h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, minusLetterImage, smul_mul_assoc,
        mul_smul_comm, hr.braid i k h]
    | g_comm i k h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, minusLetterImage, smul_mul_assoc,
        mul_smul_comm, hr.g_comm_of_dist i k (hd h)]
    | g_e_comm i k h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, minusLetterImage, smul_mul_assoc,
        mul_smul_comm, mul_neg, neg_mul, smul_neg, hr.g_e_comm i k (hd h)]
    | e_comm i k h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, minusLetterImage, neg_mul_neg,
        hr.e_comm_of_dist i k (hd h)]
    | e_mul_e_mul_e i k h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, minusLetterImage, mul_neg, neg_mul, neg_neg,
        hr.e_e_e i k (hd' h)]
    | g_mul_g_mul_e i k h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, minusLetterImage, mul_neg, neg_mul, neg_neg,
        neg_smul, smul_neg, smul_mul_assoc, mul_smul_comm, smul_smul, hj, hr.g_g_e i k (hd' h),
        one_smul]
    | e_mul_g_mul_g i k h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, minusLetterImage, mul_neg, neg_mul, neg_neg,
        neg_smul, smul_neg, smul_mul_assoc, mul_smul_comm, smul_smul, hj, hr.e_g_g i k (hd' h),
        one_smul]
    | skein i =>
      simp only [map_add, map_smul, map_one, FreeAlgebra.lift_ι_apply, minusLetterImage]
      rw [neg_smul, neg_add_eq_sub, ← neg_sub, ← smul_sub, hr.skein i, smul_smul, ← mul_assoc,
        Units.mul_inv]
      module
    | g_mul_e i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, minusLetterImage]
      rw [smul_mul_assoc, mul_neg, hr.g_mul_e i, hlam, smul_neg, smul_neg, smul_smul, ← mul_assoc,
        neg_mul, hj]
      module
    | e_mul_g i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, minusLetterImage]
      rw [mul_smul_comm, neg_mul, hr.e_mul_g i, hlam, smul_neg, smul_neg, smul_smul, ← mul_assoc,
        neg_mul, hj]
      module
    | e_mul_g_mul_e i k h =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, minusLetterImage]
      rw [mul_smul_comm, smul_mul_assoc, neg_mul, neg_mul_neg, hr.e_g_e i k (hd' h), hlam',
        smul_smul, ← mul_assoc, hjj]
      module

theorem toMinus_g (i : Fin (n - 1)) :
    toMinus p j n hj (BMWAlgebra.g p i : BMWAlgebra p n) =
      -(j : R) • (minusG p j n i : MinusForm p j n) :=
  BMWAlgebra.lift_of _ _ _

theorem toMinus_e (i : Fin (n - 1)) :
    toMinus p j n hj (BMWAlgebra.e p i) = -minusE p j n i :=
  BMWAlgebra.lift_of _ _ _

/-- The algebra map from the official minus form to the algebra of the proofs that sends a crossing
to `j` times the crossing, and a cup-cap to its negative. -/
def ofMinus : MinusForm p j n →ₐ[R] BMWAlgebra p n :=
  BWMAlgebra.lift (minusRelations p j n hj (AlgHom.id R (BMWAlgebra p n)))

theorem ofMinus_g (i : Fin (n - 1)) :
    ofMinus p j n hj (minusG p j n i : MinusForm p j n) =
      (j : R) • (BMWAlgebra.g p i : BMWAlgebra p n) := by
  rw [ofMinus, BWMAlgebra.lift_g, Units.val_smul, Units.smul_def]
  rfl

theorem ofMinus_e (i : Fin (n - 1)) :
    ofMinus p j n hj (minusE p j n i) = -BMWAlgebra.e p i :=
  BWMAlgebra.lift_e _ i

/-- Over a ring with a unit `j` of square `-1` the algebra of the proofs is the official minus form
for the parameters `j⁻¹ a`, `-δ` and `j⁻¹ z`, for every number of strands and all parameters. -/
def minusEquiv : BMWAlgebra p n ≃ₐ[R] MinusForm p j n :=
  AlgEquiv.ofAlgHom (toMinus p j n hj) (ofMinus p j n hj)
    (BWMAlgebra.algHom_ext
      (fun i => by
        rw [AlgHom.comp_apply, ofMinus_g, map_smul, toMinus_g, smul_smul, mul_neg, hj, neg_neg,
          one_smul, AlgHom.id_apply])
      fun i => by
        rw [AlgHom.comp_apply, ofMinus_e, map_neg, toMinus_e, neg_neg, AlgHom.id_apply])
    (algHom_ext p
      (fun i => by
        rw [AlgHom.comp_apply, toMinus_g, map_smul, ofMinus_g, smul_smul, neg_mul, hj, neg_neg,
          one_smul, AlgHom.id_apply])
      fun i => by
        rw [AlgHom.comp_apply, toMinus_e, map_neg, ofMinus_e, neg_neg, AlgHom.id_apply])

/-- A crossing of the proofs is `-j` times the crossing of the minus form. -/
theorem minusEquiv_g (i : Fin (n - 1)) :
    minusEquiv p j n hj (BMWAlgebra.g p i : BMWAlgebra p n) =
      -(j : R) • (minusG p j n i : MinusForm p j n) :=
  toMinus_g p j n hj i

/-- A cup-cap of the proofs is the negative of the cup-cap of the minus form. -/
theorem minusEquiv_e (i : Fin (n - 1)) :
    minusEquiv p j n hj (BMWAlgebra.e p i) = -minusE p j n i :=
  toMinus_e p j n hj i

end minus

end Published2.Links.BMW
