import Canon.Lemmas.OblomkovRozansky.InverseRelation
import Canon.Lemmas.OblomkovRozansky.LocusMultiplication
import Canon.Lemmas.StatementNotions.OblomkovRozansky.GeneratorColumns
import Canon.OblomkovRozansky.KoszulMatrices.Twist

/-!
# Twists by the characters of invertible functions

Let a function be invertible on the zeros of some equations, and let the group act on it there by a
character.  Multiplication by it shows that a factorization with these equations stays the same
under the twist by this character, up to homotopy.  For the unit and the crossings the leading
minors of `u = g₁⁻¹ g₂` are such functions.

## Main definitions

* `FurtherTheory.locusCharacters`: the characters of such functions.

## Main results

* `FurtherTheory.nonempty_iso_of_mem_locusCharacters`: a twist by them changes nothing.
* `FurtherTheory.prod_diagonalCharacter_mem`: the characters of the leading minors.
* `FurtherTheory.nonempty_iso_of_unitRow`: two bottoms for the equations of the unit.
* `FurtherTheory.nonempty_iso_of_crossingRow`: two bottoms for the equations of a crossing.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization EquivariantFactorization OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}

/-- The characters by which the group acts on functions that are invertible on an invariant
subset. -/
def locusCharacters
    (Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point) :
    Subgroup (StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ) where
  carrier := {χ | ∃ s t : (configurationSpace n 2).leftInvariants, ∀ z ∈ Z, s.1 z * t.1 z = 1 ∧
    ∀ h, s.1 (h • z) = χ (strongProj _ n 2 h) * s.1 z}
  one_mem' := ⟨1, 1, fun _ _ => ⟨mul_one _, fun _ => (one_mul _).symm⟩⟩
  mul_mem' := by
    rintro χ ψ ⟨s, t, h⟩ ⟨s', t', h'⟩
    refine ⟨s * s', t * t', fun z hz => ⟨?_, fun g => ?_⟩⟩
    · exact (mul_mul_mul_comm _ _ _ _).trans (by rw [(h z hz).1, (h' z hz).1, mul_one])
    · refine (congrArg₂ (· * ·) ((h z hz).2 g) ((h' z hz).2 g)).trans ?_
      rw [mul_mul_mul_comm, ← Units.val_mul]
      rfl
  inv_mem' := by
    rintro χ ⟨s, t, h⟩
    refine ⟨t, s, fun z hz => ⟨(mul_comm _ _).trans (h z hz).1, fun g => ?_⟩⟩
    have h1 := (h _ (Z.smul_mem g hz)).1
    rw [(h z hz).2] at h1
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination t.1 z * h1 - χ (strongProj _ n 2 g) * t.1 (g • z) * (h z hz).1

/-- Two factorizations with the same equations are isomorphic up to homotopy if their bottoms differ
by the character of a function that is invertible on the zeros. -/
theorem nonempty_iso_of_mem_locusCharacters {ι : Type} [Fintype ι] [LinearOrder ι]
    {row : ι → (configurationSpace n 2).leftInvariants} {l : List ι}
    {r : (configurationSpace n 2).ring →ₐ[ℂ] (configurationSpace n 2).leftInvariants}
    (hP : IsInvariantPresentation (configurationSpace n 2) Z row l r)
    (hZ : ∀ z ∈ Z, potential n z = 0) {w : ι → StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ}
    (hw : ∀ a μ, w a (scalingElement n 2 μ) = μ) (hwG : ∀ a g, w a (g, 1, 1) = 1)
    {χ₀ χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1)
    (hχG : ∀ g, χ (g, 1, 1) = 1) (hχ : χ ∈ locusCharacters Z) {p₀ : ℕ}
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : IsKoszulStabilisation (fun a => (row a).1) w (fun s => χ₀ s) p₀ X)
    (hY : IsKoszulStabilisation (fun a => (row a).1) w (fun s => (χ₀ * χ) s) p₀ Y) :
    Nonempty ((homotopyClass n).obj Y ≅ (homotopyClass n).obj X) := by
  obtain ⟨s, t, h⟩ := hχ
  have hm := BorelSpace.isModuleHom_locusMul (V := ℂ) (fun z hz => (h z hz).1)
    (ρ₀ := bottomScalar χ₀ p₀) (ρ := bottomScalar (χ₀ * χ) p₀)
    (κ := fun x => (χ ((1 : GL (Fin n) ℂ), x.1) : ℂ)) (fun x v => ?_) (fun x z hz => ?_)
    (fun r a z hz => ?_)
  · exact nonempty_iso_of_isResolvedBy_image hZ ⟨Iso.refl _⟩ ⟨Iso.refl _⟩
      (exists_isResolvedBy_bottomScalar hY hw hwG (fun g => by simp [hχ₀, hχG]) hP)
      ((exists_isResolvedBy_bottomScalar hX hw hwG hχ₀ hP).map
        (IsAcyclicMap.of_bijective hm (LinearEquiv.bijective _)))
  · rw [bottomScalar_apply, bottomScalar_apply, MonoidHom.mul_apply, Units.val_mul, smul_eq_mul]
    ring
  · rw [(h z hz).2, map_inv, map_inv, ← mul_assoc, ← Units.val_mul,
      show torusIncl (GL (Fin n) ℂ) n 2 x.1 = strongIncl _ n 2 (1, x.1) from rfl,
      strongProj_strongIncl, mul_inv_cancel, Units.val_one, one_mul]
  · rw [(h z hz).2, map_inv, map_inv, strongProj_rootSubgroup, map_one, inv_one, Units.val_one,
      one_mul]

/-- A regular character twists the bottom. -/
theorem isKoszulStabilisation_characterTwist {ι : Type} [Fintype ι] [LinearOrder ι]
    {row : ι → (configurationSpace n 2).Point → ℂ} {w : ι → StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ}
    {χ₀ χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} {p₀ : ℕ}
    (hχ : χ ∈ regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2)
    {X : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : IsKoszulStabilisation row w (fun s => χ₀ s) p₀ X) :
    IsKoszulStabilisation row w (fun s => (χ₀ * χ) s) p₀
      ((characterTwist (χ.comp (strongProj _ n 2)) hχ.2.1).obj X) := by
  convert hX.twist (twistCharacter (χ.comp (strongProj _ n 2)) hχ.2.1) using 2 with s
  · exact congrArg (fun t => χ₀ s * χ t) (strongProj_strongIncl s).symm
  · exact characterTwist_obj _ _ _

/-! ### Minors of `u` -/

section Minor

variable {R : Type*} [CommRing R] {I : Finset (Fin n)} {M N : Matrix (Fin n) (Fin n) R}

/-- The minor with the rows and the columns in `I` is multiplicative if the second factor vanishes in
the other rows of these columns. -/
theorem det_toSquareBlockProp_mul (hN : ∀ k ∉ I, ∀ l ∈ I, N k l = 0) :
    ((M * N).toSquareBlockProp (· ∈ I)).det =
      (M.toSquareBlockProp (· ∈ I)).det * (N.toSquareBlockProp (· ∈ I)).det := by
  rw [← Matrix.det_mul]
  refine congrArg Matrix.det ((Matrix.toBlock_mul_eq_add _ (· ∈ I) _ M N).trans ?_)
  rw [show N.toBlock (fun k => k ∉ I) (· ∈ I) = 0 from Matrix.ext fun k l => hN k k.2 l l.2,
    Matrix.mul_zero, add_zero]
  convert rfl <;> rfl

theorem det_toSquareBlockProp_of_upper (hM : ∀ k l, l < k → M k l = 0) :
    (M.toSquareBlockProp (· ∈ I)).det = ∏ k ∈ I, M k k :=
  (Matrix.det_of_isUpperTriangular (M := M.toSquareBlockProp (· ∈ I)) fun k l h => hM k l h).trans
    (Finset.prod_coe_sort I fun m => M m m)

end Minor

/-- The character by which the group acts on a diagonal entry of `u`. -/
def diagonalCharacter (i : Fin n) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  torusEntry _ 0 i * (torusEntry _ 1 i)⁻¹

theorem diagonalCharacter_mem (i : Fin n) : diagonalCharacter i ∈
    regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 :=
  mul_mem (torusEntry_mem _ _) (inv_mem (torusEntry_mem _ _))

/-- The product of the characters of the diagonal entries in `I` is that of the minor of `u` with
these rows and columns, where `u` has no entries below it. -/
theorem prod_diagonalCharacter_mem {I : Finset (Fin n)} (hI : ∀ k ∉ I, ∀ l ∈ I, l < k)
    (hZ : ∀ z ∈ Z, ∀ k ∉ I, ∀ l ∈ I, transition z k l = 0) :
    ∏ k ∈ I, diagonalCharacter k ∈ locusCharacters Z := by
  let U : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants :=
    Matrix.of fun k l => ⟨_, transition_mem k l⟩
  let V : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants :=
    Matrix.of fun k l => ⟨_, inverseTransition_mem k l⟩
  let ev z : (configurationSpace n 2).leftInvariants →+* ℂ :=
    (Pi.evalRingHom (fun _ => ℂ) z).comp (configurationSpace n 2).leftInvariants.val.toRingHom
  have hU : ∀ z, (U.toSquareBlockProp (· ∈ I)).det.1 z =
      ((transition z).toSquareBlockProp (· ∈ I)).det := fun z => (ev z).map_det _
  have hV : ∀ z, (V.toSquareBlockProp (· ∈ I)).det.1 z =
      ((inverseTransition z).toSquareBlockProp (· ∈ I)).det := fun z => (ev z).map_det _
  refine ⟨(U.toSquareBlockProp (· ∈ I)).det, (V.toSquareBlockProp (· ∈ I)).det,
    fun z hz => ⟨?_, fun h => ?_⟩⟩
  · rw [hU, hV, mul_comm, ← det_toSquareBlockProp_mul (hZ z hz), inverseTransition_mul,
      det_toSquareBlockProp_of_upper fun k l h => Matrix.one_apply_ne h.ne']
    simp
  · rw [hU, hU, transition_smul, det_toSquareBlockProp_mul fun k hk l hl =>
        (borel_apply_eq_zero (h.2.1 1)).2 k l (hI k hk l hl), det_toSquareBlockProp_mul (hZ z hz),
      det_toSquareBlockProp_of_upper (borel_apply_eq_zero _).1,
      det_toSquareBlockProp_of_upper (borel_apply_eq_zero _).2, mul_right_comm,
      ← Finset.prod_mul_distrib, MonoidHom.finsetProd_apply, Units.coe_prod]
    refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_)
    rw [borel_inv_apply_self, diagonalCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply,
      torusEntry_apply, torusEntry_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    rfl

theorem prod_le_eq_mul {M : Type*} [CommMonoid M] (f : Fin n → M) (r : Fin n) :
    ∏ k with k ≤ r, f k = (∏ k with k < r, f k) * f r := by
  rw [mul_comm, ← Finset.prod_insert (by simp)]
  exact Finset.prod_congr (by ext k; simp [le_iff_eq_or_lt]) fun _ _ => rfl

/-- On the zeros of the equations of the unit every diagonal entry of `u` is invertible. -/
theorem diagonalCharacter_mem_unitLocus (i : Fin n) :
    diagonalCharacter i ∈ locusCharacters (unitLocus n) := by
  have h : ∀ I : Finset (Fin n), (∀ k ∉ I, ∀ l ∈ I, l < k) →
      ∏ k ∈ I, diagonalCharacter k ∈ locusCharacters (unitLocus n) := fun I hI =>
    prod_diagonalCharacter_mem hI fun z hz k hk l hl =>
      (forall_unitRow_eq_zero_iff.1 hz).2 k l (hI k hk l hl)
  refine (Subgroup.mul_mem_cancel_left _ (h (Finset.univ.filter (· < i)) fun k hk l hl => ?_)).1
    (prod_le_eq_mul (diagonalCharacter (n := n)) i ▸
      h (Finset.univ.filter (· ≤ i)) fun k hk l hl => ?_)
  · exact (Finset.mem_filter.1 hl).2.trans_le (by simpa using hk)
  · exact (Finset.mem_filter.1 hl).2.trans_lt (by simpa using hk)

/-- In a product over the rows of the roots, taken by their columns, all factors but two form
products over initial segments that do not separate the neighbours `p < q`. -/
theorem prod_row_mul_inv {M : Type*} [CommGroup M] (f : Fin n → M) {p q : Fin n} (h : p ⋖ q) :
    (∏ a : Root n 1, f a.row) * (f p ^ 2 * f q)⁻¹ =
      (∏ r ∈ Finset.univ.erase q, ∏ k with k < r, f k) *
        ((∏ k with k < p, f k) ^ 2 * (∏ k with k ≤ q, f k)⁻¹) := by
  have h1 : ∏ k with k < q, f k = (∏ k with k < p, f k) * f p :=
    (Finset.prod_congr (by ext k; simp [h.lt_iff_le_left]) fun _ _ => rfl).trans
      (prod_le_eq_mul f p)
  have h2 : ∏ a : Root n 1, f a.row = ∏ r, ∏ k with k < r, f k := by
    rw [← Finset.prod_fiberwise Finset.univ fun a : Root n 1 => a.col]
    refine Finset.prod_congr rfl fun r _ => Finset.prod_bij (fun a _ => a.row) (fun a ha => ?_)
      (fun a ha b hb h => ?_) (fun k hk => ?_) fun _ _ => rfl
    · simpa [← (Finset.mem_filter.1 ha).2] using a.row_lt_col
    · exact Root.ext' (Subsingleton.elim _ _) h
        ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    · exact ⟨⟨0, k, r, (Finset.mem_filter.1 hk).2⟩, by simp, rfl⟩
  rw [h2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), prod_le_eq_mul, h1,
    mul_inv_eq_iff_eq_mul]
  generalize ∏ k with k < p, f k = a, ∏ r ∈ Finset.univ.erase q, ∏ k with k < r, f k = d
  calc a * f p * d = d * (a * f p) * ((a * f p * f q) * (a * f p * f q)⁻¹) := by
        rw [mul_inv_cancel, mul_one, mul_comm]
    _ = _ := by simp only [pow_two, mul_inv]; ac_rfl

/-- On the zeros of the equations of a crossing the initial segments that do not separate the two
strands give invertible minors of `u`. -/
theorem prod_row_mem_crossingLocus (i : Fin (n - 1)) :
    (∏ a : Root n 1, diagonalCharacter a.row) * (diagonalCharacter (leftStrand i) ^ 2 *
      diagonalCharacter (rightStrand i))⁻¹ ∈ locusCharacters (crossingLocus i) := by
  have hcov := leftStrand_covBy_rightStrand i
  have h : ∀ I : Finset (Fin n), (∀ k ∉ I, ∀ l ∈ I, l < k) →
      (leftStrand i ∈ I → rightStrand i ∈ I) →
      ∏ k ∈ I, diagonalCharacter k ∈ locusCharacters (crossingLocus i) := fun I hI h =>
    prod_diagonalCharacter_mem hI fun z hz k hk l hl =>
      (forall_crossingRow_eq_zero_iff.1 hz).2.1 k l (hI k hk l hl) fun e => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact hk (h hl)
  have hlt : ∀ r, r ≠ rightStrand i →
      ∏ k with k < r, diagonalCharacter k ∈ locusCharacters (crossingLocus i) := fun r hr =>
    h _ (fun k hk l hl => (Finset.mem_filter.1 hl).2.trans_le (by simpa using hk)) fun hl =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne
        (not_lt.1 fun hr' => hcov.2 (Finset.mem_filter.1 hl).2 hr') hr.symm⟩
  exact prod_row_mul_inv (diagonalCharacter (n := n)) hcov ▸
    mul_mem (prod_mem fun r hr => hlt r (Finset.ne_of_mem_erase hr))
      (mul_mem (pow_mem (hlt _ hcov.lt.ne) 2) (inv_mem (h _ (fun k hk l hl =>
        (Finset.mem_filter.1 hl).2.trans_lt (by simpa using hk)) fun _ => by simp)))

/-- Two factorizations with the equations of the unit are isomorphic up to homotopy if their bottoms
differ by such a character. -/
theorem nonempty_iso_of_unitRow {χ₀ χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) (hχG : ∀ g, χ (g, 1, 1) = 1)
    (hχ : χ ∈ locusCharacters (unitLocus n)) {p₀ : ℕ}
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : IsKoszulStabilisation unitRow unitRowWeight (fun s => χ₀ s) p₀ X)
    (hY : IsKoszulStabilisation unitRow unitRowWeight (fun s => (χ₀ * χ) s) p₀ Y) :
    Nonempty ((homotopyClass n).obj Y ≅ (homotopyClass n).obj X) :=
  let ⟨_, hP⟩ := exists_isInvariantPresentation_unitRow n
  nonempty_iso_of_mem_locusCharacters (row := fun a => ⟨unitRow a, unitRow_mem a⟩) hP
    (fun _ => potential_eq_zero_of_mem_unitLocus) unitRowWeight_scalingElement
    (fun a g => (congrFun (coe_unitRowCharacter a) _).symm.trans ((unitRowCharacter_mem a).1 g))
    hχ₀ hχG hχ hX hY

/-- The same for the equations of a crossing. -/
theorem nonempty_iso_of_crossingRow {i : Fin (n - 1)}
    {χ₀ χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1)
    (hχG : ∀ g, χ (g, 1, 1) = 1) (hχ : χ ∈ locusCharacters (crossingLocus i)) {p₀ : ℕ}
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (hX : IsKoszulStabilisation (crossingRow i) (crossingRowWeight i) (fun s => χ₀ s) p₀ X)
    (hY : IsKoszulStabilisation (crossingRow i) (crossingRowWeight i) (fun s => (χ₀ * χ) s) p₀ Y) :
    Nonempty ((homotopyClass n).obj Y ≅ (homotopyClass n).obj X) :=
  let ⟨_, hP⟩ := exists_isInvariantPresentation_crossingRow i
  nonempty_iso_of_mem_locusCharacters (row := fun a => ⟨crossingRow i a, crossingRow_mem i a⟩) hP
    (fun _ => potential_eq_zero_of_mem_crossingLocus) (crossingRowWeight_scalingElement i)
    (fun a g => (congrFun (coe_crossingRowCharacter i a) _).symm.trans
      ((crossingRowCharacter_mem i a).1 g)) hχ₀ hχG hχ hX hY

end FurtherTheory
