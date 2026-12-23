import Canon.FurtherTheory.OblomkovRozansky.UpperSpace
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Equation
import Canon.Lemmas.OblomkovRozansky.KnorrerSwitch

/-!
# The entries below the diagonal, one at a time

The points of `𝒳_2` where `Ad_{g₁}⁻¹ X` is upper triangular are reached from `𝒳_2` by putting the
entries below the diagonal to zero one at a time, the widest first.

## Main definitions

* `FurtherTheory.entryLocus A`: the points where the entries opposite to `A` vanish.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

variable {n : ℕ}

/-- The entry of `Ad_{g₁}⁻¹ X` below the diagonal opposite to a position above it. -/
def slicedEntry (a : Root n 1) (z : ConfigPoint n 2) : ℂ :=
  slicedMatrix z a.col a.row

theorem slicedEntry_smul_eq_zero {A : Finset (Root n 1)} (hA : IsWideClosed A)
    (h : EquivGroup (GL (Fin n) ℂ) n 2) {z : ConfigPoint n 2} (hz : ∀ a ∈ A, slicedEntry a z = 0)
    {a : Root n 1} (ha : a ∈ A) : slicedEntry a (h • z) = 0 := by
  rw [slicedEntry, slicedMatrix_smul, Matrix.smul_apply,
    conj_apply_eq_zero (b := h.2.1 0) fun p q hp hq => ?_, smul_zero]
  let b : Root n 1 := ⟨0, q, p, lt_of_le_of_lt hq (lt_of_lt_of_le a.row_lt_col hp)⟩
  exact hz b (hA a ha b hq hp)

/-- The points of `𝒳_2` where the entries of `Ad_{g₁}⁻¹ X` opposite to the positions in `A`
vanish. -/
def entryLocus (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point where
  carrier := {z : ConfigPoint n 2 | ∀ a ∈ A, slicedEntry a z = 0}
  smul_mem' h _ hz _ := slicedEntry_smul_eq_zero hA h hz

instance (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    Fact ((configurationSpace n 2).IsClosedLocus (entryLocus A hA)) :=
  ⟨fun _ h a ha => h _ (slicedMatrix_mem a.col a.row) fun _ hy => hy a ha⟩

/-- The space of these points. -/
abbrev entrySpace (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n 2 :=
  (configurationSpace n 2).restrictSpace (entryLocus A hA)

/-- The point with `t` added to the entry of `Ad_{g₁}⁻¹ X` opposite to `a`. -/
def moveEntry (a : Root n 1) (z : ConfigPoint n 2) (t : ℂ) : ConfigPoint n 2 :=
  { z with X := z.X + (z.g 0).val * Matrix.single a.col a.row t * ((z.g 0)⁻¹).val }

theorem slicedMatrix_moveEntry (a : Root n 1) (z : ConfigPoint n 2) (t : ℂ) :
    slicedMatrix (moveEntry a z t) = slicedMatrix z + Matrix.single a.col a.row t := by
  show ((z.g 0)⁻¹).val * (z.X + (z.g 0).val * Matrix.single a.col a.row t * ((z.g 0)⁻¹).val) *
    (z.g 0).val = ((z.g 0)⁻¹).val * z.X * (z.g 0).val + _
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, Matrix.mul_one]

theorem slicedEntry_moveEntry_self (a : Root n 1) (z : ConfigPoint n 2) (t : ℂ) :
    slicedEntry a (moveEntry a z t) = slicedEntry a z + t := by
  rw [slicedEntry, slicedMatrix_moveEntry, Matrix.add_apply, Matrix.single_apply_same]
  rfl

theorem slicedEntry_moveEntry_of_ne {a b : Root n 1} (h : a ≠ b) (z : ConfigPoint n 2) (t : ℂ) :
    slicedEntry b (moveEntry a z t) = slicedEntry b z := by
  rw [slicedEntry, slicedMatrix_moveEntry, Matrix.add_apply, Matrix.single_apply_of_ne, add_zero]
  · rfl
  · exact fun e => h (Root.ext' (Subsingleton.elim _ _) e.2 e.1)

theorem eq_of_slicedMatrix {z z' : ConfigPoint n 2} (h : slicedMatrix z = slicedMatrix z')
    (hg : z.g = z'.g) (hY : z.Y = z'.Y) : z = z' := by
  have e (y : ConfigPoint n 2) : y.X = (y.g 0).val * slicedMatrix y * ((y.g 0)⁻¹).val := by
    simp [slicedMatrix, Matrix.mul_assoc]
  exact ConfigPoint.ext (by rw [e z, e z', h, hg]) hg hY

theorem moveEntry_zero (a : Root n 1) (z : ConfigPoint n 2) : moveEntry a z 0 = z :=
  eq_of_slicedMatrix (by simp [slicedMatrix_moveEntry]) rfl rfl

theorem comp_moveEntry_mem {a : Root n 1} {x : ConfigPoint n 2 → ℂ} (hx : x ∈ configRing n 2)
    {b : ConfigPoint n 2 → ℂ} (hb : b ∈ configRing n 2) :
    (fun z => b (moveEntry a z (x z))) ∈ configRing n 2 := by
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
    · refine add_mem (X_mem_configRing p.1 p.2) (matrixMul_mem (matrixMul_mem (g_mem_configRing 0)
        fun i j => ?_) (g_inv_mem_configRing 0) p.1 p.2)
      by_cases h : a.col = i ∧ a.row = j
      · obtain ⟨rfl, rfl⟩ := h
        simpa using hx
      · convert (configRing n 2).zero_mem using 1
        exact funext fun z => Matrix.single_apply_of_ne _ _ _ _ _ h
    · exact g_mem_configRing p.1 p.2.1 p.2.2
    · exact detInv_mem_configRing k
    · exact Y_mem_configRing p.1 p.2.1 p.2.2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The entries of `Ad_{g₁}⁻¹ X` and the other coordinates generate the regular functions, and all
of them are affine along the translations. -/
theorem configRing_le_affine (a : Root n 1) :
    configRing n 2 ≤ Algebra.adjoin ℂ {g | g ∈ configRing n 2 ∧
      ∃ c : ℂ, ∀ z t, g (moveEntry a z t) = g z + t * c} := by
  set R := Algebra.adjoin ℂ {g | g ∈ configRing n 2 ∧
    ∃ c : ℂ, ∀ z t, g (moveEntry a z t) = g z + t * c}
  have hfix : ∀ {g : ConfigPoint n 2 → ℂ}, g ∈ configRing n 2 →
      (∀ z t, g (moveEntry a z t) = g z) → g ∈ R := fun hg h =>
    Algebra.subset_adjoin ⟨hg, 0, fun z t => by rw [h, mul_zero, add_zero]⟩
  refine Algebra.adjoin_le ?_
  rintro _ (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩)
  · have e : (fun z : ConfigPoint n 2 => z.X p.1 p.2) = fun z =>
        ((z.g 0).val * slicedMatrix z * ((z.g 0)⁻¹).val) p.1 p.2 := by
      funext z
      simp [slicedMatrix, Matrix.mul_assoc]
    show (fun z : ConfigPoint n 2 => z.X p.1 p.2) ∈ R
    rw [e]
    refine matrixMul_mem (matrixMul_mem (fun i j => hfix (g_mem_configRing 0 i j) fun _ _ => rfl)
      fun i j => Algebra.subset_adjoin ⟨slicedMatrix_mem i j, Matrix.single a.col a.row 1 i j,
        fun z t => ?_⟩) (fun i j => hfix (g_inv_mem_configRing 0 i j) fun _ _ => rfl) p.1 p.2
    show slicedMatrix (moveEntry a z t) i j = slicedMatrix z i j + t * _
    rw [slicedMatrix_moveEntry, Matrix.add_apply]
    by_cases h : a.col = i ∧ a.row = j
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]
  · exact hfix (g_mem_configRing p.1 p.2.1 p.2.2) fun _ _ => rfl
  · exact hfix (detInv_mem_configRing k) fun _ _ => rfl
  · exact hfix (Y_mem_configRing p.1 p.2.1 p.2.2) fun _ _ => rfl

section Step

variable {A B : Finset (Root n 1)} {hA : IsWideClosed A} {hB : IsWideClosed B} {a : Root n 1}

theorem moveEntry_mem (ha : a ∉ B) {z : ConfigPoint n 2} (hz : ∀ b ∈ B, slicedEntry b z = 0)
    (t : ℂ) : ∀ b ∈ B, slicedEntry b (moveEntry a z t) = 0 := fun b hb =>
  (slicedEntry_moveEntry_of_ne (by rintro rfl; exact ha hb) z t).trans (hz b hb)

theorem isTranslation_slicedEntry (ha : a ∉ B) :
    IsTranslation (entrySpace B hB).ring (fun z => slicedEntry a z.1)
      fun z t => ⟨moveEntry a z.1 t, moveEntry_mem ha z.2 t⟩ where
  mem := ⟨slicedEntry a, slicedMatrix_mem _ _, rfl⟩
  zero z := Subtype.ext (moveEntry_zero a z.1)
  add z t := slicedEntry_moveEntry_self a z.1 t
  affine := by
    rintro _ ⟨b, hb, rfl⟩
    have hb' := configRing_le_affine a hb
    clear hb
    induction hb' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨hx, c, hc⟩ := hx
      exact Algebra.subset_adjoin ⟨⟨x, hx, rfl⟩, c, fun z t => hc z.1 t⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The character by which the group multiplies the entry opposite to `a`, where the wider entries
vanish. -/
def entryCharacter (a : Root n 1) : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  copyEntry _ 0 a.col * (copyEntry _ 0 a.row)⁻¹ * ((MonoidHom.fst ℂˣ ℂˣ).comp
    ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹ ^ 2

theorem entryCharacter_apply (a : Root n 1) (h : EquivGroup (GL (Fin n) ℂ) n 2) :
    (entryCharacter a h : ℂ) = (h.2.1 0 : GL (Fin n) ℂ).val a.col a.col *
      ((h.2.1 0 : GL (Fin n) ℂ).val a.row a.row)⁻¹ * (h.2.2.1 : ℂ)⁻¹ ^ 2 := by
  simp [entryCharacter]
  rfl

theorem slicedEntry_smul (hwide : ∀ b : Root n 1, b.row ≤ a.row → a.col ≤ b.col → b ≠ a → b ∈ B)
    (h : EquivGroup (GL (Fin n) ℂ) n 2) {z : ConfigPoint n 2} (hz : ∀ b ∈ B, slicedEntry b z = 0) :
    slicedEntry a (h • z) = entryCharacter a h * slicedEntry a z := by
  rw [slicedEntry, slicedMatrix_smul, Matrix.smul_apply, conj_apply_corner (b := h.2.1 0)
    fun p q hp hq hne => ?_, entryCharacter_apply, smul_eq_mul,
    ← eq_inv_of_mul_eq_one_right (borel_diag_mul_inv (h.2.1 0) a.row)]
  · simp only [slicedEntry, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    ring
  · let b : Root n 1 := ⟨0, q, p, lt_of_le_of_lt hq (lt_of_lt_of_le a.row_lt_col hp)⟩
    exact hz b (hwide b hq hp fun e => hne ⟨congrArg Root.col e, congrArg Root.row e⟩)

theorem entryCharacter_mem (a : Root n 1) :
    (fun h => (entryCharacter a h : ℂ)) ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 2 := by
  convert mul_mem (mul_mem (copyEntry_mem 0 a.col) (copyEntry_inv_mem 0 a.row)) (pow_mem
    (show (fun h : EquivGroup (GL (Fin n) ℂ) n 2 => (h.2.2.1 : ℂ)⁻¹) ∈ _ from
      Algebra.subset_adjoin (Or.inr (by simp))) 2) using 1
  exact funext fun h => by simp [entryCharacter]

/-- The projection of a point to the zeros of the entry opposite to `a`. -/
def dropEntry (a : Root n 1) (z : ConfigPoint n 2) : ConfigPoint n 2 :=
  moveEntry a z (-slicedEntry a z)

theorem slicedMatrix_dropEntry (a : Root n 1) (z : ConfigPoint n 2) :
    slicedMatrix (dropEntry a z) =
      slicedMatrix z - Matrix.single a.col a.row (slicedEntry a z) := by
  rw [dropEntry, slicedMatrix_moveEntry, sub_eq_add_neg, Matrix.single_neg]

theorem dropEntry_of_eq_zero {z : ConfigPoint n 2} (h : slicedEntry a z = 0) :
    dropEntry a z = z := by
  rw [dropEntry, h, neg_zero, moveEntry_zero]

theorem slicedMatrix_strongIncl_smul (s : StrongGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2)
    (i j : Fin n) : slicedMatrix (strongIncl _ n 2 s • z) i j =
      (s.2.2.1 : ℂ)⁻¹ ^ 2 * (s.2.1 0 i * slicedMatrix z i j * (s.2.1 0 j : ℂ)⁻¹) := by
  rw [slicedMatrix_smul]
  simp [strongIncl, borelDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem dropEntry_smul (a : Root n 1) (s : StrongGroup (GL (Fin n) ℂ) n 2) (z : ConfigPoint n 2) :
    dropEntry a (strongIncl _ n 2 s • z) = strongIncl _ n 2 s • dropEntry a z := by
  refine eq_of_slicedMatrix (Matrix.ext fun i j => ?_) rfl rfl
  rw [slicedMatrix_dropEntry, slicedMatrix_strongIncl_smul, slicedMatrix_dropEntry,
    Matrix.sub_apply, Matrix.sub_apply, slicedMatrix_strongIncl_smul, slicedEntry,
    slicedMatrix_strongIncl_smul, slicedEntry]
  by_cases h : a.col = i ∧ a.row = j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- The projection of the points where one entry less vanishes. -/
def dropStep (hB : IsWideClosed (A.erase a)) (z : (entrySpace (A.erase a) hB).Point) :
    (entrySpace A hA).Point :=
  ⟨dropEntry a z.1, fun b hb => by
    by_cases h : b = a
    · rw [h]
      exact (slicedEntry_moveEntry_self a z.1 _).trans (add_neg_cancel _)
    · exact moveEntry_mem (Finset.notMem_erase a A) z.2 _ b (Finset.mem_erase.2 ⟨h, hb⟩)⟩

/-- One more entry vanishes. -/
def entryStep (ha : a ∈ A) (hB : IsWideClosed (A.erase a)) :
    SplitEquation (entrySpace A hA) (entrySpace (A.erase a) hB) where
  toFun z := ⟨z.1, fun b hb => z.2 b (Finset.mem_of_mem_erase hb)⟩
  regular := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  map_smul _ _ := rfl
  eqn z := slicedEntry a z.1
  eqn_mem := ⟨slicedEntry a, slicedMatrix_mem _ _, rfl⟩
  character := entryCharacter a
  character_mem := entryCharacter_mem a
  eqn_smul h z :=
    slicedEntry_smul (fun b h₁ h₂ hb => Finset.mem_erase.2 ⟨hb, hA a ha b h₁ h₂⟩) h z.2
  eqn_toFun z := z.2 a ha
  retract := dropStep hB
  lift := liftAlong (dropStep hB) <| by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨_, comp_moveEntry_mem (Subalgebra.neg_mem _ (slicedMatrix_mem a.col a.row)) hb, rfl⟩
  lift_smul s b c h z :=
    (h _).trans (congrArg b.1 (Subtype.ext (dropEntry_smul a s z.1)).symm)
  lift_toFun b z := congrArg b.1 (Subtype.ext (dropEntry_of_eq_zero (z.2 a ha)))
  lift_eq _ _ := rfl
  exists_eq_mul b hb h := by
    obtain ⟨g, hg, e⟩ := (isTranslation_slicedEntry (hB := hB)
      (Finset.notMem_erase a A)).exists_eq_smul (regularMaps_complex.2 hb) fun z hz =>
        h ⟨z.1, fun b hb => by
          by_cases hba : b = a
          · exact hba ▸ hz
          · exact z.2 b (Finset.mem_erase.2 ⟨hba, hb⟩)⟩
    exact ⟨g, regularMaps_complex.1 hg, e⟩
  eq_zero b hb := (isTranslation_slicedEntry (hB := hB)
    (Finset.notMem_erase a A)).eq_zero_of_smul_eq_zero (regularMaps_complex.2 hb)

end Step

end FurtherTheory
