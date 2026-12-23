import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Value
import Canon.Lemmas.OblomkovRozansky.CoordinateSection

/-!
# Division on the fibre of the Knörrer reduction

The fibre over a point `(X, g, Y)` of the reduced space is the space `𝔫` of the matrices `A`.  A
regular map on it, minus its value where an entry of `A - Ad_g Y` above the diagonal is put to zero,
is divisible by this entry in one way.  The quotient depends regularly on the point.

## Main definitions

* `FurtherTheory.fibreQuotient`: the quotient.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} (a : Root n 1)

/-- The entry of `Y₁ - Ad_g Y₂` at a position above the diagonal, at a point of the fibre over a
point of the reduced space. -/
def fibreGap (r : ReducedPoint n) (A : strictUpper n) : ℂ :=
  A.1 a.row a.col - (r.g.val * r.Y * (r.g⁻¹).val) a.row a.col

/-- The point of the fibre with `t` added to an entry. -/
def shiftFibre (A : strictUpper n) (t : ℂ) : strictUpper n :=
  A + t • strictBasis n a

theorem coe_moveFibre (A : strictUpper n) (t : ℂ) (i j : Fin n) :
    (shiftFibre a A t).1 i j = A.1 i j + t * (strictBasis n a).1 i j :=
  rfl

theorem moveFibre_zero (A : strictUpper n) : shiftFibre a A 0 = A := by
  rw [shiftFibre, zero_smul, add_zero]

theorem fibreGap_moveFibre (b : Root n 1) (r : ReducedPoint n) (A : strictUpper n) (t : ℂ) :
    fibreGap b r (shiftFibre a A t) = fibreGap b r A + if b = a then t else 0 := by
  rw [fibreGap, fibreGap, coe_moveFibre, coe_strictBasis]
  split_ifs with h
  · subst h
    rw [Matrix.single_apply_same]
    ring
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ fun e => h
      (Root.ext' (Subsingleton.elim _ _) e.1.symm e.2.symm)]
    ring

theorem dualMatrix_slicePoint (r : ReducedPoint n) (A : strictUpper n) :
    dualMatrix (slicePoint r A) a.row a.col = fibreGap a r A := by
  show (A.1 - (1⁻¹ * r.g).val * r.Y * ((1⁻¹ * r.g)⁻¹).val) a.row a.col = _
  rw [inv_one, one_mul]
  rfl

theorem strictRing_le_affine : strictRing n ≤ Algebra.adjoin ℂ {g | g ∈ strictRing n ∧
    ∃ c : ℂ, ∀ A t, g (shiftFibre a A t) = g A + t * c} := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨p, rfl⟩
  exact Algebra.subset_adjoin ⟨entry_mem_strictRing p.1 p.2, (strictBasis n a).1 p.1 p.2,
    fun A t => coe_moveFibre a A t p.1 p.2⟩

theorem fibreGap_mem : (fun q : ReducedPoint n × strictUpper n => fibreGap a q.1 q.2) ∈
    prodRing (reducedRing n) (strictRing n) := by
  rw [show (fun q : ReducedPoint n × strictUpper n => fibreGap a q.1 q.2) = fun q =>
    dualMatrix (slicePoint q.1 q.2) a.row a.col from
      funext fun q => (dualMatrix_slicePoint a q.1 q.2).symm]
  exact comp_slicePoint_mem (dualMatrix_mem a.row a.col)

theorem isTranslation_fibreGap (r : ReducedPoint n) :
    IsTranslation (strictRing n) (fibreGap a r) (shiftFibre a) where
  mem := section_mem_of_mem_prodRing (fibreGap_mem a) r
  zero := moveFibre_zero a
  add A t := (fibreGap_moveFibre a a r A t).trans (by rw [if_pos rfl])
  affine := strictRing_le_affine a

theorem isTranslation_fibreGap_prod : IsTranslation (prodRing (reducedRing n) (strictRing n))
    (fun q => fibreGap a q.1 q.2) fun q t => (q.1, shiftFibre a q.2 t) where
  mem := fibreGap_mem a
  zero q := Prod.ext rfl (moveFibre_zero a q.2)
  add q t := (isTranslation_fibreGap a q.1).add q.2 t
  affine := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin ⟨fst_mem_prodRing hb, 0, fun q t => by simp⟩
    · have hb' := strictRing_le_affine a hb
      clear hb
      induction hb' using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨hx, c, hc⟩ := hx
        exact Algebra.subset_adjoin ⟨snd_mem_prodRing hx, c, fun q t => hc q.2 t⟩
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The projection of a point of the fibre to the zeros of this entry. -/
def dropFibre (r : ReducedPoint n) (A : strictUpper n) : strictUpper n :=
  shiftFibre a A (-fibreGap a r A)

theorem fibreGap_dropFibre (b : Root n 1) (r : ReducedPoint n) (A : strictUpper n) :
    fibreGap b r (dropFibre a r A) = if b = a then 0 else fibreGap b r A := by
  rw [dropFibre, fibreGap_moveFibre]
  split_ifs with h
  · rw [h, add_neg_cancel]
  · rw [add_zero]

theorem comp_dropFibre_mem {b : strictUpper n → ℂ} (hb : b ∈ strictRing n) :
    (fun p : ReducedPoint n × strictUpper n => b (dropFibre a p.1 p.2)) ∈
      prodRing (reducedRing n) (strictRing n) := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact add_mem (snd_mem_prodRing (entry_mem_strictRing p.1 p.2)) (mul_mem
      (neg_mem (fibreGap_mem a)) (Subalgebra.algebraMap_mem _ ((strictBasis n a).1 p.1 p.2)))
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The values of a regular map on the fibre at the projections. -/
def fibreDrop (r : ReducedPoint n) (u : fibreMaps n W) : fibreMaps n W :=
  ⟨fun A => u.1 (dropFibre a r A), comp_mem_regularMaps (dropFibre a r)
    (fun _ hb => section_mem_of_mem_prodRing (comp_dropFibre_mem a hb) r) u.2⟩

/-- A regular map on the fibre minus its value at the projection is divisible by the entry, and the
quotient depends regularly on the point of the reduced space. -/
theorem exists_fibreQuotient (u : fibreMaps n W) :
    ∃ q ∈ regularMaps (prodRing (reducedRing n) (strictRing n)) W, ∀ p,
      u.1 p.2 - u.1 (dropFibre a p.1 p.2) = fibreGap a p.1 p.2 • q p := by
  refine (isTranslation_fibreGap_prod a).exists_eq_smul
    (f := fun p => u.1 p.2 - u.1 (dropFibre a p.1 p.2)) (sub_mem
      (comp_mem_regularMaps Prod.snd (fun _ hb => snd_mem_prodRing hb) u.2)
      (comp_mem_regularMaps (fun p : ReducedPoint n × strictUpper n => dropFibre a p.1 p.2)
        (fun _ => comp_dropFibre_mem a) u.2)) fun p hp => ?_
  rw [dropFibre, hp, neg_zero, moveFibre_zero, sub_self]

variable {a}

/-- A regular map on the fibre is determined by its product with the entry. -/
theorem eq_of_fibreGap_smul {r : ReducedPoint n} {u v : fibreMaps n W}
    (h : ∀ A : strictUpper n, fibreGap a r A • u.1 A = fibreGap a r A • v.1 A) : u = v :=
  sub_eq_zero.1 (Subtype.ext ((isTranslation_fibreGap a r).eq_zero_of_smul_eq_zero (u - v).2
    fun A => (smul_sub _ _ _).trans (sub_eq_zero.2 (h A))))

variable (a)

/-- The quotient of a regular map on the fibre, without its value at the projection, by the
entry. -/
def fibreQuotient (r : ReducedPoint n) : fibreMaps n W →ₗ[ℂ] fibreMaps n W where
  toFun u := ⟨fun A => (exists_fibreQuotient a u).choose (r, A),
    section_vec_mem_regularMaps (exists_fibreQuotient a u).choose_spec.1 r⟩
  map_add' u v := eq_of_fibreGap_smul (a := a) (r := r) fun A => by
    have e := fun u : fibreMaps n W => (exists_fibreQuotient a u).choose_spec.2 (r, A)
    refine (e (u + v)).symm.trans (Eq.trans ?_ (smul_add _ _ _).symm)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (e u) (e v))
    exact add_sub_add_comm _ _ _ _
  map_smul' c u := eq_of_fibreGap_smul (a := a) (r := r) fun A => by
    have e := fun u : fibreMaps n W => (exists_fibreQuotient a u).choose_spec.2 (r, A)
    refine (e (c • u)).symm.trans (Eq.trans ?_ (smul_comm _ _ _))
    exact (smul_sub c _ _).symm.trans (congrArg (c • ·) (e u))

variable {a}

theorem fibreGap_smul_fibreQuotient (r : ReducedPoint n) (u : fibreMaps n W) (A : strictUpper n) :
    fibreGap a r A • (fibreQuotient a r u).1 A = u.1 A - u.1 (dropFibre a r A) :=
  ((exists_fibreQuotient a u).choose_spec.2 (r, A)).symm

/-- The quotient is determined by its product with the entry. -/
theorem fibreQuotient_eq {r : ReducedPoint n} {u v : fibreMaps n W}
    (h : ∀ A : strictUpper n, fibreGap a r A • v.1 A = u.1 A - u.1 (dropFibre a r A)) :
    fibreQuotient a r u = v :=
  eq_of_fibreGap_smul fun A => (fibreGap_smul_fibreQuotient r u A).trans (h A).symm

theorem fibreQuotient_mem (u : fibreMaps n W) :
    (fun r => fibreQuotient a r u) ∈ regularMaps (reducedRing n) (fibreMaps n W) :=
  codRestrict_mem_regularMaps (f := fun r => (fibreQuotient a r u).1)
    (curry_vec_mem_regularMaps (exists_fibreQuotient a u).choose_spec.1) _

/-- Linear maps of the values commute with the quotient. -/
theorem fibreQuotient_fibreMap {V : Type*} [AddCommGroup V] [Module ℂ V] (L : W →ₗ[ℂ] V)
    (r : ReducedPoint n) (u : fibreMaps n W) :
    fibreQuotient a r (fibreMap L u) = fibreMap L (fibreQuotient a r u) :=
  fibreQuotient_eq fun A => (map_smul L _ _).symm.trans
    ((congrArg L (fibreGap_smul_fibreQuotient r u A)).trans (map_sub L _ _))

/-! ### The torus -/

/-- The weight of an entry of the fibre for the torus. -/
def gapWeight (a : Root n 1) (s : StrongGroup Unit n 2) : ℂˣ :=
  s.2.2.1 ^ 2 * s.2.2.2 ^ 2 * (s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹)

theorem fibreGap_smul (s : StrongGroup Unit n 2) (r : ReducedPoint n) (A : strictUpper n) :
    fibreGap a (strongIncl Unit n 2 s • r) (strongIncl Unit n 2 s • A) =
      gapWeight a s * fibreGap a r A := by
  let h := strongIncl Unit n 2 s
  have e : (h • r).g.val * (h • r).Y * ((h • r).g⁻¹).val = ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      ((h.2.1 0 : GL (Fin n) ℂ).val * (r.g.val * r.Y * (r.g⁻¹).val) *
        ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val) := by
    simp only [ReducedPoint.smul_g, ReducedPoint.smul_Y, _root_.mul_inv_rev, inv_inv, Units.val_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rfl
  have hd : ∀ M : Matrix (Fin n) (Fin n) ℂ, ((h.2.1 0 : GL (Fin n) ℂ).val * M *
      ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val) a.row a.col =
        s.2.1 0 a.row * M a.row a.col * ((s.2.1 0 a.col)⁻¹ : ℂˣ) := fun M => by
    show (Matrix.diagonal (fun i => (s.2.1 0 i : ℂ)) * M *
      Matrix.diagonal fun i => (((s.2.1 0 i)⁻¹ : ℂˣ) : ℂ)) a.row a.col = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have e' : (h • A).1 = ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      ((h.2.1 0 : GL (Fin n) ℂ).val * A.1 * ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val) := rfl
  show (h • A).1 a.row a.col - ((h • r).g.val * (h • r).Y * ((h • r).g⁻¹).val) a.row a.col = _
  rw [e, e', Matrix.smul_apply, Matrix.smul_apply, hd, hd, gapWeight, fibreGap]
  simp only [smul_eq_mul, Units.val_mul]
  ring

/-- A point of the fibre is determined by these entries. -/
theorem ext_fibreGap {r : ReducedPoint n} {A B : strictUpper n}
    (h : ∀ b, fibreGap b r A = fibreGap b r B) : A = B :=
  Subtype.ext (Matrix.ext fun i j => by
    rcases lt_or_ge i j with hij | hij
    · exact sub_left_inj.1 (h ⟨0, i, j, hij⟩)
    · rw [A.2 i j hij, B.2 i j hij])

theorem dropFibre_smul (s : StrongGroup Unit n 2) (r : ReducedPoint n) (A : strictUpper n) :
    dropFibre a (strongIncl Unit n 2 s • r) (strongIncl Unit n 2 s • A) =
      strongIncl Unit n 2 s • dropFibre a r A :=
  ext_fibreGap (r := strongIncl Unit n 2 s • r) fun b => by
    rw [fibreGap_dropFibre, fibreGap_smul, fibreGap_smul, fibreGap_dropFibre, mul_ite, mul_zero]

/-- The quotients have the inverse weight. -/
theorem fibreQuotient_smul (ρ : Representation ℂ (EquivGroup Unit n 2) W) (s : StrongGroup Unit n 2)
    (r : ReducedPoint n) (u : fibreMaps n W) :
    fibreQuotient a (strongIncl Unit n 2 s • r)
        (regularMapsRep (sliceFibre n) ρ (strongIncl Unit n 2 s) u) =
      (((gapWeight a s)⁻¹ : ℂˣ) : ℂ) •
        regularMapsRep (sliceFibre n) ρ (strongIncl Unit n 2 s) (fibreQuotient a r u) := by
  refine fibreQuotient_eq fun A => ?_
  obtain ⟨A, rfl⟩ := MulAction.surjective (strongIncl Unit n 2 s) A
  rw [dropFibre_smul, fibreGap_smul]
  let h := strongIncl Unit n 2 s
  show ((gapWeight a s : ℂ) * fibreGap a r A) • (((gapWeight a s)⁻¹ : ℂˣ) : ℂ) •
    ρ h ((fibreQuotient a r u).1 (h⁻¹ • h • A)) =
      ρ h (u.1 (h⁻¹ • h • A)) - ρ h (u.1 (h⁻¹ • h • dropFibre a r A))
  rw [inv_smul_smul, inv_smul_smul, ← map_sub, ← fibreGap_smul_fibreQuotient, map_smul, smul_smul,
    mul_right_comm, Units.mul_inv, one_mul]

end FurtherTheory
