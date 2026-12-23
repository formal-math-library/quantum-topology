/-
The differential of the moment map of a quiver and endomorphisms.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrderIndependence
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.LogDerivative

/-!
# The differential of the moment map

A family of matrices whose trace pairing with the logarithmic derivatives of the moment map vanishes
is an endomorphism of the representation.  This is proved one arrow at a time.

## Main results

* `FurtherProofs.QuiverAzumaya.intertwines_of_logPairing`: the endomorphism.
-/

noncomputable section

universe u v

open Matrix

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [DecidableEq Q.I₁] [Fintype Q.I₀]
  {R : Type*} [CommRing R] [Algebra ℂ R] {d : Q.I₀ → ℕ} {G : Q.MatrixFamily d R} {f : R →ₐ[ℂ] ℂ}
  {δ : Q.Entry d → R →+ ℂ} (hδ : ∀ p a b, δ p (a * b) = f a * δ p b + δ p a * f b)
  (hgen : ∀ p x i j, δ p (G x i j) = (Pi.single p 1 : Q.Entry d → ℂ) ⟨x, (i, j)⟩)
  {z : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ}
  (hs : ∀ e, IsUnit (sourceFactor (1 : ℂ) G e)) (ht : ∀ e, IsUnit (targetFactor (1 : ℂ) G e))

omit [DecidableEq Q.I₁] [Fintype Q.I₀] in
include hs ht in
/-- The moment matrices are invertible. -/
theorem isUnit_classicalMoment (e : Q.I₁) (v : Q.I₀) : IsUnit (classicalMoment G e v) := by
  have hs' := Matrix.isUnit_nonsing_inv_iff.2 (hs e)
  have ht' := Matrix.isUnit_nonsing_inv_iff.2 (ht e)
  unfold classicalMoment arrowMoment
  split_ifs with h h'
  · exact (((isUnit_atVertexMatrix h' (ht e)).mul (isUnit_atVertexMatrix h hs')).mul
      (isUnit_atVertexMatrix h' ht')).mul (isUnit_atVertexMatrix h (hs e))
  · exact isUnit_atVertexMatrix h hs'
  · exact isUnit_atVertexMatrix _ (ht e)
  · exact isUnit_one

section Other

variable {p : Q.Entry d} {e : Q.I₁} (h : Sum.elim id id p.1 ≠ e)

include hδ hgen h

omit [Fintype Q.I₀] in
/-- The factors of an arrow do not depend on the entries of the others. -/
theorem map_factors_of_ne : (sourceFactor (1 : ℂ) G e).map (δ p) = 0 ∧
    (targetFactor (1 : ℂ) G e).map (δ p) = 0 := by
  have h₁ : (G (.inl e)).map (δ p) = 0 := map_gen_of_ne hgen fun h' => h (by rw [← h']; rfl)
  have h₂ : (G (.inr e)).map (δ p) = 0 := map_gen_of_ne hgen fun h' => h (by rw [← h']; rfl)
  by_cases he : Q.s e = Q.t e
  · refine ⟨?_, ?_⟩
    · rw [sourceFactor, dif_pos he]
      exact congrArg (fun M : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) ℂ =>
        M.submatrix id (Fin.cast (congrArg d he))) h₁
    · rw [targetFactor, dif_pos he]
      exact congrArg (fun M : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) ℂ =>
        M.submatrix id (Fin.cast (congrArg d he.symm))) h₂
  · obtain ⟨X, D, hX, hD, ha, hb⟩ := exists_factors (1 : ℂ) G he
    have h₁ : X.map (δ p) = 0 := hX ▸ h₁
    have h₂ : D.map (δ p) = 0 := hD ▸ h₂
    rw [ha, hb, one_smul, one_smul, Matrix.map_add (δ p) (map_add _),
      Matrix.map_add (δ p) (map_add _), map_mul_derivative (hδ p), map_mul_derivative (hδ p), h₁,
      h₂]
    simp [map_one_derivative (hδ p)]

include hs ht in
omit [Fintype Q.I₀] in
/-- The moment matrices of an arrow do not depend on the entries of the others. -/
theorem map_classicalMoment_of_ne (v : Q.I₀) : (classicalMoment G e v).map (δ p) = 0 := by
  obtain ⟨h₁, h₂⟩ := map_factors_of_ne hδ hgen h
  have h₃ : (sourceFactor (1 : ℂ) G e)⁻¹.map (δ p) = 0 := by
    rw [map_inv_derivative (hδ p) (hs e), h₁]
    simp
  have h₄ : (targetFactor (1 : ℂ) G e)⁻¹.map (δ p) = 0 := by
    rw [map_inv_derivative (hδ p) (ht e), h₂]
    simp
  have ha : ∀ {x : Q.I₀} (h : x = v) {M : Matrix (Fin (d x)) (Fin (d x)) R}, M.map (δ p) = 0 →
      (atVertexMatrix h M).map (δ p) = 0 := fun h M hM => by
    subst h
    exact hM
  unfold classicalMoment arrowMoment
  split_ifs with h h'
  · simp only [map_mul_derivative (hδ p), ha _ h₁, ha _ h₂, ha _ h₃, ha _ h₄]
    simp
  · exact ha _ h₃
  · exact ha _ h₂
  · exact map_one_derivative (hδ p)

end Other

/-- A product over a list of arrows of their moment matrices. -/
def listMoment (G : Q.MatrixFamily d R) (l : List Q.I₁) (v : Q.I₀) :
    Matrix (Fin (d v)) (Fin (d v)) R :=
  (l.map fun e => classicalMoment G e v).prod

include hs ht in
omit [DecidableEq Q.I₁] [Fintype Q.I₀] in
theorem isUnit_listMoment (l : List Q.I₁) (v : Q.I₀) : IsUnit (listMoment G l v) := by
  induction l with
  | nil => exact isUnit_one
  | cons e l ih => exact (isUnit_classicalMoment hs ht e v).mul ih

include hδ hgen hs ht in
omit [Fintype Q.I₀] in
theorem map_listMoment_of_notMem {p : Q.Entry d} {l : List Q.I₁} (h : Sum.elim id id p.1 ∉ l)
    (v : Q.I₀) : (listMoment G l v).map (δ p) = 0 := by
  induction l with
  | nil => exact map_one_derivative (hδ p)
  | cons e l ih =>
    rw [List.mem_cons, not_or] at h
    have h₁ := map_classicalMoment_of_ne hδ hgen hs ht h.1 v
    have h₂ := ih h.2
    have h₃ : listMoment G (e :: l) v = classicalMoment G e v * listMoment G l v := rfl
    rw [h₃, map_mul_derivative (hδ p), h₁, h₂, Matrix.mul_zero, Matrix.zero_mul, add_zero]

omit [DecidableEq Q.I₁] [Fintype Q.I₀] in
include hs ht in
/-- Matrices that intertwine the arrows of a list commute with the product of their moment
matrices. -/
theorem commute_listMoment {l : List Q.I₁}
    (h : ∀ x : Q.I₁ ⊕ Q.I₁, Sum.elim id id x ∈ l →
      z (Q.doubledSource x) * (G x).map f = (G x).map f * z (Q.doubledTarget x)) (v : Q.I₀) :
    z v * (listMoment G l v).map f = (listMoment G l v).map f * z v := by
  induction l with
  | nil => simp [listMoment]
  | cons e l ih =>
    have h₁ : z v * (classicalMoment G e v).map f = (classicalMoment G e v).map f * z v := by
      rw [classicalMoment, map_arrowMoment]
      refine mul_arrowMoment (G := fun x => (G x).map f) (G' := fun x => (G x).map f) (T := z)
        (1 : ℂ) (h (.inl e) List.mem_cons_self) (h (.inr e) List.mem_cons_self) ?_ ?_ ?_ ?_ v
      · rw [← map_sourceFactor]
        exact map_mul_map_inv f (hs e)
      · rw [← map_targetFactor]
        exact map_mul_map_inv f (ht e)
      · rw [← map_sourceFactor]
        exact mul_eq_one_comm.1 (map_mul_map_inv f (hs e))
      · rw [← map_targetFactor]
        exact mul_eq_one_comm.1 (map_mul_map_inv f (ht e))
    have h₂ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h₃ : listMoment G (e :: l) v = classicalMoment G e v * listMoment G l v := rfl
    rw [h₃, Matrix.map_mul]
    exact mul_mul_eq_mul h₁ h₂

include hδ hgen hs ht in
/-- **The annihilator of the differential of the moment map**: if the trace pairing of `z` with the
logarithmic derivatives along the entries of the arrows of a list vanishes, then `z` intertwines
these arrows. -/
theorem intertwines_of_logPairing {l : List Q.I₁} (hl : l.Nodup)
    (h : ∀ p : Q.Entry d, Sum.elim id id p.1 ∈ l → logPairing f (δ p) z (listMoment G l) = 0)
    (x : Q.I₁ ⊕ Q.I₁) (hx : Sum.elim id id x ∈ l) :
    z (Q.doubledSource x) * (G x).map f = (G x).map f * z (Q.doubledTarget x) := by
  induction l generalizing x with
  | nil => exact absurd hx List.not_mem_nil
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.nodup_cons.1 hl
    have hm : ∀ p, logPairing f (δ p) z (listMoment G (e :: l)) =
        logPairing f (δ p) (fun v => (listMoment G l v).map f * z v * (listMoment G l v)⁻¹.map f)
          (classicalMoment G e) + logPairing f (δ p) z (listMoment G l) := fun p =>
      logPairing_mul (hδ p) (isUnit_classicalMoment hs ht e)
    have h0 : ∀ (p : Q.Entry d) z' (M : ∀ v, Matrix (Fin (d v)) (Fin (d v)) R),
        (∀ v, (M v).map (δ p) = 0) → logPairing f (δ p) z' M = 0 := fun p z' M hM =>
      Finset.sum_eq_zero fun v _ => by rw [hM, Matrix.mul_zero, Matrix.trace_zero]
    have ih' := ih hl fun p hp => by
      have h₁ := h p (List.mem_cons_of_mem _ hp)
      have hpe : Sum.elim id id p.1 ≠ e := fun h' => he (h' ▸ hp)
      rwa [hm, h0 p _ (classicalMoment G e) (map_classicalMoment_of_ne hδ hgen hs ht hpe),
        zero_add] at h₁
    have hz : (fun v => (listMoment G l v).map f * z v * (listMoment G l v)⁻¹.map f) = z := by
      funext v
      rw [← commute_listMoment hs ht ih' v, Matrix.mul_assoc,
        map_mul_map_inv f (isUnit_listMoment hs ht l v), Matrix.mul_one]
    have hp : ∀ p : Q.Entry d, Sum.elim id id p.1 = e →
        logPairing f (δ p) z (classicalMoment G e) = 0 := fun p hp => by
      have h₁ := h p (hp ▸ List.mem_cons_self)
      have hpl : Sum.elim id id p.1 ∉ l := fun h' => he (hp ▸ h')
      rwa [hm, h0 p _ (listMoment G l) (map_listMoment_of_notMem hδ hgen hs ht hpl), add_zero,
        hz] at h₁
    rcases List.mem_cons.1 hx with hx | hx
    · have h₁ : z (Q.doubledSource (.inl e)) * (G (.inl e)).map f =
            (G (.inl e)).map f * z (Q.doubledTarget (.inl e)) ∧
          z (Q.doubledSource (.inr e)) * (G (.inr e)).map f =
            (G (.inr e)).map f * z (Q.doubledTarget (.inr e)) := by
        by_cases hst : Q.s e = Q.t e
        · exact intertwines_of_loop hδ hgen (hs e) (ht e) hp hst
        · exact intertwines_of_edge hδ hgen (hs e) (ht e) hp hst
      rcases x with x | x
      · obtain rfl : x = e := hx
        exact h₁.1
      · obtain rfl : x = e := hx
        exact h₁.2
    · exact ih' x hx

include hδ hgen hs ht in
/-- **The annihilator of the differential of the moment map**: if the trace pairing of `z` with the
differential vanishes, then the products of `z` with the values are an endomorphism. -/
theorem intertwines_of_trace {l : List Q.I₁} (hl : l.Nodup) (hall : ∀ e, e ∈ l)
    (h : ∀ p, ∑ v, (z v * (listMoment G l v).map (δ p)).trace = 0) (x : Q.I₁ ⊕ Q.I₁) :
    z (Q.doubledSource x) * (listMoment G l (Q.doubledSource x)).map f * (G x).map f =
      (G x).map f * (z (Q.doubledTarget x) * (listMoment G l (Q.doubledTarget x)).map f) := by
  refine intertwines_of_logPairing (z := fun v => z v * (listMoment G l v).map f) hδ hgen hs ht hl
    (fun p _ => (Finset.sum_congr rfl fun v _ => ?_).trans (h p)) x (hall _)
  rw [Matrix.mul_assoc (z v), map_mul_map_inv f (isUnit_listMoment hs ht l v), Matrix.mul_one]

end FurtherProofs.QuiverAzumaya

end
