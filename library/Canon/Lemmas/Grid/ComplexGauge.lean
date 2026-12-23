/-
The grid complexes of two sign assignments are isomorphic.
-/
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.Gauge

/-!
# Changing the sign assignment of the grid complex

Two sign assignments `S₁`, `S₂` differ by a gauge `f` (`Grid.SignAssignment.exists_gauge`), and
multiplying every grid state `x` by the sign `f x` is an automorphism `Grid.Diagram.signEquiv` of
the grid complex that intertwines the differentials of `S₁` and `S₂` and preserves the Maslov
grading and the Alexander filtration (`Grid.Diagram.exists_linearEquiv_differential`). This is
the second half of Proposition 4.20 of Manolescu, Ozsváth, Szabó and Thurston.
-/

namespace Grid

namespace Diagram

open MvPolynomial

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-- Multiplying every grid state `x` by the sign `f x` is an involution of the grid complex. -/
theorem involutive_linearCombination_sign (n : ℕ) (k : Type*) [CommRing k]
    (f : Equiv.Perm (Fin n) → ℤˣ) :
    Function.Involutive (Finsupp.linearCombination (MvPolynomial (Fin n) k) fun x =>
      Finsupp.single x (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)) := by
  intro c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single x p =>
    rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
      Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_assoc,
      ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one,
      mul_one]

/-- The automorphism of the grid complex multiplying every grid state `x` by the sign `f x`. -/
noncomputable def signEquiv (n : ℕ) (k : Type*) [CommRing k] (f : Equiv.Perm (Fin n) → ℤˣ) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  LinearEquiv.ofInvolutive _ (involutive_linearCombination_sign n k f)

variable {k}

/-- The value of `signEquiv` on a multiple of a grid state. -/
theorem signEquiv_single (f : Equiv.Perm (Fin n) → ℤˣ) (x : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) k) :
    signEquiv n k f (Finsupp.single x p) =
      Finsupp.single x (p * (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)) := by
  change Finsupp.linearCombination (MvPolynomial (Fin n) k) (fun x =>
    Finsupp.single x (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)) (Finsupp.single x p) = _
  rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- `signEquiv` is an involution. -/
theorem signEquiv_signEquiv (f : Equiv.Perm (Fin n) → ℤˣ)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    signEquiv n k f (signEquiv n k f c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single x p =>
    rw [signEquiv_single, signEquiv_single, mul_assoc, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, Int.cast_one, mul_one]

/-- If the signs `S₁` and `S₂` differ by the gauge `f`, then `signEquiv f` intertwines the two
differentials. -/
theorem signEquiv_differential {S₁ S₂ : EmptyRectB n → ℤˣ} {f : Equiv.Perm (Fin n) → ℤˣ}
    (h : ∀ r : EmptyRectB n, S₁ r = f r.src * f r.tgt * S₂ r)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    signEquiv n k f (G.differential k S₁ c) = G.differential k S₂ (signEquiv n k f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single x p =>
    rw [differential_single, signEquiv_single, differential_single, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    rw [signEquiv_single]
    congr 1
    have h1 : S₁ r * f r.tgt = f x * S₂ r := by
      rw [h r, hx, mul_right_comm (f x * f r.tgt), mul_assoc (f x), Int.units_mul_self, mul_one]
    have h2 : ((((S₁ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
        (((f r.tgt : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)) =
        (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
          (((S₂ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) := by
      rw [← Int.cast_mul, ← Units.val_mul, h1, Units.val_mul, Int.cast_mul]
    calc p * ((((S₁ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) * G.chainMonomial k r.rect.chain) *
          (((f r.tgt : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)
        = p * (((((S₁ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
            (((f r.tgt : ℤˣ) : ℤ) : MvPolynomial (Fin n) k)) *
              G.chainMonomial k r.rect.chain) := by ring
      _ = p * (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
            ((((S₂ r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) * G.chainMonomial k r.rect.chain) := by
          rw [h2]; ring

/-- `signEquiv` maps every Maslov piece into itself. -/
theorem signEquiv_mem_maslovPiece (f : Equiv.Perm (Fin n) → ℤˣ) {d : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.maslovPiece k d) :
    signEquiv n k f c ∈ G.maslovPiece k d := by
  unfold maslovPiece at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hd, rfl⟩ := hc
    have h1 : signEquiv n k f (Finsupp.single x (monomial m (1 : k))) =
        (((f x : ℤˣ) : ℤ) : k) • Finsupp.single x (monomial m (1 : k)) := by
      rw [signEquiv_single, Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one,
        show (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) = C (((f x : ℤˣ) : ℤ) : k) by simp,
        mul_comm, C_mul_monomial, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, m, hd, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a c _ hc =>
    change (signEquiv n k f).toLinearMap (a • c) ∈ _
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ _ hc

/-- `signEquiv` maps every level of the Alexander filtration into itself. -/
theorem signEquiv_mem_alexanderFiltration (f : Equiv.Perm (Fin n) → ℤˣ) {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.alexanderFiltration k s) :
    signEquiv n k f c ∈ G.alexanderFiltration k s := by
  unfold alexanderFiltration at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    have h1 : signEquiv n k f (Finsupp.single x (monomial m (1 : k))) =
        (((f x : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) • Finsupp.single x (monomial m (1 : k)) := by
      rw [signEquiv_single, Finsupp.smul_single, smul_eq_mul, mul_comm]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, m, hm, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a c _ hc => rw [map_smul]; exact Submodule.smul_mem _ _ hc

/-- **The grid complexes of two sign assignments are isomorphic** (second half of
Proposition 4.20 of Manolescu, Ozsváth, Szabó and Thurston), over any ring of coefficients:
there is an automorphism of the module that intertwines the two differentials and maps every
Maslov piece and every level of the Alexander filtration onto itself. -/
theorem exists_linearEquiv_differential (S₁ S₂ : SignAssignment n) :
    ∃ e : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[MvPolynomial (Fin n) k]
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      (∀ c, e (G.differential k S₁.sign c) = G.differential k S₂.sign (e c)) ∧
      (∀ (d : ℤ) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
        e c ∈ G.maslovPiece k d ↔ c ∈ G.maslovPiece k d) ∧
      ∀ (s : G.Component → ℚ) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
        e c ∈ G.alexanderFiltration k s ↔ c ∈ G.alexanderFiltration k s := by
  obtain ⟨f, hf⟩ := S₁.exists_gauge S₂
  refine ⟨signEquiv n k f, G.signEquiv_differential hf, fun d c => ⟨fun h => ?_,
    G.signEquiv_mem_maslovPiece f⟩, fun s c => ⟨fun h => ?_,
    G.signEquiv_mem_alexanderFiltration f⟩⟩
  · rw [← signEquiv_signEquiv f c]
    exact G.signEquiv_mem_maslovPiece f h
  · rw [← signEquiv_signEquiv f c]
    exact G.signEquiv_mem_alexanderFiltration f h

end Diagram

end Grid
