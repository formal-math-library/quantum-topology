import Canon.Anyon.Basic
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Braiding

/-!
# The hexagon equation for 6j-symbols

Some proofs use the single hexagon equation `Canon.FusionSymbols.Hexagon` for invertible scalars on
multiplicity-free fusion rules, over any commutative ring. The official notion `Anyon.Hexagon`, for
finitely many labels and complex scalars, asks for both hexagon equations and for invertible
exchanges of the two factors. So it says that the fusion rules are commutative and that the equation
of the proofs holds for the scalars and for the scalars of the inverse exchange.

## Main results

* `Published3.Links.HexagonEquation.hexagon_iff`: the two hexagon equations for invertible scalars.
* `Published3.Links.HexagonEquation.hexagon_iff_exists`: all solutions of the official equations.
-/

namespace Published3.Links.HexagonEquation

variable {L : Type*} [Fintype L] (S : Canon.FusionSymbols ℂ L)
  [∀ a b c : L, Decidable (c ∈ S.fusion a b)]

/-- The first official hexagon equation is the hexagon equation of the proofs. -/
theorem forall_eq_sum_iff_hexagon (R : L → L → L → ℂˣ) :
    (∀ x y z u p q : L, p ∈ S.fusion x y → u ∈ S.fusion p z → q ∈ S.fusion z x →
      u ∈ S.fusion y q → (R x z q : ℂ) * S.F y x z u p q * R x y p =
        ∑ r : L, if r ∈ S.fusion y z ∧ u ∈ S.fusion x r then
          S.F y z x u r q * R x r u * S.F x y z u p r else 0) ↔ S.Hexagon R := by
  classical
  have h (x y z u p q : L) : (∑ r : L, if r ∈ S.fusion y z ∧ u ∈ S.fusion x r then
      S.F y z x u r q * (R x r u : ℂ) * S.F x y z u p r else 0) =
      ∑ r ∈ S.fusion y z, S.F x y z u p r * R x r u * S.F y z x u r q := by
    rw [← Finset.sum_filter_add_sum_filter_not (S.fusion y z) fun r => u ∈ S.fusion x r,
      Finset.sum_eq_zero (s := {r ∈ S.fusion y z | ¬ u ∈ S.fusion x r}) fun r hr => by
        rw [S.F_eq_zero x y z u p r fun h => (Finset.mem_filter.1 hr).2 h.2.2.2, zero_mul,
          zero_mul], add_zero, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext; simp) fun r _ => by ring
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => forall_congr' fun u =>
    forall_congr' fun p => forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [h, eq_comm, show (R x z q : ℂ) * S.F y x z u p q * R x y p =
    R x y p * S.F y x z u p q * R x z q by ring]

/-- **The hexagon equations.** For complex 6j-symbols on finitely many labels and invertible scalars
`R`, the official hexagon equations say that the fusion rules are commutative and that the hexagon
equation of the proofs holds for `R` and for the scalars of the inverse exchange. -/
theorem hexagon_iff (R : L → L → L → ℂˣ) :
    Anyon.Hexagon (fun a b c => c ∈ S.fusion a b) S.F (fun a b c => R a b c) ↔
      (∀ a b, S.fusion a b = S.fusion b a) ∧ S.Hexagon R ∧
        S.Hexagon fun a b c => (R b a c)⁻¹ := by
  rw [← forall_eq_sum_iff_hexagon, ← forall_eq_sum_iff_hexagon]
  simp only [Units.val_inv_eq_inv_val]
  refine and_congr ⟨fun h a b => Finset.Subset.antisymm (fun c hc => (h a b c hc).1)
    fun c hc => (h b a c hc).1, fun h a b c hc => ⟨(h a b).subset hc, Units.ne_zero _⟩⟩ Iff.rfl

/-- The official hexagon equations involve the scalars at allowed triples of labels only. -/
theorem hexagon_congr {R R' : L → L → L → ℂ} (hR : ∀ a b c, c ∈ S.fusion a b → R a b c = R' a b c)
    (h : Anyon.Hexagon (fun a b c => c ∈ S.fusion a b) S.F R) :
    Anyon.Hexagon (fun a b c => c ∈ S.fusion a b) S.F R' := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hc {a b c : L} (h : c ∈ S.fusion a b) : c ∈ S.fusion b a := (h₁ a b c h).1
  refine ⟨fun a b c h => ⟨hc h, hR a b c h ▸ (h₁ a b c h).2⟩, fun x y z u p q hp hu hq hu' => ?_,
    fun x y z u p q hp hu hq hu' => ?_⟩
  · rw [← hR _ _ _ (hc hq), ← hR _ _ _ hp, h₂ x y z u p q hp hu hq hu']
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [hR _ _ _ h.2]
    · rfl
  · rw [← hR _ _ _ hq, ← hR _ _ _ (hc hp), h₃ x y z u p q hp hu hq hu']
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [hR _ _ _ (hc h.2)]
    · rfl

/-- **All solutions of the hexagon equations.** Complex scalars `R` solve the official hexagon
equations exactly when the fusion rules are commutative and `R` agrees, at the allowed triples of
labels, with invertible scalars that solve the equation of the proofs together with the scalars of
the inverse exchange. -/
theorem hexagon_iff_exists (R : L → L → L → ℂ) :
    Anyon.Hexagon (fun a b c => c ∈ S.fusion a b) S.F R ↔
      (∀ a b, S.fusion a b = S.fusion b a) ∧ ∃ R' : L → L → L → ℂˣ,
        (∀ a b c, c ∈ S.fusion a b → R a b c = R' a b c) ∧ S.Hexagon R' ∧
          S.Hexagon fun a b c => (R' b a c)⁻¹ := by
  classical
  refine ⟨fun h => ?_, fun ⟨hc, R', hR, h⟩ =>
    hexagon_congr S (fun a b c hab => (hR a b c hab).symm) ((hexagon_iff S R').2 ⟨hc, h⟩)⟩
  let R' (a b c : L) : ℂˣ := if hR : R a b c = 0 then 1 else Units.mk0 _ hR
  have hR (a b c : L) (hab : c ∈ S.fusion a b) : R a b c = R' a b c := by
    simp [R', (h.1 a b c hab).2]
  have h' := (hexagon_iff S R').1 (hexagon_congr S hR h)
  exact ⟨h'.1, R', hR, h'.2⟩

end Published3.Links.HexagonEquation
