import Canon.Lemmas.StatementNotions.NahmPole.Regularity.HeightBound
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Window
import Canon.Published3.Gauge.EdgeBounded
import Canon.Published3.Gauge.NahmPoleField

/-!
# The Nahm pole and the bounds near the boundary

The proofs on the regularity of solutions with a Nahm pole use two notions of their own.

* `KapustinWitten.StatementNotions.poleForm t e` is the pole `y⁻¹ ∑ t_a e^a` of a coframe `e` of the
  four-manifold. If `e` is a product near the boundary, as it is in the proofs, this is the official
  `Published3.KapustinWitten.nahmPole` of the coframe of the boundary. A general coframe can have a
  component of `e^a` along `dy`, and then so has `poleForm`; the official pole has none.
* `KapustinWitten.StatementNotions.IsHeightBounded m s O f` gives a constant for the derivatives of
  each order. Where `y` is positive it is the official `Published3.KapustinWitten.IsEdgeBounded`.

## Main results

* `Published3.Links.NahmPole.poleForm_eq_nahmPole`
* `Published3.Links.NahmPole.exists_nahmPole_eq_poleForm` and
  `Published3.Links.NahmPole.exists_poleForm_eq_nahmPole`
* `Published3.Links.NahmPole.isEdgeBounded_iff` and
  `Published3.Links.NahmPole.isEdgeBounded_iff_of_subset`
-/

open KapustinWitten KapustinWitten.StatementNotions
open scoped ContDiff

namespace Published3.Links.NahmPole

section Pole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The pole of a coframe of the four-manifold whose first three forms have no component along `dy`
is the Nahm pole of the coframe that they form on the boundary. -/
theorem poleForm_eq_nahmPole (t : Fin 3 → 𝔸) {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    {e₀ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {z : Coord}
    (h : ∀ a b : Fin 3, e z a.castSucc b.castSucc = e₀ (Fin.init z) a b)
    (h' : ∀ a : Fin 3, e z a.castSucc 3 = 0) :
    poleForm t e z = Published3.KapustinWitten.nahmPole t e₀ z := by
  funext μ
  refine Fin.lastCases ?_ (fun b => ?_) μ
  · have h₃ : (Fin.last 3 : Fin 4) = 3 := rfl
    simp only [poleForm, KapustinWitten.nahmPole, Pi.smul_apply, Fin.snoc_last]
    simp [h₃, h']
  · simp only [poleForm, KapustinWitten.nahmPole, Pi.smul_apply, Fin.snoc_castSucc, h]

/-- In a window of the proofs the pole is the Nahm pole of a coframe of the boundary. -/
theorem exists_nahmPole_eq_poleForm {G : Submonoid 𝔸} {t : Fin 3 → 𝔸} {ε : ℝ} {Ω : Set Coord}
    {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → 𝔸}
    (h : IsPoleWindow G t ε Ω e A Φ) :
    ∃ e₀ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ z ∈ Ω, ∀ a b : Fin 3, e₀ (Fin.init z) a b = e z a.castSucc b.castSucc) ∧
        ∀ z ∈ Ω, poleForm t e z = Published3.KapustinWitten.nahmPole t e₀ z := by
  have key : ∀ x : Fin 3 → ℝ, ∃ m : Matrix (Fin 3) (Fin 3) ℝ,
      ∀ z ∈ Ω, Fin.init z = x → ∀ a b : Fin 3, m a b = e z a.castSucc b.castSucc := by
    intro x
    by_cases hx : ∃ z ∈ Ω, Fin.init z = x
    · obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨fun a b => e z a.castSucc b.castSucc, fun w hw hwz a b => by
        rw [h.tangential w hw z hz hwz]⟩
    · exact ⟨0, fun z hz hzx => (hx ⟨z, hz, hzx⟩).elim⟩
  choose e₀ he₀ using key
  refine ⟨e₀, fun z hz => he₀ _ z hz rfl, fun z hz => ?_⟩
  exact poleForm_eq_nahmPole t (fun a b => (he₀ _ z hz rfl a b).symm)
    fun a => ((h.product z hz).2 a).1

/-- Every Nahm pole is the pole of a product coframe of the four-manifold. -/
theorem exists_poleForm_eq_nahmPole (t : Fin 3 → 𝔸)
    (e₀ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ e : Coord → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ z, e z 3 3 = 1 ∧ ∀ a : Fin 3, e z a.castSucc 3 = 0 ∧ e z 3 a.castSucc = 0) ∧
        poleForm t e = Published3.KapustinWitten.nahmPole t e₀ := by
  have h₃ : (3 : Fin 4) = Fin.last 3 := rfl
  refine ⟨fun z => Fin.snoc (fun a => Fin.snoc (e₀ (Fin.init z) a) 0) (Fin.snoc 0 1),
    fun z => ⟨?_, fun a => ⟨?_, ?_⟩⟩, funext fun z => ?_⟩
  · simp only [h₃, Fin.snoc_last]
  · simp only [h₃, Fin.snoc_last, Fin.snoc_castSucc]
  · simp only [h₃, Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply]
  · refine poleForm_eq_nahmPole t (fun a b => ?_) fun a => ?_
    · simp only [Fin.snoc_castSucc]
    · simp only [h₃, Fin.snoc_last, Fin.snoc_castSucc]

end Pole

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the part of an open set where `y > 0` the two bounds are the same. -/
theorem isEdgeBounded_iff {m : ℕ} {s : ℝ} {S : Set Coord} {f : Coord → E}
    (hS : IsOpen (S ∩ upperPart)) :
    Published3.KapustinWitten.IsEdgeBounded m s S f ↔ IsHeightBounded m s (S ∩ upperPart) f := by
  have hD (k : ℕ) {z : Coord} (hz : z ∈ S ∩ upperPart) :
      iteratedFDerivWithin ℝ k f (S ∩ upperPart) z = iteratedFDeriv ℝ k f z :=
    iteratedFDerivWithin_of_isOpen k hS hz
  refine and_congr Iff.rfl ⟨fun ⟨C, hC⟩ k hk => ⟨C, fun z hz => ?_⟩, fun h => ?_⟩
  · rw [hD k hz]
    exact hC k hk z hz.1 hz.2
  · choose! C hC using h
    refine ⟨∑ k ∈ Finset.range (m + 1), |C k|, fun k hk z hz hz' => ?_⟩
    have := hC k hk z ⟨hz, hz'⟩
    rw [hD k ⟨hz, hz'⟩] at this
    refine this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_)
      (Real.rpow_nonneg (le_of_lt hz') _))
    exact Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- On an open set where `y > 0` the two bounds are the same. -/
theorem isEdgeBounded_iff_of_subset {m : ℕ} {s : ℝ} {O : Set Coord} {f : Coord → E}
    (hO : IsOpen O) (h : O ⊆ upperPart) :
    Published3.KapustinWitten.IsEdgeBounded m s O f ↔ IsHeightBounded m s O f := by
  have := Set.inter_eq_left.2 h
  rw [isEdgeBounded_iff (by rwa [this]), this]

end Bounds

end Published3.Links.NahmPole
