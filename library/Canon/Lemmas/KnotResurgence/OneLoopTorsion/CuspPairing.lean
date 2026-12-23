/-
The intersection pairing of cycles on the cusps.
-/
import Canon.Lemmas.ThreeDIndex.PeripheralRank
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Lemmas.ThreeDIndex.SideFlux
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The intersection pairing on the cusp tori

For two cycles of the dual cell structures of the cusp triangulations the sum over the triangles
of the cross products of their fluxes is twice their intersection number.  If the first is the
difference of a potential at the corners, the pairing is a sum of the second over the potential;
so it vanishes on boundaries, is an integer on integral cycles, and takes a value `±1` on a basis
of the homology of a torus cusp.

## Main results

* `TuraevViro.GluedTetrahedra.cuspPairing_eq_sum`: the pairing through a potential.
* `TuraevViro.GluedTetrahedra.cuspPairing_basis`: the pairing of a basis of a torus cusp is `±1`.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A 1-cycle on the cusps with coefficients in a ring: fluxes out of the triangles through
their sides, opposite at glued sides and with sum zero in every triangle. -/
structure IsCuspCycle {R : Type*} [AddCommGroup R] (φ : T.Tet → Fin 4 → Fin 4 → R) : Prop where
  apply_self : ∀ t a, φ t a a = 0
  glue : ∀ t a b, a ≠ b →
    φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ t a b
  sum_eq_zero : ∀ t a, ∑ b, φ t a b = 0

/-- The pairing of two fluxes on the cusps: one sixth of the sum over the wedges of the cross
products of the fluxes through two neighbouring sides of a triangle. -/
def cuspPairing (φ ψ : T.Tet → Fin 4 → Fin 4 → ℂ) : ℂ :=
  (∑ t, ∑ π : Perm (Fin 4) with Perm.sign π = 1,
    (φ t (π 0) (π 1) * ψ t (π 0) (π 2) - φ t (π 0) (π 2) * ψ t (π 0) (π 1))) / 6

/-- The complex flux of an integral one. -/
def complexFlux (φ : T.Tet → Fin 4 → Fin 4 → ℤ) : T.Tet → Fin 4 → Fin 4 → ℂ :=
  fun t a b => (φ t a b : ℂ)

/-- The weight of a vertex of the cusps at the corners. -/
def cornerWeight {R : Type*} [Zero R] (u : T.CuspVertex → R) (t : T.Tet) (a c : Fin 4) : R :=
  if h : a ≠ c then u (T.vertexAt ⟨(t, a, c), h⟩) else 0

variable {T}

theorem IsCuspCycle.map {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (h : T.IsCuspCycle φ) :
    T.IsCuspCycle (T.complexFlux φ) :=
  ⟨fun t a => by simp [complexFlux, h.apply_self], fun t a b hab => by
    simp [complexFlux, h.glue t a b hab], fun t a => by
    simp only [complexFlux, ← Int.cast_sum, h.sum_eq_zero, Int.cast_zero]⟩

/-- A cycle on one cusp is a cycle on the cusps. -/
theorem isCuspCycle_of_mem {h : T.Cusp} {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.cuspCycles h) : T.IsCuspCycle φ := by
  obtain ⟨⟨h₁, hoff, h₃⟩, hs⟩ := hφ
  have h₂ : ∀ t a, ∑ b, φ t a b = 0 := fun t a => by
    by_cases ha : T.cuspAt t a = h
    · exact congrFun hs ⟨(t, a), ha⟩
    · exact sum_eq_zero fun b _ => hoff t a ha b
  refine ⟨h₁, fun t a b hab => ?_, h₂⟩
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact h₃ f a hab
  · have ha : (T.perm f).symm a ≠ (T.side (f, false)).2 := fun e => hab (by
      rw [← T.perm_apex f, ← e, Equiv.apply_symm_apply])
    rw [neighbourSide_side_true, gluingPerm_side_true]
    have := h₃ f _ ha
    rw [Equiv.apply_symm_apply] at this
    rw [this, neg_neg]

/-- A cycle on one cusp vanishes off it. -/
theorem eq_zero_of_mem_cuspCycles {h : T.Cusp} {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.cuspCycles h) {t : T.Tet} {a : Fin 4} (ha : T.cuspAt t a ≠ h) (b : Fin 4) :
    φ t a b = 0 :=
  hφ.1.2.1 t a ha b

/-- A flux on one cusp with vanishing sums in the triangles is a cycle on it. -/
theorem mem_cuspCycles_of_face {h : T.Cusp} {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (h₁ : ∀ t a, φ t a a = 0) (h₂ : ∀ t a, ∑ b, φ t a b = 0)
    (h₃ : ∀ f a, a ≠ (T.side (f, false)).2 →
      φ (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        -φ (T.side (f, false)).1 a (T.side (f, false)).2)
    (hoff : ∀ t a, T.cuspAt t a ≠ h → ∀ b, φ t a b = 0) : φ ∈ T.cuspCycles h :=
  ⟨⟨h₁, hoff, h₃⟩, funext fun x => h₂ _ _⟩

/-- The sum over all sides of triangles of a quantity that changes sign across glued sides
vanishes. -/
theorem sum_eq_zero_of_glue {R : Type*} [Field R] [CharZero R]
    (F : T.Tet → Fin 4 → Fin 4 → R) (h0 : ∀ t a, F t a a = 0)
    (hg : ∀ t a b, a ≠ b →
      F (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -F t a b) :
    ∑ t, ∑ a, ∑ b, F t a b = 0 := by
  let σ : T.Tet × Fin 4 × Fin 4 → T.Tet × Fin 4 × Fin 4 := fun x =>
    ((T.neighbourSide x.1 x.2.2).1, T.gluingPerm x.1 x.2.2 x.2.1,
      (T.neighbourSide x.1 x.2.2).2)
  have hσ : Function.Involutive σ := fun ⟨t, a, b⟩ => by
    simp [σ, neighbourSide_neighbourSide, gluingPerm_neighbourSide]
  have key : ∀ x : T.Tet × Fin 4 × Fin 4,
      F (σ x).1 (σ x).2.1 (σ x).2.2 = -F x.1 x.2.1 x.2.2 := by
    rintro ⟨t, a, b⟩
    by_cases hab : a = b
    · subst hab
      simp [σ, gluingPerm_apply_self, h0]
    · exact hg t a b hab
  have e : ∑ x : T.Tet × Fin 4 × Fin 4, F x.1 x.2.1 x.2.2 =
      -∑ x : T.Tet × Fin 4 × Fin 4, F x.1 x.2.1 x.2.2 := by
    conv_lhs => rw [← Equiv.sum_comp (hσ.toPerm σ)]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => key x
  have h2 : ∑ x : T.Tet × Fin 4 × Fin 4, F x.1 x.2.1 x.2.2 = 0 := by linear_combination e / 2
  simpa only [Fintype.sum_prod_type] using h2

/-- The pairing is alternating. -/
theorem cuspPairing_self (φ : T.Tet → Fin 4 → Fin 4 → ℂ) : T.cuspPairing φ φ = 0 := by
  simp [cuspPairing, mul_comm]

/-- The pairing is antisymmetric. -/
theorem cuspPairing_swap (φ ψ : T.Tet → Fin 4 → Fin 4 → ℂ) :
    T.cuspPairing ψ φ = -T.cuspPairing φ ψ := by
  simp only [cuspPairing, ← neg_div, ← sum_neg_distrib]
  refine congrArg (· / (6 : ℂ)) (sum_congr rfl fun t _ => sum_congr rfl fun π _ => ?_)
  ring

theorem cuspPairing_add_right (φ ψ χ : T.Tet → Fin 4 → Fin 4 → ℂ) :
    T.cuspPairing φ (ψ + χ) = T.cuspPairing φ ψ + T.cuspPairing φ χ := by
  simp only [cuspPairing, Pi.add_apply, ← add_div, ← sum_add_distrib]
  refine congrArg (· / (6 : ℂ)) (sum_congr rfl fun t _ => sum_congr rfl fun π _ => ?_)
  ring

theorem cuspPairing_smul_right (φ ψ : T.Tet → Fin 4 → Fin 4 → ℂ) (c : ℂ) :
    T.cuspPairing φ (c • ψ) = c * T.cuspPairing φ ψ := by
  simp only [cuspPairing, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, mul_sum]
  refine congrArg (· / (6 : ℂ)) (sum_congr rfl fun t _ => sum_congr rfl fun π _ => ?_)
  ring

theorem cuspPairing_add_left (φ ψ χ : T.Tet → Fin 4 → Fin 4 → ℂ) :
    T.cuspPairing (φ + ψ) χ = T.cuspPairing φ χ + T.cuspPairing ψ χ := by
  rw [cuspPairing_swap χ, cuspPairing_add_right, neg_add, ← cuspPairing_swap, ← cuspPairing_swap]

theorem cuspPairing_smul_left (φ ψ : T.Tet → Fin 4 → Fin 4 → ℂ) (c : ℂ) :
    T.cuspPairing (c • φ) ψ = c * T.cuspPairing φ ψ := by
  rw [cuspPairing_swap ψ, cuspPairing_smul_right, cuspPairing_swap φ ψ]
  ring

theorem card_even_start : ∀ a : Fin 4,
    #{π : Perm (Fin 4) | Perm.sign π = 1 ∧ π 0 = a} = 3 := by
  decide +kernel

/-- The pairing with a flux that is the difference of a potential at the corners. -/
theorem cuspPairing_eq_sum {φ ψ g : T.Tet → Fin 4 → Fin 4 → ℂ}
    (hg : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
      φ t (π 0) (π 1) = g t (π 0) (π 3) - g t (π 0) (π 2))
    (hψ : T.IsCuspCycle ψ) :
    T.cuspPairing φ ψ = -(∑ t, ∑ a, ∑ b, ψ t a b * g t a b) / 2 := by
  have hterm : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
      φ t (π 0) (π 1) * ψ t (π 0) (π 2) - φ t (π 0) (π 2) * ψ t (π 0) (π 1) =
        -∑ b, ψ t (π 0) b * g t (π 0) b := by
    intro t π hπ
    have h2 : Perm.sign (π * (swap 1 2 * swap 2 3)) = 1 := by
      rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide),
        Perm.sign_swap (by decide)]
      rfl
    have e1 := hg t π hπ
    have e2 := hg t _ h2
    simp only [Perm.mul_apply, show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0 by decide,
      show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1 by decide] at e2
    have hs := hψ.sum_eq_zero t (π 0)
    rw [← Equiv.sum_comp π, Fin.sum_univ_four, hψ.apply_self] at hs
    rw [e1, e2, ← Equiv.sum_comp π, Fin.sum_univ_four, hψ.apply_self]
    linear_combination (g t (π 0) (π 3)) * hs
  have hfib : ∀ t, ∑ π : Perm (Fin 4) with Perm.sign π = 1,
      (φ t (π 0) (π 1) * ψ t (π 0) (π 2) - φ t (π 0) (π 2) * ψ t (π 0) (π 1)) =
        -(3 * ∑ a, ∑ b, ψ t a b * g t a b) := by
    intro t
    rw [sum_congr rfl fun π hπ => hterm t π (mem_filter.1 hπ).2, sum_neg_distrib,
      ← sum_fiberwise_of_maps_to (g := fun π : Perm (Fin 4) => π 0) (t := univ)
        (fun _ _ => mem_univ _), mul_sum]
    refine congrArg Neg.neg (sum_congr rfl fun a _ => ?_)
    rw [sum_congr rfl (g := fun _ => ∑ b, ψ t a b * g t a b) fun π hπ => by
      rw [(mem_filter.1 hπ).2], sum_const, filter_filter, card_even_start, nsmul_eq_mul]
    norm_num
  rw [cuspPairing, sum_congr rfl fun t _ => hfib t, sum_neg_distrib, ← mul_sum]
  ring

/-- A vertex weight has equal values at glued corners. -/
theorem cornerWeight_glue {R : Type*} [Zero R] (u : T.CuspVertex → R) (t : T.Tet) {a b c : Fin 4}
    (hab : a ≠ b) (hcb : c ≠ b) :
    T.cornerWeight u (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c) =
      T.cornerWeight u t a c := by
  by_cases hac : a = c
  · simp [cornerWeight, hac]
  · rw [cornerWeight, cornerWeight, dif_pos hac, dif_pos ((T.gluingPerm t b).injective.ne hac)]
    exact congrArg u (vertexAt_gluingPerm t b a c hab hcb hac).symm

/-- A cycle sums to zero against vertex weights. -/
theorem sum_mul_cornerWeight {ψ : T.Tet → Fin 4 → Fin 4 → ℂ} (hψ : T.IsCuspCycle ψ)
    (u : T.CuspVertex → ℂ) : ∑ t, ∑ a, ∑ b, ψ t a b * T.cornerWeight u t a b = 0 := by
  let rest (t : T.Tet) (a b : Fin 4) : ℂ := ∑ x ∈ (univ.erase a).erase b, T.cornerWeight u t a x
  have hzero := sum_eq_zero_of_glue (T := T) (fun t a b => ψ t a b * rest t a b)
    (fun t a => by simp [hψ.apply_self]) fun t a b hab => by
      rw [hψ.glue t a b hab]
      have hset : ((univ.erase (T.gluingPerm t b a)).erase (T.neighbourSide t b).2) =
          ((univ.erase a).erase b).map (T.gluingPerm t b).toEmbedding := by
        simp [Finset.map_erase, gluingPerm_apply_self]
      simp only [rest, hset, Finset.sum_map, Equiv.coe_toEmbedding]
      rw [sum_congr rfl fun x hx => ?_, neg_mul]
      simp only [mem_erase] at hx
      exact cornerWeight_glue u t hab hx.1
  have key : ∀ t a, ∑ b, ψ t a b * T.cornerWeight u t a b = -∑ b, ψ t a b * rest t a b := by
    intro t a
    have : ∀ b, ψ t a b * rest t a b =
        ψ t a b * (∑ x ∈ univ.erase a, T.cornerWeight u t a x) -
          ψ t a b * T.cornerWeight u t a b := by
      intro b
      by_cases hab : b = a
      · subst hab; simp [hψ.apply_self]
      · rw [← mul_sub]
        refine congrArg _ ?_
        rw [← sum_erase_add (univ.erase a) _ (mem_erase.2 ⟨hab, mem_univ b⟩)]
        simp [rest]
    rw [sum_congr rfl fun b _ => this b, sum_sub_distrib, ← sum_mul, hψ.sum_eq_zero, zero_mul,
      zero_sub, neg_neg]
  rw [sum_congr rfl fun t _ => sum_congr rfl fun a _ => key t a]
  simp only [sum_neg_distrib]
  rw [hzero, neg_zero]

/-- The boundary of vertex weights is orthogonal to all cycles. -/
theorem cuspPairing_boundary {ψ : T.Tet → Fin 4 → Fin 4 → ℂ} (hψ : T.IsCuspCycle ψ)
    (u : T.CuspVertex → ℂ) {φ : T.Tet → Fin 4 → Fin 4 → ℂ}
    (hφ : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 → φ t (π 0) (π 1) =
      T.cornerWeight u t (π 0) (π 2) - T.cornerWeight u t (π 0) (π 3)) :
    T.cuspPairing φ ψ = 0 := by
  rw [cuspPairing_eq_sum (g := fun t a b => -T.cornerWeight u t a b) (fun t π hπ => by
    rw [hφ t π hπ]; ring) hψ]
  simp [mul_neg, sum_neg_distrib, sum_mul_cornerWeight hψ u]

/-- A cycle is the difference of an integral potential at the corners. -/
theorem exists_potential {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : T.IsCuspCycle φ) :
    ∃ g : T.Tet → Fin 4 → Fin 4 → ℤ, ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
      φ t (π 0) (π 1) = g t (π 0) (π 3) - g t (π 0) (π 2) := by
  choose ρ hρ h0 using fun a : Fin 4 => (show ∃ ρ : Perm (Fin 4), Perm.sign ρ = 1 ∧ ρ 0 = a by
    obtain ⟨ρ, h, h', -⟩ := exists_even_ordering a (a + 1) (by revert a; decide)
    exact ⟨ρ, h, h'⟩)
  refine ⟨fun t a x => if x = ρ a 2 then φ t a (ρ a 3)
    else if x = ρ a 3 then -φ t a (ρ a 2) else 0, fun t π hπ => ?_⟩
  have hs := hφ.sum_eq_zero t (π 0)
  rw [← Equiv.sum_comp (ρ (π 0)), Fin.sum_univ_four] at hs
  have hcyc : ∀ σ τ : Perm (Fin 4), Perm.sign σ = 1 → Perm.sign τ = 1 → σ 0 = τ 0 →
      (σ 1 = τ 1 ∧ σ 2 = τ 2 ∧ σ 3 = τ 3) ∨ (σ 1 = τ 2 ∧ σ 2 = τ 3 ∧ σ 3 = τ 1) ∨
        (σ 1 = τ 3 ∧ σ 2 = τ 1 ∧ σ 3 = τ 2) := by decide +kernel
  have hne : ∀ {i j : Fin 4}, i ≠ j → ρ (π 0) i ≠ ρ (π 0) j := fun h => (ρ _).injective.ne h
  rw [h0, hφ.apply_self, zero_add] at hs
  rcases hcyc π (ρ (π 0)) hπ (hρ _) (h0 _).symm with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [e1, e2, e3]
    simp only [hne (i := 3) (j := 2) (by decide), if_true, if_false]
    omega
  · rw [e1, e2, e3]
    simp only [hne (i := 1) (j := 2) (by decide), hne (i := 1) (j := 3) (by decide),
      hne (i := 3) (j := 2) (by decide), if_true, if_false]
    omega
  · rw [e1, e2, e3]
    simp only [hne (i := 1) (j := 2) (by decide), hne (i := 1) (j := 3) (by decide),
      if_true, if_false]
    omega

/-- The jumps of a potential across the faces: the pairing with a cycle is an integral sum. -/
theorem exists_jump (hO : T.IsOrientedIdeal) {φ g : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : T.IsCuspCycle φ)
    (hg : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
      φ t (π 0) (π 1) = g t (π 0) (π 3) - g t (π 0) (π 2)) :
    ∃ d : T.Face → Fin 4 → ℤ,
      (∀ f a x, a ≠ (T.side (f, false)).2 → x ≠ (T.side (f, false)).2 → x ≠ a →
        g (T.side (f, false)).1 a x - g (T.side (f, true)).1 (T.perm f a) (T.perm f x) = d f a) ∧
      ∀ ψ : T.Tet → Fin 4 → Fin 4 → ℤ, T.IsCuspCycle ψ →
        T.cuspPairing (T.complexFlux φ) (T.complexFlux ψ) =
          ((∑ f, ∑ a, ψ (T.side (f, false)).1 a (T.side (f, false)).2 * d f a : ℤ) : ℂ) := by
  classical
  have hagree : ∀ f a, ∃ d : ℤ, a ≠ (T.side (f, false)).2 → ∀ x, x ≠ (T.side (f, false)).2 →
      x ≠ a →
      g (T.side (f, false)).1 a x - g (T.side (f, true)).1 (T.perm f a) (T.perm f x) = d := by
    intro f a
    by_cases ha : a = (T.side (f, false)).2
    · exact ⟨0, fun h => (h ha).elim⟩
    obtain ⟨π, hπ, h0, h1⟩ := exists_even_ordering a _ ha
    refine ⟨g (T.side (f, false)).1 a (π 2) - g (T.side (f, true)).1 (T.perm f a)
      (T.perm f (π 2)), fun _ x hx hxa => ?_⟩
    obtain ⟨i, rfl⟩ := π.surjective x
    fin_cases i
    · exact absurd h0 hxa
    · exact absurd h1 hx
    · rfl
    · have hσ : Perm.sign (T.perm f * π * swap 2 3) = 1 := by
        rw [Perm.sign_mul, Perm.sign_mul, hπ, hO.2, Perm.sign_swap (by decide)]
        rfl
      have e1 := hg (T.side (f, false)).1 π hπ
      have e2 := hg (T.side (f, true)).1 _ hσ
      simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (2 : Fin 4) 3 1 = 1 by decide, swap_apply_left, swap_apply_right, h0, h1,
        T.perm_apex] at e1 e2
      have e3 := hφ.glue (T.side (f, false)).1 a (T.side (f, false)).2 ha
      rw [neighbourSide_side_false, gluingPerm_side_false] at e3
      show g (T.side (f, false)).1 a (π 3) - g (T.side (f, true)).1 (T.perm f a)
        (T.perm f (π 3)) = _
      omega
  choose d hd using hagree
  refine ⟨d, fun f a x ha hx hxa => hd f a ha x hx hxa, fun ψ hψ => ?_⟩
  let S (t : T.Tet) (a b : Fin 4) : ℤ := ∑ x ∈ (univ.erase a).erase b, g t a x
  have hψg : ∀ t a, ∑ b, ψ t a b * g t a b = -∑ b, ψ t a b * S t a b := by
    intro t a
    have : ∀ b, ψ t a b * S t a b =
        ψ t a b * (∑ x ∈ univ.erase a, g t a x) - ψ t a b * g t a b := by
      intro b
      by_cases hab : b = a
      · subst hab; simp [hψ.apply_self]
      · rw [← mul_sub]
        refine congrArg _ ?_
        rw [← sum_erase_add (univ.erase a) _ (mem_erase.2 ⟨hab, mem_univ b⟩)]
        simp [S]
    rw [sum_congr rfl fun b _ => this b, sum_sub_distrib, ← sum_mul, hψ.sum_eq_zero, zero_mul,
      zero_sub, neg_neg]
  have hjump : ∀ f a,
      ψ (T.side (f, false)).1 a (T.side (f, false)).2 *
          S (T.side (f, false)).1 a (T.side (f, false)).2 +
        ψ (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 *
          S (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
      2 * (ψ (T.side (f, false)).1 a (T.side (f, false)).2 * d f a) := by
    intro f a
    by_cases ha : a = (T.side (f, false)).2
    · subst ha; rw [T.perm_apex, hψ.apply_self, hψ.apply_self]; ring
    have e := hψ.glue (T.side (f, false)).1 a (T.side (f, false)).2 ha
    rw [neighbourSide_side_false, gluingPerm_side_false] at e
    obtain ⟨π, hπ, h0, h1⟩ := exists_even_ordering a _ ha
    have hset : ((univ.erase a).erase (T.side (f, false)).2) = {π 2, π 3} := by
      rw [← h0, ← h1]
      exact (by decide +kernel : ∀ σ : Perm (Fin 4),
        (univ.erase (σ 0)).erase (σ 1) = {σ 2, σ 3}) π
    have hset' : ((univ.erase (T.perm f a)).erase (T.side (f, true)).2) =
        ((univ.erase a).erase (T.side (f, false)).2).map (T.perm f).toEmbedding := by
      simp [Finset.map_erase, T.perm_apex]
    have hne : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
    have d2 := hd f a ha (π 2) (h1 ▸ hne (by decide)) (h0 ▸ hne (by decide))
    have d3 := hd f a ha (π 3) (h1 ▸ hne (by decide)) (h0 ▸ hne (by decide))
    have hp := hne (i := 2) (j := 3) (by decide)
    simp only [S, hset', hset, Finset.sum_map, Equiv.coe_toEmbedding]
    rw [sum_pair hp, sum_pair hp, e]
    linear_combination (ψ (T.side (f, false)).1 a (T.side (f, false)).2) * (d2 + d3)
  have htotal : ∑ t, ∑ a, ∑ b, ψ t a b * g t a b =
      -(2 * ∑ f, ∑ a, ψ (T.side (f, false)).1 a (T.side (f, false)).2 * d f a) := by
    rw [sum_congr rfl fun t _ => sum_congr rfl fun a _ => hψg t a]
    simp only [sum_neg_distrib, mul_sum, ← hjump]
    refine congrArg Neg.neg ?_
    rw [sum_congr rfl fun t _ => sum_comm, ← Fintype.sum_prod_type'
      (f := fun t b => ∑ a, ψ t a b * S t a b), ← Equiv.sum_comp T.side, Fintype.sum_prod_type]
    refine sum_congr rfl fun f _ => ?_
    rw [Fintype.sum_bool, ← Equiv.sum_comp (T.perm f) (fun a =>
      ψ (T.side (f, true)).1 a (T.side (f, true)).2 *
        S (T.side (f, true)).1 a (T.side (f, true)).2), ← sum_add_distrib]
    exact sum_congr rfl fun a _ => add_comm _ _
  rw [cuspPairing_eq_sum (g := T.complexFlux g) (fun t π hπ => by
    simp only [complexFlux, hg t π hπ, Int.cast_sub]) hψ.map]
  simp only [complexFlux]
  rw [show (∑ t, ∑ a, ∑ b, (ψ t a b : ℂ) * (g t a b : ℂ)) =
    ((∑ t, ∑ a, ∑ b, ψ t a b * g t a b : ℤ) : ℂ) by push_cast; rfl, htotal]
  push_cast
  ring

open Classical in
/-- **The pairing of a basis of a torus cusp is `±1`.** -/
theorem cuspPairing_basis (hO : T.IsOrientedIdeal) {h : T.Cusp}
    {φ₁ φ₂ : T.Tet → Fin 4 → Fin 4 → ℤ} (h₁ : φ₁ ∈ T.cuspCycles h) (h₂ : φ₂ ∈ T.cuspCycles h)
    (hspan : ∀ φ ∈ T.cuspCycles h, ∃ a b : ℤ,
      φ - (a • φ₁ + b • φ₂) ∈ LinearMap.range (T.boundaryMap h))
    (hind : ∀ a b : ℤ, a • φ₁ + b • φ₂ ∈ LinearMap.range (T.boundaryMap h) → a = 0 ∧ b = 0) :
    T.cuspPairing (T.complexFlux φ₁) (T.complexFlux φ₂) = 1 ∨
      T.cuspPairing (T.complexFlux φ₁) (T.complexFlux φ₂) = -1 := by
  have hc : ∀ {φ}, φ ∈ T.cuspCycles h → T.IsCuspCycle φ := fun hφ =>
    isCuspCycle_of_mem hφ
  have hB : ∀ (u : T.CuspPoint h → ℤ) {ψ : T.Tet → Fin 4 → Fin 4 → ℂ}, T.IsCuspCycle ψ →
      T.cuspPairing (T.complexFlux (T.boundaryMap h u)) ψ = 0 := fun u ψ hψ =>
    cuspPairing_boundary hψ
      (fun v => ((if hv : CuspVertex.cusp T v = h then u ⟨v, hv⟩ else 0 : ℤ) : ℂ))
      fun t π hπ => by
        simp only [complexFlux]
        show ((T.sideFlux (T.vertexWeight _) t (π 0) (π 1) : ℤ) : ℂ) = _
        rw [sideFlux_eq _ t π hπ, Int.cast_sub,
          vertexWeight_of_ne _ t (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
          vertexWeight_of_ne _ t (π.injective.ne (by decide : (0 : Fin 4) ≠ 3)),
          cornerWeight, cornerWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
          dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))]
  obtain ⟨g, hg⟩ := exists_potential (hc h₁)
  obtain ⟨d, hd, hpair⟩ := exists_jump hO (hc h₁) hg
  let k : ℤ := ∑ f, ∑ a, φ₂ (T.side (f, false)).1 a (T.side (f, false)).2 * d f a
  rw [hpair φ₂ (hc h₂)]
  suffices hk : k.natAbs = 1 by
    rcases Int.natAbs_eq_iff.1 hk with e | e
    · left
      exact (congrArg (Int.cast : ℤ → ℂ) e).trans (by simp)
    · right
      exact (congrArg (Int.cast : ℤ → ℂ) e).trans (by simp)
  by_contra hk
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk
  have hpk' : (p : ℤ) ∣ k := Int.natCast_dvd.2 hpk
  -- every cycle on the cusp has jump sum divisible by `p`
  have hdiv : ∀ ψ ∈ T.cuspCycles h, (p : ℤ) ∣
      ∑ f, ∑ a, ψ (T.side (f, false)).1 a (T.side (f, false)).2 * d f a := by
    intro ψ hψ
    obtain ⟨a, b, u, hu⟩ := hspan ψ hψ
    have e : T.complexFlux ψ = T.complexFlux (T.boundaryMap h u) +
        ((a : ℂ) • T.complexFlux φ₁ + (b : ℂ) • T.complexFlux φ₂) := by
      rw [hu]
      funext t x y
      simp [complexFlux]
    have e' := hpair ψ (hc hψ)
    rw [e, cuspPairing_add_right, cuspPairing_add_right, cuspPairing_smul_right,
      cuspPairing_smul_right, cuspPairing_self, cuspPairing_swap
        (T.complexFlux (T.boundaryMap h u)),
      hB u (hc h₁).map, hpair φ₂ (hc h₂)] at e'
    have : (∑ f, ∑ a, ψ (T.side (f, false)).1 a (T.side (f, false)).2 * d f a) = b * k := by
      have : ((∑ f, ∑ a, ψ (T.side (f, false)).1 a (T.side (f, false)).2 * d f a : ℤ) : ℂ) =
          ((b * k : ℤ) : ℂ) := by
        rw [← e']; simp [k]
      exact_mod_cast this
    rw [this]
    exact hpk'.mul_left b
  -- chains joining the triangles of the cusp to one of them
  obtain ⟨x₀⟩ := nonempty_cuspTriangle h
  let P (y : T.Tet × Fin 4) : Prop := T.cuspAt y.1 y.2 = h → ∃ χ ∈ T.cuspFluxes h,
    ∀ z : T.Tet × Fin 4, ∑ b, χ z.1 z.2 b =
      (if z = y then (1 : ℤ) else 0) - if z = x₀.1 then (1 : ℤ) else 0
  have hsum : ∀ f a (z : T.Tet × Fin 4), ∑ b, sideDelta (T := T) (f, a) z.1 z.2 b =
      (if z = ((T.side (f, false)).1, a) then (1 : ℤ) else 0) -
        if z = ((T.side (f, true)).1, T.perm f a) then (1 : ℤ) else 0 := by
    rintro f a ⟨t, c⟩
    simp only [sideDelta, sum_sub_distrib, Prod.mk.injEq, ite_and]
    congr 1 <;> split_ifs <;> simp
  have hP : ∀ x : T.CuspTriangle h, P x.1 := by
    refine forall_cuspTriangle_of_step (fun f a ha hh => ?_) x₀ fun _ => ⟨0, zero_mem _, by simp⟩
    have hmem := sideDelta_mem (T := T) ⟨(f, a), ha, hh⟩
    constructor
    · intro hp _
      obtain ⟨χ, hχ, e⟩ := hp hh
      refine ⟨χ - sideDelta (f, a), sub_mem hχ hmem, fun z => ?_⟩
      simp only [Pi.sub_apply, sum_sub_distrib, e, hsum]
      ring
    · intro hp _
      obtain ⟨χ, hχ, e⟩ := hp ((cuspAt_perm ha).trans hh)
      refine ⟨χ + sideDelta (f, a), add_mem hχ hmem, fun z => ?_⟩
      simp only [Pi.add_apply, sum_add_distrib, e, hsum]
      ring
  choose χ hχ hχs using fun x : T.CuspTriangle h => hP x x.2
  let J (ψ : T.Tet → Fin 4 → Fin 4 → ℤ) : ℤ :=
    ∑ f, ∑ a, ψ (T.side (f, false)).1 a (T.side (f, false)).2 * d f a
  let κ (x : T.CuspTriangle h) : ZMod p := (J (χ x) : ZMod p)
  let F : T.Corner → ZMod p := fun x => if hx : T.cuspAt x.1.1 x.1.2.1 = h
    then (g x.1.1 x.1.2.1 x.1.2.2 : ZMod p) - κ ⟨(x.1.1, x.1.2.1), hx⟩ else 0
  have hF : ∀ x y : T.Corner, T.CornerStep x y → F x = F y := by
    rintro ⟨⟨t, a, c⟩, hac⟩ ⟨y, hy⟩ ⟨f, ht, ha, hcb, e⟩
    simp only at ht ha hcb e
    subst ht e
    by_cases hh : T.cuspAt (T.side (f, false)).1 a = h
    · simp only [F, dif_pos hh, dif_pos ((cuspAt_perm ha).trans hh)]
      have hjd : (d f a : ZMod p) = κ ⟨((T.side (f, false)).1, a), hh⟩ -
          κ ⟨((T.side (f, true)).1, T.perm f a), (cuspAt_perm ha).trans hh⟩ := by
        set ψ := χ ⟨((T.side (f, false)).1, a), hh⟩ -
          χ ⟨((T.side (f, true)).1, T.perm f a), (cuspAt_perm ha).trans hh⟩ - sideDelta (f, a)
          with hψ
        have hψm : ψ ∈ T.cuspCycles h :=
          ⟨sub_mem (sub_mem (hχ _) (hχ _)) (sideDelta_mem ⟨(f, a), ha, hh⟩), funext fun z => by
            show ∑ b, ψ z.1.1 z.1.2 b = 0
            simp only [hψ, Pi.sub_apply, sum_sub_distrib, hχs, hsum]
            ring⟩
        have hδ : J (sideDelta (f, a)) = d f a := by
          have key : ∀ f' a', sideDelta (T := T) (f, a) (T.side (f', false)).1 a'
              (T.side (f', false)).2 = if f' = f then (if a' = a then 1 else 0) else 0 := by
            intro f' a'
            simp only [sideDelta, Prod.mk.injEq]
            rw [if_neg (c := (T.side (f', false)).1 = (T.side (f, true)).1 ∧ _) fun e => by
              simpa using T.side.injective (Prod.ext e.1 e.2.2 :
                T.side (f', false) = T.side (f, true))]
            by_cases hf : f' = f
            · subst hf; simp
            · rw [if_neg fun e => hf (Prod.ext_iff.1 (T.side.injective (Prod.ext e.1 e.2.2 :
                T.side (f', false) = T.side (f, false)))).1, if_neg hf, sub_zero]
          simp [J, key, ite_mul]
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (hdiv ψ hψm)
        have hJ : J ψ = J (χ ⟨((T.side (f, false)).1, a), hh⟩) -
            J (χ ⟨((T.side (f, true)).1, T.perm f a), (cuspAt_perm ha).trans hh⟩) -
              J (sideDelta (f, a)) := by
          simp only [J, hψ, Pi.sub_apply, sub_mul, sum_sub_distrib]
        change ((J ψ : ℤ) : ZMod p) = 0 at h0
        rw [hJ, hδ, Int.cast_sub, Int.cast_sub] at h0
        simp only [κ]
        linear_combination -h0
      have := congrArg (Int.cast : ℤ → ZMod p) (hd f a c ha hcb hac.symm)
      push_cast at this
      linear_combination this + hjd
    · simp only [F, dif_neg hh,
        dif_neg (show ¬T.cuspAt (T.side (f, true)).1 (T.perm f a) = h from
          fun e => hh ((cuspAt_perm ha).symm.trans e))]
  let u : T.CuspPoint h → ℤ := fun v => ((Quot.lift F hF v.1).val : ℤ)
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hcast : ∀ v : T.CuspPoint h, ((u v : ℤ) : ZMod p) = Quot.lift F hF v.1 := fun v => by
    simp [u]
  -- so the first vector of the basis is a boundary modulo `p`
  have hmod : ∀ t a b, (p : ℤ) ∣ (φ₁ + T.boundaryMap h u) t a b := by
    intro t a b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_cases hab : a = b
    · subst hab
      simp [(hc h₁).apply_self, (hc (boundaryMap_mem hO u)).apply_self]
    obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    by_cases hh : T.cuspAt t (π 0) = h
    · simp only [Pi.add_apply, Int.cast_add, boundaryMap_apply u t π hπ hh, Int.cast_sub, hcast,
        hg t π hπ]
      have e : ∀ i, ∀ hi : π 0 ≠ π i, Quot.lift F hF (T.vertexAt ⟨(t, π 0, π i), hi⟩) =
          (g t (π 0) (π i) : ZMod p) - κ ⟨(t, π 0), hh⟩ := fun i hi => by
        show F _ = _
        exact dif_pos hh
      rw [e, e]
      ring
    · simp [eq_zero_of_mem_cuspCycles h₁ hh,
        eq_zero_of_mem_cuspCycles (boundaryMap_mem hO u) hh]
  choose θ hθ using hmod
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hθeq : (p : ℤ) • (θ : T.Tet → Fin 4 → Fin 4 → ℤ) = φ₁ + T.boundaryMap h u := by
    funext t a b
    exact (hθ t a b).symm
  have hθm : θ ∈ T.cuspCycles h := by
    have hm : (p : ℤ) • θ ∈ T.cuspCycles h := hθeq ▸ add_mem h₁ (boundaryMap_mem hO u)
    have c1 := (isCuspCycle_of_mem hm).apply_self
    have c2 := (isCuspCycle_of_mem hm).sum_eq_zero
    have c3 := hm.1.2.2
    have c4 := fun t a ha b => eq_zero_of_mem_cuspCycles hm (t := t) (a := a) ha b
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ← mul_neg, mul_right_inj' hpz,
      mul_eq_zero, hpz, false_or] at c1 c2 c3 c4
    exact mem_cuspCycles_of_face c1 c2 c3 c4
  obtain ⟨a, b, w, hw⟩ := hspan θ hθm
  have hzero := (hind (1 - p * a) (-(p * b)) ⟨(p : ℤ) • w - u, ?_⟩).1
  · have hdvd : (p : ℤ) ∣ 1 := ⟨a, by linear_combination hzero⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hdvd)
  · rw [map_sub, map_smul, hw]
    funext t x y
    have e := congrFun (congrFun (congrFun hθeq t) x) y
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at e ⊢
    linear_combination e

end TuraevViro.GluedTetrahedra

end
