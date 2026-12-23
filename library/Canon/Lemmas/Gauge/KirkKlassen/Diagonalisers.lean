/-
The pairs of a time and an element that diagonalises two commuting elements of `SU(2)` at that
time form a connected compact set.
-/
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.SU2Rep.SU2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# Diagonalisers along a path

Let `A t`, `B t` be continuous in `t ∈ [a, b]` with, at each time, some `g` taking both to given
diagonal matrices by conjugation.  For each time these `g` form a coset of the centraliser of two
diagonal matrices, the whole of `SU(2)` or the diagonal torus, which is connected; so the pairs
`(t, g)` form a compact connected set.

## Main results

* `Gauge.isConnected_diagonalisers` and `Gauge.isCompact_diagonalisers`.
-/

open Set Topology
open Matrix (specialUnitaryGroup diagonal)
open scoped ComplexConjugate

noncomputable section

namespace Gauge

/-- The elements of `SU(2)` that commute with two diagonal matrices form a connected set. -/
theorem isPreconnected_commutant_diagonal (u u' v v' : ℂ) :
    IsPreconnected {h : specialUnitaryGroup (Fin 2) ℂ |
      (h : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![u, u'] =
          diagonal ![u, u'] * (h : Matrix (Fin 2) (Fin 2) ℂ) ∧
        (h : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![v, v'] =
          diagonal ![v, v'] * (h : Matrix (Fin 2) (Fin 2) ℂ)} := by
  by_cases hs : u = u' ∧ v = v'
  · obtain ⟨rfl, rfl⟩ := hs
    have : SimplyConnectedSpace (specialUnitaryGroup (Fin 2) ℂ) :=
      simplyConnectedSpace_specialUnitaryGroup_two
    have : PreconnectedSpace (specialUnitaryGroup (Fin 2) ℂ) :=
      PathConnectedSpace.connectedSpace.toPreconnectedSpace
    have key : ∀ (w : ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ),
        h * diagonal ![w, w] = diagonal ![w, w] * h := fun w h => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_comm]
    simp only [key, and_self, ofPred_true]
    exact isPreconnected_univ
  have hmem : ∀ z : Circle, diagonal ![(z : ℂ), conj (z : ℂ)] ∈
      specialUnitaryGroup (Fin 2) ℂ := fun z => by
    rw [SU2Rep.mem_specialUnitaryGroup_fin_two_iff]
    simp [Complex.normSq_eq_norm_sq, Circle.norm_coe]
  let d : Circle → specialUnitaryGroup (Fin 2) ℂ := fun z => ⟨_, hmem z⟩
  have hd : Continuous d := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have : PreconnectedSpace Circle := by
    refine ⟨?_⟩
    rw [← (Circle.leftInverse_exp_arg.surjective).range_eq]
    exact (isPreconnected_range Circle.exp.continuous)
  convert isPreconnected_range hd
  ext h
  obtain ⟨h11, h10, hn⟩ := (SU2Rep.mem_specialUnitaryGroup_fin_two_iff h.1).1 h.2
  constructor
  · rintro ⟨hu, hv⟩
    have h01 : (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      have e1 := congrFun₂ hu 0 1
      have e2 := congrFun₂ hv 0 1
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at e1 e2
      by_contra hne
      exact hs ⟨(mul_left_cancel₀ hne (e1.trans (mul_comm _ _))).symm,
        (mul_left_cancel₀ hne (e2.trans (mul_comm _ _))).symm⟩
    have hone : ‖(h : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ = 1 := by
      rw [h01, map_zero, Complex.ofReal_zero, add_zero, Complex.ofReal_eq_one,
        Complex.normSq_eq_norm_sq, sq_eq_one_iff] at hn
      exact hn.resolve_right fun h' => by
        linarith [norm_nonneg ((h : Matrix (Fin 2) (Fin 2) ℂ) 0 0)]
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hone⟩, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d, h01, h10, h11]
  · rintro ⟨z, rfl⟩
    constructor <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [d, mul_comm]

/-- The elements conjugating two given elements to given diagonal matrices form a connected
set. -/
theorem isPreconnected_diagonalising (A B : specialUnitaryGroup (Fin 2) ℂ) (u u' v v' : ℂ) :
    IsPreconnected {g : specialUnitaryGroup (Fin 2) ℂ |
      ((g * A * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![u, u'] ∧
        ((g * B * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![v, v']} := by
  rcases eq_empty_or_nonempty {g : specialUnitaryGroup (Fin 2) ℂ |
      ((g * A * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![u, u'] ∧
        ((g * B * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![v, v']} with h | ⟨g₀, hA₀, hB₀⟩
  · rw [h]; exact isPreconnected_empty
  convert (isPreconnected_commutant_diagonal u u' v v').image (· * g₀) (by fun_prop)
  -- an element conjugates like `g₀` exactly when their quotient commutes with the two matrices
  have key : ∀ {C : specialUnitaryGroup (Fin 2) ℂ} {d : Matrix (Fin 2) (Fin 2) ℂ},
      ((g₀ * C * g₀⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = d →
      ∀ h : specialUnitaryGroup (Fin 2) ℂ,
        ((h * g₀ * C * (h * g₀)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = d ↔
        (h : Matrix (Fin 2) (Fin 2) ℂ) * d = d * (h : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro C d rfl h
    rw [Subtype.coe_inj, ← Submonoid.coe_mul, ← Submonoid.coe_mul, Subtype.coe_inj,
      show h * g₀ * C * (h * g₀)⁻¹ = h * (g₀ * C * g₀⁻¹) * h⁻¹ by group, mul_inv_eq_iff_eq_mul]
  ext g
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨g * g₀⁻¹, ⟨(key hA₀ _).1 ?_, (key hB₀ _).1 ?_⟩, by simp⟩ <;>
      rwa [inv_mul_cancel_right]
  · rintro ⟨h, ⟨h1, h2⟩, rfl⟩
    exact ⟨(key hA₀ h).2 h1, (key hB₀ h).2 h2⟩

variable {a b : ℝ} (A B : ℝ → specialUnitaryGroup (Fin 2) ℂ) (u u' v v' : ℝ → ℂ)

/-- The pairs of a time and an element diagonalising at that time. -/
private abbrev diagonalisers : Set (ℝ × specialUnitaryGroup (Fin 2) ℂ) :=
  {p | p.1 ∈ Icc a b ∧
    ((p.2 * A p.1 * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal ![u p.1, u' p.1] ∧
    ((p.2 * B p.1 * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal ![v p.1, v' p.1]}

variable {A B u u' v v'}

/-- The diagonalisers along a continuous path form a compact set. -/
theorem isCompact_diagonalisers (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hv' : ContinuousOn v' (Icc a b)) :
    IsCompact {p : ℝ × specialUnitaryGroup (Fin 2) ℂ | p.1 ∈ Icc a b ∧
      ((p.2 * A p.1 * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![u p.1, u' p.1] ∧
      ((p.2 * B p.1 * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![v p.1, v' p.1]} := by
  have : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) :=
    sphereHomeomorphSpecialUnitaryGroup.compactSpace
  have hfst : ∀ {β : Type} [TopologicalSpace β] {f : ℝ → β}, ContinuousOn f (Icc a b) →
      ContinuousOn (fun p : ℝ × specialUnitaryGroup (Fin 2) ℂ => f p.1) (Icc a b ×ˢ univ) :=
    fun h => h.comp continuous_fst.continuousOn fun p hp => hp.1
  have hdiag : ∀ {x y : ℝ → ℂ}, ContinuousOn x (Icc a b) → ContinuousOn y (Icc a b) →
      ContinuousOn (fun t => diagonal ![x t, y t]) (Icc a b) := fun hx hy => by
    refine continuous_id.matrix_diagonal.comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i <;> simpa
  have hconj : ∀ {C : ℝ → specialUnitaryGroup (Fin 2) ℂ}, ContinuousOn C (Icc a b) →
      ContinuousOn (fun p : ℝ × specialUnitaryGroup (Fin 2) ℂ =>
        ((p.2 * C p.1 * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
        (Icc a b ×ˢ univ) := fun hC => by
    refine continuous_subtype_val.comp_continuousOn ?_
    have hinv : Continuous fun g : specialUnitaryGroup (Fin 2) ℂ => g⁻¹ :=
      continuous_induced_rng.2 (continuous_subtype_val.star.congr fun g => rfl)
    exact (continuous_snd.continuousOn.mul (hfst hC)).mul
      (hinv.comp continuous_snd).continuousOn
  have hset : IsClosed (Icc a b ×ˢ (univ : Set (specialUnitaryGroup (Fin 2) ℂ)) ∩
      ((fun p => (((p.2 * A p.1 * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ), ((p.2 * B p.1 * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ)) - (diagonal ![u p.1, u' p.1], diagonal ![v p.1, v' p.1]))
        ⁻¹' {0})) :=
    (((hconj hA).prodMk (hconj hB)).sub ((hfst (hdiag hu hu')).prodMk
      (hfst (hdiag hv hv')))).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ)
        isClosed_singleton
  refine ((isCompact_Icc.prod isCompact_univ).of_isClosed_subset hset inter_subset_left)
    |>.of_isClosed_subset ?_ ?_
  · convert hset using 1
    ext p
    simp [sub_eq_zero, Prod.ext_iff]
  · rintro p ⟨hp, h1, h2⟩
    exact ⟨⟨hp, mem_univ _⟩, sub_eq_zero.2 (Prod.ext h1 h2)⟩

/-- **The diagonalisers along a continuous path form a connected set.** -/
theorem isConnected_diagonalisers (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (hB : ContinuousOn B (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hv' : ContinuousOn v' (Icc a b))
    (hex : ∀ t ∈ Icc a b, ∃ g : specialUnitaryGroup (Fin 2) ℂ,
      ((g * A t * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![u t, u' t] ∧
      ((g * B t * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![v t, v' t]) :
    IsConnected {p : ℝ × specialUnitaryGroup (Fin 2) ℂ | p.1 ∈ Icc a b ∧
      ((p.2 * A p.1 * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![u p.1, u' p.1] ∧
      ((p.2 * B p.1 * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![v p.1, v' p.1]} := by
  set D := diagonalisers (a := a) (b := b) A B u u' v v'
  have hc : IsCompact D := isCompact_diagonalisers hA hB hu hu' hv hv'
  have := isCompact_iff_compactSpace.1 hc
  let f : D → Icc a b := fun p => ⟨p.1.1, p.2.1⟩
  have hf : Continuous f := by fun_prop
  have hsurj : Function.Surjective f := fun t => by
    obtain ⟨g, hg⟩ := hex t t.2
    exact ⟨⟨(t, g), t.2, hg⟩, rfl⟩
  have hfib : ∀ t : Icc a b, IsConnected (f ⁻¹' {t}) := by
    intro t
    refine ⟨(hsurj t).imp fun p hp => hp, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    convert (isPreconnected_diagonalising (A t) (B t) (u t) (u' t) (v t) (v' t)).image
      (fun g => ((t : ℝ), g)) (by fun_prop)
    ext ⟨s, g⟩
    constructor
    · rintro ⟨⟨⟨s', g'⟩, hs', hg⟩, hfs, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      obtain rfl : s' = t := congrArg Subtype.val hfs
      exact ⟨g', hg, rfl⟩
    · rintro ⟨g', hg, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      exact ⟨⟨((t : ℝ), g'), t.2, hg⟩, rfl, rfl⟩
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hcoind := (hf.isClosedMap.isQuotientMap hf hsurj).isCoinducing
  have hconn := hcoind.isConnected_preimage_of_isClosed
    hfib isClosed_univ ⟨⟨⟨a, left_mem_Icc.2 hab⟩, trivial⟩, isPreconnected_univ⟩
  rw [preimage_univ] at hconn
  have hres := hconn.image Subtype.val continuous_subtype_val.continuousOn
  rwa [image_univ, Subtype.range_coe] at hres

end Gauge
