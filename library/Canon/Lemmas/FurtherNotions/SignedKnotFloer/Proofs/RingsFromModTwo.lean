/-
Lemmas only: the groups modulo two fix the bidegrees of the groups over every ring.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TauFromTilde
import Canon.Lemmas.FloerAnalysis.Grid.LevelShift
import Canon.Lemmas.FloerAnalysis.SURG.GridLevelPieces
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.GridRing

/-!
# Bidegrees modulo two and over every ring

Let a finite complex over the integers have, up to a shift of the bidegrees, the hat groups of a
grid diagram of a knot, and without a shift those modulo two.  The groups modulo two are not all
zero, and only finitely many are not, so the shift is zero; and the complex has the groups of the
grid in every bidegree over every ring.

## Main results

* `FurtherNotions.SignedKnotFloer.exists_nontrivial_gridHomology`: the groups are not all zero.
* `FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_gridHomology_of_modTwo`.
-/

open Function Finsupp GridConcordance FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ}
  {E : _root_.Grid.Diagram n}

/-- The hat groups modulo two of a knot are not all zero. -/
theorem exists_nontrivial_gridHomology (hE : E.Presents K) (i : Fin n) :
    ∃ b : ℤ × ℤ, Nontrivial (E.gridHomology (ZMod 2) (fun _ => 1) {i} b.1 fun _ => (b.2 : ℚ)) := by
  obtain ⟨C, hC⟩ := Grid.exists_isHatKnotComplex hE
  obtain ⟨c, hc, hdc, hnc⟩ := Grid.exists_cycle_grading_zero hC
  obtain ⟨s, m, hs⟩ := Grid.levelSupport_nonempty C hc hdc hnc
  obtain ⟨e⟩ := nonempty_gridHomology_equiv_gradedPiece i hE.comp_eq (hC.2 n E hE i) m s
  exact ⟨(m, s), e.toEquiv.nontrivial⟩

/-- A property of finitely many pairs of integers is not periodic. -/
theorem eq_zero_of_forall_add_iff {P : ℤ × ℤ → Prop} (hfin : {b | P b}.Finite) {b₀ : ℤ × ℤ}
    (h₀ : P b₀) {c : ℤ × ℤ} (h : ∀ b, P (b + c) ↔ P b) : c = 0 := by
  by_contra hc
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => b₀ + m • c) (fun m m' hm => ?_)
    (fun m => ?_) hfin
  · have h₁ : m • c = m' • c := add_left_cancel hm
    simp [Prod.ext_iff] at h₁ hc
    tauto
  induction m with
  | zero => simpa using h₀
  | succ m hm => exact (congrArg P (by rw [add_assoc, succ_nsmul])).mpr ((h _).2 hm)

variable {G₀ : Type*} [Finite G₀] {N : G₀ → ℤ × ℤ}

/-- The bidegrees modulo two admit no shift. -/
theorem eq_zero_of_linearEquiv_modTwo (hE : E.Presents K) (i : Fin n)
    {D : (G₀ →₀ ZMod 2) →ₗ[ZMod 2] (G₀ →₀ ZMod 2)} {c : ℤ × ℤ}
    (h : ∀ b : ℤ × ℤ, Nonempty (supportedHomology D {x | N x = b} {x | N x = b + (1, 0)} ≃ₗ[ZMod 2]
      E.gridHomology (ZMod 2) (fun _ => 1) {i} b.1 fun _ => (b.2 : ℚ)))
    (h' : ∀ b : ℤ × ℤ, Nonempty (supportedHomology D {x | N x = b + c}
      {x | N x = b + c + (1, 0)} ≃ₗ[ZMod 2]
        E.gridHomology (ZMod 2) (fun _ => 1) {i} b.1 fun _ => (b.2 : ℚ))) : c = 0 := by
  obtain ⟨b₀, h₀⟩ := exists_nontrivial_gridHomology hE i
  refine eq_zero_of_forall_add_iff
    (P := fun b => Nontrivial (supportedHomology D {x | N x = b} {x | N x = b + (1, 0)}))
    ((Set.finite_range N).subset fun b hb => ?_) ((h b₀).some.toEquiv.nontrivial_congr.2 h₀)
    fun b => (h' b).some.toEquiv.nontrivial_congr.trans (h b).some.toEquiv.nontrivial_congr.symm
  by_contra hne
  have hb : Nontrivial (supportedHomology D {x | N x = b} {x | N x = b + (1, 0)}) := hb
  have hempty : {x | N x = b} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => hne ⟨x, hx⟩
  obtain ⟨q, hq⟩ := exists_ne (0 : supportedHomology D {x | N x = b} {x | N x = b + (1, 0)})
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hv0 : v = 0 := by
    have hv' : v ∈ supported (ZMod 2) (ZMod 2) {x | N x = b} := hv.2
    rwa [hempty, supported_empty, Submodule.mem_bot] at hv'
  subst hv0
  exact hq rfl

/-- **Every ring.**  A finite complex over the integers that has the hat groups of a grid of a knot
up to a shift, and modulo two without one, has them without a shift over every ring. -/
theorem nonempty_supportedHomology_linearEquiv_gridHomology_of_modTwo (hE : E.Presents K)
    (S : _root_.Grid.SignAssignment n) (i : Fin n) {δ : (G₀ →₀ ℤ) →ₗ[ℤ] (G₀ →₀ ℤ)}
    (hδ : IsComplex δ (fun b => supported ℤ ℤ {x | N x = b}) (1, 0))
    {D : (G₀ →₀ ZMod 2) →ₗ[ZMod 2] (G₀ →₀ ZMod 2)}
    (hD : ∀ x y, D (single x 1) y = ((δ (single x 1) y : ℤ) : ZMod 2))
    (h₂ : ∀ b : ℤ × ℤ, Nonempty (supportedHomology D {x | N x = b} {x | N x = b + (1, 0)} ≃ₗ[ZMod 2]
      E.gridHomology (ZMod 2) (fun _ => 1) {i} b.1 fun _ => (b.2 : ℚ)))
    {c : ℤ × ℤ} (h : ∀ b : ℤ × ℤ, Nonempty (supportedHomology δ {x | N x = b + c}
      {x | N x = b + c + (1, 0)} ≃+ E.gridHomology ℤ S.sign {i} b.1 fun _ => (b.2 : ℚ)))
    {R : Type*} [CommRing R] {δR : (G₀ →₀ R) →ₗ[R] (G₀ →₀ R)}
    (hR : ∀ x y, δR (single x 1) y = ((δ (single x 1) y : ℤ) : R)) (b : ℤ × ℤ) :
    Nonempty (supportedHomology δR {x | N x = b} {x | N x = b + (1, 0)} ≃ₗ[R]
      E.gridHomology R S.sign {i} b.1 fun _ => (b.2 : ℚ)) := by
  obtain rfl : c = 0 := eq_zero_of_linearEquiv_modTwo hE i h₂ fun b => by
    have := nonempty_supportedHomology_linearEquiv_gridHomology_of_int hδ hD S i h b
    rwa [E.gridHomology_eq_of_two_eq_zero (by decide) S.sign fun _ => 1] at this
  have := nonempty_supportedHomology_linearEquiv_gridHomology_of_int hδ hR S i h b
  rwa [add_zero] at this

end FurtherNotions.SignedKnotFloer

end
