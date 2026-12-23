/-
The residues of differentials at the ends of a cover in a torus-fixed stable map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Assembly
import Canon.Lemmas.GromovWitten.FixedMaps.CoverPoles
import Canon.Lemmas.GromovWitten.FixedMaps.LineExistence

/-!
# Residues at the ends of a cover

A cover `z ↦ z ^ d` in a torus-fixed stable map meets the rest of the curve over `0` and `∞` only.
Two numbers are the residues there of a differential on it with values in a pulled back line bundle
if they are orthogonal to the values of the sections of the dual line bundle.

## Main result

* `GromovWitten.FixedMaps.exists_hasLinePoles_iff`
-/

open Set RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {d : ℕ} {l : ℤ}

/-- A cover has one point over `0` and one over `∞`. -/
theorem hasEnds_map_pow (hd : d ≠ 0) : HasEnds (OnePoint.map fun z : ℂ => z ^ d) := fun y =>
  .inr fun b => ⟨framePole b, ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
    (map_pow_eq_framePole_iff hd).2 rfl⟩, fun _ h => (map_pow_eq_framePole_iff hd).1 h.2⟩

/-- **Residues at the ends of a cover.**  They are the numbers that are orthogonal to the values of
the sections of the dual line bundle. -/
theorem exists_hasLinePoles_iff (hd : d ≠ 0) {r : Bool → ℂ} :
    (∃ θ a, HasLinePoles (OnePoint.map fun z : ℂ => z ^ d) (-l) θ {((0 : ℂ) : OnePoint ℂ), ∞} a ∧
      ∀ s, a s (endPoint s) = r s) ↔
    ∀ v ∈ lineSections (Empty.elim : Empty → OnePoint ℂ × OnePoint ℂ)
      (OnePoint.map fun z : ℂ => z ^ d) l, ∑ s, r s * v s (endPoint s) = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨θ, a, h, hr⟩ v hv
    obtain ⟨p, hp, hpc, hp0, hp1⟩ := h.exists_polynomial hd
    obtain ⟨q, hq, hqc⟩ := exists_polynomial_of_mem_lineSections hv
    have hd' : (0 : ℤ) < d := by positivity
    simp only [Fintype.sum_bool, ← hr]
    rcases lt_trichotomy l 0 with hl | rfl | hl
    · have h1 : q = 0 := Polynomial.ext fun k => hqc k ((mul_neg_of_neg_of_pos hl hd').trans_le
        k.cast_nonneg)
      simp [eq_zero_of_mem_lineSections hd hv fun z _ => by rw [hq, h1, Polynomial.eval_zero]]
    · have h1 : q = .C (q.coeff 0) := Polynomial.ext fun k => by
        rcases k.eq_zero_or_pos with rfl | hk
        · rw [Polynomial.coeff_C_zero]
        · rw [hqc k (by simpa using hk), Polynomial.coeff_C_of_ne_zero hk.ne']
      have h2 := eq_zero_of_mem_lineSections hd (sub_mem hv (Submodule.smul_mem _ (q.coeff 0)
        (monomialSection_mem hd (k := 0) (m := 0) (by simp)))) fun z _ => by
          simp only [Pi.sub_apply, Pi.smul_apply, monomialSection_coe, pow_zero, smul_eq_mul, hq]
          rw [h1]
          simp
      have h3 (s : Bool) : monomialSection 0 0 s (endPoint s) = 1 := by
        rw [monomialSection_apply 0 0 (by cases s <;> simp [endPoint, framePole]), pow_zero,
          pow_zero, ite_self]
      simp only [sub_eq_zero.1 h2, Pi.smul_apply, h3, ← add_mul]
      exact mul_eq_zero_of_left (neg_eq_iff_add_eq_zero.1 ((hp1 0 (by simp)).symm.trans hp0)) _
    · have h1 : p = 0 := Polynomial.ext fun k => hpc k (by nlinarith)
      have h2 : θ = 0 := h.eq_zero fun z hz => by rw [hp z hz, h1, Polynomial.eval_zero, zero_div]
      have h3 : a true ∞ = 0 := (h.hasSimpleResidue true ∞ (.inr rfl) fun h =>
        OnePoint.infty_ne_coe 0 ((map_pow_eq_framePole_iff hd).1 h)).unique (by
          simp [h2, HasSimpleResidue])
      rw [h1, Polynomial.coeff_zero] at hp0
      simp [endPoint, h3, ← hp0]
  · classical
    have h0 : frameAt (OnePoint.map fun z : ℂ => z ^ d) ((0 : ℂ) : OnePoint ℂ) = false :=
      decide_eq_false (OnePoint.coe_ne_infty _)
    have h1 : frameAt (OnePoint.map fun z : ℂ => z ^ d) (∞ : OnePoint ℂ) = true :=
      decide_eq_true rfl
    obtain ⟨θ, hθ⟩ := exists_hasLinePoles_component (mdifferentiable_map_pow hd)
      (hasEnds_map_pow hd) (S := {((0 : ℂ) : OnePoint ℂ), ∞}) (l := l)
      (a := fun x => if x = ∞ then r true else r false) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, map_pow_eq_framePole_iff hd]
        rintro x (rfl | rfl)
        exacts [⟨true, rfl⟩, ⟨false, rfl⟩]) (fun v hv => by
        rw [Finset.sum_pair (OnePoint.coe_ne_infty _), h0, h1, add_comm, if_pos rfl,
          if_neg (OnePoint.coe_ne_infty _)]
        simpa [endPoint] using h v hv) (ConnectedComponents.mk ∞)
    refine ⟨θ, _, by simpa using hθ, fun s => (indicator_of_mem
      (s := ConnectedComponents.mk ⁻¹' {_}) (Subsingleton.elim _ _) _).trans ?_⟩
    cases s
    exacts [if_neg (OnePoint.coe_ne_infty _), if_pos rfl]

end GromovWitten.FixedMaps
