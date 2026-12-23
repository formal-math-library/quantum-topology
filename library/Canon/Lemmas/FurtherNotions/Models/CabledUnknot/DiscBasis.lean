/-
The homology of the cables of the great circle has a basis of dotted discs.
-/
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DottedDiscs
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.SquareZero

/-!
# The basis of dotted discs

The homology of a cable of the great circle has as a basis the classes of the discs that the strands
bound, with dots on the strands of a set.

## Main results

* `Lasagna.Theory.exists_dotMap_eq_strandDot`: every dotted cylinder has its dot on a strand.
* `FurtherNotions.exists_discBasis_of_isDot`: the basis.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter
open Lasagna
open Knot.SphereTube (tube)

noncomputable section

namespace Lasagna

/-- The dot on a cylinder over a cable lies on a strand. -/
theorem Theory.exists_dotMap_eq_strandDot {R : Type} [CommRing R] {N m : ℕ} {A : Theory.{0} R N}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (hI : A.IgnoresFraming (cable T k))
    {C : Diagram (fun _ : Unit => cable T k) (cable T k)}
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) (cable T k)}
    (hC : C.IsCylinder) (hF : C.IsDottedOn F) {p : ℤ × ℤ} (x : A.space roundUnknot p) :
    ∃ a : Strand k, A.dotMap F x = A.strandDot T a x := by
  obtain ⟨r, hr0, hr1, hb, hc⟩ := hC
  obtain ⟨q, hq, t, ht, h0⟩ := hc.subset (DotSlide.centre_mem hF).1
  obtain ⟨a, s, rfl⟩ := (mem_cable_carrier_iff _ _).1 hq
  obtain ⟨C', F', hb', hc', hF', ⟨t', s', ht', h0'⟩, hdot⟩ := A.exists_strandDot_eq_dotMap T a x
  refine ⟨a, hdot ▸ StatementNotions.dotMap_eq_of_cylinders A hI ⟨hr0, hr1⟩
    ⟨by norm_num, by norm_num⟩ hb (fun p _ => hb' p) hc hc' hF hF' (W := range (strandCurve T a))
    (isPreconnected_range ?_) ?_ ⟨t, by linarith [ht.1], _, ⟨s, rfl⟩, h0⟩
    ⟨t', ht', _, ⟨a.direction * s', rfl⟩, h0'.trans ?_⟩ x⟩
  · exact (T.contMDiff a.1).continuous.comp (by fun_prop)
  · rintro _ ⟨s, rfl⟩
    exact (mem_cable_carrier_iff _ _).2 ⟨a, s, rfl⟩
  · rw [strandCurve, ← mul_assoc, Shape.direction_mul_self, one_mul]

end Lasagna

namespace FurtherNotions

variable {k : Type} [Field k] {A : Theory.{0} k 2}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- **The basis of dotted discs.** -/
theorem exists_discBasis_of_isDot (hA : A.HasUnlinkValues) (hx : A.IsDot x)
    (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    ∃ (W : Diagram (fun e : Empty => e.elim) (cable (tube 0) c))
      (P : Finset (Strand c) → Module.End k (⨁ d, A.space (cable (tube 0) c) d)),
      W.surface.carrier = discSet c ∧ W.surface.normal = discNormal c ∧ P ∅ = 1 ∧
      (∀ a s, A.strandDot (tube 0) a x * P s = if a ∈ s then 0 else P (insert a s)) ∧
      LinearIndependent k (fun s => P s (DirectSum.of (fun q => A.space (cable (tube 0) c) q)
        (W.surface.degree 2 fun e : Empty => e.elim)
        (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim))) ∧
      ∀ v, v ∈ Submodule.span k (range fun s => P s
        (DirectSum.of (fun q => A.space (cable (tube 0) c) q)
          (W.surface.degree 2 fun e : Empty => e.elim)
          (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim))) := by
  obtain ⟨W, hW, hWn, hne⟩ := exists_discs hA hx c
  have hX : ∀ a b : Strand c, Commute (A.strandDot (tube 0) a x) (A.strandDot (tube 0) b x) :=
    fun a b => A.strandDot_comm a b Even.zero x
  have hsq : ∀ a : Strand c, A.strandDot (tube 0) a x * A.strandDot (tube 0) a x = 0 :=
    fun a => A.strandDot_strandDot hA a x x
  obtain ⟨P, hP0, hP⟩ := exists_operatorProducts hX
  obtain ⟨w, hw⟩ := exists_dotKernel_le_span_cable hA hx c
  refine ⟨W, P, hW, hWn, hP0, fun a s => ?_,
    linearIndependent_operatorProducts hsq hP0 hP hX (hne P hP0 hP),
    mem_span_operatorProducts hsq hP0 hP hX (hne P hP0 hP) (e := w) fun v hv =>
      hw (Theory.mem_dotKernel_iff.2 fun C F hC hF => ?_)⟩
  · split_ifs with h
    exacts [operator_mul_product hsq hP h, (hP a s h).symm]
  · obtain ⟨a, ha⟩ := Theory.exists_dotMap_eq_strandDot (ignoresFraming_cable hA c rfl) hC hF x
    rw [ha, hv]

end FurtherNotions

end
