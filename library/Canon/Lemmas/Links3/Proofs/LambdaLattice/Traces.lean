import Canon.LambdaLattice.StronglyAmenable
import Canon.Lemmas.LambdaLattice.OfCommutingSquares
import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Published.Subfactor.UnderlyingLattice
import Canon.Published3.Analysis.ExtremalTrace
import Canon.Published3.LambdaLattice.CompatibleTrace
import Canon.Published3.LambdaLattice.RowUnion
import Canon.Published3.LambdaLattice.VertexWeight

/-!
# Traces of λ-lattices

The lemmas on λ-lattices have traces of λ-lattices of commuting squares, the unions of the rows of a
λ-lattice with the extremality of its trace on them, and the weights of the vertices of its
principal graph. These are the official notions.

## Main results

* `Published3.Links.TracialLattice.isTrace_iff_isCompatibleTrace`: traces.
* `Published3.Links.TracialLattice.isUnderlyingLattice_iff`: the tracial λ-lattice given by a trace.
* `Published3.Links.TracialLattice.core_eq_rowUnion`: the unions of the rows.
* `Published3.Links.TracialLattice.isExtremalOn_iff_isExtremalTrace`: extremality.
* `Published3.Links.TracialLattice.traceWeight_eq_vertexWeight`: the weights of the vertices.
-/

open scoped ComplexOrder
open Published3.TracialLattice

namespace Published3.Links.TracialLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A complex number is a positive real number exactly when it is positive in the order of the
complex numbers. -/
theorem exists_pos_eq_ofReal_iff {z : ℂ} : (∃ r : ℝ, 0 < r ∧ z = r) ↔ 0 < z := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact Complex.zero_lt_real.2 hr
  · intro h
    exact ⟨z.re, (Complex.lt_def.1 h).1, Complex.ext rfl (Complex.lt_def.1 h).2.symm⟩

/-- **Traces.** A trace of a λ-lattice of commuting squares is the same as a compatible trace. -/
theorem isTrace_iff_isCompatibleTrace (L : CommutingSquareLattice 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ) :
    L.IsTrace tr ↔ IsCompatibleTrace L tr :=
  ⟨fun h => ⟨⟨h.tr_one, h.tr_mul_comm, h.toLambdaLattice.tr_star, fun x hx =>
      exists_pos_eq_ofReal_iff.1 (h.tr_star_mul_self_pos x hx)⟩, h.tr_condR, h.tr_condL⟩,
    fun ⟨⟨h₁, h₂, _, h₃⟩, hR, hL⟩ =>
      ⟨h₁, h₂, fun x hx => exists_pos_eq_ofReal_iff.2 (h₃ x hx), hR, hL⟩⟩

/-- **The tracial λ-lattice given by a trace** is the one, and the only one, with this trace whose
underlying lattice is the given one. -/
theorem isUnderlyingLattice_iff (L : CommutingSquareLattice 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ)
    (K : LambdaLattice 𝔄) :
    Published.Subfactor.IsUnderlyingLattice L K ∧ K.tr = tr ↔
      ∃ h : L.IsTrace tr, K = h.toLambdaLattice := by
  constructor
  · rintro ⟨⟨halg, he, hm, hR, hL⟩, rfl⟩
    have halg' : K.alg = L.alg := funext₂ fun i j => (halg i j).symm
    have h : K.toCommutingSquareLattice = L :=
      CommutingSquareLattice.ext_of_er_el halg' (funext fun j => (he j).symm) hm.symm
        (fun i j x hx => ?_) fun i j x hx => ?_
    · subst h
      exact ⟨K.isTrace_toCommutingSquareLattice, LambdaLattice.toCommutingSquareLattice_injective
        (CommutingSquareLattice.IsTrace.toCommutingSquareLattice_toLambdaLattice _).symm⟩
    · rw [K.toCommutingSquareLattice_er hx, L.er_eq (halg' ▸ hx)]
      exact (hR i j ⟨x, halg' ▸ hx⟩).symm
    · rw [K.toCommutingSquareLattice_el hx, L.el_eq (halg' ▸ hx)]
      exact (hL i j ⟨x, halg' ▸ hx⟩).symm
  · rintro ⟨h, rfl⟩
    exact ⟨⟨fun _ _ => rfl, fun _ => rfl, rfl,
      fun i j x => ((h.cond_eq_er x.2).trans (L.er_eq x.2)).symm,
      fun i j x => ((h.cond_eq_el x.2).trans (L.el_eq x.2)).symm⟩, rfl⟩

/-- **The unions of the rows** of a λ-lattice. -/
theorem core_eq_rowUnion (L : LambdaLattice 𝔄) (i : ℕ) : L.core i = rowUnion L i :=
  rfl

/-- **Extremality.** The trace of a λ-lattice is extremal on a subalgebra exactly when its
restriction to the subalgebra is an extremal trace. -/
theorem isExtremalOn_iff_isExtremalTrace (L : LambdaLattice 𝔄) (S : StarSubalgebra ℂ 𝔄) :
    L.IsExtremalOn S ↔ IsExtremalTrace (L.tr ∘ₗ S.subtype.toAlgHom.toLinearMap) := by
  have hpos (x : 𝔄) : 0 ≤ L.tr (star x * x) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (exists_pos_eq_ofReal_iff.1 (L.tr_star_mul_self_pos x hx)).le
  have hiff (x : 𝔄) (z : ℂ) : (∃ r ∈ Set.Icc (0 : ℝ) (L.tr (star x * x)).re, z = r) ↔
      0 ≤ z ∧ z ≤ L.tr (star x * x) := by
    have h := (Complex.le_def.1 (hpos x)).2
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Complex.zero_le_real.2 hr.1, Complex.le_def.2 ⟨hr.2, h⟩⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨z.re, ⟨(Complex.le_def.1 h₁).1, (Complex.le_def.1 h₂).1⟩,
        Complex.ext rfl (Complex.le_def.1 h₁).2.symm⟩
  constructor
  · refine fun h => ⟨⟨L.tr_one, fun a b => L.tr_mul_comm a b, fun a => hpos a⟩,
      fun σ hσ h₁ h₂ => ?_⟩
    obtain ⟨c, hc⟩ := h σ hσ fun x => (hiff x _).2 ⟨h₁ x, h₂ x⟩
    exact ⟨c, LinearMap.ext hc⟩
  · rintro ⟨-, h⟩ φ hφ h₁
    obtain ⟨c, hc⟩ := h φ hφ (fun x => ((hiff x _).1 (h₁ x)).1) fun x => ((hiff x _).1 (h₁ x)).2
    exact ⟨c, LinearMap.congr_fun hc⟩

/-- **The weights of the vertices** of the principal graph. -/
theorem traceWeight_eq_vertexWeight (L : LambdaLattice 𝔄) (v : L.PrincipalVertex) :
    L.traceWeight v = vertexWeight L v :=
  rfl

end Published3.Links.TracialLattice
