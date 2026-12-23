/-
The symmetrisation of a cable with respect to all permutations of its parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.ColimitRelators

/-!
# The full symmetrisation of a cable

The braids of an oriented cable keep the directions of its parallels.  On `gl₂` Khovanov–Rozansky
homology all permutations of the parallels act, the exchange of two of opposite directions by
`id - ⌣ ∘ ⌢`.  So the symmetrisation with respect to all of them is that with respect to the braids
in which undotted annuli are zero.

## Main definitions and results

* `FurtherNotions.FullSymmetrization.IsLowAnnulusClass`: the classes of annuli with too few dots.
* `FurtherNotions.FullSymmetrization.strandRelators`: the relations of all permutations.
* `FurtherNotions.FullSymmetrization.map_span_strandRelators`: the theorem.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna StatementNotions

noncomputable section

namespace FurtherNotions.FullSymmetrization

attribute [local instance] optionOrder

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The class in a symmetrised cable of an annulus born along a component whose ball carries a label
of the round unknot of quantum degree below `N - 1`: an annulus with fewer than `N - 1` dots. -/
inductive IsLowAnnulusClass {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (T : Knot.Tube L) : ∀ {k : (Fin m → ℕ) × (Fin m → ℕ)}, SymmetrizedCable A T k → Prop
  | intro {c : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m)
      (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T c)
        (cable T (addPair c i))) (j : ℤ) (x : A.space roundUnknot (0, j)) (d : ℤ × ℤ)
      (v : A.space (cable T c) d) : j < (N : ℤ) - 1 → E.IsDottedAnnulus T i →
      IsLowAnnulusClass A T (SymmetrizedCable.mk A T (addPair c i)
        (DirectSum.of (fun p => A.space (cable T (addPair c i)) p)
          (E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
          (A.evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d)
            fun b => match b with
            | none => x
            | some () => v)))

variable {F : Type} [Field F] {A : Theory.{0} F 2} {T : Knot.Tube L}

/-- The image of a class under a bare annulus is a combination of classes of annuli without
dots. -/
theorem mk_bareMap_mem (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)
    (w : ⨁ d, A.space (cable T c) d) :
    SymmetrizedCable.mk A T (addPair c i) (A.bareMap T c i w) ∈
      Submodule.span F {y | IsLowAnnulusClass A T y} := by
  obtain ⟨D, hb, hS⟩ := Shape.exists_roundLayer T c i
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T c i
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hU : (U.surface.degree 2 fun e : Empty => e.elim) = (0, -1) := by
    rw [Surface.degree, hUc, DotSlide.eulerCharacteristic_flatDisc]
    simp
  have key : ∀ (P : ℤ × ℤ) (y : A.space roundUnknot P), P = (0, -1) →
      A.dotMap E y = A.bareMap T c i →
      ∃ y : A.space roundUnknot (0, -1), A.dotMap E y = A.bareMap T c i := by
    rintro P y rfl hy
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := key _ _ hU
    ((A.dotMap_disc_eq_totalMap (hE.isDottedOn hb hS).1 hUc hUf hUn).trans
      (A.totalMap_eq_bareMap_of_roundShape D hb hS))
  rw [← hy]
  induction w using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add v w hv hw => rw [map_add, map_add]; exact add_mem hv hw
  | of d v =>
    rw [Theory.dotMap_of]
    exact Submodule.subset_span (.intro i E (-1) y d v (by norm_num) hE)

/-- The relations of all permutations of the parallels of a cable, whatever their directions: the
differences of the classes and their images. -/
def strandRelators (A : Theory.{0} F 2) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    Set (⨁ d, A.space (cable T k) d) :=
  {r | ∃ (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)))
    (f : ∀ d : ℤ × ℤ, Module.End F (A.space (cable T k) d)),
    IsStrandPermutation.InTheory A T σ f ∧ ∃ d v,
      r = DirectSum.of (fun p => A.space (cable T k) p) d v -
        DirectSum.of (fun p => A.space (cable T k) p) d (f d v)}

/-- **The full symmetrisation.**  In the symmetrised cable the differences of the classes and their
images under all permutations of the parallels, whatever their directions, span the same submodule
as the classes of annuli without dots. -/
theorem map_span_strandRelators [CharZero F] (hA : A.IsKhRTwo) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    (Submodule.span F (strandRelators A T k)).map (SymmetrizedCable.mk A T k) =
      Submodule.span F {y | IsLowAnnulusClass A T y} := by
  have act : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)}
      {E : Diagram (fun _ : Unit => cable T c) (cable T c)}
      {f : ∀ d, Module.End F (A.space (cable T c) d)}, ActsBy A E f → ∀ d v,
      A.totalMap E (DirectSum.of (fun d => A.space (cable T c) d) d v) =
        DirectSum.of (fun d => A.space (cable T c) d) d (f d v) :=
    fun hf d v => (A.totalMap_of _ d v).trans (hf d v)
  have key : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)} {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
      {f : ∀ d, Module.End F (A.space (cable T c) d)}, IsStrandPermutation.InTheory A T σ f →
      ∀ d v, SymmetrizedCable.mk A T c
          (DirectSum.of (fun d => A.space (cable T c) d) d (v - f d v)) ∈
        Submodule.span F {y | IsLowAnnulusClass A T y} := by
    intro c σ f hf
    induction hf using IsStrandPermutation.InTheory.induction with
    | braid b E f hE hf =>
      intro d v
      have h : SymmetrizedCable.mk A T _
          (DirectSum.of (fun d => A.space (cable T _) d) d (v - f d v)) = 0 := by
        refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨b, E, d, v, hE, ?_⟩)
        rw [map_sub, ← act hf, A.totalMap_of]
      rw [h]
      exact zero_mem _
    | exchange i E f hE hf =>
      intro d v
      rename_i c
      have e : v - (1 - f) d v = f d v := by
        show v - (v - f d v) = _
        rw [sub_sub_cancel]
      have hmem : A.totalMap E (DirectSum.of (fun d => A.space (cable T (addPair c i)) d) d v) ∈
          LinearMap.range (A.bareMap T c i) := hE.range_totalMap hA ▸ LinearMap.mem_range_self _ _
      obtain ⟨w, hw⟩ := hmem
      rw [e, ← act hf, ← hw]
      exact mk_bareMap_mem c i w
    | mul hσ hτ ih ih' =>
      intro d v
      rename_i c σ τ f g
      have e : v - (f * g) d v = (v - g d v) + (g d v - f d (g d v)) := by
        rw [sub_add_sub_cancel]
        rfl
      rw [e, map_add, map_add]
      exact add_mem (ih' d v) (ih d _)
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
    (Submodule.span_le.2 ?_)
  · rintro _ ⟨σ, f, hf, d, v, rfl⟩
    rw [← map_sub]
    exact key hf d v
  · rintro _ ⟨i, E, j, x, d, v, hj, hE⟩
    rename_i c
    obtain ⟨a, ha⟩ :=
      Theory.exists_dotMap_eq_smul_bareMap hA.hasUnlinkValues hE (by simpa using hj) x
    obtain ⟨E', hE'⟩ := exists_capCupDiagram T c i
    obtain ⟨f, hf⟩ := exists_actsBy A E' fun d => hE'.degree_eq 2 d
    have hmem : A.bareMap T c i (a • DirectSum.of (fun d => A.space (cable T c) d) d v) ∈
        LinearMap.range (A.totalMap E') := hE'.range_totalMap hA ▸ LinearMap.mem_range_self _ _
    obtain ⟨u, hu⟩ := hmem
    rw [map_smul, ← LinearMap.smul_apply, ← ha, Theory.dotMap_of] at hu
    refine ⟨_, ?_, congrArg _ hu⟩
    clear hu
    induction u using DirectSum.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add v w hv hw => rw [map_add]; exact add_mem hv hw
    | of d v =>
      refine Submodule.subset_span ⟨_, 1 - f, .exchange hE' hf, d, v, ?_⟩
      rw [act hf, ← map_sub]
      refine congrArg _ ?_
      show f d v = v - (v - f d v)
      rw [sub_sub_cancel]

end FurtherNotions.FullSymmetrization

end
