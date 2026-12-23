/-
Powers of a dot on a 1-facet that are not zero in nFoam•.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Pieces
import Canon.Lemmas.FoamCategories.SymModel.Sound
import Mathlib.Algebra.Polynomial.Roots

/-!
# Fewer than `n` dots on a `1`-facet in `nFoam•`

On a `1`-facet a combination of foams acts in the colouring model by its polynomial in the dot, a
member of `foamRel` by zero at every pigment.  So every consequence of the relations of `nFoam•`
is a polynomial divisible by the `n`-th power of the variable.

* `FoamCat.SymModel.dot_pow_notMem_bulletIdeal`: `d < n` dots on a `1`-facet are not zero.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

/-- The only layer on the identity web of one point labelled `1` is a dot. -/
private theorem diag_one {n : ℕ} {y : List WebStep} {d : List (Layer WebStep FoamGen)}
    (h : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] y d) :
    y = [] ∧ ∀ l ∈ d, l = ([], (⟨[], .dot 1 0, []⟩ : FoamGen), []) := by
  induction d with
  | nil => exact ⟨(isDiag_nil_iff.1 h).symm, by simp⟩
  | cons l d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := isDiag_cons_iff.1 h
    obtain ⟨u, ⟨L, π, R⟩, w⟩ := l
    obtain ⟨⟨rfl, hdom⟩, rfl⟩ : (u = [] ∧ FoamGen.dom ⟨L, π, R⟩ = []) ∧ w = [] := by
      simpa [List.append_eq_nil_iff, and_assoc] using h3.symm
    simp only [wordAct_nil, FoamGen.reg, Option.some.injEq] at h1
    have hlen := congrArg List.length h1
    cases π with
    | dot a j =>
      simp [FoamPiece.source] at hlen
      obtain rfl : L = [] := List.length_eq_zero_iff.1 (by omega)
      obtain rfl : R = [] := List.length_eq_zero_iff.1 (by omega)
      simp [FoamPiece.source] at h1
      subst h1
      obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain ⟨hy, hd⟩ := ih (by simpa [FoamGen.cod, FoamPiece.top] using h4)
      exact ⟨hy, fun l hl => (List.mem_cons.1 hl).elim id (hd l)⟩
    | cup a b =>
      simp [FoamPiece.source] at hlen
      obtain rfl : L = [] := List.length_eq_zero_iff.1 (by omega)
      obtain rfl : R = [] := List.length_eq_zero_iff.1 (by omega)
      simp [FoamPiece.source] at h1
      rcases (show a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [FoamGen.dom, FoamGen.cod, FoamGen.reg, FoamPiece.bottom, FoamPiece.top,
          FoamPiece.source, webAct, WebStep.shift, WebStep.apply, WebStep.splitLabels] at h2
    | zip a b =>
      simp [FoamPiece.source] at hlen
      omega
    | cap a b => simp [FoamGen.dom, FoamPiece.bottom] at hdom
    | unzip a b => simp [FoamGen.dom, FoamPiece.bottom] at hdom
    | assoc a b c => simp [FoamGen.dom, FoamPiece.bottom] at hdom
    | coassoc a b c => simp [FoamGen.dom, FoamPiece.bottom] at hdom
    | interchange a b c => simp [FoamGen.dom, FoamPiece.bottom] at hdom
    | interchangeInv a b c => simp [FoamGen.dom, FoamPiece.bottom] at hdom

/-- The number of layers of a diagram as a power of a variable. -/
private noncomputable def dotCount : FoamCell ℚ →ₐ[ℚ] Polynomial ℚ :=
  FreeAlgebra.lift ℚ fun _ => Polynomial.X

private theorem dotCount_whisk (u v : List WebStep) (m : FoamCell ℚ) :
    dotCount (whisk ℚ u v m) = dotCount m := by
  have h : dotCount.comp (whisk ℚ u v) = dotCount := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [dotCount]
  exact DFunLike.congr_fun h m

/-- Spans of foams out of the identity web of one point labelled `1` stay on that web. -/
private theorem cells_one {n : ℕ} {y : List WebStep} (hy : y ≠ []) {m : FoamCell ℚ}
    (hm : m ∈ foamCells ℚ n (some [1]) [] y) : m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm => exact absurd (diag_one hm.choose_spec.1).1 hy
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- On one `1`-facet a foam acts by its polynomial in the dot. -/
private theorem stateOp_eq_eval {n : ℕ} (x : Fin n → ℚ) (i : Fin n) {m : FoamCell ℚ}
    (hm : m ∈ foamCells ℚ n (some [1]) [] []) :
    stateOp (foamLoc x) m
        (single (pathOf [[] ++ [({i} : Finset (Fin n))] ++ []]) 1) =
      (dotCount m).eval (x i) •
        single (pathOf [[] ++ [({i} : Finset (Fin n))] ++ []]) (1 : ℚ) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    have hd' := (diag_one hd).2
    clear hd
    induction d with
    | nil => simp
    | cons l d ih =>
      have e : FreeAlgebra.ι ℚ l = pieceCell ℚ [] (.dot 1 0) [] := by
        rw [hd' l List.mem_cons_self]
        simp [pieceCell, FoamPiece.labels, eraseZeros]
      rw [List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply, e,
        stateOp_dot x (L := []) (R := []) (CL := []) (CR := []) (S := {i}) (a := 1)
          rfl rfl 0, map_smul, ih fun l hl => hd' l (List.mem_cons_of_mem _ hl),
        Fin.val_zero, Nat.zero_add, elemOn_singleton, smul_smul, map_mul,
        Polynomial.eval_mul]
      simp [dotCount, pieceCell, FoamPiece.labels]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb, map_add, Polynomial.eval_add, add_smul]
  | smul c a _ ha =>
    rw [map_smul, LinearMap.smul_apply, ha, map_smul, Polynomial.eval_smul, smul_assoc]

/-- In `nFoam•` fewer than `n` dots on a `1`-facet are not a relation, nor a consequence of
relations. -/
theorem dot_pow_notMem_bulletIdeal (n d : ℕ) (hd : d < n) :
    pieceCell ℚ [] (.dot 1 0) [] ^ d ∉
      ideal ℚ (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel ℚ n) (some [1])
        [] [] := by
  intro hm
  suffices h : ∀ m ∈ ideal ℚ (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel ℚ n)
      (some [1]) [] [], (Polynomial.X : Polynomial ℚ) ^ n ∣ dotCount m by
    have h' := h _ hm
    rw [map_pow] at h'
    simp [dotCount, pieceCell, FoamPiece.labels] at h'
    rw [pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X] at h'
    omega
  intro m hm
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρ, hρc, hα, hβ, rfl⟩ := hm
    rw [map_mul, map_mul, dotCount_whisk]
    by_cases hx : u ++ x' ++ v = []
    swap
    · simp [cells_one hx hα]
    simp only [List.append_eq_nil_iff] at hx
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hx
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    simp only [wordAct_nil] at hρ hρc
    by_cases hy : y' = []
    swap
    · simp [cells_one hy hρc]
    subst hy
    rcases hρ with (h | ⟨L, R, ho, -, -, rfl⟩) | h
    · rw [show dotCount ρ = 0 from Polynomial.funext fun t => ?_]
      · exact dvd_zero _
      have hn : 0 < n := by omega
      let x : Fin n → ℚ := fun i => t + (i : ℕ)
      have hinj : Function.Injective x := fun i j e => Fin.ext (by simpa [x] using e)
      have h0 := stateOp_foamRel hinj h
        (c := visible ([] ++ [({⟨0, hn⟩} : Finset (Fin n))] ++ []))
        (c' := visible ([] ++ [({⟨0, hn⟩} : Finset (Fin n))] ++ []))
        (s := pathOf [[] ++ [({⟨0, hn⟩} : Finset (Fin n))] ++ []])
        ⟨_, rfl, by simp [Colours, visible]⟩ ⟨rfl, rfl⟩
      rw [stateOp_eq_eval x ⟨0, hn⟩ hρc] at h0
      simpa [x, visible] using h0
    · rw [map_pow, show dotCount (pieceCell ℚ L (.dot 1 0) R) = Polynomial.X by
        simp [dotCount, pieceCell, FoamPiece.labels]]
    · obtain ⟨p, g, q, g', r, -, -, rfl⟩ := h
      simp [dotCount]
  | zero => simp
  | add a b _ _ ha hb => simpa using dvd_add ha hb
  | smul c a _ ha => simpa [Algebra.smul_def] using dvd_mul_of_dvd_right ha _

end FoamCat.SymModel
