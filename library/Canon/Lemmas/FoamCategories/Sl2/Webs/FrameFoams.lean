/-
Combinations of membranes and dots in a frame.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.DrawnPieces
import Canon.Lemmas.FoamCategories.Sl2.Webs.DrawnMovies
import Canon.Lemmas.FoamCategories.Sl2.Webs.MoveValues

/-!
# Foams in a frame

A frame consists of the columns `0` to `m` and the rows `0` to `L` of bricks.  Membranes at its
inner bricks and dots on the segments between its bricks do not change a web outside.

* `FoamCat.Sl2.frameValues`: combinations of composites of them, with the values of their closures.
* `FoamCat.Sl2.frameFoams`, `FoamCat.Sl2.mul_mem_frameFoams`: composites of combinations.
* `FoamCat.Sl2.exists_mem_frameValues`: the combinations of elementary foams between ladders.
-/

open GlFoam GlFoam.Brick PresentedBicategory
open Finsupp (single)
open MvPolynomial (X)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2

variable {m L : ℕ} {H₀ H H' : ℤ × ℤ →₀ ℤ} {ℓ : Labels m} {p q w w' : Rows m}

/-- The membranes of a composite are at inner bricks of the frame. -/
def IsInner (m L : ℕ) (l : List Move) : Prop :=
  ∀ p c, Move.membrane p c ∈ l → 0 < p.1 ∧ p.1 < m ∧ 0 < p.2 ∧ p.2 < L

/-- Combinations of composites of membranes at inner bricks of the frame and of dots in it, from the
web of `H₀` to that of `H`, with the values of their closures. -/
def frameValues (m L : ℕ) (H₀ H : ℤ × ℤ →₀ ℤ) : Submodule ℤ (FreeAlgebra (SymPoly 2 ℤ) Move ×
    (FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X])) :=
  Submodule.span ℤ {x | ∃ (l : List Move) (T : Continuation H₀ H) (e : ℤ) (s : SymPoly 2 ℤ) (k : ℕ),
    IsComposite (ladderBricks m L) l T e ∧ IsInner m L l ∧ s.1.IsHomogeneous k ∧
      x = (s • (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod, fun A B =>
        oppositeValue (s * ((T _ A).stack B).toDecoratedFoam.polynomialValue 2 ℤ))}

/-- They are sums of combinations of one degree. -/
theorem frameValues_le : frameValues m L H₀ H ≤ ⨆ d, compositeValues (ladderBricks m L) H₀ H d :=
  Submodule.span_le.2 fun _ ⟨l, T, e, s, k, hT, _, hs, hx⟩ =>
    le_iSup (fun d => compositeValues (ladderBricks m L) H₀ H d) (e + 2 * k)
      (Submodule.subset_span ⟨l, T, e, s, k, hT, hs, rfl, hx⟩)

/-- Combinations of composites of membranes at inner bricks of the frame and of dots in it. -/
def frameFoams (m L : ℕ) (H₀ H : ℤ × ℤ →₀ ℤ) : Submodule ℤ (FreeAlgebra (SymPoly 2 ℤ) Move) :=
  (frameValues m L H₀ H).map (LinearMap.fst ℤ _ _)

/-- **Composites of combinations** are combinations of composites. -/
theorem mul_mem_frameFoams {F F' : FreeAlgebra (SymPoly 2 ℤ) Move} (h : F ∈ frameFoams m L H₀ H)
    (h' : F' ∈ frameFoams m L H H') : F * F' ∈ frameFoams m L H₀ H' := by
  rw [frameFoams, frameValues, Submodule.map_span] at h h' ⊢
  induction h, h' using Submodule.span_induction₂ with
  | mem_mem F F' h h' =>
    obtain ⟨_, ⟨l, T, e, s, k, hT, hl, hs, rfl⟩, rfl⟩ := h
    obtain ⟨_, ⟨l', T', e', s', k', hT', hl', hs', rfl⟩, rfl⟩ := h'
    refine Submodule.subset_span ⟨_, ⟨l ++ l', _, _, s * s', _, hT.trans hT', fun p c hp =>
      (List.mem_append.1 hp).elim (hl p c) (hl' p c), hs.mul hs', rfl⟩, ?_⟩
    simp [smul_smul, mul_comm]
  | zero_left => rw [zero_mul]; exact zero_mem _
  | zero_right => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

/-! ### Ladders -/

/-- A membrane at an inner brick continues a composite. -/
theorem IsComposite.exists_inner {l : List Move} {T : Continuation H₀ H} {e : ℤ}
    (h : IsComposite (ladderBricks m L) l T e) (hl : IsInner m L l)
    {S : FoamBetween (web H) (web H')} (hS : IsMembrane S) (r : Step m) {k : ℕ} (hk : k + 1 < L)
    {c : ℤ} (hc : |c| = 1 ∨ |c| = 2)
    (hH' : H' = H + single (((r.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) c) : ∃ (l : List Move) (e : ℤ),
      IsComposite (ladderBricks m L) l (fun Γ X => (T Γ X).stack S) e ∧ IsInner m L l := by
  have hr := r.2.2
  refine ⟨_, _, h.membrane (mem_ladderBricks r.2 hk.le) hc hH' hS, fun p d hp => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hl p d hp
  · obtain ⟨rfl, -⟩ := Move.membrane.inj (List.mem_singleton.1 hp)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega

/-- The surfaces of composites of elementary foams between ladders are composites of membranes at
inner bricks and of dots. -/
theorem Draws.exists_isComposite {d n} {T : Continuation H₀ H} (h : Draws ℓ p q d n T) :
    q.length = p.length ∧ ∃ (l : List Move) (e : ℤ) (k : ℕ),
      IsComposite (ladderBricks m p.length) l T e ∧ IsInner m p.length l ∧ n.1.IsHomogeneous k := by
  have row : ∀ {w w' : Rows m} {x₁ x₂ y₁ y₂ : Option (Rung m)} {r : Rung m} {H H' : ℤ × ℤ →₀ ℤ}
      {T : Continuation H₀ H} {S : FoamBetween (web H) (web H')} {l : List Move} {e : ℤ},
      IsMembrane S → Shows ℓ (w ++ [x₁, x₂] ++ w') H → Shows ℓ (w ++ [y₁, y₂] ++ w') H' →
        (w ++ [x₁, x₂] ++ w').length = p.length →
          x₂ = none ∧ y₂ = some r ∨ x₂ = some r ∧ y₂ = none →
            IsComposite (ladderBricks m p.length) l T e → IsInner m p.length l →
              ∃ (l : List Move) (e : ℤ), IsComposite (ladderBricks m p.length) l
                (fun Γ X => (T Γ X).stack S) e ∧ IsInner m p.length l := by
    intro w w' x₁ x₂ y₁ y₂ r H H' T S l e hS hH hH' hlen h hl hin
    obtain ⟨b, ε, k, -, -, -, hd, -⟩ := hS.exists_matrix
    have hw : w.length + 1 < p.length := by
      rw [← hlen]
      simp
    have hlab : |((r.step.1 : ℤ) * r.label : ℤ)| = 1 ∨ |((r.step.1 : ℤ) * r.label : ℤ)| = 2 := by
      rcases Int.units_eq_one_or r.step.1 with h | h <;> rw [h] <;> cases r <;> simp [Rung.label]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, hc⟩ := hH.eq_brick hH' hd (r := r) rfl
      exact hl.exists_inner hin hS r.step hw (hc ▸ hlab) hd
    · have hd' : H = H' + single b (-(ε * k)) := by rw [hd, Finsupp.single_neg]; abel
      obtain ⟨rfl, hc⟩ := hH'.eq_brick hH hd' (r := r) rfl
      exact hl.exists_inner hin hS r.step hw (by rwa [← hc, abs_neg] at hlab) hd
  induction h with
  | refl h =>
    exact ⟨rfl, [], 0, 0, .nil, fun p c hp => by simp at hp, MvPolynomial.isHomogeneous_one _ _⟩
  | up r h hS h' ih =>
    obtain ⟨hlen, l, e, k, hl, hin, hn⟩ := ih
    obtain ⟨l', e', h₁, h₂⟩ := row hS h.shows h' hlen (.inr ⟨rfl, rfl⟩) hl hin
    exact ⟨by simpa using hlen, l', e', k, h₁, h₂, hn⟩
  | down r h hS h' ih =>
    obtain ⟨hlen, l, e, k, hl, hin, hn⟩ := ih
    obtain ⟨l', e', h₁, h₂⟩ := row hS h.shows h' hlen (.inl ⟨rfl, rfl⟩) hl hin
    exact ⟨by simpa using hlen, l', e', k, h₁, h₂, hn⟩
  | move x hx hr h hS h' ih =>
    obtain ⟨hlen, l, e, k, hl, hin, hn⟩ := ih
    obtain ⟨x₁, x₂, y₁, y₂, r, rfl, rfl, hxy⟩ := hx.exists_eq
    obtain ⟨l', e', h₁, h₂⟩ := row hS h.shows h' hlen hxy hl hin
    exact ⟨by simpa using hlen, l', e', k, h₁, h₂, (MvPolynomial.mem_homogeneousSubmodule _ _).1
      (Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ _ _) _ hn)⟩
  | @exchange w w' d n a b H H' H'' T S S' x hx hr h hS hS' hb h' ih =>
    obtain ⟨hlen, l, e, k, hl, hin, hn⟩ := ih
    have hab : a.2 ≠ b.2 := by
      have := x.2.2.2
      rw [hx] at this
      exact this
    have hw : w.length + 1 < p.length := by
      rw [← hlen]
      simp
    obtain ⟨_, _, _, -, -, -, h₁, -⟩ := hS.exists_matrix
    obtain ⟨_, _, _, -, -, -, h₂, -⟩ := hS'.exists_matrix
    obtain ⟨⟨rfl, e₁⟩, rfl, e₂⟩ := exchange_bricks hab h.shows hb h' h₁ h₂
    have unit : ∀ u : ℤˣ, |(u : ℤ)| = 1 := fun u => by
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    obtain ⟨l', e', hl', hin'⟩ := hl.exists_inner hin hS b hw (.inl (by rw [e₁, abs_neg, unit])) h₁
    obtain ⟨l', e', hl', hin'⟩ := hl'.exists_inner hin' hS' a hw (.inl (by rw [e₂, unit])) h₂
    exact ⟨by simpa using hlen, l', e', k, hl', hin', hn⟩
  | @dot w w' d n j H T x hx hr h e he ih =>
    obtain ⟨hlen, l, c, k, hl, hin, hn⟩ := ih
    have hw : (w.length : ℤ) ≤ p.length := by
      rw [← hlen]
      simp
    have hj := j.2
    refine ⟨hlen, _, _, k, hl.dot e ?_ ?_, fun p c hp => hin p c ?_, hn.neg⟩
    · rw [he]
      simp only [ladderBricks, leftBrick, Set.mem_ofPred_eq]
      omega
    · rw [he]
      simp only [ladderBricks, rightBrick, Set.mem_ofPred_eq]
      omega
    · simpa using hp
  | @rungDot w w' d n a H T x hx hr h e he ih =>
    obtain ⟨hlen, l, c, k, hl, hin, hn⟩ := ih
    have hw : (w.length : ℤ) + 1 ≤ p.length := by
      rw [← hlen]
      simp
    have ha := a.2.2
    refine ⟨hlen, _, _, k, hl.dot e ?_ ?_, fun p c hp => hin p c ?_, hn.neg⟩
    · rw [he]
      simp only [ladderBricks, leftBrick, Set.mem_ofPred_eq]
      omega
    · rw [he]
      simp only [ladderBricks, rightBrick, Set.mem_ofPred_eq]
      omega
    · simpa using hp
  | param x hx hr h ih =>
    obtain ⟨hlen, l, e, k, hl, hin, hn⟩ := ih
    exact ⟨hlen, l, e, 2 + k, hl, hin, (((MvPolynomial.isHomogeneous_X_pow 0 2).add
      ((MvPolynomial.isHomogeneous_X _ 0).mul (MvPolynomial.isHomogeneous_X _ 1))).add
        (MvPolynomial.isHomogeneous_X_pow 1 2)).mul hn⟩

/-- **Combinations of elementary foams between ladders** are drawn by membranes and dots in a
frame. -/
theorem exists_mem_frameValues {c : Cell m} {ψ} (h : (c, ψ) ∈ surfaceValues ℓ p q H₀ H) :
    ∃ F, (F, ψ) ∈ frameValues m p.length H₀ H := by
  induction h using surfaceValues_induction with
  | drawn d n T h =>
    obtain ⟨-, l, e, k, hl, hin, hn⟩ := h.exists_isComposite
    exact ⟨_, Submodule.subset_span ⟨l, T, e, n, k, hl, hin, hn, rfl⟩⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add c ψ c' ψ' _ _ h h' =>
    obtain ⟨F, hF⟩ := h
    obtain ⟨F', hF'⟩ := h'
    exact ⟨F + F', add_mem hF hF'⟩
  | smul a c ψ _ h =>
    obtain ⟨F, hF⟩ := h
    exact ⟨a • F, Submodule.smul_mem _ a hF⟩

end FoamCat.Sl2
