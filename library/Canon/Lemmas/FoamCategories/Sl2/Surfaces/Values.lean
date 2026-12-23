/-
The values of the surfaces of combinations of elementary sl2 foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamCalculus
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Composites
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Existence
import Canon.Lemmas.LinkPoly.FoamEvaluation.FullWebs
import Mathlib.Algebra.Polynomial.Expand

/-!
# The values of surfaces

The surface of a combination of elementary foams is closed off by real foams into its lower web and
out of its upper web and evaluated at two opposite variables.

* `FoamCat.Sl2.oppositeValue`: a symmetric polynomial at a variable and its negative.
* `FoamCat.Sl2.surfaceValues`: combinations of foams with the values of their surfaces.
* `FoamCat.Sl2.exists_mem_surfaceValues_of_mem_foamCells`: combinations of foams have surfaces.
* `FoamCat.Sl2.exists_mul_mem_surfaceValues`: the values of composites through a web all of whose
  edges are labelled `2`.
-/

open PresentedBicategory GlFoam GlFoam.Brick Polynomial

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {ℓ : Labels m} {u v : List (Rung m)} {p q r : Rows m} {H₀ H₁ H : ℤ × ℤ →₀ ℤ}
  {d : List (Layer (Rung m) (Gen m))} {n : SymPoly 2 ℤ} {T : Continuation H₀ H} {c c' : Cell m}

/-- A symmetric polynomial in two variables at a variable and its negative. -/
noncomputable def oppositeValue : SymPoly 2 ℤ →ₐ[ℤ] ℤ[X] :=
  (MvPolynomial.aeval ![X, -X]).comp (MvPolynomial.symmetricSubalgebra (Fin 2) ℤ).val

/-- The sphere with three dots is the square of the variable. -/
theorem oppositeValue_sphereValue : oppositeValue sphereValue = X ^ 2 := by
  simp only [oppositeValue, sphereValue, AlgHom.comp_apply, Subalgebra.coe_val, map_add, map_mul,
    map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The values of symmetric polynomials are polynomials in the square of the variable. -/
theorem exists_expand_eq (s : SymPoly 2 ℤ) : ∃ f : ℤ[X], expand ℤ 2 f = oppositeValue s := by
  have h : (oppositeValue s).comp (-X) = oppositeValue s := by
    have e : oppositeValue s = MvPolynomial.aeval ![X, -X] s.1 := rfl
    have hs := s.2 (Equiv.swap 0 1)
    rw [e]
    conv_rhs => rw [← hs, MvPolynomial.aeval_rename]
    rw [show ∀ g : ℤ[X], g.comp (-X) = aeval (-X : ℤ[X]) g from fun g => rfl,
      ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext i
    fin_cases i <;> simp
  refine ⟨contract 2 (oppositeValue s), Polynomial.ext fun k => ?_⟩
  rw [coeff_expand two_pos]
  split_ifs with hk
  · rw [coeff_contract two_ne_zero, Nat.div_mul_cancel hk]
  · have hc := congrArg (fun g : ℤ[X] => g.coeff k) h
    rw [show (-X : ℤ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff,
      Odd.neg_one_pow (Nat.not_even_iff_odd.1 fun e => hk e.two_dvd)] at hc
    omega

/-- The rows of a move between two rows show its two ladders. -/
theorem IsTwoRow.reduceOption_eq {lo hi : List (Rung m)} {a : Piece m lo hi} {p q : Rows m}
    (h : IsTwoRow a p q) :
    p.reduceOption = a.dom ∧ q.reduceOption = a.cod := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- A drawn list of layers is a diagram between the ladders of its rows. -/
theorem Draws.isDiag (h : Draws ℓ p q d n T) :
    IsDiag Rung.act Gen.reg Gen.dom Gen.cod (some ℓ) p.reduceOption q.reduceOption d := by
  have layer : ∀ {w a b w' : Rows m} {x : List (Rung m)} {d} (g : Gen m),
      IsDiag Rung.act Gen.reg Gen.dom Gen.cod (some ℓ) x (w ++ a ++ w').reduceOption d →
      g.reg = wordAct Rung.act w'.reduceOption (some ℓ) → a.reduceOption = g.dom →
      b.reduceOption = g.cod → IsDiag Rung.act Gen.reg Gen.dom Gen.cod (some ℓ) x
        (w ++ b ++ w').reduceOption (d ++ [(w.reduceOption, g, w'.reduceOption)]) :=
    fun g hd hr ha hb => hd.append (isDiag_cons_iff.2 ⟨hr, g.2.2.1,
      by simp only [List.reduceOption_append, ha],
      by simp only [List.reduceOption_append, hb]; rfl⟩)
  induction h with
  | refl _ => exact isDiag_nil _ _
  | up r _ _ _ ih => simpa [List.reduceOption_append] using ih
  | down r _ _ _ ih => simpa [List.reduceOption_append] using ih
  | move g hg hr _ _ _ ih => exact layer g ih hr hg.reduceOption_eq.1 hg.reduceOption_eq.2
  | exchange g hg hr _ _ _ _ _ ih =>
    exact layer g ih hr (by rw [Gen.dom, hg]; rfl) (by rw [Gen.cod, hg]; rfl)
  | dot g hg hr _ _ _ ih =>
    simpa using layer (a := []) (b := []) g (by simpa using ih) hr (by rw [Gen.dom, hg]; rfl)
      (by rw [Gen.cod, hg]; rfl)
  | @rungDot w w' _ _ a _ _ g hg hr _ _ _ ih =>
    have := layer (a := [some (.single a)]) (b := [some (.single a)]) g (by simpa using ih) hr
      (by rw [Gen.dom, hg]; rfl) (by rw [Gen.cod, hg]; rfl)
    simpa using this
  | param g hg hr _ ih =>
    simpa using layer (a := []) (b := []) g (by simpa using ih) hr (by rw [Gen.dom, hg]; rfl)
      (by rw [Gen.cod, hg]; rfl)

/-! ### The values -/

variable (ℓ p q H₀ H) in
/-- Combinations of foams with the values of their surfaces: the surface of a combination, drawn
between the webs of `H₀` and `H`, is closed off by foams into the first and out of the second, and
evaluated at a variable and its negative. -/
noncomputable def surfaceValues : Submodule ℤ (Cell m ×
    (FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X])) :=
  Submodule.span ℤ {x | ∃ d n T, Draws ℓ p q d n T ∧ x = ((d.map (FreeAlgebra.ι ℤ)).prod,
    fun A B => oppositeValue (n * ((T _ A).stack B).toDecoratedFoam.polynomialValue 2 ℤ))}

variable {φ : FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X]}

/-- A combination with a surface is a combination of diagrams. -/
theorem mem_foamCells_of_mem_surfaceValues (h : (c, φ) ∈ surfaceValues ℓ p q H₀ H) :
    c ∈ foamCells (some ℓ) p.reduceOption q.reduceOption := by
  have : surfaceValues ℓ p q H₀ H ≤
      (foamCells (some ℓ) p.reduceOption q.reduceOption).comap (LinearMap.fst ℤ _ _) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, n, T, h, rfl⟩
    exact Submodule.subset_span ⟨d, h.isDiag, rfl⟩
  exact this h

/-- The values of a surface come from symmetric polynomials. -/
theorem exists_oppositeValue_eq (h : (c, φ) ∈ surfaceValues ℓ p q H₀ H)
    (A : FoamBetween PlaneWeb.empty (web H₀)) (B : FoamBetween (web H) PlaneWeb.empty) :
    ∃ s, oppositeValue s = φ A B := by
  have : surfaceValues ℓ p q H₀ H ≤ (oppositeValue.toLinearMap.range).comap
      ((LinearMap.proj B).comp ((LinearMap.proj A).comp (LinearMap.snd ℤ (Cell m) _))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, n, T, h, rfl⟩
    exact ⟨_, rfl⟩
  exact this h

/-- The surface of a diagram. -/
theorem Draws.mem_surfaceValues (h : Draws ℓ p q d n T) : ((d.map (FreeAlgebra.ι ℤ)).prod,
    fun A B => oppositeValue (n * ((T _ A).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
      surfaceValues ℓ p q H₀ H :=
  Submodule.subset_span ⟨d, n, T, h, rfl⟩

theorem zero_mem_surfaceValues : (0, fun _ _ => 0) ∈ surfaceValues ℓ p q H₀ H :=
  zero_mem _

theorem add_mem_surfaceValues {φ'} (h : (c, φ) ∈ surfaceValues ℓ p q H₀ H)
    (h' : (c', φ') ∈ surfaceValues ℓ p q H₀ H) :
    (c + c', fun A B => φ A B + φ' A B) ∈ surfaceValues ℓ p q H₀ H :=
  add_mem h h'

theorem smul_mem_surfaceValues (a : ℤ) (h : (c, φ) ∈ surfaceValues ℓ p q H₀ H) :
    (a • c, fun A B => a • φ A B) ∈ surfaceValues ℓ p q H₀ H :=
  Submodule.smul_mem _ a h

/-- What holds for surfaces of diagrams and passes to combinations holds for the surfaces of
combinations. -/
theorem surfaceValues_induction
    {motive : ∀ c φ, (c, φ) ∈ surfaceValues ℓ p q H₀ H → Prop}
    (drawn : ∀ d n T (h : Draws ℓ p q d n T), motive _ _ h.mem_surfaceValues)
    (zero : motive _ _ zero_mem_surfaceValues)
    (add : ∀ c φ c' φ' h h', motive c φ h → motive c' φ' h' →
      motive _ _ (add_mem_surfaceValues h h'))
    (smul : ∀ a c φ h, motive c φ h → motive _ _ (smul_mem_surfaceValues a h)) {c φ}
    (h : (c, φ) ∈ surfaceValues ℓ p q H₀ H) : motive c φ h := by
  refine Submodule.span_induction (p := fun x (h : x ∈ surfaceValues ℓ p q H₀ H) =>
    motive x.1 x.2 h) ?_ zero
    (fun _ _ _ _ => add _ _ _ _ _ _) (fun a _ _ => smul a _ _ _) h
  rintro _ ⟨d, n, T, h, rfl⟩
  exact drawn d n T h

/-- The ladders inside a diagram have bounded length. -/
theorem exists_length_le (u : List (Rung m)) (d : List (Layer (Rung m) (Gen m))) :
    ∃ K : ℕ, ∀ d₁ d₂ w, d = d₁ ++ d₂ →
      IsDiag Rung.act Gen.reg Gen.dom Gen.cod (some ℓ) u w d₁ → w.length + 2 ≤ K := by
  induction d generalizing u with
  | nil =>
    refine ⟨u.length + 2, fun d₁ d₂ w h hw => ?_⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
    rw [isDiag_nil_iff.1 hw]
  | cons l d ih =>
    obtain ⟨K, hK⟩ := ih (l.1 ++ l.2.1.cod ++ l.2.2)
    refine ⟨max (u.length + 2) K, fun d₁ d₂ w h hw => ?_⟩
    cases d₁ with
    | nil =>
      rw [← isDiag_nil_iff.1 hw]
      exact le_max_left _ _
    | cons l' d₁ =>
      obtain ⟨rfl, h'⟩ : l = l' ∧ d = d₁ ++ d₂ := by simpa using h
      exact (hK d₁ d₂ w h' (isDiag_cons_iff.1 hw).2.2.2).trans (le_max_right _ _)

/-- **Combinations of foams have surfaces**, given enough rows. -/
theorem exists_mem_surfaceValues_of_mem_foamCells (hc : c ∈ foamCells (some ℓ) u v) :
    ∃ K : ℕ, ∀ (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ), p.reduceOption = u → q.reduceOption = v →
      p.length = q.length → K ≤ p.length → Shows ℓ p H₀ → Shows ℓ q H →
        AgreeOutside m p.length H₀ H → ∃ φ, (c, φ) ∈ surfaceValues ℓ p q H₀ H := by
  induction hc using Submodule.span_induction with
  | mem c h =>
    obtain ⟨d, hd, rfl⟩ := h
    obtain ⟨K, hK⟩ := exists_length_le (ℓ := ℓ) u d
    refine ⟨K, fun p q H₀ H hu hv hpq hl hp hq h => ?_⟩
    subst hu hv
    obtain ⟨n, T, hT⟩ := exists_draws hpq hp hq h hd fun d₁ d₂ w e hw => (hK d₁ d₂ w e hw).trans hl
    exact ⟨_, hT.mem_surfaceValues⟩
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨_, zero_mem_surfaceValues⟩⟩
  | add c c' _ _ h h' =>
    obtain ⟨K, hK⟩ := h
    obtain ⟨K', hK'⟩ := h'
    refine ⟨max K K', fun p q H₀ H hu hv hpq hl hp hq h => ?_⟩
    obtain ⟨φ, hφ⟩ := hK p q H₀ H hu hv hpq ((le_max_left _ _).trans hl) hp hq h
    obtain ⟨ψ, hψ⟩ := hK' p q H₀ H hu hv hpq ((le_max_right _ _).trans hl) hp hq h
    exact ⟨_, add_mem_surfaceValues hφ hψ⟩
  | smul a c _ h =>
    obtain ⟨K, hK⟩ := h
    refine ⟨K, fun p q H₀ H hu hv hpq hl hp hq h => ?_⟩
    obtain ⟨φ, hφ⟩ := hK p q H₀ H hu hv hpq hl hp hq h
    exact ⟨_, smul_mem_surfaceValues a hφ⟩

/-- The values of a combination times a symmetric polynomial are those of a composite: each square
of the variable is a sphere with three dots. -/
theorem exists_mul_oppositeValue (ℓ : Labels m) (v : List (Rung m)) (s : SymPoly 2 ℤ) :
    ∃ x : Cell m, ∀ {p q : Rows m} {H₀ H : ℤ × ℤ →₀ ℤ} {c φ}, q.reduceOption = v →
      (c, φ) ∈ surfaceValues ℓ p q H₀ H →
        (c * x, fun A B => oppositeValue s * φ A B) ∈ surfaceValues ℓ p q H₀ H := by
  obtain ⟨x, hx⟩ : ∃ x : Cell m, ∀ {p q : Rows m} {H₀ H : ℤ × ℤ →₀ ℤ} {c φ}, q.reduceOption = v →
      (c, φ) ∈ surfaceValues ℓ p q H₀ H →
        (c * x, fun A B => X ^ 2 * φ A B) ∈ surfaceValues ℓ p q H₀ H := by
    refine ⟨foamCell (some ℓ) [] .param v, fun {p q H₀ H c φ} hq h => ?_⟩
    induction h using surfaceValues_induction with
    | drawn d n T h =>
      obtain ⟨ℓ', hℓ', -⟩ := h.shows 0 (Nat.zero_le _)
      rw [List.drop_zero] at hℓ'
      have hp : Piece.param.IsFoam ℓ' := ⟨rfl, rfl, trivial⟩
      have h' := (h.param (w := []) (w' := q) ⟨(ℓ', ⟨_, _, .param⟩), hp⟩ rfl
        hℓ'.symm).mem_surfaceValues
      rw [← hq, foamCell, hℓ']
      simpa [hp, mul_assoc, oppositeValue_sphereValue] using h'
    | zero => simpa using zero_mem_surfaceValues
    | add c φ c' φ' _ _ h h' => simpa only [mul_add, add_mul] using add_mem_surfaceValues h h'
    | smul a c φ _ h =>
      simpa only [mul_smul_comm, smul_mul_assoc] using smul_mem_surfaceValues a h
  obtain ⟨f, hf⟩ := exists_expand_eq s
  refine ⟨aeval x f, fun {p q H₀ H c φ} hq h => ?_⟩
  rw [← hf]
  clear hf s
  induction f using Polynomial.induction_on generalizing c φ with
  | C a =>
    simpa [zsmul_eq_mul, mul_comm, (Int.cast_commute a c).eq] using smul_mem_surfaceValues a h
  | add f g hf hg =>
    simpa only [map_add, mul_add, add_mul] using add_mem_surfaceValues (hf h) (hg h)
  | monomial k a ih =>
    have := hx hq (ih h)
    simpa [pow_succ, ← (Commute.self_pow x k).eq, mul_assoc, mul_comm, mul_left_comm] using this

/-- The values of a combination times a symmetric polynomial are those of another combination. -/
theorem exists_mem_surfaceValues_mul (h : (c, φ) ∈ surfaceValues ℓ p q H₀ H) (s : SymPoly 2 ℤ) :
    ∃ c', (c', fun A B => oppositeValue s * φ A B) ∈ surfaceValues ℓ p q H₀ H :=
  (exists_mul_oppositeValue ℓ q.reduceOption s).imp' (c * ·) fun _ hx => hx rfl h

/-- **Composites through a web all of whose edges are labelled `2`**: their values are determined by
those of the factors. -/
theorem exists_mul_mem_surfaceValues (hd : ∀ x, (2 : ℤ) ∣ H₁ x)
    {φ : FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H₁) PlaneWeb.empty → ℤ[X]}
    {ψ : FoamBetween PlaneWeb.empty (web H₁) → FoamBetween (web H) PlaneWeb.empty → ℤ[X]}
    (h : (c, φ) ∈ surfaceValues ℓ p r H₀ H₁) (h' : (c', ψ) ∈ surfaceValues ℓ r q H₁ H) :
    ∃ f, (c * c', f) ∈ surfaceValues ℓ p q H₀ H ∧ ∀ A B Y Z,
      oppositeValue ((Z.stack Y).toDecoratedFoam.polynomialValue 2 ℤ) * f A B = φ A Y * ψ Z B := by
  induction h using surfaceValues_induction with
  | drawn d n T hT =>
    induction h' using surfaceValues_induction with
    | drawn d' n' T' hT' =>
      refine ⟨_, by simpa only [List.map_append, List.prod_append] using
        (hT.trans hT').mem_surfaceValues, fun A B Y Z => ?_⟩
      obtain ⟨B', hB'⟩ := hT'.exists_adjoint B
      simp only [hB', ← map_mul]
      congr 1
      linear_combination n * n' * value_mul_value hd (T _ A) Z B' Y
    | zero => exact ⟨_, by simpa using zero_mem_surfaceValues, by simp⟩
    | add c φ c' φ' _ _ h h' =>
      obtain ⟨f, hf, ef⟩ := h
      obtain ⟨g, hg, eg⟩ := h'
      exact ⟨_, by simpa only [mul_add] using add_mem_surfaceValues hf hg, fun A B Y Z => by
        simp only [mul_add, ef, eg]⟩
    | smul a c φ _ h =>
      obtain ⟨f, hf, ef⟩ := h
      exact ⟨_, by simpa only [mul_smul_comm] using smul_mem_surfaceValues a hf, fun A B Y Z => by
        simp only [mul_smul_comm, ef]⟩
  | zero => exact ⟨_, by simpa using zero_mem_surfaceValues, by simp⟩
  | add c φ c' φ' _ _ h h' =>
    obtain ⟨f, hf, ef⟩ := h
    obtain ⟨g, hg, eg⟩ := h'
    exact ⟨_, by simpa only [add_mul] using add_mem_surfaceValues hf hg, fun A B Y Z => by
      simp only [mul_add, add_mul, ef, eg]⟩
  | smul a c φ _ h =>
    obtain ⟨f, hf, ef⟩ := h
    exact ⟨_, by simpa only [smul_mul_assoc] using smul_mem_surfaceValues a hf, fun A B Y Z => by
      simp only [mul_smul_comm, smul_mul_assoc, ef]⟩

end FoamCat.Sl2
