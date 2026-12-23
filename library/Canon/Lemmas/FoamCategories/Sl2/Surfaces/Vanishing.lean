/-
The surfaces of relations between sl2 foams evaluate to zero.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Kills
import Canon.Lemmas.FoamCategories.Sl2.LocalRelations
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Action
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Values

/-!
# The surfaces of relations

The colourings of a web that shows a ladder are the paths of colourings of the ladder, together with
what lies outside.  So the closed surfaces of a combination of elementary foams are evaluated by the
evaluation of the combination, and those of a relation evaluate to zero.

* `FoamCat.Sl2.isPath_rowPath`, `FoamCat.Sl2.eq_of_rowPath_eq`: the paths of families of heights.
* `FoamCat.Sl2.map_surfaceValue`: closed surfaces through coloured ladders.
* `FoamCat.Sl2.surfaceValues_eq_zero`: relations.
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {H₀ H H' : ℤ × ℤ →₀ ℤ} {w w' : Rows m}

/-- The colourings of a ladder are a chain. -/
theorem isChain_rowPath (hH : Shows ℓ (w ++ w') H) (b : HeightFamily H 2) :
    IsChain Colouring.rungMove w'.reduceOption (rowPath b.1 w' w.length) := by
  induction w' generalizing w with
  | nil => exact ⟨_, rfl⟩
  | cons r w' ih =>
    have h := ih (w := w ++ [r]) (by simpa using hH)
    have e := rowPath_eq_cons (w := w ++ [r]) (w' := w') (by simpa using hH) b
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.cast_add,
      Nat.cast_one] at h e
    cases r with
    | none => exact h
    | some r =>
      rw [List.reduceOption_cons_of_some, rowPath, e]
      exact ⟨_, _, _, rfl, rungMove_levelColouring b.2 hH, e ▸ h⟩

/-- The colourings of a ladder are a path. -/
theorem isPath_rowPath (hH : Shows ℓ w H) (b : HeightFamily H 2) :
    IsPath Colouring.fits Colouring.rungMove (some ℓ) w.reduceOption (rowPath b.1 w 0) := by
  refine ⟨by simpa using isChain_rowPath (w := []) hH b, levelColouring m b.1 w.length, ?_, ?_⟩
  · have := rowPath_append b.1 w [] 0
    rw [List.append_nil, zero_add] at this
    rw [this, rowPath, List.getLast?_concat]
  · obtain ⟨ℓ', h, hs⟩ := hH.succ (j := w.length) le_rfl
    rw [List.drop_length] at h
    obtain rfl := Option.some_injective _ h
    refine congrArg some (funext fun s => Fin.ext ?_)
    have h₀ := apply_succ b.2 hH (j := w.length) le_rfl 0 s
    have h₁ := apply_succ b.2 hH (j := w.length) le_rfl 1 s
    have hsum : ∀ q, b.1 0 q + b.1 1 q = H q := fun q =>
      (Fin.sum_univ_two fun x => b.1 x q).symm.trans (b.2.sum_apply q)
    have hs := hs s
    rw [← hsum, ← hsum, h₀, h₁] at hs
    change _ = (levelColouring m b.1 w.length (finTwoEquiv 0) s).toNat +
      (levelColouring m b.1 w.length (finTwoEquiv 1) s).toNat
    generalize levelColouring m b.1 w.length (finTwoEquiv 0) s = R at hs ⊢
    generalize levelColouring m b.1 w.length (finTwoEquiv 1) s = R' at hs ⊢
    cases R <;> cases R' <;> simp at hs ⊢ <;> omega

/-- The heights of a family are determined by those outside a ladder and the path of the ladder. -/
theorem eq_of_rowPath_eq (hH : Shows ℓ w H) {a b : HeightFamily H 2}
    (hout : IsOutside m w.length b.1 a.1) (h : rowPath a.1 w 0 = rowPath b.1 w 0) : a = b := by
  have hrow : ∀ x, ∀ j : ℕ, j ≤ w.length → ∀ i : ℕ, i ≤ m → a.1 x (i, j) = b.1 x (i, j) := by
    intro x j hj i
    induction i with
    | zero => exact fun _ => hout x 0 j (by simp)
    | succ i ih =>
      intro hi
      have h₁ := apply_succ a.2 hH hj x ⟨i, hi⟩
      have h₂ := apply_succ b.2 hH hj x ⟨i, hi⟩
      push_cast at h₁ h₂ ⊢
      rw [h₁, h₂, ih (by omega), levelColouring_eq_of_rowPath_eq hH hH h hj]
  refine Subtype.ext (funext fun x => Finsupp.ext fun ⟨i, j⟩ => ?_)
  by_cases hij : 0 < i ∧ i < m ∧ 0 < j ∧ j < w.length
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hij.1.le
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hij.2.2.1.le
    exact hrow x j (by omega) i (by omega)
  · exact hout x i j hij

variable {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2}

/-- The entry of the combination of coloured ladders of a foam at the path of a family. -/
theorem foamVector_apply (hH : Shows ℓ w H) (F : FoamBetween PlaneWeb.empty (web H))
    (b : HeightFamily H 2) : foamVector φ g F w b.1 (rowPath b.1 w 0) =
      specialValue φ (colourVector 2 F (familyColouring H b.1) * g H b) *
        rowGauge (φ (X 0) - φ (X 1)) b.1 w 0 := by
  classical
  rw [foamVector, pathVector, Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · rw [if_pos (show IsOutside m w.length b.1 b.1 from fun _ _ _ _ => rfl), Finsupp.single_eq_same]
  · intro a _ hab
    split_ifs with hout
    · exact Finsupp.single_eq_of_ne fun h => hab (eq_of_rowPath_eq hH hout h.symm)
    · rfl
  · exact fun h => absurd (Finset.mem_univ b) h

/-- The factors of coloured rungs are not zero. -/
theorem rowGauge_ne_zero {δ : K} (hδ : δ ≠ 0) (b : Fin 2 → ℤ × ℤ →₀ ℤ) (w : Rows m) (j : ℤ) :
    rowGauge δ b w j ≠ 0 := by
  have hr : ∀ (j : ℤ) (r : Rung m), rungGauge δ b j r ≠ 0 := fun j r => by
    cases r with
    | single a =>
      simp only [rungGauge]
      split_ifs
      exacts [one_ne_zero, zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero), hδ]
    | double a => exact one_ne_zero
  induction w generalizing j with
  | nil => exact one_ne_zero
  | cons r w ih =>
    cases r
    exacts [ih _, mul_ne_zero (hr _ _) (ih _)]

/-- The value of a closed foam through the families of a web in the middle. -/
theorem map_polynomialValue_stack (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (F : FoamBetween PlaneWeb.empty (web H)) (G : FoamBetween (web H) PlaneWeb.empty) :
    φ ((F.stack G).toDecoratedFoam.polynomialValue 2 ℤ).1 = ∑ b : HeightFamily H 2,
      specialValue φ (colourVector 2 F (familyColouring H b.1) * g H b) *
        specialValue φ (colourCovector 2 G (familyColouring H b.1) / g H b) := by
  have hφ' := injective_of_ne hφ
  have h := (algebraMap_polynomialValue_int F G).trans
    (sum_colourVector_mul F (colourCovector 2 G))
  have hv := fun b : HeightFamily H 2 =>
    colourVector_mem_specialisable hφ' F (familyColouring H b.1)
  have hc := fun b : HeightFamily H 2 =>
    colourCovector_mem_specialisable hφ' G (familyColouring H b.1)
  have hu := fun b : HeightFamily H 2 => hg.isSpecialUnit hφ' b
  rw [← specialValue_algebraMap φ]
  refine (congrArg (specialValue φ) h).trans ((specialValue_sum fun b _ =>
    mul_mem (hv b) (hc b)).trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [← specialValue_mul (mul_mem (hv b) (hu b).1) (div_eq_mul_inv (colourCovector 2 G _) _ ▸
    mul_mem (hc b) (hu b).inv.1)]
  refine congrArg (specialValue φ) ?_
  have := hg.ne_zero b
  field_simp

variable {p q : Rows m} {c : Cell m}
  {ψ : FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → Polynomial ℤ}

/-- **The values of surfaces through coloured ladders.**  The closed surfaces of a combination of
elementary foams are evaluated by the evaluation of the combination. -/
theorem map_surfaceValue {θ : Polynomial ℤ →+* K}
    (hθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s))
    (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0) (hg : IsGauge g)
    (h : (c, ψ) ∈ surfaceValues ℓ p q H₀ H) (A : FoamBetween PlaneWeb.empty (web H₀))
    (B : FoamBetween (web H) PlaneWeb.empty) :
    θ (ψ A B) = ∑ b : HeightFamily H 2, Colouring.evaluation (dotVar φ) c (foamVector φ g A p b.1)
      (rowPath b.1 q 0) * ((rowGauge (φ (X 0) - φ (X 1)) b.1 q 0)⁻¹ *
        specialValue φ (colourCovector 2 B (familyColouring H b.1) / g H b)) := by
  induction h using surfaceValues_induction with
  | drawn d n T hd =>
    rw [← hθ]
    refine (map_mul φ n.1 _).trans ?_
    rw [map_polynomialValue_stack hφ hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hr := rowGauge_ne_zero (sub_ne_zero.2 hφ) b.1 q 0
    rw [← hd.foamVector_eq hφ h0 hg A b.1, Finsupp.smul_apply, foamVector_apply hd.shows,
      smul_eq_mul]
    field_simp
  | zero => simp [Colouring.evaluation]
  | add c ψ c' ψ' _ _ h h' =>
    simp only [map_add, h, h', ← Finset.sum_add_distrib, Colouring.evaluation, LinearMap.add_apply,
      Finsupp.add_apply, add_mul]
  | smul r c ψ _ h =>
    simp only [map_zsmul, h, Finset.smul_sum, Colouring.evaluation, LinearMap.smul_apply,
      Finsupp.smul_apply, smul_mul_assoc]

/-- A drawn diagram starts at a web that shows its lower rows. -/
theorem Draws.shows_start {d n} {T : Continuation H₀ H} (h : Draws ℓ p q d n T) : Shows ℓ p H₀ := by
  induction h <;> assumption

/-- **The surface of a relation evaluates to zero** however it is closed off. -/
theorem surfaceValues_eq_zero (h : (c, ψ) ∈ surfaceValues ℓ p q H₀ H)
    (hc : c ∈ foamIdeal (some ℓ) p.reduceOption q.reduceOption) : ψ = 0 := by
  obtain ⟨g, hg⟩ := exists_gauge 2
  let θ : Polynomial ℤ →+* FractionRing (Polynomial ℤ) := algebraMap _ _
  let φ : MvPolynomial (Fin 2) ℤ →+* FractionRing (Polynomial ℤ) :=
    θ.comp (MvPolynomial.aeval ![Polynomial.X, -Polynomial.X]).toRingHom
  have hθ : Function.Injective θ := IsFractionRing.injective _ _
  have h₀ : φ (X 0) = θ Polynomial.X := by simp [φ]
  have h₁ : φ (X 1) = -θ Polynomial.X := by simp [φ]
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => Polynomial.X_ne_zero (R := ℤ)
    (self_eq_neg.1 (hθ ((h₀.symm.trans (h.trans h₁)).trans (map_neg θ _).symm)))
  have hsum : φ (X 0) + φ (X 1) = 0 := by rw [h₀, h₁, add_neg_cancel]
  by_cases hd : ∃ d n, ∃ T : Continuation H₀ H, Draws ℓ p q d n T
  · obtain ⟨d, n, T, hd⟩ := hd
    have hp := hd.shows_start
    funext A B
    refine hθ ((map_surfaceValue (fun _ => rfl) hφ hsum hg h A B).trans ?_)
    rw [Pi.zero_apply, Pi.zero_apply, map_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hx : dotVar φ false ≠ dotVar φ true := fun e => hφ (neg_injective e)
    have hx' : dotVar φ false + dotVar φ true = 0 := by
      rw [dotVar, dotVar, ← neg_add]
      exact neg_eq_zero.2 hsum
    have hv : Colouring.evaluation (dotVar φ) c (foamVector φ g A p b.1) = 0 := by
      rw [foamVector, pathVector, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs
      · have hs := isPath_rowPath hp a
        rw [← Finsupp.smul_single_one, map_smul, (Colouring.evaluation_eq_zero_iff hx
          (mem_foamCells_of_mem_surfaceValues h) hs).2
            (Colouring.pathOp_eq_zero_of_mem_ideal_relations hx hx' hc
              (Finsupp.single_mem_supported _ 1 hs)), smul_zero]
      · exact map_zero _
    rw [hv, Finsupp.zero_apply, zero_mul]
  · clear hc
    induction h using surfaceValues_induction with
    | drawn d n T h => exact absurd ⟨d, n, T, h⟩ hd
    | zero => rfl
    | add c ψ c' ψ' _ _ h h' => simp [h, h', Pi.zero_def]
    | smul r c ψ _ h => simp [h, Pi.zero_def]

end FoamCat.Sl2
