/-
The values of composites of elementary sl2 foams through operators.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Vanishing
import Canon.Lemmas.FoamCategories.Sl2.Webs.MoveOperators
import Canon.Lemmas.LinkPoly.FoamEvaluation.SpecialVectors

/-!
# The values of composites through operators

A composite of elementary foams between two webs is closed off by foams.  Its value is that of its
operator on functions of pairs of heights.  So a combination of composites whose operator is a
multiple of the identity on the heights of a web is this multiple of the identity of the web.

* `FoamCat.Sl2.map_compositeValue`: the value.
* `FoamCat.Sl2.isScalar_of_moveHom`: multiples of the identity.
-/

open GlFoam GlFoam.Brick FoamBetween
open Finsupp (single)
open MvPolynomial (X)
open scoped Matrix Polynomial

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H₀ H H' : ℤ × ℤ →₀ ℤ}
  {p : ℤ × ℤ} {c d d' : ℤ} {R : Set (ℤ × ℤ)}
  {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2}

/-- The functional on functions of pairs of heights of a foam into a web. -/
def vectorSum (φ : MvPolynomial (Fin 2) ℤ →+* K)
    (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2)
    (A : FoamBetween PlaneWeb.empty (web H)) :
    ((Fin 2 → ℤ × ℤ →₀ ℤ) → K) →ₗ[K] K :=
  ∑ b : HeightFamily H 2, specialValue φ (colourVector 2 A (familyColouring H b.1) * g H b) •
    LinearMap.proj b.1

/-- The functional as a sum. -/
theorem vectorSum_apply (A : FoamBetween PlaneWeb.empty (web H)) (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) :
    vectorSum φ g A v = ∑ b : HeightFamily H 2,
      specialValue φ (colourVector 2 A (familyColouring H b.1) * g H b) * v b.1 := by
  simp [vectorSum]

/-- A membrane on a foam. -/
theorem vectorSum_stack (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (A : FoamBetween PlaneWeb.empty (web H)) {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (hc : c ≠ 0) (hH' : H' = H + single p c) (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) :
    vectorSum φ g (A.stack S) v = vectorSum φ g A (moveOp φ (.membrane p c) v) := by
  classical
  have hφ' := injective_of_ne hφ
  obtain ⟨q, e, k, W, he, hk, hd, hW, hW'⟩ := hS.exists_matrix
  obtain ⟨rfl, rfl⟩ : q = p ∧ e = c.sign := by
    have h := add_left_cancel (hH'.symm.trans hd)
    rcases Finsupp.single_eq_single_iff _ _ _ _ |>.1 h with ⟨rfl, h'⟩ | ⟨h', -⟩
    · refine ⟨rfl, ?_⟩
      rw [h', Int.sign_mul, Int.sign_natCast_of_ne_zero hk.ne', mul_one]
      rcases he with rfl | rfl <;> rfl
    · exact absurd h' hc
  have hm : ∀ b : HeightFamily H 2, colourVector 2 A (familyColouring H b.1) * g H b ∈
      specialisable φ := fun b =>
    mul_mem (colourVector_mem_specialisable hφ' A _) (hg.isSpecialUnit hφ' b).1
  have hW₁ : ∀ b a, W b a ∈ specialisable φ := fun b a => by
    rw [hW']
    split_ifs
    exacts [(isSpecialUnit_signedPower hφ' _ _).1, zero_mem _]
  have hW₂ : ∀ b a, specialValue φ (W b a) = stepMatrix φ q c.sign H H' b a := fun b a => by
    rw [hW', stepMatrix]
    split_ifs
    exacts [rfl, by simpa using specialValue_algebraMap φ 0]
  have key : ∀ a, specialValue φ (colourVector 2 (A.stack S) (familyColouring H' a.1) * g H' a) =
      ∑ b, specialValue φ (colourVector 2 A (familyColouring H b.1) * g H b) *
        stepMatrix φ q c.sign H H' b a := fun a => by
    refine (congrArg (specialValue φ) (congrFun (hg.colourVector_stack A hW) a)).trans
      ((specialValue_sum fun b _ => mul_mem (hm b) (hW₁ b a)).trans
        (Finset.sum_congr rfl fun b _ => ?_))
    rw [specialValue_mul (hm b) (hW₁ b a), hW₂]
  simp only [vectorSum_apply, moveOp_membrane_apply hc hH', key, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- A dot on a foam. -/
theorem vectorSum_withTopDot (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (A : FoamBetween PlaneWeb.empty (web H)) (e : Fin (web H).numEdges)
    (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) :
    vectorSum φ g (A.withTopDot e) v = vectorSum φ g A (moveOp φ (.dot (segmentOf H e)) v) := by
  have hφ' := injective_of_ne hφ
  rw [vectorSum_apply, vectorSum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hd : φ (∑ i ∈ familyColouring H b.1 e, X i) =
      ∑ x, if jump (b.1 x) (segmentOf H e) = 0 then 0 else φ (X x) := by
    rw [map_sum]
    exact (Finset.sum_filter _ _).trans (by simp only [ite_not])
  have key : ∀ u ∈ specialisable φ, ∀ q : MvPolynomial (Fin 2) ℤ,
      specialValue φ (u * algebraMap _ _ q * g H b) = specialValue φ (u * g H b) * φ q :=
    fun u hu q => by
    rw [mul_right_comm, specialValue_mul (mul_mem hu (hg.isSpecialUnit hφ' b).1)
      (algebraMap_mem_specialisable φ _), specialValue_algebraMap]
  rw [moveOp_dot_apply, ← hd, ← mul_assoc]
  exact congrArg (· * v b.1) ((congrArg (fun u => specialValue φ (u * g H b))
    (A.colourVector_withTopDot e _)).trans (key _ (colourVector_mem_specialisable hφ' A _) _))

/-- **Composites act by their operators.** -/
theorem IsComposite.vectorSum_eq (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) {l : List Move}
    {T : Continuation H₀ H} (h : IsComposite R l T d) (A : FoamBetween PlaneWeb.empty (web H₀))
    (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) : vectorSum φ g (T _ A) v =
      vectorSum φ g A (moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod v) := by
  induction h generalizing v with
  | nil => simp
  | @membrane l H H' T d S p c h _ hc hH' hS ih =>
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp at hc
    rw [vectorSum_stack hφ hg _ hS hc₀ hH', ih]
    simp [moveHom_ι]
  | dot h e _ _ ih =>
    rw [vectorSum_withTopDot hφ hg, ih]
    simp [moveHom_ι]

/-! ### Values -/

open Classical in
/-- The function of pairs of heights of a foam out of a web. -/
def covectorFun (φ : MvPolynomial (Fin 2) ℤ →+* K)
    (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2) (B : FoamBetween (web H) PlaneWeb.empty)
    (b : Fin 2 → ℤ × ℤ →₀ ℤ) : K :=
  if h : IsHeightFamily H b then
    specialValue φ (colourCovector 2 B (familyColouring H b) / g H ⟨b, h⟩) else 0

/-- The value of a closed foam that is cut along a web. -/
theorem vectorSum_covectorFun (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (A : FoamBetween PlaneWeb.empty (web H)) (B : FoamBetween (web H) PlaneWeb.empty) :
    vectorSum φ g A (covectorFun φ g B) =
      φ ((A.stack B).toDecoratedFoam.polynomialValue 2 ℤ).1 := by
  rw [map_polynomialValue_stack hφ hg, vectorSum_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [covectorFun, dif_pos b.2]

/-- What holds for multiples of composites and passes to combinations holds for all of them. -/
theorem compositeValues_induction
    {P : FreeAlgebra (SymPoly 2 ℤ) Move →
      (FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X]) → Prop}
    (composite : ∀ (l : List Move) (T : Continuation H₀ H) (e : ℤ) (s : SymPoly 2 ℤ) (k : ℕ),
      IsComposite R l T e → s.1.IsHomogeneous k → e + 2 * k = d →
        P (s • (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod) fun A B =>
          oppositeValue (s * ((T _ A).stack B).toDecoratedFoam.polynomialValue 2 ℤ))
    (zero : P 0 0) (add : ∀ F f F' f', P F f → P F' f' → P (F + F') (f + f'))
    (smul : ∀ (a : ℤ) F f, P F f → P (a • F) (a • f)) {F f}
    (h : (F, f) ∈ compositeValues R H₀ H d) : P F f := by
  refine Submodule.span_induction (p := fun x _ => P x.1 x.2) ?_ zero
    (fun x y _ _ => add x.1 x.2 y.1 y.2) (fun a x _ => smul a x.1 x.2) h
  rintro _ ⟨l, T, e, s, k, hT, hs, hd, rfl⟩
  exact composite l T e s k hT hs hd

variable {θ : ℤ[X] →+* K} {F F' : FreeAlgebra (SymPoly 2 ℤ) Move}
  {f f' : FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X]}

/-- **The values of combinations of composites.** -/
theorem map_compositeValue (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s))
    (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) (h : (F, f) ∈ compositeValues R H₀ H d)
    (A : FoamBetween PlaneWeb.empty (web H₀)) (B : FoamBetween (web H) PlaneWeb.empty) :
    θ (f A B) = vectorSum φ g A (moveHom φ F (covectorFun φ g B)) := by
  refine compositeValues_induction (P := fun F f => θ (f A B) =
    vectorSum φ g A (moveHom φ F (covectorFun φ g B))) (fun l T e s k hT _ _ => ?_) (by simp)
    (fun F f F' f' h h' => ?_) (fun a F f h => ?_) h
  · simp only [← hφθ, moveHom_smul, LinearMap.smul_apply, map_smul, ← hT.vectorSum_eq hφ hg,
      vectorSum_covectorFun hφ hg, smul_eq_mul, ← map_mul]
    rfl
  · simp only [Pi.add_apply, map_add, h, h', LinearMap.add_apply]
  · simp only [Pi.smul_apply, map_zsmul, h, LinearMap.smul_apply]

/-- **Multiples of the identity**: a combination of composites whose operator is a multiple of the
identity on the heights of a web. -/
theorem isScalar_of_moveHom (hθ : Function.Injective θ)
    (hφθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1)) {n : ℤ}
    {f : FoamBetween PlaneWeb.empty (web H) → FoamBetween (web H) PlaneWeb.empty → ℤ[X]}
    (h : (F, f) ∈ compositeValues R H H d)
    (hn : ∀ v (b : HeightFamily H 2), moveHom φ F v b.1 = n * v b.1) : IsScalar R H d F n := by
  obtain ⟨g, hg⟩ := exists_gauge 2
  rw [IsScalar]
  convert h using 2
  refine funext₂ fun A B => hθ ?_
  rw [map_compositeValue hφθ hφ hg h, vectorSum_apply, map_zsmul, ← hφθ,
    ← vectorSum_covectorFun hφ hg, vectorSum_apply, zsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [hn]; ring

/-! ### Composites -/

/-- A composite after another one. -/
theorem IsComposite.trans {l l' : List Move} {T : Continuation H₀ H} {T' : Continuation H H'}
    (h : IsComposite R l T d) (h' : IsComposite R l' T' d') :
    IsComposite R (l ++ l') (fun Γ X => T' Γ (T Γ X)) (d + d') := by
  induction h' with
  | nil => simpa using h
  | membrane _ hp hc hH' hS ih =>
    simpa only [List.append_assoc, add_assoc] using ih.membrane hp hc hH' hS
  | dot _ e hl hr ih => simpa only [List.append_assoc, add_assoc] using ih.dot e hl hr

/-- Composites at bricks in a set are composites at bricks in every larger set. -/
theorem IsComposite.mono {R' : Set (ℤ × ℤ)} (hR : R ⊆ R') {l : List Move} {T : Continuation H₀ H}
    (h : IsComposite R l T d) : IsComposite R' l T d := by
  induction h with
  | nil => exact .nil
  | membrane _ hp hc hH' hS ih => exact ih.membrane (hR hp) hc hH' hS
  | dot _ e hl hr ih => exact ih.dot e (hR hl) (hR hr)

/-- Combinations in a set are combinations in every larger set. -/
theorem compositeValues_mono {R' : Set (ℤ × ℤ)} (hR : R ⊆ R') :
    compositeValues R H₀ H d ≤ compositeValues R' H₀ H d :=
  Submodule.span_mono fun _ ⟨l, T, e, s, k, hT, h⟩ => ⟨l, T, e, s, k, hT.mono hR, h⟩

/-- **Products of combinations** are combinations of composites. -/
theorem exists_mul_mem_compositeValues {f} (h : (F, f) ∈ compositeValues R H₀ H d) {f'}
    (h' : (F', f') ∈ compositeValues R H H' d') :
    ∃ f, (F * F', f) ∈ compositeValues R H₀ H' (d + d') := by
  refine compositeValues_induction (P := fun F _ => ∃ f, (F * F', f) ∈
    compositeValues R H₀ H' (d + d')) (fun l T e s k hT hs hd => ?_)
    ⟨0, by rw [zero_mul]; exact zero_mem _⟩
    (fun F f G f' h h' => ?_) (fun a F f h => ?_) h
  · refine compositeValues_induction (P := fun F' _ => ∃ f, (_ * F', f) ∈
      compositeValues R H₀ H' (d + d')) (fun l' T' e' s' k' hT' hs' hd' => ?_)
      ⟨0, by rw [mul_zero]; exact zero_mem _⟩
      (fun F f G f' h h' => ?_) (fun a F f h => ?_) h'
    · refine ⟨_,
        Submodule.subset_span ⟨l ++ l', _, e + e', s * s', k + k', hT.trans hT', hs.mul hs',
        by push_cast; linarith, Prod.ext ?_ rfl⟩⟩
      simp [smul_smul, mul_comm]
    · obtain ⟨x, hx⟩ := h
      obtain ⟨y, hy⟩ := h'
      exact ⟨x + y, by rw [mul_add]; exact add_mem hx hy⟩
    · obtain ⟨x, hx⟩ := h
      exact ⟨a • x, by rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx⟩
  · obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := h'
    exact ⟨x + y, by rw [add_mul]; exact add_mem hx hy⟩
  · obtain ⟨x, hx⟩ := h
    exact ⟨a • x, by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx⟩

/-- Sums of combinations are combinations of composites. -/
theorem exists_sum_mem_compositeValues {ι : Type*} [Fintype ι]
    {F : ι → FreeAlgebra (SymPoly 2 ℤ) Move}
    (h : ∀ i, ∃ f, (F i, f) ∈ compositeValues R H₀ H d) :
    ∃ f, (∑ i, F i, f) ∈ compositeValues R H₀ H d := by
  choose f hf using h
  refine ⟨∑ i, f i, ?_⟩
  have := sum_mem fun i (_ : i ∈ Finset.univ) => hf i
  rwa
    [show ∑ i, (F i, f i) = (∑ i, F i, ∑ i, f i) from Prod.ext (Prod.fst_sum ..) (Prod.snd_sum ..)]
    at this

/-! ### Which heights are seen -/

/-- Foams near some bricks do not see what happens far away. -/
theorem IsComposite.commute (hφ : φ (X 0) ≠ φ (X 1)) {N : ℕ} {τ : Fin 2 → ℤ × ℤ →₀ ℤ}
    (hτ : IsFlat N τ) {l : List Move} {T : Continuation H₀ H} (h : IsComposite (box N) l T d) :
    Commute (moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod)
      (LinearMap.funLeft K K (· + τ)) := by
  induction h with
  | nil => simp
  | membrane _ hp _ _ _ ih =>
    simpa [moveHom_ι] using ih.mul_left (commute_moveOp_membrane hφ hτ hp _)
  | dot _ e hl hr ih => simpa [moveHom_ι] using ih.mul_left (commute_moveOp_dot hτ hl hr)

/-- **Combinations of foams near some bricks do not see what happens far away.** -/
theorem commute_moveHom (hφ : φ (X 0) ≠ φ (X 1)) {N : ℕ} {τ : Fin 2 → ℤ × ℤ →₀ ℤ}
    (hτ : IsFlat N τ) (h : (F, f) ∈ compositeValues (box N) H₀ H d) :
    Commute (moveHom φ F) (LinearMap.funLeft K K (· + τ)) := by
  refine compositeValues_induction (P := fun F _ => Commute (moveHom φ F) _)
    (fun l T e s k hT _ _ => ?_) (by simp) (fun F f F' f' h h' => ?_) (fun a F f h => ?_) h
  · rw [moveHom_smul]
    exact (hT.commute hφ hτ).smul_left _
  · rw [map_add]
    exact h.add_left h'
  · rw [map_zsmul]
    exact h.smul_left a

/-- The operator at a pair of heights that is changed far away. -/
theorem moveHom_add (hφ : φ (X 0) ≠ φ (X 1)) {N : ℕ} {τ : Fin 2 → ℤ × ℤ →₀ ℤ} (hτ : IsFlat N τ)
    (h : (F, f) ∈ compositeValues (box N) H₀ H d) (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K)
    (b : Fin 2 → ℤ × ℤ →₀ ℤ) : moveHom φ F v (b + τ) = moveHom φ F (fun a => v (a + τ)) b :=
  (congrFun (LinearMap.congr_fun (commute_moveHom hφ hτ h) v) b).symm

/-- At the heights `b` of the lower web a composite takes a function to zero if it vanishes on those
of the upper web that are equal to `b` away from the composite. -/
theorem IsComposite.moveHom_apply_eq_zero {l : List Move} {T : Continuation H₀ H}
    (h : IsComposite R l T d) {v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K} (b : HeightFamily H₀ 2)
    (hv : ∀ a : HeightFamily H 2, (∀ x, ∀ p ∉ R, a.1 x p = b.1 x p) → v a.1 = 0) :
    moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod v b.1 = 0 := by
  induction h generalizing v with
  | nil => simpa using hv b fun _ _ _ => rfl
  | @membrane l H H' T d S p c _ hp hc hH' _ ih =>
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp at hc
    have := ih (v := moveOp φ (.membrane p c) v) fun a ha => by
      rw [moveOp_membrane_apply hc₀ hH']
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [stepMatrix]
      split_ifs with hs
      · rw [hv a' fun x q hq => ?_, mul_zero]
        rw [← ha x q hq, hs x, Finsupp.add_apply, Finsupp.single_eq_of_ne, add_zero]
        rintro rfl
        exact hq hp
      · rw [zero_mul]
    simpa [moveHom_ι] using this
  | @dot l H T d _ e _ _ ih =>
    have := ih (v := moveOp φ (.dot (segmentOf H e)) v) fun a ha => by
      rw [moveOp_dot_apply, hv a ha, mul_zero]
    simpa [moveHom_ι] using this

/-- **Operators see only nearby changes**: at the heights `b` of the lower web they depend on the
heights of the upper web that are equal to `b` away from the foams. -/
theorem moveHom_congr_of_agree (h : (F, f) ∈ compositeValues R H₀ H d)
    {v w : (Fin 2 → ℤ × ℤ →₀ ℤ) → K} (b : HeightFamily H₀ 2)
    (hv : ∀ a : HeightFamily H 2, (∀ x, ∀ p ∉ R, a.1 x p = b.1 x p) → v a.1 = w a.1) :
    moveHom φ F v b.1 = moveHom φ F w b.1 := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  refine compositeValues_induction (P := fun F _ => moveHom φ F (v - w) b.1 = 0)
    (fun l T e s k hT _ _ => ?_) (by simp) (fun F f F' f' h h' => ?_) (fun a F f h => ?_) h
  · rw [moveHom_smul, LinearMap.smul_apply, Pi.smul_apply,
      hT.moveHom_apply_eq_zero b fun a ha => sub_eq_zero.2 (hv a ha), smul_zero]
  · rw [map_add, LinearMap.add_apply, Pi.add_apply, h, h', add_zero]
  · rw [map_zsmul, LinearMap.smul_apply, Pi.smul_apply, h, smul_zero]

/-- Operators see only the heights of the upper web. -/
theorem moveHom_congr (h : (F, f) ∈ compositeValues R H₀ H d) {v w : (Fin 2 → ℤ × ℤ →₀ ℤ) → K}
    (hv : ∀ a : HeightFamily H 2, v a.1 = w a.1) (b : HeightFamily H₀ 2) :
    moveHom φ F v b.1 = moveHom φ F w b.1 :=
  moveHom_congr_of_agree h b fun a _ => hv a

end FoamCat.Sl2
