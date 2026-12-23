/-
Laws of instanton homology which hold for very good data hold for all data.
-/
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Numbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.SmallIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedExistence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.NearMarked
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Turn

/-!
# Better data

The auxiliary data of instanton homology are regular for gradient lines of index at most four, but
the laws of the class of a point come from lines of higher index.  For all data there are others
with the same generators, counts and integrals which are regular up to the index seven.  So laws of
the operators hold for all data if they hold for these.

## Main results

* `FurtherProofs.InstantonKnot.exists_isGoodUpTo_seven`: the better data.
* `FurtherProofs.InstantonKnot.FloerSlice.commute_pointMatrix_of_forall`,
  `FurtherProofs.InstantonKnot.FloerSlice.commute_muPoint_of_forall`: laws of the class of a
  point.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis InstantonFloer.Admissible
open InstantonWeb (FrameOneForm IsGoodUpTo)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Matrices which agree up to the names of the generators have operators which do so. -/
private theorem apply_operatorOfMatrix {α β : Type*} {e : α ≃ β} {T : (α →₀ ℂ) ≃ₗ[ℂ] β →₀ ℂ}
    (hT : ∀ x r, T (.single x r) = .single (e x) r) {n : α → α → ℂ} {m : β → β → ℂ}
    (h : ∀ x y, m (e x) (e y) = n x y) (v : α →₀ ℂ) :
    T (operatorOfMatrix n v) = operatorOfMatrix m (T v) := by
  refine LinearMap.congr_fun (f := T.toLinearMap ∘ₗ operatorOfMatrix n)
    (g := operatorOfMatrix m ∘ₗ T.toLinearMap) (Finsupp.basisSingleOne.ext fun x => ?_) v
  simp only [operatorOfMatrix, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, one_smul, hT]
  rw [AddEquivClass.map_finsum T, ← finsum_comp_equiv e]
  exact finsum_congr fun y => by rw [hT, h]

variable {A : Marked} {a : FloerData A.orientation A.curve}

/-- **Better data** with the same generators, counts and integrals. -/
theorem exists_isGoodUpTo_seven (d : OrientationData a)
    (hA : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation)) :
    ∃ (π : InstantonWeb.Perturbation a.atlas univ A.curve) (hπ : IsGoodUpTo a.metric π 5)
      (d' : OrientationData (Official.changedData a π hπ))
      (e : a.CriticalClass ≃ (Official.changedData a π hπ).CriticalClass)
      (T : (a.CriticalClass →₀ ℂ) ≃ₗ[ℂ] (Official.changedData a π hπ).CriticalClass →₀ ℂ),
      IsGoodUpTo a.metric π 7 ∧ (∀ x, d'.rep (e x) = d.rep x) ∧
        (∀ x r, T (.single x r) = .single (e x) r) ∧
        (∀ v, T (d.differential ℂ v) = d'.differential ℂ (T v)) ∧
          ∀ k ≤ 4, ∀ (V : a.CriticalClass → FrameOneForm a.atlas →
              (Fin k → FrameOneForm a.atlas) → ℝ → Prop) (V'), (∀ x, V' (e x) = V x) →
            ∀ v, T (d.capOperator V v) = d'.capOperator V' (T v) := by
  obtain ⟨f⟩ := hA
  have hA i := (a.isPositive i).1
  obtain ⟨c⟩ := Official.nonempty_markedConnection A.orientation A.isTransverseCurve hA
  obtain ⟨_, h7, hc, hn, hB⟩ := Official.exists_isGoodUpTo_agreeNear f a.isOriented hA
    A.isTransverseCurve c (by norm_num) (by norm_num) a.isGood 7
  have hπ := isGoodUpTo_mono (by norm_num : (5 : ℤ) ≤ 7) h7
  obtain ⟨d', e, h1, h2, h3⟩ :=
    Official.exists_orientationData_of_marked A.isTransverseCurve d hπ c hc hn
      fun α hα β hβ C j hj => hB α hα β hβ C j (hj.trans (by norm_num))
  have hT (x) (r : ℂ) := Finsupp.domLCongr_single (R := ℂ) e x r
  refine ⟨_, hπ, d', e, Finsupp.domLCongr e, h7, h1, hT,
    apply_operatorOfMatrix hT fun x y => by rw [h2],
    fun k hk V V' hV => apply_operatorOfMatrix hT fun x y => ?_⟩
  let value (p : ℝ → Prop) : ℂ := open Classical in if h : ∃ r, p r then (h.choose : ℂ) else 0
  exact congrArg value (funext fun r => propext (by
    show d'.IsClassIntegral (e x) (e y) (V' (e x)) r ↔ _
    rw [hV]
    exact exists_congr fun Ω => and_congr_right fun _ => h3 x y k hk Ω r))

/-- Operators which agree up to the names of the generators have matrices which do so. -/
private theorem commute_matrix {N N' : FloerSlice} {e : N.Generator ≃ N'.Generator}
    {T : (N.Generator →₀ ℂ) ≃ₗ[ℂ] N'.Generator →₀ ℂ} (hT : ∀ x r, T (.single x r) = .single (e x) r)
    {S R : (N.Generator →₀ ℂ) →ₗ[ℂ] N.Generator →₀ ℂ}
    {S' R' : (N'.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ} (hS : ∀ v, T (S v) = S' (T v))
    (hR : ∀ v, T (R v) = R' (T v)) (h : Commute (N'.matrix S') (N'.matrix R')) :
    Commute (N.matrix S) (N.matrix R) := by
  have hT' (v : N.Generator →₀ ℂ) (x) : T v (e x) = v x := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [hv, hw]
    | single y r => simp [hT, Finsupp.single_apply]
  have hm {S S'} (hS : ∀ v, T (S v) = S' (T v)) : N.matrix S = (N'.matrix S').submatrix e e := by
    ext s t
    show S _ t = S' (.single (e s) 1) (e t)
    rw [← hT, ← hS, hT']
  rw [hm hS, hm hR]
  exact (Matrix.submatrix_mul_equiv ..).trans ((congrArg (Matrix.submatrix · e e) h).trans
    (Matrix.submatrix_mul_equiv ..).symm)

/-- **The class of a point commutes with the differential** for all data if it does so for good ones
up to the index seven. -/
theorem FloerSlice.commute_pointMatrix_of_forall
    (h : ∀ N : FloerSlice, IsGoodUpTo N.data.metric N.data.perturbation 7 →
      Commute N.differential N.pointMatrix) (N : FloerSlice) :
    Commute N.differential N.pointMatrix := by
  obtain ⟨π, hπ, d, e, T, h7, hr, hT, hD, hC⟩ :=
    exists_isGoodUpTo_seven N.orientation N.nonempty_orientedFrame
  obtain ⟨ε, hε⟩ := d.exists_isParity N.marked.isTransverseCurve
  exact commute_matrix (N' := ⟨N.marked, Official.changedData N.data π hπ, d, ε, hε, N.reference,
    N.nonempty_orientedFrame⟩) hT hD (hC 4 le_rfl _ _ fun x => by rw [hr]) (h _ h7)

/-- **The class of a point commutes with those of surfaces** on the homology for all data if it does
so for good ones up to the index seven. -/
theorem FloerSlice.commute_muPoint_of_forall
    (h : ∀ (N : FloerSlice) {θ : N.Space → ℂ}, IsGoodUpTo N.data.metric N.data.perturbation 7 →
      IsCircleMap θ →
        Commute (N.orientation.muOfMap θ : Module.End ℂ N.homology) N.orientation.muPoint)
    (N : FloerSlice) {θ : N.Space → ℂ} (hθ : IsCircleMap θ) :
    Commute (N.orientation.muOfMap θ : Module.End ℂ N.homology) N.orientation.muPoint := by
  let d := N.orientation
  obtain ⟨π, hπ, d', e, T, h7, hr, hT, hD, hC⟩ :=
    exists_isGoodUpTo_seven d N.nonempty_orientedFrame
  obtain ⟨ε, hε⟩ := d'.exists_isParity N.marked.isTransverseCurve
  obtain ⟨T', hT', -⟩ := exists_linearEquiv_inducedEndomorphism one_ne_zero fun v =>
    (hD v).trans (one_smul ℂ _).symm
  have hμ (x) : T' (d.muOfMap θ x) = d'.muOfMap θ (T' x) :=
    (hT' _ _ 1 one_ne_zero (fun v => (hC 2 (by norm_num) _ (fun x => IsDualClassValue
      N.data.metric (d'.rep x).bundle N.marked.orientation (Manifold.angularForm (𝓡 3) θ))
        (fun x => by rw [hr]) v).trans (one_smul ℂ _).symm) x).trans (one_smul ℂ _)
  have hp (x) : T' (d.muPoint x) = d'.muPoint (T' x) :=
    (hT' _ _ 1 one_ne_zero (fun v => (hC 4 le_rfl _ (fun x => IsPointClassValue N.data.metric
      (d'.rep x).bundle N.marked.orientation) (fun x => by rw [hr]) v).trans
        (one_smul ℂ _).symm) x).trans (one_smul ℂ _)
  refine LinearMap.ext fun x => T'.injective ?_
  show T' (d.muOfMap θ (d.muPoint x)) = T' (d.muPoint (d.muOfMap θ x))
  rw [hμ, hp, hp, hμ]
  exact LinearMap.congr_fun (h ⟨N.marked, Official.changedData N.data π hπ, d', ε, hε, N.reference,
    N.nonempty_orientedFrame⟩ h7 hθ) (T' x)

end FurtherProofs.InstantonKnot
