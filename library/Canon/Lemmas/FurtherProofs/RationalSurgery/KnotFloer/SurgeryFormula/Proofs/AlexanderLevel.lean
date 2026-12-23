/-
The Alexander grading of the knot and the level of the generators.
-/
import Canon.Lemmas.FloerAnalysis.SURG.HookEuler
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.ClassesAtBasepoint
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.AlexanderShift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingSelection
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry

/-!
# The shift of the Alexander grading

On the geometry of a surgery the Alexander grading of a knot-filtered complex differs from the level
of the generators, read by given lifts along the cores, by one constant: any two generators are
joined by a class, and the symmetry of the Alexander polynomial with its value one at one fixes the
constant.  So the constant is the same for all data and all paths.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_alexanderShift`: the constant.
-/

open scoped Manifold ContDiff Topology Real LaurentPolynomial
open Set Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {X : Type*} [Fintype X]

/-- A signed count is a count modulo two. -/
private theorem intCast_levelSum (M A : X → ℤ) (s : ℤ) :
    ((levelSum M A (· = s) : ℤ) : ZMod 2) = ({x | A x = s}.ncard : ZMod 2) := by
  classical
  rw [levelSum, Int.cast_sum, ncard_eq_toFinset_card', Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr (by ext; simp) fun x _ => ?_
  rcases Int.even_or_odd (M x) with h | h
  · simp [Int.negOnePow_even _ h]
  · simp [Int.negOnePow_odd _ h]

/-- A symmetric Euler sum with value one at one: opposite levels have counts of one parity and
there is an odd number of generators. -/
private theorem parities_of_euler (M A : X → ℤ)
    (hinv : LaurentPolynomial.invert (IsKnotFilteredComplex.eulerSum M A) =
      IsKnotFilteredComplex.eulerSum M A)
    (h1 : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (IsKnotFilteredComplex.eulerSum M A) = 1) :
    Odd (Nat.card X) ∧
      ∀ s, ({x | A x = -s}.ncard : ZMod 2) = {x | A x = s}.ncard := by
  classical
  refine ⟨?_, fun s => ?_⟩
  · rw [Nat.card_eq_fintype_card, ← ZMod.natCast_eq_one_iff_odd]
    have h2 := congrArg (fun z : ℤ => (z : ZMod 2)) h1
    rw [IsKnotFilteredComplex.eulerSum, finsum_eq_sum_of_fintype, map_sum, Int.cast_sum,
      Int.cast_one] at h2
    rw [Fintype.card, Finset.card_eq_sum_ones, Nat.cast_sum, ← h2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_zsmul, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, smul_eq_mul, mul_one]
    rcases Int.even_or_odd (M x) with h | h
    · simp [Int.negOnePow_even _ h]
    · simp [Int.negOnePow_odd _ h]
  · rw [← intCast_levelSum M, ← intCast_levelSum M, ← coeff_eulerSum, ← coeff_eulerSum]
    conv_rhs => rw [← hinv]
    rw [LaurentPolynomial.invert_apply]

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **One constant above the level**: the Alexander grading of every knot-filtered complex on the
cores is the level plus it. -/
theorem exists_alexanderShift (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {Hb H : Fin (G.t + 1) → ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ) G.F.μ
      G.F.s₀ (fun _ => id) G.F.map Hb H) :
    ∃ κ : ℤ, ∀ (M A : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) → ℤ)
      (J : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
      δ pieces F, IsKnotFilteredComplex (range ∘ G.F.lower) (range ∘ G.F.core) G.F.wPoint
        G.F.zPoint J K M A δ pieces F → ∀ v, A v = G.F.coreGrading Hb v.1 + κ := by
  classical
  have hfin : Finite ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) :=
    (finite_generators ((G.F.tripleW 0 0).isCurveFamily_curve 0)
      ((G.F.tripleW 0 0).isCurveFamily_curve 2)
      ((G.F.tripleW 0 0).transverse 0 2 (by decide))).to_subtype
  have := Fintype.ofFinite ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core))
  have hKd := G.frame.isKnotDiagramOf_tripleW G.isCollar ho G.isTunnel G.isHandlebody G.oS_eq
    G.preserves 0 0
  have hmem : ∀ t : ℝ, |t| < 1 → t ≠ 0 →
      G.F.band G.F.μ (G.F.s₀, t) ∈ offCurves (range ∘ G.F.lower) (range ∘ G.F.core) :=
    fun t h h0 => WindingFrame.mid_mem_offCurves (G.F.notMem_lower h) (G.F.notMem_core h h0)
  -- the differences are those of the level
  have hdiff : ∀ {M A J δ pieces F}, IsKnotFilteredComplex (range ∘ G.F.lower) (range ∘ G.F.core)
      G.F.wPoint G.F.zPoint J K M A δ pieces F → ∀ x y : ↥(torus (range ∘ G.F.lower) ∩
        torus (range ∘ G.F.core)), A x - A y = G.F.coreGrading Hb x.1 - G.F.coreGrading Hb y.1 := by
    intro M A J δ pieces F hC x y
    obtain ⟨φ, f, -, -, hf, -⟩ := PointedDiagram.exists_class_of_isKnotDiagramOf hKd x y
    have hw := (hf G.F.wPoint (hmem _ (by norm_num) (by norm_num)) (f G.F.wPoint)).2 rfl
    have hz := (hf G.F.zPoint (hmem _ (by norm_num) (by norm_num)) (f G.F.zPoint)).2 rfl
    exact (hC.relative.2 x y φ _ _ hw hz).trans
      (WindingFrame.level_coreGrading (a := 0) (b := 0) hW x y φ _ _ hw hz)
  by_cases h : ∃ M A J δ pieces F, IsKnotFilteredComplex (range ∘ G.F.lower) (range ∘ G.F.core)
      G.F.wPoint G.F.zPoint J K M A δ pieces F
  · obtain ⟨M₀, A₀, J₀, δ₀, p₀, F₀, h₀⟩ := h
    obtain ⟨hodd, hpar₀⟩ := parities_of_euler M₀ A₀ h₀.euler.2.1 h₀.euler.2.2
    obtain ⟨v₀⟩ : Nonempty ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) :=
      (Nat.card_pos_iff.1 hodd.pos).1
    refine ⟨A₀ v₀ - G.F.coreGrading Hb v₀.1, fun M A J δ pieces F hC v => ?_⟩
    obtain ⟨-, hpar⟩ := parities_of_euler M A hC.euler.2.1 hC.euler.2.2
    have e₀ : A₀ = fun x => G.F.coreGrading Hb x.1 + (A₀ v₀ - G.F.coreGrading Hb v₀.1) :=
      funext fun x => by linarith [hdiff h₀ x v₀]
    have e : A = fun x => G.F.coreGrading Hb x.1 + (A v₀ - G.F.coreGrading Hb v₀.1) :=
      funext fun x => by linarith [hdiff hC x v₀]
    rw [e] at hpar
    rw [e₀] at hpar₀
    have := eq_of_symmetric_parities hodd (fun x => G.F.coreGrading Hb x.1) hpar hpar₀
    linarith [hdiff hC v v₀]
  · exact ⟨0, fun M A J δ pieces F hC => absurd ⟨M, A, J, δ, pieces, F, hC⟩ h⟩

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
