/-
Lemmas only: the signs in four frames of one normalised system of orientations of rectangles.
-/
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.EndLaws
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.TopCounts
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.FramedClasses
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurnModel
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FramedTurns
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Proofs.UpperSign
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Proofs.LowerSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.OrientationDoubleTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.FrameUnits
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.Ends
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.RotatedOne
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.OuterValues

/-!
# The signed inequality of triangles

One system of orientations of the potentials of rectangles, normalised at the long necks, orients
the rectangles of a plumbed family in each of four frames.  There the ends carry products over the
pieces and units of the corners, so the transported signs have class sums and the signed
inequality of triangles holds at each prime (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 8.16, with signs).

## Main results

* `FloerTheory.InfinityPrime.hasPlumbedSums_quadruple`: the class sums.
* `FloerTheory.InfinityPrime.hasSignedTriangles`: the signed inequality.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open FloerAnalysis.Orientation (IsSignSystem)
open FloerTheory.SignedRectangles FloerTheory.RectangleSigns
open FarFloer.Signs (SignFunction IsNormalised IsTriangleSignSystem isTamedPath_of_isPath)
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace FloerTheory.InfinityPrime

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M) [Fact (1 ≤ (4 : ℝ≥0∞))]
  {F : RectangleSigns.FramedQuadruple (d := M.d) (torus (range ∘ M.curve 0))
    (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3))}
  {s : (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d}
  (sgn : (Fin M.d → ℝ) → (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d)
  (hF : F.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)
  (θ : M.Generator 1 2) (θ' : M.Generator 2 3) (m : Fin M.k)

section Turns

omit [Fact (1 ≤ (4 : ℝ≥0∞))]

variable {sgnR : (Fin 4 → Fin M.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps M.d) → RectangleBorder M.d hH → ℤ}
  (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgnR φ))
  (x : M.Generator 0 1) (y : M.Generator 1 2) (z : M.Generator 2 3) (v : M.Generator 0 3) (n : ℤ)
include hsys

variable (F) in
/-- The signs by which one turn and two turns carry the systems at the shift `n`: from the frame
itself, and two from the turned one. -/
theorem exists_turnUnits :
    ∃ σ η₂ η₃ : ℤ, (σ = 1 ∨ σ = -1) ∧ (η₂ = 1 ∨ η₂ = -1) ∧ (η₃ = 1 ∨ η₃ = -1) ∧
      IsTurnModelSign n (F.angles x.1 y.1 z.1 v.1 n) (sgnR (F.angles x.1 y.1 z.1 v.1 n))
        (sgnR (F.turned.angles y.1 z.1 v.1 x.1 n)) σ ∧
      IsDoubleTurnModelSign n (F.angles x.1 y.1 z.1 v.1 n) (sgnR (F.angles x.1 y.1 z.1 v.1 n))
        (sgnR (F.turned.turned.angles z.1 v.1 x.1 y.1 n)) η₂ ∧
      IsDoubleTurnModelSign n (F.turned.angles y.1 z.1 v.1 x.1 n)
        (sgnR (F.turned.angles y.1 z.1 v.1 x.1 n))
        (sgnR (F.turned.turned.turned.angles v.1 x.1 y.1 z.1 n)) η₃ := by
  have hg := F.isGenericEnds_angles x.2 y.2 z.2 v.2 n
  have hg₁ := F.turned.isGenericEnds_angles y.2 z.2 ⟨v.2.2, v.2.1⟩ ⟨x.2.2, x.2.1⟩ n
  obtain ⟨σ, hσ, hσ'⟩ := exists_isTurnModelSign hg (hsys _ hg)
    (hsys _ (isGenericEnds_rotatedEnds n hg))
    (hsys _ (isGenericEnds_turnedEnds (isGenericEnds_rotatedEnds n hg)))
  rw [turnedEnds_rotatedEnds_angles] at hσ'
  have h₂ := isGenericEnds_turnedEnds (isGenericEnds_turnedEnds
    (isGenericEnds_cornerRotatedEnds n hg))
  obtain ⟨η₂, hη₂, hη₂'⟩ := exists_isDoubleTurnModelSign hg (hsys _ hg)
    (hsys _ (isGenericEnds_cornerRotatedEnds n hg)) (hsys _ h₂)
  rw [turnedEnds_cornerRotatedEnds_angles] at hη₂'
  have h₃ := isGenericEnds_turnedEnds (isGenericEnds_turnedEnds
    (isGenericEnds_cornerRotatedEnds n hg₁))
  obtain ⟨η₃, hη₃, hη₃'⟩ := exists_isDoubleTurnModelSign hg₁ (hsys _ hg₁)
    (hsys _ (isGenericEnds_cornerRotatedEnds n hg₁)) (hsys _ h₃)
  rw [turnedEnds_cornerRotatedEnds_angles] at hη₃'
  exact ⟨σ, η₂, η₃, hσ, hη₂, hη₃, hσ', hη₂', hη₃'⟩

end Turns

/-- **The class sums of the transported signs.** -/
theorem hasPlumbedSums_quadruple (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hsgn : IsTriangleSignSystem s sgn) : HasPlumbedSums Δ sgn hF hs hins θ θ' m := by
  obtain ⟨sgnR, hsys, hneck, hfirst, hlast⟩ := exists_normalisedEnds hs hsgn
  have : NeZero M.d := ⟨M.d_pos.ne'⟩
  have : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  refine hasPlumbedSums_of_frameLaws Δ sgn hF hs hins θ θ' m hk hadm
    fun J hJ hgood L₁ L₂ L₃ L₄ hL₁ hL₂ hL₃ hL₄ o012 o023 o123 o013 h012 h023 h123 h013
      n e hemb β σ T a b Jr hPl => ?_
  choose σ₁ τ₂ τ₃ hσ₁ hτ₂ hτ₃ hσ₁' hτ₂' hτ₃' using exists_turnUnits F hsys
  -- the shift of the rigid rectangles and of the classes of index zero
  let nq := fun (x : M.Generator 0 1) (v : M.Generator 0 3) => F.classShift x.1 θ.1 θ'.1 v.1 0
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  obtain ⟨N₀, e₀, he⟩ := Δ.exists_isStripTarget
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J 0 1, J 1 2, J 2 3, J 0 3] c) := fun c => by fin_cases c <;> exact hJ _ _
  let η := fun x y z v => -σ₁ x y z v (F.classShift x.1 y.1 z.1 v.1 (-1))
  have hη : ∀ x y z v, IsUnit (η x y z v) := fun x y z v =>
    (Int.isUnit_iff.2 (hσ₁ _ _ _ _ _)).neg
  choose c₂ hc₂ hc₂' using fun y => exists_halfTurnUnit Δ (show (1 : Fin 4) ≠ 2 by decide) hs hins
    hF.1.2.1 hF.1.2.1.symm θ y
  choose c₃ hc₃ hc₃' using fun z => exists_halfTurnUnit Δ (show (2 : Fin 4) ≠ 3 by decide) hs hins
    hF.2.1.2.1 hF.2.1.2.1.symm θ' z
  let k₂ := fun (_ : M.Generator 0 1) (y : M.Generator 1 2) (_ : M.Generator 0 3) => c₂ y
  let k₃' := fun (_ : M.Generator 0 1) (z : M.Generator 2 3) (_ : M.Generator 0 3) => c₃ z
  have hk₂ : ∀ x y v, IsUnit (k₂ x y v) := fun _ y _ => hc₂ y
  have hk₃' : ∀ x z v, IsUnit (k₃' x z v) := fun _ z _ => hc₃ z
  obtain ⟨μ, hμ', hlower⟩ := exists_lowerPieceValue hJ h01 h12 h23 hPl he hF hsys hneck hsgn hs hins
    hfirst hlast o123 o013 (mem_tamedFamilies Δ hL₄) θ θ'
  have hμ : ∀ x, IsUnit (μ x) := fun x => Int.isUnit_iff.2 (hμ' x)
  have hrot : ∀ (φ : Fin 4 → Fin M.d → ℝ) (n : ℤ), IsGenericEnds φ → ∀ (H : ℝ) (hH : 1 / 5 ≤ H)
      (B : ℝ × ℝ → (Fin M.d → ℂ) →L[ℝ] (Fin M.d → ℂ)) (b : RectangleBorder M.d hH),
      IsRectanglePotential H φ B → IsRectangleFraming b (rectangleModelMap hH B) →
        sgnR (rotatedEnds n φ) H hH (rotatedTerm n B)
            (gaugeBorder hH (isInvertibleGauge_rotationField H M.d n) b) = sgnR φ H hH B b :=
    fun φ n hφ H hH B b hB hb => sgn_rotated_eq hsgn hsys hneck hφ n hH hB hb
  have swap₃ : ∀ p q r : ℤ, p * (q * r) = r * (q * p) := fun _ _ _ => by ring
  have swap₄ : ∀ p q r u : ℤ, p * (q * r * u) = -q * -r * (u * p) := fun _ _ _ _ => by ring
  have loopAlg : ∀ {a b a' c c' : ℤ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      (a' = 1 ∨ a' = -1) → (c = 1 ∨ c = -1) → (c' = 1 ∨ c' = -1) → ∀ r D : ℤ,
      r * (a * c * (a' * c') * D) = -a * b * c * (-a * b * -a) * (-a' * c') * (r * D) := by
    intro a b a' c c' ha hb ha' hc hc' r D
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha' with rfl | rfl <;>
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> ring
  have hpath : ∀ a b (h : a < b), (Δ.pairData a b h.ne).IsPath (J a b) := fun a b h =>
    (hgood a b h).path
  have hreg : ∀ a b (hab : a < b) (r r' : M.Generator a b) (φ : M.DiscClass r r'),
      IsMaslovIndex (range ∘ M.curve a) (range ∘ M.curve b) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin M.d → ℂ) (J a b) (torus (range ∘ M.curve a))
        (torus (range ∘ M.curve b)) r.1 r'.1 φ,
      TR.IsRegularDisc 4 (J a b) (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b)) r.1 r'.1
        u := fun a b hab r r' φ hφ u hu => by
    obtain ⟨-, hW, -, hhol⟩ := id hu
    exact (hgood a b hab).regular (hgood a b hab).path r r' u ⟨hW, hhol⟩
      (M.exists_ne_of_index_one hab.ne hφ hu)
  refine ⟨fun x y z v => frameOrientation Jr F sgnR x.1 y.1 z.1 v.1 0,
    fun x y z v => frameOrientation Jr F sgnR x.1 y.1 z.1 v.1 1,
    fun x y z v => frameOrientation Jr F sgnR x.1 y.1 z.1 v.1 2,
    fun x y z v => frameOrientation Jr F sgnR x.1 y.1 z.1 v.1 3,
    fun x v => -σ₁ x θ θ' v (nq x v),
    fun x v => -σ₁ x θ θ' v (nq x v) * τ₂ x θ θ' v (nq x v),
    fun x v => -σ₁ x θ θ' v (nq x v) * τ₂ x θ θ' v (nq x v) * τ₃ x θ θ' v (nq x v), η,
    fun x v => η x θ θ' v * τ₃ x θ θ' v (F.classShift x.1 θ.1 θ'.1 v.1 (-1)),
    k₂, fun _ _ _ => 1, fun _ _ _ => 1, k₃', μ, hμ,
    fun x v => ⟨fun k hk0 hkβ => ?_, fun v' t ht => ?_⟩⟩
  · have hio : (0 : Fin 4) ≠ 3 := by decide
    have h₁ := isTurnSign_frameOrientation Δ h01.ne h12.ne h23.ne hio hP hPl.family.moved
      (he 0 1 h01.ne) hF hsys k hk0 (σ := σ₁ x θ θ' v (nq x v)) (hσ₁' x θ θ' v (nq x v))
    have hcl := exists_isOrientedClass_frameOrientation hJ h01 h12 h23 hPl he hF hsys m hadm hgood
      hL₁ hL₂ hL₃ hL₄ k hk0 hkβ (hσ₁ x θ θ' v (nq x v)) (hτ₂ x θ θ' v (nq x v))
      (hτ₃ x θ θ' v (nq x v)) h₁
    have hor := hcl
      (isDoubleTurnSign_frameOrientation₀₂ Δ h01.ne h12.ne h23.ne hio hP hPl.family.moved
        (he 0 1 h01.ne) hF hsys k hk0 (hτ₂' x θ θ' v (nq x v)))
      (isDoubleTurnSign_frameOrientation₁₃ Δ h01.ne h12.ne h23.ne hio hP hPl.family.moved
        (he 0 1 h01.ne) hF hsys k hk0 (hτ₃' x θ θ' v (nq x v)))
    obtain ⟨C, C₁, C₂, C₃, hO⟩ := hor
    have hS : IsRectangleSpace (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x.1 θ.1 θ'.1 v.1
        (rectangleModuli Jr k) :=
      have hcoef := Δ.hasRectangleCoefficients h01.ne h12.ne h23.ne
        (![J 0 1, J 1 2, J 2 3, J 0 3]) _
      isRectangleSpace_of_moved hcoef hPl.family.moved (fun _ hq => isSmoothRectangle_of_mem hq)
        (Δ.hasNearbyRectangleSections_const h01.ne h12.ne h23.ne hio hP (he 0 1 h01.ne)
          (by norm_num) (by norm_num) hPl.family.moved hcoef _)
    refine ⟨C, C₁, C₂, C₃, hO, fun t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isUnit_configurationSign_frameOrientation Δ hJ hgood hF hs hins hsys hL₁ hL₂ hL₃ hL₄
        o012 o023 o123 o013 hPl (fun x v => (Int.isUnit_iff.2 (hσ₁ _ _ _ _ _)).neg)
        (fun x v => (Int.isUnit_iff.2 (hσ₁ _ _ _ _ _)).neg.mul (Int.isUnit_iff.2 (hτ₂ _ _ _ _ _)))
        (fun x v => ((Int.isUnit_iff.2 (hσ₁ _ _ _ _ _)).neg.mul
          (Int.isUnit_iff.2 (hτ₂ _ _ _ _ _))).mul (Int.isUnit_iff.2 (hτ₃ _ _ _ _ _)))
        hη hk₂ (fun _ _ _ => isUnit_one) (fun _ _ _ => isUnit_one) hk₃' hμ m hkβ t ht
    · intro w Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q hQ hplumb
      exact hasNeckSign_upper hJ h01 h12 h23 hPl he
        hS hF o012 o023 hsgn hsys hneck
        (mem_tamedFamilies Δ hL₁) (mem_tamedFamilies Δ hL₂) (fun r f => h012 _ _ _ _ _ r f)
        (fun r f => h023 _ _ _ _ _ r f) w.1.2.1.2.2 w.1.2.2.2.2 hQ hplumb
    · intro w Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R₀ B Q hQ hR₀ hco
      have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
      have hm := hPl.family.moved.turned
      have hnear := Δ.hasNearbyRectangleSections_const h12.ne h23.ne hio.symm h01.ne' hP₁
        (he 0 1 h01.ne) (p := 4) (by norm_num) (by norm_num) hm
        (Δ.hasRectangleCoefficients h12.ne h23.ne hio.symm _ _)
        (rectangleModuli (turnedFamily Jr) (turnClass k))
      have hval := hlower x w.1.1 v w.1.2.1.1 w.1.2.2.1 (fun r f => h013 _ _ _ _ _ r f)
        w.1.2.1.2.1 _ w.1.2.2.2.2 hQ (nq x v) _ (hσ₁ x θ θ' v (nq x v))
        (hσ₁' x θ θ' v (nq x v))
      have hneckSign := hasNeckSign_lower hJ h01 h12 h23 hPl he (isRectangleSpace_of_moved
          (Δ.hasRectangleCoefficients h12.ne h23.ne hio.symm _ _) hm
          (fun _ hq => isSmoothRectangle_of_mem hq) hnear)
        hF o123 hs hins hsgn hsys hneck (mem_tamedFamilies Δ hL₃)
        (fun r f => h123 _ _ _ _ _ r f) w.1.2.1.2.2 w.1.2.2.2.2 hQ hR₀ hco
      rw [hval] at hneckSign
      exact hneckSign
    · refine fun t u hu => ⟨fun h5 => ?_, fun h5 => ?_⟩
      · exact (hasVertexSign_firstEnd Δ hemb h01.ne h12.ne h23.ne hio hP hPl.family.moved
          (he 0 1 h01.ne) hF hsys hfirst hrot hs hins hF.1.1 rfl (hpath 0 1 h01) t.1.2.1.1.2
          t.1.2.1.2.2 hu (hreg 0 1 h01 _ _ _ t.1.2.1.1.2) t.1.2.2.1.2 t.1.2.2.2.2 h5
          k).congr hemb (mul_comm _ _)
      · have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
        have h5' := fifth_lt_dualHeight t.1.2.2.2.2.1 h5
        refine (hasVertexSign_lastEnd Δ (F := F.turned) hemb h12.ne h23.ne hio.symm h01.ne'
          hP₁ hPl.family.moved.turned (he 0 1 h01.ne) hF.turned hsys hlast hs hins
          (G := reversedTori F.abc.ab) hF.1.1.symm rfl
          ((Duality.hasClassMaslovIndex_classEquiv_iff
            (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (M.isCurveFamily_curve 0)
            (M.isCurveFamily_curve 1) (M.pair 0 1 h01.ne).crosses _ 1).2 t.1.2.1.1.2)
          ((Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin M.d → ℂ) (J := J 0 1)).symm.subset
            (mem_image_of_mem _ t.1.2.1.2.2)) (mem_image_of_mem _ hu)
          (fun _ => isRegularDisc_reversed (hreg 0 1 h01 _ _ _ t.1.2.1.1.2))
          (turnPair_mem t.1.2.2.2.2) h5'
          (x := θ) (y := θ') (z := ⟨v.1, v.2.2, v.2.1⟩) (v := ⟨t.1.1.1, t.1.1.2.2, t.1.1.2.1⟩)
          (w := ⟨x.1, x.2.2, x.2.1⟩) (turnClass k)).congr hemb ?_
        have hu₀ := isUnit_diskSign hgood h01 (pathSystem Δ hs hins (by decide) hF.1.1) t.1.2.1
        have hn := levels_classShift_of_low Δ h01.ne h12.ne h23.ne hio hP hPl.family.moved
          (he 0 1 h01.ne) hF t.1.2.2.1.2 t.1.2.2.2.2 h5
        have hpar := FarFloer.Signs.even_one_add_levels_of_diskSign_ne_zero
          (pathSystem Δ hs hins (by decide) hF.1.1) hF.1.1
          (fun _ hJ => isTamedPath_of_isPath hJ) hu₀.ne_zero
        rw [Int.even_iff] at hpar
        have hn₀ := levels_classShift_zero (F := F) (x := x.1) (y := θ.1) (z := θ'.1) (v := v.1)
          (by rw [Int.even_iff]; omega)
        refine (congrArg _ (diskSign_halfTurn_first hs hins hsys hfirst hlast hrot hF θ.2 θ'.2 v.2
          hn hn₀ (hσ₁' _ _ _ _ _) (hσ₁' _ _ _ _ _)
          (fun _ hJ => isTamedPath_of_isPath (A := Δ.pairData 0 1 h01.ne) hJ)
          (fun _ hJ => isTamedPath_of_isPath (A := Δ.pairData 1 0 h01.ne') hJ)
          (fun J hJ => isNearlySymmetricPathFor_turnedPaths (P := fun _ => J) (fun _ => hJ) 3)
          (hpath 0 1 h01) (hP₁ 3) t.1.2.1.1.1 t.1.2.1.2.1)).trans ?_
        exact swap₄ _ _ _ _
    · refine fun t u hu => ⟨fun h5 => ?_, fun h5 => ?_⟩
      · have hP₂ := isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP)
        refine (hasVertexSign_lastEnd Δ (F := F.turned.turned) hemb h23.ne hio.symm h01.ne
          h12.ne' hP₂ hPl.family.moved.turned.turned (he 0 1 h01.ne) hF.turned.turned hsys hlast
          hs hins
          (G := reversedTori F.abc.bc) hF.1.2.1.symm rfl
          ((Duality.hasClassMaslovIndex_classEquiv_iff
            (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (M.isCurveFamily_curve 1)
            (M.isCurveFamily_curve 2) (M.pair 1 2 h12.ne).crosses _ 1).2 t.1.2.1.1.2)
          ((Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin M.d → ℂ) (J := J 1 2)).symm.subset
            (mem_image_of_mem _ t.1.2.1.2.2)) (mem_image_of_mem _ hu)
          (fun _ => isRegularDisc_reversed (hreg 1 2 h12 _ _ _ t.1.2.1.1.2))
          (turnPair_mem (turnPair_mem t.1.2.2.2.2))
          (h5.trans_eq (fst_turnPair_twice t.1.2.2.2.2.1).symm)
          (x := θ') (y := ⟨v.1, v.2.2, v.2.1⟩) (z := x) (v := ⟨t.1.1.1, t.1.1.2.2, t.1.1.2.1⟩)
          (w := ⟨θ.1, θ.2.2, θ.2.1⟩) (turnClass (turnClass k))).congr hemb ?_
        exact (congrArg _ (hc₂' t.1.1 (J 1 2) (hpath 1 2 h12) (hP₂ 3) _ _)).trans (swap₃ _ _ _)
      · refine (hasVertexSign_firstEnd Δ (F := F.turned) hemb h12.ne h23.ne hio.symm h01.ne'
          (isNearlySymmetricPathFor_turnedPaths hP) hPl.family.moved.turned (he 0 1 h01.ne)
          hF.turned hsys hfirst hrot hs hins hF.1.2.1 rfl (hpath 1 2 h12) t.1.2.1.1.2 t.1.2.1.2.2 hu
          (hreg 1 2 h12 _ _ _ t.1.2.1.1.2)
          (t.1.2.2.1.2.turnClass (M.isCurveFamily_curve 0) (M.isCurveFamily_curve 1)
            (M.isCurveFamily_curve 3) (M.pair 0 1 h01.ne).crosses (M.pair 0 3 hio).crosses)
          (turnPair_mem t.1.2.2.2.2) (fifth_lt_dualHeight t.1.2.2.2.2.1 h5)
          (z := ⟨v.1, v.2.2, v.2.1⟩) (v := ⟨x.1, x.2.2, x.2.1⟩) (turnClass k)).congr hemb ?_
        exact (mul_comm _ _).trans (congrArg _ (one_mul _).symm)
    · refine fun t u hu => ⟨fun h5 => ?_, fun h5 => ?_⟩
      · have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
        refine (hasVertexSign_firstEnd Δ (F := F.turned.turned) hemb h23.ne hio.symm h01.ne
          h12.ne' (isNearlySymmetricPathFor_turnedPaths hP₁) hPl.family.moved.turned.turned
          (he 0 1 h01.ne) hF.turned.turned hsys hfirst hrot hs hins hF.2.1.2.1 rfl (hpath 2 3 h23)
          t.1.2.1.1.2 t.1.2.1.2.2 hu (hreg 2 3 h23 _ _ _ t.1.2.1.1.2)
          ((t.1.2.2.1.2.turnClass (M.isCurveFamily_curve 0) (M.isCurveFamily_curve 1)
            (M.isCurveFamily_curve 3) (M.pair 0 1 h01.ne).crosses
            (M.pair 0 3 hio).crosses).turnClass
            (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) (M.isCurveFamily_curve 0)
            (M.pair 1 2 h12.ne).crosses (M.pair 1 0 h01.ne').crosses)
          (turnPair_mem (turnPair_mem t.1.2.2.2.2))
          (h5.trans_eq (fst_turnPair_twice t.1.2.2.2.2.1).symm)
          (y := ⟨v.1, v.2.2, v.2.1⟩) (z := x) (v := ⟨θ.1, θ.2.2, θ.2.1⟩)
          (turnClass (turnClass k))).congr hemb ?_
        exact (mul_comm _ _).trans (congrArg _ (one_mul _).symm)
      · have hP₃ := isNearlySymmetricPathFor_turnedPaths
          (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
        refine (hasVertexSign_lastEnd Δ (F := F.turned.turned.turned) hemb hio.symm h01.ne
          h12.ne h23.ne' hP₃ hPl.family.moved.turned.turned.turned (he 0 1 h01.ne)
          hF.turned.turned.turned hsys hlast hs hins (G := reversedTori F.acd.bc) hF.2.1.2.1.symm
          rfl
          ((Duality.hasClassMaslovIndex_classEquiv_iff
            (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (M.isCurveFamily_curve 2)
            (M.isCurveFamily_curve 3) (M.pair 2 3 h23.ne).crosses _ 1).2 t.1.2.1.1.2)
          ((Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin M.d → ℂ) (J := J 2 3)).symm.subset
            (mem_image_of_mem _ t.1.2.1.2.2)) (mem_image_of_mem _ hu)
          (fun _ => isRegularDisc_reversed (hreg 2 3 h23 _ _ _ t.1.2.1.1.2))
          (turnPair_mem (turnPair_mem (turnPair_mem t.1.2.2.2.2)))
          ((fifth_lt_dualHeight t.1.2.2.2.2.1 h5).trans_eq
            (fst_turnPair_twice (turnPair_mem t.1.2.2.2.2).1).symm)
          (x := ⟨v.1, v.2.2, v.2.1⟩) (y := x) (z := θ) (v := ⟨t.1.1.1, t.1.1.2.2, t.1.1.2.1⟩)
          (w := ⟨θ'.1, θ'.2.2, θ'.2.1⟩) (turnClass (turnClass (turnClass k)))).congr hemb ?_
        exact (congrArg _ (hc₃' t.1.1 (J 2 3) (hpath 2 3 h23) (hP₃ 3) _ _)).trans (swap₃ _ _ _)
    · refine fun t u hu => ⟨fun h5 => ?_, fun h5 => ?_⟩
      · exact (hasVertexSign_lastEnd Δ hemb h01.ne h12.ne h23.ne hio hP hPl.family.moved
          (he 0 1 h01.ne) hF hsys hlast hs hins hF.2.1.2.2 rfl
          t.1.2.2.1.2 t.1.2.2.2.2 hu (hreg 0 3 (h01.trans (h12.trans h23)) _ _ _ t.1.2.2.1.2)
          t.1.2.1.2.2 h5 k).congr hemb rfl
      · have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
        have hP₃ := isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP₁)
        have hF₃ := hF.turned.turned.turned
        have hR₁ := t.1.2.1.1.2.turnClass (M.isCurveFamily_curve 0) (M.isCurveFamily_curve 1)
          (M.isCurveFamily_curve 3) (M.pair 0 1 h01.ne).crosses (M.pair 0 3 hio).crosses
        have hR₃ := (hR₁.turnClass (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2)
          (M.isCurveFamily_curve 0) (M.pair 1 2 h12.ne).crosses
          (M.pair 1 0 h01.ne').crosses).turnClass
          (M.isCurveFamily_curve 2) (M.isCurveFamily_curve 3) (M.isCurveFamily_curve 1)
          (M.pair 2 3 h23.ne).crosses (M.pair 2 1 h12.ne').crosses
        have hq₃ := turnPair_mem (turnPair_mem (turnPair_mem t.1.2.1.2.2))
        have h5' := (fifth_lt_dualHeight t.1.2.1.2.2.1 h5).trans_eq
          (fst_turnPair_twice (turnPair_mem t.1.2.1.2.2).1).symm
        have h03 := h01.trans (h12.trans h23)
        have hψ := (Duality.hasClassMaslovIndex_classEquiv_iff
            (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (M.isCurveFamily_curve 0)
            (M.isCurveFamily_curve 3) (M.pair 0 3 hio).crosses _ 1).2 t.1.2.2.1.2
        refine (hasVertexSign_firstEnd Δ (F := F.turned.turned.turned) hemb hio.symm h01.ne
          h12.ne h23.ne' hP₃ hPl.family.moved.turned.turned.turned (he 0 1 h01.ne) hF₃ hsys
          hfirst hrot hs hins (G := F.turned.turned.turned.abc.ab) hF₃.1.1 rfl (hP₃ 0) hψ
          ((Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin M.d → ℂ) (J := J 0 3)).symm.subset
            (mem_image_of_mem _ t.1.2.2.2.2)) (mem_image_of_mem _ hu)
          (fun _ => isRegularDisc_reversed (hreg 0 3 h03 _ _ _ t.1.2.2.1.2))
          hR₃ hq₃ h5'
          (w := ⟨v.1, v.2.2, v.2.1⟩) (x := ⟨t.1.1.1, t.1.1.2.2, t.1.1.2.1⟩) (y := x) (z := θ)
          (v := ⟨θ'.1, θ'.2.2, θ'.2.1⟩) (turnClass (turnClass (turnClass k)))).congr hemb ?_
        have hu₀ := isUnit_diskSign hgood h03 (pathSystem Δ hs hins (by decide) hF.2.1.2.2) t.1.2.2
        have hn := levels_classShift_of_low Δ h01.ne h12.ne h23.ne hio hP hPl.family.moved
          (he 0 1 h01.ne) hF t.1.2.1.1.2 t.1.2.1.2.2 h5
        have hpar := FarFloer.Signs.even_one_add_levels_of_diskSign_ne_zero
          (pathSystem Δ hs hins (by decide) hF.2.1.2.2) hF.2.1.2.2
          (fun _ hJ => isTamedPath_of_isPath hJ) hu₀.ne_zero
        rw [Int.even_iff] at hpar
        have hn₀ := levels_classShift_zero (F := F) (x := x.1) (y := θ.1) (z := θ'.1) (v := v.1)
          (by rw [Int.even_iff]; omega)
        refine (congrArg _ (diskSign_halfTurn_last hs hins hsys hfirst hlast hrot hF x.2 θ.2 θ'.2
          hn hn₀
          (isTurnModelSign_round hsys x.2 θ.2 θ'.2 t.1.1.2 (hσ₁' _ _ _ _ _) (hτ₃' _ _ _ _ _))
          (isTurnModelSign_round hsys x.2 θ.2 θ'.2 v.2 (hσ₁' _ _ _ _ _) (hτ₃' _ _ _ _ _))
          (fun _ hJ => isTamedPath_of_isPath (A := Δ.pairData 0 3 hio) hJ)
          (fun _ hJ => isTamedPath_of_isPath (A := Δ.pairData 3 0 hio.symm) hJ)
          (fun J hJ => isNearlySymmetricPathFor_turnedPaths (P := fun _ => J) (fun _ => hJ) 3)
          (hpath 0 3 h03) (hP₃ 0) t.1.2.2.1.1 t.1.2.2.2.1)).trans ?_
        exact loopAlg (hσ₁ x θ θ' v _) (hτ₂ x θ θ' v _) (hσ₁ x θ θ' t.1.1 _)
          (hτ₃ x θ θ' v _) (hτ₃ x θ θ' t.1.1 _) _ _
  · beta_reduce
    rw [rigidRectangleSign_frameOrientation_third hJ h01 h12 h23 hPl he hF hsys t.1 t.2.2 ht
      (isDoubleTurnSign_frameOrientation₁₃ Δ h01.ne h12.ne h23.ne (by decide) hP hPl.family.moved
        (he 0 1 h01.ne) hF hsys _ t.1.2 (hτ₃' x θ θ' v' _))]
    rcases hτ₃ x θ θ' v' (F.classShift x.1 θ.1 θ'.1 v'.1 (-1)) with h | h <;> rw [h] <;> ring

omit [Fact (1 ≤ (4 : ℝ≥0∞))] in
/-- **The signed inequality of triangles** at each prime. -/
theorem hasSignedTriangles {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [CompactSpace S] {t : ℕ} (F : TriangleFrame S t) {q : ℕ} (hq : q.Prime) :
    HasSignedTriangles F q :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  hasSignedTriangles_of_plumbedSums F hq fun _ Δ hk hadm _ hG _ sgn hs hins hsgn θ θ' m =>
    hasPlumbedSums_quadruple Δ sgn hG hs hins θ θ' m hk hadm hsgn

end FloerTheory.InfinityPrime

end
