/-
Values of products of forms at solutions near glued ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedConditions
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfJetLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmoothHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.TangentDeterminants
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TangentBasis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoordinateSign

/-!
# Values of products of forms near glued solutions

On longer and longer necks let solutions lie in the slices of glued solutions and tend to them.
Then the value of a product of forms on the halves tends to the product of the values.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.hasSmoothLimit`: the solutions converge on
  both halves.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_value_slice`: the values.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_value_slice_zero`: the values of forms
  of other degrees.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Two sets of coordinates as the conditions of one operator. -/
private theorem exists_sumCoordinates {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k j : ℕ} {S : X →L[ℝ] Y}
    {φ : X →L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin j)}
    (h : (S.prod φ).IsInvertible) :
    ∃ L : Unit × X →L[ℝ] Y × (Unit × EuclideanSpace ℝ (Fin (k + j))), L.IsInvertible ∧
      ∀ v, L v = (S v.2, sumCoordinates k j (((), (φ v.2).1), ((), (φ v.2).2))) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨_, ⟨((ContinuousLinearEquiv.uniqueProd ℝ X Unit).trans g).trans
    ((ContinuousLinearEquiv.refl ℝ Y).prodCongr (EuclideanSpace.finAddEquivProd.symm.trans
      (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin (k + j))) Unit).symm)), rfl⟩,
    fun v => ?_⟩
  have h1 : g v.2 = (S v.2, φ v.2) := DFunLike.congr_fun hg v.2
  exact congrArg (fun y : Y × _ => (y.1, ((), EuclideanSpace.finAddEquivProd.symm y.2))) h1

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A : M → FormSpace} {k j : ℕ}
  {φ : F.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin j)}
  {u : EuclideanSpace ℝ (Fin (k + j)) →L[ℝ] F.imaginaryForms.jets}
  {v : Fin (k + j) → F.imaginaryForms.smoothSections}

/-- The forms `v` are the basis of the tangent space at `A` which is dual to the coordinates `φ`. -/
private structure IsTangentBasis (P : Perturbation F) (A : M → FormSpace)
    (φ : F.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin j))
    (u : EuclideanSpace ℝ (Fin (k + j)) →L[ℝ] F.imaginaryForms.jets)
    (v : Fin (k + j) → F.imaginaryForms.smoothSections) : Prop where
  isRegularPoint : P.IsRegularPoint (k + j) A
  isInvertible : ((P.linearEquation A).prod φ).IsInvertible
  linearEquation_eq_zero (w : EuclideanSpace ℝ (Fin (k + j))) : P.linearEquation A (u w) = 0
  apply_eq (w : EuclideanSpace ℝ (Fin (k + j))) : φ (u w) = EuclideanSpace.finAddEquivProd w
  smoothJet_eq (m : Fin (k + j)) :
    F.imaginaryForms.smoothJet (v m) = u (EuclideanSpace.single m 1)
  deformation_add_eq_zero (m : Fin (k + j)) (y : M) :
    F.deformation A (fun y => toForm ((v m).1 y)) y + P.deriv A (fun y => toForm ((v m).1 y)) y = 0

/-- The value of a form on such a basis. -/
private theorem IsTangentBasis.exists_value_mul_abs_det [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {C : ℝ≥0} (h : IsTangentBasis P A φ u v) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) {Z : Type*} [TopologicalSpace Z]
    {D : Z → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (o : Orientation D)
    {z : Z} (hz : D z = P.linearEquation A)
    {σ : Unit × (M → FormSpace) → (Unit × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Unit × EuclideanSpace ℝ (Fin (k + j)))) → ℤ}
    (hσ : σ ((), A) (P.problem.framedLinearization ((), A) (k + j)) =
      o.signOf z (P.problem.framedLinearization ((), A) (k + j)))
    (Ω : SectionForm M FormSpace (k + j)) : ∃ L : Unit × F.imaginaryForms.jets →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Unit × EuclideanSpace ℝ (Fin (k + j))),
      L.IsInvertible ∧ (∀ v, L v = (P.linearEquation A v.2,
        sumCoordinates k j (((), (φ v.2).1), ((), (φ v.2).2)))) ∧
      P.problem.value σ (Ω.onPairs Unit) ((), A) * |(P.frameCoordinates (k + j) A ∘L u).det| =
        o.signOf z L * Ω A fun m x => toForm ((v m).1 x) := by
  obtain ⟨L, hL, hLv⟩ := exists_sumCoordinates h.isInvertible
  refine ⟨L, hL, hLv, h.isRegularPoint.value_mul_abs_det hA hC hL
    (fun v => congrArg Prod.fst (hLv v)) (fun c => ?_) o hz hσ h.smoothJet_eq Ω⟩
  rw [hLv, h.linearEquation_eq_zero, h.apply_eq]
  exact Prod.ext rfl (Prod.ext rfl (EuclideanSpace.finAddEquivProd.symm_apply_apply c))

/-- The absolute value of a form on such a basis. -/
private theorem IsTangentBasis.abs_value_mul_abs_det [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {C : ℝ≥0} (h : IsTangentBasis P A φ u v) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) {Z : Type*} [TopologicalSpace Z]
    {D : Z → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (o : Orientation D)
    {z : Z} (hz : D z = P.linearEquation A) {n : ℕ} (hn : k + j = n)
    {σ : Unit × (M → FormSpace) → (Unit × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Unit × EuclideanSpace ℝ (Fin n))) → ℤ}
    (hσ : σ ((), A) (P.problem.framedLinearization ((), A) n) =
      o.signOf z (P.problem.framedLinearization ((), A) n)) (Ω : SectionForm M FormSpace n) :
    |P.problem.value σ (Ω.onPairs Unit) ((), A)| * |(P.frameCoordinates (k + j) A ∘L u).det| =
      |Ω A fun m x => toForm ((v (m.cast hn.symm)).1 x)| := by
  subst hn
  obtain ⟨S, hS, hSv, h1⟩ := h.exists_value_mul_abs_det hA hC o hz hσ Ω
  have h2 : |o.signOf z S| = 1 := (abs_eq zero_le_one).2 (o.sign_eq_one_or
    ((corner_bordered S).trans ((ContinuousLinearMap.ext fun v =>
      congrArg Prod.fst (hSv ((), v))).trans hz.symm)) (isInvertible_bordered hS))
  rw [← abs_abs (ContinuousLinearMap.det _), ← abs_mul, h1, abs_mul, ← Int.cast_abs, h2,
    Int.cast_one, one_mul]
  rfl

end

/-- The sign of glued problems without parameters. -/
private theorem gluedSign_unit {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    gluedSign Unit Unit V W = productSign V W := by
  rw [gluedSign, ← basisSign_prodUnique, basisSign_of_subsingleton, finrank_zero_of_subsingleton,
    zero_mul, pow_zero, mul_one, one_mul]

/-- The distance of values with signs. -/
private theorem norm_sub_le_of_signs {K p q B χ s t m : ℤ} {v d Ω x y v' v'' : ℝ} (hK : K * K = 1)
    (hB : B = K * (p * q)) (hm : m = B * χ * (s * t)) (hm1 : m = 1 ∨ m = -1) (hd : d ≠ 0)
    (hv : v * d = m * Ω) (hv' : v' = s * x) (hv'' : v'' = t * y) :
    ‖K * v - χ * (p * v' * (q * v''))‖ ≤ ‖Ω / d - x * y‖ := by
  have h1 : K * m = p * q * χ * s * t := by
    rw [hm, hB]
    linear_combination (p * q * χ * s * t) * hK
  have h2 : (K : ℝ) * m = p * q * χ * s * t := by exact_mod_cast h1
  have h3 : K * v - χ * (p * v' * (q * v'')) = (K * m : ℤ) * (Ω / d - x * y) := by
    rw [eq_div_of_mul_eq hd hv, hv', hv'']
    push_cast
    linear_combination x * y * h2
  have h4 : |K * m| = 1 := by
    rcases mul_self_eq_one_iff.1 hK with rfl | rfl <;> rcases hm1 with rfl | rfl <;> rfl
  rw [h3, norm_mul, Real.norm_eq_abs, ← Int.cast_abs, h4, Int.cast_one, one_mul]

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {a : L → FormSpace} {b : R → FormSpace} {A : ∀ i, M i → FormSpace} {k j : ℕ} {C' C'' : ℝ≥0}
  {𝒟' : Set (L → FormSpace)} {𝒟'' : Set (R → FormSpace)} {Ω' : SectionForm L FormSpace k}
  {Ψ' : SectionForm L FormSpace (k + 1)} {Ω'' : SectionForm R FormSpace j}
  {Ψ'' : SectionForm R FormSpace (j + 1)} {K' : Set L} {K'' : Set R}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R] in
/-- The glued connection on the left half. -/
private theorem glue_left {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {T : MetricFrame I M 4} {r : ℝ} (X : LongNeck T' s T'' s' T r) (a : L → FormSpace)
    (b : R → FormSpace) {x : L} (hx : s x < r / 2) : X.glue a b (X.left x) = a x := by
  have h1 : s x < 2 * r := by linarith [X.pos]
  rw [X.glue_eq a b (by rw [X.isNeckHalf_left.apply_eq x h1]; linarith),
    X.left.left_inv (X.isNeckHalf_left.source_eq ▸ h1)]

/-- **Tangent vectors which come from the orthonormal bases on the halves** converge to these. -/
private theorem hasSmoothLimit_frames (hr : Tendsto r l atTop)
    (hP' : ∀ i, (X i).IsHalfTerm (P i) P') (hP'' : ∀ i, (X i).swap.IsHalfTerm (P i) P'')
    (hC' : F'.imaginaryForms.IsEmbedded C') (hC'' : F''.imaginaryForms.IsEmbedded C'')
    (hA : ∀ i, (F i).IsConnection (A i)) (hAa : HasSmoothLimit l X F' A a)
    (hAb : HasSmoothLimit l (fun i => (X i).swap) F'' A b) (ha : F'.IsConnection a)
    (hb : F''.IsConnection b) {v : ∀ i, Fin (k + j) → (F i).imaginaryForms.smoothSections}
    (h0 : ∀ᶠ i in l, ∀ m y, (F i).deformation (A i) (fun y => toForm ((v i m).1 y)) y +
      (P i).deriv (A i) (fun y => toForm ((v i m).1 y)) y = 0)
    (hv : ∀ m, Tendsto (fun i => ((X i).pieces (ImaginaryForm 4)
      (hP' i).isIdentification_imaginaryForms (hP'' i).isIdentification_imaginaryForms).cut
        ((F i).imaginaryForms.smoothJet (v i m))) l
      (𝓝 (P'.frameJet k a (EuclideanSpace.finAddEquivProd (EuclideanSpace.single m 1)).1,
        P''.frameJet j b (EuclideanSpace.finAddEquivProd (EuclideanSpace.single m 1)).2))) :
    ∃ (v' : Fin (k + j) → F'.imaginaryForms.smoothSections)
      (v'' : Fin (k + j) → F''.imaginaryForms.smoothSections),
      (∀ m, HasSmoothLimit l X F' (fun i y => toForm ((v i m).1 y)) fun x => toForm ((v' m).1 x)) ∧
      (∀ m, HasSmoothLimit l (fun i => (X i).swap) F'' (fun i y => toForm ((v i m).1 y)) fun x =>
        toForm ((v'' m).1 x)) ∧
      (∀ m, v' (Fin.castAdd j m) = (P'.problem.frameAt ((), a) k m).2 ∧
        v'' (Fin.castAdd j m) = 0) ∧
      ∀ m, v' (Fin.natAdd k m) = 0 ∧
        v'' (Fin.natAdd k m) = (P''.problem.frameAt ((), b) j m).2 := by
  let v' : Fin (k + j) → F'.imaginaryForms.smoothSections :=
    Fin.addCases (fun m => (P'.problem.frameAt ((), a) k m).2) fun _ => 0
  let v'' : Fin (k + j) → F''.imaginaryForms.smoothSections :=
    Fin.addCases (fun _ => 0) fun m => (P''.problem.frameAt ((), b) j m).2
  have h1 (m : Fin (k + j)) : P'.frameJet k a (EuclideanSpace.finAddEquivProd
        (EuclideanSpace.single m 1)).1 = F'.imaginaryForms.smoothJet (v' m) ∧
      P''.frameJet j b (EuclideanSpace.finAddEquivProd (EuclideanSpace.single m 1)).2 =
        F''.imaginaryForms.smoothJet (v'' m) := by
    induction m using Fin.addCases with
    | left m =>
      simp only [v', v'', finAddEquivProd_single_castAdd, Fin.addCases_left, map_zero,
        P'.frameJet_single, and_self]
    | right m =>
      simp only [v', v'', finAddEquivProd_single_natAdd, Fin.addCases_right, map_zero,
        P''.frameJet_single, and_self]
  have h2 (m : Fin (k + j)) := tendsto_leftJets hr (hv m)
  exact ⟨v', v'', fun m => hAa.tangent hP' hr hC' hA ha
      (fun i => MetricBundle.isJet_smoothJet (v i m)) (h0.mono fun i hi => hi m)
        (MetricBundle.isJet_smoothJet (v' m)) ((h1 m).1 ▸ (h2 m).1),
    fun m => hAb.tangent hP'' hr hC'' hA hb (fun i => MetricBundle.isJet_smoothJet (v i m))
      (h0.mono fun i hi => hi m) (MetricBundle.isJet_smoothJet (v'' m)) ((h1 m).2 ▸ (h2 m).2),
    fun m => ⟨Fin.addCases_left m, Fin.addCases_left m⟩,
    fun m => ⟨Fin.addCases_right m, Fin.addCases_right m⟩⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  (ha : P'.problem.IsSolution ((), a)) (hb : P''.problem.IsSolution ((), b))
  (hab : W'.AreMatched W'' a b) (hk : P'.IsRegularPoint k a) (hj : P''.IsRegularPoint j b)
  {x : ∀ i, (F i).imaginaryForms.jets} (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0))
include h ha hb hab hk hj hx

/-- **Bases of the tangent spaces** near glued solutions. -/
private theorem IsStretching.exists_basis [l.NeBot]
    (hA : ∀ᶠ i in l, (F i).theory.IsTranslate ((), (X i).glue a b) ((), x i) ((), A i) ∧
      (F i).theory.IsField (A i)) :
    ∃ (u : ∀ i, EuclideanSpace ℝ (Fin (k + j)) →L[ℝ] (F i).imaginaryForms.jets)
      (v : ∀ i, Fin (k + j) → (F i).imaginaryForms.smoothSections),
      (∀ᶠ i in l, IsTangentBasis (P i) (A i) ((P'.frameCoordinates k a).prodMap
        (P''.frameCoordinates j b) ∘L ((X i).pieces (ImaginaryForm 4)
          (h.isGluedProblem i).left.isIdentification_imaginaryForms
          (h.isGluedProblem i).right.isIdentification_imaginaryForms).cut) (u i) (v i)) ∧
      Tendsto (fun i => |((P i).frameCoordinates (k + j) (A i) ∘L u i).det|) l (𝓝 1) ∧
      ∀ w, Tendsto (fun i => ((X i).pieces (ImaginaryForm 4)
          (h.isGluedProblem i).left.isIdentification_imaginaryForms
          (h.isGluedProblem i).right.isIdentification_imaginaryForms).cut (u i w)) l
        (𝓝 (P'.frameJet k a (EuclideanSpace.finAddEquivProd w).1,
          P''.frameJet j b (EuclideanSpace.finAddEquivProd w).2)) := by
  have hC' := W'.isEndSystem.exists_isSobolevPiece_univ.imp fun _ => F'.imaginaryForms.isEmbedded
  have hC'' := W''.isEndSystem.exists_isSobolevPiece_univ.imp fun _ => F''.imaginaryForms.isEmbedded
  have hC (i : ι) : ∃ C, (F i).imaginaryForms.IsEmbedded C :=
    let ⟨_, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
    ⟨_, (F i).imaginaryForms.isEmbedded hC⟩
  obtain ⟨C', hC'⟩ := hC'
  obtain ⟨C'', hC''⟩ := hC''
  have i₀ : ι := (Filter.nonempty_of_neBot l).some
  have hs : Measurable s := (X i₀).isNeckTime_left.contMDiff.continuous.measurable
  have hs' : Measurable s' := (X i₀).isNeckTime_right.contMDiff.continuous.measurable
  have hu := h.exists_tangentBasis ha hb hab hx hA hk hj hs hs' hC' hC''
  obtain ⟨u, hu, hulim⟩ := hu
  have hreg := h.eventually_isRegularPoint ha hb hab hx hA hk hj hs hs' hC' hC''
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := k) (m := j)
  have hv : ∀ᶠ i in l, ∃ v : Fin (k + j) → (F i).imaginaryForms.smoothSections, ∀ m,
      (F i).imaginaryForms.smoothJet (v m) = u i (e (EuclideanSpace.single m 1)) ∧ ∀ y,
        (F i).deformation (A i) (fun y => toForm ((v m).1 y)) y +
          (P i).deriv (A i) (fun y => toForm ((v m).1 y)) y = 0 := by
    filter_upwards [hreg, hA, hu] with i h1 h2 h3
    exact Classical.skolem.1 fun m => h1.exists_smoothJet_eq h2.2 (hC i).choose_spec
      (h3.2 (e (EuclideanSpace.single m 1))).1
  obtain ⟨v, hv⟩ := skolem.1 hv
  refine ⟨fun i => u i ∘L (e : _ →L[ℝ] _), v, ?_, ?_, fun w => hulim (e w)⟩
  · filter_upwards [hreg, hu, hv] with i h1 h2 h3
    exact ⟨h1, h2.1, fun w => (h2.2 (e w)).1, fun w => (h2.2 (e w)).2, fun m => (h3 m).1,
      fun m => (h3 m).2⟩
  · refine tendsto_abs_det_frameCoordinates hk ha.isField hC' hj hb.isField hC'' ?_ fun w =>
      hulim (e w)
    filter_upwards [hreg, hA, hu] with i h1 h2 h3
    exact ⟨h1, h2.2, hC i, fun w => (h3.2 (e w)).1⟩

variable {Z' Z'' : Type*} {Z : ι → Type*} [TopologicalSpace Z'] [TopologicalSpace Z'']
  [∀ i, TopologicalSpace (Z i)]
  {D' : Z' → F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}
  {D'' : Z'' → F''.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T''.volume}
  {D : ∀ i, Z i → (F i).imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 (T i).volume}
  {o' : Orientation D'} {o'' : Orientation D''} {o : ∀ i, Orientation (D i)} {χ : ι → Z' → Z'' → ℤ}
  {z' : Z'} {z'' : Z''}
  {σ' : Unit × (L → FormSpace) → (Unit × F'.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T'.volume × (Unit × EuclideanSpace ℝ (Fin k))) → ℤ}
  {σ'' : Unit × (R → FormSpace) → (Unit × F''.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T''.volume × (Unit × EuclideanSpace ℝ (Fin j))) → ℤ}
  {σ : ∀ i, Unit × (M i → FormSpace) → (Unit × (F i).imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 (T i).volume × (Unit × EuclideanSpace ℝ (Fin (k + j)))) → ℤ}

omit [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] hab hk hj in
/-- **Solutions in the slices** of glued solutions converge on both halves. -/
theorem IsStretching.hasSmoothLimit (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
    {w : ∀ i, M i → ImaginaryForm 4} (hw : ∀ i, (F i).imaginaryForms.IsJet (x i).1 (w i))
    (hAw : ∀ i, A i = (X i).glue a b + fun y => toForm (w i y))
    (h0 : ∀ᶠ i in l, (P i).problem.IsSolution ((), A i) ∧
      ∀ y, (F i).deformation ((X i).glue a b) (fun y => toForm (w i y)) y 0 = 0) :
    (∀ i, (F i).IsConnection (A i)) ∧ HasSmoothLimit l X F' A a ∧
      HasSmoothLimit l (fun i => (X i).swap) F'' A b := by
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  replace ha := Perturbation.isSolution_of_problem ha
  replace hb := Perturbation.isSolution_of_problem hb
  have hP' (i : ι) := (h.isGluedProblem i).left.isHalfTerm
  have hP'' (i : ι) := (h.isGluedProblem i).right.isHalfTerm
  have hG (i : ι) : (F i).IsConnection ((X i).glue a b) := (X i).isConnection_glue
    (hP' i).isIdentification (hP'' i).isIdentification ha.isConnection hb.isConnection
  obtain rfl := funext hAw
  have h1 : ∀ᶠ i in l, ∀ y, (P i).equation ((X i).glue a b + fun y => toForm (w i y)) y = 0 :=
    h0.mono fun i hi => congrFun
      (Perturbation.isSolution_iff.1 (Perturbation.isSolution_of_problem hi.1)).2
  refine ⟨fun i => (hG i).add ((F i).isConnection_toForm (hw i).isSmooth),
    hasSmoothLimit_add_toForm hP' h.tendsto hE₁ (F'.imaginaryForms.isEmbedded hC') ha hG
      (.of_forall fun i x hx => glue_left _ _ _ hx) hw hx h1 (h0.mono fun i hi => hi.2),
    hasSmoothLimit_add_toForm hP'' h.tendsto hE₂ (F''.imaginaryForms.isEmbedded hC'') hb hG
      (.of_forall fun i x hx => ?_) hw hx h1 (h0.mono fun i hi => hi.2)⟩
  rw [← (X i).swap_glue]
  exact glue_left _ _ _ hx

variable (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
    {w : ∀ i, M i → ImaginaryForm 4} (hw : ∀ i, (F i).imaginaryForms.IsJet (x i).1 (w i))
    (hAw : ∀ i, A i = (X i).glue a b + fun y => toForm (w i y))
    (h0 : ∀ᶠ i in l, (P i).problem.IsSolution ((), A i) ∧
      ∀ y, (F i).deformation ((X i).glue a b) (fun y => toForm (w i y)) y 0 = 0)
include hE₁ hE₂ hw hAw h0

/-- **Bases of the tangent spaces** which converge to the orthonormal bases on the halves. -/
private theorem IsStretching.exists_basis_hasSmoothLimit [l.NeBot] :
    ∃ (u : ∀ i, EuclideanSpace ℝ (Fin (k + j)) →L[ℝ] (F i).imaginaryForms.jets)
      (v : ∀ i, Fin (k + j) → (F i).imaginaryForms.smoothSections)
      (v' : Fin (k + j) → F'.imaginaryForms.smoothSections)
      (v'' : Fin (k + j) → F''.imaginaryForms.smoothSections),
      (∀ᶠ i in l, IsTangentBasis (P i) (A i) ((P'.frameCoordinates k a).prodMap
        (P''.frameCoordinates j b) ∘L ((X i).pieces (ImaginaryForm 4)
          (h.isGluedProblem i).left.isIdentification_imaginaryForms
          (h.isGluedProblem i).right.isIdentification_imaginaryForms).cut) (u i) (v i)) ∧
      Tendsto (fun i => |((P i).frameCoordinates (k + j) (A i) ∘L u i).det|) l (𝓝 1) ∧
      (∀ m, HasSmoothLimit l X F' (fun i y => toForm ((v i m).1 y)) fun x => toForm ((v' m).1 x)) ∧
      (∀ m, HasSmoothLimit l (fun i => (X i).swap) F'' (fun i y => toForm ((v i m).1 y)) fun x =>
        toForm ((v'' m).1 x)) ∧
      (∀ m, v' (Fin.castAdd j m) = (P'.problem.frameAt ((), a) k m).2 ∧
        v'' (Fin.castAdd j m) = 0) ∧
      ∀ m, v' (Fin.natAdd k m) = 0 ∧
        v'' (Fin.natAdd k m) = (P''.problem.frameAt ((), b) j m).2 := by
  obtain ⟨u, v, hu, hdet, hulim⟩ := h.exists_basis (A := A) ha hb hab hk hj hx
    (h0.mono fun i hi => ⟨⟨w i, hw i, Prod.ext rfl (hAw i)⟩, hi.1.isField⟩)
  have hC' := W'.isEndSystem.exists_isSobolevPiece_univ
  have hC'' := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C', hC'⟩ := hC'
  obtain ⟨C'', hC''⟩ := hC''
  obtain ⟨hAc, hAa, hAb⟩ := h.hasSmoothLimit ha hb hx hE₁ hE₂ hw hAw h0
  obtain ⟨v', v'', h1⟩ := hasSmoothLimit_frames h.tendsto
    (fun i => (h.isGluedProblem i).left.isHalfTerm) (fun i => (h.isGluedProblem i).right.isHalfTerm)
    (F'.imaginaryForms.isEmbedded hC') (F''.imaginaryForms.isEmbedded hC'') hAc hAa hAb ha.isField.1
    hb.isField.1 (hu.mono fun i hi m => hi.deformation_add_eq_zero m) fun m =>
      (hulim (EuclideanSpace.single m 1)).congr' (hu.mono fun i hi =>
        congrArg _ (hi.smoothJet_eq m).symm)
  exact ⟨u, v, v', v'', hu, hdet, h1⟩

/-- **The values of products of forms of other degrees** at solutions in the slices of glued
solutions tend to zero. -/
theorem IsStretching.tendsto_value_slice_zero {p q : ℕ} (hpq : k + j = p + q) (hp : k ≠ p)
    {Ω' : SectionForm L FormSpace p} {Ψ' : SectionForm L FormSpace (p + 1)}
    {Ω'' : SectionForm R FormSpace q} {Ψ'' : SectionForm R FormSpace (q + 1)}
    (h' : F'.forms.IsExtDeriv 𝒟' Ω' Ψ') (h'' : F''.forms.IsExtDeriv 𝒟'' Ω'' Ψ'')
    (hK' : IsCompact K') (hK'' : IsCompact K'') (hΩ' : Ω'.SeesOnly K') (hΩ'' : Ω''.SeesOnly K'')
    (h𝒟' : F'.IsNeighbourhood 𝒟' a) (h𝒟'' : F''.IsNeighbourhood 𝒟'' b)
    {σ : ∀ i, Unit × (M i → FormSpace) → (Unit × (F i).imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (T i).volume × (Unit × EuclideanSpace ℝ (Fin (p + q)))) → ℤ}
    (hσ : ∀ᶠ i in l, ∃ z, D i z = (P i).linearEquation (A i) ∧
      σ i ((), A i) ((P i).problem.framedLinearization ((), A i) (p + q)) =
        (o i).signOf z ((P i).problem.framedLinearization ((), A i) (p + q))) :
    Tendsto (fun i => (P i).problem.value (σ i) (((X i).wedge Ω' Ω'').onPairs Unit) ((), A i)) l
      (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨u, v, v', v'', hu, hdet, h1, h2, h3, h4⟩ := h.exists_basis_hasSmoothLimit ha hb hab hk hj
    hx hE₁ hE₂ hw hAw h0
  obtain ⟨-, hAa, hAb⟩ := h.hasSmoothLimit ha hb hx hE₁ hE₂ hw hAw h0
  have h6 := tendsto_wedge_zero h.tendsto h' h'' hK' hK'' hΩ' hΩ'' hAa hAb ha.isField.1 hb.isField.1
    h𝒟' h𝒟'' (fun m => h1 (m.cast hpq.symm)) (fun m => h2 (m.cast hpq.symm))
    (fun m => F'.isConnection_toForm (MetricBundle.isJet_smoothJet (v' _)).isSmooth)
    (fun m => F''.isConnection_toForm (MetricBundle.isJet_smoothJet (v'' _)).isSmooth)
    (S := Finset.univ.map ((Fin.castAddEmb j).trans (finCongr hpq).toEmbedding)) (by simpa)
    (fun m hm => funext fun x => ?_) fun m hm => funext fun x => ?_
  · have h7 := h6.abs.div hdet one_ne_zero
    rw [abs_zero, zero_div] at h7
    refine tendsto_zero_iff_abs_tendsto_zero _ |>.2 (h7.congr' ?_)
    filter_upwards [hσ, hu, h0, hdet.eventually_ne one_ne_zero] with i hσ hu h0 hdet
    obtain ⟨z, hz, hzσ⟩ := hσ
    obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
    exact (eq_div_of_mul_eq hdet (hu.abs_value_mul_abs_det h0.1.isField
      ((F i).imaginaryForms.isEmbedded hC) (o i) hz hpq hzσ ((X i).wedge Ω' Ω''))).symm
  · obtain ⟨m, rfl⟩ := (finCongr hpq).surjective m
    induction m using Fin.addCases with
    | left m => exact (hm (by simp)).elim
    | right m =>
      rw [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, (h4 m).1]
      exact map_zero toForm
  · obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 hm
    rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self, Fin.coe_castAddEmb, (h3 m).2]
    exact map_zero toForm

variable (h' : F'.forms.IsExtDeriv 𝒟' Ω' Ψ') (h'' : F''.forms.IsExtDeriv 𝒟'' Ω'' Ψ'')
    (hK' : IsCompact K') (hK'' : IsCompact K'') (hΩ' : Ω'.SeesOnly K') (hΩ'' : Ω''.SeesOnly K'')
    (h𝒟' : F'.IsNeighbourhood 𝒟' a) (h𝒟'' : F''.IsNeighbourhood 𝒟'' b)
include h' h'' hK' hK'' hΩ' hΩ'' h𝒟' h𝒟''

/-- **The values of products of forms** on bases of the tangent spaces. -/
private theorem IsStretching.exists_basis_wedge [l.NeBot] :
    ∃ (u : ∀ i, EuclideanSpace ℝ (Fin (k + j)) →L[ℝ] (F i).imaginaryForms.jets)
      (v : ∀ i, Fin (k + j) → (F i).imaginaryForms.smoothSections),
      (∀ᶠ i in l, IsTangentBasis (P i) (A i) ((P'.frameCoordinates k a).prodMap
        (P''.frameCoordinates j b) ∘L ((X i).pieces (ImaginaryForm 4)
          (h.isGluedProblem i).left.isIdentification_imaginaryForms
          (h.isGluedProblem i).right.isIdentification_imaginaryForms).cut) (u i) (v i)) ∧
      Tendsto (fun i => |((P i).frameCoordinates (k + j) (A i) ∘L u i).det|) l (𝓝 1) ∧
      Tendsto (fun i => (X i).wedge Ω' Ω'' (A i) fun m y => toForm ((v i m).1 y)) l
        (𝓝 ((Ω' a fun m x => toForm ((P'.problem.frameAt ((), a) k m).2.1 x)) *
          Ω'' b fun m x => toForm ((P''.problem.frameAt ((), b) j m).2.1 x))) := by
  obtain ⟨u, v, v', v'', hu, hdet, h1, h2, h3, h4⟩ := h.exists_basis_hasSmoothLimit ha hb hab hk hj
    hx hE₁ hE₂ hw hAw h0
  obtain ⟨-, hAa, hAb⟩ := h.hasSmoothLimit ha hb hx hE₁ hE₂ hw hAw h0
  have h5 := tendsto_wedge h.tendsto h' h'' hK' hK'' hΩ' hΩ'' hAa hAb ha.isField.1 hb.isField.1 h𝒟'
    h𝒟'' h1 h2 (fun m => F'.isConnection_toForm (MetricBundle.isJet_smoothJet (v' m)).isSmooth)
    (fun m => F''.isConnection_toForm (MetricBundle.isJet_smoothJet (v'' m)).isSmooth) fun m => ?_
  · simp only [Function.comp_def, h3, h4] at h5
    exact ⟨u, v, hu, hdet, h5⟩
  · funext x
    simp only [h4]
    exact map_zero toForm

/-- **The values of products of forms** at solutions in the slices of glued solutions. -/
theorem IsStretching.tendsto_value_slice
    (ho : Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
      (h.isGluedProblem i).left.isIdentification_imaginaryForms
      (h.isGluedProblem i).right.isIdentification_imaginaryForms) χ o o' o'')
    (hz' : D' z' = P'.linearEquation a) (hz'' : D'' z'' = P''.linearEquation b)
    (hσ' : σ' ((), a) (P'.problem.framedLinearization ((), a) k) =
      o'.signOf z' (P'.problem.framedLinearization ((), a) k))
    (hσ'' : σ'' ((), b) (P''.problem.framedLinearization ((), b) j) =
      o''.signOf z'' (P''.problem.framedLinearization ((), b) j))
    (hσ : ∀ᶠ i in l, ∃ z, D i z = (P i).linearEquation (A i) ∧
      σ i ((), A i) ((P i).problem.framedLinearization ((), A i) (k + j)) =
        (o i).signOf z ((P i).problem.framedLinearization ((), A i) (k + j))) :
    Tendsto (fun i => coordinateSign (k + j) *
        (P i).problem.value (σ i) (((X i).wedge Ω' Ω'').onPairs Unit) ((), A i) -
      χ i z' z'' * (coordinateSign k * P'.problem.value σ' (Ω'.onPairs Unit) ((), a) *
        (coordinateSign j * P''.problem.value σ'' (Ω''.onPairs Unit) ((), b)))) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨u, v, hu, hdet, hΩ⟩ := h.exists_basis_wedge ha hb hab hk hj hx hE₁ hE₂ hw hAw h0 h' h''
    hK' hK'' hΩ' hΩ'' h𝒟' h𝒟''
  have hT := h.isSplitting_linearEquation (A := A) ha hb hab hx
    (h0.mono fun i hi => ⟨⟨w i, hw i, Prod.ext rfl (hAw i)⟩, hi.1.isField⟩)
  rw [← hz', ← hz''] at hT
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  have i₀ : ι := (Filter.nonempty_of_neBot l).some
  have h1 := ho.eventually_signOf_conditions_eq (isExhausting_pieces (ImaginaryForm 4) X h.tendsto
      (X i₀).isNeckTime_left.contMDiff.continuous.measurable
      (X i₀).isNeckTime_right.contMDiff.continuous.measurable _ _)
    (fun v => (congrArg Prod.fst (hk.framedLinearization_eq ha.isField v)).trans
      (DFunLike.congr_fun hz' v.2).symm)
    (fun v => (congrArg Prod.fst (hj.framedLinearization_eq hb.isField v)).trans
      (DFunLike.congr_fun hz'' v.2).symm)
    (hk.isInvertible ha.isField (F'.imaginaryForms.isEmbedded hC'))
    (hj.isInvertible hb.isField (F''.imaginaryForms.isEmbedded hC'')) hT (sumCoordinates k j)
  have h2 := hΩ.div hdet one_ne_zero
  rw [div_one] at h2
  refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.1 h2)
  filter_upwards [h1, hσ, hu, h0, hdet.eventually_ne one_ne_zero] with i h1 hσ hu h0 hdet
  obtain ⟨z, hz, hzσ⟩ := hσ
  obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
  have h3 := hu.exists_value_mul_abs_det h0.1.isField ((F i).imaginaryForms.isEmbedded hC) (o i) hz
    hzσ ((X i).wedge Ω' Ω'')
  obtain ⟨S, hS, hSv, h3⟩ := h3
  have h4 := h1 z S hz hS fun v => (hSv ((), v)).trans (congrArg (Prod.mk _) (congrArg _ (Prod.ext
    (congrArg Prod.snd (hk.framedLinearization_eq ha.isField ((), _))).symm
    (congrArg Prod.snd (hj.framedLinearization_eq hb.isField ((), _))).symm)))
  refine norm_sub_le_of_signs (coordinateSign_mul_self _) ?_ h4 ?_ hdet h3
    (congrArg (fun n : ℤ => (n : ℝ) * _) hσ') (congrArg (fun n : ℤ => (n : ℝ) * _) hσ'')
  · rw [gluedSign_unit]
    exact basisSign_sumCoordinates k j
  · exact (o i).sign_eq_one_or ((corner_bordered S).trans ((ContinuousLinearMap.ext fun v =>
      congrArg Prod.fst (hSv ((), v))).trans hz.symm)) (isInvertible_bordered hS)

end LongNeck

end FurtherProofs.InstantonKnot
