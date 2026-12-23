/-
The numbers of products with a torus whose second circle is long.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ExistsStretching
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSmoothTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RegularNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SlicedNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.ArcLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ShortCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.Torus

/-!
# Numbers of products with a torus whose second circle is long

The product of a surface and a torus consists of two halves with long necks between them, which go
round the second circle of the torus.  Perturbations on the halves give perturbations on the
product.  If they are small, then the numbers of these are the numbers without perturbation for
metrics in which the second circle has a bounded length.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_isStretching_hasNumbers`: the theorem.
-/

open scoped Manifold ContDiff Topology Real Quaternion NNReal Matrix MatrixOrder
open Set Manifold MeasureTheory Filter Function Module
open Manifold (FlatTorus)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T T' : MetricFrame I M n}

/-- The same matrices in the same frames. -/
private theorem exists_toFun_eq (h : T.frame = T'.frame) (G' : T'.Stretch)
    (hG' : ∀ x, (G'.toFun x).PosDef) : ∃ G : T.Stretch, ∀ x, G.toFun x = G'.toFun x := by
  have h1 (x : M) : T.derivMatrix T' id x = 1 := T'.eq_of_sum_smul_frame_eq (x := x) fun i => by
    refine (MetricFrame.mfderiv_frame_eq_sum T T' id x i).symm.trans ?_
    rw [mfderiv_id, h]
    simp [Matrix.one_apply, ite_smul]
  refine ⟨G'.comap (T' := T) contMDiff_id fun x => by simp [h1], fun x => ?_⟩
  have h2 : (G'.toFun x)ᵀ = G'.toFun x := by simpa using (hG' x).isHermitian.eq
  show CFC.sqrt ((G'.comapMatrix T id x)ᵀ * G'.comapMatrix T id x) = G'.toFun x
  rw [MetricFrame.Stretch.comapMatrix, h1, inv_one, mul_one]
  exact CFC.sqrt_unique (congrArg (· * id (G'.toFun x)) h2.symm) (hG' x).posSemidef.nonneg

omit [FiniteDimensional ℝ E] in
/-- Equal frames. -/
private theorem isIsometry_stretch (h : T.frame = T'.frame) {G : T.Stretch} {G' : T'.Stretch}
    (hG : ∀ x, G.toFun x = G'.toFun x) : (T.stretch G).IsIsometry (T'.stretch G') (.refl M) := by
  refine ⟨contMDiffOn_id, contMDiffOn_id, fun x _ => ⟨1, one_mem _, fun i => ?_⟩⟩
  show mfderiv I I id x (∑ l, G.toFun x i l • T.frame l x) = _
  rw [mfderiv_id, hG, h]
  simp [Matrix.one_apply, ite_smul]
  rfl

/-- Stretched orthonormal frames. -/
private theorem posDef_diagonal {g : ℝ} (hg : 0 < g) :
    (Matrix.diagonal ![1, 1, 1, g]).PosDef :=
  Matrix.PosDef.diagonal fun i => by fin_cases i <;> simp [hg]

end Frames

section Start

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T T₀ : MetricFrame I M 4}
  {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hV : ∀ x p q, V x (p * q) = V x p * V x q)
  (hc : F₀.IsCovered F.toMetricBundle (.refl M) V)
include hV hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Isomorphic bundles over one manifold. -/
private theorem isEquivalence_refl (h : T₀.IsPositive T (.refl M)) :
    F₀.IsEquivalence F (.refl M) V univ := .of_compactSpace rfl rfl h hV hc

/-- The numbers for isometric metrics. -/
private theorem hasNumbers_stretch {G : T.Stretch} {G₀ : T₀.Stretch}
    (h : (T₀.stretch G₀).IsIsometry (T.stretch G) (.refl M))
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T₀ β)
    {p q : ℝ} (hn : (F₀.stretch G₀).HasNumbers (T₀.carryBivector (T₀.stretch G₀) β) p q) :
    (F.stretch G).HasNumbers (T₀.carryBivector (T.stretch G) β) p q := by
  have h1 : (F.stretch G).IsEquivalence (F₀.stretch G₀) (.refl M) (fun x => (V x).symm) univ := by
    refine .of_compactSpace rfl rfl h.symm.isPositive (fun x p q => ?_) ?_
    · exact (V x).injective (by simp [hV])
    · exact MetricBundle.IsCovered.symm (F := F₀.toMetricBundle) hc contMDiffOn_id
  have h2 := (T₀.isPositive_stretch G₀).symm
  have h3 : T₀.IsPositive (T.stretch G) (.refl M) := by simpa using h2.trans h.isPositive
  refine QuaternionBundle.HasNumbers.of_isEquivalence h1 h.symm (hβ.carryBivector h2)
    (hβ.carryBivector h3) (fun x k l => ?_) hn
  rw [← MetricFrame.carryBivector_carryBivector (T' := T.stretch G) (T'' := T₀.stretch G₀)]
  exact h.symm.carryBivector_apply x k l

end Start

section Volumes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [MeasurableSpace B] [BorelSpace B] [CompactSpace B] {T₂ : MetricFrame I B 2}

/-- The volume of the product with a torus whose second circle is long. -/
private theorem volume_stretch_diagonal {G : (T₂.prod squareTorus).Stretch} {g : ℝ}
    (hG : ∀ x, G.toFun x = Matrix.diagonal ![1, 1, 1, g]) (hg : 0 < g) :
    ((T₂.prod squareTorus).stretch G).volume.real univ = g⁻¹ * (π * T₂.volume.real univ) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H B
  have h1 (x) : (G.toFun x).det = g := by
    rw [hG, Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  rw [G.volume_stretch]
  simp only [h1]
  rw [withDensity_const, measureReal_ennreal_smul_apply, MetricFrame.volume_prod, ← univ_prod_univ,
    measureReal_prod_prod, volume_squareTorus, ENNReal.toReal_ofReal (inv_pos.2 hg).le, mul_comm π]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] {T₀ : MetricFrame J N 3}

/-- The volume of the product with a circle. -/
private theorem volume_slice {Φ : B × FlatTorus 1 ≃ₜ N}
    (hΦ : (T₂.prod squareCircle).IsIsometry T₀ Φ.toOpenPartialHomeomorph) :
    T₀.volume.real univ = √π * T₂.volume.real univ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H B
  have h1 := hΦ.setIntegral_image (s := univ) (subset_univ _) fun _ => (1 : ℝ)
  have h2 : Φ.toOpenPartialHomeomorph '' univ = univ := image_univ_of_surjective Φ.surjective
  rw [h2, setIntegral_const, setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h1
  rw [h1, MetricFrame.volume_prod, ← univ_prod_univ, measureReal_prod_prod, volume_squareCircle,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity),
    probReal_univ (μ := FlatTorus.haar 1), mul_one, mul_comm]

variable [J.Boundaryless] [CompactSpace N] {M : Type*} {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M] [ChartedSpace H₁ M]
  [IsManifold I₁ ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I₁ M 4}

/-- The volume of a piece of a neck. -/
private theorem volume_piece {j : OpenPartialHomeomorph (ℝ × N) M}
    (hj : T₀.cylinder.IsIdentification T j) {s t : ℝ} (hst : s ≤ t)
    (hs : Ioo s t ×ˢ univ ⊆ j.source) :
    T.volume.real (j '' (Ioo s t ×ˢ univ)) = (t - s) * T₀.volume.real univ := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' N
  have h1 := hj.setIntegral_image hs fun _ => (1 : ℝ)
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h1
  rw [h1, MetricFrame.volume_cylinder, measureReal_prod_prod, Real.volume_real_Ioo_of_le hst]

end Volumes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [MeasurableSpace B] [BorelSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {T₂ : MetricFrame I B 2} {α : ℝ × ℝ → B} {b : ℝ} {c : ℝ≥0}
  {T₀ : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4} {F₀ : QuaternionBundle T₀}

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s s₀ : L → ℝ} {s' s₀' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {T : ι → MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {a : ℝ}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {η : Type} [Fintype η] {κ κ' : Type*} [IsEmpty κ] [IsEmpty κ']
  {K : η → SliceDatum J} [∀ k, ConnectedSpace (K k).Slice] {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {P' : Perturbation F'} {P'' : Perturbation F''}

/-- **The numbers of the product with a torus whose second circle is long.**  It consists of two
halves with long necks between them, and the perturbations `P'` and `P''` on the halves are small.
The numbers are those for the metrics without perturbation whose second circle has a length between
`√π` and `L₀`. -/
theorem LongNeck.exists_isStretching_hasNumbers
    -- the halves and the long necks, as in `LongNeck.exists_isStretching`
    {X : ∀ i, LongNeck T' s₀ T'' s₀' (T i) (r i + a)}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
    {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hW : ∀ i, (X i).HasOuterEnds W' W'' (W i)) (hr : Tendsto r l atTop) (hr' : ∀ i, 2 ≤ r i)
    (ha : 0 < a) (hs : IsEndTime (fun k => ((W'.late ha.le).toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => ((W''.late ha.le).toEnd (.inl k)).toEnd) s')
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W'.late ha.le).time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W''.late ha.le).time y)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
    -- the equations on the halves
    (h' : (P'.family Unit).IsCylindricalAfter W' a)
    (h'' : (P''.family Unit).IsCylindricalAfter W'' a) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hsl' : (P'.family Unit).IsSlicedAfter W' 0 R₁)
    (hsl'' : (P''.family Unit).IsSlicedAfter W'' 0 R₁) (hsm' : P'.IsSmoothTerm)
    (hsm'' : P''.IsSmoothTerm) (hP' : (W'.late ha.le).IsRegularUpTo P' 4)
    (hP'' : (W''.late ha.le).IsRegularUpTo P'' 4)
    -- the metrics and the bundles of the closed manifolds
    (hT₀ : T₀.frame = (T₂.prod squareTorus).frame) {G : ι → (T₂.prod squareTorus).Stretch}
    (hG : ∀ i x, (G i).toFun x = Matrix.diagonal ![1, 1, 1, √π / (4 * (r i + a) + 16)])
    (hT : ∀ i, ((T₂.prod squareTorus).stretch (G i)).IsIsometry (T i) (.refl _))
    (hF : ∀ i, ∃ V : B × FlatTorus 2 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, V x (p * q) = V x p * V x q) ∧
      F₀.IsCovered (F i).toMetricBundle (.refl _) V)
    (hα : T₂.IsBand α b c) (hF₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      F₀.IsOddTorus fun z => (α (s, z.1), FlatTorus.proj !₂[z.2, t])) (hq : F₀.charge 0 = 1 / 2)
    (hd : (0 : Perturbation F₀).problem.HasDimension ((), 0) 4)
    -- one of the necks
    {k : η} {Φ : B × FlatTorus 1 ≃ₜ (K k).Slice}
    (hΦ : (T₂.prod squareCircle).IsIsometry (K k).frame Φ.toOpenPartialHomeomorph)
    {t₀ : AddCircle (1 : ℝ)} (hk : ∀ i τ p, 0 < τ → (X i).left ((W'.endAt (.inl k)).map (τ, Φ p)) =
      aroundTorus t₀ ((4 * (r i + a) + 16)⁻¹ * (τ + 1), p))
    {𝓣 : Set (SliceTerm (K k).bundle)} (h𝓣 : SliceTerm.Detects 𝓣) (h𝓣' : ∀ S ∈ 𝓣, S.IsSmoothTerm)
    -- the sizes
    {β σ : ℝ} (hβ' : ∀ A, F'.IsConnection A → ∀ x, ‖P'.toFun A x‖ ≤ β)
    (hβ'' : ∀ A, F''.IsConnection A → ∀ x, ‖P''.toFun A x‖ ≤ β)
    (hσ : ∀ k X Y, (K k).bundle.IsConnection X → (K k).bundle.IsConnection Y →
      |(K k).term.function X - (K k).term.function Y| ≤ σ)
    (hβσ : β ^ 2 / 2 * (T'.volume.real {x | (W'.late ha.le).time x ≤ 3} +
      T''.volume.real {x | (W''.late ha.le).time x ≤ 3}) + 2 * (Fintype.card η * σ) < π ^ 2)
    (hβ : b ^ 2 * (c * (β ^ 2 * (π * T₂.volume.real univ))) < 1)
    -- the numbers without perturbation
    {L₀ : ℝ} (hL₀ : √π < L₀) (hL₀' : √π * (b ^ 2 * (c * (2 * π ^ 2))) < L₀)
    {β₀ : B × FlatTorus 2 → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hβ₀ : IsClosedBivector T₀ β₀) {p q : ℝ} (h : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → (∀ t, 0 < w t) →
      Periodic w 1 → 1 ≤ ∫ t in 0..1, w t → √π * ∫ t in 0..1, w t ≤ L₀ → ∀ G : T₀.Stretch,
        (∀ x y, G.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (w (y 1))⁻¹]) →
          (F₀.stretch G).HasNumbers (T₀.carryBivector (T₀.stretch G) β₀) p q) :
    ∃ P : ∀ i, Perturbation (F i), IsStretching l
        (fun i => (X i).later (two_pos.trans_le (hr' i)) ha.le
          ((hX i).isEndTime_left.isLaterTime ha hs) ((hX i).isEndTime_right.isLaterTime ha hs')
            hs.toIsNeckTime hs'.toIsNeckTime)
        (W'.late ha.le) (W''.late ha.le) (fun i => (W i).late ha.le) (P'.family Unit)
        (P''.family Unit) (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ())
        (fun _ _ _ => ((), ())) ∧
      (∀ i, ((P i).family Unit).IsCylindrical ((W i).late ha.le)) ∧ (∀ i, (P i).IsSmoothTerm) ∧
      (∀ i A, (F i).IsConnection A → (P i).problem.HasDimension ((), A) 4) ∧
      ∀ᶠ i in l, ((P i).family Unit).IsProperAt () ∧
        (P i).HasNumbers (T₀.carryBivector (T i) β₀) p q := by
  have hE : finrank ℝ (E × EuclideanSpace ℝ (Fin 2)) = 4 := T₀.finrank_eq
  obtain ⟨P, hst, hcyl, -⟩ := exists_isStretching hX hW hr hr' ha hs hs' h' h''
  have hPs (i) : (P i).IsSmoothTerm :=
    (hst.joinsEnds i).isSmoothTerm (hst.isGluedProblem i) hsm' hsm''
  have hsπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hr₀ (i) : 0 < 4 * (r i + a) + 16 := by linarith [hr' i]
  have hg0 (i) : 0 < √π / (4 * (r i + a) + 16) := div_pos hsπ (hr₀ i)
  have hpos (i) : T₀.IsPositive (T i) (.refl _) := by
    obtain ⟨G', hG'⟩ := exists_toFun_eq hT₀ (G i) fun x => hG i x ▸ posDef_diagonal (hg0 i)
    simpa using (T₀.isPositive_stretch G').symm.trans
      ((isIsometry_stretch hT₀ hG').isPositive.trans (hT i).isPositive)
  choose V hV hVc using hF
  have hF' (i) := isEquivalence_refl (hV i) (hVc i) (hpos i)
  have hdim (i A) (hA : (F i).IsConnection A) : (P i).problem.HasDimension ((), A) 4 :=
    ((hF' i).hasDimension_iff hA F₀.isConnection_zero).1 hd
  refine ⟨P, hst, hcyl, hPs, hdim, ?_⟩
  set X₀ := b ^ 2 * (c * (2 * π ^ 2)) with hX₀
  set κ₀ := b ^ 2 * (c * (β ^ 2 * (π * T₂.volume.real univ))) with hκ₀
  have hX₀' : 0 ≤ X₀ := by positivity
  obtain ⟨m, hm, hm'⟩ := exists_between (max_lt ((one_lt_div hsπ).2 hL₀)
    ((lt_div_iff₀' hsπ).2 hL₀'))
  obtain ⟨hm1, hmX⟩ := max_lt_iff.1 hm
  have h1 := hst.eventually_hasNecks (z := ((), ())) (P := P) (fun i => ((P i).family_term _).symm)
    le_rfl (fun k => (P'.family_term ()).symm ▸
      ((h'.late ha.le).mono (by norm_num : (0 : ℝ) ≤ 3)).isSliceTermAfter (.inl k))
    (fun A hA x => (P'.family_term ()).symm ▸ hβ' A hA x)
    fun A hA x => (P''.family_term ()).symm ▸ hβ'' A hA x
  have h2 := hst.eventually_isRegularUpTo hL hR hE hE₁ hE₂ hE' hP' hP'' (by norm_num) (by norm_num)
    hcyl
  filter_upwards [h1, h2, hr.eventually_gt_atTop (√π * m + X₀ / (1 - κ₀))] with i hi hi' hir
  set g := √π / (4 * (r i + a) + 16) with hg
  have hg0 : 0 < g := hg0 i
  have hX₁ : 0 ≤ X₀ / (1 - κ₀) := div_nonneg hX₀' (sub_pos.2 hβ).le
  have hm0 : 0 < √π * m := by positivity
  have hv1 : m < g⁻¹ := by
    rw [hg, inv_div, lt_div_iff₀' hsπ]
    linarith
  have hv2 : X₀ < g⁻¹ * (1 - κ₀) := by
    rw [← div_lt_iff₀ (sub_pos.2 hβ), hg, inv_div, lt_div_iff₀' hsπ]
    have h3 : √π ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_le_four]⟩
    nlinarith
  have hvol : (T i).volume.real univ = g⁻¹ * (π * T₂.volume.real univ) := by
    rw [← (hT i).volume_eq, volume_stretch_diagonal (hG i) hg0]
  have hq' : ∫ x, (F i).chargeDensity 0 x ∂(T i).volume = π ^ 2 := by
    have h3 := ((hF' i).charge_eq F₀.isConnection_zero (F i).isConnection_zero).symm.trans hq
    rw [QuaternionBundle.charge, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h3
    linarith
  obtain ⟨C, hC, hCs, hCP, hCn⟩ := (hX i).exists_isSlicedAlong (hW i) (two_pos.trans_le (hr' i)) ha
    hs hs' rfl (hst.isGluedProblem i) hR₁ hsl' hsl'' k
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
  set u := (4 * (r i + a) + 16)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 (hr₀ i)
  have hgu : g = √π * u := div_eq_mul_inv _ _
  have hd2 : 2 * (m * g / 2) * g⁻¹ = m := by field_simp
  obtain ⟨w, hw, hw0, hw1, hwv, hwm, hwm'⟩ := exists_periodic_eqOn_arc (v := g⁻¹)
    (m := y₀ - u * (a + 5 + √π * m / 2)) (d := m * g / 2) (ε := L₀ / √π - m) (inv_pos.2 hg0)
    (by positivity) (by rwa [mul_div_cancel₀ _ two_ne_zero, ← lt_div_iff₀ hg0, one_div])
    (sub_pos.2 hm')
  rw [hd2] at hwm hwm'
  refine hi.1.hasNumbers (fun _ => hσ _) hi.2.1 ?_ (hPs i) hα (F := F i)
    (fun s hs t => (hF₀ s hs t).of_isCovered (j := .refl _) (fun _ => trivial) contMDiffOn_id (hV i)
      (hVc i)) (v := fun _ => g⁻¹) contDiff_const (fun _ => inv_pos.2 hg0) (fun _ => rfl) hw hw0
    hw1 (G₁ := G i) (fun x y => by rw [hG, inv_inv]) (hT i) ?_ ?_ hC hCs hCP
    (Ioo_subset_Ioo (by linarith) (by linarith)) (hCn 3) (s := 4) (t := 4 + √π * m) (by norm_num)
    (by linarith) (by linarith [hr' i]) hΦ (θ := fun τ => y₀ - u * (τ + a + 1)) ?_ ?_ ?_ h𝓣 h𝓣'
    (hβ₀.carryBivector (hpos i)) ?_ (hdim i 0 (F i).isConnection_zero) ?_
  · rw [hq', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_left hi.2.2 (by positivity : 0 ≤ β ^ 2 / 2)
    linarith
  · rw [hvol, hq', intervalIntegral.integral_const, sub_zero, one_smul]
    linear_combination hv2
  · rw [hq']
    exact hmX.trans_le hwm
  · intro τ hτ p
    have h3 : (τ, Φ p) ∈ (((X i).later (two_pos.trans_le (hr' i)) ha.le
        ((hX i).isEndTime_left.isLaterTime ha hs) ((hX i).isEndTime_right.isLaterTime ha hs')
          hs.toIsNeckTime hs'.toIsNeckTime).neck (W'.late ha.le) 3 k).source := by
      rw [hi.1.source_eq k]
      exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2, hr' i]⟩, trivial⟩
    refine (hCn 3 h3).symm.trans ((hk i (τ + 1 * a) p (by linarith [hτ.1])).trans ?_)
    rw [one_mul, AddCircle.coe_sub]
    rfl
  · intro τ hτ
    have h3 := mul_le_mul_of_nonneg_left hτ.1.le hu0.le
    have h4 := mul_le_mul_of_nonneg_left hτ.2.le hu0.le
    refine (hwv _ ?_).symm
    rw [hgu]
    exact ⟨by linear_combination h4, by linear_combination h3⟩
  · rw [volume_piece hC.toIsIdentification (by linarith) (hCs ▸ prod_mono_left
      (Ioo_subset_Ioo (by linarith) (by linarith [hr' i]))), volume_slice hΦ]
    have h3 := Real.mul_self_sqrt Real.pi_pos.le
    have h4 : κ₀ * m < 1 * m := by gcongr
    have h5 : 3 * m < π * m := by gcongr; exact Real.pi_gt_three
    linear_combination h4 + 2 * hmX + h5 + (b ^ 2 * c * β ^ 2 * T₂.volume.real univ - 1) * m * h3
  · intro G₁ G₀ hG₀ hi₀
    obtain ⟨G', hG'⟩ := exists_toFun_eq hT₀ G₀ fun z => by
      obtain ⟨y, hy⟩ := FlatTorus.proj_surjective z.2
      rw [← Prod.mk.eta (p := z), ← hy, hG₀]
      exact posDef_diagonal (inv_pos.2 (hw0 _))
    rw [MetricFrame.carryBivector_carryBivector]
    refine hasNumbers_stretch (hV i) (hVc i)
      (by simpa using (isIsometry_stretch hT₀ hG').trans hi₀) hβ₀ (h w hw hw0 hw1 (hm1.le.trans hwm)
        ((le_div_iff₀' hsπ).1 (by linarith)) G' fun x y => by rw [hG', hG₀])
  · intro A hA
    obtain ⟨D, hD, hDF, hDi⟩ := hdim i A hA.isConnection
    exact ⟨D, hD, hDF, hDi, hi'.isRegularTo isEmptyElim ((), A)
      ⟨Perturbation.isSolution_problem_iff.2 hA, A, 0, hA.isConnection, .of_isNear (.refl _ A),
        isEmptyElim⟩ D hD hDF hDi.le⟩

end FurtherProofs.InstantonKnot
