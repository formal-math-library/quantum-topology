/-
Bands of closed curves along the handle of a closed sum.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.HandleShift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Sums
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Band
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.ProductTorus

/-!
# Bands of closed curves along a handle

A torus with a hole has a band of closed curves away from the hole along which the translations turn
once.  So in a closed sum with a handle there are odd tori over a band, whose size is the same for
all lengths of the neck.

## Main definition

* `FurtherProofs.InstantonKnot.ClosedSum.HasOddBand`: the bands.

## Main result

* `FurtherProofs.InstantonKnot.ClosedSum.IsProduct.hasOddBand`: they exist along a handle.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold Function Metric HeegaardFloer FurtherProofs.PropertyP
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-! ### The band -/

private theorem torusMap_ne {z w : ℂ} (hz : ‖z‖ < 1 / 3) (hw : |w.re - 1 / 2| < 1 / 8) :
    torusMap z ≠ torusMap w := fun h => by
  obtain ⟨m, n, rfl⟩ := torusMap_eq_iff.1 h
  obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  obtain ⟨h3, h4⟩ := abs_lt.1 hw
  have h5 : (z + ⟨m, n⟩ : ℂ).re = z.re + m := by simp
  rw [h5] at h3 h4
  have h6 : (0 : ℝ) < m := by linarith
  have h7 : (m : ℝ) < 1 := by linarith
  exact absurd (by exact_mod_cast h7 : m < 1) (not_lt.2 (by exact_mod_cast h6 : 0 < m))

/-- **A band of closed curves** along a torus with a hole.  It is away from the hole. -/
theorem exists_handleBand : ∃ α : ℝ × ℝ → holedSurface originCoordinates 0,
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ α ∧ (∀ s t, α (s, t + 1) = α (s, t)) ∧
      (∀ s t, handleShift (α (s, t)) = FlatTorus.proj !₂[0, staircase t]) ∧
        ∀ {r ε : ℝ} (S : HoledMetric originCoordinates 0 r ε), 0 < r → r ≤ 1 / 16 → ∀ p,
          α p ∉ S.map.target := by
  let u (p : ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm (1 / 2 + Real.arctan p.1 / 16, p.2)
  have hu (p : ℝ × ℝ) : |(u p).re - 1 / 2| < 1 / 8 := by
    have h1 : (u p).re - 1 / 2 = Real.arctan p.1 / 16 := add_sub_cancel_left _ _
    rw [h1, abs_lt]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan p.1, Real.arctan_lt_pi_div_two p.1,
      Real.pi_lt_four]
  have hu1 : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ u := fun p => by
    have h1 := (((Real.hasDerivAt_arctan p.1).div_const 16).const_add (1 / 2)).hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h2 : 1 / (1 + p.1 ^ 2) / 16 ≠ 0 := by positivity
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun q => ?_)
      (Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (h1.prodMk hasFDerivAt_snd)) ?_
    · exact (Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.add
        ((Real.contDiff_arctan.comp contDiff_fst).div_const 16)).prodMk contDiff_snd)).contDiffAt
    · have h3 : Bijective fun v : ℝ × ℝ => (v.1 * (1 / (1 + p.1 ^ 2) / 16), v.2) :=
        ⟨fun v w h => Prod.ext (mul_right_cancel₀ h2 (Prod.mk.inj h).1) (Prod.mk.inj h).2,
          fun v => ⟨(v.1 / (1 / (1 + p.1 ^ 2) / 16), v.2), Prod.ext (div_mul_cancel₀ _ h2) rfl⟩⟩
      exact Complex.equivRealProdCLM.symm.bijective.comp h3
  have h0 (p : ℝ × ℝ) : torusMap (u p) ∈ holedSurface originCoordinates 0 := by
    rintro ⟨w, hw, e⟩
    refine torusMap_ne (z := w / 4) ?_ (hu p) ((originCoord_symm w).symm.trans e)
    rw [norm_div, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hw]
  refine ⟨fun p => ⟨_, h0 p⟩, fun p => ?_, fun s t => Subtype.ext ?_, fun s t => ?_,
    fun S hr hr' p hp => ?_⟩
  · have h1 := (hu1 p).comp 𝓘(ℝ, ℂ) AngleTorus (isLocalDiffeomorph_torusMap (u p))
    exact .of_comp_left (Topology.IsInducing.subtypeVal.continuousAt_iff.2
      h1.contMDiffAt.continuousAt) (isLocalDiffeomorph_subtype_val (holedSurface _ _) _) h1
  · exact (torusMap_eq_iff.2 ⟨0, 1, Complex.ext (by simp [u]) (by simp [u])⟩).symm
  · refine (congrArg secondCircle (handleMap_torusMap _)).trans ((secondCircle_proj _).trans ?_)
    congr 1
    ext i
    fin_cases i <;> simp [u]
  · obtain ⟨z, hz, h1⟩ := S.exists_torusMap_eq hr hr' ((S.mem_source _).1 (S.map.map_target hp))
    exact torusMap_ne h1 (hu p) (hz.trans (congrArg Subtype.val (S.map.right_inv hp)))

/-! ### Isometries between the first factors -/

section Factors

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {A : Type*} [TopologicalSpace A] [ChartedSpace H₁ A]
  [IsManifold I₁ ∞ A]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {B : Type*} [TopologicalSpace B] [ChartedSpace H₂ B]
  [IsManifold I₂ ∞ B]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {K : Type*} [TopologicalSpace K] [ChartedSpace H₀ K]
  [IsManifold I₀ ∞ K] {m n : ℕ} {T₁ : MetricFrame I₁ A m} {T₂ : MetricFrame I₂ B m}
  {T₀ : MetricFrame I₀ K n} {U₁ : MetricFrame (I₁.prod I₀) (A × K) (m + n)}
  {U₂ : MetricFrame (I₂.prod I₀) (B × K) (m + n)} {i : OpenPartialHomeomorph A B}
  {j : OpenPartialHomeomorph (A × K) (B × K)}

/-- If a map times the identity is an identification, then so is the map. -/
theorem MetricFrame.IsIdentification.of_prod [Nonempty K] (hU₁ : U₁.frame = (T₁.prod T₀).frame)
    (hU₂ : U₂.frame = (T₂.prod T₀).frame) (hj : U₁.IsIdentification U₂ j)
    (hi : ContMDiffOn I₁ I₂ ∞ i i.source) (hi' : ContMDiffOn I₂ I₁ ∞ i.symm i.target)
    (h : ∀ p : A × K, p.1 ∈ i.source → p ∈ j.source ∧ j p = (i p.1, p.2)) :
    T₁.IsIdentification T₂ i := by
  refine ⟨hi, hi', fun k x hx => ?_⟩
  obtain ⟨q⟩ := ‹Nonempty K›
  obtain ⟨hp, h1⟩ := h (x, q) hx
  have h2 := hj.mfderiv_frame (Fin.castAdd n k) (x, q) hp
  have h3 : j =ᶠ[𝓝 (x, q)] Prod.map i id := by
    filter_upwards [(i.open_source.preimage continuous_fst).mem_nhds hx] with p hp
    exact (h p hp).2
  have h4 : mfderiv (I₁.prod I₀) (I₂.prod I₀) (Prod.map i id) (x, q) =
      (mfderiv I₁ I₂ i x).prodMap (mfderiv I₀ I₀ id q) :=
    mfderiv_prodMap ((hi.contMDiffAt (i.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
      mdifferentiableAt_id
  rw [hU₁, hU₂] at h2
  have h5 : ((mfderiv I₁ I₂ i x (T₁.frame k x) : E₂), (mfderiv I₀ I₀ id q (0 : E₀) : E₀)) =
      ((T₂.frame k (i x) : E₂), (0 : E₀)) := by
    refine Eq.trans ?_ (h2.trans ((productFrame_castAdd T₂.frame T₀.frame k _).trans ?_))
    · refine ((congrArg (fun L : E₁ × E₀ →L[ℝ] E₂ × E₀ =>
        L ((T₁.prod T₀).frame (Fin.castAdd n k) (x, q))) (h3.mfderiv_eq.trans h4)).trans ?_).symm
      exact congrArg _ (productFrame_castAdd T₁.frame T₀.frame k (x, q))
    · rw [h1]
  exact congrArg Prod.fst h5

end Factors

/-! ### Closed sums -/

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {hg : IsLineField (𝓡 2) g}
  {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [RiemannSurface Y] {m n : ℕ} {c : BoundaryCoordinates X m} {i : Fin m}
  {d : BoundaryCoordinates Y n} {j : Fin n} {r ε : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {B : Type}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [MeasurableSpace (B × FlatTorus 2)]
  [BorelSpace (B × FlatTorus 2)] [MeasurableSpace (holedSurface c i × FlatTorus 2)]
  [BorelSpace (holedSurface c i × FlatTorus 2)] [MeasurableSpace (holedSurface d j × FlatTorus 2)]
  [BorelSpace (holedSurface d j × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d j × FlatTorus 2) (lineSlice hg) (-1)}

/-- There are odd tori over a band of closed curves in the surface `B`.  The size of the band is the
same for all lengths of the neck. -/
def ClosedSum.HasOddBand (Z : ClosedSum (I.prod (𝓡 2)) (B × FlatTorus 2) L R) : Prop :=
  ∀ (_ : MeasurableSpace B) (_ : BorelSpace B), ∃ (α : ℝ × ℝ → B) (b : ℝ) (c : ℝ≥0), ∀ n,
    (∀ T : MetricFrame I B 2, (Z.frame n).frame = (T.prod squareTorus).frame → T.IsBand α b c) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, (Z.bundle n).IsOddTorus fun z =>
        (α (s, z.1), FlatTorus.proj !₂[z.2, t])

variable {Z : ClosedSum (I.prod (𝓡 2)) (B × FlatTorus 2) L R} {γ : ℝ × FlatTorus 1 → B}
  {Q : B → Matrix (Fin 2) (Fin 2) ℂ} {f : B → FlatTorus 2}

/-- **Odd tori over a band.**  The surface contains a torus with a hole. -/
theorem ClosedSum.IsProduct.hasOddBand (hZ : Z.IsProduct γ Q f) {x₀ : FlatTorus 2}
    (hx₀ : IsLineOf (𝓡 2) {x₀} g) (hr : 0 < r) (hr' : r ≤ 1 / 16)
    {S : HoledMetric originCoordinates 0 r ε} {a : holedSurface originCoordinates 0 → B}
    (ha : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ a) (ha' : Injective a)
    (hQ : ∀ x ∉ S.map.target, ∀ y ∉ S.map.target, Q (a x) = Q (a y))
    (hf : ∀ x, f (a x) = handleShift x)
    {T' : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface originCoordinates 0 × FlatTorus 2) 4}
    (hT' : T'.frame = (S.frame.prod squareTorus).frame)
    {j : ℕ → OpenPartialHomeomorph (holedSurface originCoordinates 0 × FlatTorus 2)
      (B × FlatTorus 2)} (hj : ∀ n, T'.IsIdentification (Z.frame n) (j n))
    {U : Set (ℝ × FlatTorus 1)} (hU : ∀ q ∈ U, -2 < ε * q.1)
    (hj' : ∀ n p, p.1 ∉ S.map '' U → p ∈ (j n).source ∧ j n p = (a p.1, p.2)) :
    Z.HasOddBand := by
  intro _ _
  obtain ⟨α, hα, hα1, hα2, hα3⟩ := exists_handleBand
  let _ : MeasurableSpace (holedSurface originCoordinates 0) := borel _
  have : BorelSpace (holedSurface originCoordinates 0) := ⟨rfl⟩
  have : Nonempty (holedSurface originCoordinates 0) := ⟨α 0⟩
  have : SigmaCompactSpace (holedSurface originCoordinates 0) := by
    have := ChartedSpace.secondCountable_of_sigmaCompact ℂ AngleTorus
    have := ChartedSpace.locallyCompactSpace ℂ (holedSurface originCoordinates 0)
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  have hα4 (p : ℝ × ℝ) : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) α p) :=
    ((hα p).mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨b, c, hb⟩ := S.frame.exists_isBand hα.contMDiff fun p _ => hα4 p
  refine ⟨a ∘ α, b, c, fun n => ⟨fun T hT => ?_, fun s _ t => ?_⟩⟩
  · obtain ⟨e, he, -, hea, hes, hes'⟩ := exists_openPartialHomeomorph_of_injOn hα.isOpen_range
      ha'.injOn fun x _ => ha x
    have h1 : S.frame.IsIdentification T e :=
      .of_prod (m := 2) (n := 2) hT' hT (hj n) hes hes' fun p hp => by
        obtain ⟨v, hv⟩ : p.1 ∈ range α := he ▸ hp
        rw [hea]
        refine hj' n p ?_
        rintro ⟨q, hq, h⟩
        exact hα3 S hr hr' v (hv ▸ h ▸ S.map.map_source ((S.mem_source q).2 (hU q hq)))
    rw [← hea]
    exact hb.comp h1.isIsometry fun p => he.ge (mem_range_self p)
  · refine (hZ.consistsOf n).isOfLine.isOddTorus_loop hZ.isLineField hx₀
      (b := fun t => a (α (s, t))) ?_ ?_ ?_ contDiff_staircase staircase_add_one ?_ t
    · exact ha.contMDiff.comp (hα.contMDiff.comp (contDiff_const.prodMk contDiff_id).contMDiff)
    · exact fun t => congrArg a (hα1 s t)
    · exact fun t => hQ _ (hα3 S hr hr' _) _ (hα3 S hr hr' _)
    · exact fun t => (hf _).trans (hα2 s t)

end FurtherProofs.InstantonKnot
