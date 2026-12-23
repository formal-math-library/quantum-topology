/-
Products of sections of class `L²_2` of metric bundles in dimension four.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding

/-!
# Products of sections of class `L²_2`

In dimension four sections of class `L²_1` lie in `L⁴`.  So the product of two sections of class
`L²_2` under a parallel pairing is of class `L²_1`.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.secondProduct`: the product.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsSobolevPiece)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} {C : ℝ≥0}

/-- A continuous bilinear map with values in a subspace. -/
def codRestrict₂ {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X →L[ℝ] Y →L[ℝ] Z) (S : Submodule ℝ Z) (h : ∀ x y, f x y ∈ S) : X →L[ℝ] Y →L[ℝ] S :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun x y => ⟨f x y, h x y⟩)
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp)) fun _ _ _ => Subtype.ext (by simp)) ‖f‖ f.le_opNorm₂

private instance holderTriple : ENNReal.HolderTriple 4 4 2 := SeibergWitten.holderTriple_four

/-- The product of two functions in `L⁴`. -/
private def lpProduct (T : MetricFrame I M n) (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') :
    Lp V 4 T.volume →L[ℝ] Lp V' 4 T.volume →L[ℝ] Lp V'' 2 T.volume :=
  B.toContinuousBilinearMap.holderL T.volume 4 4 2

omit [FiniteDimensional ℝ V''] in
private theorem lpProduct_ae_eq (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') {f : Lp V 4 T.volume}
    {g : Lp V' 4 T.volume} {u : M → V} {w : M → V'} (hf : f =ᵐ[T.volume] u)
    (hg : g =ᵐ[T.volume] w) : lpProduct T B f g =ᵐ[T.volume] fun x => B (u x) (w x) := by
  filter_upwards [B.toContinuousBilinearMap.coeFn_holder (r := 2) f g, hf, hg] with x h1 h2 h3
  rw [← h2, ← h3]
  exact h1

omit [FiniteDimensional ℝ V''] in
private theorem norm_lpProduct_le {b : ℝ≥0} (hb : ∀ p q, ‖B p q‖ ≤ b * ‖p‖ * ‖q‖)
    (f : Lp V 4 T.volume) (g : Lp V' 4 T.volume) : ‖lpProduct T B f g‖ ≤ b * ‖f‖ * ‖g‖ := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 4) (q := 4) (r := 2)
    (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g) (fun p q => B p q) b
    (ae_of_all _ fun x => hb _ _)
  rw [← eLpNorm_congr_ae (lpProduct_ae_eq B (ae_eq_refl f) (ae_eq_refl g)), ← Lp.enorm_def,
    ← Lp.enorm_def, ← Lp.enorm_def, enorm_eq_nnnorm, enorm_eq_nnnorm, enorm_eq_nnnorm] at h
  exact_mod_cast h

variable (F F') in
/-- The product of two sections with its covariant derivative. -/
private def productJet (hS : IsSobolevPiece I T.frame univ C) (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') :
    F.secondJets →L[ℝ] F'.secondJets →L[ℝ] JetSpace T V'' :=
  let a := (F.isEmbedded hS).value ∘L F.toJet
  let b := (F'.isEmbedded hS).value ∘L F'.toJet
  ContinuousLinearMap.compL ℝ _ _ _
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      ((lpProduct T B).bilinearComp a b).prod
        ((lpProduct T (mapForm n ∘ₗ B)).bilinearComp a
            ((F'.forms.isEmbedded hS).value ∘L F'.gradientJet) +
          (lpProduct T (mapForm n ∘ₗ B.flip).flip).bilinearComp
            ((F.forms.isEmbedded hS).value ∘L F.gradientJet) b)

variable (hS : IsSobolevPiece I T.frame univ C)

omit [FiniteDimensional ℝ V''] in
private theorem productJet_fst (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (J : F.secondJets) (K : F'.secondJets) :
    (productJet F F' hS B J K).fst = lpProduct T B ((F.isEmbedded hS).value (F.toJet J))
      ((F'.isEmbedded hS).value (F'.toJet K)) := rfl

omit [FiniteDimensional ℝ V''] in
private theorem productJet_snd (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (J : F.secondJets) (K : F'.secondJets) :
    (productJet F F' hS B J K).snd =
      lpProduct T (mapForm n ∘ₗ B) ((F.isEmbedded hS).value (F.toJet J))
        ((F'.forms.isEmbedded hS).value (F'.gradientJet K)) +
      lpProduct T (mapForm n ∘ₗ B.flip).flip ((F.forms.isEmbedded hS).value (F.gradientJet J))
        ((F'.isEmbedded hS).value (F'.toJet K)) := rfl

/-- The value of a section of class `L²_1` in `L⁴`. -/
private theorem coeFn_value_of_isJet {J : F.jets} {u : M → V} (hJ : F.IsJet J.1 u) :
    (F.isEmbedded hS).value J =ᵐ[T.volume] u :=
  ((F.isEmbedded hS).coeFn_value J).trans hJ.fst_ae_eq

private theorem isJet_productJet (hB : IsParallelPairing F F' F'' B) {J : F.secondJets} {u : M → V}
    (hJ : F.IsSecondJet J.1 u) {K : F'.secondJets} {w : M → V'} (hK : F'.IsSecondJet K.1 w) :
    F''.IsJet (productJet F F' hS B J K) fun x => B (u x) (w x) := by
  have h1 := coeFn_value_of_isJet hS (J := F.toJet J) hJ.fst
  have h2 := coeFn_value_of_isJet hS (J := F'.toJet K) hK.fst
  refine ⟨hB.isSmooth hJ.fst.isSmooth hK.fst.isSmooth, lpProduct_ae_eq B h1 h2, ?_⟩
  have h3 := lpProduct_ae_eq (mapForm n ∘ₗ B) h1
    (coeFn_value_of_isJet hS (J := F'.gradientJet K) hK.snd)
  have h4 := lpProduct_ae_eq (mapForm n ∘ₗ B.flip).flip
    (coeFn_value_of_isJet hS (J := F.gradientJet J) hJ.snd) h2
  refine ((Lp.coeFn_add _ _).trans (h3.add h4)).trans (ae_of_all _ fun x => ?_)
  exact (hB.gradient (hJ.fst.isSmooth.isDiffAt x) (hK.fst.isSmooth.isDiffAt x)).symm

private theorem productJet_mem_jets (hB : IsParallelPairing F F' F'' B) (J : F.secondJets)
    (K : F'.secondJets) : productJet F F' hS B J K ∈ F''.jets := by
  have hc : IsClosed (F''.jets : Set (JetSpace T V'')) := isClosed_closure
  refine secondJets_induction (P := fun J => productJet F F' hS B J K ∈ F''.jets)
    (hc.preimage ((productJet F F' hS B).flip K).continuous) (fun J u hu hJ => ?_) J
  refine secondJets_induction (P := fun K => productJet F F' hS B J K ∈ F''.jets)
    (hc.preimage (productJet F F' hS B J).continuous) (fun K w _ hK => ?_) K
  exact mem_jets (hu.mono fun x hx h => hx (by rw [h, map_zero, LinearMap.zero_apply]))
    (isJet_productJet hS hB hJ hK)

/-- **The product of two sections of class `L²_2`** is of class `L²_1`. -/
def secondProduct (hB : IsParallelPairing F F' F'' B) :
    F.secondJets →L[ℝ] F'.secondJets →L[ℝ] F''.jets :=
  codRestrict₂ (productJet F F' hS B) F''.jets (productJet_mem_jets hS hB)

theorem coeFn_jetValue_secondProduct (hB : IsParallelPairing F F' F'' B) (J : F.secondJets)
    (K : F'.secondJets) : F''.jetValue (secondProduct hS hB J K) =ᵐ[T.volume]
      fun x => B (F.jetValue (F.toJet J) x) (F'.jetValue (F'.toJet K) x) :=
  lpProduct_ae_eq B ((F.isEmbedded hS).coeFn_value _) ((F'.isEmbedded hS).coeFn_value _)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- A bound of a linear map is one for its action on one-forms. -/
theorem norm_mapForm_le_mul {L : V →ₗ[ℝ] V'} {c : ℝ} (hc : 0 ≤ c) (hL : ∀ p, ‖L p‖ ≤ c * ‖p‖)
    (a : PiLp 2 fun _ : Fin n => V) : ‖mapForm n L a‖ ≤ c * ‖a‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (hL _) 2).trans_eq
    (mul_pow _ _ _)

private theorem norm_value_toJet_le (J : F.secondJets) :
    ‖(F.isEmbedded hS).value (F.toJet J)‖ ≤ (C + 1) * ‖J‖ := by
  refine ((F.isEmbedded hS).value.le_of_opNorm_le (F.isEmbedded hS).norm_value_le _).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ J.1) (by positivity)

private theorem norm_value_gradientJet_le (J : F.secondJets) :
    ‖(F.forms.isEmbedded hS).value (F.gradientJet J)‖ ≤ (C + 1) * ‖J‖ := by
  refine ((F.forms.isEmbedded hS).value.le_of_opNorm_le (F.forms.isEmbedded hS).norm_value_le
    _).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ J.1) (by positivity)

/-- **The norm of the product**, with a constant that only depends on the pairing and the constant
of Sobolev. -/
theorem norm_secondProduct_le (hB : IsParallelPairing F F' F'' B) {b : ℝ≥0}
    (hb : ∀ p q, ‖B p q‖ ≤ b * ‖p‖ * ‖q‖) (J : F.secondJets) (K : F'.secondJets) :
    ‖secondProduct hS hB J K‖ ≤ 3 * b * (C + 1) ^ 2 * (‖J‖ * ‖K‖) := by
  have h1 := norm_value_toJet_le hS J
  have h2 := norm_value_toJet_le hS K
  have h3 := norm_value_gradientJet_le hS J
  have h4 := norm_value_gradientJet_le hS K
  have h5 (p : V) (a : PiLp 2 fun _ : Fin n => V') :
      ‖(mapForm n ∘ₗ B) p a‖ ≤ b * ‖p‖ * ‖a‖ := norm_mapForm_le_mul (by positivity) (hb p) a
  have h6 (a : PiLp 2 fun _ : Fin n => V) (q : V') :
      ‖(mapForm n ∘ₗ B.flip).flip a q‖ ≤ b * ‖a‖ * ‖q‖ := by
    refine (norm_mapForm_le_mul (L := B.flip q) (c := b * ‖q‖) (by positivity)
      (fun p => ?_) a).trans_eq (by ring)
    exact (hb p q).trans_eq (by ring)
  have h7 {x y : ℝ} (hx : 0 ≤ x) (hxJ : x ≤ (C + 1) * ‖J‖) (hy : 0 ≤ y) (hyK : y ≤ (C + 1) * ‖K‖) :
      b * x * y ≤ b * (C + 1) ^ 2 * (‖J‖ * ‖K‖) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hxJ b.coe_nonneg) hyK hy
      (mul_nonneg b.coe_nonneg (hx.trans hxJ))).trans_eq ?_
    ring
  have h8 := (norm_lpProduct_le hb _ _).trans (h7 (norm_nonneg _) h1 (norm_nonneg _) h2)
  have h9 := (norm_lpProduct_le h5 _ _).trans (h7 (norm_nonneg _) h1 (norm_nonneg _) h4)
  have h10 := (norm_lpProduct_le h6 _ _).trans (h7 (norm_nonneg _) h3 (norm_nonneg _) h2)
  refine (norm_le_norm_fst_add_norm_snd (productJet F F' hS B J K)).trans ?_
  rw [productJet_fst, productJet_snd]
  refine (add_le_add h8 ((norm_add_le _ _).trans (add_le_add h9 h10))).trans_eq ?_
  ring

end FurtherProofs.InstantonKnot.MetricBundle
