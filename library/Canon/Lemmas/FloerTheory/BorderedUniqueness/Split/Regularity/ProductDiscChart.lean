/-
Products of chart families along discs.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.PairCoefficients
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# Products of chart families along discs

A diffeomorphism of an open set of a product onto an open set carries two chart families along
discs to a chart family along the image of their product.  For structures that are the product
there its coefficients are the pairs of those of the two families.

## Main definitions

* `FloerTheory.BorderedUniqueness.productChart`: the product family.

## Main results

* `FloerTheory.BorderedUniqueness.exists_productDiscChart`: it is a chart family.
* `FloerTheory.BorderedUniqueness.productChart_coefficients`: its coefficients.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.TR
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {a b : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin a → ℂ) X] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace (Fin b → ℂ) Y] {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin (a + b) → ℂ) Z]

/-- The product of two families, carried by `F`. -/
def productChart (F : X × Y → Z) (ΦA : (ℝ × ℝ) × (Fin a → ℂ) → X)
    (ΦB : (ℝ × ℝ) × (Fin b → ℂ) → Y) (q : (ℝ × ℝ) × (Fin (a + b) → ℂ)) : Z :=
  F (ΦA (q.1, leftVec q.2), ΦB (q.1, rightVec q.2))

variable {F : OpenPartialHomeomorph (X × Y) Z} {O : Set (X × Y)} (hO : O ⊆ F.source)
  (hF : ContMDiffOn ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) ∞ F F.source)
  (hF' : ContMDiffOn 𝓘(ℝ, Fin (a + b) → ℂ) ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) ∞ F.symm
    F.target)
  {ΦA : (ℝ × ℝ) × (Fin a → ℂ) → X} {ΨA : (ℝ × ℝ) × X → Fin a → ℂ}
  {VA : Set ((ℝ × ℝ) × (Fin a → ℂ))} {WA : Set ((ℝ × ℝ) × X)} {RA : ℝ} {TαA TβA : Set X}
  {x x' : X} {ΦB : (ℝ × ℝ) × (Fin b → ℂ) → Y} {ΨB : (ℝ × ℝ) × Y → Fin b → ℂ}
  {VB : Set ((ℝ × ℝ) × (Fin b → ℂ))} {WB : Set ((ℝ × ℝ) × Y)} {RB : ℝ} {TαB TβB : Set Y}
  {y y' : Y} {ρ : ℝ}

include hO hF hF' in
/-- **The product chart family along a product of discs.** -/
theorem exists_productDiscChart [IsManifold 𝓘(ℝ, Fin (a + b) → ℂ) ∞ Z]
    (hA : IsDiscChart TαA TβA x x' ΦA ΨA VA WA ρ RA)
    (hB : IsDiscChart TαB TβB y y' ΦB ΨB VB WB ρ RB)
    (hmaps : ∀ q ∈ VA, ∀ q' ∈ VB, (ΦA q, ΦB q') ∈ O) {Tα Tβ : Set Z}
    (hα : ∀ q ∈ O, F q ∈ Tα ↔ q.1 ∈ TαA ∧ q.2 ∈ TαB)
    (hβ : ∀ q ∈ O, F q ∈ Tβ ↔ q.1 ∈ TβA ∧ q.2 ∈ TβB) :
    ∃ Ψ V W R, IsDiscChart Tα Tβ (F (x, y)) (F (x', y')) (productChart F ΦA ΦB) Ψ V W ρ R ∧
      ∀ q ∈ V, (q.1, leftVec q.2) ∈ VA ∧ (q.1, rightVec q.2) ∈ VB := by
  obtain ⟨hpA, hpB⟩ := contDiff_parts (d := a) (m := b)
  have hρ := hA.radius_pos
  set V : Set ((ℝ × ℝ) × (Fin (a + b) → ℂ)) :=
    {q | (q.1, leftVec q.2) ∈ VA ∧ (q.1, rightVec q.2) ∈ VB}
  have hVo : IsOpen V := (hA.isOpen_source.preimage hpA.continuous).inter
    (hB.isOpen_source.preimage hpB.continuous)
  have hsrc : ∀ q ∈ V, (ΦA (q.1, leftVec q.2), ΦB (q.1, rightVec q.2)) ∈ F.source :=
    fun q hq => hO (hmaps _ hq.1 _ hq.2)
  have hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin (a + b) → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) ∞
      (productChart F ΦA ΦB) V := fun q hq => by
    have h1 := (hA.contMDiffOn.contMDiffAt (hA.isOpen_source.mem_nhds hq.1)).comp q
      hpA.contMDiff.contMDiffAt
    have h2 := (hB.contMDiffOn.contMDiffAt (hB.isOpen_source.mem_nhds hq.2)).comp q
      hpB.contMDiff.contMDiffAt
    exact ((hF.contMDiffAt (F.open_source.mem_nhds (hsrc q hq))).comp q
      (h1.prodMk h2)).contMDiffWithinAt
  set W : Set ((ℝ × ℝ) × Z) :=
    {q | q.2 ∈ F.target ∧ (q.1, (F.symm q.2).1) ∈ WA ∧ (q.1, (F.symm q.2).2) ∈ WB}
  have hWo : IsOpen W := by
    have hc : ContinuousOn (fun q : (ℝ × ℝ) × Z => (q.1, F.symm q.2)) (Prod.snd ⁻¹' F.target) :=
      continuous_fst.continuousOn.prodMk
        (F.continuousOn_symm.comp continuous_snd.continuousOn fun q hq => hq)
    exact hc.isOpen_inter_preimage (F.open_target.preimage continuous_snd)
      ((hA.isOpen_target.preimage
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
        (hB.isOpen_target.preimage
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  set Ψ : (ℝ × ℝ) × Z → Fin (a + b) → ℂ := fun q =>
    Fin.append (ΨA (q.1, (F.symm q.2).1)) (ΨB (q.1, (F.symm q.2).2))
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (a + b) → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) ∞
      Ψ W := fun q hq => by
    have hfst : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (a + b) → ℂ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (Prod.fst : (ℝ × ℝ) × Z → ℝ × ℝ) q := contMDiffAt_fst
    have hs := (hF'.contMDiffAt (F.open_target.mem_nhds hq.1)).comp q
      (contMDiffAt_snd (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) (p := q))
    have h1 := (hA.contMDiffOn_inverse.contMDiffAt (hA.isOpen_target.mem_nhds hq.2.1)).comp q
      (hfst.prodMk (contMDiffAt_fst.comp q hs))
    have h2 := (hB.contMDiffOn_inverse.contMDiffAt (hB.isOpen_target.mem_nhds hq.2.2)).comp q
      (hfst.prodMk (contMDiffAt_snd.comp q hs))
    refine (contMDiffAt_pi_space.2 fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k
      ).contMDiffWithinAt
    · simpa only [Ψ, Fin.append_left, Function.comp_def] using contMDiffAt_pi_space.1 h1 i
    · simpa only [Ψ, Fin.append_right, Function.comp_def] using contMDiffAt_pi_space.1 h2 i
  have happ : ∀ w : Fin (a + b) → ℂ, Fin.append (leftVec w) (rightVec w) = w := fun w =>
    Fin.append_castAdd_natAdd
  have hleft : ∀ q ∈ V, (q.1, productChart F ΦA ΦB q) ∈ W ∧
      Ψ (q.1, productChart F ΦA ΦB q) = q.2 := fun q hq => by
    obtain ⟨l1, l2⟩ := hA.left_inv _ hq.1
    obtain ⟨r1, r2⟩ := hB.left_inv _ hq.2
    have e : F.symm (productChart F ΦA ΦB q) = _ := F.left_inv (hsrc q hq)
    exact ⟨⟨F.map_source (hsrc q hq), by rw [e]; exact ⟨l1, r1⟩⟩, by
      simp only [Ψ, e]
      rw [l2, r2]
      exact happ q.2⟩
  refine ⟨Ψ, V, W, max RA RB,
    { radius_pos := hρ
      time_nonneg := hA.time_nonneg.trans (le_max_left _ _)
      isOpen_source := hVo
      isOpen_target := hWo
      subset_source := fun q hq => ⟨hA.subset_source ⟨hq.1, (parts_mem_ball hρ hq.2).1⟩,
        hB.subset_source ⟨hq.1, (parts_mem_ball hρ hq.2).2⟩⟩
      contMDiffOn := hΦ
      isInvertible := fun q hq => ?_
      contMDiffOn_inverse := hΨ
      left_inv := hleft
      right_inv := fun q hq => ?_
      static_pos := fun q t hq h1 h2 => ?_
      static_neg := fun q t hq h1 h2 => ?_
      zero_pos := fun p hp h1 => ?_
      zero_neg := fun p hp h1 => ?_
      edge_zero := fun t w hw => ?_
      edge_one := fun t w hw => ?_ }, fun q hq => hq⟩
  · refine GLUA.isInvertible_fibreDeriv hWo hΨ
      ((hΦ.contMDiffAt (hVo.mem_nhds hq)).mdifferentiableAt (by simp)) (hleft q hq).1 ?_
    filter_upwards [(Continuous.prodMk_right q.1).continuousAt.preimage_mem_nhds
      (hVo.mem_nhds hq)] with w hw
    exact (hleft _ hw).2
  · obtain ⟨ht, h1, h2⟩ := hq
    obtain ⟨l1, l2⟩ := hA.right_inv _ h1
    obtain ⟨r1, r2⟩ := hB.right_inv _ h2
    have hl : leftVec (Ψ q) = ΨA (q.1, (F.symm q.2).1) := funext fun k => Fin.append_left _ _ k
    have hr : rightVec (Ψ q) = ΨB (q.1, (F.symm q.2).2) := funext fun k => Fin.append_right _ _ k
    refine ⟨⟨by rw [hl]; exact l1, by rw [hr]; exact r1⟩, ?_⟩
    simp only [productChart, hl, hr, l2, r2]
    exact F.right_inv ht
  · obtain ⟨l1, l2⟩ := hA.static_pos _ t hq.1 ((le_max_left _ _).trans_lt h1)
      ((le_max_left _ _).trans_lt h2)
    obtain ⟨r1, r2⟩ := hB.static_pos _ t hq.2 ((le_max_right _ _).trans_lt h1)
      ((le_max_right _ _).trans_lt h2)
    exact ⟨⟨l1, r1⟩, by simp only [productChart]; rw [l2, r2]⟩
  · obtain ⟨l1, l2⟩ := hA.static_neg _ t hq.1 (h1.trans_le (neg_le_neg (le_max_left _ _)))
      (h2.trans_le (neg_le_neg (le_max_left _ _)))
    obtain ⟨r1, r2⟩ := hB.static_neg _ t hq.2 (h1.trans_le (neg_le_neg (le_max_right _ _)))
      (h2.trans_le (neg_le_neg (le_max_right _ _)))
    exact ⟨⟨l1, r1⟩, by simp only [productChart]; rw [l2, r2]⟩
  · show F (ΦA (p, 0), ΦB (p, 0)) = _
    rw [hA.zero_pos p hp.1 ((le_max_left _ _).trans_lt h1),
      hB.zero_pos p hp.2 ((le_max_right _ _).trans_lt h1)]
  · show F (ΦA (p, 0), ΦB (p, 0)) = _
    rw [hA.zero_neg p hp.1 (h1.trans_le (neg_le_neg (le_max_left _ _))),
      hB.zero_neg p hp.2 (h1.trans_le (neg_le_neg (le_max_right _ _)))]
  · obtain ⟨hl, hr⟩ := parts_mem_ball hρ hw
    have hs : ((0, t) : ℝ × ℝ) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, trivial⟩
    rw [mem_realVectors_iff_parts, ← hA.edge_zero t _ hl, ← hB.edge_zero t _ hr]
    exact hβ (ΦA ((0, t), leftVec w), ΦB ((0, t), rightVec w))
      (hmaps ((0, t), leftVec w) (hA.subset_source (mk_mem_prod hs hl)) ((0, t), rightVec w)
        (hB.subset_source (mk_mem_prod hs hr)))
  · obtain ⟨hl, hr⟩ := parts_mem_ball hρ hw
    have hs : ((1, t) : ℝ × ℝ) ∈ strip := ⟨right_mem_Icc.2 zero_le_one, trivial⟩
    rw [mem_realVectors_iff_parts, ← hA.edge_one t _ hl, ← hB.edge_one t _ hr]
    exact hα (ΦA ((1, t), leftVec w), ΦB ((1, t), rightVec w))
      (hmaps ((1, t), leftVec w) (hA.subset_source (mk_mem_prod hs hl)) ((1, t), rightVec w)
        (hB.subset_source (mk_mem_prod hs hr)))

variable {q : ℝ × ℝ} {v : Fin (a + b) → ℂ}
  (hA : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin a → ℂ)) 𝓘(ℝ, Fin a → ℂ) ∞ ΦA (q, leftVec v))
  (hB : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin b → ℂ)) 𝓘(ℝ, Fin b → ℂ) ∞ ΦB (q, rightVec v))
  (hpair : (ΦA (q, leftVec v), ΦB (q, rightVec v)) ∈ F.source)

include hF hF' hA hB hpair in
/-- **The coefficients in a product of chart families** are pairs of those of the factors. -/
theorem productChart_coefficients (hAi : (GLUB.fibreDeriv ΦA (q, leftVec v)).IsInvertible)
    (hBi : (GLUB.fibreDeriv ΦB (q, rightVec v)).IsInvertible)
    (hPi : (GLUB.fibreDeriv (productChart F ΦA ΦB) (q, v)).IsInvertible)
    {J : EndomorphismPath 𝓘(ℝ, Fin (a + b) → ℂ) Z} {KA : EndomorphismPath 𝓘(ℝ, Fin a → ℂ) X}
    {K : (Fin b → ℂ) →L[ℝ] (Fin b → ℂ)}
    (hJ : ∀ (α : Fin a → ℂ) (τ : Fin b → ℂ),
      J q.1 (F (ΦA (q, leftVec v), ΦB (q, rightVec v)))
          (mfderiv ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) F
            (ΦA (q, leftVec v), ΦB (q, rightVec v)) ((α, τ) : (Fin a → ℂ) × (Fin b → ℂ))) =
        mfderiv ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) F
          (ΦA (q, leftVec v), ΦB (q, rightVec v))
          ((KA q.1 (ΦA (q, leftVec v)) α, K τ) : (Fin a → ℂ) × (Fin b → ℂ))) :
    (∀ w, leftVec (GLUB.chartA (productChart F ΦA ΦB) J (q, v) w) =
        GLUB.chartA ΦA KA (q, leftVec v) (leftVec w) ∧
      rightVec (GLUB.chartA (productChart F ΦA ΦB) J (q, v) w) =
        GLUB.chartA ΦB (fun _ _ => K) (q, rightVec v) (rightVec w)) ∧
    leftVec (GLUB.chartB (productChart F ΦA ΦB) J (q, v)) = GLUB.chartB ΦA KA (q, leftVec v) ∧
      rightVec (GLUB.chartB (productChart F ΦA ΦB) J (q, v)) =
        GLUB.chartB ΦB (fun _ _ => K) (q, rightVec v) := by
  set D : ((Fin a → ℂ) × (Fin b → ℂ)) →L[ℝ] (Fin (a + b) → ℂ) :=
    mfderiv ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) F
      (ΦA (q, leftVec v), ΦB (q, rightVec v))
  have hd : F.MDifferentiable ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ))
      𝓘(ℝ, Fin (a + b) → ℂ) := ⟨hF.mdifferentiableOn (by simp), hF'.mdifferentiableOn (by simp)⟩
  have hbij : Function.Bijective D := hd.mfderiv_bijective hpair
  set Λ₁ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (a + b) → ℂ)).prod
    ((leftCLM a b).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin (a + b) → ℂ)))
  set Λ₂ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (a + b) → ℂ)).prod
    ((rightCLM a b).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin (a + b) → ℂ)))
  have hflat : ∀ (w : ℝ × ℝ) (u : Fin (a + b) → ℂ),
      GLUB.flatDeriv (productChart F ΦA ΦB) (q, v) (w, u) =
        D (GLUB.flatDeriv ΦA (q, leftVec v) (w, leftVec u),
          GLUB.flatDeriv ΦB (q, rightVec v) (w, rightVec u)) := fun w u => by
    have h1 := HasMFDerivAt.comp (f := Λ₁) (q, v)
      (hA.mdifferentiableAt (by simp)).hasMFDerivAt Λ₁.hasFDerivAt.hasMFDerivAt
    have h2 := HasMFDerivAt.comp (f := Λ₂) (q, v)
      (hB.mdifferentiableAt (by simp)).hasMFDerivAt Λ₂.hasFDerivAt.hasMFDerivAt
    have hg := (hd.mdifferentiableAt hpair).hasMFDerivAt
    exact ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp (q, v) hg (h1.prodMk h2)).mfderiv (w, u)
  have hfib : ∀ u, GLUB.fibreDeriv (productChart F ΦA ΦB) (q, v) u =
      D (GLUB.fibreDeriv ΦA (q, leftVec v) (leftVec u),
        GLUB.fibreDeriv ΦB (q, rightVec v) (rightVec u)) := fun u => hflat 0 u
  have key : ∀ {u : Fin (a + b) → ℂ} {α : Fin a → ℂ} {τ : Fin b → ℂ},
      GLUB.fibreDeriv (productChart F ΦA ΦB) (q, v) u = D (α, τ) →
      leftVec u = (GLUB.fibreDeriv ΦA (q, leftVec v)).inverse α ∧
        rightVec u = (GLUB.fibreDeriv ΦB (q, rightVec v)).inverse τ := fun {u α τ} h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hbij.1 ((hfib u).symm.trans h))
    exact ⟨hAi.bijective.1 (h1.trans (hAi.self_apply_inverse _).symm),
      hBi.bijective.1 (h2.trans (hBi.self_apply_inverse _).symm)⟩
  have hJ' : ∀ (α : Fin a → ℂ) (τ : Fin b → ℂ),
      GLUB.flatPath J q.1 (productChart F ΦA ΦB (q, v)) (D (α, τ)) =
        D (GLUB.flatPath KA q.1 (ΦA (q, leftVec v)) α, K τ) := hJ
  refine ⟨fun w => key ?_, key ?_⟩
  · show GLUB.fibreDeriv _ (q, v) ((GLUB.fibreDeriv _ (q, v)).inverse (GLUB.flatPath J q.1
      (productChart F ΦA ΦB (q, v)) (GLUB.fibreDeriv (productChart F ΦA ΦB) (q, v) w))) = _
    rw [hPi.self_apply_inverse, hfib, hJ']
    rfl
  · show GLUB.fibreDeriv _ (q, v) ((GLUB.fibreDeriv _ (q, v)).inverse
      (GLUB.flatDeriv (productChart F ΦA ΦB) (q, v) ((1, 0), 0) + GLUB.flatPath J q.1
        (productChart F ΦA ΦB (q, v))
        (GLUB.flatDeriv (productChart F ΦA ΦB) (q, v) ((0, 1), 0)))) = _
    rw [hPi.self_apply_inverse, hflat, hflat, hJ', ← map_add]
    rfl

end FloerTheory.BorderedUniqueness

end
