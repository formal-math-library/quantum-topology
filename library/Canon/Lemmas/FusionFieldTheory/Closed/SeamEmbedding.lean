import Canon.Lemmas.Bordism.Higher.CircleBordism
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Embedding a manifold with a prescribed band

A compact manifold with a function that is the coordinate of a bicollar near its zero set embeds
in `ℝ^R × ℝ^3` over that function so that a band around the zero set is the product of the band
with a given embedding of the surface.

## Main results

* `FusionFieldTheory.exists_embedding_of_bicollar`: the embedding.
-/

open Function Set Module HigherBord
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The differential of a map followed by a continuous linear map. -/
theorem mfderiv_linear_comp (L : F →L[ℝ] G) {g : N → F} {x : N}
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, G) (L ∘ g) x v = L (mfderiv I 𝓘(ℝ, F) g x v) := by
  rw [mfderiv_comp x (L.contMDiffAt (n := ∞) |>.mdifferentiableAt (by simp)) hg]
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

/-- A map has injective differential when one of its linear images has. -/
theorem injective_mfderiv_of_linear_comp (L : F →L[ℝ] G) {g : N → F} {x : N}
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) (h : Injective (mfderiv I 𝓘(ℝ, G) (L ∘ g) x)) :
    Injective (mfderiv I 𝓘(ℝ, F) g x) := fun a b hab =>
  h ((mfderiv_linear_comp L hg a).trans ((congrArg L hab).trans (mfderiv_linear_comp L hg b).symm))

/-- A map followed by an injective linear map keeps the injectivity of its differential. -/
theorem injective_mfderiv_linear_comp (L : F →L[ℝ] G) (hL : Injective L) {g : N → F} {x : N}
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) (h : Injective (mfderiv I 𝓘(ℝ, F) g x)) :
    Injective (mfderiv I 𝓘(ℝ, G) (L ∘ g) x) := fun a b hab =>
  h (hL ((mfderiv_linear_comp L hg a).symm.trans (hab.trans (mfderiv_linear_comp L hg b))))

/-- Scaling the vector by a function of the height, keeping the height, has injective differential
where the function does not vanish. -/
theorem injective_fderiv_scale_height {c : ℝ → ℝ} {q : ℝ × F} (hc : DifferentiableAt ℝ c q.1)
    (h0 : c q.1 ≠ 0) : Injective (fderiv ℝ (fun p : ℝ × F => (c p.1 • p.2, p.1)) q) := by
  have h := ((hc.hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ))).smul
    (hasFDerivAt_snd (𝕜 := ℝ))).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hf : fderiv ℝ (fun p : ℝ × F => (c p.1 • p.2, p.1)) q = _ := h.fderiv
  rw [hf, injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, comp_apply] at hab
  obtain ⟨h1, rfl⟩ := hab
  simp only [smul_zero, zero_smul, add_zero] at h1
  simpa using (smul_eq_zero.1 h1).resolve_left h0

/-- Scaling a map with injective differential by a function of the height. -/
theorem injective_mfderiv_scale_height {c : ℝ → ℝ} {g : N → ℝ × F} {x : N}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ × F) g x) (hc : Differentiable ℝ c) (h0 : c (g x).1 ≠ 0)
    (hi : Injective (mfderiv I 𝓘(ℝ, ℝ × F) g x)) :
    Injective (mfderiv I 𝓘(ℝ, F × ℝ) (fun y => (c (g y).1 • (g y).2, (g y).1)) x) := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × F => (c p.1 • p.2, p.1)) (g x) :=
    ((hc _).comp _ differentiableAt_fst |>.smul differentiableAt_snd).prodMk differentiableAt_fst
  rw [show (fun y => (c (g y).1 • (g y).2, (g y).1)) =
    (fun p : ℝ × F => (c p.1 • p.2, p.1)) ∘ g from rfl,
    mfderiv_comp x hd.mdifferentiableAt hg, mfderiv_eq_fderiv]
  exact (injective_fderiv_scale_height (hc _) h0).comp hi

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A smooth function on the band, extended by zero, is smooth when it vanishes near the ends of
the band. -/
theorem contMDiff_extend_bicollar {β : ℝ × S → M}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β) (hβi : Injective β)
    {f : M → ℝ} (hf : Continuous f) (honly : ∀ x, |f x| < 1 → x ∈ range β)
    {u : ℝ × S → F} (hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, F) ∞ u) {a : ℝ} (ha : a < 1)
    (h0 : ∀ p, a < |f (β p)| → u p = 0) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, F) ∞ (extend β u 0) := by
  intro x
  by_cases hx : x ∈ range β
  · obtain ⟨p, rfl⟩ := hx
    have h : extend β u 0 =ᶠ[𝓝 (β p)] u ∘ (hβ p).localInverse := by
      filter_upwards [(hβ p).localInverse_eventuallyEq_right] with y hy
      conv_lhs => rw [← show β ((hβ p).localInverse y) = y from hy]
      exact hβi.extend_apply _ _ _
    exact (((hu _).comp _ (hβ p).localInverse_contMDiffAt)).congr_of_eventuallyEq h
  · have h1 : a < |f x| := ha.trans_le (not_lt.1 fun h => hx (honly x h))
    refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hf.abs).mem_nhds h1] with y hy
    by_cases hy' : ∃ p, β p = y
    · obtain ⟨p, rfl⟩ := hy'
      rw [hβi.extend_apply]
      exact h0 p hy
    · exact extend_apply' _ _ _ hy'

/-- **An embedding with a prescribed band.** -/
theorem exists_embedding_of_bicollar {β : ℝ × S → M}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β) (hβi : Injective β)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ f) (hband : ∀ p : ℝ × S, |p.1| ≤ 1 → f (β p) = p.1)
    (honly : ∀ x, |f x| < 1 → ∃ p : ℝ × S, |p.1| < 1 ∧ β p = x) {r : ℕ} {e : S → Fin r → ℝ}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, Fin r → ℝ) ∞ e) (hei : Injective e)
    (hde : ∀ y, Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin r → ℝ) e y)) :
    ∃ (R : ℕ) (j : M → (Fin R → ℝ) × (Fin 3 → ℝ)), r ≤ R ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ j ∧ Injective j ∧
      (∀ x, Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) j x)) ∧
      (∀ x, (j x).2 = ![0, 0, f x]) ∧
      ∀ p : ℝ × S, |p.1| ≤ 3 / 4 → j (β p) = padProd r R 3 (e p.2, ![0, 0, p.1]) := by
  obtain ⟨m, e', he's, he'c, hde'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 3) (M := M)
  let T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  let e₀ : M → Fin m → ℝ := (T : _ →L[ℝ] _) ∘ e'
  have he₀ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Fin m → ℝ) ∞ e₀ :=
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ)).contMDiff.comp he's
  have hde₀ : ∀ x, Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin m → ℝ) e₀ x) := fun x =>
    injective_mfderiv_linear_comp _ T.injective (he's.mdifferentiableAt (by simp)) (hde' x)
  -- the cutoff
  let b : ContDiffBump (0 : ℝ) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hb1 : ∀ t : ℝ, |t| ≤ 3 / 4 → b t = 1 := fun t ht =>
    b.one_of_mem_closedBall (by simpa [b] using ht)
  have hb0 : ∀ t : ℝ, 7 / 8 ≤ |t| → b t = 0 := fun t ht =>
    b.zero_of_le_dist (by simpa [b] using ht)
  let u : ℝ × S → Fin r → ℝ := fun p => b p.1 • e p.2
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, Fin r → ℝ) ∞ u :=
    (hb.contMDiff.comp contMDiff_fst).smul (he.comp contMDiff_snd)
  let e₁ : M → Fin r → ℝ := extend β u 0
  have he₁ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Fin r → ℝ) ∞ e₁ :=
    contMDiff_extend_bicollar hβ hβi hf.continuous (fun x hx => by
      obtain ⟨p, -, rfl⟩ := honly x hx
      exact mem_range_self p) hu (a := 7 / 8) (by norm_num) fun p hp => by
      by_cases h : |p.1| ≤ 1
      · rw [hband p h] at hp
        simp [u, hb0 p.1 hp.le]
      · simp [u, hb0 p.1 (by linarith [not_le.1 h])]
  let e₂ : M → Fin m → ℝ := fun x => (1 - b (f x)) • e₀ x
  have he₂ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Fin m → ℝ) ∞ e₂ :=
    ((contDiff_const.sub hb).contMDiff.comp hf).smul he₀
  let P : M → ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ := fun x => ((e₁ x, e₂ x), f x)
  have hP : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ) ∞ P :=
    (he₁.prodMk_space he₂).prodMk_space hf
  -- the first factors combined, and the height in the last direction
  let W : ((Fin r → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin (r + m) → ℝ) :=
    (LinearMap.funLeft ℝ ℝ finSumFinEquiv.symm).comp
      (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin m) ℝ ℝ).symm.toLinearMap
  let L : ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ →L[ℝ] (Fin (r + m) → ℝ) × (Fin 3 → ℝ) :=
    W.toContinuousLinearMap.prodMap
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ![(0 : ℝ), 0, 1])
  have hLapp : ∀ a, L a = (fun i => Sum.elim a.1.1 a.1.2 (finSumFinEquiv.symm i),
      ![0, 0, a.2]) := fun a => Prod.ext (funext fun i => by
    simp only [L, W, ContinuousLinearMap.coe_prodMap', Prod.map_fst]
    change (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin m) ℝ ℝ).symm a.1
      (finSumFinEquiv.symm i) = _
    generalize finSumFinEquiv.symm i = k
    cases k <;> rfl) (funext fun i => by
    fin_cases i <;> simp [L])
  have hL : Injective L := fun a a' h => by
    rw [hLapp, hLapp, Prod.mk.injEq] at h
    refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) ?_
    · simpa using congrFun h.1 (finSumFinEquiv (Sum.inl i))
    · simpa using congrFun h.1 (finSumFinEquiv (Sum.inr i))
    · simpa using congrFun h.2 2
  refine ⟨r + m, L ∘ P, Nat.le_add_right r m, L.contMDiff.comp hP, hL.comp fun x y hxy => ?_,
    fun x => injective_mfderiv_linear_comp L hL (hP.mdifferentiableAt (by simp)) ?_,
    fun x => (congrArg Prod.snd (hLapp (P x))), fun p hp => ?_⟩
  · simp only [P, Prod.mk.injEq] at hxy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hxy
    by_cases h : b (f x) = 1
    · have hlt : |f x| < 1 := by
        by_contra hge
        rw [hb0 _ (by linarith [not_lt.1 hge])] at h
        exact one_ne_zero h.symm
      obtain ⟨p, hp, rfl⟩ := honly x hlt
      obtain ⟨q, hq, rfl⟩ := honly y (h3 ▸ hlt)
      rw [hband p hp.le, hband q hq.le] at h3
      rw [hband p hp.le] at h
      simp only [e₁, hβi.extend_apply, u, ← h3, h, one_smul] at h1
      rw [Prod.ext h3 (hei h1)]
    · simp only [e₂, ← h3] at h2
      exact he'c.injective (T.injective (smul_right_injective _ (sub_ne_zero.2 (Ne.symm h)) h2))
  · by_cases h : b (f x) = 1
    · have hlt : |f x| < 1 := by
        by_contra hge
        rw [hb0 _ (by linarith [not_lt.1 hge])] at h
        exact one_ne_zero h.symm
      obtain ⟨p, hp, rfl⟩ := honly x hlt
      rw [hband p hp.le] at h
      let K : ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ →L[ℝ] (Fin r → ℝ) × ℝ :=
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          (ContinuousLinearMap.snd ℝ _ _)
      refine injective_mfderiv_of_linear_comp K (hP.mdifferentiableAt (by simp)) ?_
      have hKP : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × ℝ) (K ∘ P) (β p) :=
        (K.contMDiff.comp hP).mdifferentiableAt (n := ∞) (by simp)
      let g : ℝ × S → ℝ × (Fin r → ℝ) := fun q => (q.1, e q.2)
      have hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × (Fin r → ℝ)) g p :=
        (contMDiff_fst.prodMk_space (he.comp contMDiff_snd)).mdifferentiableAt (n := ∞) (by simp)
      have hgi : Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × (Fin r → ℝ)) g p) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hs := (mfderiv_linear_comp (ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)) hg v).trans
          ((congrArg (ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)) hv).trans (map_zero _))
        have ht := (mfderiv_linear_comp (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)) hg v).trans
          ((congrArg (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)) hv).trans (map_zero _))
        have h1 : v.1 = 0 := by
          change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) Prod.fst p v = 0 at hs
          rwa [mfderiv_fst] at hs
        have h2 : v.2 = 0 := by
          change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, Fin r → ℝ) (e ∘ Prod.snd) p v = 0 at ht
          rw [mfderiv_comp p (he.mdifferentiableAt (by simp)) mdifferentiableAt_snd,
            mfderiv_snd] at ht
          exact hde p.2 (ht.trans (map_zero _).symm)
        exact Prod.ext h1 h2
      have heq : ((K ∘ P) ∘ β) =ᶠ[𝓝 p] fun q => (b (g q).1 • (g q).2, (g q).1) := by
        filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hp] with q hq
        change (e₁ (β q), f (β q)) = (b q.1 • e q.2, q.1)
        simp [e₁, hβi.extend_apply, u, hband q (le_of_lt hq)]
      have hcomp := injective_mfderiv_scale_height (c := ⇑b) hg (hb.differentiable (by simp))
        (show b p.1 ≠ 0 by rw [h]; exact one_ne_zero) hgi
      rw [← heq.mfderiv_eq, mfderiv_comp p hKP ((hβ p).mdifferentiableAt (by simp))] at hcomp
      intro v v' hv
      obtain ⟨a, rfl⟩ := ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective v
      obtain ⟨a', rfl⟩ := ((hβ p).mfderivToContinuousLinearEquiv (by simp)).surjective v'
      exact congrArg _ (hcomp hv)
    · let K : ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ :=
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          (ContinuousLinearMap.snd ℝ _ _)
      refine injective_mfderiv_of_linear_comp K (hP.mdifferentiableAt (by simp)) ?_
      have hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ × (Fin m → ℝ)) (fun y => (f y, e₀ y)) x :=
        (hf.prodMk_space he₀).mdifferentiableAt (by simp)
      exact injective_mfderiv_scale_height (c := fun t => 1 - b t) hg
        ((contDiff_const.sub hb).differentiable (by simp)) (sub_ne_zero.2 (Ne.symm h))
        (injective_mfderiv_of_linear_comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)) hg (hde₀ x))
  · have hp1 : |p.1| ≤ 1 := by linarith
    change L (P (β p)) = _
    rw [hLapp]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      cases i <;>
        simp [P, e₁, e₂, u, hβi.extend_apply, hband p hp1, hb1 _ hp, padProd, padCLM]
    · simp [P, hband p hp1, padProd]

end FusionFieldTheory
