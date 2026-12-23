/-
Closed curves in a manifold that is cut along a surface and glued again.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CurveSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Label
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SmoothRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.SpinTQFT.Rigid.MatrixSign

/-!
# Curves and labels in a reglued manifold

A 3-manifold is cut along a surface and glued again after a diffeomorphism that fixes the points in
which a closed curve crosses the surface.  If the curve runs in straight lines in the collar, it is
a closed curve of the new manifold, and it is transverse to the surface again.  A knot in the collar
may be added to it.

## Main results

* `InstantonKnot.IsSmoothlyReglued.isTransverseCurve`: the curve of a reglued manifold.
* `InstantonKnot.IsLabel.isTransverseCurve_union`: a label is added to a curve.
* `InstantonKnot.IsLabel.hasSign`: the sign of a label.
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*} {Y Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Z] {v : S × ℝ → Z} {θ' : Z → ℂ} {P : Set S}

section Label

variable [T2Space Z] {e : S → ℂ} {η : Circle → S × ℝ}

/-- The sign of a label is that of its shadow on the surface. -/
theorem IsLabel.hasSign (hη : IsLabel P e η) (hv : IsOpenEmbedding v)
    (ρ : PathTransport Z ℤˣ) {c : C(Circle, S)} (hc : ∀ z, c z = (η z).1) {j : C(S, Z)}
    (hj : ∀ p, j p = v (p, 0)) :
    HasSign ρ (v '' range η) (ρ.toFun (FundamentalGroup.circleLoop (j.comp c))) := by
  let b : C(Circle, Z) := ⟨v ∘ η, hv.continuous.comp hη.contMDiff.continuous⟩
  have F : b.Homotopy (j.comp c) :=
    { toFun := fun p => v ((η p.2).1, (1 - p.1 : ℝ) * (η p.2).2)
      continuous_toFun := hv.continuous.comp (by
        have := hη.contMDiff.continuous
        fun_prop)
      map_zero_left := fun z => by simp [b]
      map_one_left := fun z => by simp [hj, hc] }
  refine ⟨1, fun _ => b, fun _ => ?_, fun k l hkl => absurd (Subsingleton.elim k l) hkl, ?_, ?_⟩
  · exact (b.continuous.isClosedEmbedding (hv.injective.comp hη.injective)).isEmbedding
  · rw [iUnion_const]
    exact (range_comp v η).symm
  · rw [Fin.prod_univ_one]
    exact ρ.toFun_circleLoop_eq_of_homotopic F

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

/-- A label is a closed curve.  It is transverse to the fibre of a map to the circle if the angle
moves along the label there. -/
theorem IsLabel.isTransverseCurve (hη : IsLabel P e η) (hv : IsOpenEmbedding v)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ v)
    (h : ∀ t : ℝ, θ' (v (η (Circle.exp t))) = 1 →
      Manifold.angularForm (𝓡 3) θ' (v (η (Circle.exp t)))
        (fun _ => mfderiv 𝓘(ℝ) (𝓡 3) (fun s : ℝ => v (η (Circle.exp s))) t (1 : ℝ)) ≠ 0) :
    IsTransverseCurve (𝓡 3) θ' (v '' range η) := by
  have h1 := hs.contMDiff.comp hη.contMDiff
  refine ⟨1, fun _ => ⟨v ∘ η, h1⟩, fun _ => ?_, fun k l hkl => absurd (Subsingleton.elim k l) hkl,
    ?_, fun _ t => ⟨fun h2 => hη.mfderiv_ne_zero t ?_, h t⟩⟩
  · exact (h1.continuous.isClosedEmbedding (hv.injective.comp hη.injective)).isEmbedding
  · rw [iUnion_const]
    exact (range_comp v η).symm
  · have h3 : MDifferentiableAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun s : ℝ => η (Circle.exp s)) t :=
      (hη.contMDiff.comp Manifold.isLocalDiffeomorph_circleExp.contMDiff).mdifferentiableAt
        (by simp)
    have h4 := mfderiv_comp t ((hs _).mdifferentiableAt (by simp)) h3
    exact ((hs _).mfderivToContinuousLinearEquiv (by simp)).injective
      ((DFunLike.congr_fun h4 (1 : ℝ)).symm.trans (h2.trans (map_zero _).symm))

/-- A label is added to a curve that crosses the collar in straight lines. -/
theorem IsLabel.isTransverseCurve_union (hη : IsLabel P e η)
    (hv : IsOpenEmbedding v) (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ v)
    (hd : IsDual θ' v) {κ : Set Z} (hκ : IsTransverseCurve (𝓡 3) θ' κ)
    (hP : v ⁻¹' κ = P ×ˢ univ) :
    IsTransverseCurve (𝓡 3) θ' (κ ∪ v '' range η) ∧
      (κ ∪ v '' range η) ∩ {z | θ' z = 1} = κ ∩ {z | θ' z = 1} ∧ Disjoint κ (v '' range η) := by
  have h1 : ∀ z, θ' (v (η z)) ≠ 1 := fun z hz => by
    obtain ⟨p, hp⟩ := (hd.eq_one_iff _).1 hz
    have h2 := (hη.snd_mem z).1
    rw [← hv.injective hp] at h2
    norm_num at h2
  have h2 : Disjoint κ (v '' range η) := disjoint_left.2 (by
    rintro _ hz ⟨_, ⟨z, rfl⟩, rfl⟩
    have h3 : η z ∈ v ⁻¹' κ := hz
    rw [hP] at h3
    exact hη.fst_notMem z h3.1)
  refine ⟨InstantonKnot.isTransverseCurve_union hκ
    (hη.isTransverseCurve hv hs fun _ h3 => absurd h3 (h1 _)) h2, ?_, h2⟩
  rw [union_inter_distrib_right]
  refine union_eq_left.2 ?_
  rintro _ ⟨⟨_, ⟨z, rfl⟩, rfl⟩, hz⟩
  exact absurd hz (h1 z)

end Label

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

/-- In a collar whose middle lies over `1`, the angular form sees the height only. -/
theorem angularForm_collar {q : S × ℝ} (hq : q.2 = 0)
    (hv : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) v q)
    (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ' (v q)) (h1 : ∀ p, θ' (v (p, 0)) = 1)
    (x : EuclideanSpace ℝ (Fin 2) × ℝ) :
    Manifold.angularForm (𝓡 3) θ' (v q) (fun _ => mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) v q x) =
      x.2 * Manifold.angularForm (𝓡 3) θ' (v q)
        (fun _ => mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) v q ((0, 1) : _ × ℝ)) := by
  obtain ⟨p, r⟩ := q
  obtain rfl : r = 0 := hq
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℂ :=
    (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ' (v (p, 0))).comp (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) v (p, 0))
  have h2 : ∀ y, D (y, 0) = 0 := fun y => by
    have h3 := (hθ.hasMFDerivAt.comp (p, (0 : ℝ)) hv.hasMFDerivAt).comp p
      ((hasMFDerivAt_id p).prodMk (hasMFDerivAt_const (0 : ℝ) p))
    have h4 := hasMFDerivAt_unique h3 ((hasMFDerivAt_const (1 : ℂ) p).congr_of_eventuallyEq
      (.of_forall h1))
    exact DFunLike.congr_fun h4 y
  have h3 : D x = x.2 • D (0, 1) := by
    have h4 : x = (x.1, 0) + x.2 • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by ext <;> simp
    rw [h4, map_add, h2, map_smul]
    simp
  refine (congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ' (v (p, 0))) * a).im)
    h3).trans ?_
  rw [mul_smul_comm, Complex.smul_im, smul_eq_mul, mul_left_comm]
  rfl

/-- At a regular point of the middle, a vector that is not level is transverse to the fibre. -/
theorem angularForm_collar_ne_zero {q : S × ℝ} (hq : q.2 = 0)
    (hv : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ v q)
    (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ' (v q)) (h1 : ∀ p, θ' (v (p, 0)) = 1)
    (hreg : Manifold.angularForm (𝓡 3) θ' (v q) ≠ 0) {x : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hx : x.2 ≠ 0) :
    Manifold.angularForm (𝓡 3) θ' (v q)
      (fun _ => mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) v q x) ≠ 0 := by
  have key := angularForm_collar hq (hv.mdifferentiableAt (by simp)) hθ h1
  rw [key]
  refine mul_ne_zero hx fun h0 => hreg (ContinuousAlternatingMap.ext fun V => ?_)
  obtain ⟨y, hy⟩ := (hv.mfderivToContinuousLinearEquiv (by simp)).surjective (V 0)
  have h2 := key y
  rw [h0, mul_zero] at h2
  refine (congrArg _ (funext fun i => ?_)).trans h2
  rw [Subsingleton.elim i 0]
  exact hy.symm

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [IsManifold (𝓡 3) ∞ Z]
  {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z}
  {u : S × ℝ → Y} {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {Ψ : Y ≃ Z} {θ : Y → ℂ} {w : Set Y}

/-- A curve that crosses the collar in fixed lines is not broken by the regluing. -/
theorem IsSmoothlyReglued.exists_eventuallyEq (h : IsSmoothlyReglued oY oZ u v f Ψ)
    (hP : u ⁻¹' w = P ×ˢ univ) (hf : ∀ p ∈ P, f p = p) {γ : ℝ → Y} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ γ t) (hw : ∀ s, γ s ∈ w)
    (ht : γ t ∈ range fun p => u (p, 0)) :
    ∃ β : ℝ → S × ℝ, ContMDiffAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ β t ∧ (β t).2 = 0 ∧
      γ =ᶠ[𝓝 t] u ∘ β ∧ Ψ ∘ γ =ᶠ[𝓝 t] v ∘ β := by
  obtain ⟨p, hp : u (p, 0) = γ t⟩ := ht
  have hup := h.isLocalDiffeomorph_source (p, 0)
  have h1 : γ =ᶠ[𝓝 t] u ∘ hup.localInverse ∘ γ := by
    have := hup.localInverse_eventuallyEq_right
    rw [hp] at this
    exact (hγ.continuousAt.eventually this).mono fun s hs => hs.symm
  refine ⟨hup.localInverse ∘ γ, ?_, ?_, h1, ?_⟩
  · exact (hp ▸ hup.localInverse_contMDiffAt).comp t hγ
  · rw [comp_apply, ← hp, hup.localInverse_left_inv hup.localInverse_mem_target]
  · filter_upwards [h1] with s hs
    have h2 : (hup.localInverse ∘ γ) s ∈ u ⁻¹' w := (congrArg (· ∈ w) hs).mp (hw s)
    rw [hP] at h2
    rw [comp_apply, hs, comp_apply, comp_apply]
    rcases le_or_gt ((hup.localInverse ∘ γ) s).2 0 with h4 | h4
    · exact h.apply_of_nonpos _ _ h4
    · refine (h.apply_of_pos _ _ h4).trans ?_
      exact congrArg (fun a => v (a, _)) (hf _ h2.1)

/-- The pieces of the curve of a reglued manifold. -/
theorem IsSmoothlyReglued.arc (h : IsSmoothlyReglued oY oZ u v f Ψ) (hθ' : IsCircleMap θ')
    (hreg : ∀ z, θ' z = 1 → Manifold.angularForm (𝓡 3) θ' z ≠ 0) (hu : IsDual θ u)
    (hv : IsDual θ' v) (hP : u ⁻¹' w = P ×ˢ univ) (hf : ∀ p ∈ P, f p = p) {γ : ℝ → Y} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ γ t) (hw : ∀ s, γ s ∈ w)
    (h0 : mfderiv 𝓘(ℝ) (𝓡 3) γ t (1 : ℝ) ≠ 0)
    (h1 : θ (γ t) = 1 → Manifold.angularForm (𝓡 3) θ (γ t)
      (fun _ => mfderiv 𝓘(ℝ) (𝓡 3) γ t (1 : ℝ)) ≠ 0) :
    ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (Ψ ∘ γ) t ∧ mfderiv 𝓘(ℝ) (𝓡 3) (Ψ ∘ γ) t (1 : ℝ) ≠ 0 ∧
      (θ' (Ψ (γ t)) = 1 → Manifold.angularForm (𝓡 3) θ' (Ψ (γ t))
        (fun _ => mfderiv 𝓘(ℝ) (𝓡 3) (Ψ ∘ γ) t (1 : ℝ)) ≠ 0) := by
  by_cases ht : γ t ∈ range fun p => u (p, 0)
  · obtain ⟨β, hβ, hβ0, hβu, hβv⟩ := h.exists_eventuallyEq hP hf hγ hw ht
    have hup := h.isLocalDiffeomorph_source (β t)
    have hvp := h.isLocalDiffeomorph_target (β t)
    have hβ' := hβ.mdifferentiableAt (by simp)
    obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin 2) × ℝ,
      b = mfderiv 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) β t (1 : ℝ) := ⟨_, rfl⟩
    have e1 : mfderiv 𝓘(ℝ) (𝓡 3) γ t (1 : ℝ) = mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (β t) b := by
      rw [hβu.mfderiv_eq, mfderiv_comp t (hup.mdifferentiableAt (by simp)) hβ', hb]
      rfl
    have e2 : mfderiv 𝓘(ℝ) (𝓡 3) (Ψ ∘ γ) t (1 : ℝ) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) v (β t) b := by
      rw [hβv.mfderiv_eq, mfderiv_comp t (hvp.mdifferentiableAt (by simp)) hβ', hb]
      rfl
    have e3 : γ t = u (β t) := hβu.self_of_nhds
    have e4 : Ψ (γ t) = v (β t) := hβv.self_of_nhds
    have h2 := h1 ((hu.eq_one_iff _).2 ht)
    rw [e1, e3] at h2
    have hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ (u (β t)) := by_contra fun hn => h2 (by
      have h3 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (u (β t))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u (β t) b) = (0 : ℂ) :=
        DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt hn) _
      exact (congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (u (β t))) * a).im)
        h3).trans (by simp))
    have hb2 : b.2 ≠ 0 := fun hb2 => h2 (by
      rw [angularForm_collar hβ0 (hup.mdifferentiableAt (by simp)) hθ
        (fun p => (hu.eq_one_iff _).2 ⟨p, rfl⟩), hb2, zero_mul])
    refine ⟨(hvp.contMDiffAt.comp t hβ).congr_of_eventuallyEq hβv, fun h3 => h0 ?_, fun h3 => ?_⟩
    · rw [e2] at h3
      have h4 : b = 0 := (hvp.mfderivToContinuousLinearEquiv (by simp)).injective
        (h3.trans (map_zero _).symm)
      rw [e1, h4]
      exact map_zero _
    · rw [e2, e4]
      exact angularForm_collar_ne_zero hβ0 hvp (hθ'.contMDiff.mdifferentiable (by simp) _)
        (fun p => (hv.eq_one_iff _).2 ⟨p, rfl⟩) (hreg _ (e4 ▸ h3)) hb2
  · have h2 := h.isLocalDiffeomorphAt _ ht
    refine ⟨h2.contMDiffAt.comp t hγ, fun h3 => h0 ?_,
      fun h3 => absurd ((h.apply_mem_iff _).1 ((hv.eq_one_iff _).1 h3)) ht⟩
    rw [mfderiv_comp t (h2.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))] at h3
    exact (h2.mfderivToContinuousLinearEquiv (by simp)).injective (h3.trans (map_zero _).symm)

/-- The curve of a reglued manifold. -/
theorem IsSmoothlyReglued.isTransverseCurve [T2Space Z] (h : IsSmoothlyReglued oY oZ u v f Ψ)
    (hθ' : IsCircleMap θ') (hreg : ∀ z, θ' z = 1 → Manifold.angularForm (𝓡 3) θ' z ≠ 0)
    (hu : IsDual θ u) (hv : IsDual θ' v) (hw : IsTransverseCurve (𝓡 3) θ w)
    (hP : u ⁻¹' w = P ×ˢ univ) (hf : ∀ p ∈ P, f p = p) :
    IsTransverseCurve (𝓡 3) θ' (Ψ '' w) ∧ v ⁻¹' (Ψ '' w) = P ×ˢ univ ∧
      (Ψ '' w ∩ {z | θ' z = 1}).ncard = (w ∩ {y | θ y = 1}).ncard := by
  have hw' : ∀ p r, u (p, r) ∈ w ↔ p ∈ P := fun p r => by
    rw [← mem_preimage, hP, mem_prod, and_iff_left (mem_univ r)]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n, c, hc, hd, rfl, ht⟩ := hw
    have harc := fun k t => h.arc hθ' hreg hu hv hP hf (t := t)
      ((c k).contMDiff.comp Manifold.isLocalDiffeomorph_circleExp.contMDiff).contMDiffAt
      (fun s => mem_iUnion.2 ⟨k, Circle.exp s, rfl⟩) (ht k t).1 (ht k t).2
    have hs : ∀ k, ContMDiff (𝓡 1) (𝓡 3) ∞ (Ψ ∘ c k) := fun k => by
      rw [← Manifold.isLocalDiffeomorph_circleExp.contMDiff_comp_iff Circle.exp_surjective]
      exact fun t => (harc k t).1
    refine ⟨n, fun k => ⟨Ψ ∘ c k, hs k⟩, fun k => ?_, fun k l hkl => ?_, ?_,
      fun k t => (harc k t).2⟩
    · exact ((hs k).continuous.isClosedEmbedding (Ψ.injective.comp (hc k).injective)).isEmbedding
    · simp only [ContMDiffMap.coeFn_mk, range_comp]
      exact disjoint_image_of_injective Ψ.injective (hd hkl)
    · simp only [ContMDiffMap.coeFn_mk, range_comp, image_iUnion]
  · ext ⟨p, r⟩
    rw [mem_preimage, mem_prod, and_iff_left (mem_univ r)]
    rcases le_or_gt r 0 with hr | hr
    · rw [← h.apply_of_nonpos p r hr, Ψ.injective.mem_set_image, hw']
    · obtain ⟨q, rfl⟩ := f.surjective p
      rw [← show Ψ (u (q, r)) = v (f.toEquiv q, r) from h.apply_of_pos q r hr,
        Ψ.injective.mem_set_image, hw']
      exact ⟨fun hq => (hf q hq).symm ▸ hq, fun hq => f.injective (hf _ hq) ▸ hq⟩
  · rw [← ncard_image_of_injective _ Ψ.injective, image_inter Ψ.injective]
    congr 2
    ext z
    obtain ⟨y, rfl⟩ := Ψ.surjective z
    rw [Ψ.injective.mem_set_image]
    exact (hv.eq_one_iff _).trans ((h.apply_mem_iff y).trans (hu.eq_one_iff y).symm)

end FurtherProofs.InstantonKnot
