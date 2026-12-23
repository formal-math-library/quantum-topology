import Canon.Bordism.Cylinder
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# A cylinder in a slab

The cylinder over a closed manifold `M` is embedded in a slab `ℝⁿ × [0, 1]` such that the two
collars of the cylinder become the products of an embedded copy of `M` with short intervals at the
two walls of the slab.

## Main results

* `Published3.exists_collarHeight`: a smooth function on `[0, 1]` with positive derivative that
  undoes the profile of the collars near the two ends.
* `Published3.exists_cylinder_embedding`: the embedding of the cylinder.
-/

open scoped Manifold ContDiff
open Set Function Real Manifold BordismB

noncomputable section

namespace Published3

/-- The difference of the inverse of the profile of the collars and the line `1 / 4 + s / 2`, faded
out between `1 / 16` and `1 / 8`. -/
private def fade (s : ℝ) : ℝ :=
  (1 - smoothTransition (16 * s - 1)) * (collarProfileInv s - (1 / 4 + s / 2))

private theorem fade_of_le {s : ℝ} (hs : s ≤ 1 / 16) :
    fade s = collarProfileInv s - (1 / 4 + s / 2) := by
  rw [fade, smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul]

private theorem fade_of_ge {s : ℝ} (hs : 1 / 8 ≤ s) : fade s = 0 := by
  rw [fade, smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

private theorem contDiff_fade : ContDiff ℝ ∞ fade := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s (1 / 4) with hs | hs
  · have h := contDiffOn_collarProfileInv.contDiffAt (Iio_mem_nhds (show s < 1 / 2 by linarith))
    have h' : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (16 * x - 1) :=
      smoothTransition.contDiff.comp (by fun_prop)
    exact (contDiffAt_const.sub h'.contDiffAt).mul (h.sub (by fun_prop))
  · refine (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (0 : ℝ)) s).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 1 / 8 < s by linarith)] with x hx
    exact fade_of_ge (le_of_lt hx)

private theorem monotoneOn_fade : MonotoneOn fade (Ici (-(1 / 8))) := by
  intro s hs t _ hst
  have hs' : -(1 / 8) ≤ s := hs
  have hl (x : ℝ) : 0 ≤ 1 - smoothTransition (16 * x - 1) :=
    sub_nonneg.2 (smoothTransition.le_one _)
  have hg {x : ℝ} (hx : -(1 / 8) ≤ x) (hx' : x ≤ 1 / 8) :
      0 ≤ 1 / 4 + x / 2 - collarProfileInv x := by
    have : x / (1 - 2 * x) ≤ 1 / 4 + x / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact sub_nonneg.2 this
  rcases le_total (1 / 8) t with ht | ht
  · rw [fade_of_ge ht]
    rcases le_total (1 / 8) s with h | h
    · exact (fade_of_ge h).le
    · have := mul_nonneg (hl s) (hg hs' h)
      unfold fade; linarith
  · have h1 : 1 - smoothTransition (16 * t - 1) ≤ 1 - smoothTransition (16 * s - 1) :=
      sub_le_sub_left (smoothTransition.monotone (by linarith)) _
    have h2 : 1 / 4 + t / 2 - collarProfileInv t ≤ 1 / 4 + s / 2 - collarProfileInv s := by
      have e : collarProfileInv t - collarProfileInv s = (t - s) / ((1 - 2 * t) * (1 - 2 * s)) := by
        unfold collarProfileInv
        rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
        ring
      have : (t - s) / 2 ≤ (t - s) / ((1 - 2 * t) * (1 - 2 * s)) :=
        div_le_div_of_nonneg_left (by linarith) (by nlinarith) (by nlinarith)
      linarith
    have := mul_le_mul h1 h2 (hg (hs'.trans hst) ht) (hl s)
    unfold fade; linarith

/-- There is a smooth function with positive derivative on `[0, 1]` that undoes the profile of the
collars of a cylinder near `0`, and likewise near `1`. -/
theorem exists_collarHeight : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv h s) ∧
    ∀ t : ℝ, 0 ≤ t → t < 1 / 16 → h (collarProfile t) = t ∧ h (1 - collarProfile t) = 1 - t := by
  have hf : ContDiff ℝ ∞ fun s : ℝ => fade s - fade (1 - s) :=
    contDiff_fade.sub (contDiff_fade.comp (by fun_prop))
  refine ⟨fun s => (1 / 4 + s / 2) + (fade s - fade (1 - s)), by fun_prop, fun s hs => ?_,
    fun t ht ht' => ?_⟩
  · have h1 : MonotoneOn (fun s : ℝ => fade s - fade (1 - s)) (Ioo (-(1 / 8)) (9 / 8)) :=
      fun x hx y hy hxy => sub_le_sub (monotoneOn_fade (mem_Ici.2 hx.1.le) (mem_Ici.2 hy.1.le) hxy)
        (monotoneOn_fade (mem_Ici.2 (by linarith [hy.2])) (mem_Ici.2 (by linarith [hx.2]))
          (by linarith))
    have h2 := h1.derivWithin_nonneg (x := s)
    rw [derivWithin_of_mem_nhds (Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))] at h2
    have h3 : HasDerivAt (fun s : ℝ => 1 / 4 + s / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id s).div_const 2).const_add (1 / 4)
    have h4 := (h3.fun_add (hf.differentiable (by simp) s).hasDerivAt).deriv
    rw [h4]
    linarith
  · have h0 := collarProfile_nonneg ht
    have h1 : collarProfile t ≤ 1 / 16 :=
      (div_le_self ht (by linarith)).trans ht'.le
    have h2 := collarProfileInv_collarProfile (t := t) (by linarith)
    have h3 := fade_of_le h1
    have h4 : fade (1 - collarProfile t) = 0 := fade_of_ge (by linarith)
    simp only [sub_sub_cancel, h3, h4, h2]
    constructor <;> ring

variable {m : ℕ} (M : ClosedOrientedManifold m) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a map to a normed space followed by a continuous linear map. -/
private theorem mfderiv_clm_comp {V H X F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {k : X → E} {q : X}
    (hk : MDifferentiableAt I 𝓘(ℝ, E) k q) (v : V) :
    (mfderiv I 𝓘(ℝ, F) (fun x => L (k x)) q : V →L[ℝ] F) v =
      L ((mfderiv I 𝓘(ℝ, E) k q : V →L[ℝ] E) v) := by
  have h := mfderiv_comp q (g := L) L.mdifferentiableAt hk
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact congrArg (fun A : V →L[ℝ] F => A v) h

variable [FiniteDimensional ℝ E]

/-- An embedding `e` of a closed manifold `M` in a Euclidean space extends to an embedding of the
cylinder over `M` in the slab between the heights `0` and `1` that is a product near the two
walls. -/
theorem exists_cylinder_embedding {e : M.carrier → E} (he : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ e)
    (hi : Injective e) (hd : ∀ x, Injective (mfderiv (𝓡 m) 𝓘(ℝ, E) e x)) :
    ∃ j : (cylinder M).carrier → E × ℝ,
      Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) 𝓘(ℝ, E × ℝ) ∞ j ∧
      (∀ (t : EuclideanHalfSpace 1) (x : M.carrier), t.1 0 < 1 / 16 →
        j ((cylinder M).inCollar (t, x)) = (e x, t.1 0) ∧
        j ((cylinder M).outCollar (t, x)) = (e x, 1 - t.1 0)) ∧
      ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w → (j w).2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h, hh, hpos, hcol⟩ := exists_collarHeight
  have hmono : StrictMonoOn h (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    hh.continuous.continuousOn fun s hs => hpos s (interior_subset hs)
  have h0 : h 0 = 0 ∧ h 1 = 1 := by
    simpa [collarProfile_zero] using hcol 0 le_rfl (by norm_num)
  -- the height as a function on the segment
  have hg : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun s : Icc (0 : ℝ) 1 => h s :=
    hh.contMDiff.comp contMDiff_subtypeVal_Icc
  have hgd (s : Icc (0 : ℝ) 1) :
      Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => h s) s) := by
    have e1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => h s) s =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h s).comp (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val s) :=
      mfderiv_comp s (hh.contMDiff.mdifferentiableAt (by simp))
        (contMDiff_subtypeVal_Icc (n := ∞).mdifferentiableAt (by simp))
    intro v w hvw
    rw [e1] at hvw
    refine (isSmoothEmbedding_subtypeVal_Icc (n := ∞).isImmersion.isImmersionAt
      s).mfderiv_injective (by simp) ?_
    rw [mfderiv_eq_fderiv] at hvw
    have e2 (z : ℝ) : fderiv ℝ h s z = z * deriv h s := fderiv_eq_smul_deriv z
    exact mul_right_cancel₀ (b := deriv h s) (hpos s s.2).ne' ((e2 _).symm.trans (hvw.trans (e2 _)))
  let D := cylinderDiffeomorph M
  let k : Icc (0 : ℝ) 1 × M.carrier → E × ℝ := fun q => (e q.2, h q.1)
  have hk1 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, E) ∞ fun q : Icc (0 : ℝ) 1 × M.carrier => e q.2 :=
    he.comp contMDiff_snd
  have hk2 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞
      fun q : Icc (0 : ℝ) 1 × M.carrier => h q.1 :=
    hg.comp contMDiff_fst
  have hk : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, E × ℝ) ∞ k := hk1.prodMk_space hk2
  have hki : Injective k := fun p q hpq =>
    Prod.ext (Subtype.ext (hmono.injOn p.1.2 q.1.2 (congrArg Prod.snd hpq)))
      (hi (congrArg Prod.fst hpq))
  have hkd (q : Icc (0 : ℝ) 1 × M.carrier) :
      Injective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, E × ℝ) k q) := by
    intro v w hvw
    have hkq := hk.mdifferentiableAt (x := q) (by simp)
    have e1 := mfderiv_clm_comp (ContinuousLinearMap.fst ℝ E ℝ) hkq
    have e2 := mfderiv_clm_comp (ContinuousLinearMap.snd ℝ E ℝ) hkq
    have e3 : mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, E) (fun q : Icc (0 : ℝ) 1 × M.carrier => e q.2) q =
        (mfderiv (𝓡 m) 𝓘(ℝ, E) e q.2).comp (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡 m) Prod.snd q) :=
      mfderiv_comp q (he.mdifferentiableAt (by simp)) mdifferentiableAt_snd
    have e4 : mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) (fun q : Icc (0 : ℝ) 1 × M.carrier => h q.1) q =
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => h s) q.1).comp
          (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ 1) Prod.fst q) :=
      mfderiv_comp q (hg.mdifferentiableAt (by simp)) mdifferentiableAt_fst
    rw [mfderiv_snd] at e3
    rw [mfderiv_fst] at e4
    refine Prod.ext (hgd q.1 ?_) (hd q.2 ?_)
    · have a := (e2 v).trans ((congrArg (ContinuousLinearMap.snd ℝ E ℝ) hvw).trans (e2 w).symm)
      exact (DFunLike.congr_fun e4 v).symm.trans (a.trans (DFunLike.congr_fun e4 w))
    · have a := (e1 v).trans ((congrArg (ContinuousLinearMap.fst ℝ E ℝ) hvw).trans (e1 w).symm)
      exact (DFunLike.congr_fun e3 v).symm.trans (a.trans (DFunLike.congr_fun e3 w))
  refine ⟨k ∘ D, ?_, fun t x ht => ?_, fun w hw => ?_⟩
  · rcases isEmpty_or_nonempty M.carrier with hM | ⟨⟨x⟩⟩
    · have : IsEmpty (cylinder M).carrier := D.toEquiv.isEmpty
      exact ⟨⟨E, inferInstance, inferInstance, fun w => isEmptyElim w⟩,
        .of_subsingleton _⟩
    · refine Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv ?_ (hk.comp D.contMDiff)
        (hki.comp D.injective) fun w => ?_
      · let A : EuclideanSpace ℝ (Fin m) →L[ℝ] E := mfderiv (𝓡 m) 𝓘(ℝ, E) e x
        have := LinearMap.finrank_le_finrank_of_injective (f := A.toLinearMap) (hd x)
        simpa using this
      · have a : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E × ℝ) (k ∘ D) w =
            (mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, E × ℝ) k (D w)).comp
              (mfderiv (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) D w) :=
          mfderiv_comp w (hk.mdifferentiableAt (by simp)) (D.contMDiff.mdifferentiableAt (by simp))
        rw [a]
        exact (hkd (D w)).comp (D.mfderivToContinuousLinearEquiv (by simp) w).injective
  · have ht0 : 0 ≤ t.1 0 := t.2
    have h1 := hcol (t.1 0) ht0 ht
    constructor
    · refine Prod.ext rfl ?_
      show h ((cylinderInCollar M.carrier (t, x)).1 : ℝ) = t.1 0
      rw [cylinderInCollar_fst]
      exact h1.1
    · refine Prod.ext rfl ?_
      show h ((cylinderOutCollar M.carrier (t, x)).1 : ℝ) = 1 - t.1 0
      rw [cylinderOutCollar_fst]
      exact h1.2
  · have hb : w ∉ (𝓡∂ (m + 1)).boundary (cylinder M).carrier := fun hb =>
      (𝓡∂ (m + 1)).disjoint_interior_boundary.le_bot ⟨hw, hb⟩
    rw [(cylinder M).boundary_eq] at hb
    have hw0 : (D w).1 ≠ 0 := fun h => hb <| .inl ⟨(halfLineMk 0, (D w).2), by simp [halfLineMk],
      D.injective <| Prod.ext (Subtype.ext ?_) rfl⟩
    have hw1 : (D w).1 ≠ 1 := fun h => hb <| .inr ⟨(halfLineMk 0, (D w).2), by simp [halfLineMk],
      D.injective <| Prod.ext (Subtype.ext ?_) rfl⟩
    · have hs := (D w).1.2
      have a := hmono ⟨le_rfl, zero_le_one⟩ hs
        (lt_of_le_of_ne hs.1 fun h => hw0 (Subtype.ext h.symm))
      have b := hmono hs ⟨zero_le_one, le_rfl⟩ (lt_of_le_of_ne hs.2 fun h => hw1 (Subtype.ext h))
      rw [h0.1] at a
      rw [h0.2] at b
      exact ⟨a, b⟩
    · exact ((cylinderOutCollar_fst_eq_one_iff (halfLineMk 0, (D w).2)).2 (by simp)).trans
        (congrArg Subtype.val h).symm
    · exact ((cylinderInCollar_fst_eq_zero_iff (halfLineMk 0, (D w).2)).2 (by simp)).trans
        (congrArg Subtype.val h).symm

end Published3
