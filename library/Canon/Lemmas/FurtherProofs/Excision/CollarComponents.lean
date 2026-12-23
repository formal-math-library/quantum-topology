import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.FurtherProofs.Excision.FrameColumn

/-!
# The height of a collar, straightened

The direction of the height of a collar of a torus in a three-manifold with a frame has components
in the frame.  They can be changed away from the torus so that they become constant, and never
vanish.

## Main definitions

* `FurtherProofs.frameComponents`: the derivative of a map, in components.

## Main results

* `FurtherProofs.exists_collarComponents`
-/

open scoped Manifold ContDiff
open Set FarTopology.Excision

noncomputable section

namespace FurtherProofs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The derivative of `P` at `q`, in the components of a frame. -/
def frameComponents (P : EuclideanSpace ℝ (Fin 3) → Y) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun k => he.coeff k (P q) ∘ₗ (mfderiv (𝓡 3) (𝓡 3) P q).toLinearMap

variable {P : EuclideanSpace ℝ (Fin 3) → Y}

/-- The components give the derivative back. -/
theorem sum_frameComponents (q x : EuclideanSpace ℝ (Fin 3)) :
    ∑ k, frameComponents he P q x k • e k (P q) = mfderiv (𝓡 3) (𝓡 3) P q x :=
  (he.coeff_sum_eq (fun _ => mfderiv (𝓡 3) (𝓡 3) P q x) (mem_univ _)).symm

theorem injective_frameComponents {q : EuclideanSpace ℝ (Fin 3)}
    (hq : Function.Injective (mfderiv (𝓡 3) (𝓡 3) P q)) :
    Function.Injective (frameComponents he P q) := fun x y h => hq (by
  rw [← sum_frameComponents he, h, sum_frameComponents he])

section

variable (hP : ContMDiff (𝓡 3) (𝓡 3) ∞ P)

include hP

theorem contDiff_frameComponents (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ fun q => frameComponents he P q x := by
  have h1 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      (⟨q, x⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h2 := (Manifold.contMDiff_frame_coeff_totalSpace he).comp
    ((hP.contMDiff_tangentMap (m := ∞) (by simp)).comp h1)
  exact contDiff_piLp' 2 fun k => contDiff_pi.1 h2.contDiff k

theorem periodic_frameComponents {τ : EuclideanSpace ℝ (Fin 3)} (hτ : Function.Periodic P τ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (fun q => frameComponents he P q x) τ := fun q => by
  have h1 : P ∘ (fun q => q + τ) = P := funext hτ
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (fun q : EuclideanSpace ℝ (Fin 3) => q + τ) q :=
    (differentiableAt_id.add_const τ).mdifferentiableAt
  have h3 := tangentMap_comp_at (I'' := 𝓡 3) ⟨q, x⟩ (hP.mdifferentiableAt (by simp)) h2
  have h4 : tangentMap (𝓡 3) (𝓡 3) (fun q : EuclideanSpace ℝ (Fin 3) => q + τ) ⟨q, x⟩ =
      ⟨q + τ, x⟩ := by
    rw [tangentMap, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    rfl
  rw [h1, h4] at h3
  exact (congrArg (fun p : TangentBundle (𝓡 3) Y =>
    (WithLp.toLp 2 fun k => he.coeff k p.1 p.2 : EuclideanSpace ℝ (Fin 3))) h3).symm

end

/-- **The height of a collar, straightened**: the components of its direction near the torus belong
to a field without zeros that is constant further out. -/
theorem exists_collarComponents (hP : ContMDiff (𝓡 3) (𝓡 3) ∞ P)
    (hinj : ∀ q, Function.Injective (mfderiv (𝓡 3) (𝓡 3) P q)) {c : ℝ} (hc : 0 < c)
    (h0 : Function.Periodic P (WithLp.toLp 2 ![c, 0, 0]))
    (h1 : Function.Periodic P (WithLp.toLp 2 ![0, c, 0])) {a : EuclideanSpace ℝ (Fin 3)}
    (ha : a ≠ 0) :
    ∃ U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ U ∧
      Function.Periodic U (WithLp.toLp 2 ![c, 0, 0]) ∧
      Function.Periodic U (WithLp.toLp 2 ![0, c, 0]) ∧ (∀ q, U q ≠ 0) ∧
      (∀ q, |q 2| ≤ 1 → U q = frameComponents he P q (EuclideanSpace.single 2 1)) ∧
      ∀ q, 2 ≤ |q 2| → U q = a := by
  let S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z => WithLp.toLp 2 ![z.1, z.2, 0]
  have hS : ContDiff ℝ ∞ S := contDiff_piLp' 2 fun k => by
    fin_cases k
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  have hS0 (z : ℝ × ℝ) : S (z + (c, 0)) = S z + WithLp.toLp 2 ![c, 0, 0] := by
    ext k
    fin_cases k <;> simp [S]
  have hS1 (z : ℝ × ℝ) : S (z + (0, c)) = S z + WithLp.toLp 2 ![0, c, 0] := by
    ext k
    fin_cases k <;> simp [S]
  obtain ⟨h, hh, hp0, hp1, hne, hv, ha'⟩ := exists_homotopy_of_linearIndependent
    (v := fun z => frameComponents he P (S z) (EuclideanSpace.single 2 1))
    (w := fun z => frameComponents he P (S z) (EuclideanSpace.single 0 1))
    ((contDiff_frameComponents he hP _).comp hS) ((contDiff_frameComponents he hP _).comp hS) hc
    (fun z => by simpa only [hS0] using periodic_frameComponents he hP h0 _ (S z))
    (fun z => by simpa only [hS1] using periodic_frameComponents he hP h1 _ (S z))
    (fun z => by simpa only [hS0] using periodic_frameComponents he hP h0 _ (S z))
    (fun z => by simpa only [hS1] using periodic_frameComponents he hP h1 _ (S z))
    (fun z => LinearIndependent.pair_iff.2 fun s t hst => by
      rw [← map_smul, ← map_smul, ← map_add, map_eq_zero_iff _
        (injective_frameComponents he (hinj (S z)))] at hst
      exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hst,
        by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hst⟩) ha
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (2 - s ^ 2)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2))
  let σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    WithLp.toLp 2 ![q 0, q 1, q 2 * χ (q 2)]
  have hk (k : Fin 3) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k :=
    contDiff_piLp_apply 2
  have hσ : ContDiff ℝ ∞ σ := contDiff_piLp' 2 fun k => by
    fin_cases k
    · exact hk 0
    · exact hk 1
    · exact (hk 2).mul (hχ.comp (hk 2))
  have hlow {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 ^ 2 ≤ 2) :
      h (q 2 ^ 2 - 2, (q 0, q 1)) =
        frameComponents he P (S (q 0, q 1)) (EuclideanSpace.single 2 1) :=
    hv _ (by linarith) _
  have hhigh {q : EuclideanSpace ℝ (Fin 3)} (hq : 2 ≤ q 2 ^ 2) : σ q = S (q 0, q 1) := by
    have h2 : χ (q 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [σ, S, h2, mul_zero]
  refine ⟨fun q => h (q 2 ^ 2 - 2, (q 0, q 1)) +
    (frameComponents he P (σ q) (EuclideanSpace.single 2 1) -
      frameComponents he P (S (q 0, q 1)) (EuclideanSpace.single 2 1)),
    (hh.comp ((((hk 2).pow 2).sub contDiff_const).prodMk ((hk 0).prodMk (hk 1)))).add
      (((contDiff_frameComponents he hP _).comp hσ).sub
        ((contDiff_frameComponents he hP _).comp (hS.comp ((hk 0).prodMk (hk 1))))), fun q => ?_,
    fun q => ?_, fun q => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · have h2 : σ (q + WithLp.toLp 2 ![c, 0, 0]) = σ q + WithLp.toLp 2 ![c, 0, 0] := by
      ext k
      fin_cases k <;> simp [σ]
    have h3 := hp0 (q 2 ^ 2 - 2, (q 0, q 1))
    have h4 := hS0 (q 0, q 1)
    simp only [Prod.mk_add_mk, add_zero] at h3 h4
    simp [h2, h3, h4, periodic_frameComponents he hP h0 _ _]
  · have h2 : σ (q + WithLp.toLp 2 ![0, c, 0]) = σ q + WithLp.toLp 2 ![0, c, 0] := by
      ext k
      fin_cases k <;> simp [σ]
    have h3 := hp1 (q 2 ^ 2 - 2, (q 0, q 1))
    have h4 := hS1 (q 0, q 1)
    simp only [Prod.mk_add_mk, add_zero] at h3 h4
    simp [h2, h3, h4, periodic_frameComponents he hP h1 _ _]
  · beta_reduce
    rcases le_total (q 2 ^ 2) 2 with h2 | h2
    · rw [hlow h2, add_sub_cancel, Ne, map_eq_zero_iff _ (injective_frameComponents he (hinj _))]
      simp
    · rw [hhigh h2, sub_self, add_zero]
      exact hne _
  · have h2 := (sq_le_one_iff_abs_le_one _).2 hq
    have h3 : χ (q 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h4 : σ q = q := by
      ext k
      fin_cases k <;> simp [σ, h3]
    beta_reduce
    rw [hlow (h2.trans one_le_two), add_sub_cancel, h4]
  · have h2 : 4 ≤ q 2 ^ 2 := by nlinarith [sq_abs (q 2)]
    beta_reduce
    rw [hhigh (by linarith), sub_self, add_zero, ha' _ (by linarith)]

/-- The angles and the height fill the torus times the line. -/
theorem surjective_torusCoord : Function.Surjective torusCoord := fun ⟨⟨z, w⟩, s⟩ => by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  obtain ⟨y, rfl⟩ := Circle.exp_surjective w
  exact ⟨WithLp.toLp 2 ![x, y, s], rfl⟩

/-- **Periodic functions** of the angles and the height are functions on the torus times the
line. -/
theorem exists_comp_torusCoord {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : EuclideanSpace ℝ (Fin 3) → V} (hU : ContDiff ℝ ∞ U)
    (h0 : Function.Periodic U (WithLp.toLp 2 ![2 * Real.pi, 0, 0]))
    (h1 : Function.Periodic U (WithLp.toLp 2 ![0, 2 * Real.pi, 0])) :
    ∃ W : TorusLine → V, ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ W ∧
      ∀ q, W (torusCoord q) = U q := by
  have hinv {q q' : EuclideanSpace ℝ (Fin 3)} (h : torusCoord q = torusCoord q') : U q = U q' := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg (fun p : TorusLine => p.1.1) h)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg (fun p : TorusLine => p.1.2) h)
    rw [← h0.zsmul m q', ← h1.zsmul n (q' + _)]
    congr 1
    ext k
    fin_cases k
    · simp [hm]
    · simp [hn]
    · simpa [torusCoord] using congrArg Prod.snd h
  refine ⟨U ∘ Function.surjInv surjective_torusCoord, fun p => ?_,
    fun q => hinv (Function.surjInv_eq surjective_torusCoord _)⟩
  obtain ⟨q, rfl⟩ := surjective_torusCoord p
  have hd := isLocalDiffeomorph_torusCoord q
  refine (hU.contMDiff.contMDiffAt.comp _ hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source] with w hw
  exact hinv ((Function.surjInv_eq surjective_torusCoord _).trans
    (hd.localInverse_right_inv hw).symm)

/-- **The height of a collar, straightened**, on the torus times the line. -/
theorem exists_torusComponents {c : TorusLine → Y}
    (hc : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    ∃ W : TorusLine → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ W ∧ (∀ p, W p ≠ 0) ∧
      (∀ q, |q 2| ≤ 1 → W (torusCoord q) =
        frameComponents he (c ∘ torusCoord) q (EuclideanSpace.single 2 1)) ∧
      ∀ p, 2 ≤ |p.2| → W p = a := by
  have hP : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (c ∘ torusCoord) := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_torusCoord q) (hc _)
  obtain ⟨U, hU, h0, h1, hne, hU1, hUa⟩ := exists_collarComponents he hP.contMDiff
    (fun q => ((hP q).mfderivToContinuousLinearEquiv (by simp)).injective) Real.two_pi_pos
    (fun q => congrArg c (by simp [torusCoord, Circle.exp_add]))
    (fun q => congrArg c (by simp [torusCoord, Circle.exp_add])) ha
  obtain ⟨W, hW, hWU⟩ := exists_comp_torusCoord hU h0 h1
  refine ⟨W, hW, fun p => ?_, fun q hq => (hWU q).trans (hU1 q hq), fun p hp => ?_⟩
  · obtain ⟨q, rfl⟩ := surjective_torusCoord p
    exact (hWU q).trans_ne (hne q)
  · obtain ⟨q, rfl⟩ := surjective_torusCoord p
    exact (hWU q).trans (hUa q hp)

end FurtherProofs
