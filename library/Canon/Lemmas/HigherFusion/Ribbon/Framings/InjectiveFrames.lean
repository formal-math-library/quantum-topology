import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentLifts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.InjectiveFactor
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Rank
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Unfolded

/-!
# Framings from solid framings without folds

A solid framing may fold the tangent spaces of the manifolds at their walls, and over the faces
towards lower strata it may have the rank two.  If it has no folds it is a continuous injection of
the tangent spaces up to linear maps of `ℝ³` with a determinant that is not negative, not only near
every point but on every unzip.

## Main results

* `HigherFusion.WalledBundle.SolidFraming.IsUnfolded.exists_isFraming`
-/

open Set Filter Topology
open scoped Matrix ContDiff

noncomputable section

namespace HigherFusion

namespace WalledFamily

variable {Q : ParameterSpace} {W : WalledFamily Q} {B : Set Q.Point} {w₀ : Q.Points W.dim}
  {φ : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ}

/-- A map of the tangent vectors is continuous in terms of continuous columns. -/
theorem IsTangentMap.continuousWithinAt_mul (hφ : W.IsTangentMap φ) (hw₀ : w₀ ∈ W.space)
    {A : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ}
    (hA : ∀ w v, (w, v) ∈ W.tangents → φ (w, v) = A w *ᵥ v) {d : ℕ}
    {D : Q.Points W.dim → Matrix (Fin W.dim) (Fin d) ℝ} (hD : ContinuousAt D w₀)
    (hT : ∀ᶠ w in 𝓝[W.space] w₀, range (D w *ᵥ ·) =
      tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1) :
    ContinuousWithinAt (fun w => A w * D w) W.space w₀ := by
  have hmem (v : Fin d → ℝ) : ∀ᶠ w in 𝓝[W.space] w₀, (w, D w *ᵥ v) ∈ W.tangents := by
    filter_upwards [hT, eventually_mem_nhdsWithin] with w hw hwS
    exact ⟨hwS, hw.le ⟨v, rfl⟩⟩
  refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_
  have e : ∀ᶠ w in 𝓝[W.space] w₀, (A w * D w) i j = φ (w, D w *ᵥ Pi.single j 1) i := by
    filter_upwards [hmem (Pi.single j 1)] with w hw
    rw [hA _ _ hw, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ e (e.self_of_nhdsWithin hw₀)
  have hv : ContinuousAt (fun w => D w *ᵥ Pi.single j 1) w₀ :=
    (continuous_id.matrix_mulVec continuous_const).continuousAt.comp hD
  have ht : Tendsto (fun w => (w, D w *ᵥ Pi.single j 1)) (𝓝[W.space] w₀)
      (𝓝[W.tangents] (w₀, D w₀ *ᵥ Pi.single j 1)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_id.prodMk hv).continuousWithinAt, hmem _⟩
  have hc : ContinuousWithinAt (fun w => φ (w, D w *ᵥ Pi.single j 1)) W.space w₀ :=
    (hφ.continuousOn _ ((hmem (Pi.single j 1)).self_of_nhdsWithin hw₀)).tendsto.comp ht
  exact continuousWithinAt_pi.1 hc i

/-- **A map of the tangent vectors without folds is a framing up to matrices** whose determinants
are not negative, if it has the rank two at least everywhere and is injective on the tangent spaces
at the points of a dense set. -/
theorem IsManifold.exists_isFraming (hW : W.IsManifold B) (hφ : W.IsTangentMap φ)
    (hu : ∀ w ∈ W.space, W.IsUnfoldedAt φ w)
    (hc : ∀ w ∈ W.space, ∃ v ∈ tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1,
      ∃ v' ∈ tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1, φ (w, v) ⨯₃ φ (w, v') ≠ 0)
    (hd : W.space ⊆ closure {w ∈ W.space |
      InjOn (fun v => φ (w, v)) (tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1)}) :
    ∃ ψ, W.IsFraming ψ ∧ ∀ w ∈ W.space, ∃ a : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ a.det ∧
      ∀ v, (w, v) ∈ W.tangents → φ (w, v) = a *ᵥ (ψ w *ᵥ v) := by
  choose A hA using hφ.exists_matrix
  obtain ⟨p, -, hp⟩ := hW.exists_projection
  obtain ⟨ψ, hψ, hψ0, h⟩ := exists_isInjectiveFactor (A := A) (p := p)
    (T := fun w => tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1)
    (hd.trans (closure_mono fun w hw => ⟨hw.1, hw.2.congr fun v hv => hA w v ⟨hw.1, hv⟩⟩))
    fun w₀ hw₀ => by
      obtain ⟨d, hd, D, hD, hDT⟩ := hW.exists_tangentMatrix hw₀
      have hm := hφ.continuousWithinAt_mul hw₀ hA hD (hDT.mono fun _ h => h.2)
      have h₀ := hDT.self_of_nhdsWithin hw₀
      obtain ⟨u, u', hu'⟩ : ∃ u u' : Fin d → ℝ,
          ((A w₀ * D w₀) *ᵥ u) ⨯₃ ((A w₀ * D w₀) *ᵥ u') ≠ 0 := by
        obtain ⟨v, hv, v', hv', h⟩ := hc w₀ hw₀
        obtain ⟨u, rfl⟩ := h₀.2.ge hv
        obtain ⟨u', rfl⟩ := h₀.2.ge hv'
        refine ⟨u, u', ?_⟩
        rwa [hA w₀ (D w₀ *ᵥ u) ⟨hw₀, hv⟩, hA w₀ (D w₀ *ᵥ u') ⟨hw₀, hv'⟩, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec] at h
      rcases hd with rfl | rfl
      · obtain ⟨ψ, hψ, h⟩ := exists_tendsto_openedMap_plane hp hw₀ hD.continuousWithinAt hm
          hDT (injective_of_cross_ne_zero hu')
        exact ⟨ψ, hψ.mono_left (nhdsWithin_mono _ (sep_subset _ _)), h⟩
      obtain ⟨O, hO, ψ, hψ, h⟩ := hu w₀ hw₀
      have hwO : w₀ ∈ W.space ∩ O := ⟨hw₀, mem_of_mem_nhds hO⟩
      have hN : (ψ w₀ * D w₀).det ≠ 0 := fun h' => by
        obtain ⟨v, hv, h'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h'
        rw [← Matrix.mulVec_mulVec] at h'
        exact hv (h₀.1 (((h w₀ hwO).1 (h₀.2.le ⟨v, rfl⟩) (h₀.2.le ⟨0, Matrix.mulVec_zero _⟩)
          (h'.trans (Matrix.mulVec_zero _).symm)).trans (Matrix.mulVec_zero _).symm))
      obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < s * (ψ w₀ * D w₀).det := by
        rcases hN.lt_or_gt with h' | h'
        exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, one_mul 1, by linarith⟩]
      have hs'' : ∀ᶠ w in 𝓝[W.space] w₀, 0 < s * (ψ w * D w).det :=
        (continuousWithinAt_const.fun_mul
          (continuous_id.matrix_det.continuousAt.comp_continuousWithinAt
            (continuousWithinAt_mul ((continuousWithinAt_inter hO).1 (hψ w₀ hwO))
              hD.continuousWithinAt))).tendsto.eventually_const_lt hs'
      refine exists_tendsto_openedMap_space hp hw₀ hD.continuousWithinAt hm hDT hs ?_ fun h' =>
        hu' ?_
      · filter_upwards [hs'', hDT, eventually_mem_nhdsWithin, nhdsWithin_le_nhds hO]
          with w h1 h2 hw hwO
        obtain ⟨-, a, ha, hφa⟩ := h w ⟨hw, hwO⟩
        have e : A w * D w = a * (ψ w * D w) := by
          refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
          have hv : (w, D w *ᵥ v) ∈ W.tangents := ⟨hw, h2.2.le ⟨v, rfl⟩⟩
          rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hA _ _ hv,
            hφa _ hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [e, Matrix.det_mul, mul_left_comm]
        exact mul_nonneg ha h1.le
      · rw [← adjugate_transpose_mulVec_cross, h', Matrix.transpose_zero, Matrix.zero_mulVec]
  exact ⟨ψ, ⟨hψ, fun w hw => (h w hw).injOn, hψ0⟩, fun w hw => (h w hw).exists_matrix.imp
    fun a ha => ⟨ha.1, fun v hv => (hA w v hv).trans (ha.2 v hv.2)⟩⟩

end WalledFamily

/-- **A solid framing without folds is an injection of the tangent spaces** of the manifolds, up to
linear maps of `ℝ³` with a determinant that is not negative. -/
theorem WalledBundle.SolidFraming.IsUnfolded.exists_isFraming {P : ParameterSpace} {n : ℕ}
    {B : WalledBundle P n} {F : B.SolidFraming} (hF : F.IsUnfolded) (j : Fin (n + 1)) :
    ∃ ψ, (B.unzip j).IsFraming ψ ∧ ∀ w ∈ (B.unzip j).space, ∃ a : Matrix (Fin 3) (Fin 3) ℝ,
      0 ≤ a.det ∧ ∀ v, (w, v) ∈ (B.unzip j).tangents → F.map j (w, v) = a *ᵥ (ψ w *ᵥ v) :=
  (B.isManifold j).exists_isFraming (F.isTangentMap j) (hF j)
    (fun _ hw => F.exists_cross_ne_zero j hw) (F.space_subset_closure j)

end HigherFusion

end
