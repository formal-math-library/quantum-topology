/-
Moves of a thickened surface along its vertical lines.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Moves
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Slide
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.LocallyConstant

/-!
# Vertical moves

Let `ρ` be a function on a surface `F` with compact superlevel sets.  Sets inside the rounded
product `{(x, t) | t² ≤ ρ x}` are moved along the vertical lines of `F × ℝ`, while what lies at
height zero stays: compact sets are lowered, and parallel copies of a set get other levels.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_vertical_diffeomorph`: functions which increase along the
  vertical lines give diffeomorphisms.
* `FurtherTheorems.GraphLikeBasis.exists_lowering`: heights are multiplied by a number up to one.
* `FurtherTheorems.GraphLikeBasis.isMoved_levels`: copies of disjoint compact sets get other levels.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- An orientation of `F × ℝ` is constant along the vertical lines. -/
private theorem Orientation.toFun_vertical (o : Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) (x : F)
    (s t : ℝ) : o.toFun (x, s) = o.toFun (x, t) := by
  have : IsManifold ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 (F × ℝ) := IsManifold.of_le (n := ∞) (by simp)
  have hrefl : ∀ w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))),
      _root_.Orientation.map _ (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) w = w :=
    fun w => by rw [_root_.Orientation.map_refl, Equiv.refl_apply]
  refine isPreconnected_univ.induction₂ (fun s t : ℝ => o.toFun (x, s) = o.toFun (x, t))
    (fun s _ => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (mem_univ s)
    (mem_univ t)
  rw [nhdsWithin_univ]
  have hc : ContinuousAt (fun t : ℝ => (x, t)) s := by fun_prop
  filter_upwards [hc.eventually (o.locally_const (x, s))] with t ht
  obtain ⟨B, hB, hBo⟩ := ht
  have hx : ∀ v, tangentCoordChange ((𝓡 2).prod 𝓘(ℝ, ℝ)) (x, t) (x, t) (x, t) v = v := fun v =>
    tangentCoordChange_self (mem_extChartAt_source (x, t))
  obtain rfl : B = LinearEquiv.refl ℝ _ := LinearEquiv.ext fun v => (hB v).trans (hx v)
  exact hBo.symm.trans (hrefl (o.toFun (x, t)))

/-- A map of `F × ℝ` which keeps the vertical lines preserves the orientation where its differential
has positive determinant. -/
private theorem Orientation.PreservesAt.of_vertical
    (o : Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) {θ : F × ℝ → ℝ} {q : F × ℝ}
    {L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ}
    (hL : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun q => (q.1, θ q)) q L)
    (A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hA : ∀ v, A v = L v)
    (hdet : 0 < LinearMap.det
      (A : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ))) :
    o.PreservesAt o (fun q => (q.1, θ q)) q := by
  have : IsManifold ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 (F × ℝ) := IsManifold.of_le (n := ∞) (by simp)
  have hc := Orientation.toFun_vertical o q.1 (θ q) q.2
  have h0 : CarriesOrientation (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (E' := EuclideanSpace ℝ (Fin 2) × ℝ) (o.toFun q) (o.toFun q)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (id : F × ℝ → F × ℝ) q) :=
    Manifold.Orientation.preservesAt_id o q
  have hid : ∀ w : EuclideanSpace ℝ (Fin 2) × ℝ,
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (id : F × ℝ → F × ℝ) q w = w := fun w =>
    congrArg (fun M : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => M w)
      (hasMFDerivAt_id q).mfderiv
  exact CarriesOrientation.of_conj (E := EuclideanSpace ℝ (Fin 2) × ℝ)
    (E' := EuclideanSpace ℝ (Fin 2) × ℝ) A (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))
    (by exact (_root_.Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2 hdet)
    (by rw [_root_.Orientation.map_refl]; exact hc) h0
    (fun v => (hid (A v)).trans ((hA v).trans (congrArg
      (fun M : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => M v)
      hL.mfderiv).symm))

end Manifold

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The differential of a map of `F × ℝ` which keeps the vertical lines. -/
private theorem exists_hasMFDerivAt_vertical {θ : F × ℝ → ℝ} {q : F × ℝ}
    (hθ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) θ q) {d : ℝ}
    (hdq : HasDerivAt (fun s => θ (q.1, s)) d q.2) :
    ∃ D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ, D (0, 1) = d ∧
      HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun q => (q.1, θ q)) q
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod D) := by
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ,
      HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) θ q D := ⟨_, hθ.hasMFDerivAt⟩
  have h1 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun q => (q.1, θ q)) q
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod D) :=
    (hasMFDerivAt_fst q).prodMk hD
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (q.1, s)) q.2
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2)
  have h3 : HasFDerivAt (fun s : ℝ => θ (q.1, s))
      (D.comp ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ))) q.2 :=
    (HasMFDerivAt.comp q.2 (show HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) θ (q.1, q.2) D from
      hD) h2).hasFDerivAt
  have h4 : D (0, 1) = d := by
    simpa using DFunLike.congr_fun (h3.unique hdq.hasFDerivAt) (1 : ℝ)
  exact ⟨D, h4, h1⟩

/-- The differential of a map of `F × ℝ` which keeps the vertical lines is bijective where the map
increases along them. -/
theorem bijective_mfderiv_vertical {θ : F × ℝ → ℝ} {q : F × ℝ}
    (hθ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) θ q) {d : ℝ} (hd : d ≠ 0)
    (hdq : HasDerivAt (fun s => θ (q.1, s)) d q.2) :
    Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun q => (q.1, θ q)) q) := by
  obtain ⟨D, h4, h1⟩ := exists_hasMFDerivAt_vertical hθ hdq
  have hinj : Injective ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod D) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h5, h6⟩ := Prod.mk.inj hv
    obtain ⟨w, s⟩ := v
    obtain rfl : w = 0 := h5
    have h7 : D (0, s) = s * d := by
      rw [← h4, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact Prod.ext rfl ((mul_eq_zero.1 (h7.symm.trans h6)).resolve_right hd)
  have hb : Bijective ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod D) :=
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod D).toLinearMap)).1 hinj⟩
  rw [h1.mfderiv]
  exact hb

/-- A linear map which keeps the vertical lines and increases along them is a square, so its
determinant is positive. -/
private theorem det_vertical_pos {D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ} (hD : 0 < D (0, 1))
    (A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hA : ∀ v, A v = (v.1, D v)) :
    0 < LinearMap.det
      (A : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r * r = D (0, 1) :=
    ⟨Real.sqrt (D (0, 1)), Real.sqrt_nonneg _, Real.mul_self_sqrt hD.le⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (1 + r) * c = 1 :=
    ⟨(1 + r)⁻¹, mul_inv_cancel₀ (by linarith : (0 : ℝ) < 1 + r).ne'⟩
  have hDv : ∀ (w : EuclideanSpace ℝ (Fin 2)) (s : ℝ), D (w, s) = D (w, 0) + s * D (0, 1) :=
    fun w s => by
    have h : ((w, s) : EuclideanSpace ℝ (Fin 2) × ℝ) = (w, 0) + s • (0, 1) := by simp
    rw [h, map_add, map_smul, smul_eq_mul]
  let S : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
      (c • (D.toLinearMap ∘ₗ LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ ∘ₗ
        LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) +
        r • LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  have hS : (A : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)) = S * S :=
    LinearMap.ext fun ⟨w, s⟩ => by
    refine (hA (w, s)).trans (Prod.ext rfl ?_)
    show D (w, s) = c * D (w, 0) + r * (c * D (w, 0) + r * s)
    rw [hDv w s, ← hr]
    linear_combination (-D (w, 0)) * hc
  have h0 := (LinearEquiv.isUnit_det' A).ne_zero
  rw [hS, map_mul] at h0 ⊢
  exact lt_of_le_of_ne (mul_self_nonneg _) h0.symm

variable [IsManifold (𝓡 2) ∞ F]

/-- A map of `F × ℝ` which keeps the vertical lines preserves the orientation where it increases
along them. -/
private theorem preservesAt_vertical (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {θ : F × ℝ → ℝ} {q : F × ℝ} (hθ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) θ q) {d : ℝ}
    (hd : 0 < d) (hdq : HasDerivAt (fun s => θ (q.1, s)) d q.2) :
    o.PreservesAt o (fun q => (q.1, θ q)) q := by
  obtain ⟨D, h4, h1⟩ := exists_hasMFDerivAt_vertical hθ hdq
  have hb : Bijective ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod D) := by
    have h2 := bijective_mfderiv_vertical hθ hd.ne' hdq
    rw [h1.mfderiv] at h2
    exact h2
  exact Manifold.Orientation.PreservesAt.of_vertical o h1 (LinearEquiv.ofBijective
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod D).toLinearMap hb)
    (fun _ => rfl) (det_vertical_pos (D := D) (by rw [h4]; exact hd) _ fun _ => rfl)

/-- **A vertical diffeomorphism.**  A function which increases along the vertical lines of `F × ℝ`
and is the height off a compact set gives a diffeomorphism along the lines, and it preserves the
orientations. -/
theorem exists_vertical_diffeomorph (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {θ : F × ℝ → ℝ} (hθ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ θ)
    (hd : ∀ x t, ∃ d, 0 < d ∧ HasDerivAt (fun s => θ (x, s)) d t) {K : Set (F × ℝ)}
    (hK : IsCompact K) (hfix : ∀ q ∉ K, θ q = q.2) :
    ∃ Θ : (F × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ), o.Preserves o Θ ∧
      ∀ q, Θ q = (q.1, θ q) := by
  have : IsManifold ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 (F × ℝ) := IsManifold.of_le (n := ∞) (by simp)
  -- the straight family from the identity to the map
  let c : ℝ → ℝ := Real.smoothTransition
  let φ : ℝ → F × ℝ → F × ℝ := fun u q => (q.1, q.2 + c u * (θ q - q.2))
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × F × ℝ => φ p.1 p.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk ((contMDiff_snd.comp contMDiff_snd).add
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
        ((hθ.comp contMDiff_snd).sub (contMDiff_snd.comp contMDiff_snd))))
  have hφu : ∀ u, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (φ u) := fun u =>
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hdφ : ∀ u (q : F × ℝ), ∃ d, 0 < d ∧ HasDerivAt (fun s => (φ u (q.1, s)).2) d q.2 :=
    fun u q => by
    obtain ⟨d, hd, hdq⟩ := hd q.1 q.2
    refine ⟨1 + c u * (d - 1), ?_, (hasDerivAt_id q.2).add
      ((hdq.sub (hasDerivAt_id q.2)).const_mul (c u))⟩
    have h0 : 0 ≤ c u := Real.smoothTransition.nonneg u
    have h1 : c u ≤ 1 := Real.smoothTransition.le_one u
    rcases le_or_gt 1 d with h | h <;> nlinarith
  have hbij : ∀ u q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (φ u) q) :=
    fun u q => by
    obtain ⟨d, hd, hdq⟩ := hdφ u q
    exact bijective_mfderiv_vertical ((contMDiff_snd.comp (hφu u)).mdifferentiable (by simp) q)
      hd.ne' hdq
  have h1 : φ 1 = fun q => (q.1, θ q) := funext fun q => by
    simp [φ, c, Real.smoothTransition.one]
  -- the end of the family is a diffeomorphism
  have hmono : ∀ x, StrictMono fun t => θ (x, t) := fun x => strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, hdt⟩ := hd x t
    rwa [hdt.deriv]
  have hinj : Injective (φ 1) := by
    rw [h1]
    rintro ⟨x, t⟩ ⟨y, s⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    rw [(hmono x).injective h2]
  have hsurj : Surjective (φ 1) := by
    rw [h1]
    rintro ⟨x, t⟩
    obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
    have hout : ∀ s, R < |s| → θ (x, s) = s := fun s hs => hfix (x, s) fun h =>
      hs.not_ge (hR s ⟨_, h, rfl⟩)
    have hcont : Continuous fun s => θ (x, s) := hθ.continuous.comp (Continuous.prodMk_right x)
    obtain ⟨s, hs⟩ := hcont.surjective
      (tendsto_id.congr' ((eventually_gt_atTop (max R 0)).mono fun s hs =>
        (hout s (by rw [abs_of_pos ((le_max_right _ _).trans_lt hs)]
                    exact (le_max_left _ _).trans_lt hs)).symm))
      (tendsto_id.congr' ((eventually_lt_atBot (min (-R) 0)).mono fun s hs =>
        (hout s (by rw [abs_of_neg (hs.trans_le (min_le_right _ _))]
                    linarith [hs.trans_le (min_le_left (-R) 0)])).symm)) t
    exact ⟨(x, s), Prod.ext rfl hs⟩
  have hld : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (φ 1) := fun q =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hφu 1 y) (hbij 1 q)
  refine ⟨hld.diffeomorphOfBijective ⟨hinj, hsurj⟩, fun q => ?_, fun q => congrFun h1 q⟩
  obtain ⟨d, hd, hdq⟩ := hd q.1 q.2
  have h2 := preservesAt_vertical o (hθ.mdifferentiable (by simp) q) hd hdq
  rw [← h1] at h2
  exact h2

variable {ρ : F → ℝ}

/-- **Lowering.**  Inside the rounded product the heights over a compact set can be multiplied by a
number up to one; the points at height zero stay. -/
theorem exists_lowering (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hc : ∀ c, IsCompact {x | c ≤ ρ x}) {B : Set (F × ℝ)}
    (hB : IsCompact B) (hBO : B ⊆ {q | q.2 ^ 2 < ρ q.1}) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ (K : Set (F × ℝ)) (Θ : (F × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ)),
      IsCompact K ∧ K ⊆ {q | q.2 ^ 2 < ρ q.1} ∧ o.Preserves o Θ ∧ (∀ q ∉ K, Θ q = q) ∧
      (∀ q ∈ B, Θ q = (q.1, c * q.2)) ∧ ∀ x, Θ (x, 0) = (x, 0) := by
  obtain ⟨δ, hδ, hδB⟩ := hB.exists_forall_le' (f := fun q : F × ℝ => ρ q.1 - q.2 ^ 2) (a := 0)
    (contMDiff_sub_sq hρ).continuous.continuousOn fun q hq => sub_pos.2 (hBO hq)
  let g : F × ℝ → ℝ := fun q => Real.smoothTransition ((δ - (ρ q.1 - q.2 ^ 2)) / (δ / 2))
  have hg : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id |>.div_const _)).contMDiff.comp (contMDiff_sub_sq hρ)
  have hK := isCompact_le_sub_sq hρ.continuous hc (δ / 2)
  have hfix : ∀ q ∉ {q : F × ℝ | δ / 2 ≤ ρ q.1 - q.2 ^ 2}, q.2 * (c + (1 - c) * g q) = q.2 :=
    fun q hq => by
    have h0 : ρ q.1 - q.2 ^ 2 < δ / 2 := not_le.1 hq
    have h1 : g q = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (half_pos hδ)).2 (by linarith))
    rw [h1]
    ring
  have hd : ∀ x t, ∃ d, 0 < d ∧
      HasDerivAt (fun s => (s : ℝ) * (c + (1 - c) * g (x, s))) d t := fun x t => by
    have h1 : HasDerivAt (fun s : ℝ => (δ - (ρ x - s ^ 2)) / (δ / 2)) (2 * t / (δ / 2)) t := by
      have := (((hasDerivAt_pow 2 t).const_sub (ρ x)).const_sub δ).div_const (δ / 2)
      simpa using this
    have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      ((δ - (ρ x - t ^ 2)) / (δ / 2))).hasDerivAt.comp t h1
    have h3 : 0 ≤ deriv Real.smoothTransition ((δ - (ρ x - t ^ 2)) / (δ / 2)) :=
      Real.smoothTransition.monotone.deriv_nonneg
    refine ⟨_, ?_, (hasDerivAt_id t).mul ((h2.const_mul (1 - c)).const_add c)⟩
    have h4 : 0 ≤ g (x, t) := Real.smoothTransition.nonneg _
    have h5 : 0 ≤ id t * ((1 - c) * (deriv Real.smoothTransition
        ((δ - (ρ x - t ^ 2)) / (δ / 2)) * (2 * t / (δ / 2)))) := by
      have h6 : id t * ((1 - c) * (deriv Real.smoothTransition
          ((δ - (ρ x - t ^ 2)) / (δ / 2)) * (2 * t / (δ / 2)))) =
          (1 - c) * deriv Real.smoothTransition ((δ - (ρ x - t ^ 2)) / (δ / 2)) *
            (t ^ 2 * (2 / (δ / 2))) := by
        simp only [id]
        ring
      rw [h6]
      exact mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) h3) (by positivity)
    have h7 : 0 ≤ (1 - c) * g (x, t) := mul_nonneg (sub_nonneg.2 hc1) h4
    have h8 : (1 : ℝ) * (c + (1 - c) * g (x, t)) = c + (1 - c) * g (x, t) := one_mul _
    exact add_pos_of_pos_of_nonneg (h8 ▸ by linarith) h5
  obtain ⟨Θ, hΘo, hΘ⟩ := exists_vertical_diffeomorph o
    (contMDiff_snd.mul (contMDiff_const.add (contMDiff_const.mul hg))) hd hK hfix
  refine ⟨_, Θ, hK, fun q hq => sub_pos.1 ((half_pos hδ).trans_le hq), hΘo, fun q hq => ?_,
    fun q hq => ?_, fun x => ?_⟩
  · rw [hΘ]
    exact Prod.ext rfl (hfix q hq)
  · have h1 : g q = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hδB q hq)) (half_pos hδ).le)
    rw [hΘ]
    refine Prod.ext rfl ?_
    show q.2 * (c + (1 - c) * g q) = c * q.2
    rw [h1, mul_zero, add_zero, mul_comm]
  · rw [hΘ]
    exact Prod.ext rfl (zero_mul _)

/-- An increasing diffeomorphism of the line, the identity off `(0, h)`, carries a finite subset of
`(0, h)` to any other with as many elements. -/
theorem exists_increasing_image {h : ℝ} (hh : 0 < h) {L L' : Finset ℝ} (hL : ∀ t ∈ L, 0 < t ∧ t < h)
    (hL' : ∀ t ∈ L', 0 < t ∧ t < h) (hc : L.card = L'.card) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t, t ≤ 0 → f t = t) ∧
      (∀ t, h ≤ t → f t = t) ∧ f '' L = L' := by
  let e : L ≃o L' := (L.orderIsoOfFin rfl).symm.trans (L'.orderIsoOfFin hc.symm)
  let b : ℝ → ℝ := fun t => if ht : t ∈ L then e ⟨t, ht⟩ else 0
  have hb : ∀ t (ht : t ∈ L), b t = e ⟨t, ht⟩ := fun t ht => dif_pos ht
  obtain ⟨f, hf, hf', hf0, hfh, hfL⟩ := FurtherNotions.PlanarIsotopy.exists_increasing_germs hh L
    (fun a t => t + (b a - a)) hL (fun a _ => contDiff_id.add contDiff_const)
    (fun a _ t => by simp) (fun a ha => by
      simp only [add_sub_cancel, hb a ha]
      exact hL' _ (e ⟨a, ha⟩).2) fun x hx y hy hxy => by
      simp only [add_sub_cancel, hb x hx, hb y hy]
      exact e.strictMono hxy
  have hfb : ∀ t ∈ L, f t = b t := fun t ht => by
    rw [(hfL t ht).self_of_nhds, add_sub_cancel]
  refine ⟨f, hf, hf', hf0, hfh, ?_⟩
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [hfb s hs, hb s hs]
    exact (e ⟨s, hs⟩).2
  · intro ht
    refine ⟨e.symm ⟨t, ht⟩, (e.symm ⟨t, ht⟩).2, ?_⟩
    rw [hfb _ (e.symm ⟨t, ht⟩).2, hb _ (e.symm ⟨t, ht⟩).2]
    simp

variable [T2Space F]

/-- **A column is moved along its vertical lines**, inside the rounded product, while the points
over a closed set off the column stay, and so do those which are not above height zero. -/
theorem exists_columnMove (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hc : ∀ c, IsCompact {x | c ≤ ρ x}) {h : ℝ} {D C : Set F}
    (hD : IsCompact D) (hC : IsClosed C) (hDC : Disjoint C D) (hDh : ∀ x ∈ D, h ^ 2 < ρ x)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t) (hf0 : ∀ t, t ≤ 0 → f t = t)
    (hfh : ∀ t, h ≤ t → f t = t) :
    ∃ (K : Set (F × ℝ)) (Θ : (F × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ)),
      IsCompact K ∧ K ⊆ {q | q.2 ^ 2 < ρ q.1} ∧ o.Preserves o Θ ∧ (∀ q ∉ K, Θ q = q) ∧
      (∀ x ∈ D, ∀ t, Θ (x, t) = (x, f t)) ∧ (∀ x ∈ C, ∀ t, Θ (x, t) = (x, t)) ∧
      ∀ x, Θ (x, 0) = (x, 0) := by
  obtain ⟨b, hb, hbD⟩ := hD.exists_forall_le' (f := ρ) (a := h ^ 2) hρ.continuous.continuousOn hDh
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have hσ : SigmaCompactSpace F := ⟨fun n : ℕ => {x | -(n : ℝ) ≤ ρ x}, fun n => hc _,
    eq_univ_of_forall fun x => mem_iUnion.2 ((exists_nat_ge (-ρ x)).imp fun n hn => by
      show -(n : ℝ) ≤ ρ x
      linarith)⟩
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 2)
    (hC.union (isClosed_le hρ.continuous continuous_const : IsClosed {x | ρ x ≤ a})) hD.isClosed
    (hDC.union_left (disjoint_left.2 fun x hx hxD => (hab.trans_le (hbD x hxD)).not_ge hx))
  have hχa : ∀ x, ρ x ≤ a → χ x = 0 := fun x hx => hχ0 (Or.inr hx)
  have hfix : ∀ q ∉ {x | a ≤ ρ x} ×ˢ Icc (0 : ℝ) h, q.2 + χ q.1 * (f q.2 - q.2) = q.2 :=
    fun q hq => by
    rcases lt_or_ge (ρ q.1) a with h1 | h1
    · rw [hχa _ h1.le, zero_mul, add_zero]
    · have h2 : f q.2 = q.2 := by
        rcases lt_or_ge q.2 0 with h3 | h3
        · exact hf0 _ h3.le
        · exact hfh _ (not_lt.1 fun h4 => hq ⟨h1, h3, h4.le⟩)
      rw [h2, sub_self, mul_zero, add_zero]
  have hd : ∀ x t, ∃ d, 0 < d ∧ HasDerivAt (fun s => s + χ x * (f s - s)) d t := fun x t => by
    refine ⟨1 + χ x * (deriv f t - 1), ?_, (hasDerivAt_id t).add
      ((((hf.differentiable (by simp)) t).hasDerivAt.sub (hasDerivAt_id t)).const_mul (χ x))⟩
    obtain ⟨h0, h1⟩ := hχ x
    rcases le_or_gt 1 (deriv f t) with h | h <;> nlinarith [hf' t]
  have hK : IsCompact ({x | a ≤ ρ x} ×ˢ Icc (0 : ℝ) h) := (hc a).prod isCompact_Icc
  obtain ⟨Θ, hΘo, hΘ⟩ := exists_vertical_diffeomorph o
    (contMDiff_snd.add ((χ.contMDiff.comp contMDiff_fst).mul
      ((hf.contMDiff.comp contMDiff_snd).sub contMDiff_snd))) hd hK hfix
  refine ⟨_, Θ, hK, fun q hq => ?_, hΘo, fun q hq => ?_, fun x hx t => ?_, fun x hx t => ?_,
    fun x => ?_⟩
  · exact (pow_le_pow_left₀ hq.2.1 hq.2.2 2).trans_lt (ha.trans_le hq.1)
  · rw [hΘ]
    exact Prod.ext rfl (hfix q hq)
  · rw [hΘ]
    refine Prod.ext rfl ?_
    show t + χ x * (f t - t) = f t
    rw [hχ1 hx]
    simp
  · rw [hΘ]
    refine Prod.ext rfl ?_
    show t + χ x * (f t - t) = t
    rw [hχ0 (Or.inl hx)]
    simp
  · rw [hΘ]
    refine Prod.ext rfl ?_
    show 0 + χ x * (f 0 - 0) = 0
    rw [hf0 0 le_rfl]
    simp

/-- **New levels.**  Disjoint compact sets, each at several levels in `(0, h)`, are moved to as many
other levels in `(0, h)` inside the rounded product, with a set at height zero fixed. -/
theorem isMoved_levels (o : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hc : ∀ c, IsCompact {x | c ≤ ρ x}) {ι : Type*} [Finite ι]
    {B : ι → Set F} (hB : ∀ i, IsCompact (B i)) (hBd : Pairwise (Disjoint on B)) {h : ℝ}
    (hh : 0 < h) (hBh : ∀ i, ∀ x ∈ B i, h ^ 2 < ρ x) {L L' : ι → Finset ℝ}
    (hL : ∀ i, ∀ t ∈ L i, 0 < t ∧ t < h) (hL' : ∀ i, ∀ t ∈ L' i, 0 < t ∧ t < h)
    (hLL' : ∀ i, (L i).card = (L' i).card) {T₀ : Set (F × ℝ)} (hT₀ : T₀ ⊆ univ ×ˢ {0}) :
    IsMoved o {q | q.2 ^ 2 < ρ q.1} (T₀ ∪ ⋃ i, B i ×ˢ (L i : Set ℝ))
      (T₀ ∪ ⋃ i, B i ×ˢ (L' i : Set ℝ)) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, IsMoved o {q | q.2 ^ 2 < ρ q.1} (T₀ ∪ ⋃ i, B i ×ˢ (L i : Set ℝ))
      (T₀ ∪ ⋃ i, B i ×ˢ ((if i ∈ s then L' i else L i : Finset ℝ) : Set ℝ)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using IsMoved.refl o _ _
    | insert a s ha ih =>
      refine ih.trans ?_
      obtain ⟨f, hf, hf', hf0, hfh, hfL⟩ := exists_increasing_image hh (hL a) (hL' a) (hLL' a)
      obtain ⟨K, Θ, hK, hKO, hΘo, hΘK, hΘB, hΘC, hΘ0⟩ := exists_columnMove o hρ hc (hB a)
        (C := ⋃ i ∈ {i | i ≠ a}, B i) ((toFinite _).isClosed_biUnion fun i _ => (hB i).isClosed)
        (disjoint_iUnion₂_left.2 fun i hi => hBd hi) (hBh a) hf hf' hf0 hfh
      refine ⟨K, Θ, hK, hKO, hΘo, hΘK, ?_⟩
      rw [image_union, image_iUnion]
      congr 1
      · refine (image_congr fun q hq => ?_).trans (image_id _)
        obtain ⟨x, t⟩ := q
        obtain rfl : t = 0 := (hT₀ hq).2
        exact hΘ0 x
      · refine iUnion_congr fun i => ?_
        by_cases hi : i = a
        · subst hi
          rw [if_neg ha, if_pos (Finset.mem_insert_self i s), ← hfL]
          ext ⟨x, t⟩
          constructor
          · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, h⟩
            rw [hΘB y hy] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact ⟨hy, r, hr, rfl⟩
          · rintro ⟨hx, r, hr, rfl⟩
            exact ⟨(x, r), ⟨hx, hr⟩, hΘB x hx r⟩
        · have h1 : (i ∈ insert a s) = (i ∈ s) := by simp [Finset.mem_insert, hi]
          simp only [h1]
          refine (image_congr fun q hq => ?_).trans (image_id _)
          exact hΘC q.1 (mem_biUnion (show i ∈ {i | i ≠ a} from hi) hq.1) q.2
  simpa using key Finset.univ

end FurtherTheorems.GraphLikeBasis
