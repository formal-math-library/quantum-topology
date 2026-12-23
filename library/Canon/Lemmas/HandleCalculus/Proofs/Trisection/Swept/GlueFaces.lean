/-
Fields crossing the faces of a trisection with the heights of its pieces.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Glued.SurfaceField
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.LowCharts

/-!
# Crossing the faces

For heights which are near the boundaries of the outer models the height and its negative, and
which on the middle model rise inwards at the face with the first piece and outwards at that with
the last, some field crosses each face off the surface in the positive sense and raises the
heights on both sides; at the surface they have the rates of the sectors.

## Main definitions

* `HandleCalculus.Trisect.HasPieceMaps T k f`: maps of the three models onto the pieces.

## Main results

* `HandleCalculus.Trisect.HasPieceMaps.exists_faceFields`: the fields off the surface.
* `HandleCalculus.Trisect.exists_outer_rate`: the rates of the outer heights at the surface.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]

/-- The maps `f c` carry the models onto the pieces as in the definition of a trisection. -/
structure HasPieceMaps (T : Fin 3 → Set M) (k : Fin 3 → ℕ) (f : Fin 3 → E4 → M) : Prop where
  /-- The maps are continuous. -/
  continuousOn : ∀ c, ContinuousOn (f c) (Trisection.model (k c))
  /-- They are injective. -/
  injOn : ∀ c, InjOn (f c) (Trisection.model (k c))
  /-- The images are the pieces. -/
  image_eq : ∀ c, f c '' Trisection.model (k c) = T c
  /-- Off the surface they are local diffeomorphisms. -/
  isLocalDiffeomorphOn : ∀ c, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (f c)
    (Trisection.model (k c) \ f c ⁻¹' ⋂ d, T d)
  /-- Over the surface they close the straight angle. -/
  corner : ∀ c, ∀ q ∈ Trisection.model (k c), f c q ∈ ⋂ c', T c' →
    ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
      a ⁻¹' Trisection.model (k c) = {x : E4 | 0 ≤ x 3} ∧
      IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f c (a x) = φ (cornerMap c x)

/-- The height and its negative have at the surface the rates of the outer sectors. -/
theorem exists_outer_rate {k : ℕ} {a : E4 → E4} (ha : IsOpenEmbedding a)
    (hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a)
    (hpre : a ⁻¹' Trisection.model k = {x : E4 | 0 ≤ x 3}) {h : E4 → ℝ} :
    (h =ᶠ[𝓝 (a 0)] Model.height k → ∃ μ : ℝ, 0 < μ ∧
      ∀ v, fderiv ℝ (h ∘ a) 0 v = μ * cornerRate 0 ⟨v 2, v 3⟩) ∧
    (h =ᶠ[𝓝 (a 0)] (fun q => -Model.height k q) → ∃ μ : ℝ, 0 < μ ∧
      ∀ v, fderiv ℝ (h ∘ a) 0 v = μ * cornerRate 2 ⟨v 2, v 3⟩) := by
  obtain ⟨μ, hμ, hv⟩ := exists_corner_rate ha hal hpre
  constructor <;> intro he <;> refine ⟨μ, hμ, fun v => ?_⟩ <;>
    rw [(he.comp_tendsto ha.continuous.continuousAt).fderiv_eq]
  · rw [hv v]
    simp [cornerRate]
  · rw [show ((fun q => -Model.height k q) ∘ a) = fun x => -(Model.height k ∘ a) x from rfl,
      fderiv_fun_neg]
    simp [hv v, cornerRate]

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}
  {f : Fin 3 → E4 → M} (hf : HasPieceMaps T k f) (hT : IsTrisection g k T)
  {u : Fin 3 → M → ℝ} (hu : IsFaceFunctions T u)
include hf hT hu

/-- **Fields crossing the faces** and raising the heights on both sides. -/
theorem HasPieceMaps.exists_faceFields {h : Fin 3 → E4 → ℝ} (hh : ∀ c, ContDiff ℝ ∞ (h c))
    (hb0 : ∀ q, Model.height (k 0) q = 0 → fderiv ℝ (h 0) q = fderiv ℝ (Model.height (k 0)) q)
    (hb2 : ∀ q, Model.height (k 2) q = 0 → fderiv ℝ (h 2) q = -fderiv ℝ (Model.height (k 2)) q)
    (hb1 : ∀ q ∈ Trisection.model (k 1), f 1 q ∉ ⋂ d, T d →
      (f 1 q ∈ T 0 → ∃ v, fderiv ℝ (Model.height (k 1)) q v < 0 ∧ 0 < fderiv ℝ (h 1) q v) ∧
      (f 1 q ∈ T 2 → ∃ v, 0 < fderiv ℝ (Model.height (k 1)) q v ∧ 0 < fderiv ℝ (h 1) q v))
    (c : Fin 3) {x : M} (hx : x ∈ T (c + 2) ∩ T c) (hxS : x ∉ ⋂ d, T d) :
    ∃ N ∈ 𝓝 x, ∃ V : (y : M) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) N ∧
      ∀ y ∈ N, 0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y (V y) ∧
        ∀ d, y ∈ interior (T d) → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
          (fun y => h d (invFunOn (f d) (Trisection.model (k d)) y)) y (V y) := by
  have hc : ∀ c : Fin 3, c + 2 + 1 = c ∧ c + 2 + 2 = c + 1 := by decide
  obtain ⟨qA, hqA, hfA⟩ := (hf.image_eq (c + 2)).symm.subset hx.1
  obtain ⟨qB, hqB, hfB⟩ := (hf.image_eq c).symm.subset hx.2
  have hA0 : Model.height (k (c + 2)) qA = 0 := by
    have := (hT.mem_frontier_model_iff (hf.continuousOn _) (hf.injOn _) (hf.image_eq _)
      (hf.isLocalDiffeomorphOn _) (hf.corner _) hqA).2 (.inl (by rw [hfA, (hc c).1]; exact hx.2))
    rwa [Model.frontier_model] at this
  have hB0 : Model.height (k c) qB = 0 := by
    have := (hT.mem_frontier_model_iff (hf.continuousOn _) (hf.injOn _) (hf.image_eq _)
      (hf.isLocalDiffeomorphOn _) (hf.corner _) hqB).2 (.inr (by rw [hfB]; exact hx.1))
    rwa [Model.frontier_model] at this
  obtain ⟨μA, hμA, hrA⟩ := exists_pos_rate_succ hT (hf.continuousOn _) (hf.injOn _) (hf.image_eq _)
    hu (hf.isLocalDiffeomorphOn _) (hf.corner _) hqA (by rw [hfA, (hc c).1]; exact hx.2)
    (hfA.symm ▸ hxS)
  obtain ⟨μB, hμB, hrB⟩ := exists_neg_rate_self hT (hf.continuousOn _) (hf.injOn _)
    (hf.image_eq _) hu (hf.isLocalDiffeomorphOn _) (hf.corner _) hqB (hfB.symm ▸ hx.1)
    (hfB.symm ▸ hxS)
  rw [(hc c).1, hfA] at hrA
  rw [hfB] at hrB
  -- the only pieces at the point
  have honly : ∀ d, x ∈ T d → d = c + 2 ∨ d = c := fun d hd => by
    by_contra! hne
    refine hxS (mem_iInter.2 fun d' => ?_)
    have : ∀ c d d' : Fin 3, d ≠ c + 2 → d ≠ c → d' = c + 2 ∨ d' = c ∨ d' = d := by decide
    rcases this c d d' hne.1 hne.2 with rfl | rfl | rfl
    exacts [hx.1, hx.2, hd]
  -- vectors in the two models with one image
  have hsurA : ∀ v, ∃ w, mfderiv (𝓡 4) (𝓡 4) (f (c + 2)) qA w = v := fun v =>
    ((hf.isLocalDiffeomorphOn _ ⟨qA, hqA, by rw [mem_preimage, hfA]; exact hxS⟩)
      |>.mfderivToContinuousLinearEquiv (by simp)).surjective v
  have hsurB : ∀ v, ∃ w, mfderiv (𝓡 4) (𝓡 4) (f c) qB w = v := fun v =>
    ((hf.isLocalDiffeomorphOn _ ⟨qB, hqB, by rw [mem_preimage, hfB]; exact hxS⟩)
      |>.mfderivToContinuousLinearEquiv (by simp)).surjective v
  suffices ∃ v : E4, 0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) x v ∧
      (∀ w, mfderiv (𝓡 4) (𝓡 4) (f (c + 2)) qA w = v → 0 < fderiv ℝ (h (c + 2)) qA w) ∧
      ∀ w, mfderiv (𝓡 4) (𝓡 4) (f c) qB w = v → 0 < fderiv ℝ (h c) qB w by
    obtain ⟨v, hv, hA, hB⟩ := this
    refine exists_faceField hu hT hf.continuousOn hf.injOn hf.image_eq hf.isLocalDiffeomorphOn hh
      hx hxS hv fun d q hq hfq w hw => ?_
    rcases honly d (hfq ▸ hf.image_eq d ▸ mem_image_of_mem _ hq) with rfl | rfl
    · obtain rfl := hf.injOn _ hq hqA (hfq.trans hfA.symm)
      exact hA w hw
    · obtain rfl := hf.injOn _ hq hqB (hfq.trans hfB.symm)
      exact hB w hw
  have hinjA : ∀ w w', mfderiv (𝓡 4) (𝓡 4) (f (c + 2)) qA w =
      mfderiv (𝓡 4) (𝓡 4) (f (c + 2)) qA w' → w = w' := fun w w' e =>
    ((hf.isLocalDiffeomorphOn _ ⟨qA, hqA, by rw [mem_preimage, hfA]; exact hxS⟩)
      |>.mfderivToContinuousLinearEquiv (by simp)).injective e
  have hinjB : ∀ w w', mfderiv (𝓡 4) (𝓡 4) (f c) qB w =
      mfderiv (𝓡 4) (𝓡 4) (f c) qB w' → w = w' := fun w w' e =>
    ((hf.isLocalDiffeomorphOn _ ⟨qB, hqB, by rw [mem_preimage, hfB]; exact hxS⟩)
      |>.mfderivToContinuousLinearEquiv (by simp)).injective e
  have hiff : ∀ wA wB, mfderiv (𝓡 4) (𝓡 4) (f (c + 2)) qA wA =
      mfderiv (𝓡 4) (𝓡 4) (f c) qB wB →
      μA * fderiv ℝ (Model.height (k (c + 2))) qA wA =
        -(μB * fderiv ℝ (Model.height (k c)) qB wB) := fun wA wB e =>
    ((hrA wA).symm.trans (congrArg (fun v : E4 => differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) x v) e)).trans
      (hrB wB)
  rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c with rfl | rfl | rfl
  · -- out of the first piece
    obtain ⟨w, hw⟩ : ∃ w : E4, 0 < fderiv ℝ (Model.height (k 0)) qB w := by
      obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (Model.fderiv_height_ne_zero hB0)
      rcases hw.lt_or_gt with h | h
      exacts [⟨-w, by simpa using h⟩, ⟨w, h⟩]
    refine ⟨mfderiv (𝓡 4) (𝓡 4) (f 0) qB w, ?_, fun (wA : E4) e => ?_, fun (wB : E4) e => ?_⟩
    · exact (mul_pos hμB hw).trans_eq
        ((neg_one_mul _).trans ((congrArg Neg.neg (hrB w)).trans (neg_neg _))).symm
    · show 0 < fderiv ℝ (h 2) qA wA
      have e1 : fderiv ℝ (h 2) qA wA = -fderiv ℝ (Model.height (k 2)) qA wA :=
        DFunLike.congr_fun (hb2 qA hA0) wA
      have e2 : μA * fderiv ℝ (Model.height (k 2)) qA wA =
          -(μB * fderiv ℝ (Model.height (k 0)) qB w) := hiff wA w e
      nlinarith [mul_pos hμB hw]
    · rw [hinjB _ _ e]
      exact hw.trans_eq (DFunLike.congr_fun (hb0 qB hB0) w).symm
  · -- from the first piece into the middle
    obtain ⟨w, hw, hw'⟩ := (hb1 qB hqB (hfB.symm ▸ hxS)).1 (hfB.symm ▸ hx.1)
    refine ⟨mfderiv (𝓡 4) (𝓡 4) (f 1) qB w, ?_, fun (wA : E4) e => ?_, fun (wB : E4) e => ?_⟩
    · exact (neg_pos.2 (mul_neg_of_pos_of_neg hμB hw)).trans_eq
        ((one_mul _).trans (hrB w)).symm
    · show 0 < fderiv ℝ (h 0) qA wA
      have e1 : fderiv ℝ (h 0) qA wA = fderiv ℝ (Model.height (k 0)) qA wA :=
        DFunLike.congr_fun (hb0 qA hA0) wA
      have e2 : μA * fderiv ℝ (Model.height (k 0)) qA wA =
          -(μB * fderiv ℝ (Model.height (k 1)) qB w) := hiff wA w e
      nlinarith [mul_neg_of_pos_of_neg hμB hw]
    · rw [hinjB _ _ e]
      exact hw'
  · -- from the middle into the last piece
    obtain ⟨w, hw, hw'⟩ := (hb1 qA hqA (hfA.symm ▸ hxS)).2 (hfA.symm ▸ hx.2)
    refine ⟨mfderiv (𝓡 4) (𝓡 4) (f 1) qA w, ?_, fun (wA : E4) e => ?_, fun (wB : E4) e => ?_⟩
    · exact (mul_pos hμA hw).trans_eq ((one_mul _).trans (hrA w)).symm
    · show 0 < fderiv ℝ (h 1) qA wA
      rw [show wA = w from hinjA _ _ e]
      exact hw'
    · have e1 : fderiv ℝ (h 2) qB wB = -fderiv ℝ (Model.height (k 2)) qB wB :=
        DFunLike.congr_fun (hb2 qB hB0) wB
      have e2 : μA * fderiv ℝ (Model.height (k 1)) qA w =
          -(μB * fderiv ℝ (Model.height (k 2)) qB wB) := hiff w wB e.symm
      nlinarith [mul_pos hμA hw]

end HandleCalculus.Trisect

end
