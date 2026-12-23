/-
Level surfaces oriented by the outward normal, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Outward
import Canon.Published2.LevelSurface.Outward
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Level surfaces oriented by the outward normal

A surface in a level of a function `g` on an oriented 3-manifold is oriented by the outward normal.
The proofs (`Canon.SphereHandle.IsOutward`) put the vectors along which `g` increases after the
frames of the surface, the official version (`Published2.LevelSurface.IsOutward`) before them.  For
surfaces this is the same orientation.

## Main results

* `Published2.Links.LevelSurface.isOutward_iff`: the official condition is the one of the proofs, at
  the points where the differential of `g` does not vanish.
-/

noncomputable section

open Module Function
open Canon
open scoped Manifold ContDiff

namespace Published2.Links.LevelSurface

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- A map of a space of even dimension and a vector preserve orientations exactly when the vector,
followed by the images of a basis, is positive for positive bases. -/
theorem preservesOrientation_coprod_iff (hE : Even (finrank ℝ E)) (A : E →L[ℝ] F)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (p : _root_.Orientation ℝ F (Fin (finrank ℝ F)))
    (h : finrank ℝ E + 1 = finrank ℝ F) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (c : Basis (Fin (finrank ℝ F)) ℝ F) (hc : ∀ i, c (Fin.cast h (Fin.succ i)) = A (b i)) :
    PreservesOrientation
        (A.coprod (ContinuousLinearMap.toSpanSingleton ℝ (c (Fin.cast h 0)))).toLinearMap
        (prodOrientation o realOrientation) p ↔
      (b.orientation = o ↔ c.orientation = p) := by
  induction o using Module.Ray.ind with | h f hf =>
  induction p using Module.Ray.ind with | h g hg =>
  let β : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let B := (b.prod β).reindex (prodFrameEquiv E ℝ)
  have h' : finrank ℝ F = finrank ℝ (E × ℝ) := by rw [finrank_prod, finrank_self, h]
  have hB : (B : Fin (finrank ℝ (E × ℝ)) → E × ℝ) = prodFrame b β := by
    funext i
    rw [prodFrame, Function.comp_apply, Basis.reindex_apply]
    rcases (prodFrameEquiv E ℝ).symm i with j | j <;> simp
  have hg' : g (frameMap (A.coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (c (Fin.cast h 0)))).toLinearMap h' B) = g c := by
    let σ : Equiv.Perm (Fin (finrank ℝ F)) :=
      ((finCongr h).symm.trans (finRotate _)).trans (finCongr h)
    have hσ : σ.sign = 1 := by
      refine (Equiv.Perm.sign_symm_trans_trans _ _).trans ((sign_finRotate _).trans ?_)
      exact hE.neg_one_pow
    refine Eq.trans (congrArg g (funext fun i => ?_))
      ((g.map_perm c σ).trans (by rw [hσ, one_smul]))
    obtain ⟨s, hs⟩ := (prodFrameEquiv E ℝ).surjective (Fin.cast h' i)
    rw [frameMap, hB, prodFrame, comp_apply, ← hs, Equiv.symm_apply_apply]
    rcases s with j | j
    · obtain rfl : i = Fin.cast h j.castSucc :=
        Fin.ext (by simpa [prodFrameEquiv] using (congrArg Fin.val hs).symm)
      refine Eq.trans ?_ (congrArg (fun i => c (Fin.cast h i)) (finRotate_of_lt j.2).symm)
      refine Eq.trans ?_ (hc j).symm
      simp
    · obtain rfl : i = Fin.cast h (Fin.last _) := by
        have hj : (j : ℕ) < 1 := j.2.trans_eq (finrank_self ℝ)
        exact Fin.ext (by simpa [prodFrameEquiv, Nat.lt_one_iff.1 hj] using
          (congrArg Fin.val hs).symm)
      refine Eq.trans ?_ (congrArg (fun i => c (Fin.cast h i)) finRotate_last.symm)
      simp [β]
  rw [show realOrientation = rayOfNeZero ℝ β.det β.det_ne_zero from rfl,
    prodOrientation_rayOfNeZero hf β.det_ne_zero, preservesOrientation_rayOfNeZero_iff _ hg h' B,
    hg', hB, prodForm_apply, β.det_self, mul_one, eq_comm, ← isPositiveFrame_basis_iff,
    isPositiveFrame_rayOfNeZero, eq_comm, ← isPositiveFrame_basis_iff, isPositiveFrame_rayOfNeZero]
  have h₁ := (f.map_basis_ne_zero_iff b).2 hf
  have h₂ := (g.map_basis_ne_zero_iff c).2 hg
  rw [mul_pos_iff]
  rcases h₁.lt_or_gt with h₁ | h₁ <;> rcases h₂.lt_or_gt with h₂ | h₂ <;>
    simp [h₁, h₂, h₁.le, h₂.le, not_lt.2]

/-- Vectors on which `φ` is positive complete the images of bases to positive frames, in the two
orders. -/
theorem forall_preservesOrientation_iff (hE : Even (finrank ℝ E)) (A : E →L[ℝ] F) {φ : F →L[ℝ] ℝ}
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (p : _root_.Orientation ℝ F (Fin (finrank ℝ F)))
    (hφ : φ ≠ 0) (h : finrank ℝ E + 1 = finrank ℝ F) :
    (∀ v, 0 < φ v → PreservesOrientation
        (A.coprod (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
        (prodOrientation o realOrientation) p) ↔
      Injective A ∧ ∀ (b : Basis (Fin (finrank ℝ E)) ℝ E) (c : Basis (Fin (finrank ℝ F)) ℝ F),
        0 < φ (c (Fin.cast h 0)) → (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = A (b i)) →
          (b.orientation = o ↔ c.orientation = p) := by
  constructor
  · intro H
    obtain ⟨v, hv⟩ : ∃ v, 0 < φ v := by
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hφ
      rcases hv.lt_or_gt with hv | hv
      exacts [⟨-v, by rw [map_neg]; exact neg_pos.2 hv⟩, ⟨v, hv⟩]
    refine ⟨fun x y hxy => ?_, fun b c h0 hc =>
      (preservesOrientation_coprod_iff hE A o p h b c hc).1 (H _ h0)⟩
    have := (H v hv).bijective.1 (a₁ := (x, 0)) (a₂ := (y, 0)) (by simpa using hxy)
    exact congrArg Prod.fst this
  · rintro ⟨hA, H⟩ v hv
    let b := finBasis ℝ E
    have hex : ∀ w, w ∉ Set.range A → ∃ c : Basis (Fin (finrank ℝ F)) ℝ F,
        c (Fin.cast h 0) = w ∧ ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = A (b i) := by
      intro w hw
      have hli : LinearIndependent ℝ (Fin.cons w (A ∘ b) : Fin (finrank ℝ E + 1) → F) := by
        refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' A.toLinearMap
          (LinearMap.ker_eq_bot.2 hA), fun hs => hw ?_⟩
        rw [Set.range_comp] at hs
        have hle : Submodule.span ℝ (A '' Set.range b) ≤ A.toLinearMap.range :=
          Submodule.span_le.2 (Set.image_subset_range _ _)
        exact hle hs
      refine ⟨(basisOfLinearIndependentOfCardEqFinrank hli (by simp [h])).reindex (finCongr h),
        ?_, fun i => ?_⟩
      · simp
      · simp
    have hv' : v ∉ Set.range A := by
      rintro ⟨x, rfl⟩
      induction p using Module.Ray.ind with | h g hg =>
      let g' := g.domDomCongr (finCongr h.symm)
      let G : F →ₗ[ℝ] ℝ :=
        { toFun := fun w => g'.curryLeft w (A ∘ b)
          map_add' := fun w w' => by rw [map_add]; rfl
          map_smul' := fun r w => by rw [map_smul]; rfl }
      have hG : ∀ w, w ∉ Set.range A → G w ≠ 0 ∧ (0 < φ w → (b.orientation = o ↔ 0 < G w)) := by
        intro w hw
        obtain ⟨c, rfl, hc⟩ := hex w hw
        have e : G (c (Fin.cast h 0)) = g c := by
          refine congrArg g (funext fun i => ?_)
          obtain ⟨i, rfl⟩ := (finCongr h).surjective i
          exact i.cases rfl fun j => (hc j).symm
        rw [e]
        refine ⟨(g.map_basis_ne_zero_iff c).2 hg, fun hφw => (H b c hφw hc).trans ?_⟩
        rw [eq_comm, ← isPositiveFrame_basis_iff, isPositiveFrame_rayOfNeZero]
      have hA0 : G ∘ₗ A.toLinearMap = 0 := b.ext fun j =>
        g'.map_eq_zero_of_eq _ (i := 0) (j := j.succ) rfl (Fin.succ_ne_zero j).symm
      obtain ⟨w, hw⟩ : ∃ w, w ∉ Set.range A := by
        by_contra! hs
        have := LinearMap.finrank_le_finrank_of_surjective (f := A.toLinearMap) hs
        omega
      let y := ((|φ w| + 1) / φ (A x)) • x
      have hy : φ (A y) = |φ w| + 1 := by
        rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv.ne']
      have hp : A y + w ∉ Set.range A := fun ⟨z, hz⟩ =>
        hw ⟨z - y, by rw [map_sub, hz, add_sub_cancel_left]⟩
      have hm : A y - w ∉ Set.range A := fun ⟨z, hz⟩ =>
        hw ⟨y - z, by rw [map_sub, hz, sub_sub_cancel]⟩
      have h₁ := (hG _ hp).2 (by rw [map_add, hy]; linarith [neg_abs_le (φ w)])
      have h₂ := (hG _ hm).2 (by rw [map_sub, hy]; linarith [le_abs_self (φ w)])
      have hGy : G (A y) = 0 := LinearMap.congr_fun hA0 y
      rw [map_add, hGy, zero_add] at h₁
      rw [map_sub, hGy, zero_sub] at h₂
      rcases (hG w hw).1.lt_or_gt with h₃ | h₃
      · linarith [h₁.1 (h₂.2 (neg_pos.2 h₃))]
      · linarith [h₂.1 (h₁.2 h₃)]
    obtain ⟨c, rfl, hc⟩ := hex v hv'
    exact (preservesOrientation_coprod_iff hE A o p h b c hc).2 (H b c hv hc)

end Linear

/-- **Surfaces in levels.**  At a point where the differential of `g` does not vanish, an oriented
surface is oriented by the outward normal in the sense of the proofs exactly when it is so
officially.  Where the differential vanishes, the condition of the proofs is empty and the official
one fails. -/
theorem isOutward_iff {S N : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oS : ManifoldOrientation (𝓡 2) S} {o : ManifoldOrientation (𝓡 3) N}
    {g : N → ℝ} {e : S → N} {y : S} :
    Published2.LevelSurface.IsOutward (Manifold.Orientation.ofOther oS)
        (Manifold.Orientation.ofOther o) e g y ↔
      differential (𝓡 3) 𝓘(ℝ, ℝ) g (e y) ≠ 0 ∧ SphereHandle.IsOutward oS o g e y := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  have key := fun hφ => forall_preservesOrientation_iff (by simp) (differential (𝓡 2) (𝓡 3) e y)
    (φ := differential (𝓡 3) 𝓘(ℝ, ℝ) g (e y)) (oS.orient y) (o.orient (e y)) hφ h
  constructor
  · rintro ⟨h₁, h₂, _, h₃⟩
    exact ⟨h₂, (key h₂).2 ⟨h₁, h₃⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨((key h₁).1 h₂).1, h₁, h, ((key h₁).1 h₂).2⟩

end Published2.Links.LevelSurface
