/-
Diffeomorphisms from the picture in the three-sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Shell
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Transplant
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Defs

/-!
# Realising a diffeomorphism of the picture

A diffeomorphism of the three-sphere which carries the balls of one ball picture to those of
another by isometries, pairing the faces of one sphere with those of one sphere, is realised by a
diffeomorphism of the manifold which carries the one family to the other.

## Main definitions and results

* `HandleCalculus.Calculus.facePerm s σ`: the permutation of the faces.
* `HandleCalculus.Calculus.exists_gluing`: the realisation.
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {k : ℕ}
  {o : Canon.ManifoldOrientation (𝓡 3) N} {c : Fin k → S2 × ℝ → N} {ι : N → SphereThree}
  {e : Fin k × Bool → E3 → SphereThree}
  {c' : Fin k → S2 × ℝ → N} {ι' : N → SphereThree} {e' : Fin k × Bool → E3 → SphereThree}

/-- The spheres are permuted by `s`, and the two faces change places where `σ` holds. -/
def facePerm (s : Equiv.Perm (Fin k)) (σ : Fin k → Bool) (q : Fin k × Bool) : Fin k × Bool :=
  (s q.1, xor q.2 (σ q.1))

/-- The change of the parameter of a collar by an isometry and a change of side. -/
def collarTurn (A : E3 ≃ₗᵢ[ℝ] E3) (σ : Bool) (p : S2 × ℝ) : S2 × ℝ :=
  (Canon.sphereIsometryMap A p.1, (bif σ then -1 else 1) * p.2)

/-- The change of parameter is smooth. -/
theorem contMDiff_collarTurn (A : E3 ≃ₗᵢ[ℝ] E3) (σ : Bool) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (collarTurn A σ) :=
  ((Canon.contMDiff_sphereIsometryMap A).comp contMDiff_fst).prodMk
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)

/-- The inverse data give back the points. -/
theorem collarTurn_symm (A : E3 ≃ₗᵢ[ℝ] E3) (σ : Bool) (p : S2 × ℝ) :
    collarTurn A.symm σ (collarTurn A σ p) = p := by
  refine Prod.ext (Subtype.ext (A.symm_apply_apply _)) ?_
  cases σ <;> simp [collarTurn]

variable (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e)
include hc hι

/-- A point of a collar near its sphere is, in the picture, radial in a ball. -/
theorem exists_apply_collar (l : Fin k) (v : S2) {t : ℝ} (ht : t ≠ 0) (ht' : |t| < 1 / 2) :
    ∃ b, t = faceSign b * |t| ∧ c l (v, t) ∈ (⋃ l, core (c l))ᶜ ∧
      ι (c l (v, t)) = e (l, b) ((1 / 2 + |t|) • (v : E3)) := by
  have hmem : c l (v, t) ∈ (⋃ l, core (c l))ᶜ := fun h => by
    obtain ⟨l', hl'⟩ := mem_iUnion.1 h
    by_cases he : l' = l
    · subst he; exact notMem_core (hc.isSphereChart _).injective ht hl'
    · obtain ⟨w, hw⟩ := hl'
      exact disjoint_left.1 (hc.disjoint he) (mem_range_self (w, (0 : ℝ))) ⟨(v, t), hw.symm⟩
  obtain ⟨b, hb⟩ : ∃ b, t = faceSign b * |t| := by
    rcases ht.lt_or_gt with h | h
    · exact ⟨false, by simp [faceSign, abs_of_neg h]⟩
    · exact ⟨true, by simp [faceSign, abs_of_pos h]⟩
  refine ⟨b, hb, hmem, ?_⟩
  conv_lhs => rw [hb]
  have h := hι.apply_face l b v (1 / 2 + |t|) (by linarith [abs_pos.2 ht]) (by linarith)
  rwa [add_sub_cancel_left] at h

variable [T2Space N] (hc' : IsSphereFamily c') (hι' : IsBallPicture o c' ι' e')
include hc' hι'

/-- **One half of the realisation.** A map of the manifold from a diffeomorphism of the picture. -/
theorem exists_gluingMap [Nonempty N] (H : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (s : Equiv.Perm (Fin k)) (σ : Fin k → Bool) (A : Fin k → E3 ≃ₗᵢ[ℝ] E3) {R : ℝ}
    (hR : 1 / 2 < R)
    (hHe : ∀ l b, ∀ u ∈ closedBall (0 : E3) R,
      H (e (l, b) u) = e' (facePerm s σ (l, b)) (A l u))
    (hback : ∀ q, H.symm '' (e' q '' closedBall 0 (1 / 2)) ⊆ ⋃ p, e p '' closedBall 0 (1 / 2)) :
    ∃ T : N → N, ContMDiff (𝓡 3) (𝓡 3) ∞ T ∧
      (∀ l v, T (c l (v, 0)) = c' (s l) (collarTurn (A l) (σ l) (v, 0))) ∧
      ∀ x ∈ (⋃ l, core (c l))ᶜ, T x ∈ (⋃ l, core (c' l))ᶜ ∧ ι' (T x) = H (ι x) := by
  classical
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nonempty (S2 × ℝ) := ⟨(v₀, 0)⟩
  set C := (⋃ l, core (c l))ᶜ
  have hC : IsOpen C :=
    (isClosed_iUnion_of_finite fun l => (hc.isSphereChart l).isCompact_core.isClosed).isOpen_compl
  set C' := (⋃ l, core (c' l))ᶜ
  have hC' : IsOpen C' :=
    (isClosed_iUnion_of_finite fun l => (hc'.isSphereChart l).isCompact_core.isClosed).isOpen_compl
  have hmem : ∀ x ∈ C, H (ι x) ∈ ι' '' (⋃ l, core (c' l))ᶜ := fun x hx => by
    rw [hι'.image_eq]
    intro hmem
    obtain ⟨q, hq⟩ := mem_iUnion.1 hmem
    have h1 : ι x ∈ ⋃ p, e p '' closedBall 0 (1 / 2) :=
      hback q ⟨H (ι x), hq, H.symm_apply_apply _⟩
    exact (hι.image_eq.subset (mem_image_of_mem ι hx)) h1
  let T : N → N := fun x =>
    if h : ∃ l, x ∈ core (c l) then c' (s h.choose) (collarTurn (A h.choose) (σ h.choose)
      (invFun (c h.choose) x))
    else invFunOn ι' C' (H (ι x))
  have hTC : ∀ x ∈ C, T x = invFunOn ι' C' (H (ι x)) := fun x hx =>
    dif_neg fun ⟨l, hl⟩ => hx (mem_iUnion.2 ⟨l, hl⟩)
  have hcore : ∀ l v, T (c l (v, 0)) = c' (s l) (collarTurn (A l) (σ l) (v, 0)) := fun l v => by
    have h : ∃ l', c l (v, 0) ∈ core (c l') := ⟨l, mem_core _ _⟩
    have hl : h.choose = l := by
      by_contra hne
      obtain ⟨w, hw⟩ := h.choose_spec
      exact disjoint_left.1 (hc.disjoint hne) ⟨(w, 0), hw⟩ ⟨(v, 0), rfl⟩
    show (if h : ∃ l', c l (v, 0) ∈ core (c l') then _ else _) = _
    rw [dif_pos h, hl, leftInverse_invFun (hc.isSphereChart l).injective]
  set δ := min R 1 - 1 / 2
  have hδ : 0 < δ := sub_pos.2 (lt_min hR (by norm_num))
  have hband : ∀ l v t, |t| < δ → T (c l (v, t)) = c' (s l) (collarTurn (A l) (σ l) (v, t)) := by
    intro l v t ht
    by_cases ht0 : t = 0
    · subst ht0; exact hcore l v
    have hR' : |t| + 1 / 2 < R ∧ |t| < 1 / 2 := by
      simp only [δ] at ht
      constructor <;> linarith [min_le_left R 1, min_le_right R 1]
    obtain ⟨b, hb, hxC, hx⟩ := exists_apply_collar hc hι l v ht0 hR'.2
    set v' := Canon.sphereIsometryMap (A l) v
    set t' := (bif σ l then (-1 : ℝ) else 1) * t
    have ht' : |t'| = |t| := by simp only [t', abs_mul]; cases σ l <;> simp
    obtain ⟨b', hb', hyC, hy⟩ := exists_apply_collar hc' hι' (s l) v'
      (t := t') (by rw [← abs_pos, ht']; exact abs_pos.2 ht0) (ht' ▸ hR'.2)
    have hbb : b' = xor b (σ l) := by
      have h0 : faceSign b' * |t| = (bif σ l then (-1 : ℝ) else 1) * (faceSign b * |t|) := by
        rw [← hb, ← ht', ← hb']
      have h1 : faceSign b' = (bif σ l then (-1 : ℝ) else 1) * faceSign b := by
        rw [← mul_assoc] at h0
        exact mul_right_cancel₀ (abs_pos.2 ht0).ne' h0
      revert h1
      cases b <;> cases b' <;> cases σ l <;> simp [faceSign] <;> norm_num
    rw [hTC _ hxC, hx, hHe l b _ ?_, facePerm, ← hbb, map_smul,
      show A l (v : E3) = (v' : E3) from rfl, ← ht', ← hy]
    · exact hι'.injOn.leftInvOn_invFunOn hyC
    · rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [hR'.1]
  refine ⟨T, fun x => ?_, hcore, fun x hx => ?_⟩
  · by_cases hx : x ∈ C
    · have hTe : T =ᶠ[𝓝 x] invFunOn ι' C' ∘ H ∘ ι := eventually_of_mem (hC.mem_nhds hx) hTC
      obtain ⟨y, hy, hye⟩ := hmem x hx
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn ι' C') ((H ∘ ι) x) := by
        rw [comp_apply, ← hye]
        exact (isLocalDiffeomorphAt_invFunOn hC' hι'.injOn hy
          (hι'.isLocalDiffeomorphAt y hy)).contMDiffAt
      exact (h1.comp x (H.contMDiff.contMDiffAt.comp x
        (hι.isLocalDiffeomorphAt x hx).contMDiffAt)).congr_of_eventuallyEq hTe
    · obtain ⟨l, v, rfl⟩ : ∃ l v, c l (v, 0) = x := by
        obtain ⟨l, v, hv⟩ := mem_iUnion.1 (not_not.1 hx)
        exact ⟨l, v, hv⟩
      have hev : T =ᶠ[𝓝 (c l (v, 0))]
          c' (s l) ∘ collarTurn (A l) (σ l) ∘ invFun (c l) := by
        have hopen : IsOpen (c l '' univ ×ˢ Ioo (-δ) δ) :=
          (hc.isSphereChart l).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
        filter_upwards [hopen.mem_nhds
          (mem_image_of_mem _ (⟨mem_univ v, by simp [hδ]⟩ : (v, (0 : ℝ)) ∈ univ ×ˢ Ioo (-δ) δ))]
          with z ⟨⟨w, t⟩, ⟨_, ht⟩, hz⟩
        subst hz
        rw [comp_apply, comp_apply, leftInverse_invFun (hc.isSphereChart l).injective]
        exact hband l w t (abs_lt.2 ht)
      exact (((hc'.isSphereChart (s l)).isLocalDiffeomorph.contMDiff.comp
        (contMDiff_collarTurn (A l) (σ l))).contMDiffAt.comp _
          ((hc.isSphereChart l).isLocalDiffeomorphAt_invFun (v, 0)).contMDiffAt
        ).congr_of_eventuallyEq hev
  · rw [hTC x hx]
    exact ⟨invFunOn_mem (hmem x hx), invFunOn_eq (hmem x hx)⟩

/-- **Realisation.** A diffeomorphism of the picture which permutes the balls by isometries is
realised by one of the manifold which permutes the spheres. -/
theorem exists_gluing (H : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hH : Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 3)
      (Canon.ManifoldOrientation.sphere 3) H)
    (s : Equiv.Perm (Fin k)) (σ : Fin k → Bool) (A : Fin k → E3 ≃ₗᵢ[ℝ] E3) {R : ℝ}
    (hR : 1 / 2 < R)
    (hHe : ∀ l b, ∀ u ∈ closedBall (0 : E3) R,
      H (e (l, b) u) = e' (facePerm s σ (l, b)) (A l u)) :
    ∃ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Canon.IsOrientationPreserving o o g ∧
      (∀ l, g '' core (c l) = core (c' (s l))) ∧
      ∀ x ∈ (⋃ l, core (c l))ᶜ, g x ∈ (⋃ l, core (c' l))ᶜ ∧ ι' (g x) = H (ι x) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨Diffeomorph.refl _ _ _, fun x => (IsEmpty.false x).elim,
      fun l => (IsEmpty.false (c l (⟨EuclideanSpace.single 0 1, by simp⟩, 0))).elim,
      fun x => (IsEmpty.false x).elim⟩
  set σ' : Fin k → Bool := fun l => σ (s.symm l)
  set A' : Fin k → E3 ≃ₗᵢ[ℝ] E3 := fun l => (A (s.symm l)).symm
  have hHe' : ∀ l b, ∀ u ∈ closedBall (0 : E3) R,
      H.symm (e' (l, b) u) = e (facePerm s.symm σ' (l, b)) (A' l u) := fun l b u hu => by
    have hu' : A' l u ∈ closedBall (0 : E3) R := by simpa using hu
    have h := hHe (s.symm l) (xor b (σ' l)) _ hu'
    simp only [facePerm, σ', A', s.apply_symm_apply, Bool.bne_assoc, bne_self_eq_false,
      Bool.bne_false, LinearIsometryEquiv.apply_symm_apply] at h
    exact (congrArg H.symm h).symm.trans (H.symm_apply_apply _)
  have hsmall : closedBall (0 : E3) (1 / 2) ⊆ closedBall 0 R := closedBall_subset_closedBall hR.le
  have hback : ∀ q, H.symm '' (e' q '' closedBall 0 (1 / 2)) ⊆ ⋃ p, e p '' closedBall 0 (1 / 2) := by
    rintro ⟨l, b⟩ _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨_, A' l u, by simpa using hu, (hHe' l b u (hsmall hu)).symm⟩
  have hback' : ∀ q,
      H.symm.symm '' (e q '' closedBall 0 (1 / 2)) ⊆ ⋃ p, e' p '' closedBall 0 (1 / 2) := by
    rintro ⟨l, b⟩ _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨_, A l u, by simpa using hu, (hHe l b u (hsmall hu)).symm⟩
  obtain ⟨T, hT, hTc, hTo⟩ := exists_gluingMap hc hι hc' hι' H s σ A hR hHe hback
  obtain ⟨S, hS, hSc, hSo⟩ := exists_gluingMap hc' hι' hc hι H.symm s.symm σ' A' hR hHe' hback'
  have hcore : ∀ {f : Fin k → S2 × ℝ → N}, ∀ x ∉ (⋃ l, core (f l))ᶜ, ∃ l v, f l (v, 0) = x :=
    fun {f} x hx => by
    obtain ⟨l, v, hv⟩ := mem_iUnion.1 (not_not.1 hx)
    exact ⟨l, v, hv⟩
  have hzero : ∀ (B : E3 ≃ₗᵢ[ℝ] E3) τ v,
      collarTurn B τ (v, 0) = (Canon.sphereIsometryMap B v, 0) := fun B τ v => by
    simp [collarTurn]
  have hST : ∀ x, S (T x) = x := fun x => by
    by_cases hx : x ∈ (⋃ l, core (c l))ᶜ
    · obtain ⟨h1, h2⟩ := hTo x hx
      refine hι.injOn (hSo _ h1).1 hx ?_
      rw [(hSo _ h1).2, h2, H.symm_apply_apply]
    · obtain ⟨l, v, rfl⟩ := hcore x hx
      rw [hTc, hzero, hSc, hzero]
      simp only [A', s.symm_apply_apply]
      exact congrArg (fun w => c l (w, (0 : ℝ))) (Subtype.ext ((A l).symm_apply_apply _))
  have hTS : ∀ x, T (S x) = x := fun x => by
    by_cases hx : x ∈ (⋃ l, core (c' l))ᶜ
    · obtain ⟨h1, h2⟩ := hSo x hx
      refine hι'.injOn (hTo _ h1).1 hx ?_
      rw [(hTo _ h1).2, h2, H.apply_symm_apply]
    · obtain ⟨l, v, rfl⟩ := hcore x hx
      rw [hSc, hzero, hTc, hzero]
      simp only [A', s.apply_symm_apply]
      exact congrArg (fun w => c' l (w, (0 : ℝ))) (Subtype.ext ((A _).apply_symm_apply _))
  let g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := ⟨⟨T, S, hST, hTS⟩, hT, hS⟩
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have hC : IsOpen (⋃ l, core (c l))ᶜ :=
    (isClosed_iUnion_of_finite fun l => (hc.isSphereChart l).isCompact_core.isClosed).isOpen_compl
  have hoff : ∀ x ∈ (⋃ l, core (c l))ᶜ, Canon.PreservesOrientationAt o o T x := fun x hx => by
    obtain ⟨h1, h2⟩ := hTo x hx
    have hιd := hι.isLocalDiffeomorphAt
    refine Canon.PreservesOrientationAt.of_comp_left (g := ι')
      (o'' := Canon.ManifoldOrientation.sphere 3) (hι'.preserves _ h1) ?_
      ((hι'.isLocalDiffeomorphAt _ h1).mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
    refine (Canon.PreservesOrientationAt.comp (hH (ι x)) (hι.preserves x hx) (H.mdifferentiable (by simp) _)
      ((hιd x hx).mdifferentiableAt (by simp))).congr ?_
    exact eventually_of_mem (hC.mem_nhds hx) fun z hz => (hTo z hz).2
  refine ⟨g, fun x => ?_, fun l => ?_, hTo⟩
  · by_cases hx : x ∈ (⋃ l, core (c l))ᶜ
    · exact hoff x hx
    · obtain ⟨l, v, rfl⟩ := hcore x hx
      refine Canon.PreservesOrientationAt.of_frequently ((hT _).of_le (by simp))
        (Canon.bijective_differential (g.isLocalDiffeomorph _) (by simp)) ?_
      have htend : Tendsto (fun t : ℝ => c l (v, t)) (𝓝[≠] 0) (𝓝 (c l (v, 0))) :=
        (((hc.isSphereChart l).isOpenEmbedding.continuous.comp
          (continuous_const.prodMk continuous_id)).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
      refine htend.frequently (Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (Ioo_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num))]
        with t ht ht'
      exact hoff _ (exists_apply_collar hc hι l v ht (abs_lt.2 ht')).choose_spec.2.1
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      show T (c l (v, 0)) ∈ core (c' (s l))
      rw [hTc, hzero]
      exact mem_core _ _
    · rintro _ ⟨w, rfl⟩
      refine ⟨_, mem_core (c l) ((Canon.sphereIsometryMap (A l)).symm w), ?_⟩
      show T _ = _
      rw [hTc, hzero, Homeomorph.apply_symm_apply]

end HandleCalculus.Calculus

end
