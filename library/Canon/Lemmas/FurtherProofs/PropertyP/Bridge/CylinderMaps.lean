/-
Maps between cylinders with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Hole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Double.FramePath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PathMap

/-!
# Maps of cylinders with holes

A map between cylinders over three-manifolds which carries the frames to each other up to a path,
the functions to each other up to squares and the complex structures to each other up to a path
lifts to the coverings of the cylinders with holes.  It is enough to have it over an open part of
the first three-manifold.

## Main results

* `FurtherProofs.PropertyP.CarriesFrame.cylinder`: maps of cylinders which are affine in the time.
* `FurtherProofs.PropertyP.exists_fieldPath_trans`: two paths of complex structures.
* `FurtherProofs.PropertyP.HoledCylinder.exists_map`: the lift of a map.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame contMDiff_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {F : Fin 3 → (y : N) → TangentSpace J y} {k : M → N}

/-- **Maps of cylinders** which are affine in the time. -/
theorem CarriesFrame.cylinder [IsManifold I ∞ M] (h : CarriesFrame k e F) (hk : ContMDiff I J ∞ k)
    (he : IsLocalFrameOn I E ∞ e univ) {ε : ℝ} (hε : 0 < ε) {s : M → ℝ}
    (hs : ContMDiff I 𝓘(ℝ) ∞ s) :
    CarriesFrame (I := 𝓘(ℝ).prod I) (J := 𝓘(ℝ).prod J)
      (fun p : ℝ × M => (ε * p.1 + s p.2, k p.2)) (cylinderFrame e) (cylinderFrame F) := by
  obtain ⟨B, hB, hB0, hB1, hBk⟩ := h
  let T : ℝ × M → ℝ := fun p => ε * p.1 + s p.2
  have hT : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ T :=
    (contMDiff_const.mul contMDiff_fst).add (hs.comp contMDiff_snd)
  let C : ℝ × (ℝ × M) → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
    Fin.cons (Fin.cons (Real.exp (q.1 * Real.log ε)) 0)
      fun i => Fin.cons (q.1 * frameDeriv (cylinderFrame e) i.succ T q.2) (B (q.1, q.2.2) i)
  have hfst : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) ∞ fun q : ℝ × (ℝ × M) => q.1 :=
    contMDiff_fst
  refine ⟨C, fun i j => ?_, fun q => ?_, fun p => ?_, fun i p => ?_⟩
  · refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · exact (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)).contMDiff.comp hfst
    · exact contMDiff_const
    · exact hfst.mul ((contMDiff_frameDeriv (contMDiff_cylinderFrame he i.succ)
        hT).comp contMDiff_snd)
    · exact (hB i j).comp (hfst.prodMk (contMDiff_snd.comp contMDiff_snd))
  · have h1 : (C q).submatrix Fin.succ (Fin.succAbove 0) = B (q.1, q.2.2) := rfl
    have h2 : (C q).det = Real.exp (q.1 * Real.log ε) * (B (q.1, q.2.2)).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => ?_, h1]
      · simp [C]
      · simp [C]
    rw [h2]
    exact mul_ne_zero (Real.exp_ne_zero _) (hB0 _)
  · ext i j
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · simp [C]
    · simp [C, (Fin.succ_ne_zero j).symm]
    · simp [C]
    · simp [C, hB1, Matrix.one_apply]
  · have h1 := ((hT p).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
      ((hk.comp contMDiff_snd p).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : mfderiv (𝓘(ℝ).prod I) J (k ∘ Prod.snd) p (cylinderFrame e i p) =
        mfderiv I J k p.2 (cylinderFrame e i p).2 := by
      rw [mfderiv_comp_apply p ((hk p.2).mdifferentiableAt (by simp)) mdifferentiableAt_snd,
        mfderiv_snd]
      rfl
    refine (DFunLike.congr_fun h1.mfderiv (cylinderFrame e i p)).trans (Eq.trans (Prod.ext ?_ ?_)
      (InstantonFloer.sum_smul_cons (E := E') (fun i => F i (k p.2)) (C (1, p) i)).symm)
    · show frameDeriv (cylinderFrame e) i T p = C (1, p) i 0
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [frameDeriv_cylinderFrame_zero ((hT p).mdifferentiableAt (by simp))]
        show deriv (fun t => ε * t + s p.2) p.1 = Real.exp (1 * Real.log ε)
        rw [one_mul, Real.exp_log hε]
        simp
      · exact (one_mul _).symm
    · refine h2.trans ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · refine (map_zero (mfderiv I J k p.2)).trans ?_
        show (0 : E') = ∑ i : Fin 3, (0 : ℝ) • (F i (k p.2) : E')
        exact (Finset.sum_eq_zero fun j _ => zero_smul ℝ (F j (k p.2) : E')).symm
      · exact hBk i p.2

/-- Two paths of complex structures are put together. -/
theorem exists_fieldPath_trans {q₁ q₂ : ℝ × M → ℍ[ℝ]}
    (h₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ q₁) (h₂ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ q₂)
    (h₁' : ∀ p, q₁ p * q₁ p = -1) (h₂' : ∀ p, q₂ p * q₂ p = -1)
    (h : ∀ x, q₁ (1, x) = q₂ (0, x)) :
    ∃ q : ℝ × M → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧ (∀ p, q p * q p = -1) ∧
      (∀ x, q (0, x) = q₁ (0, x)) ∧ ∀ x, q (1, x) = q₂ (1, x) := by
  let σ := Real.smoothTransition
  have h0 : ∀ {u : ℝ}, u ≤ 0 → σ u = 0 := fun h => Real.smoothTransition.zero_of_nonpos h
  have h1 : ∀ {u : ℝ}, 1 ≤ u → σ u = 1 := fun h => Real.smoothTransition.one_of_one_le h
  let q : ℝ × M → ℍ[ℝ] := fun p => q₁ (σ (3 * p.1), p.2) + q₂ (σ (3 * p.1 - 2), p.2) - q₂ (0, p.2)
  have hl : ∀ p : ℝ × M, p.1 ≤ 1 / 2 → q p = q₁ (σ (3 * p.1), p.2) := fun p hp => by
    simp only [q]
    rw [h0 (u := 3 * p.1 - 2) (by linarith), add_sub_cancel_right]
  have hr : ∀ p : ℝ × M, 1 / 2 ≤ p.1 → q p = q₂ (σ (3 * p.1 - 2), p.2) := fun p hp => by
    simp only [q]
    rw [h1 (u := 3 * p.1) (by linarith), h, add_sub_cancel_left]
  have hσ : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ fun p : ℝ × M => (σ (f p.1), p.2) := fun hf =>
    ((Real.smoothTransition.contDiff.comp hf).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨q, ((h₁.comp (hσ (contDiff_const.mul contDiff_id))).add (h₂.comp
    (hσ ((contDiff_const.mul contDiff_id).sub contDiff_const)))).sub
      (h₂.comp (contMDiff_const.prodMk contMDiff_snd)), fun p => ?_, fun x => ?_, fun x => ?_⟩
  · rcases le_total p.1 (1 / 2) with hp | hp
    · rw [hl p hp, h₁']
    · rw [hr p hp, h₂']
  · rw [hl (0, x) (by norm_num), h0 (by norm_num)]
  · rw [hr (1, x) (by norm_num), h1 (by norm_num)]

variable (I) in
/-- The identity of an open subset as a smooth map from the manifold to it. -/
theorem exists_opensMap (V : Opens M) [Nonempty V] : ∃ ρ : M → V, (∀ p : V, ρ p = p) ∧
    ContMDiffOn I I ∞ ρ V ∧ ∀ p ∈ V, ∀ v : TangentSpace I p, (mfderiv I I ρ p v : E) = v := by
  classical
  let ρ : M → V := fun p => if h : p ∈ V then ⟨p, h⟩ else Classical.arbitrary V
  have h1 : ∀ p : V, ρ p = p := fun p => dif_pos p.2
  have h2 : ∀ p (hp : p ∈ V), ContMDiffAt I I ∞ ρ p := fun p hp =>
    (contMDiffAt_subtype_iff (x := (⟨p, hp⟩ : V))).1 (contMDiffAt_id.congr_of_eventuallyEq
      (Filter.Eventually.of_forall h1))
  refine ⟨ρ, h1, fun p hp => (h2 p hp).contMDiffWithinAt, fun p hp v => ?_⟩
  have h3 := mfderiv_comp_apply (⟨p, hp⟩ : V) ((h2 p hp).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (U := V) (I := I) (n := ∞) ⟨p, hp⟩).mdifferentiableAt (by simp)) v
  rw [mfderiv_opens_subtype_val, show ρ ∘ Subtype.val = id from funext h1, mfderiv_id] at h3
  exact h3.symm

end Cylinder

/-- **Maps of cylinders with holes.**  Let a map on the cylinder over an open part `V` carry the
frames to each other up to a path, the functions up to squares and the complex structures up to a
path.  Then it lifts to the coverings. -/
theorem HoledCylinder.exists_map {C C' : HoledCylinder} {V : Opens C} (hV' : Nonempty V)
    (hV : ∀ p ∈ C.part, p.2 ∈ V) {G : ℝ × V → ℝ × C'}
    (hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ G)
    (hGU : ∀ p : ℝ × V, (p.1, (p.2 : C)) ∈ C.part → G p ∈ C'.region)
    (hGi : InjOn G {p | (p.1, (p.2 : C)) ∈ C.part})
    (hl : ∀ i, IsSquareTimes {p : ℝ × V | (p.1, (p.2 : C)) ∈ C.part}
      (fun p => C.label i (p.1, p.2)) fun p => C'.label i (G p))
    (hGf : CarriesFrame (I := 𝓘(ℝ).prod (𝓡 3)) (J := 𝓘(ℝ).prod (𝓡 3)) G
      (cylinderFrame fun i (p : V) => (C.frame i p : EuclideanSpace ℝ (Fin 3)))
      (cylinderFrame C'.frame)) {q : ℝ × (ℝ × V) → ℍ[ℝ]}
    (hq : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ p, q p * q p = -1)
    {s : ℝ × C → ℍ[ℝ]} {s' : ℝ × C' → ℍ[ℝ]} (hs : ∀ p : ℝ × V, q (0, p) = s (p.1, p.2))
    (hs' : ∀ p, q (1, p) = s' (G p)) :
    ∃ m : C.piece → C'.piece, Piece.IsPart m ∧
      Piece.CarriesField m (fun x => s (C.base x)) (fun x => s' (C'.base x)) ∧
        ∀ x (p : V), (C.base x).2 = p → C'.base (m x) = G ((C.base x).1, p) := by
  obtain ⟨ρ, hρ, hρs, hρd⟩ := exists_opensMap (𝓡 3) V
  obtain ⟨B, hB, hB0, hB1, hBG⟩ := hGf
  choose r hr hr' using hl
  let R : ℝ × C → ℝ × V := fun p => (p.1, ρ p.2)
  have hR : ∀ p ∈ C.part, (p.1, (ρ p.2 : C)) = p := fun p hp =>
    Prod.ext rfl (congrArg Subtype.val (hρ ⟨p.2, hV p hp⟩))
  have hRU : ∀ p ∈ C.part, ((R p).1, ((R p).2 : C)) ∈ C.part := fun p hp => by
    rwa [show ((R p).1, ((R p).2 : C)) = p from hR p hp]
  have hRs : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ R C.part :=
    contMDiffOn_fst.prodMk (hρs.comp contMDiffOn_snd hV)
  have hgr : ∀ i, ∀ p ∈ C.part, r i (R p) ≠ 0 ∧
      C'.label i ((G ∘ R) p) = r i (R p) ^ 2 * C.label i p := fun i p hp =>
    (hr' i (R p) (hRU p hp)).imp_right fun h =>
      h.trans (congrArg (r i (R p) ^ 2 * C.label i ·) (hR p hp))
  have hg : MapsTo (G ∘ R) C.part C'.part := fun p hp => ⟨hGU _ (hRU p hp), fun h => by
    have h1 : C'.label 0 ((G ∘ R) p) = 0 := mul_eq_zero_of_right _ h
    exact mul_ne_zero (pow_ne_zero 2 (hgr 0 p hp).1) (C.isLabelling.ne_zero 0 p hp)
      ((hgr 0 p hp).2.symm.trans h1)⟩
  have hRd : ∀ i, ∀ p ∈ C.part, (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) R p
      (cylinderFrame C.frame i p) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      cylinderFrame (fun i (p : V) => (C.frame i p : EuclideanSpace ℝ (Fin 3))) i (R p) := by
    intro i p hp
    have h1 := (mdifferentiableAt_fst (I := 𝓘(ℝ)) (I' := 𝓡 3) (x := p)).hasMFDerivAt.prodMk
      (((hρs.contMDiffAt (V.isOpen.mem_nhds (hV p hp))).mdifferentiableAt (by simp)).comp p
        (mdifferentiableAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 3))).hasMFDerivAt
    have h2 : (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) (ρ ∘ Prod.snd) p (cylinderFrame C.frame i p) :
        EuclideanSpace ℝ (Fin 3)) = (cylinderFrame C.frame i p).2 := by
      rw [mfderiv_comp_apply p ((hρs.contMDiffAt (V.isOpen.mem_nhds
        (hV p hp))).mdifferentiableAt (by simp)) mdifferentiableAt_snd, mfderiv_snd]
      exact hρd p.2 (hV p hp) _
    refine (DFunLike.congr_fun h1.mfderiv (cylinderFrame C.frame i p)).trans (Prod.ext ?_
      (h2.trans ?_))
    · rw [mfderiv_fst]
      exact Fin.cases rfl (fun _ => rfl) i
    · refine Fin.cases rfl (fun i => ?_) i
      exact congrArg (fun y : C => (C.frame i y : EuclideanSpace ℝ (Fin 3)))
        (congrArg Prod.snd (hR p hp)).symm
  have hBR : ∀ p ∈ (univ : Set ℝ) ×ˢ (C.part : Set (ℝ × C)), p.2 ∈ C.part := fun p hp => hp.2
  have hRs' : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) ∞
      (fun p : ℝ × (ℝ × C) => (p.1, R p.2)) (univ ×ˢ C.part) :=
    contMDiffOn_fst.prodMk (hRs.comp contMDiffOn_snd hBR)
  have key := IsLabelling.isPart_and_carriesField_map (hA := C.isLabelling)
    (hA' := C'.isLabelling) (hE := finrank_cylinder) (hE' := finrank_cylinder)
    (he := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
    (he' := isLocalFrameOn_cylinderFrame C'.isLocalFrameOn) hg (fun i p hp => (hgr i p hp).2)
    (hG.comp_contMDiffOn hRs)
    (fun i => (hr i).comp hRs.continuousOn hRU) (fun p hp p' hp' h => by
      have h1 := hGi (hRU p hp) (hRU p' hp') h
      rw [← hR p hp, ← hR p' hp']
      exact congrArg (fun p : ℝ × V => (p.1, (p.2 : C))) h1) (P := fun p => B (p.1, R p.2))
    (fun i j => (hB i j).comp_contMDiffOn hRs') (fun t p _ => hB0 _) (fun p _ => hB1 _)
    (fun i p hp => ?_)
    (q := fun p => q (p.1, R p.2)) (hq.comp_contMDiffOn hRs') (fun t p _ => hq1 _) (s := s)
    (s' := s') (fun p hp => (hs (R p)).trans (congrArg s (hR p hp))) fun p _ => hs' (R p)
  · refine ⟨_, key.1, key.2, fun x p hp => ?_⟩
    refine (IsLabelling.base_map _ _ x).trans (congrArg G (Prod.ext rfl ?_))
    exact (congrArg ρ hp).trans (hρ p)
  · rw [mfderiv_comp_apply p ((hG (R p)).mdifferentiableAt (by simp))
      ((hRs.contMDiffAt (C.part.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))]
    exact (congrArg (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) G (R p)) (hRd i p hp)).trans
      (hBG i (R p))

end FurtherProofs.PropertyP
