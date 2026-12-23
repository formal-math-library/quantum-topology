import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.MovedStratum

/-!
# Identifications of walls moved by collar maps

Maps of the stratum of a wall and of the stratum above it, given by smooth maps with inverses,
carry the identification of the wall along when they agree in the coordinates of the deeper
stratum.

## Main definitions

* `FurtherNotions.LinkBundle.wallMap S T`: the map of graphs of identifications.

## Main results

* `FurtherNotions.LinkBundle.isWallMap_wallMap`: the moved identification.
-/

open CobordismSingularities HigherBord Set

open CobordismSingularities.StrataSmoothing (padTo padTo_apply)

open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkBundle

variable {n l R R' k i : ℕ} {ε : ℝ}

/-- The map of graphs of identifications of walls given by maps `S` and `T` of the vectors of the
stratum of the wall and of the stratum above it. -/
def wallMap (S T : PointVector → PointVector) (w : WallGraph n l) : WallGraph n l :=
  ((familyMap S w.1.1, w.1.2), T w.2)

section VectorMap

variable {ψ : (Fin R → ℝ) → Fin R' → ℝ}

/-- The points of the map of vectors depend on the points alone. -/
theorem vectorMap_fst_congr {y y' : PointVector} (h : y.1 = y'.1) :
    (vectorMap ψ y).1 = (vectorMap ψ y').1 := by
  simp only [vectorMap, h]

/-- The map of the vectors at a point is linear. -/
def vectorLin (ψ : (Fin R → ℝ) → Fin R' → ℝ) (p : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ where
  toFun v := (vectorMap ψ (p, v)).2
  map_add' v w := by
    have h := (fderiv ℝ ψ fun c => p c).map_add (fun c : Fin R => v c) fun c : Fin R => w c
    funext c
    show extendZero R' (fderiv ℝ ψ (fun c => p c)
      ((fun c : Fin R => v c) + fun c : Fin R => w c)) c = _
    rw [h]
    simp only [vectorMap, extendZero, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a v := by
    have h := (fderiv ℝ ψ fun c => p c).map_smul a fun c : Fin R => v c
    funext c
    show extendZero R' (fderiv ℝ ψ (fun c => p c) (a • fun c : Fin R => v c)) c = _
    rw [h]
    simp only [vectorMap, extendZero, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The map of points and vectors is continuous. -/
theorem continuous_vectorMap (hψ : ContDiff ℝ ∞ ψ) : Continuous (vectorMap ψ) := by
  have hext : Continuous (extendZero R') := continuous_pi fun c => by
    by_cases hc : c < R'
    · simp only [extendZero, dif_pos hc]
      exact continuous_apply _
    · simp only [extendZero, dif_neg hc]
      exact continuous_const
  have h1 : Continuous fun y : PointVector => fun c : Fin R => y.1 c :=
    continuous_pi fun c => (continuous_apply _).comp continuous_fst
  have h2 : Continuous fun y : PointVector => fun c : Fin R => y.2 c :=
    continuous_pi fun c => (continuous_apply _).comp continuous_snd
  exact (hext.comp (hψ.continuous.comp h1)).prodMk
    (hext.comp (((hψ.continuous_fderiv (by simp)).comp h1).clm_apply h2))

/-- A collar map keeps the first coordinates of points and vectors. -/
theorem IsCollarMap.vectorMap_keep {ψ : (Fin R → ℝ) → Fin R → ℝ} (h : IsCollarMap k ε ψ)
    (hψ : Differentiable ℝ ψ) (hR : k ≤ R) (y : PointVector) {c : ℕ} (hc : c < k) :
    (vectorMap ψ y).1 c = y.1 c ∧ (vectorMap ψ y).2 c = y.2 c := by
  simp only [vectorMap, extendZero, dif_pos (hc.trans_le hR)]
  exact ⟨h.keep _ ⟨c, hc.trans_le hR⟩ hc, h.fderiv_keep hψ _ _ (c := ⟨c, hc.trans_le hR⟩) hc⟩

end VectorMap

/-- The map of the vectors of a family is continuous. -/
theorem continuous_familyMap {T : PointVector → PointVector} (hT : Continuous T) :
    Continuous (familyMap (n := n) (l := l) T) := by
  have h : Continuous fun s : FamilyVector n l => T (s.1.1, s.2.1) :=
    hT.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  exact ((continuous_fst.comp h).prodMk (continuous_snd.comp continuous_fst)).prodMk
    ((continuous_snd.comp h).prodMk (continuous_snd.comp continuous_snd))

/-- **The moved identification of a wall**: it stays one when the maps have smooth inverses on the
vectors in question, keep the radial coordinate and agree in the coordinates of the deeper
stratum. -/
theorem isWallMap_wallMap {D : Set (FamilyVector n l × PointVector)} {W : Set (WallGraph n l)}
    (h : IsWallMap k i D W) (hi : i < k) (hR : k ≤ R) {φ φ' ψ ψ' : (Fin R → ℝ) → Fin R → ℝ}
    (hφ' : ContDiff ℝ ∞ φ') (hψ : ContDiff ℝ ∞ ψ) (hcol : IsCollarMap k ε ψ)
    (hinvS : ∀ p ∈ D, vectorMap φ' (vectorMap φ (p.1.1.1, p.1.2.1)) = (p.1.1.1, p.1.2.1))
    (hinv : ∀ w ∈ W, vectorMap ψ' (vectorMap ψ w.2) = w.2)
    (hproj : ∀ w ∈ W, (stratumCoords k (i + 1)).indicator (vectorMap ψ w.2).1 =
        (vectorMap φ (w.1.1.1.1, w.1.1.2.1)).1 ∧
      (stratumCoords k (i + 1)).indicator (vectorMap ψ w.2).2 =
        (vectorMap φ (w.1.1.1.1, w.1.1.2.1)).2) :
    IsWallMap k i ((fun p => (familyMap (vectorMap φ) p.1, p.2)) '' D)
      (wallMap (vectorMap φ) (vectorMap ψ) '' W) := by
  obtain ⟨ι, hW, hc, hinj, hcoord, hpt, hlin, hsm⟩ := h
  have hιW : ∀ p ∈ D, (p, ι p) ∈ W := fun p hp => hW ▸ ⟨p, hp, rfl⟩
  let S' : FamilyVector n l × PointVector → FamilyVector n l × PointVector :=
    fun p => (familyMap (vectorMap φ') p.1, p.2)
  have hS' : ∀ p ∈ D, S' (familyMap (vectorMap φ) p.1, p.2) = p := fun p hp => by
    have := hinvS p hp
    exact Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst this :) rfl)
      (Prod.ext (congrArg Prod.snd this :) rfl)) rfl
  have hS'c : Continuous S' :=
    ((continuous_familyMap (continuous_vectorMap hφ')).comp continuous_fst).prodMk continuous_snd
  refine ⟨fun p => vectorMap ψ (ι (S' p)), ?_, ?_, ?_, ?_, ?_, fun s e => ?_, ?_⟩
  · subst hW
    rw [image_image, image_image]
    refine image_congr fun p hp => ?_
    simp only [hS' p hp]
    rfl
  · refine (continuous_vectorMap hψ).comp_continuousOn (hc.comp hS'c.continuousOn ?_)
    rintro _ ⟨p, hp, rfl⟩
    rwa [hS' p hp]
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    simp only [hS' p hp, hS' q hq] at he
    have h1 : ι p = ι q := (hinv _ (hιW p hp)).symm.trans
      ((congrArg (vectorMap ψ') (congrArg Prod.fst he :)).trans (hinv _ (hιW q hq)))
    rw [hinj hp hq (Prod.ext h1 (congrArg Prod.snd he :))]
  · rintro _ ⟨p, hp, rfl⟩
    simp only [hS' p hp]
    have hr : radialCoord k i < k := by
      unfold radialCoord
      omega
    have hk := hcol.vectorMap_keep (hψ.differentiable (by simp)) hR (ι p) hr
    refine ⟨(hproj _ (hιW p hp)).1, (hproj _ (hιW p hp)).2, ?_, ?_⟩
    · rw [hk.1, (hcoord p hp).2.2.1]
    · rw [hk.2, (hcoord p hp).2.2.2]
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e1 e2
    simp only [hS' p hp, hS' q hq]
    have h1 : p.1.1 = q.1.1 := by
      rw [← hS' p hp, ← hS' q hq]
      exact Prod.ext (vectorMap_fst_congr (congrArg Prod.fst e1 :)) (congrArg Prod.snd e1 :)
    exact vectorMap_fst_congr (hpt p hp q hq h1 e2)
  · let s₀ : TotalInf n l := ((vectorMap φ' (s.1, 0)).1, s.2)
    have hs₀ : ∀ p ∈ D, (familyMap (vectorMap φ) p.1).1 = s → p.1.1 = s₀ := fun p hp hs => by
      conv_lhs => rw [← hS' p hp]
      exact Prod.ext (vectorMap_fst_congr (congrArg Prod.fst hs :)) (congrArg Prod.snd hs :)
    by_cases hex : ∃ p ∈ D, p.1.1 = s₀ ∧ p.2.1 = e
    · obtain ⟨p₀, hp₀, hp₀s, hp₀e⟩ := hex
      obtain ⟨L, hL⟩ := hlin s₀ e
      refine ⟨vectorLin ψ (ι p₀).1 ∘ₗ L ∘ₗ
        ((vectorLin φ' s.1).prodMap LinearMap.id).prodMap LinearMap.id, ?_⟩
      rintro _ ⟨p, hp, rfl⟩ e1 e2
      simp only [hS' p hp]
      have hps := hs₀ p hp e1
      have h1 : ι p = ((ι p₀).1, L (p.1.2, p.2.2)) :=
        Prod.ext (hpt p hp p₀ hp₀ (hps.trans hp₀s.symm) (e2.trans hp₀e.symm)) (hL p hp hps e2)
      have h2 : p.1.2 = (vectorLin φ' s.1 (familyMap (vectorMap φ) p.1).2.1,
          (familyMap (vectorMap φ) p.1).2.2) := by
        have h3 := congrArg (fun p => p.1.2) (hS' p hp)
        rw [← h3]
        subst e1
        rfl
      rw [h1, h2]
      rfl
    · refine ⟨0, ?_⟩
      rintro _ ⟨p, hp, rfl⟩ e1 e2
      exact absurd ⟨p, hp, hs₀ p hp e1, e2⟩ hex
  · rintro _ ⟨p₀, hp₀, rfl⟩
    obtain ⟨U, hU, hpU, r, r', Ψ, hΨ, hr⟩ := hsm p₀ hp₀
    let g : TotalInf n l → TotalInf n l := fun s => ((vectorMap φ' (s.1, 0)).1, s.2)
    have hg : Continuous g :=
      (continuous_fst.comp ((continuous_vectorMap hφ').comp
        (continuous_fst.prodMk continuous_const))).prodMk continuous_snd
    have hgp : ∀ p ∈ D, g (familyMap (vectorMap φ) p.1).1 = p.1.1 := fun p hp => by
      conv_rhs => rw [← hS' p hp]
      exact Prod.ext (vectorMap_fst_congr rfl) rfl
    have hpad : IsSmoothFamily (g ⁻¹' U) fun s e => padTo r' R (Ψ (g s) e) :=
      (hΨ.comp_param hg.continuousOn fun _ hs => hs).comp_left (padTo r' R)
    refine ⟨g ⁻¹' U, hU.preimage hg, ?_, r, R, fun s e => ψ (padTo r' R (Ψ (g s) e)),
      (IsSmoothFamily.of_contDiff hψ).comp hpad, ?_⟩
    · show g (familyMap (vectorMap φ) p₀.1).1 ∈ U
      rwa [hgp p₀ hp₀]
    rintro _ ⟨p, hp, rfl⟩ hs h0
    have hs' : p.1.1 ∈ U := by rwa [← hgp p hp]
    have h0' : p.1.2 = 0 := by
      have h3 := congrArg (fun p => p.1.2) (hS' p hp)
      have h4 : (familyMap (vectorMap φ) p.1).2 = 0 := h0
      rw [← h3]
      refine Prod.ext ?_ (congrArg Prod.snd h4 :)
      show vectorLin φ' (familyMap (vectorMap φ) p.1).1.1 (familyMap (vectorMap φ) p.1).2.1 = 0
      rw [h4]
      exact map_zero _
    obtain ⟨e, u, h1, h2⟩ := hr p hp hs' h0'
    refine ⟨e, u, h1, ?_⟩
    have hrestr : ∀ v : Fin r' → ℝ, (fun c : Fin R => extendZero r' v c) = padTo r' R v := fun v =>
      funext fun c => (padTo_apply v c).symm
    have hd : fderiv ℝ (fun e => ψ (padTo r' R (Ψ p.1.1 e))) e u =
        fderiv ℝ ψ (padTo r' R (Ψ p.1.1 e)) (padTo r' R (fderiv ℝ (Ψ p.1.1) e u)) :=
      congrArg (fun L : (Fin r → ℝ) →L[ℝ] Fin R → ℝ => L u)
        (((hψ.differentiable (by simp) _).hasFDerivAt.comp e
          ((padTo r' R).hasFDerivAt.comp e
            ((hΨ.1 _ hs').differentiable (by simp) e).hasFDerivAt)).fderiv)
    simp only [hS' p hp, hgp p hp, hd, h2, vectorMap, hrestr]

end FurtherNotions.LinkBundle
