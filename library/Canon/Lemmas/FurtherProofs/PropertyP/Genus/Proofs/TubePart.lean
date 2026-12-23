/-
Tori in a neck around a surface have a neighbourhood which is a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Tube
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftMap

/-!
# Neighbourhoods of tori in a neck

Coordinates near a torus in a neck around a surface make the product of a torus and the plane a part
of the neck, with the complex structure of the neck.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.Tube.exists_isPart_torusHalf`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck.Tube

variable {K : SurfaceNeck} (T : K.Tube)

/-- **The neighbourhood of the torus** is a part of the neck. -/
theorem exists_isPart_torusHalf : ∃ (n : Fin 2 → ℤ)
    (φ : (torusHalf (.whole 1) n).toPiece → K.piece),
      Piece.IsPart φ ∧
      Piece.CarriesField φ (fun _ => unitI) (fun x => normalField K.normal (K.base x).2) ∧
      ∀ ζ p, K.base (φ (sheetCoordinates n ζ p)) = T.point p := by
  obtain ⟨Ψ, hΨ, hΨ1, hΨ2⟩ : ∃ Ψ : (Fin 2 → ℝ) × ℂ → K.piece,
      ContMDiff 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) ∞ Ψ ∧ (∀ p, K.base (Ψ p) = T.point p) ∧
        ∀ p i, K.isLabelling.root finrank_neck K.isLocalFrameOn i (Ψ p) = T.root i p := by
    have : Nonempty (K.isLabelling.piece finrank_neck K.isLocalFrameOn) := by
      obtain ⟨x, -⟩ := range_base.superset (T.point_mem 0)
      exact ⟨x⟩
    obtain ⟨Ψ, h1, h2⟩ := IsLabelling.exists_lift (hA := K.isLabelling) (hE := finrank_neck)
      (he := K.isLocalFrameOn) isOpen_univ T.isLocalDiffeomorph_point.contMDiff.contMDiffOn
      (fun p _ => T.point_mem p) (fun i => (T.continuous_root i).continuousOn)
      fun i p _ => T.root_sq i p
    exact ⟨Ψ, contMDiffOn_univ.1 h1, fun p => (h2 p trivial).1, fun p => (h2 p trivial).2⟩
  have hext {x y : K.piece} (h : K.base x = K.base y)
      (h' : ∀ i, K.isLabelling.root finrank_neck K.isLocalFrameOn i x =
        K.isLabelling.root finrank_neck K.isLocalFrameOn i y) : x = y := IsLabelling.ext h h'
  have hg (g : Fin 2 → ℤˣ) (s : Fin 2 → ℝ) (i : Fin 2) : (s i + if g i = 1 then 0 else 1 : ℝ) =
      s i + (if g i = 1 then 0 else 1 : ℤ) := by push_cast; rfl
  obtain ⟨ε, γ, hγ, hγ0, hγ1, hγ2, hγ3⟩ := exists_planeTurn_path T.contDiff_matrix T.det_matrix_pos
    T.periodic_matrix
  have h : IsTorusSystem (fun i => (ε i).val) fun (_ : rootsOfUnity 1 ℂ) p => Ψ p := by
    refine ⟨fun _ => hΨ, fun _ => ⟨γ, hγ, fun p => (hγ0 p).ne', fun p => ?_, hγ3, fun p i => ?_⟩,
      fun g _ s z => ?_, fun ζ ζ' p p' => ⟨fun hp => ⟨Subsingleton.elim _ _, ?_⟩, fun hp => ?_⟩⟩
    · rw [hγ1, torusAngle]
      simp
    · refine mfderiv_eq_sum_of_comp (isLocalDiffeomorph_base _) (fun j => mfderiv_base_frame j _)
        ((hΨ p).mdifferentiableAt (by simp)) (G := T.point) (.of_forall hΨ1) ?_
      rw [hγ2, hΨ1]
      exact T.mfderiv_point p i
    · refine hext ?_ fun i => ?_
      · refine (base_smul g _).trans ((hΨ1 _).trans (Eq.trans ?_ (hΨ1 _).symm))
        exact Eq.symm (T.point_eq_iff.2 ⟨rfl, fun i => ⟨_, hg g s i⟩⟩)
      · refine (IsLabelling.root_smul g i _).trans (Eq.trans ?_ (hΨ2 _ _).symm)
        rw [hΨ2, T.root_add_int i s _ z _ (hg g s)]
        rcases Int.units_eq_one_or (g i) with h | h <;> simp [h]
    · obtain ⟨h1, h2⟩ := T.point_eq_iff.1 ((hΨ1 p).symm.trans ((congrArg K.base hp).trans (hΨ1 p')))
      choose m hm using h2
      refine ⟨h1, fun i => ?_⟩
      have h3 := T.root_add_int i p'.1 p.1 p'.2 m hm
      have h4 : T.root i p = T.root i p' := by rw [← hΨ2, ← hΨ2, hp]
      have h5 : T.root i p' ≠ 0 := hΨ2 p' i ▸ IsLabelling.root_ne_zero i _
      rw [show (p.1, p'.2) = p from Prod.ext rfl h1.symm, h4, Prod.mk.eta, right_eq_mul₀ h5] at h3
      rcases Int.even_or_odd' (m i) with ⟨l, hl | hl⟩
      · exact ⟨l, by simpa [hl] using hm i⟩
      · rw [Odd.neg_one_zpow ⟨l, hl⟩] at h3
        norm_num at h3
    · obtain ⟨-, h1, h2⟩ := hp
      choose m hm using h2
      have hm' (i) : p.1 i = p'.1 i + (2 * m i : ℤ) := by simpa using hm i
      refine hext ?_ fun i => ?_
      · rw [hΨ1, hΨ1]
        exact T.point_eq_iff.2 ⟨h1, fun i => ⟨_, hm' i⟩⟩
      · have h3 := T.root_add_int i p'.1 p.1 p'.2 (fun i => 2 * m i) hm'
        rw [hΨ2, hΨ2, ← show (p.1, p'.2) = p from Prod.ext rfl h1.symm, h3, zpow_mul, zpow_ofNat,
          neg_one_sq, one_zpow, one_mul]
  obtain ⟨φ, hφ, hφc, hφΨ⟩ := h.exists_isPart (J := fun x => normalField K.normal (K.base x).2)
    (K.isStableFrame.contMDiff_normalField.comp (contMDiff_snd.comp contMDiff_base))
    (fun x => K.isStableFrame.normal_mul_self _) (fun g x => by rw [base_smul])
    fun _ s s' z hs => by
      rw [hΨ1, hΨ1]
      exact congrArg (fun t => normalField K.normal (T.band (t, z.re))) hs
  exact ⟨_, φ, hφ, hφc, fun ζ p => by rw [hφΨ, hΨ1]⟩

end FurtherProofs.PropertyP.SurfaceNeck.Tube
