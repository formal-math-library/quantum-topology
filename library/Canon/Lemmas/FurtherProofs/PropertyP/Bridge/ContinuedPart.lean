/-
Parts of twisted spaces continued along their ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LineHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameSign

/-!
# Parts continued along a neck

A half of a twisted space is a part of another piece up to some time on its neck.  If a cylinder of
that piece begins with the neck, then the half is a part of it up to the end of the cylinder.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_isPartOn_neck`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- Cylinders in an embedded part of a piece. -/
theorem Piece.IsPartOn.isCylinderMap_comp {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}
    {f : X → Y} {U : Set X} (hf : IsPartOn f U) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction G N] {S : Set ℝ}
    {Φ : ℝ × N → X} (h : IsCylinderMap (𝓡 4) J G S Φ) (hS : IsOpen S)
    (hU : ∀ p : ℝ × N, p.1 ∈ S → Φ p ∈ U) : IsCylinderMap (𝓡 4) J G S fun p => f (Φ p) where
  contMDiffOn := hf.contMDiffOn.comp h.contMDiffOn hU
  bijective_mfderiv p hp := by
    have h1 := hf.isLocalDiffeomorphAt (hU p hp)
    have h2 := mfderiv_comp p (h1.contMDiffAt.mdifferentiableAt (by simp))
      ((h.contMDiffAt hS hp).mdifferentiableAt (by simp))
    exact h2 ▸ (h1.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (h.bijective_mfderiv p hp)
  injOn p hp p' hp' hpp' := h.injOn hp hp' (hf.injOn (hU p hp) (hU p' hp') hpp')
  smul g t y ht := by
    rw [h.smul g t y ht, hf.map_smul g (hU (t, y) ht)]

section Part

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {Y : Piece (Fin 2 → ℤˣ) pairTwist} {a : L.toPiece → Y} {b T : ℝ}
  {Φ : ℝ × N → Y}

/-- A cylinder over the slices of the neck which begins with the neck. -/
theorem TwistedHalf.isPartOn_neck (hb : 0 < b) (ha : Piece.IsPartOn a {x | L.neckTime x < b})
    (hΦ : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) (Ioo 0 T) Φ)
    (hΦa : ∀ t y, 0 < t → t < b → Φ (t, y) = a (L.neck (t, y))) :
    Piece.IsPartOn (fun x => Φ (L.neck.symm x)) {x | 0 < L.neckTime x ∧ L.neckTime x < T} := by
  have hτ := L.isNeckTimeFunction.contMDiff.continuous
  have hn := L.isProductEnd
  let U : Opens L.toPiece := ⟨{x | 0 < L.neckTime x ∧ L.neckTime x < T},
    (isOpen_lt continuous_const hτ).inter (isOpen_lt hτ continuous_const)⟩
  have hU (g : Fin 2 → ℤˣ) : ∀ x ∈ U, g • x ∈ U := fun x hx => by
    have h1 := L.isNeckTimeFunction.smul g x
    exact ⟨hx.1.trans_eq h1.symm, h1.trans_lt hx.2⟩
  have h1 {x : L.toPiece} (hx : x ∈ U) : (L.neck.symm x).1 ∈ Ioo 0 T := by
    rw [hn.fst_symm hx.1]
    exact hx
  have h2 {x : L.toPiece} (hx : x ∈ U) : L.neck (L.neck.symm x) = x :=
    L.neck.right_inv (hn.target_eq.superset hx.1)
  have h3 {x : L.toPiece} (hx : x ∈ U) :
      ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod J) ∞ L.neck.symm x :=
    hn.contMDiffOn_symm.contMDiffAt (L.neck.open_target.mem_nhds (hn.target_eq.superset hx.1))
  have h4 {x : L.toPiece} (hx : x ∈ U) :
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun x => Φ (L.neck.symm x)) x :=
    (hΦ.contMDiffAt isOpen_Ioo (h1 hx)).comp x (h3 hx)
  have h5 {t : ℝ} (ht : t ∈ Ioo 0 T) (y : N) : L.neck (t, y) ∈ U := by
    have h6 := hn.height (t, y) ht.1
    exact ⟨ht.1.trans_eq h6.symm, h6.trans_lt ht.2⟩
  have h6 {t : ℝ} (ht : 0 < t) (y : N) : L.neck.symm (L.neck (t, y)) = (t, y) :=
    L.neck.left_inv (hn.mem_source ht)
  -- the derivative
  have h7 {x : L.toPiece} (hx : x ∈ U) :
      Bijective (mfderiv (𝓡 4) (𝓡 4) (fun x => Φ (L.neck.symm x)) x) := by
    have h8 : (fun p => Φ (L.neck.symm (L.neck p))) =ᶠ[𝓝 (L.neck.symm x)] Φ := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (h1 hx).1] with p hp
      exact congrArg Φ (h6 hp p.2)
    have h9 := mfderiv_comp (L.neck.symm x) (g := fun x => Φ (L.neck.symm x)) (f := L.neck)
      (((h2 hx).symm ▸ h4 hx).mdifferentiableAt (by simp))
      ((hn.contMDiffAt (h1 hx).1).mdifferentiableAt (by simp))
    rw [h2 hx] at h9
    have h10 := hΦ.bijective_mfderiv _ (h1 hx)
    rw [h8.mfderiv_eq.symm.trans h9] at h10
    exact (Bijective.of_comp_iff _
      (hn.isProductPart.isCylinderMap.bijective_mfderiv (L.neck.symm x) (h1 hx).1)).1 h10
  have h8 : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ fun x : U => Φ (L.neck.symm x) := fun x => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun y => (h4 y.2).comp y (contMDiff_subtype_val y)) ?_
    rw [Piece.mfderiv_restrict ((h4 x.2).mdifferentiableAt (by simp))]
    exact h7 x.2
  obtain ⟨B, hB, hB0, hB'⟩ := exists_frameMatrix h8 (L.toPiece.restrict U hU).isLocalFrameOn
    Y.isLocalFrameOn
  refine Piece.isPartOn_iff_isPart_restrict (U := U) (hU := hU).2 ⟨fun x x' h => ?_, h8.contMDiff,
    fun g x => ?_, fun x => ⟨B x, ?_, hB' x⟩⟩
  · have h9 := hΦ.injOn (h1 x.2) (h1 x'.2) h
    exact Subtype.ext ((h2 x.2).symm.trans ((congrArg L.neck h9).trans (h2 x'.2)))
  · have h9 := (hn.symm_smul g x.2.1).1
    exact (congrArg Φ h9).trans (hΦ.smul g _ _ (h1 x.2))
  · have hT : 0 < T := (h1 x.2).1.trans (h1 x.2).2
    set y := (L.neck.symm x.1).2
    let γ (s : Ioo 0 T) : U := ⟨L.neck (s, y), h5 s.2 y⟩
    have hγ : Continuous γ := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun s =>
      (L.neck.continuousAt (hn.mem_source s.2.1)).comp
        (f := fun s : Ioo 0 T => ((s : ℝ), y)) (by fun_prop)) _
    have hD : Continuous fun s => (B (γ s)).det := (Continuous.matrix_det
      (continuous_matrix fun i j => (hB i j).continuous)).comp hγ
    have : PreconnectedSpace (Ioo 0 T) := Subtype.preconnectedSpace isPreconnected_Ioo
    have h9 : γ ⟨(L.neck.symm x.1).1, h1 x.2⟩ = x := Subtype.ext (h2 x.2)
    obtain ⟨s, hs, hsb⟩ : ∃ s ∈ Ioo 0 T, s < b := by
      obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hb hT)
      exact ⟨s, ⟨hs, hs'.trans_le (min_le_right _ _)⟩, hs'.trans_le (min_le_left _ _)⟩
    have h10 : 0 < (B (γ ⟨s, hs⟩)).det := by
      have h11 : L.neckTime (L.neck (s, y)) < b := (hn.height (s, y) hs.1).trans_lt hsb
      obtain ⟨C, hC, hC'⟩ := ha.exists_matrix h11
      have h12 : (fun x => Φ (L.neck.symm x)) =ᶠ[𝓝 (L.neck (s, y))] a := by
        filter_upwards [((isOpen_lt continuous_const hτ).inter (isOpen_lt hτ
          continuous_const)).mem_nhds ⟨(h5 hs y).1, h11⟩] with z hz
        have h13 := hn.fst_symm hz.1
        exact (hΦa _ _ (hz.1.trans_eq h13.symm) (h13.trans_lt hz.2)).trans
          (congrArg a (L.neck.right_inv (hn.target_eq.superset hz.1)))
      have h13 : B (γ ⟨s, hs⟩) = C := by
        have h14 : (mfderiv (𝓡 4) (𝓡 4) (fun x : U => Φ (L.neck.symm x)) (γ ⟨s, hs⟩) :
            EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) =
              mfderiv (𝓡 4) (𝓡 4) a (L.neck (s, y)) :=
          (Piece.mfderiv_restrict (x := γ ⟨s, hs⟩) ((h4 (h5 hs y)).mdifferentiableAt
            (by simp))).trans h12.mfderiv_eq
        refine matrix_eq_of_sum_smul_eq Y.isLocalFrameOn fun i => (hB' _ i).symm.trans
          ((congrArg (fun D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
            D (L.toPiece.frame i (L.neck (s, y)))) h14).trans ((hC' i).trans ?_))
        exact congrArg (fun z => (∑ j, C i j • Y.frame j z : EuclideanSpace ℝ (Fin 4)))
          h12.self_of_nhds.symm
      rwa [h13]
    by_contra! h11
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hD ⟨_, (h9.symm ▸ h11 :)⟩ ⟨_, h10.le⟩
    exact hB0 _ hr

/-- **A part continued along the neck.** -/
theorem TwistedHalf.exists_isPartOn_neck (hb : 0 < b) (ha : Piece.IsPartOn a {x | L.neckTime x < b})
    (hΦ : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) (Ioo 0 T) Φ)
    (hΦa : ∀ t y, 0 < t → t < b → Φ (t, y) = a (L.neck (t, y)))
    (hd : ∀ x t y, L.neckTime x ≤ 0 → b ≤ t → t < T → a x ≠ Φ (t, y)) (hbT : b ≤ T) :
    ∃ ψ : L.toPiece → Y, Piece.IsPartOn ψ {x | L.neckTime x < T} ∧
      (∀ x, L.neckTime x < b → ψ x = a x) ∧
      ∀ t y, 0 < t → t < T → ψ (L.neck (t, y)) = Φ (t, y) := by
  classical
  have hn := L.isProductEnd
  have h1 := isPartOn_neck hb ha hΦ hΦa
  let ψ (x : L.toPiece) : Y := if L.neckTime x < b then a x else Φ (L.neck.symm x)
  have h2 (x) (hx : L.neckTime x < b) : ψ x = a x := if_pos hx
  have h3 (x) (hx : 0 < L.neckTime x) : ψ x = Φ (L.neck.symm x) := by
    by_cases hxb : L.neckTime x < b
    · have h4 := hn.fst_symm hx
      exact (h2 x hxb).trans ((congrArg a (L.neck.right_inv (hn.target_eq.superset hx))).symm.trans
        (hΦa _ _ (hx.trans_eq h4.symm) (h4.trans_lt hxb)).symm)
    · exact if_neg hxb
  have h4 : {x | L.neckTime x < T} =
      {x | L.neckTime x < b} ∪ {x | 0 < L.neckTime x ∧ L.neckTime x < T} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun hx => lt_of_lt_of_le hx hbT) And.right⟩
    exact (lt_or_ge (L.neckTime x) b).imp_right fun hxb => ⟨hb.trans_le hxb, hx⟩
  refine ⟨ψ, h4 ▸ (ha.congr h2).union (h1.congr fun x hx => h3 x hx.1) fun x hx y hy hxy => ?_, h2,
    fun t y ht htT => ?_⟩
  · have key (x y) (hx : L.neckTime x < b) (hy : L.neckTime y < b ∨ 0 < L.neckTime y ∧
        L.neckTime y < T) (hxy : ψ x = ψ y) : x = y := by
      by_cases hyb : L.neckTime y < b
      · exact ha.injOn hx hyb ((h2 x hx).symm.trans (hxy.trans (h2 y hyb)))
      obtain ⟨hy, hyT⟩ := hy.resolve_left hyb
      rcases le_or_gt (L.neckTime x) 0 with hx0 | hx0
      · have h5 := hn.fst_symm hy
        exact absurd ((h2 x hx).symm.trans (hxy.trans (h3 y hy)))
          (hd x _ _ hx0 ((not_lt.1 hyb).trans_eq h5.symm) (h5.trans_lt hyT))
      · exact h1.injOn ⟨hx0, hx.trans_le hbT⟩ ⟨hy, hyT⟩
          ((h3 x hx0).symm.trans (hxy.trans (h3 y hy)))
    rcases hx with hx | hx
    · exact key x y hx hy hxy
    · rcases hy with hy | hy
      · exact (key y x hy (.inr hx) hxy.symm).symm
      · exact h1.injOn hx hy ((h3 x hx.1).symm.trans (hxy.trans (h3 y hy.1)))
  · have h5 := hn.height (t, y) ht
    rw [h3 _ (ht.trans_eq h5.symm), L.neck.left_inv (hn.mem_source ht)]

end Part

end FurtherProofs.PropertyP
