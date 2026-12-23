/-
Tubes in a regular level as tubes in a three-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Crossing
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet

/-!
# Tubes in a regular level

A regular level of a function on a four-manifold is a three-manifold.  Systems of tubes in the
level are tubes in it, those off the cores of a fixed system are off its circles, and isotopies
and strip crossings in it are moves in the level.

## Main definitions

* `HandleCalculus.Cerf.levelFun g c`: the defining function of the level.

## Main results

* `HandleCalculus.Cerf.isRegularZeroSet_levelFun`;
* `HandleCalculus.Cerf.isTubes_iff_isTubeSystem`;
* `HandleCalculus.Cerf.exists_levelTubes`, `HandleCalculus.Cerf.eqvGen_isLevelMove_of_isJoinedOff`.
-/

noncomputable section

open Set Filter Function Module Manifold
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {g : M → ℝ} {c : ℝ}

/-- The function whose zero set is the level `c` of `g`. -/
def levelFun (g : M → ℝ) (c : ℝ) : Fin 1 → M → ℝ := fun _ x => g x - c

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- The zero set is the level. -/
theorem mem_zeroSet_levelFun {x : M} : x ∈ zeroSet (levelFun g c) ↔ g x = c := by
  simp [zeroSet, levelFun, sub_eq_zero]

variable [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The level of a regular value is a regular zero set. -/
theorem isRegularZeroSet_levelFun (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g)
    (hc : ∀ x, g x = c → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x ≠ 0) :
    IsRegularZeroSet (𝓡 4) 3 (levelFun g c) where
  contMDiff _ := hg.sub contMDiff_const
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  finrank_eq := finrank_euclideanSpace_fin
  surjective x hx w := by
    have hd : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => g y - c) x = mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x :=
      (((hg x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const c x)).mfderiv.trans (sub_zero _)
    obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x v ≠ (0 : ℝ) := by
      by_contra! h
      exact hc x (mem_zeroSet_levelFun.1 hx) (ContinuousLinearMap.ext h)
    set r : ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x v with hr
    refine ⟨(w 0 / r) • v, fun l => ?_⟩
    rw [Subsingleton.elim l 0]
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => g y - c) x _ = w 0
    refine (DFunLike.congr_fun hd _).trans ?_
    exact ((mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x).map_smul _ v).trans (div_mul_cancel₀ (w 0) hv)

variable (hZ : IsRegularZeroSet (𝓡 4) 3 (levelFun g c)) {m n : ℕ}

/-- The inclusion of a level has injective differential. -/
theorem injective_mfderiv_val (x : zeroSet (levelFun g c)) :
    letI := hZ.chartedSpace
    Injective (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : zeroSet (levelFun g c) → M) x) := by
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  let d := Classical.choice (hZ.nonempty_zeroSetChart x)
  have hd : d.chart.MDifferentiable (𝓡 3) (𝓡 3) :=
    mdifferentiable_of_mem_atlas ⟨x, d, rfl⟩
  have hF : MDifferentiableAt (𝓡 4) (𝓡 3) (fun y => (d.toFlat y).2) (x : M) :=
    (contDiff_snd.contMDiff.comp_contMDiffOn d.toFlat.contMDiffOn |>.contMDiffAt
      (d.toFlat.open_source.mem_nhds d.mem_source)).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)
  intro u v huv
  apply (hd.mfderiv_bijective d.mem_source).1
  rw [show (d.chart : zeroSet (levelFun g c) → EuclideanSpace ℝ (Fin 3)) =
    (fun y => (d.toFlat y).2) ∘ Subtype.val from rfl,
    mfderiv_comp x hF ((hZ.contMDiff_val x).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv (𝓡 4) (𝓡 3) (fun y => (d.toFlat y).2) (x : M)) huv

/-- Maps into a level are tubes off the circles of a system in it exactly when, read in the
manifold, they are a system of tubes in the level less its cores. -/
theorem isTubes_iff_isTubeSystem {τ : Fin n → ℝ × ℂ → zeroSet (levelFun g c)}
    {T : Fin m → ℝ × ℂ → zeroSet (levelFun g c)} :
    letI := hZ.chartedSpace
    IsTubes T ∧ IsOff τ T ↔ IsTubeSystem (g ⁻¹' {c} \ tubeCores fun a p => (τ a p : M))
      fun i p => (T i p : M) := by
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  have hcomp : ∀ i p, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p →
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (fun q => (T i q : M)) p : _ → _) =
        mfderiv (𝓡 3) (𝓡 4) Subtype.val (T i p) ∘
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p := fun i p hT => by
    show ⇑(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (Subtype.val ∘ T i) p) = _
    rw [mfderiv_comp p ((hZ.contMDiff_val _).mdifferentiableAt (by simp)) hT]
    rfl
  constructor
  · rintro ⟨hT, hoff⟩
    exact
      { contMDiff := fun i => hZ.contMDiff_val.comp (hT.contMDiff i)
        periodic := fun i t w => congrArg Subtype.val (hT.periodic i t w)
        mfderiv_injective := fun i p => by
          rw [hcomp i p ((hT.contMDiff i).mdifferentiable (by simp) p)]
          exact (injective_mfderiv_val hZ _).comp (hT.mfderiv_bijective i p).1
        injective := fun i j s t w w' e => hT.injective i j s t w w' (Subtype.ext e)
        mem := fun i p => ⟨mem_zeroSet_levelFun.1 (T i p).2, fun h => by
          obtain ⟨a, t, h⟩ := mem_iUnion.1 h
          exact hoff i a p t (Subtype.ext h.symm)⟩ }
  · intro hT
    have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) := fun i =>
      contMDiffOn_univ.1 (hZ.contMDiffOn_of_comp_val (hT.contMDiff i).contMDiffOn)
    refine ⟨⟨hs, fun i t w => Subtype.ext (hT.periodic i t w), fun i p => ?_,
      fun i j s t w w' e => hT.injective i j s t w w' (congrArg Subtype.val e)⟩,
      fun i a p t e => (hT.mem i p).2 (mem_iUnion.2 ⟨a, t, (congrArg Subtype.val e).symm⟩)⟩
    have hinj := hT.mfderiv_injective i p
    rw [hcomp i p ((hs i).mdifferentiable (by simp) p)] at hinj
    let L : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p).toLinearMap
    have h : Injective L := hinj.of_comp
    exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 h⟩

/-- A family in the level is smooth as a family in the three-manifold. -/
theorem contMDiff_levelFamily {T : ℝ → Fin m → ℝ × ℂ → zeroSet (levelFun g c)} {i : Fin m}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => (T q.1 i q.2 : M)) :
    letI := hZ.chartedSpace
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => T q.1 i q.2 :=
  letI := hZ.chartedSpace
  contMDiffOn_univ.1 (hZ.contMDiffOn_of_comp_val hT.contMDiffOn)

/-- A system of tubes in the level is, in the three-manifold, tubes. -/
theorem exists_isTubes_of_isTubeSystem {K : Fin n → ℝ × ℂ → M}
    (hK : IsTubeSystem (g ⁻¹' {c}) K) :
    letI := hZ.chartedSpace
    ∃ τ : Fin n → ℝ × ℂ → zeroSet (levelFun g c), IsTubes τ ∧ (fun a p => (τ a p : M)) = K := by
  let _ := hZ.chartedSpace
  refine ⟨fun a p => ⟨K a p, mem_zeroSet_levelFun.2 (hK.mem a p)⟩, ?_, rfl⟩
  refine ((isTubes_iff_isTubeSystem hZ (τ := fun (a : Fin 0) _ => a.elim0)).2 ?_).1
  exact { hK with mem := fun i p => ⟨hK.mem i p, fun h => by
    obtain ⟨a, -⟩ := mem_iUnion.1 h
    exact a.elim0⟩ }

/-- Isotopic systems of tubes in the level whose ends are off the cores of `K` are the ends of a
family of tubes in the three-manifold which are off the circles there. -/
theorem exists_levelTubes {K : Fin n → ℝ × ℂ → M} {T T' : Fin m → ℝ × ℂ → M}
    (hK : IsTubeSystem (g ⁻¹' {c}) K) (hT : IsTubeSystem (g ⁻¹' {c} \ tubeCores K) T)
    (hT' : IsTubeSystem (g ⁻¹' {c} \ tubeCores K) T')
    (h : AreIsotopicTubes (g ⁻¹' {c}) T T') :
    letI := hZ.chartedSpace
    ∃ (τ : Fin n → ℝ × ℂ → zeroSet (levelFun g c))
      (H : ℝ → Fin m → ℝ × ℂ → zeroSet (levelFun g c)),
      IsTubes τ ∧ (fun a p => (τ a p : M)) = K ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
      (∀ u, IsTubes (H u)) ∧ IsOff τ (H 0) ∧ IsOff τ (H 1) ∧
      (fun i p => (H 0 i p : M)) = T ∧ (fun i p => (H 1 i p : M)) = T' := by
  let _ := hZ.chartedSpace
  obtain ⟨τ, hτ, rfl⟩ := exists_isTubes_of_isTubeSystem hZ hK
  obtain ⟨G, hG, hGt, rfl, rfl⟩ := h
  set H : ℝ → Fin m → ℝ × ℂ → zeroSet (levelFun g c) := fun u i p =>
    ⟨G u i p, mem_zeroSet_levelFun.2 ((hGt u).mem i p)⟩
  refine ⟨τ, H, hτ, rfl, fun i => contMDiff_levelFamily hZ (T := H) (hG i), fun u => ?_,
    ((isTubes_iff_isTubeSystem hZ (T := H 0)).2 hT).2,
    ((isTubes_iff_isTubeSystem hZ (T := H 1)).2 hT').2, rfl, rfl⟩
  refine ((isTubes_iff_isTubeSystem hZ (τ := fun (a : Fin 0) _ => a.elim0) (T := H u)).2 ?_).1
  exact { hGt u with mem := fun i p => ⟨(hGt u).mem i p, fun h => by
    obtain ⟨a, -⟩ := mem_iUnion.1 h
    exact a.elim0⟩ }

/-- Tubes joined off the circles in the three-manifold are joined by moves in the level. -/
theorem eqvGen_isLevelMove_of_isJoinedOff {τ : Fin n → ℝ × ℂ → zeroSet (levelFun g c)}
    {T T' : Fin m → ℝ × ℂ → zeroSet (levelFun g c)}
    (h : letI := hZ.chartedSpace; IsJoinedOff τ T T') :
    Relation.EqvGen (IsLevelMove (g ⁻¹' {c}) fun a p => (τ a p : M))
      (fun i p => (T i p : M)) fun i p => (T' i p : M) := by
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  induction h with
  | rel T T' hst =>
    obtain ⟨hT, hT', hoff, hoff', hiso | ⟨i, a, θ₀, μ, b, σ, hμ, hμ1, hb, hσ, hk, hdis, hin,
      hline, hout⟩⟩ := hst
    · obtain ⟨H, hH, hHt, hHo, rfl, rfl⟩ := hiso
      exact .rel _ _ (.inl ⟨fun u j p => (H u j p : M), fun j => hZ.contMDiff_val.comp (hH j),
        fun u => (isTubes_iff_isTubeSystem hZ).1 ⟨hHt u, hHo u⟩, rfl, rfl⟩)
    · have himg : crossingMap (fun p => (τ a p : M)) θ₀ μ b σ '' crossingDomain =
          Subtype.val '' (stripMap (τ a) θ₀ μ b σ '' stripBox) := by
        rw [image_image]
        rfl
      refine .rel _ _ (.inr ⟨(isTubes_iff_isTubeSystem hZ).1 ⟨hT, hoff⟩,
        (isTubes_iff_isTubeSystem hZ).1 ⟨hT', hoff'⟩, i, a, θ₀, μ, b, σ, hμ, hμ1, hb, hσ,
        fun k hki => funext fun p => congrArg Subtype.val (congrFun (hk k hki) p),
        fun k hki => ?_, fun s w hw hs => hin s w hw ?_, fun x w hx hw => ?_,
        fun s w hw hs => congrArg Subtype.val (hout s w hw hs)⟩)
      · rw [himg, ← image_image Subtype.val (T k)]
        exact (disjoint_image_iff Subtype.val_injective).2 (hdis k hki)
      · rw [himg] at hs
        exact Subtype.val_injective.mem_set_image.1 hs
      · exact ⟨congrArg Subtype.val (hline x w hx hw).1, congrArg Subtype.val (hline x w hx hw).2⟩
  | refl T => exact .refl _
  | symm T T' _ ih => exact ih.symm _ _
  | trans T T' T'' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- If families of tubes in the three-manifold join their ends off the circles, then isotopic
systems of tubes in the level are joined by moves off the cores. -/
theorem eqvGen_isLevelMove_of {K : Fin n → ℝ × ℂ → M} {T T' : Fin m → ℝ × ℂ → M}
    (hmain : letI := hZ.chartedSpace
      ∀ (τ : Fin n → ℝ × ℂ → zeroSet (levelFun g c))
        (H : ℝ → Fin m → ℝ × ℂ → zeroSet (levelFun g c)), IsTubes τ →
        (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
          fun q : ℝ × ℝ × ℂ => H q.1 i q.2) →
        (∀ u, IsTubes (H u)) → IsOff τ (H 0) → IsOff τ (H 1) → IsJoinedOff τ (H 0) (H 1))
    (hK : IsTubeSystem (g ⁻¹' {c}) K) (hT : IsTubeSystem (g ⁻¹' {c} \ tubeCores K) T)
    (hT' : IsTubeSystem (g ⁻¹' {c} \ tubeCores K) T')
    (h : AreIsotopicTubes (g ⁻¹' {c}) T T') :
    Relation.EqvGen (IsLevelMove (g ⁻¹' {c}) K) T T' := by
  let _ := hZ.chartedSpace
  obtain ⟨τ, H, hτ, rfl, hH, hHt, h0, h1, rfl, rfl⟩ := exists_levelTubes hZ hK hT hT' h
  exact eqvGen_isLevelMove_of_isJoinedOff hZ (hmain τ H hτ hH hHt h0 h1)

end HandleCalculus.Cerf

end
