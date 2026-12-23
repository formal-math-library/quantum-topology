/-
Motions of space that make the squares of a cube picture upright.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Straightened
import Canon.Lemmas.RibbonGraph.Pushdown.PushMap
import Canon.Lemmas.RibbonGraph.Surface.CubeShrink

/-!
# Motions for pictures in a cube

An embedded cube of space and finitely many squares off it: a motion of space from the identity
carries everything into the open cube, turns the squares off the cube upright and turns upright
the squares of every diagram drawn in the cube.

## Main results

* `LatticeConjectures.Skein.exists_uprightMotion`: squares off a closed set are made upright by
  a motion that fixes the set.
* `LatticeConjectures.Skein.exists_pictureMotion`: a motion for the pictures drawn in a cube.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold Topology Quaternion

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {Θ Θ' : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The motion that does nothing. -/
theorem isSpaceMotion_snd : IsSpaceMotion Prod.snd :=
  ⟨contDiff_snd, fun _ => injective_id, fun _ x => by simp [det3], fun _ => rfl⟩

/-- One motion after another. -/
theorem IsSpaceMotion.comp (h : IsSpaceMotion Θ) (h' : IsSpaceMotion Θ') :
    IsSpaceMotion fun p => Θ' (p.1, Θ p) where
  contDiff := h'.contDiff.comp (contDiff_fst.prodMk h.contDiff)
  injective t := (h'.injective t).comp (h.injective t)
  det_pos t x :=
    Pushdown.det3_fderiv_comp_pos (g := fun y => Θ' (t, y))
      ((h'.contDiff_slice t).differentiable (by simp))
      ((h.contDiff_slice t).differentiable (by simp)) x (h.det_pos t x) (h'.det_pos t _)
  eq_id x := by rw [h.eq_id, h'.eq_id]

/-- The squash of space into the open cube is a motion. -/
theorem exists_squashMotion : ∃ Θ, IsSpaceMotion Θ ∧ range (endMap Θ) ⊆ openCube ∧
    endMap Θ = squashSpace 1 := by
  set l := Real.smoothTransition with hl
  have hlm : ∀ t, l t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have e : endMap (fun p => squashSpace (l p.1) p.2) = squashSpace 1 := by
    funext x
    simp [endMap, hl, Real.smoothTransition.one]
  refine ⟨fun p => squashSpace (l p.1) p.2, ⟨?_, fun t x y hxy => ?_, fun t x => ?_, fun x => ?_⟩,
    ?_, e⟩
  · exact contDiff_squashSpace (Real.smoothTransition.contDiff.comp contDiff_fst) contDiff_snd
  · simp only [squashSpace, Prod.mk.injEq] at hxy
    exact Prod.ext ((strictMono_squashCoord (hlm t)).injective hxy.1)
      (Prod.ext ((strictMono_squashCoord (hlm t)).injective hxy.2.1)
        ((strictMono_squashCoord (hlm t)).injective hxy.2.2))
  · exact (fderiv_squashSpace (hlm t) _).1
  · simp [hl, Real.smoothTransition.zero, squashSpace, squashCoord]
  · rw [e]
    rintro _ ⟨x, rfl⟩
    exact squashSpace_mem_openCube (right_mem_Icc.2 zero_le_one) (.inr rfl)

/-- **Disjoint squares off a closed set are turned upright by a motion fixing the set.** -/
theorem exists_uprightMotion {n : ℕ} {P : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hP : ∀ c, ContDiff ℝ ∞ (P c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (P c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, P c q = P c' q' → c = c' ∧ q = q')
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsClosed K) (hd : ∀ c, ∀ q ∈ unitSquare, P c q ∉ K) :
    ∃ Θ, IsSpaceMotion Θ ∧ (∀ x ∈ K, endMap Θ x = x) ∧
      ∀ c, IsUpright fun q => endMap Θ (P c q) := by
  suffices h : ∀ S : Finset (Fin n), ∃ Θ, IsSpaceMotion Θ ∧ (∀ x ∈ K, endMap Θ x = x) ∧
      (∀ c ∉ S, ∀ q ∈ unitSquare, endMap Θ (P c q) = P c q) ∧
      ∀ c ∈ S, IsUpright fun q => endMap Θ (P c q) by
    obtain ⟨Θ, h1, h2, -, h3⟩ := h Finset.univ
    exact ⟨Θ, h1, h2, fun c => h3 c (Finset.mem_univ c)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨_, isSpaceMotion_snd, fun _ _ => rfl, fun _ _ _ _ => rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨Θ, hΘ, hfix, hrest, hup⟩ := ih
    set K' := K ∪ ⋃ c ∈ ({a}ᶜ : Set (Fin n)), (fun q => endMap Θ (P c q)) '' unitSquare with hK'
    have hPs : ∀ c, ContDiff ℝ ∞ fun q => endMap Θ (P c q) := fun c =>
      (hΘ.contDiff_slice 1).comp (hP c)
    have hK'c : IsClosed K' := hK.union ((toFinite _).isClosed_biUnion fun c _ =>
      ((isCompact_Icc.prod isCompact_Icc).image (hPs c).continuous).isClosed)
    have hκ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => P a p.2 := (hP a).comp contDiff_snd
    obtain ⟨G, hG, hGfix, hGup, -⟩ := exists_uprightMove_one hκ (fun _ _ => himm a)
      (fun _ _ q hq q' hq' e => (hinj a a q hq q' hq' e).2)
      (K := Prod.snd ⁻¹' K') (hK'c.preimage continuous_snd) (fun s _ q hq hmem => by
        rcases hmem with hmem | hmem
        · exact hd a q hq hmem
        · simp only [mem_iUnion, mem_image] at hmem
          obtain ⟨c, hc, q', hq', e⟩ := hmem
          refine hc (hinj c a q' hq' q hq (hΘ.injective 1 ?_)).1
          exact e.trans (hrest a ha q hq).symm)
    set l := Real.smoothTransition
    set Θ₁ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => G (l p.1) 0 p.2
    have hΘ₁ : IsSpaceMotion Θ₁ :=
      ⟨hG.contDiff.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        (contDiff_const.prodMk contDiff_snd)), fun t => hG.injective (l t) 0,
        fun t x => hG.det3_pos (l t) 0 x, fun x => hG.eq_id _ (by simp [l]) 0 x⟩
    have hend : ∀ x, endMap (fun p => Θ₁ (p.1, Θ p)) x = G 1 0 (endMap Θ x) := fun x => by
      simp [endMap, Θ₁, l, Real.smoothTransition.one]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hkeep : ∀ x ∈ K', G 1 0 x = x := fun x hx => hGfix 1 0 h0 x hx
    refine ⟨_, hΘ.comp hΘ₁, fun x hx => ?_, fun c hc q hq => ?_, fun c hc => ?_⟩
    · rw [hend, hfix x hx]
      exact hkeep x (.inl hx)
    · rw [Finset.mem_insert, not_or] at hc
      rw [hend, hkeep _ (.inr (mem_iUnion₂.2 ⟨c, hc.1, mem_image_of_mem _ hq⟩))]
      exact hrest c hc.2 q hq
    · have hd : Differentiable ℝ fun q => endMap (fun p => Θ₁ (p.1, Θ p)) (P c q) :=
        (((hΘ.comp hΘ₁).contDiff_slice 1).comp (hP c)).differentiable (by simp)
      rcases eq_or_ne c a with rfl | hca
      · refine (hGup 0 h0).congr hd ?_ fun q hq => ?_
        · exact ((hG.contDiff.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).comp
            (hP c)).differentiable (by simp)
        · rw [hend, hrest c ha q hq]
      · refine (hup c ((Finset.mem_insert.1 hc).resolve_left hca)).congr hd
          ((hPs c).differentiable (by simp)) fun q hq => ?_
        rw [hend, hkeep _ (.inr (mem_iUnion₂.2 ⟨c, hca, mem_image_of_mem _ hq⟩))]

/-- Finitely many positive margins have a common one, at most `1 / 8`. -/
theorem exists_common_margin {n : ℕ} {η : Fin n → ℝ} (hη : ∀ i, 0 < η i) :
    ∃ δ, (∀ i, δ ≤ η i) ∧ δ ≤ 1 / 8 ∧ 0 < δ := by
  have hc : ∀ i, ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ η i := fun i => by
    filter_upwards [Ioo_mem_nhdsGT (hη i)] with δ hδ
    exact hδ.2.le
  have h8 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 / 8 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with δ hδ
    exact hδ.2.le
  exact ((((Filter.eventually_all.2 hc).and h8)).and self_mem_nhdsWithin).exists.imp
    fun δ h => ⟨h.1.1, h.1.2, h.2⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A positive cube of space inside the open cube is a cube over the open square. -/
theorem isSurfaceCube_surfacePt {γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hinj : InjOn γ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, γ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ γ x (1, 0, 0)) (fderiv ℝ γ x (0, 1, 0)) (fderiv ℝ γ x (0, 0, 1))) :
    IsSurfaceCube openSquareOpens fun x => surfacePt (γ x) := by
  refine ⟨(hγ.fst.prodMk hγ.snd.fst).contMDiff, hγ.snd.snd,
    fun x hx y hy e => hinj hx hy (surfacePt_injective e), fun x hx => ⟨(hmem x hx).1, ?_, ?_⟩⟩
  · exact Ioo_subset_Icc_self (hmem x hx).2
  · simp only [surfacePt, spaceDeriv_plane (hγ.differentiable (by simp) x)]
    exact hdet x hx

/-- The height of a cube over the plane grows with the last coordinate. -/
theorem fderiv_surfacePt_height {γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ x) :
    fderiv ℝ (fun y => (surfacePt (γ y)).2) x =
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
        (fderiv ℝ γ x) :=
  (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp x hγ.hasFDerivAt).fderiv

/-- **A move of the cube carried to space.** A smooth family of injective positive maps of
space that starts at the identity and moves only a compact set of the open cube moves space
inside the image of the cube. -/
theorem exists_cubeMotion {γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hinj : InjOn γ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, γ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ γ x (1, 0, 0)) (fderiv ℝ γ x (0, 1, 0)) (fderiv ℝ γ x (0, 0, 1)))
    {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hGs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) {L : Set (ℝ × ℝ × ℝ)}
    (hLK : IsCompact L) (hLc : L ⊆ openCube) (hGfix : ∀ t, ∀ x, x ∉ L → G t x = x)
    (hG0 : G 0 = id) (hGinj : ∀ t, Function.Injective (G t))
    (hGdet : ∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
      (fderiv ℝ (G t) x (0, 0, 1))) :
    ∃ Θ, IsSpaceMotion Θ ∧ (∀ t, ∀ x ∈ openCube, Θ (t, γ x) = γ (G t x)) ∧
      ∀ t y, y ∉ γ '' L → Θ (t, y) = y := by
  have hε := isSurfaceCube_surfacePt hγ hinj hmem hdet
  set ε := fun x => surfacePt (γ x)
  have hmaps : ∀ t, MapsTo (G t) openCube openCube := fun t x hx => by
    by_contra hGx
    exact hGx (by rwa [hGinj t (hGfix t _ fun h => hGx (hLc h))])
  set Θ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p => ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ (cubeMap ε (G p.1) (surfacePt p.2)) with hΘ
  have hA : ∀ y, ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ (surfacePt y) = y := fun y => rfl
  have happ : ∀ t, ∀ x ∈ openCube, Θ (t, γ x) = γ (G t x) := fun t x hx => by
    simp only [hΘ]
    rw [show surfacePt (γ x) = ε x from rfl, hε.cubeMap_apply _ hx]
    rfl
  have hoff : ∀ t y, y ∉ γ '' L → Θ (t, y) = y := fun t y hy => by
    simp only [hΘ]
    rw [cubeMap_eq_self (L := L) (fun x _ h => hGfix t x h), hA]
    rintro ⟨x, hx, e⟩
    exact hy ⟨x, hx, surfacePt_injective e⟩
  have hΘs : ContDiff ℝ ∞ Θ := by
    refine (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).contDiff.comp ?_
    have h := hε.contMDiff_cubeMap hGs hLK hLc fun t x _ => hGfix t x
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at h
    erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff.comp (contDiff_fst.prodMk
      ((contDiff_snd.fst.prodMk contDiff_snd.snd.fst).prodMk contDiff_snd.snd.snd))
  have hmot : IsSpaceMotion Θ := by
    refine ⟨hΘs, fun t x y e => ?_, fun t y => ?_, fun y => ?_⟩
    · exact surfacePt_injective (hε.cubeMap_injective (hGinj t).injOn (hmaps t)
        ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).injective e))
    · by_cases hy : y ∈ γ '' L
      · obtain ⟨x, hx, rfl⟩ := hy
        have hxo := hLc hx
        have hev : (fun y => Θ (t, y)) ∘ γ =ᶠ[𝓝 x] γ ∘ G t :=
          Filter.eventuallyEq_of_mem (isOpen_openCube'.mem_nhds hxo) fun z hz => happ t z hz
        have hγd : Differentiable ℝ γ := hγ.differentiable (by simp)
        have hGd : DifferentiableAt ℝ (G t) x :=
          ((hGs.comp (contDiff_prodMk_right t)).differentiable (by simp)) x
        have e := hev.fderiv_eq (𝕜 := ℝ)
        have hΘd : Differentiable ℝ fun y => Θ (t, y) :=
          (hΘs.comp (contDiff_prodMk_right t)).differentiable (by simp)
        rw [fderiv_comp x (hΘd _) (hγd x), fderiv_comp x (hγd _) hGd] at e
        have h3 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ =>
          det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1))) e
        simp only [ContinuousLinearMap.comp_apply] at h3
        rw [det3_map, det3_map (fderiv ℝ γ (G t x))] at h3
        have hpos : 0 < det3 (fderiv ℝ (fun y => Θ (t, y)) (γ x) (1, 0, 0))
            (fderiv ℝ (fun y => Θ (t, y)) (γ x) (0, 1, 0))
            (fderiv ℝ (fun y => Θ (t, y)) (γ x) (0, 0, 1)) *
            det3 (fderiv ℝ γ x (1, 0, 0)) (fderiv ℝ γ x (0, 1, 0)) (fderiv ℝ γ x (0, 0, 1)) :=
          h3 ▸ mul_pos (hdet _ (openCube_subset_Icc (hmaps t hxo))) (hGdet t x)
        exact (mul_pos_iff_of_pos_right (hdet x (openCube_subset_Icc hxo))).1 hpos
      · have hev : (fun y => Θ (t, y)) =ᶠ[𝓝 y] id :=
          Filter.eventuallyEq_of_mem
            ((hLK.image hγ.continuous).isClosed.isOpen_compl.mem_nhds hy)
            fun z hz => hoff t z hz
        rw [hev.fderiv_eq, fderiv_id]
        simp [det3]
    · simp only [hΘ, hG0]
      rw [cubeMap_eq_self (g := id) (L := (∅ : Set (ℝ × ℝ × ℝ))) (fun x _ _ => rfl) (by simp), hA]
  exact ⟨Θ, hmot, happ, hoff⟩

/-- **A motion that makes every diagram drawn in a cube upright.** The motion is the identity
off the image of the open cube. -/
theorem exists_cubeTiltMotion {γ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hinj : InjOn γ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, γ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ γ x (1, 0, 0)) (fderiv ℝ γ x (0, 1, 0)) (fderiv ℝ γ x (0, 0, 1)))
    {n : ℕ} (E : Fin n → Diagram A B) :
    ∃ Θ, IsSpaceMotion Θ ∧ (∀ x, x ∉ γ '' openCube → endMap Θ x = x) ∧
      MapsTo (endMap Θ) (γ '' Icc 0 1) (γ '' Icc 0 1) ∧
      ∀ i d, IsUpright fun q => endMap Θ (γ ((E i).plaque d q)) := by
  have hε := isSurfaceCube_surfacePt hγ hinj hmem hdet
  set ε := fun x => surfacePt (γ x) with hεdef
  choose η hη0 hηfig hnear hcyl hsq using fun i => (E i).exists_collar_margin
  obtain ⟨δ, hδη, hδ8, hδ⟩ := exists_common_margin hη0
  have hco : cubeCentre ∈ openCube := by
    simp only [cubeCentre]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  obtain ⟨g, a, ha, hg, hgn⟩ :=
    exists_turn_onto (hε.heightCovector_ne_zero (openCube_subset_Icc hco))
  have hg0 : g ≠ 0 := by simpa using hg 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_tilted_upward hε E ha hgn)
  set sf : ℝ := 1 - min (r / 2) (1 / 8) with hsfdef
  have hm0 : 0 < min (r / 2) (1 / 8) := lt_min (half_pos hr) (by norm_num)
  have hsf : sf ∈ Ico (7 / 8 : ℝ) 1 :=
    ⟨by linarith [min_le_right (r / 2) (1 / 8 : ℝ)], by linarith⟩
  have hsf0 : sf ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hsf.1], hsf.2⟩
  have hx₀ := cubeCentre_mem (δ := δ) hδ hδ8
  set σ : ℝ → ℝ := fun t => turnTime (moveTime t) with hσ
  have hσs : ContDiff ℝ ∞ σ := contDiff_turnTime.comp contDiff_moveTime
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun t => cubeTilt g (σ t) ∘ mainSqueeze δ cubeCentre sf t with hG
  have hGs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2 :=
    contDiff_cubeTilt hg (hσs.comp contDiff_fst) (contDiff_mainSqueeze δ cubeCentre sf)
  set L := Icc ((δ / 2, δ / 2, δ / 2) : ℝ × ℝ × ℝ) (1 - δ / 2, 1 - δ / 2, 1 - δ / 2) with hL
  have hLc : L ⊆ openCube := wideMiddle_subset hδ
  have hGfix : ∀ t, ∀ x, x ∉ L → G t x = x := fun t x hx => by
    change cubeTilt g (σ t) (mainSqueeze δ cubeCentre sf t x) = x
    rw [mainSqueeze_eq_self hδ t hx]
    exact cubeTilt_eq_self g _ fun hm => hx (middleHalf_subset (by linarith) hm)
  have hG0 : G 0 = id := by
    have h0 : σ 0 = 0 := by
      simp [hσ, moveTime, turnTime_zero, Real.smoothTransition.zero_of_nonpos]
    funext x
    simp [hG, h0, cubeTilt_of_le_half g (show (0 : ℝ) ≤ 1 / 2 by norm_num), mainSqueeze, moveTime,
      turnTime_zero, boxSqueeze_zero, Real.smoothTransition.zero_of_nonpos]
  have hG1 : G 1 = tiltedSqueeze g δ sf := by
    have h1 : σ 1 = 1 := by
      simp only [hσ]
      rw [moveTime, Real.smoothTransition.one_of_one_le (by norm_num), turnTime_one]
    simp [hG, h1, tiltedSqueeze]
  have hGinj : ∀ t, Function.Injective (G t) := fun t =>
    (cubeTilt_injective hg _).comp (mainSqueeze_properties hδ hsf0 hx₀ t).1
  have hGdet : ∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
      (fderiv ℝ (G t) x (0, 0, 1)) := fun t x =>
    Pushdown.det3_fderiv_comp_pos
      ((contDiff_cubeTilt hg contDiff_const contDiff_id).differentiable (by simp))
      ((contDiff_mainSqueeze_right δ cubeCentre sf t).differentiable (by simp)) x
      ((mainSqueeze_properties hδ hsf0 hx₀ t).2 x) (det3_cubeTilt_pos hg _ _)
  have hmaps : ∀ t, MapsTo (G t) openCube openCube := fun t x hx => by
    by_contra hGx
    exact hGx (by rwa [hGinj t (hGfix t _ fun h => hGx (hLc h))])
  obtain ⟨Θ, hmot, happ, hoff⟩ := exists_cubeMotion hγ hinj hmem hdet hGs isCompact_Icc hLc
    hGfix hG0 hGinj hGdet
  refine ⟨Θ, hmot, fun x hx => hoff 1 x fun h => hx (image_mono hLc h), ?_, fun i d q hq => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ openCube
    · exact ⟨G 1 x, openCube_subset_Icc (hmaps 1 h), (happ 1 x h).symm⟩
    · refine ⟨x, hx, (hoff 1 _ ?_).symm⟩
      rintro ⟨z, hz, e⟩
      exact h (hinj hx (openCube_subset_Icc (hLc hz)) e.symm ▸ hLc hz)
  · set Ei := (E i).plaque d
    have hmid : ∀ z, Ei z ∈ Ioo (δ : ℝ) (1 - δ) ×ˢ Ioo δ (1 - δ) ×ˢ Ioo δ (1 - δ) →
        endMap Θ (γ (Ei z)) = γ (tiltedHomothety g sf (Ei z)) := fun z hz => by
      have hI : Ei z ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) :=
        ⟨⟨hz.1.1.le, hz.2.1.1.le, hz.2.2.1.le⟩, hz.1.2.le, hz.2.1.2.le, hz.2.2.2.le⟩
      have ho : Ei z ∈ openCube :=
        ⟨⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1.1],
          by linarith [hz.2.1.2]⟩, by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
      rw [endMap, happ 1 _ ho, hG1, tiltedSqueeze_eq hδ hδ8 hsf hI]
    have hqm : Ei q ∈ Ioo (δ : ℝ) (1 - δ) ×ˢ Ioo δ (1 - δ) ×ˢ Ioo δ (1 - δ) := by
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hsq i d q hq
      have := hδη i
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hEd : Differentiable ℝ Ei := ((E i).plaque_contDiff d).differentiable (by simp)
    have hev : (fun z => endMap Θ (γ (Ei z))) =ᶠ[𝓝 q]
        fun z => γ (tiltedHomothety g sf (Ei z)) :=
      Filter.eventuallyEq_of_mem ((((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage
        hEd.continuous)).mem_nhds hqm) hmid
    rw [hev.fderiv_eq, fderiv_fun_comp (g := γ) (f := fun z => tiltedHomothety g sf (Ei z)) q
      (hγ.differentiable (by simp) _)
      (((contDiff_tiltedHomothety g sf).differentiable (by simp) _).comp q (hEd q)),
      fderiv_fun_comp q ((contDiff_tiltedHomothety g sf).differentiable (by simp) _) (hEd q)]
    simp only [ContinuousLinearMap.comp_apply, fderiv_tiltedHomothety]
    rw [quatTurn_smul, map_smul, Prod.smul_snd, Prod.smul_snd, smul_eq_mul]
    refine mul_pos (sub_pos.2 hsf.2) ?_
    have hxq : Ei q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      openCube_subset_Icc ((E i).plaque_mem_openCube d q hq)
    have h := hball (lt_of_le_of_lt (dist_tiltedHomothety_le hg0 hsf.2 hxq)
      (show 1 - sf < r by linarith [min_le_left (r / 2) (1 / 8 : ℝ)])) i d q hq
    rw [pairing_heightCovector] at h
    rw [fderiv_surfacePt_height (hγ.differentiable (by simp) _)] at h
    exact h

/-- **A motion for a picture in a cube.** Squares off the cube and the squares of the diagrams
drawn in it become upright, and space goes into the open cube. -/
theorem exists_pictureMotion {β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hβ : ContDiff ℝ ∞ β)
    (hinj : InjOn β (Icc 0 1)) (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ β x (1, 0, 0)) (fderiv ℝ β x (0, 1, 0)) (fderiv ℝ β x (0, 0, 1)))
    {n : ℕ} (E : Fin n → Diagram A B) {m : ℕ} {P : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hP : ∀ c, ContDiff ℝ ∞ (P c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (P c) q))
    (hPinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, P c q = P c' q' → c = c' ∧ q = q')
    (hd : ∀ c, ∀ q ∈ unitSquare, P c q ∉ β '' Icc 0 1) :
    ∃ Θ, IsSpaceMotion Θ ∧ range (endMap Θ) ⊆ openCube ∧
      (∀ c, IsUpright fun q => endMap Θ (P c q)) ∧
      ∀ i d, IsUpright fun q => endMap Θ (β ((E i).plaque d q)) := by
  obtain ⟨S, hS, hSc, hSe⟩ := exists_squashMotion
  have hSs : ContDiff ℝ ∞ (endMap S) := hS.contDiff_slice 1
  set γ := fun x => endMap S (β x) with hγ
  have hγs : ContDiff ℝ ∞ γ := hSs.comp hβ
  have hγinj : InjOn γ (Icc 0 1) := fun x hx y hy e => hinj hx hy (hS.injective 1 e)
  obtain ⟨Θ₁, hΘ₁, hout₁, hmaps₁, hup₁⟩ := exists_cubeTiltMotion hγs hγinj
    (fun x _ => hSc (mem_range_self _))
    (fun x hx => Pushdown.det3_fderiv_comp_pos (hSs.differentiable (by simp))
      (hβ.differentiable (by simp)) x (hdet x hx) (hS.det_pos 1 _)) E
  set P₁ := fun c q => endMap Θ₁ (endMap S (P c q)) with hP₁
  have hd₁ : ∀ c, ∀ q ∈ unitSquare, endMap S (P c q) ∉ γ '' Icc 0 1 := by
    rintro c q hq ⟨x, hx, e⟩
    exact hd c q hq ⟨x, hx, hS.injective 1 e⟩
  have hP₁e : ∀ c, ∀ q ∈ unitSquare, P₁ c q = endMap S (P c q) := fun c q hq =>
    hout₁ _ fun h => hd₁ c q hq (image_mono openCube_subset_Icc h)
  have h12 := hS.comp hΘ₁
  have hsl : ContDiff ℝ ∞ fun x => endMap Θ₁ (endMap S x) := h12.contDiff_slice 1
  obtain ⟨Θ₂, hΘ₂, hfix₂, hup₂⟩ := exists_uprightMotion
    (P := P₁) (fun c => hsl.comp (hP c)) (fun c q hq => by
      rw [show P₁ c = (fun x => endMap Θ₁ (endMap S x)) ∘ P c from rfl,
        fderiv_comp q (hsl.differentiable (by simp) _) ((hP c).differentiable (by simp) q)]
      exact (injective_of_det3_pos _ (h12.det_pos 1 _)).comp (himm c q hq))
    (fun c c' q hq q' hq' e => hPinj c c' q hq q' hq'
      (hS.injective 1 (hΘ₁.injective 1 e)))
    (isCompact_Icc.image hγs.continuous).isClosed
    fun c q hq h => hd₁ c q hq (hP₁e c q hq ▸ h)
  set Θ := fun p : ℝ × ℝ × ℝ × ℝ => S (p.1, Θ₂ (p.1, Θ₁ (p.1, S p)))
  have hΘ : IsSpaceMotion Θ := ((hS.comp hΘ₁).comp hΘ₂).comp hS
  have hS2 : ∀ v : ℝ × ℝ × ℝ, ∀ x, 0 < v.2.2 → 0 < (fderiv ℝ (endMap S) x v).2.2 := fun v x =>
    hSe ▸ (fderiv_squashSpace (right_mem_Icc.2 zero_le_one) x).2 v
  have hcomp : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, Differentiable ℝ f → IsUpright f →
      IsUpright fun q => endMap S (f q) := fun {f} hf h q hq => by
    rw [fderiv_fun_comp q (hSs.differentiable (by simp) _) (hf q)]
    exact hS2 _ _ (h q hq)
  refine ⟨Θ, hΘ, fun y => ?_, fun c => hcomp ?_ (hup₂ c), fun i d => hcomp ?_ ?_⟩
  · rintro ⟨x, rfl⟩
    exact hSc (mem_range_self _)
  · exact ((hΘ₂.contDiff_slice 1).comp (hsl.comp (hP c))).differentiable (by simp)
  · exact ((hΘ₂.contDiff_slice 1).comp (hsl.comp
      (hβ.comp ((E i).plaque_contDiff d)))).differentiable (by simp)
  · refine (hup₁ i d).congr ((((hΘ₂.contDiff_slice 1).comp (hsl.comp
      (hβ.comp ((E i).plaque_contDiff d))))).differentiable (by simp))
      (((hΘ₁.contDiff_slice 1).comp
        (hγs.comp ((E i).plaque_contDiff d))).differentiable (by simp)) fun q hq => ?_
    exact hfix₂ _ (hmaps₁ (mem_image_of_mem γ
      (openCube_subset_Icc ((E i).plaque_mem_openCube d q hq))))

end LatticeConjectures.Skein
