/-
A collar of a rounded product which is horizontal along the rim.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.EndBlend
import Canon.Lemmas.Manifold.CollarOfGerm
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.ImmersionLift
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollarChange
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct
import Canon.Lemmas.WRT.PointStateSpace.Relabel
import Canon.FurtherTheorems.GraphLikeBasis

/-!
# Horizontal collars of a rounded product

The collar of a rounded product `{(x, t) | t² ≤ ρ x}` can be chosen such that it is horizontal near
the rim, the points of the boundary of level zero.  The level of a given collar is moved towards its
value on the boundary, near the rim; there `ρ` increases along the collar, so the new one stays
inside.  A handlebody with the new collar has the same flat vectors.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_levelCollar`: the collar.
* `FurtherTheorems.GraphLikeBasis.IsPlanarHandlebody.exists_levelCollar`: the handlebody with it.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Filter Function Manifold

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Injective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : Type*} [TopologicalSpace G]
  {K : ModelWithCorners ℝ V G} {Q : Type*} [TopologicalSpace Q] [ChartedSpace G Q]

/-- A smooth map of the half-open cylinder over `N` is an immersion at a point of the bottom if it
is one on the bottom and crosses the level of a function which is constant there. -/
theorem injective_mfderiv_of_halfLineRate {g : EuclideanHalfSpace 1 × N → Q} {σ : Q → ℝ} {y : N}
    (hg : ContMDiff ((𝓡∂ 1).prod J) K ∞ g) (hσ : ContMDiff K 𝓘(ℝ, ℝ) ∞ σ) {a : ℝ}
    (h0 : ∀ y, σ (g (halfLineMk 0, y)) = a)
    (hr : halfLineRate (I := J) (σ ∘ g) (halfLineMk 0, y) ≠ 0)
    (hd : Injective (mfderiv J K (fun y => g (halfLineMk 0, y)) y)) :
    Injective (mfderiv ((𝓡∂ 1).prod J) K g (halfLineMk 0, y)) := by
  have hs : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ (σ ∘ g) := hσ.comp hg
  let L : EuclideanSpace ℝ (Fin 1) × E →L[ℝ] V :=
    mfderiv ((𝓡∂ 1).prod J) K g (halfLineMk 0, y)
  let Ls : EuclideanSpace ℝ (Fin 1) × E →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) (σ ∘ g) (halfLineMk 0, y)
  let Lσ : V →L[ℝ] ℝ := mfderiv K 𝓘(ℝ, ℝ) σ (g (halfLineMk 0, y))
  have hchain : ∀ v, Ls v = Lσ (L v) := fun v =>
    congrArg (fun T => T v) (mfderiv_comp (halfLineMk 0, y)
      (hσ.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)))
  have hLw : ∀ w, L (0, w) = mfderiv J K (fun y => g (halfLineMk 0, y)) y w := fun w =>
    (mfderiv_prod_eq_add_apply (p := (halfLineMk 0, y))
      (v := ((0, w) : EuclideanSpace ℝ (Fin 1) × E)) (hg.mdifferentiableAt (by simp))).trans
      ((congrArg (· + _) (map_zero _)).trans (zero_add _))
  have hsw : ∀ w, Ls (0, w) = 0 := fun w => by
    have h1 := mfderiv_prod_eq_add_apply (p := (halfLineMk 0, y))
      (v := ((0, w) : EuclideanSpace ℝ (Fin 1) × E)) (hs.mdifferentiableAt (by simp))
    refine h1.trans ?_
    rw [show (fun z : N => (σ ∘ g) (halfLineMk 0, z)) = fun _ => a from funext h0, mfderiv_const]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  refine (injective_iff_map_eq_zero L).2 fun ⟨u, w⟩ hv => ?_
  have hsplit : ((u, w) : EuclideanSpace ℝ (Fin 1) × E) =
      u 0 • ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), 0) + (0, w) := by
    refine Prod.ext ?_ (by simp)
    ext j
    rw [Subsingleton.elim j 0]
    simp
  have hu : u 0 = 0 := by
    have h1 : Ls (u, w) = 0 := by rw [hchain, hv, map_zero]
    rw [hsplit, map_add, map_smul, hsw, add_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right hr
  rw [hu, zero_smul, zero_add] at hsplit
  rw [hsplit, hLw] at hv
  rw [hsplit, hd (hv.trans (map_zero _).symm)]
  rfl

end Injective

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ρ : F → ℝ} [T2Space F] [IsManifold (𝓡 2) ∞ F] {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  [CompactSpace X] {κ : X → F × ℝ} {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- **A collar which is horizontal along the rim.**  The collar of a rounded product can be changed
so that it stays at level zero over all points of level zero, and is not changed where it does so
already. -/
theorem exists_levelCollar (hκ : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ)
    (hinj : Injective κ)
    (hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y))
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {c : EuclideanHalfSpace 1 × S → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hb : ∀ y, (𝓡∂ (2 + 1)).IsBoundaryPoint (c (halfLineMk 0, y))) :
    ∃ c' : EuclideanHalfSpace 1 × S → X,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c' ∧ Injective c' ∧
      (∀ y, c' (halfLineMk 0, y) = c (halfLineMk 0, y)) ∧ ∃ d : ℝ, 0 < d ∧
      ∀ q : EuclideanHalfSpace 1 × S, halfLineCoord q.1 < d →
        |(κ (c (halfLineMk 0, q.2))).2| < d → (κ (c' q)).2 = (κ (c (halfLineMk 0, q.2))).2 ∧
          ((κ (c q)).2 = (κ (c (halfLineMk 0, q.2))).2 → c' q = c q) := by
  set k : EuclideanHalfSpace 1 × S → F × ℝ := fun q => κ (c q) with hk
  have hks : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ k := hκ.comp hc.contMDiff
  have hσ := contMDiff_sub_sq hρ
  have hus : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun q => ρ (k q).1 :=
    hρ.comp (contMDiff_fst.comp hks)
  have hτs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun q => (k q).2 := contMDiff_snd.comp hks
  have hss : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun q => ρ (k q).1 - (k q).2 ^ 2 :=
    hσ.comp hks
  have hle : ∀ y, (κ y).2 ^ 2 ≤ ρ (κ y).1 := fun y => hr.subset (mem_range_self y)
  have hk0 : ∀ y, ρ (k (halfLineMk 0, y)).1 - (k (halfLineMk 0, y)).2 ^ 2 = 0 := fun y =>
    sub_eq_zero.2 (le_antisymm (not_lt.1 fun h =>
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 (hb y)
        ((isInteriorPoint_iff_sq_lt hκ hinj hbij hρ hr h0 _).2 h)) (hle _))
  have h00 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  set ru : S → ℝ := fun y => halfLineRate (I := 𝓡 2) (fun q => ρ (k q).1) (halfLineMk 0, y) with hru
  set rτ : S → ℝ := fun y => halfLineRate (I := 𝓡 2) (fun q => (k q).2) (halfLineMk 0, y) with hrτ
  -- the rates of the functions which interpolate between the level and the collar
  have hder : ∀ y (b : ℝ), HasDerivWithinAt (fun t => ρ (k (halfLineMk t, y)).1 -
      ((k (halfLineMk t, y)).2 - b * ((k (halfLineMk t, y)).2 - (k (halfLineMk 0, y)).2)) ^ 2)
      (ru y - 2 * (k (halfLineMk 0, y)).2 * ((1 - b) * rτ y)) (Ici 0) 0 := fun y b => by
    have h1 := hasDerivWithinAt_halfLine (I := 𝓡 2) hus le_rfl y
    have h2 := hasDerivWithinAt_halfLine (I := 𝓡 2) hτs le_rfl y
    refine (h1.sub ((h2.sub ((h2.sub_const (k (halfLineMk 0, y)).2).const_mul b)).pow
      2)).congr_deriv ?_
    simp only [Pi.sub_apply, sub_self, mul_zero, sub_zero, hru, hrτ]
    push_cast
    ring
  have hspos : ∀ y, 0 < ru y - 2 * (k (halfLineMk 0, y)).2 * rτ y := fun y => by
    have h1 := halfLineRate_pos_of_bottom hss (fun q => sub_nonneg.2 (hle _)) hk0 (y := y)
      fun h => ?_
    · have h2 := hder y 0
      simp only [zero_mul, sub_zero, one_mul] at h2
      rwa [(uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h2
        (hasDerivWithinAt_halfLine (I := 𝓡 2) hss le_rfl y)]
    · refine mfderiv_sub_sq_ne_zero hρ h0 (k (halfLineMk 0, y)) (hk0 y).le
        (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨w, rfl⟩ := (hbij (c (halfLineMk 0, y))).2 v
      obtain ⟨w, rfl⟩ :=
        ((hc (halfLineMk 0, y)).mfderivToContinuousLinearEquiv (by simp)).surjective w
      have h1 := mfderiv_comp (halfLineMk 0, y) (hσ.mdifferentiableAt (by simp))
        (hks.mdifferentiableAt (by simp))
      have h2 := mfderiv_comp (halfLineMk 0, y) (hκ.mdifferentiableAt (by simp))
        (hc.contMDiff.mdifferentiableAt (by simp) (x := (halfLineMk 0, y)))
      have h3 := DFunLike.congr_fun (h1.symm.trans h.2) w
      rw [show mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) k (halfLineMk 0, y) = _
        from h2] at h3
      exact h3
  -- near the level zero the function of the surface increases
  have hruc : Continuous ru :=
    (continuous_halfLineRate (I := 𝓡 2) hus).comp (continuous_const.prodMk continuous_id)
  have hk0c : Continuous fun y => (k (halfLineMk 0, y)).2 :=
    hτs.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨η, hη, hηru⟩ :=
    (isOpen_lt continuous_const hruc).isClosed_compl.isCompact.exists_forall_le'
    (f := fun y => |(k (halfLineMk 0, y)).2|) (a := 0) hk0c.abs.continuousOn fun y hy =>
      abs_pos.2 fun h => hy (by
        have := hspos y
        rw [h, mul_zero, zero_mul, sub_zero] at this
        exact this)
  set φ : ℝ → ℝ := fun t => Real.smoothTransition (2 * (1 - (t / η) ^ 2)) with hφ
  have hφs : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_id.div_const η).pow 2)))
  have hφ1 : ∀ t, |t| < η / 2 → φ t = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : (t / η) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq.2 (by
      rw [abs_div, abs_of_pos hη, abs_of_pos (one_half_pos : (0 : ℝ) < 1 / 2), div_le_iff₀ hη]
      linarith)
    linarith
  have hφη : ∀ y, φ (k (halfLineMk 0, y)).2 ≠ 0 → 0 < ru y := fun y hy => by
    by_contra h
    refine hy (Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.2 ?_)))
    rw [div_pow, one_le_div (by positivity), ← sq_abs (k (halfLineMk 0, y)).2]
    exact pow_le_pow_left₀ hη.le (hηru y h) 2
  -- the germ of the new collar in the thickened surface
  set k' : EuclideanHalfSpace 1 × S → F × ℝ := fun q => ((k q).1,
    (k q).2 - φ (k (halfLineMk 0, q.2)).2 * ((k q).2 - (k (halfLineMk 0, q.2)).2)) with hk'
  have hk'0 : ∀ y, k' (halfLineMk 0, y) = k (halfLineMk 0, y) := fun y => by simp [hk']
  have hτ0s : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun q : EuclideanHalfSpace 1 × S => (k (halfLineMk 0, q.2)).2 :=
    hτs.comp (contMDiff_const.prodMk contMDiff_snd)
  have hk's : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ k' :=
    (contMDiff_fst.comp hks).prodMk (hτs.sub ((hφs.contMDiff.comp hτ0s).mul (hτs.sub hτ0s)))
  have hs's : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun q => ρ (k' q).1 - (k' q).2 ^ 2 :=
    hσ.comp hk's
  have hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (fun q => ρ (k' q).1 - (k' q).2 ^ 2)
      (halfLineMk 0, y) := fun y => by
    rw [(uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
      (hasDerivWithinAt_halfLine (I := 𝓡 2) hs's le_rfl y) (hder y (φ (k (halfLineMk 0, y)).2))]
    have h1 := hspos y
    have h2 : 0 ≤ φ (k (halfLineMk 0, y)).2 := Real.smoothTransition.nonneg _
    have h3 : φ (k (halfLineMk 0, y)).2 ≤ 1 := Real.smoothTransition.le_one _
    rcases eq_or_ne (φ (k (halfLineMk 0, y)).2) 0 with h | h
    · rw [h]
      linarith
    · have h4 := mul_pos (h2.lt_of_ne' h) (hφη y h)
      have h5 := mul_nonneg (sub_nonneg.2 h3) h1.le
      linarith
  obtain ⟨ε, hε, hmono⟩ := exists_strictMonoOn_halfLine hs's hrate
  obtain ⟨θ, hθ, hθd, hθid, hθlt⟩ := exists_contDiff_squeeze hε
  have hθ0 : θ 0 = 0 := hθid 0 (by positivity)
  have hθnn : ∀ t, 0 ≤ t → 0 ≤ θ t := fun t ht => hθ0 ▸ (strictMono_of_deriv_pos hθd).monotone ht
  set sq : EuclideanHalfSpace 1 × S → EuclideanHalfSpace 1 × S := Prod.map (halfLineMap θ) id
  have hsq : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ sq :=
    ((isLocalDiffeomorph_halfLineMap_of_deriv_pos hθ hθd hθ0).prodMap
      (Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph).contMDiff
  have hsq1 : ∀ q, halfLineCoord q.1 ≤ ε / 4 → sq q = q := fun q hq =>
    prodMap_halfLineMap_of_eq (hθid _ hq)
  have hmem : ∀ q, ∃ x, κ x = k' (sq q) := fun q => by
    refine hr.superset (show (k' (sq q)).2 ^ 2 ≤ ρ (k' (sq q)).1 from sub_nonneg.1 ?_)
    have h1 : halfLineCoord (halfLineMap θ q.1) ∈ Icc 0 ε := by
      rw [halfLineCoord_map (hθnn _ (halfLineCoord_nonneg _))]
      exact ⟨hθnn _ (halfLineCoord_nonneg _), (hθlt _).le⟩
    have h2 := (hmono q.2).monotoneOn ⟨le_rfl, hε.le⟩ h1 h1.1
    simp only [halfLineMk_coord, hk'0, hk0] at h2
    exact h2
  choose g hg using hmem
  have hgc : Continuous g := (hκ.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff.2
    ((hk's.comp hsq).continuous.congr fun q => (hg q).symm)
  have hgs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ g :=
    contMDiff_of_immersion_comp hκ (fun x => (hbij x).1) (hk's.comp hsq) hgc hg
  have hg0 : ∀ y, g (halfLineMk 0, y) = c (halfLineMk 0, y) := fun y =>
    hinj (by rw [hg, hsq1 _ (by rw [h00]; positivity), hk'0])
  have hgl : ∀ y, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ g (halfLineMk 0, y) := by
    intro y
    have hgi : Injective
        (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) g (halfLineMk 0, y)) := by
      refine injective_mfderiv_of_halfLineRate hgs (hσ.comp hκ) (a := 0)
        (fun y => by rw [hg0]; exact hk0 y) ?_ ?_
      · have hev : (fun q => ρ (k' q).1 - (k' q).2 ^ 2) =ᶠ[𝓝 (halfLineMk 0, y)]
            ((fun q => ρ q.1 - q.2 ^ 2) ∘ κ) ∘ g :=
          eventually_of_mem ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
            continuous_const).mem_nhds (show halfLineCoord (halfLineMk 0) < ε / 4 by
              rw [h00]; positivity)) fun q hq => by
            show _ = ρ (κ (g q)).1 - (κ (g q)).2 ^ 2
            rw [hg, hsq1 q (le_of_lt hq)]
        exact ((hrate y).trans_eq (DFunLike.congr_fun hev.mfderiv_eq _)).ne'
      · rw [funext hg0]
        have h1 := mfderiv_comp (I := 𝓡 2) (I' := (𝓡∂ 1).prod (𝓡 2)) (I'' := 𝓡∂ (2 + 1)) y
          ((hc (halfLineMk 0, y)).mdifferentiableAt (by simp))
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
        rw [mfderiv_prod_right] at h1
        exact fun v w h => congrArg Prod.snd
          (((hc (halfLineMk 0, y)).mfderivToContinuousLinearEquiv (by simp)).injective
            ((DFunLike.congr_fun h1 v).symm.trans (h.trans (DFunLike.congr_fun h1 w))))
    let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) g (halfLineMk 0, y)
    exact isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hgs y
      ⟨hgi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
        (by simp)).1 hgi⟩ (Eventually.of_forall fun y' => by rw [hg0]; exact hb y')
  obtain ⟨c', hc', hc'i, δ, hδ, hc'g⟩ := exists_collar_eq_germ hgc
    (fun y y' h => by
      simp only [hg0] at h
      exact congrArg Prod.snd (hci h)) hgl
  refine ⟨c', hc', hc'i, fun y => by rw [hc'g _ (by rw [h00]; exact hδ), hg0],
    min (min δ (ε / 4)) (η / 2), lt_min (lt_min hδ (by positivity)) (half_pos hη),
    fun q hq hq0 => ?_⟩
  have hκq : κ (c' q) = ((k q).1, (k (halfLineMk 0, q.2)).2) := by
    have hq' := hq.trans_le (min_le_left _ _)
    rw [hc'g _ (hq'.trans_le (min_le_left _ _)), hg, hsq1 _ (hq'.le.trans (min_le_right _ _))]
    refine Prod.ext rfl ?_
    show (k q).2 - φ (k (halfLineMk 0, q.2)).2 * ((k q).2 - (k (halfLineMk 0, q.2)).2) = _
    rw [hφ1 _ (hq0.trans_le (min_le_right _ _)), one_mul, sub_sub_cancel]
  exact ⟨(congrArg Prod.snd hκq :), fun h => hinj (hκq.trans (Prod.ext rfl h.symm))⟩

variable {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {S E : ExtendedSurface} {P : BandedPoints S}
  [IsEmpty E.surface.carrier] {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

/-- **The collar of a handlebody may be horizontal along the whole rim**: with such a collar it has
the same flat vectors. -/
theorem IsPlanarHandlebody.exists_levelCollar (h : IsPlanarHandlebody G o point P H κ) :
    ∃ (H' : ExtendedBordismB E S) (κ' : H'.toBordismB.carrier → F × ℝ),
      IsPlanarHandlebody G o point P H' κ' ∧
      Nonempty (H'.toBordismB.carrier ≃ₜ H.toBordismB.carrier) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < d →
        |(κ' (H'.toBordismB.outCollar (halfLineMk 0, q.2))).2| < d →
          (κ' (H'.toBordismB.outCollar q)).2 =
            (κ' (H'.toBordismB.outCollar (halfLineMk 0, q.2))).2) ∧
      ∀ {p : ℕ} {A : ℂˣ}, HasUniqueValues p A → ∀ {loop : Fin g → Fin nE} {colour : Fin nE → ℕ}
        {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {n : Fin g → ℕ}
        {s : Finset (Σ i, Fin (n i))} {w : PointStateSpace p A P},
        IsFlatVector G loop H' κ' colour D s w ↔ IsFlatVector G loop H κ colour D s w := by
  obtain ⟨ρ, hρ, hr, hρc, hρ0⟩ := h.range_eq
  have hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y) := fun y => by
    obtain ⟨A, hA, -⟩ := h.preserves y
    rw [show (⇑(mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y)) = A from
      funext fun v => (hA v).symm]
    exact A.bijective
  obtain ⟨c, hc, hci, hc0, d, hd, hcd⟩ := GraphLikeBasis.exists_levelCollar h.contMDiff
    h.injective hbij hρ hr hρ0 H.toBordismB.isLocalDiffeomorph_outCollar
    H.toBordismB.injective_outCollar fun y => H.toBordismB.boundary_eq.superset
      (Or.inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  obtain ⟨δ, hδ, hlevel⟩ := h.level
  have hB : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.2 ∈ P.cableSet →
      halfLineCoord q.1 < min d δ → H.toBordismB.outCollar q = c q := by
    rintro ⟨r, _⟩ ⟨j, t, ht, rfl⟩ hq
    have ht' := Skein.cableStrand_mem_Icc (finSigmaFinEquiv.symm j).2 ht
    have h0 := hlevel (finSigmaFinEquiv.symm j).1 0 ⟨le_rfl, hδ⟩ _ ht'
    refine ((hcd _ (hq.trans_le (min_le_left _ _))
      ((congrArg abs h0).trans_lt (abs_zero.trans_lt hd))).2 (Eq.trans ?_ h0.symm)).symm
    have := hlevel (finSigmaFinEquiv.symm j).1 (halfLineCoord r)
      ⟨halfLineCoord_nonneg r, hq.trans_le (min_le_right _ _)⟩ _ ht'
    rwa [halfLineMk_coord] at this
  refine ⟨⟨H.toBordismB.withOutCollar c hc hci hc0, H.weight⟩, κ, ?_, ⟨.refl _⟩, ?_, ?_⟩
  · exact
      { contMDiff := h.contMDiff
        injective := h.injective
        preserves := h.preserves
        range_eq := h.range_eq
        inside := fun x hx => (h.inside x hx).imp fun y hy => ⟨hy.1, fun hyb =>
          (hy.2 hyb).imp fun i => Exists.imp fun t ht => ⟨ht.1, (hc0 _).trans ht.2⟩⟩
        ends := fun i => (h.ends i).imp fun e he => ⟨he.1, he.2.1, he.2.2.imp fun ε hε =>
          ⟨hε.1, fun t ht => (congrArg κ (hc0 _)).trans (hε.2 t ht)⟩⟩
        points := fun e he => (h.points e he).imp fun i hi => (congrArg κ (hc0 _)).trans hi
        level := ⟨min d δ, lt_min hd hδ, fun i r hr t ht =>
          (hcd (halfLineMk r, P.interval i t)
            ((halfLineCoord_mk_of_nonneg hr.1).trans_lt (hr.2.trans_le (min_le_left _ _)))
            (by rw [hlevel i 0 ⟨le_rfl, hδ⟩ t ht, abs_zero]; exact hd)).1.trans
              (hlevel i 0 ⟨le_rfl, hδ⟩ t ht)⟩
        directed := fun i j hij => (h.directed i j hij).imp fun L hL => ⟨hL.1, by
          simpa only [BordismB.withOutCollar, hc0] using hL.2⟩
        isEmpty := h.isEmpty
        holes := h.holes
        retract := h.retract }
  · have h0 := fun y => congrArg (fun x => (κ x).2) (hc0 y)
    exact ⟨d, hd, fun q hq hq0 =>
      (hcd q hq ((congrArg abs (h0 _)).symm.trans_lt hq0)).1.trans (h0 _).symm⟩
  · intro p A hu loop colour D n s w
    constructor
    · rintro ⟨C, Z, l, T, K, hT, h1, h2, h3, h4, h5, h6, rfl⟩
      have hT' : P.IsTangle H.toBordismB.outCollar T := hT.of_collar hc
        H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous
        H.toBordismB.injective_outCollar hc0 (lt_min hd hδ) fun q hq hqd => (hB q hq hqd).symm
      refine ⟨C, Z, l, T, K, hT', h1, h2, h3, ?_, h5, h6,
        hu.mk_eq_mk_withOutCollar hc hci hc0 (lt_min hd hδ) hB hT' hT⟩
      simpa only [BordismB.withOutCollar, hc0] using h4
    · rintro ⟨C, Z, l, T, K, hT, h1, h2, h3, h4, h5, h6, rfl⟩
      have hT' : P.IsTangle c T := hT.of_collar H.toBordismB.isLocalDiffeomorph_outCollar
        hc.contMDiff.continuous hci (fun y => (hc0 y).symm) (lt_min hd hδ) hB
      refine ⟨C, Z, l, T, K, hT', h1, h2, h3, ?_, h5, h6,
        (hu.mk_eq_mk_withOutCollar hc hci hc0 (lt_min hd hδ) hB hT hT').symm⟩
      simpa only [BordismB.withOutCollar, hc0] using h4

end FurtherTheorems.GraphLikeBasis
