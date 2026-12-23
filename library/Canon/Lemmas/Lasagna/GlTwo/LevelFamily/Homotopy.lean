/-
Homotopic transversal paths in a level family have isotopic cobordisms.
-/
import Canon.Lemmas.Knot.Cobordism.SmoothFamily.Isotopy
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Cobordism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Homotopies of transversal paths

A homotopy of transversal paths that rest at the same two parameters near their ends sweeps out a
smooth family of link cobordisms with fixed ends, so by isotopy extension the cobordisms of its
two outer paths are isotopic.  The equations of the family, pulled back by the homotopy, give the
parametrizations.

## Main results

* `LevelFamily.IsPathCobordism.isLevelLink_zero`, `.isLevelLink_one`: the ends of a path
  cobordism are level links.
* `LevelFamily.isotopicB_of_homotopy`: invariance under homotopy.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q}

/-- A link over which a path cobordism is a cylinder near a time parametrises the level there. -/
theorem IsPathCobordism.isLevelLink_of_collar {γ : ℝ → Q} {L M K : SpaceLink}
    {S : Knot.LinkCobordism L.2 M.2} (h : W.IsPathCobordism γ S) (hγ : W.IsTransversal γ)
    {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (hcar : ∀ τ ∈ J, ∀ x, (x, τ) ∈ S.carrier ↔ x ∈ K.2.carrier)
    (hco : ∀ τ ∈ J, ∀ i s, S.coframe (K.2 i s, τ) = Knot.collarCoframe (deriv (K.2 i) s)) :
    W.IsLevelLink (γ t) K := by
  refine ⟨?_, fun U g hg i s hU a b ha hb => ?_⟩
  · ext x
    rw [← hcar t ht x, h.1]
    rfl
  have hchart : Knot.IsPositiveChart S.carrier S.coframe (Ioo (s - Real.pi) (s + Real.pi) ×ˢ J)
      fun q : ℝ × ℝ => (K.2 i q.1, q.2) := by
    refine (Knot.isPositiveChart_cylinderMap K.2 S.coframe i hJ s le_rfl
      fun τ hτ s' => ?_).of_inter_eq
      (U₀ := univ ×ˢ J) (isOpen_univ.prod hJ) ?_ (fun q hq => ⟨mem_univ _, hq.2⟩) fun _ _ => rfl
    · rw [hco τ hτ]
      exact Knot.wedge_collarCoframe_pos (K.2.deriv_ne_zero i s')
    · ext ⟨x, τ⟩
      simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and]
      exact and_congr_left fun hτ => (hcar τ hτ x).symm
  have hq : (s, t) ∈ Ioo (s - Real.pi) (s + Real.pi) ×ˢ J :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ht⟩
  have hslice : ∀ v : R3, fderiv ℝ (g ∘ pathPoint γ) (K.2 i s, t) (v, 0) =
      fderiv ℝ g (γ t, K.2 i s) (0, v) := fun v => by
    rw [fderiv_comp_pathPoint hγ.1 hg (z := (K.2 i s, t)) hU]
    simp [pathPoint]
  have hpos := (h.isPositiveFrame hγ hchart hq).2 U g hg hU (a, 0) (b, 0)
    ((hslice a).trans ha) ((hslice b).trans hb)
  rw [K.2.fderiv_cylinderMap_fst, K.2.fderiv_cylinderMap_snd] at hpos
  have h1 := frameDet_collar (deriv (K.2 i) s) a b 1 0 0 1
  simp only [one_smul, zero_smul, mul_one, mul_zero, sub_zero] at h1
  exact lt_of_lt_of_eq hpos (h1.trans (one_mul _))

/-- The first end of a path cobordism is a level link. -/
theorem IsPathCobordism.isLevelLink_zero {γ : ℝ → Q} {L M : SpaceLink}
    {S : Knot.LinkCobordism L.2 M.2} (h : W.IsPathCobordism γ S) (hγ : W.IsTransversal γ) :
    W.IsLevelLink (γ 0) L := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  exact h.isLevelLink_of_collar hγ isOpen_Iio (J := Iio ε) hε
    (fun τ hτ => (hb τ hτ).1) fun τ hτ => (hb τ hτ).2

/-- The second end of a path cobordism is a level link. -/
theorem IsPathCobordism.isLevelLink_one {γ : ℝ → Q} {L M : SpaceLink}
    {S : Knot.LinkCobordism L.2 M.2} (h : W.IsPathCobordism γ S) (hγ : W.IsTransversal γ) :
    W.IsLevelLink (γ 1) M := by
  obtain ⟨ε, hε, hb⟩ := S.top'
  exact h.isLevelLink_of_collar hγ isOpen_Ioi (J := Ioi (1 - ε)) (sub_lt_self 1 hε)
    (fun τ hτ => (hb τ hτ).1) fun τ hτ => (hb τ hτ).2

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- The derivative of the equations pulled back by a homotopy, along the space-time at one of its
parameters. -/
theorem fderiv_homotopy_slice {H : ℝ → ℝ → Q} {g : Q × R3 → ℝ × ℝ} {x : ℝ × (R3 × ℝ)}
    (hG : DifferentiableAt ℝ (fun y : ℝ × (R3 × ℝ) => g (H y.1 y.2.2, y.2.1)) x) (v : R3 × ℝ) :
    fderiv ℝ (g ∘ pathPoint (H x.1)) x.2 v =
      fderiv ℝ (fun y : ℝ × (R3 × ℝ) => g (H y.1 y.2.2, y.2.1)) x (0, v) :=
  DFunLike.congr_fun ((hG.hasFDerivAt (x := x)).comp (f := fun z => (x.1, z)) x.2
    ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2))).fderiv v

/-- The path cobordisms of a homotopy of transversal paths have families of positive
parametrizations. -/
theorem exists_familyChart_of_homotopy {H : ℝ → ℝ → Q}
    (hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2) (hW : ∀ u, W.IsTransversal (H u))
    {L M : SpaceLink} {S : ℝ → Knot.LinkCobordism L.2 M.2}
    (hS : ∀ u, W.IsPathCobordism (H u) (S u)) (u₀ : ℝ) {z₀ : R3 × ℝ}
    (hz₀ : z₀ ∈ (S u₀).carrier) :
    ∃ I V φ, Knot.IsFamilyChart (Knot.LinkCobordism.familyCarrier S) (fun u => (S u).coframe)
      I V φ ∧ ∃ q ∈ V, u₀ ∈ I ∧ φ (u₀, q) = z₀ := by
  have hcar : ∀ u z, z ∈ (S u).carrier ↔ pathPoint (H u) z ∈ W.carrier := fun u z => by
    rw [(hS u).1]; rfl
  rw [hcar] at hz₀
  obtain ⟨U, g, hg, hU₀⟩ := W.exists_equation' _ hz₀ ((hW u₀).2.2.1 z₀.2)
  obtain ⟨hU, hgs, hgz, -⟩ := W.isEquation' U g hg
  let G : ℝ × (R3 × ℝ) → ℝ × ℝ := fun y => g (H y.1 y.2.2, y.2.1)
  have hpt : ContDiff ℝ ∞ fun y : ℝ × (R3 × ℝ) => (H y.1 y.2.2, y.2.1) :=
    (hH.comp (contDiff_fst.prodMk contDiff_snd.snd)).prodMk contDiff_snd.fst
  set O := (fun y : ℝ × (R3 × ℝ) => (H y.1 y.2.2, y.2.1)) ⁻¹' U with hOdef
  have hO : IsOpen O := hU.preimage hpt.continuous
  have hG : ContDiffOn ℝ ∞ G O := hgs.comp hpt.contDiffOn (mapsTo_preimage _ U)
  have hx₀ : (u₀, z₀) ∈ O := hU₀
  have hslice : ∀ x ∈ O, ∀ v, fderiv ℝ (g ∘ pathPoint (H x.1)) x.2 v = fderiv ℝ G x (0, v) :=
    fun x hx v =>
      fderiv_homotopy_slice ((hG.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)) v
  set D := fderiv ℝ (g ∘ pathPoint (H u₀)) z₀
  obtain ⟨π, hπ, hpos⟩ := exists_positive_complement D ((hW u₀).2.2.2 U g hg z₀ ⟨hU₀, hz₀⟩)
  let π' : ℝ × (R3 × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod (π.comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hinj : Function.Injective (π'.prod (fderiv ℝ G (u₀, z₀))) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ hav
    simp only [π', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at hav
    obtain ⟨⟨rfl, hv⟩, hGv⟩ := hav
    have hDv : D v = 0 := (hslice _ hx₀ v).trans hGv
    rw [hπ.1 (a₁ := v) (a₂ := 0) (by simp [hv, hDv])]
    rfl
  have hbij : Function.Bijective (π'.prod (fderiv ℝ G (u₀, z₀))) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩
  obtain ⟨Φ, hxΦ, hΦO, hΦ, hΦs, -⟩ := exists_straightening_of_equation hO hG hx₀ π' hbij
  set σ := Φ.symm
  -- the derivative of the inverse coordinates
  have hσ : ∀ y ∈ Φ.target, ∀ v, π' (fderiv ℝ σ y v) = v.1 ∧
      fderiv ℝ G (σ y) (fderiv ℝ σ y v) = v.2 := by
    intro y hy v
    have hdσ : DifferentiableAt ℝ σ y :=
      (hΦs.contDiffAt (Φ.open_target.mem_nhds hy)).differentiableAt (by simp)
    have hdG : DifferentiableAt ℝ G (σ y) :=
      (hG.contDiffAt (hO.mem_nhds (hΦO (Φ.map_target hy)))).differentiableAt (by simp)
    have hev : (fun y' => (π' (σ y'), G (σ y'))) =ᶠ[𝓝 y] id := by
      filter_upwards [Φ.open_target.mem_nhds hy] with y' hy'
      rw [← hΦ _ (Φ.map_target hy')]
      exact Φ.right_inv hy'
    have hd : HasFDerivAt (fun y' => (π' (σ y'), G (σ y')))
        ((π'.comp (fderiv ℝ σ y)).prod ((fderiv ℝ G (σ y)).comp (fderiv ℝ σ y))) y :=
      (π'.hasFDerivAt.comp y hdσ.hasFDerivAt).prodMk (hdG.hasFDerivAt.comp y hdσ.hasFDerivAt)
    have h := DFunLike.congr_fun (hd.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hev)) v
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  set φ : ℝ × (ℝ × ℝ) → R3 × ℝ := fun w => (σ (w, 0)).2
  set A : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ × (ℝ × ℝ) → R3 × ℝ := fun v w =>
    (fderiv ℝ σ (w, 0) v).2
  set P : ℝ × (ℝ × ℝ) → ℝ := fun w => frameDet (A ((0, (1, 0)), 0) w) (A ((0, (0, 1)), 0) w)
    (A (0, (1, 0)) w) (A (0, (0, 1)) w)
  set O₁ : Set (ℝ × (ℝ × ℝ)) := {w | (w, (0 : ℝ × ℝ)) ∈ Φ.target}
  have hO₁ : IsOpen O₁ := Φ.open_target.preimage (continuous_id.prodMk continuous_const)
  have hP : ContinuousOn P O₁ := by
    have hc : ∀ i v, ContinuousOn (fun w => stCoord (A v w) i) O₁ := by
      intro i v
      have hi : Continuous fun p : R3 × ℝ => stCoord p i := by
        fin_cases i <;> simp [stCoord] <;> fun_prop
      exact hi.comp_continuousOn (((hΦs.continuousOn_fderiv_of_isOpen Φ.open_target (by simp)).comp
        (continuous_id.prodMk continuous_const).continuousOn fun w hw => hw).clm_apply
          continuousOn_const).snd
    simp only [P, frameDet, minor]
    fun_prop (disch := exact hc _ _)
  have h0 : Φ (u₀, z₀) = ((u₀, π z₀), 0) := by
    rw [hΦ _ hxΦ]
    exact Prod.ext rfl ((hgz _ hU₀).1 hz₀)
  have hw₀ : (u₀, π z₀) ∈ O₁ := show ((u₀, π z₀), (0 : ℝ × ℝ)) ∈ Φ.target from h0 ▸ Φ.map_source hxΦ
  have hσw₀ : σ ((u₀, π z₀), 0) = (u₀, z₀) := by rw [← h0]; exact Φ.left_inv hxΦ
  have hPw₀ : 0 < P (u₀, π z₀) := by
    have key : ∀ v : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ), v.1.1 = 0 →
        π (A v (u₀, π z₀)) = v.1.2 ∧ D (A v (u₀, π z₀)) = v.2 := by
      intro v hv
      have h := hσ _ hw₀ v
      have h1 : fderiv ℝ σ ((u₀, π z₀), 0) v = (0, A v (u₀, π z₀)) :=
        Prod.ext ((congrArg Prod.fst h.1).trans hv) rfl
      refine ⟨congrArg Prod.snd h.1, ?_⟩
      rw [← h.2, hσw₀, h1]
      exact hslice _ hx₀ _
    exact hpos _ _ _ _ (key _ rfl).1 (key _ rfl).2 (key _ rfl).1 (key _ rfl).2 (key _ rfl).1
      (key _ rfl).2 (key _ rfl).1 (key _ rfl).2
  obtain ⟨I, V, hI, hV, hu₀, hq₀, hIV⟩ := isOpen_prod_iff.1
    (hP.isOpen_inter_preimage hO₁ isOpen_Ioi) u₀ (π z₀) ⟨hw₀, hPw₀⟩
  have hmem : ∀ w ∈ I ×ˢ V, w ∈ O₁ ∧ 0 < P w := fun w hw => hIV hw
  have hfst : ∀ w ∈ O₁, (σ (w, 0)).1 = w.1 ∧ π (φ w) = w.2 ∧ G (σ (w, 0)) = 0 := by
    intro w hw
    have h := Φ.right_inv hw
    rw [hΦ _ (Φ.map_target hw)] at h
    exact ⟨congrArg (fun y => y.1.1) h, congrArg (fun y => y.1.2) h, congrArg Prod.snd h⟩
  have hσφ : ∀ w ∈ O₁, σ (w, 0) = (w.1, φ w) := fun w hw => Prod.ext (hfst w hw).1 rfl
  have hφT : ∀ w ∈ O₁, pathPoint (H w.1) (φ w) ∈ U ∩ W.carrier := by
    intro w hw
    have hUw : (w.1, φ w) ∈ O := hσφ w hw ▸ hΦO (Φ.map_target hw)
    refine ⟨hUw, (hgz _ hUw).2 ?_⟩
    have h := (hfst w hw).2.2
    rwa [hσφ w hw] at h
  have hφs : ContDiffOn ℝ ∞ φ O₁ :=
    (hΦs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun w hw => hw).snd
  have himg : ∀ W' ⊆ I ×ˢ V, IsOpen W' → ∃ N : Set (ℝ × (R3 × ℝ)), IsOpen N ∧
      (fun w => (w.1, φ w)) '' W' = Knot.LinkCobordism.familyCarrier S ∩ N := by
    intro W' hW' hW'o
    refine ⟨Φ.source ∩ Φ ⁻¹' (W' ×ˢ univ), Φ.continuousOn.isOpen_inter_preimage Φ.open_source
      (hW'o.prod isOpen_univ), Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hw1 := (hmem w (hW' hw)).1
      refine ⟨(hcar _ _).2 (hφT w hw1).2, ?_, ?_⟩
      · show (w.1, φ w) ∈ Φ.source
        rw [← hσφ w hw1]
        exact Φ.map_target hw1
      show Φ (w.1, φ w) ∈ W' ×ˢ univ
      rw [← hσφ w hw1, Φ.right_inv hw1]
      exact ⟨hw, trivial⟩
    · rintro x ⟨hxT, hxs, hxW, -⟩
      refine ⟨(Φ x).1, hxW, ?_⟩
      have hx2 : (Φ x).2 = 0 := by
        rw [hΦ x hxs]
        exact (hgz _ (hΦO hxs)).1 ((hcar _ _).1 hxT)
      show ((Φ x).1.1, (σ ((Φ x).1, 0)).2) = x
      rw [← hx2, show σ ((Φ x).1, (Φ x).2) = x from Φ.left_inv hxs, hΦ x hxs]
      rfl
  refine ⟨I, V, φ, ⟨hI, hV, hφs.mono fun w hw => (hmem w hw).1, fun u hu => ?_, himg⟩,
    π z₀, hq₀, hu₀, congrArg Prod.snd hσw₀⟩
  have hmap : ∀ q ∈ V, (u, q) ∈ I ×ˢ V := fun q hq => ⟨hu, hq⟩
  have hcont : ContDiffOn ℝ ∞ (fun q => φ (u, q)) V :=
    hφs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => (hmem _ (hmap q hq)).1
  refine (hS u).isPositiveChart (hW u) hV hcont (fun q hq q' hq' h => ?_) (fun V' hV' hV'o => ?_)
    fun q hq => ?_
  · have h1 := (hfst _ (hmem _ (hmap q hq)).1).2.1
    have h2 := (hfst _ (hmem _ (hmap q' hq')).1).2.1
    simp only at h h1 h2
    rw [← h1, ← h2, h]
  · obtain ⟨N, hN, hNeq⟩ := himg (I ×ˢ V') (prod_mono subset_rfl hV') (hI.prod hV'o)
    refine ⟨(fun z => (u, z)) ⁻¹' N, hN.preimage (continuous_const.prodMk continuous_id),
      Subset.antisymm ?_ fun z hz => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hNeq.subset (mem_image_of_mem (fun w => (w.1, φ w)) (⟨hu, hq⟩ : (u, q) ∈ I ×ˢ V'))
    · obtain ⟨w, hw, hwz⟩ := hNeq.symm.subset
        (show (u, z) ∈ Knot.LinkCobordism.familyCarrier S ∩ N from hz)
      obtain rfl : w.1 = u := congrArg Prod.fst hwz
      exact ⟨w.2, hw.2, congrArg Prod.snd hwz⟩
  obtain ⟨hw1, hPw⟩ := hmem _ (hmap q hq)
  have hdσ : DifferentiableAt ℝ σ ((u, q), 0) :=
    (hΦs.contDiffAt (Φ.open_target.mem_nhds hw1)).differentiableAt (by simp)
  have hzero : ∀ v : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ), v.1.1 = 0 →
      fderiv ℝ (g ∘ pathPoint (H u)) (φ (u, q)) (A v (u, q)) = v.2 := by
    intro v hv
    have h := hσ _ hw1 v
    have h1 : fderiv ℝ σ ((u, q), 0) v = (0, A v (u, q)) :=
      Prod.ext ((congrArg Prod.fst h.1).trans hv) rfl
    rw [h1, hσφ _ hw1] at h
    rw [← h.2]
    exact hslice (u, φ (u, q)) (hφT _ hw1).1 _
  have hd : ∀ v : ℝ × ℝ, fderiv ℝ (fun q => φ (u, q)) q v = A ((0, v), 0) (u, q) := fun v => by
    have h2 : HasFDerivAt (fun q => φ (u, q))
        (((ContinuousLinearMap.snd ℝ ℝ (R3 × ℝ)).comp (fderiv ℝ σ ((u, q), 0))).comp
          (((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)).prod 0)) q :=
      hdσ.hasFDerivAt.snd.comp (f := fun q : ℝ × ℝ => (((u, q) : ℝ × (ℝ × ℝ)), (0 : ℝ × ℝ))) q
        (((hasFDerivAt_const u q).prodMk (hasFDerivAt_id q)).prodMk (hasFDerivAt_const 0 q))
    rw [h2.fderiv]
    rfl
  rw [hd, hd]
  refine isPositiveFrame_of_eqn (hW u) (hφT _ hw1).2 ?_ hg (hφT _ hw1).1
    (hzero (0, (1, 0)) rfl) (hzero (0, (0, 1)) rfl) hPw
  rw [← hd, ← hd]
  refine ⟨fun U' g' hg' hU' => ?_, fun x y hxy => ?_⟩
  · have hdiff : DifferentiableAt ℝ (fun q => φ (u, q)) q :=
      (hcont.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
    have hev : ∀ᶠ q' in 𝓝 q, pathPoint (H u) (φ (u, q')) ∈ W.carrier := by
      filter_upwards [hV.mem_nhds hq] with q' hq' using (hφT _ (hmem _ (hmap q' hq')).1).2
    exact ⟨fderiv_eqn_eq_zero (hW u).1 hdiff hev hg' hU' _,
      fderiv_eqn_eq_zero (hW u).1 hdiff hev hg' hU' _⟩
  · rw [hd, hd] at hxy
    have h1 := congrArg π hxy
    have h2 : ∀ v : ℝ × ℝ, π (A ((0, v), 0) (u, q)) = v := fun v =>
      congrArg Prod.snd (hσ _ hw1 ((0, v), 0)).1
    rw [map_add, map_smul, map_smul, h2, h2, map_zero] at h1
    simpa [Prod.ext_iff] using h1

/-- **Homotopy invariance.** Transversal paths joined by a homotopy through transversal paths
that rests at the same parameters near the ends have isotopic cobordisms. -/
theorem isotopicB_of_homotopy {H : ℝ → ℝ → Q} (hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2)
    (hW : ∀ u ∈ Icc (0 : ℝ) 1, W.IsTransversal (H u))
    (hends : ∃ ε > 0, ∀ u t, (t < ε → H u t = H 0 0) ∧ (1 - ε < t → H u t = H 0 1))
    {L M : SpaceLink} (S S' : Knot.LinkCobordism L.2 M.2) (hS : W.IsPathCobordism (H 0) S)
    (hS' : W.IsPathCobordism (H 1) S') : S.IsotopicB S' := by
  obtain ⟨ε, hε, hrest⟩ := hends
  let K : ℝ → ℝ → Q := fun u => H (Real.smoothTransition u)
  have hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 p.2 :=
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hKW : ∀ u, W.IsTransversal (K u) := fun u =>
    hW _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hK0 : K 0 = H 0 := congrArg H Real.smoothTransition.zero
  have hK1 : K 1 = H 1 := congrArg H Real.smoothTransition.one
  have hKz : ∀ u, K u 0 = H 0 0 ∧ K u 1 = H 0 1 := fun u =>
    ⟨(hrest _ 0).1 hε, (hrest _ 1).2 (sub_lt_self 1 hε)⟩
  have hL : ∀ u, W.IsLevelLink (K u 0) L ∧ W.IsLevelLink (K u 1) M := fun u => by
    rw [(hKz u).1, (hKz u).2]
    exact ⟨hS.isLevelLink_zero (hW 0 (left_mem_Icc.2 zero_le_one)),
      hS.isLevelLink_one (hW 0 (left_mem_Icc.2 zero_le_one))⟩
  -- the two given cobordisms, and any path cobordisms in between
  have hex : ∀ u, ∃ T : Knot.LinkCobordism L.2 M.2, W.IsPathCobordism (K u) T ∧
      (u = 0 → T = S) ∧ (u = 1 → T = S') := by
    intro u
    by_cases h0 : u = 0
    · subst h0
      exact ⟨S, hK0.symm ▸ hS, fun _ => rfl, fun h => absurd h zero_ne_one⟩
    by_cases h1 : u = 1
    · subst h1
      exact ⟨S', hK1.symm ▸ hS', fun h => absurd h one_ne_zero, fun _ => rfl⟩
    obtain ⟨T, hT⟩ := exists_pathCobordism (hKW u) (hL u).1 (hL u).2
    exact ⟨T, hT, fun h => absurd h h0, fun h => absurd h h1⟩
  choose T hT hT0 hT1 using hex
  have hcar : ∀ u z, z ∈ (T u).carrier ↔ pathPoint (K u) z ∈ W.carrier := fun u z => by
    rw [(hT u).1]; rfl
  have hfam : Knot.LinkCobordism.IsSmoothFamily T := by
    refine ⟨fun u p hp => exists_familyChart_of_homotopy hK hKW hT u hp, fun a b => ?_, fun u₀ =>
      ⟨ε, hε, Eventually.of_forall fun u t x => ⟨fun ht => ?_, fun ht => ?_⟩⟩⟩
    · have hC := W.proper' ((fun p : ℝ × ℝ => K p.1 p.2) '' (Icc a b ×ˢ Icc 0 1))
        (image_subset_iff.2 fun p _ => (hKW p.1).2.2.1 p.2)
        ((isCompact_Icc.prod isCompact_Icc).image hK.continuous)
      have hset : Knot.LinkCobordism.familyCarrier T ∩ Icc a b ×ˢ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
          (fun y : ℝ × (R3 × ℝ) => (K y.1 y.2.2, y.2.1)) ⁻¹'
            (W.carrier ∩ ((fun p : ℝ × ℝ => K p.1 p.2) '' (Icc a b ×ˢ Icc 0 1)) ×ˢ univ) ∩
              Icc a b ×ˢ (univ ×ˢ Icc 0 1) := by
        ext ⟨u, x, t⟩
        simp only [Knot.LinkCobordism.familyCarrier, mem_inter_iff, mem_ofPred_eq, mem_prod,
          mem_preimage, mem_univ, and_true, true_and]
        exact ⟨fun h => ⟨⟨(hcar _ _).1 h.1, ⟨(u, t), h.2, rfl⟩⟩, h.2⟩,
          fun h => ⟨(hcar _ _).2 h.1.1, h.2⟩⟩
      rw [hset]
      refine ((isCompact_Icc (a := a) (b := b)).prod ((hC.image continuous_snd).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).of_isClosed_subset (s := _)
          ((hC.isClosed.preimage ((hK.continuous.comp
            (continuous_fst.prodMk continuous_snd.snd)).prodMk
            continuous_snd.fst)).inter (isClosed_Icc.prod (isClosed_univ.prod isClosed_Icc))) ?_
      rintro ⟨u, x, t⟩ ⟨hx, hu, -, ht⟩
      exact ⟨hu, ⟨_, hx, rfl⟩, ht⟩
    · rw [hcar, (hL 0).1.1]
      show (K u t, x) ∈ W.carrier ↔ (K 0 0, x) ∈ W.carrier
      rw [show K u t = H 0 0 from (hrest _ t).1 ht, (hKz 0).1]
    · rw [hcar, (hL 0).2.1]
      show (K u t, x) ∈ W.carrier ↔ (K 0 1, x) ∈ W.carrier
      rw [show K u t = H 0 1 from (hrest _ t).2 ht, (hKz 0).2]
  exact hT0 0 rfl ▸ hT1 1 rfl ▸ hfam.isotopicB

end Lasagna.GlTwo.LevelFamily

end
