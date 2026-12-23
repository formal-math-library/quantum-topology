/-
The level over a regular parameter of a family is an oriented link.
-/
import Canon.Lemmas.GordonLitherland.LineLink
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Path

/-!
# Level links exist

Over a regular parameter the level is a compact set which is a line in charts, so the image of a
link; on each of its components the co-orientation gives a constant sign to the direction, so
reversing some components gives the level link.

## Main results

* `LevelFamily.exists_isLevelLink`: level links exist.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The coordinates `(r, (a, b)) ↦ (a, b, r)`. -/
def lineCoordinates : (ℝ × ℝ × ℝ) ≃L[ℝ] R3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.2.1, p.2.2, p.1]
      invFun := fun x => (x 2, x 0, x 1)
      map_add' := fun p p' => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

theorem planeDet_eq_frameDet (v a b : R3) :
    planeDet v a b = frameDet (v, 0) (0, 1) (a, 0) (b, 0) := by
  have h := frameDet_collar v a b 1 0 0 1
  simp at h
  exact h.symm

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {q : Q}

/-- Coordinates of space in which the level is a coordinate line. -/
theorem exists_levelStraightening (hq : W.IsRegular q) {x : R3} (hx : (q, x) ∈ W.carrier) :
    ∃ (U : Set (Q × R3)) (g : Q × R3 → ℝ × ℝ) (Φ : OpenPartialHomeomorph R3 (ℝ × ℝ × ℝ)),
      W.IsEquation U g ∧ x ∈ Φ.source ∧ (∀ y ∈ Φ.source, (q, y) ∈ U) ∧
      (∀ y ∈ Φ.source, (Φ y).2 = g (q, y)) ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧
      ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ z ∈ Φ.target, ∀ v, fderiv ℝ g (q, Φ.symm z) (0, fderiv ℝ Φ.symm z v) = v.2 := by
  obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hx hq.1
  obtain ⟨hUo, hgs, -, -⟩ := W.isEquation' U g hg
  set G : R3 → ℝ × ℝ := fun y => g (q, y)
  have hU₀ : IsOpen (Prod.mk q ⁻¹' U) := hUo.preimage (continuous_const.prodMk continuous_id)
  have hG : ContDiffOn ℝ ∞ G (Prod.mk q ⁻¹' U) :=
    hgs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => hy
  have hGd : ∀ y, (q, y) ∈ U → ∀ v, fderiv ℝ G y v = fderiv ℝ g (q, y) (0, v) := fun y hy v => by
    have h : HasFDerivAt G ((fderiv ℝ g (q, y)).comp (ContinuousLinearMap.inr ℝ Q R3)) y :=
      ((hgs.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right q y)
    rw [h.fderiv]
    rfl
  obtain ⟨π, hπ⟩ := exists_complement (F := ℝ) (fderiv ℝ G x) (fun y => by
    obtain ⟨v, hv⟩ := hq.2 U g hg x ⟨hU, hx⟩ y
    exact ⟨v, (hGd x hU v).trans hv⟩) (by simp)
  obtain ⟨Φ, hxΦ, hΦU, hΦ, hΦs, -⟩ := exists_straightening_of_equation hU₀ hG hU π hπ
  have hsm : ContDiffOn ℝ ∞ Φ Φ.source :=
    ((π.contDiff.contDiffOn).prodMk (hG.mono hΦU)).congr hΦ
  refine ⟨U, g, Φ, hg, hxΦ, fun y hy => hΦU hy, fun y hy => by rw [hΦ y hy], hsm, hΦs,
    fun z hz v => ?_⟩
  have hy := hΦU (Φ.map_target hz)
  rw [← hGd _ hy]
  have hev : (fun z' => G (Φ.symm z')) =ᶠ[𝓝 z] Prod.snd := by
    filter_upwards [Φ.open_target.mem_nhds hz] with z' hz'
    have h := Φ.right_inv hz'
    rw [hΦ _ (Φ.map_target hz')] at h
    exact congrArg Prod.snd h
  have hd : HasFDerivAt (fun z' => G (Φ.symm z'))
      ((fderiv ℝ G (Φ.symm z)).comp (fderiv ℝ Φ.symm z)) z :=
    ((hG.contDiffAt (hU₀.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hΦs.contDiffAt (Φ.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_snd.congr_of_eventuallyEq hev)) v

/-- **Level links exist.** -/
theorem exists_isLevelLink (hq : W.IsRegular q) : ∃ L : SpaceLink, W.IsLevelLink q L := by
  classical
  set K := {x : R3 | (q, x) ∈ W.carrier}
  have hK : IsCompact K := by
    have h := (W.proper' {q} (singleton_subset_iff.2 hq.1) isCompact_singleton).image continuous_snd
    have heq : K = Prod.snd '' (W.carrier ∩ {q} ×ˢ univ) := by
      ext x
      constructor
      · exact fun hx => ⟨(q, x), ⟨hx, rfl, trivial⟩, rfl⟩
      · rintro ⟨⟨q', x'⟩, ⟨hx, hq', -⟩, rfl⟩
        obtain rfl : q' = q := hq'
        exact hx
    rwa [heq]
  obtain ⟨m, c, hc⟩ := Knot.GordonLitherland.exists_link_of_lineCharts hK fun x hx => by
    obtain ⟨U, g, Φ, hg, hxΦ, hΦU, hΦ2, hΦs, hΦi, -⟩ := exists_levelStraightening hq hx
    set χ := Φ.trans lineCoordinates.toHomeomorph.toOpenPartialHomeomorph
    have hsrc : χ.source = Φ.source := by simp [χ]
    have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ R3 := by
      rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
      intro e he
      rw [chartedSpaceSelf_atlas] at he
      subst he
      have h1 : ContDiffOn ℝ ∞ χ χ.source := by
        rw [hsrc]
        exact lineCoordinates.contDiff.comp_contDiffOn hΦs
      have h2 : ContDiffOn ℝ ∞ χ.symm χ.target :=
        hΦi.comp lineCoordinates.symm.contDiff.contDiffOn fun y hy => by simpa [χ] using hy
      constructor <;> rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] <;>
        simp [contDiffPregroupoid] <;> first
        | exact ⟨by simpa using h1, by simpa using h2⟩
        | exact ⟨by simpa using h2, by simpa using h1⟩
    refine ⟨χ, hχ, hsrc ▸ hxΦ, fun y hy => ?_⟩
    rw [hsrc] at hy
    have h := (W.isEquation' U g hg).2.2.1 (q, y) (hΦU y hy)
    show (q, y) ∈ W.carrier ↔ _
    rw [h, ← hΦ2 y hy]
    simp [χ, lineCoordinates, Prod.ext_iff]
  have hT := hq.isTransversal_const
  have hmem : ∀ i s, (q, c i s) ∈ W.carrier := fun i s =>
    (Set.ext_iff.1 hc _).1 (mem_iUnion.2 ⟨i, s, rfl⟩)
  set P : Fin m → ℝ → Prop := fun i s =>
    W.IsPositiveFrame (fun _ => q) (c i s, 0) (deriv (c i) s, 0) (0, 1)
  have hframe : ∀ i s, W.IsTangentFrame (fun _ => q) (c i s, 0) (deriv (c i) s, 0) (0, 1) := by
    intro i s
    refine ⟨fun U g hg hU => ⟨?_, ?_⟩, fun x y h => ?_⟩
    · have hd : HasDerivAt (fun s' => (c i s', (0 : ℝ))) (deriv (c i) s, 0) s :=
        ((c.contDiff i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s 0)
      have h := fderiv_eqn_eq_zero contDiff_const hd.differentiableAt
        (Eventually.of_forall (hmem i)) hg hU (1 : ℝ)
      rwa [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
    · rw [fderiv_comp_pathPoint contDiff_const hg hU]
      simp [pathPoint]
      exact map_zero _
    · simp [Prod.ext_iff] at h
      exact ⟨h.1.resolve_right (c.deriv_ne_zero i s), h.2⟩
  have hloc : ∀ i, IsLocallyConstant (P i) := by
    refine fun i => (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    obtain ⟨U, g, Φ, hg, hxΦ, hΦU, -, hΦs, hΦi, hd⟩ := exists_levelStraightening hq (hmem i s)
    set n : ℝ × ℝ → ℝ → R3 := fun v s' => fderiv ℝ Φ.symm (Φ (c i s')) (0, v)
    set f : ℝ → ℝ := fun s' => planeDet (deriv (c i) s') (n (1, 0) s') (n (0, 1) s')
    have hev : ∀ᶠ s' in 𝓝 s, c i s' ∈ Φ.source :=
      (c.contDiff i).continuous.continuousAt.eventually (Φ.open_source.mem_nhds hxΦ)
    have hn : ∀ v, ContinuousAt (n v) s := fun v => by
      have h1 : ContinuousAt (fun s' => Φ (c i s')) s :=
        (Φ.continuousAt hxΦ).comp (c.contDiff i).continuous.continuousAt
      have h2 : ContinuousAt (fderiv ℝ Φ.symm) (Φ (c i s)) :=
        ((hΦi.continuousOn_fderiv_of_isOpen Φ.open_target (by simp))).continuousAt
          (Φ.open_target.mem_nhds (Φ.map_source hxΦ))
      exact (h2.comp (f := fun s' => Φ (c i s')) h1).clm_apply continuousAt_const
    have hf : ContinuousAt f s := by
      have hco : ∀ j, Continuous fun x : R3 => x j := fun j => by fun_prop
      have hv : ∀ j, ContinuousAt (fun s' => deriv (c i) s' j) s := fun j =>
        ((hco j).comp ((c.contDiff i).continuous_deriv (by simp))).continuousAt
      have ha : ∀ v j, ContinuousAt (fun s' => n v s' j) s := fun v j =>
        (hco j).continuousAt.comp (f := n v) (hn v)
      simp only [f, planeDet]
      fun_prop (disch := first | exact hv _ | exact ha _ _)
    have hiff : ∀ s', c i s' ∈ Φ.source → (P i s' ↔ 0 < f s') ∧ f s' ≠ 0 := by
      intro s' hs'
      have hU := hΦU _ hs'
      have key : ∀ v, fderiv ℝ (g ∘ pathPoint fun _ : ℝ => q) (c i s', 0) (n v s', 0) = v := by
        intro v
        rw [fderiv_comp_pathPoint contDiff_const hg (z := (c i s', 0)) hU]
        have h := hd _ (Φ.map_source hs') (0, v)
        rw [Φ.left_inv hs'] at h
        simpa [pathPoint, n] using h
      simp only [f, planeDet_eq_frameDet]
      exact ⟨⟨fun h => h U g hg hU _ _ (key _) (key _),
        isPositiveFrame_of_eqn (z := (c i s', 0)) hT (hmem i s') (hframe i s') hg hU (key _) (key _)⟩,
        frameDet_ne_zero ((hframe i s').1 U g hg hU).1 ((hframe i s').1 U g hg hU).2
          (hframe i s').2 (key _) (key _)⟩
    obtain ⟨h0, h1⟩ := hiff s hxΦ
    rcases lt_or_gt_of_ne h1 with h | h
    · filter_upwards [hev, hf.eventually (Iio_mem_nhds h)] with s' hs' (hf' : f s' < 0)
      exact propext ⟨fun hp => absurd ((hiff s' hs').1.1 hp) (not_lt.2 hf'.le),
        fun hp => absurd (h0.1 hp) (not_lt.2 h.le)⟩
    · filter_upwards [hev, hf.eventually (Ioi_mem_nhds h)] with s' hs' (hf' : 0 < f s')
      exact propext ⟨fun _ => h0.2 h, fun _ => (hiff s' hs').1.2 hf'⟩
  set ε : Fin m → Bool := fun i => !decide (P i 0)
  refine ⟨⟨m, c.reorient ε⟩, ?_, fun U g hg i s hU a b ha hb => ?_⟩
  · show (c.reorient ε).carrier = K
    rw [Knot.Link.carrier_reorient, hc]
  · show 0 < planeDet _ a b
    rw [planeDet_eq_frameDet]
    have hsame : ∀ s', P i s' ↔ P i 0 := fun s' =>
      iff_of_eq ((hloc i).apply_eq_of_preconnectedSpace s' 0)
    have hat : ∀ {s' : ℝ}, (q, c i s') ∈ U → fderiv ℝ g (q, c i s') (0, a) = (1, 0) →
        fderiv ℝ g (q, c i s') (0, b) = (0, 1) →
          fderiv ℝ (g ∘ pathPoint fun _ : ℝ => q) (c i s', 0) (a, 0) = (1, 0) ∧
            fderiv ℝ (g ∘ pathPoint fun _ : ℝ => q) (c i s', 0) (b, 0) = (0, 1) :=
      fun {s'} hU' ha' hb' => by
        rw [fderiv_comp_pathPoint contDiff_const hg (z := (c i s', 0)) hU',
          fderiv_comp_pathPoint contDiff_const hg (z := (c i s', 0)) hU']
        exact ⟨by simpa [pathPoint] using ha', by simpa [pathPoint] using hb'⟩
    by_cases hp : P i 0
    · have hflip : ∀ s', (c.reorient ε) i s' = c i s' := fun s' => by
        simp [ε, hp, Knot.Link.flip]
      simp only [hflip, funext hflip] at hU ha hb ⊢
      obtain ⟨ha', hb'⟩ := hat hU ha hb
      exact (hsame s).2 hp U g hg hU _ _ ha' hb'
    · have hflip : ∀ s', (c.reorient ε) i s' = c i (-s') := fun s' => by
        simp [ε, hp, Knot.Link.flip]
      simp only [hflip, funext hflip, deriv_comp_neg] at hU ha hb ⊢
      obtain ⟨ha', hb'⟩ := hat hU ha hb
      have hne := frameDet_ne_zero ((hframe i (-s)).1 U g hg hU).1 ((hframe i (-s)).1 U g hg hU).2
        (hframe i (-s)).2 ha' hb'
      have hneg : ¬ 0 < frameDet (deriv (c i) (-s), 0) (0, 1) (a, 0) (b, 0) := fun h =>
        hp ((hsame (-s)).1 (isPositiveFrame_of_eqn (z := (c i (-s), 0)) hT (hmem i (-s)) (hframe i (-s)) hg hU ha' hb' h))
      have h := frameDet_change_left (deriv (c i) (-s), 0) (0, 1) (a, 0) (b, 0) (-1) 0 0 1
      simp at h
      rw [h]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hneg) hne)

end LevelFamily

end Lasagna.GlTwo

end
