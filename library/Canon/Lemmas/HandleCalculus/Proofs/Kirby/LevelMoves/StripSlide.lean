/-
A strip crossing of the core of a surgered tube is a slide over that tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Slide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange

/-!
# Strip crossings of a surgered core

A surgery on a tube exchanges the angle of the tube with that of its normal disc, so it carries a
strip about the new core to a meridian region of the old tube.  Two tubed links which differ by a
crossing of the new core in a strip are therefore, read in the old manifold beside the tube, two
systems of tubes of a level which differ by a slide over the tube.

## Main results

* `HandleCalculus.IsLevelCopy.exists_slide_of_stripCrossing`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold IsSurgeryExchange unitPoint)

namespace HandleCalculus

open Cerf

variable {Y Z : ClosedOrientedManifold 3} {n m : ℕ}

/-- A tube of period one read with the period `2π`. -/
private theorem isTubes_circle {P : ℝ × ℂ → Y.carrier}
    (hP : Canon.IsTubeSystem fun _ : Fin 1 => P) :
    IsTubes fun (_ : Fin 1) (p : ℝ × ℂ) => P (p.1 / (2 * Real.pi), p.2) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ P := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hP.isLocalDiffeomorph 0).contMDiff
  have hb : ∀ q, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) P q) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact fun q => ((hP.isLocalDiffeomorph 0 q).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hΨ : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1 / (2 * Real.pi), p.2) := by fun_prop
  have hΨd : ∀ p, Bijective (fderiv ℝ (fun p : ℝ × ℂ => (p.1 / (2 * Real.pi), p.2)) p) :=
      fun p => by
    have e : (fun p : ℝ × ℂ => (p.1 / (2 * Real.pi), p.2)) = fun q : ℝ × ℂ =>
        ((fun s => s / (2 * Real.pi)) q.1, id q.2 + (((fun _ => 0) q.1 : ℝ) : ℂ)) := by simp
    rw [e]
    refine bijective_fderiv_shear (contDiff_id.div_const _) contDiff_const contDiff_id ?_
      (by rw [fderiv_id]; exact injective_id)
    simp [Real.pi_ne_zero]
  exact
    { contMDiff := fun _ => hs.comp (contMDiff_prod_of_contDiff hΨ)
      periodic := fun _ t w => by
        rw [show (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 by field_simp]
        exact hP.periodic 0 _ w
      mfderiv_bijective := fun _ p => bijective_mfderiv_comp_prod hs hΨ (hb _) (hΨd p)
      injective := fun i l s t w w' e => by
        obtain ⟨-, hw, q, hq⟩ := hP.eq_imp 0 0 _ _ e
        refine ⟨Subsingleton.elim i l, hw, -q, ?_⟩
        field_simp at hq
        push_cast
        linarith }

/-- Tubes squeezed, with the narrowing of one more tube inserted at `k`. -/
private theorem exists_tubes_insert {T : ℝ × ℂ → Y.carrier} (hT : IsTubes fun _ : Fin 1 => T)
    {V : Fin m → ℝ × ℂ → Y.carrier} (hV : IsTubes V) {k : Fin n} (e : {l // l ≠ k} ≃ Fin m)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hav : ∀ l s w t z, ‖w‖ ≤ 2 → V l (s, w) ≠ T (t, shrinkDisc r z)) :
    ∃ S : Fin n → ℝ × ℂ → Y.carrier, IsTubes S ∧
      (∀ p, S k p = T (p.1, shrinkDisc r p.2)) ∧
      ∀ l p, S l.1 p = V (e l) (p.1, squeeze p.2) := by
  have hcomp : ∀ {q : ℕ} {U : Fin q → ℝ × ℂ → Y.carrier} (_ : IsTubes U) {g : ℂ → ℂ},
      ContDiff ℝ ∞ g → Injective g → (∀ w, Injective (fderiv ℝ g w)) →
      IsTubes fun i (p : ℝ × ℂ) => U i (p.1, g p.2) := by
    intro q U hU g hg hgi hgd
    refine isTubes_comp (S := univ) (Ψ := fun _ (p : ℝ × ℂ) => (p.1, g p.2)) hU.contMDiff
      hU.periodic (fun i s w _ => hU.mfderiv_bijective i _)
      (fun i l s t w _ w' _ => hU.injective i l s t w w')
      (fun _ => contDiff_fst.prodMk (hg.comp contDiff_snd))
      (fun _ t w => by simp) (fun _ a b h => Prod.ext (congrArg Prod.fst h :)
        (hgi (congrArg Prod.snd h :))) (fun _ p => ?_) fun _ _ => mem_univ _
    have hΨ : (fun p : ℝ × ℂ => (p.1, g p.2)) =
        fun q : ℝ × ℂ => (id q.1, g q.2 + (((fun _ => 0) q.1 : ℝ) : ℂ)) := by simp
    rw [hΨ]
    exact bijective_fderiv_shear contDiff_id contDiff_const hg (by simp) (hgd _)
  have h1 := hcomp hT (contDiff_shrinkDisc hr.le hr1) (shrinkDisc_injective hr hr1)
    (fderiv_shrinkDisc_injective hr hr1)
  have h2 := hcomp hV contDiff_squeeze (injective_squeezeMix le_rfl zero_le_one (by norm_num))
    (injective_fderiv_squeezeMix le_rfl zero_le_one (by norm_num))
  let S : Fin n → ℝ × ℂ → Y.carrier := fun i p =>
    if h : i = k then T (p.1, shrinkDisc r p.2) else V (e ⟨i, h⟩) (p.1, squeeze p.2)
  have hk : S k = fun p => T (p.1, shrinkDisc r p.2) := funext fun p => dif_pos rfl
  have hl : ∀ i (h : i ≠ k), S i = fun p => V (e ⟨i, h⟩) (p.1, squeeze p.2) :=
    fun i h => funext fun p => dif_neg h
  refine ⟨S, ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i l s t w w' h => ?_⟩,
    congrFun hk, fun l => congrFun (hl l.1 l.2)⟩
  · rcases eq_or_ne i k with hi | hi
    · rw [hi, hk]; exact h1.contMDiff 0
    · rw [hl i hi]; exact h2.contMDiff _
  · rcases eq_or_ne i k with hi | hi
    · rw [hi, hk]; exact h1.periodic 0
    · rw [hl i hi]; exact h2.periodic _
  · rcases eq_or_ne i k with hi | hi
    · rw [hi, hk]; exact h1.mfderiv_bijective 0
    · rw [hl i hi]; exact h2.mfderiv_bijective _
  · rcases eq_or_ne i k with hi | hi <;> rcases eq_or_ne l k with hl' | hl'
    · rw [hi, hl', hk] at h
      exact ⟨hi.trans hl'.symm, (h1.injective 0 0 s t w w' h).2⟩
    · rw [hi, hk, hl l hl'] at h
      exact absurd h.symm (hav _ _ _ _ _ (norm_squeeze_lt _).le)
    · rw [hl', hk, hl i hi] at h
      exact absurd h (hav _ _ _ _ _ (norm_squeeze_lt _).le)
    · rw [hl i hi, hl l hl'] at h
      obtain ⟨h', hrest⟩ := h2.injective _ _ s t w w' h
      exact ⟨congrArg Subtype.val (e.injective h'), hrest⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {N : Cerf.Node M}

/-- **A strip crossing of the core of a surgered tube is a slide over that tube.**  The tubes
`R`, `R'` off the new core are read beside the narrowed tube in the copy of the level, squeezed;
the two nodes differ by isotopies, changes of parameters and one slide. -/
theorem IsLevelCopy.exists_slide_of_stripCrossing [T2Space M] (hN : N.IsRegular)
    {j : Y.carrier → M} (hj : IsLevelCopy N o Y j) {P : ℝ × ℂ → Y.carrier}
    {Q : ℝ × ℂ → Z.carrier} {χ : Y.carrier → Z.carrier}
    (hx : IsSurgeryExchange Y.orientation Z.orientation (fun _ : Fin 1 => P) (fun _ => Q) χ)
    {k : Fin N.count} (e : {l // l ≠ k} ≃ Fin m) {R R' : Fin m → ℝ × ℂ → Z.carrier}
    (hR : IsTubes R) (hR' : IsTubes R')
    (hoff : IsOff (fun _ : Fin 1 => fun p => Q (p.1 / (2 * Real.pi), p.2)) R)
    (hoff' : IsOff (fun _ : Fin 1 => fun p => Q (p.1 / (2 * Real.pi), p.2)) R')
    (h : IsStripCrossing (fun _ : Fin 1 => fun p => Q (p.1 / (2 * Real.pi), p.2)) R R') :
    ∃ (r : ℝ) (S S' : Fin N.count → ℝ × ℂ → Y.carrier) (N₁ N₂ : Cerf.Node M),
      0 < r ∧ r ≤ 1 ∧ IsTubes S ∧ IsTubes S' ∧
      (∀ p, S k p = P (p.1 / (2 * Real.pi), shrinkDisc r p.2) ∧
        S' k p = P (p.1 / (2 * Real.pi), shrinkDisc r p.2)) ∧
      (∀ l p, χ (S l.1 p) = R (e l) (p.1, squeeze p.2) ∧
        χ (S' l.1 p) = R' (e l) (p.1, squeeze p.2) ∧
        S l.1 p ∉ range (fun t : ℝ => P (t, 0)) ∧ S' l.1 p ∉ range (fun t : ℝ => P (t, 0))) ∧
      HaveSameHandles (N.withTube fun i p => j (S i p)) N₁ ∧ N₁.IsRegular ∧ N₂.IsRegular ∧
      N₁.IsSlide N₂ ∧ HaveSameHandles N₂ (N.withTube fun i p => j (S' i p)) := by
  classical
  have hne : Nonempty Y.carrier := ⟨P (0, 0)⟩
  set C := Canon.tubeCores fun _ : Fin 1 => P
  have hC : ∀ y, y ∈ C ↔ y ∈ range (fun t : ℝ => P (t, 0)) := fun y => by simp [C, Canon.tubeCores]
  -- the lifts of tubes off the new core
  have hlift : ∀ U : Fin m → ℝ × ℂ → Z.carrier, IsTubes U →
      IsOff (fun _ : Fin 1 => fun p => Q (p.1 / (2 * Real.pi), p.2)) U →
      ∃ V : Fin m → ℝ × ℂ → Y.carrier, IsTubes V ∧ ∀ l p, V l p ∉ C ∧ χ (V l p) = U l p := by
    intro U hU hUo
    have hU' : ∀ l p, U l p ∉ Canon.tubeCores fun _ : Fin 1 => Q := fun l p hm => by
      obtain ⟨i', t, ht⟩ := mem_iUnion.1 hm
      refine hUo l 0 p (2 * Real.pi * t) (ht.symm.trans ?_)
      simp [Real.pi_ne_zero]
    set g := invFunOn χ Cᶜ
    have hg : ∀ l p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (U l p) := fun l p =>
      hx.isLocalDiffeomorphAt_invFunOn (hU' l p)
    refine ⟨fun l p => g (U l p), ⟨fun l p => ?_, fun l t w => congrArg g (hU.periodic l t w),
      fun l p => ?_, fun i l s t w w' h' => ?_⟩, fun l p => hx.invFunOn_spec (hU' l p)⟩
    · exact (hg l p).contMDiffAt.comp p (hU.contMDiff l p)
    · rw [show (fun p => g (U l p)) = g ∘ U l from rfl, mfderiv_comp p
        ((hg l p).mdifferentiableAt (by simp)) ((hU.contMDiff l).mdifferentiableAt (by simp))]
      exact ((hg l p).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        (hU.mfderiv_bijective l p)
    · refine hU.injective i l s t w w' ?_
      rw [← (hx.invFunOn_spec (hU' i (s, w))).2, ← (hx.invFunOn_spec (hU' l (t, w'))).2]
      exact congrArg χ h'
  obtain ⟨V, hV, hVC⟩ := hlift R hR hoff
  obtain ⟨V', hV', hVC'⟩ := hlift R' hR' hoff'
  -- the tube of period `2π`, and its radius away from the lifts
  set T : ℝ × ℂ → Y.carrier := fun p => P (p.1 / (2 * Real.pi), p.2)
  have hT : IsTubes fun _ : Fin 1 => T := isTubes_circle hx.source_tubes
  have hTsys := hj.isTubeSystem hT
  have hTC : ∀ t, T (t, 0) ∈ C := fun t => (hC _).2 ⟨_, rfl⟩
  set L : Set M := (⋃ l, (fun p => j (V l p)) '' (univ ×ˢ closedBall (0 : ℂ) 2)) ∪
    ⋃ l, (fun p => j (V' l p)) '' (univ ×ˢ closedBall (0 : ℂ) 2)
  have hL : IsClosed L := ((isCompact_iUnion fun l =>
    (hj.isTubeSystem hV).isCompact_tube_image l 2).union (isCompact_iUnion fun l =>
      (hj.isTubeSystem hV').isCompact_tube_image l 2)).isClosed
  obtain ⟨δ, hδ, hav⟩ := hTsys.exists_radius_notMem hL fun _ t => by
    rintro (h' | h') <;> obtain ⟨l, p, -, e'⟩ := mem_iUnion.1 h'
    · exact (hVC l p).1 (hj.2.1.injective e' ▸ hTC t)
    · exact (hVC' l p).1 (hj.2.1.injective e' ▸ hTC t)
  set r := min (1 / 2) (δ / 4)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  have hr2 : r ≤ 1 / 2 := min_le_left _ _
  have hsmall : ∀ z, ‖shrinkDisc r z‖ < δ := fun z =>
    (norm_shrinkDisc_le hr hr2 z).trans_lt (by linarith [min_le_right (1 / 2 : ℝ) (δ / 4)])
  obtain ⟨S, hS, hSk, hSl⟩ := exists_tubes_insert hT hV e hr (by linarith)
    fun l s w t z hw e' => hav 0 t _ (hsmall z)
      (.inl (mem_iUnion.2 ⟨l, (s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩,
        congrArg j e'⟩))
  obtain ⟨S', hS', hSk', hSl'⟩ := exists_tubes_insert hT hV' e hr (by linarith)
    fun l s w t z hw e' => hav 0 t _ (hsmall z)
      (.inr (mem_iUnion.2 ⟨l, (s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩,
        congrArg j e'⟩))
  have hSV : ∀ l s w, ‖w‖ ≤ 1 → S l.1 (s, w) = V (e l) (s, w) := fun l s w hw => by
    rw [hSl, squeeze_of_norm_le hw]
  have hSV' : ∀ l s w, ‖w‖ ≤ 1 → S' l.1 (s, w) = V' (e l) (s, w) := fun l s w hw => by
    rw [hSl', squeeze_of_norm_le hw]
  -- the strip about the new core is a meridian region
  obtain ⟨i, a, θ₀, ε, c, σ, hε, hε1, hc, hσ, hkeep, hdis, hwin, hform, hout⟩ := h
  obtain ⟨ν, hν, hpol⟩ : ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧ ∀ z : ℂ, c * σ z =
      (((‖c‖ * ‖z‖ : ℝ)) : ℂ) * Complex.exp (((c.arg + ν * z.arg : ℝ) : ℂ) * Complex.I) := by
    have h0 : ∀ z : ℂ, z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := fun z =>
      (Complex.norm_mul_exp_arg_mul_I z).symm
    rcases hσ with rfl | rfl
    · refine ⟨1, .inl rfl, fun z => ?_⟩
      conv_lhs => rw [h0 c, id, h0 z]
      push_cast
      rw [one_mul, add_mul, Complex.exp_add]
      ring
    · refine ⟨-1, .inr rfl, fun z => ?_⟩
      conv_lhs => rw [h0 c, h0 z, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I]
      push_cast
      rw [add_mul, Complex.exp_add, neg_one_mul, neg_mul, mul_neg]
      ring
  set c' : ℂ := (‖c‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)
  have hc' : c' ≠ 0 := mul_ne_zero (by simpa using hc) (Complex.exp_ne_zero _)
  have hmer : ∀ p : ℂ × ℝ, p.1 ≠ 0 → meridianMap T c.arg ν c' ε p ∉ C ∧
      χ (meridianMap T c.arg ν c' ε p) =
        stripMap (fun q : ℝ × ℂ => Q (q.1 / (2 * Real.pi), q.2)) θ₀ ε c σ p := by
    intro p hp
    have hpos : 0 < ‖c‖ * ‖p.1‖ := mul_pos (norm_pos_iff.2 hc) (norm_pos_iff.2 hp)
    have hu : ∀ x : ℝ, unitPoint (x / (2 * Real.pi)) = Complex.exp ((x : ℂ) * Complex.I) :=
      fun x => by simp [unitPoint, mul_div_cancel₀ x (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    have hm : meridianMap T c.arg ν c' ε p = P ((c.arg + ν * p.1.arg) / (2 * Real.pi),
        ((‖c‖ * ‖p.1‖ : ℝ) : ℂ) * unitPoint ((θ₀ + ε * p.2) / (2 * Real.pi))) := by
      rw [hu]
      simp only [meridianMap, T, c']
      refine congrArg P (Prod.ext rfl ?_)
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    refine ⟨fun hmem => ?_, ?_⟩
    · rw [hm] at hmem
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Circle.coe_ne_zero _)
        ((hx.source_tubes.mem_tubeCores_iff (i := 0)).1 hmem)
    · rw [hm, ← hx.exchange 0 _ _ _ hpos, hu, stripMap, hpol]
  obtain ⟨k₀, hk₀⟩ := e.surjective i
  have hne₀ : ∀ l : {l // l ≠ k}, l.1 ≠ k₀.1 → e l ≠ i := fun l hl h' =>
    hl (congrArg Subtype.val (e.injective (h'.trans hk₀.symm)))
  have hgraph : ∀ (x : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      (⟨x, slideGraph x + w.re / 8⟩ : ℂ) ≠ 0 ∧ (⟨x, -3 + w.re / 8⟩ : ℂ) ≠ 0 := fun x w hw => by
    have hb := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · have hx0 : x = 0 := congrArg Complex.re h'
      have him : slideGraph x + w.re / 8 = 0 := congrArg Complex.im h'
      rw [hx0, slideGraph, Real.smoothTransition.one_of_one_le (by norm_num)] at him
      linarith
    · have him : -3 + w.re / 8 = 0 := congrArg Complex.im h'
      linarith
  have hN₀ : (N.withTube fun i p => j (S i p)).IsRegular := hN.withTube (hj.isTubeSystem hS)
  obtain ⟨N₁, N₂, hs₁, hreg₁, hreg₂, hslide, hs₂⟩ := exists_isSlide_of_meridianCrossing hN₀
    (T' := fun i p => j (S' i p)) (hj.isTubeSystem hS') (T := fun p => j (T p)) hTsys
    (i := k₀.1) (j := k) k₀.2 hr (by linarith) (fun s w => congrArg j (hSk (s, w)))
    (fun l hl => funext fun p => congrArg j <| by
      rcases eq_or_ne l k with rfl | hlk
      · rw [hSk, hSk']
      · rw [hSl ⟨l, hlk⟩, hSl' ⟨l, hlk⟩]
        refine hx.injOn (hVC' _ _).1 (hVC _ _).1 ?_
        rw [(hVC' _ _).2, (hVC _ _).2, hkeep _ (hne₀ ⟨l, hlk⟩ hl)])
    (a := c.arg) (ε := ν) (μ := ε) hν hc' hε1 hε
    (fun l hl hlk p hp hp0 s w hw h' => by
      have h'' := hj.2.1.injective (h' : j _ = j _)
      rw [hSV ⟨l, hlk⟩ s w hw] at h''
      refine disjoint_left.1 (hdis _ (hne₀ ⟨l, hlk⟩ hl)) ⟨p, hp, ?_⟩
        ⟨(s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
      exact ((hmer p hp0).2.symm.trans (congrArg χ h'')).trans (hVC _ _).2)
    (fun p hp hp0 s w hw h' => by
      have h'' := hj.2.1.injective (h' : j _ = j _)
      rw [hSV k₀ s w hw, hk₀] at h''
      refine hwin s w hw ⟨p, hp, ?_⟩
      exact ((hmer p hp0).2.symm.trans (congrArg χ h''.symm)).trans (hVC _ _).2)
    (fun x w hxb hw => by
      obtain ⟨h1, h2⟩ := hform x w hxb hw
      refine ⟨congrArg j ?_, congrArg j ?_⟩
      · rw [hSV k₀ _ w hw, hk₀]
        refine hx.injOn (hVC _ _).1 (hmer _ (hgraph x w hw).2).1 ?_
        exact ((hVC _ _).2.trans h1).trans (hmer _ (hgraph x w hw).2).2.symm
      · rw [hSV' k₀ _ w hw, hk₀]
        refine hx.injOn (hVC' _ _).1 (hmer _ (hgraph x w hw).1).1 ?_
        exact ((hVC' _ _).2.trans h2).trans (hmer _ (hgraph x w hw).1).2.symm)
    fun s w hw hs => congrArg j <| by
      rw [hSV k₀ s w hw, hSV' k₀ s w hw, hk₀]
      refine hx.injOn (hVC' _ _).1 (hVC _ _).1 ?_
      rw [(hVC' _ _).2, (hVC _ _).2, hout s w hw hs]
  refine ⟨r, S, S', N₁, N₂, hr, by linarith, hS, hS', fun p => ⟨hSk p, hSk' p⟩,
    fun l p => ?_, hs₁, hreg₁, hreg₂, hslide, hs₂⟩
  rw [hSl, hSl']
  exact ⟨(hVC _ _).2, (hVC' _ _).2, fun h' => (hVC _ _).1 ((hC _).2 h'),
    fun h' => (hVC' _ _).1 ((hC _).2 h')⟩

end HandleCalculus

end
