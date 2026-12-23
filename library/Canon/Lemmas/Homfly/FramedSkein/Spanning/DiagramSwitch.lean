/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Turaev.Switch
import Canon.Lemmas.Homfly.FramedSkein.SmoothingBands
import Canon.Lemmas.Skein.ChartInverse
import Canon.Lemmas.Skein.Fibred.Cores

/-!
# Changing one double point of the heights over a diagram

Let two systems of heights over a diagram on a surface differ in the order at one double point
only, which may be a double point of one curve with itself.  The difference of the two links in
the framed HOMFLYPT skein is `± z` times a link whose centre lines project to a diagram with
fewer double points: the smoothed diagram.

## Main definitions and results

* `Goldman.doublePoints γ`: the points of the surface through which two branches pass.
* `Goldman.coreShadow b`: the projections of the centre lines of bands in `F × ℝ`.
* `Goldman.IsDiagram.exists_switch`: the difference of the two links.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

open Skein Homfly

/-- The points of a surface through which two branches of the system `γ` pass. -/
def doublePoints {F : Type*} {n : ℕ} (γ : Fin n → ℝ → F) : Set F :=
  {x | ∃ i t j t', γ i t = x ∧ γ j t' = x ∧ ¬ SameParam i t j t'}

/-- The projections of the centre lines of a family of bands in `F × ℝ`. -/
def coreShadow {F : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ) : Fin n → ℝ → F :=
  fun i t => (b i (t, 0)).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  {n : ℕ} {γ : Fin n → ℝ → F} {o : Manifold.Orientation J F}
  {R : Type*} [CommRing R] {a' z δ : R}

/-- A diagram has only finitely many double points. -/
theorem IsDiagram.finite_doublePoints [T2Space F] (h : IsDiagram J γ) :
    (doublePoints γ).Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun i : Fin n => Set.finite_iUnion fun j : Fin n =>
    (h.finite_meetings i j 0 1).image fun p => γ i p.1) ?_
  rintro x ⟨i, t, j, t', rfl, he, hne⟩
  obtain ⟨h1, h2⟩ := h.fract_meeting he.symm hne
  refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, (Int.fract t, Int.fract t'),
    ⟨⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Int.fract_nonneg t',
      (Int.fract_lt_one t').le⟩, h1, h2⟩, ?_⟩⟩
  exact h.apply_eq_of_sameParam ⟨rfl, -⌊t⌋, by rw [← Int.self_sub_floor]; push_cast; ring⟩

omit [FiniteDimensional ℝ E] in
/-- Of the two orders of two independent tangent vectors one is positive. -/
theorem crossSign_eq_one_or_swap (hE : finrank ℝ E = 2) (p : F) {v w : E}
    (hvw : LinearIndependent ℝ ![v, w]) : crossSign o p v w = 1 ∨ crossSign o p w v = 1 := by
  rcases (abs_eq zero_le_one).1 (abs_crossSign o p v w) with h | h
  · exact Or.inl h
  refine Or.inr ?_
  obtain ⟨b, hb0, hb1, hbo⟩ := exists_crossSign_basis o p hE hvw
  obtain ⟨c, hc0, hc1, hco⟩ := exists_crossSign_basis o p hE
    (LinearIndependent.pair_symm_iff.1 hvw)
  rcases (abs_eq zero_le_one).1 (abs_crossSign o p w v) with h' | h'
  · exact h'
  exfalso
  rw [h, neg_one_smul] at hb1
  rw [h', neg_one_smul] at hc1
  replace hco := (Basis.orientation_eq_iff_det_pos (b.reindex (finCongr hE.symm))
    (c.reindex (finCongr hE.symm))).1 (hbo.symm.trans hco)
  rw [Basis.det_reindex] at hco
  have hcomp : ((c.reindex (finCongr hE.symm) : Fin (finrank ℝ E) → E) ∘ finCongr hE.symm) = c :=
    funext fun i => by simp
  rw [hcomp, Basis.det_apply, Matrix.det_fin_two] at hco
  have e0 : c 0 = -b 1 := by rw [hb1, hc0, neg_neg]
  have e1 : c 1 = -b 0 := by rw [hb0, hc1]
  simp [Basis.toMatrix_apply, e0, e1] at hco
  linarith

omit [FiniteDimensional ℝ E] [IsManifold J ∞ F] in
/-- The velocity of a linearly reparametrised curve. -/
theorem pathVelocity_comp_affine {f g : ℝ → F} (hg : ContMDiff 𝓘(ℝ, ℝ) J ∞ g) {a w s : ℝ}
    (hfg : ∀ᶠ u in 𝓝 s, f u = g (a + w * u)) :
    pathVelocity J f s = w • pathVelocity J g (a + w * s) := by
  have hA : HasFDerivAt (fun u : ℝ => a + w * u) (w • ContinuousLinearMap.id ℝ ℝ) s :=
    ((hasFDerivAt_id s).const_mul w).const_add a
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) J g (a + w * s) := hg.mdifferentiableAt (by simp)
  have hcomp := hgd.hasMFDerivAt.comp s hA.hasMFDerivAt
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ) J f s _ := hcomp.congr_of_eventuallyEq hfg
  simp only [pathVelocity, hf.mfderiv]
  exact ContinuousLinearMap.map_smul
    (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) J g (a + w * s)) w (1 : ℝ)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ F] in
/-- A centre line which is horizontal near a parameter projects to an immersed curve there. -/
theorem pathVelocity_coreShadow_ne_zero {m : ℕ} {b : Fin m → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b) {i : Fin m} {s : ℝ}
    (hflat : ∀ᶠ u in 𝓝 s, (b i (u, 0)).2 = (b i (s, 0)).2) :
    pathVelocity J (coreShadow b i) s ≠ 0 := by
  intro h0
  obtain ⟨hsm, -, himm, -, -⟩ := Fibred.isCoreSystem_of_isBandFamily hb
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun u => (b i (u, 0)).1) s :=
    (contMDiff_fst.comp (hsm i)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => (b i (u, 0)).2) s :=
    (contMDiff_snd.comp (hsm i)).mdifferentiableAt (by simp)
  have h2' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => (b i (u, 0)).2) s 0 :=
    (hasMFDerivAt_const (b i (s, 0)).2 s).congr_of_eventuallyEq hflat
  have h := (h1.hasMFDerivAt.prodMk h2')
  have hval : mfderiv 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) (fun u => b i (u, 0)) s (1 : ℝ) = 0 := by
    rw [h.mfderiv]
    exact Prod.ext h0 rfl
  have h10 := himm i s (hval.trans (map_zero _).symm)
  exact (one_ne_zero (α := ℝ)) h10

omit [FiniteDimensional ℝ E] [IsManifold J ∞ F] in
/-- The heights of the centre lines separate the branches of their projections. -/
theorem isHeights_coreShadow {m : ℕ} {b : Fin m → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b) :
    IsHeights (coreShadow b) fun i t => (b i (t, 0)).2 := by
  refine ⟨fun i => ((contMDiff_snd.comp (hb.1 i)).comp
      (contMDiff_id.prodMk_space contMDiff_const)).contDiff,
    fun i t => congrArg Prod.snd (hb.2.1 i t 0), fun i t j t' heq hne he => hne ?_⟩
  obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j t 0 t' 0 (by simp) (by simp) (Prod.ext heq he)
  exact ⟨hij, hk⟩

namespace IsCrossingChart

variable {i₁ i₂ : Fin n} {t₁ t₂ a : ℝ} {Γ : EuclideanSpace ℝ (Fin 2) → F}

omit [FiniteDimensional ℝ E] in
/-- A point of the centre lines of the flat bands over the square lies in the ball. -/
theorem flatBands_core_mem_ball {σ : ℝ} (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ)
    (h : IsDiagram J γ) (g : Fin n → ℝ → ℝ) {ε : ℝ} (hε : |ε| ≤ 1) (r : ℝ) {k : Fin n} {u : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : ∀ l, |q l| ≤ 3) (he : γ k u = Γ q) :
    flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r k (u, 0) ∈
      crossingBall Γ '' standardBall := by
  obtain ⟨l, x, hx, hmem⟩ : ∃ l x, |x| ≤ 3 ∧ (crossWindows i₁ t₁ i₂ t₂ σ a).Mem l x k u := by
    rcases hΓ.box k u q (fun l => by linarith [hq l]) he with ⟨-, hs⟩ | ⟨-, hs⟩
    · exact ⟨0, q 0, hq 0, by simpa [Windows.Mem, crossWindows] using hs⟩
    · exact ⟨1, q 1, hq 1, by simpa [Windows.Mem, crossWindows, mul_assoc] using hs⟩
  refine ⟨!₂[q 0, q 1, ε * (windowSign l * Skein.hill x)], fun j => ?_, ?_⟩
  · have hh : |ε * (windowSign l * Skein.hill x)| ≤ 1 := by
      have h1 : |windowSign l| = 1 := by fin_cases l <;> simp [windowSign]
      rw [abs_mul, abs_mul, h1, one_mul, abs_of_nonneg (Skein.hill_nonneg x)]
      exact mul_le_one₀ hε (Skein.hill_nonneg x) (Skein.hill_le_one x)
    fin_cases j <;> simp
    exacts [hq 0, hq 1, by rw [← abs_mul, ← abs_mul]; linarith]
  · rw [hΓ.flatBands_core h, hΓ.crossHeights_of_mem g ε hx hmem, he, crossingBall]
    refine Prod.ext ?_ ?_
    · show Γ _ = Γ q
      congr 1
      ext l'
      fin_cases l' <;> simp
    · simp

/-- The centre lines of the smoothing at a crossing of the flat bands project to a diagram, and
its double points are double points of the old diagram other than the crossing. -/
theorem isDiagram_coreShadow (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ 1 a Γ) (h : IsDiagram J γ)
    (hne : ¬ SameParam i₁ t₁ i₂ t₂) (heq : γ i₁ t₁ = γ i₂ t₂) {g : Fin n → ℝ → ℝ}
    (hg : IsHeights γ g) (r : ℝ) {m : ℕ} {bz : Fin m → ℝ × ℝ →
        F × ℝ} (hz : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bz)
    (hcore : ∀ x, (∃ i s, bz i (s, 0) = x) ↔
      ((∃ i s, flatBands (crossWindows i₁ t₁ i₂ t₂ 1 a) 1 γ Γ g 1 r i (s, 0) = x) ∧
          x ∉ crossingBall Γ '' standardBall) ∨
        x ∈ crossingBall Γ '' (KauffmanSphere.zeroArcs ∩ standardBall))
    (hlocal : ∀ i s, (∃ (i₀ : Fin n) (c w : ℝ), w ≠ 0 ∧ ∀ᶠ u in 𝓝 s, bz i (u, 0) =
        flatBands (crossWindows i₁ t₁ i₂ t₂ 1 a) 1 γ Γ g 1 r i₀ (c + w * u, 0)) ∨
      bz i (s, 0) ∈ crossingBall Γ '' KauffmanSphere.crossBox) :
    IsDiagram J (coreShadow bz) ∧ doublePoints (coreShadow bz) ⊂ doublePoints γ := by
  set b := flatBands (crossWindows i₁ t₁ i₂ t₂ 1 a) 1 γ Γ g 1 r with hb
  set B := crossingBall Γ '' standardBall with hB
  obtain ⟨hsm, hper, -, hinj, -⟩ := Fibred.isCoreSystem_of_isBandFamily hz
  have hbox : KauffmanSphere.crossBox ⊆ standardBall := fun p hp k => (hp k).trans (by norm_num)
  have hfst : ∀ k u, (b k (u, 0)).1 = γ k u := fun k u =>
    congrArg Prod.fst (hΓ.flatBands_core h g 1 r k u)
  -- the two kinds of points of the new centre lines
  have hin : ∀ i s, bz i (s, 0) ∈ B → ∃ p ∈ standardBall, p 2 = 0 ∧
      bz i (s, 0) = crossingBall Γ p := by
    intro i s hs
    rcases (hcore _).1 ⟨i, s, rfl⟩ with ⟨-, h'⟩ | ⟨p, ⟨hp, hp'⟩, hpe⟩
    · exact absurd hs h'
    · exact ⟨p, hp', hp.1, hpe.symm⟩
  have hold : ∀ i s, bz i (s, 0) ∉ B → ∃ (i₀ : Fin n) (c w : ℝ), w ≠ 0 ∧
      ∀ᶠ u in 𝓝 s, bz i (u, 0) = b i₀ (c + w * u, 0) := fun i s hs =>
    (hlocal i s).resolve_right fun h' => hs (image_mono hbox h')
  have hold' : ∀ i s, bz i (s, 0) ∉ B → ∃ (k : Fin n) (u : ℝ),
      γ k u = coreShadow bz i s ∧ bz i (s, 0) = b k (u, 0) := by
    intro i s hs
    obtain ⟨k, c, w, -, hev⟩ := hold i s hs
    exact ⟨k, c + w * s, by rw [coreShadow, hev.self_of_nhds, hfst], hev.self_of_nhds⟩
  -- two parameters over one point, one of them in the ball
  have hboth : ∀ i s j s', coreShadow bz i s = coreShadow bz j s' → bz i (s, 0) ∈ B →
      SameParam i s j s' := by
    intro i s j s' he hi
    obtain ⟨p, hp, hp2, hpe⟩ := hin i s hi
    by_cases hj : bz j (s', 0) ∈ B
    · obtain ⟨q, -, hq2, hqe⟩ := hin j s' hj
      refine hinj i j s s' (Prod.ext he ?_)
      show (bz i (s, 0)).2 = (bz j (s', 0)).2
      rw [hpe, hqe]
      simp [crossingBall, hp2, hq2]
    · obtain ⟨k, u, hk, hb'⟩ := hold' j s' hj
      refine absurd ?_ hj
      rw [hb']
      refine hΓ.flatBands_core_mem_ball h g (by simp) r (q := !₂[p 0, p 1]) (fun l => ?_) ?_
      · fin_cases l <;> simp [hp 0, hp 1]
      · rw [hk, ← he, coreShadow, hpe, crossingBall]
  have hpair : ∀ i s j s', coreShadow bz i s = coreShadow bz j s' → ¬ SameParam i s j s' →
      bz i (s, 0) ∉ B ∧ bz j (s', 0) ∉ B := fun i s j s' he hn =>
    ⟨fun hi => hn (hboth i s j s' he hi), fun hj => hn (hboth j s' i s he.symm hj).symm⟩
  have hsame : ∀ i s j s' k u k' u', bz i (s, 0) = b k (u, 0) → bz j (s', 0) = b k' (u', 0) →
      SameParam k u k' u' → SameParam i s j s' := by
    intro i s j s' k u k' u' hi hj hk
    refine hinj i j s s' ?_
    show bz i (s, 0) = bz j (s', 0)
    rw [hi, hj]
    obtain ⟨rfl, l, rfl⟩ := hk
    rw [hb, hΓ.flatBands_core h, hΓ.flatBands_core h]
    refine Prod.ext (h.apply_eq_of_sameParam ⟨rfl, l, rfl⟩).symm ?_
    simpa using ((hΓ.contDiff_crossHeights hg.contDiff hg.periodic 1 k).2.int_mul l u).symm
  refine ⟨⟨fun i => contMDiff_fst.comp (hsm i), fun i s => congrArg Prod.fst (hper i s), ?_, ?_,
    ?_, ?_⟩, ?_⟩
  · intro i s
    rcases hlocal i s with ⟨k, c, w, hw, hev⟩ | hbx
    · rw [pathVelocity_comp_affine (g := γ k) (a := c) (w := w) (h.contMDiff k)
        (hev.mono fun u hu => by rw [coreShadow, hu, hfst])]
      exact smul_ne_zero hw (h.velocity_ne_zero _ _)
    · refine pathVelocity_coreShadow_ne_zero hz ?_
      obtain ⟨hφs, hφo, -⟩ := hΓ.isOrientedBall_chart
      have hφi := hΓ.injective_crossingBall
      set κ := Function.invFunOn (crossingBall Γ) univ
      have hκ : ∀ p, κ (crossingBall Γ p) = p := fun p =>
        hφi.injOn.leftInvOn_invFunOn (mem_univ p)
      obtain ⟨p, hp, hpe⟩ := hbx
      have hbz : ContinuousAt (fun u => bz i (u, 0)) s := (hsm i).continuous.continuousAt
      have hr : ∀ᶠ u in 𝓝 s, bz i (u, 0) ∈ range (crossingBall Γ) :=
        hbz.eventually_mem ((CoreTube.isOpen_range_of_preserves hφs hφo).mem_nhds ⟨p, hpe⟩)
      have hκc : ContinuousAt κ (bz i (s, 0)) :=
        ((CoreTube.contMDiffOn_invFunOn_of_preserves hφs hφi hφo).continuousOn).continuousAt
          ((CoreTube.isOpen_range_of_preserves hφs hφo).mem_nhds ⟨p, hpe⟩)
      have hball : ∀ᶠ u in 𝓝 s, κ (bz i (u, 0)) ∈ standardBall := by
        have hlt : ∀ᶠ u in 𝓝 s, ∀ k, |κ (bz i (u, 0)) k| < 3 := by
          refine eventually_all.2 fun k => ?_
          refine (((PiLp.continuous_apply 2 _ k).continuousAt.comp
            (ContinuousAt.comp (f := fun u =>
                bz i (u, 0)) hκc hbz)).abs).eventually_lt continuousAt_const ?_
          rw [comp_apply, comp_apply, ← hpe, hκ]
          linarith [hp k]
        exact hlt.mono fun u hu k => (hu k).le
      filter_upwards [hr, hball] with u ⟨q, hq⟩ hu
      rw [← hq, hκ] at hu
      obtain ⟨q', -, hq2, hqe⟩ := hin i u ⟨q, hu, hq⟩
      obtain ⟨p', -, hp2, hpe'⟩ := hin i s ⟨p, hbox hp, hpe⟩
      rw [hqe, hpe']
      exact hq2.trans hp2.symm
  · intro i s
    by_cases hs : bz i (s, 0) ∈ B
    · obtain ⟨p, -, -, hp⟩ := hin i s hs
      rw [coreShadow, hp]
      exact hΓ.isInteriorPoint_apply _
    · obtain ⟨k, u, hk, -⟩ := hold' i s hs
      exact hk ▸ h.isInteriorPoint k u
  · intro i s j s' he hn
    obtain ⟨hi, hj⟩ := hpair i s j s' he hn
    obtain ⟨k, c, w, hw, hev⟩ := hold i s hi
    obtain ⟨k', c', w', hw', hev'⟩ := hold j s' hj
    rw [pathVelocity_comp_affine (g := γ k) (a := c) (w := w) (h.contMDiff k)
        (hev.mono fun u hu => by rw [coreShadow, hu, hfst]),
      pathVelocity_comp_affine (g := γ k') (a := c') (w := w') (h.contMDiff k')
        (hev'.mono fun u hu => by rw [coreShadow, hu, hfst])]
    have hne' : ¬ SameParam k (c + w * s) k' (c' + w' * s') := fun hk =>
      hn (hsame i s j s' _ _ _ _ hev.self_of_nhds hev'.self_of_nhds hk)
    have hli := h.transverse k _ k' _ (by
      rw [← hfst k, ← hfst k', ← hev.self_of_nhds, ← hev'.self_of_nhds]
      exact he) hne'
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro x y hxy
    obtain ⟨h1, h2⟩ := hli (x * w) (y * w') (by rw [mul_smul, mul_smul]; exact hxy)
    exact ⟨(mul_eq_zero.1 h1).resolve_right hw, (mul_eq_zero.1 h2).resolve_right hw'⟩
  · intro i s j s' l s'' he he' hn
    by_contra hc
    obtain ⟨hc1, hc2⟩ := not_or.1 hc
    obtain ⟨hi, hj⟩ := hpair i s j s' he hn
    obtain ⟨-, hl⟩ := hpair i s l s'' he' hc1
    obtain ⟨k, u, hk, hbk⟩ := hold' i s hi
    obtain ⟨k', u', hk', hbk'⟩ := hold' j s' hj
    obtain ⟨k'', u'', hk'', hbk''⟩ := hold' l s'' hl
    rcases h.eq_or_eq k u k' u' k'' u'' (hk.trans (he.trans hk'.symm))
      (hk.trans (he'.trans hk''.symm))
      (fun hs => hn (hsame i s j s' _ _ _ _ hbk hbk' hs)) with hs | hs
    · exact hc1 (hsame i s l s'' _ _ _ _ hbk hbk'' hs)
    · exact hc2 (hsame j s' l s'' _ _ _ _ hbk' hbk'' hs)
  · have hx0 : γ i₁ t₁ = Γ !₂[(0 : ℝ), 0] := by simpa using hΓ.axis_fst 0 (by norm_num)
    refine Set.ssubset_iff_exists.2 ⟨?_, γ i₁ t₁, ⟨i₁, t₁, i₂, t₂, rfl, heq.symm, hne⟩, ?_⟩
    · rintro x ⟨i, s, j, s', rfl, he, hn⟩
      obtain ⟨hi, hj⟩ := hpair i s j s' he.symm hn
      obtain ⟨k, u, hk, hbk⟩ := hold' i s hi
      obtain ⟨k', u', hk', hbk'⟩ := hold' j s' hj
      exact ⟨k, u, k', u', hk, hk'.trans he,
        fun hs => hn (hsame i s j s' _ _ _ _ hbk hbk' hs)⟩
    · rintro ⟨i, s, j, s', hx, hx', hn⟩
      obtain ⟨hi, -⟩ := hpair i s j s' (hx.trans hx'.symm) hn
      obtain ⟨k, u, hk, hbk⟩ := hold' i s hi
      exact hi (hbk ▸ hΓ.flatBands_core_mem_ball h g (by simp) r
        (q := !₂[(0 : ℝ), 0]) (fun l => by fin_cases l <;> simp) (by rw [hk, hx, hx0]))

/-- Changing the double point of a chart with sign one: the difference of the two links is `z`
times a link over a diagram with fewer double points. -/
theorem exists_switch_smaller [T2Space F] (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ 1 a Γ)
    (h : IsDiagram J γ) (heq : γ i₁ t₁ = γ i₂ t₂) (hne : ¬ SameParam i₁ t₁ i₂ t₂)
    {g g' : Fin n → ℝ → ℝ} (hg : IsHeights γ g) (hg' : IsHeights γ g')
    (hgt : g i₂ t₂ < g i₁ t₁) (hlt : g' i₁ t₁ < g' i₂ t₂)
    (hsame : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → γ i t ≠ γ i₁ t₁ →
      g i t < g j t' → g' i t < g' j t')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r') :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → F × ℝ) (hz : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bz),
      IsDiagram J (coreShadow bz) ∧ doublePoints (coreShadow bz) ⊂ doublePoints γ ∧
      FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg.contDiff hg.periodic hr) -
          FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') =
        z • FramedSkein.mk (thickenedOrientation o) a' z δ bz hz := by
  set W := crossWindows i₁ t₁ i₂ t₂ 1 a with hW
  obtain ⟨r₁, hr₁⟩ := (hΓ.isHeights_cross h hg one_ne_zero).exists_isGap h
  obtain ⟨r₂, hr₂⟩ := (hΓ.isHeights_cross h hg (neg_ne_zero.2 one_ne_zero)).exists_isGap h
  set ρ := min (min r₁ r₂) (1 / 4)
  have hρpos : 0 < ρ := lt_min (lt_min hr₁.1 hr₂.1) (by norm_num)
  have hρ₁ : IsGap γ (crossHeights W g 1) ρ :=
    hr₁.mono hρpos ((min_le_left _ _).trans (min_le_left _ _))
  have hρ₂ : IsGap γ (crossHeights W g (-1)) ρ :=
    hr₂.mono hρpos ((min_le_left _ _).trans (min_le_right _ _))
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have he : |(-1 : ℝ)| = 1 := by simp
  have hord₂ : SameOrder γ g' (crossHeights W g (-1)) := by
    have hper : ∀ {i j : Fin n} {t t' : ℝ}, SameParam i t j t' → g' j t' = g' i t := by
      rintro i j t t' ⟨rfl, k, rfl⟩
      simpa using (hg'.periodic i).int_mul k t
    intro i t j t' heq' hn hlt'
    rcases hΓ.crossHeights_meeting h g (-1) heq' hn with ⟨h1, h2, hn₁, hn₂⟩ | ⟨hi', hj', h1, h2⟩ |
      ⟨hi', hj', h1, h2⟩
    · rw [h1, h2]
      rcases lt_or_gt_of_ne (hg.ne i t j t' heq' hn) with hc | hc
      · exact hc
      · exact absurd hlt' (hsame j t' i t heq'.symm (fun hs => hn hs.symm) (fun hx =>
          (h.eq_or_eq i₁ t₁ i₂ t₂ i t heq (hx.symm.trans heq'.symm) hne).elim hn₁ hn₂) hc).not_gt
    · rw [h1, h2]
      norm_num
    · rw [hper hi', hper hj'] at hlt'
      exact absurd hlt' hlt.not_gt
  rw [hΓ.mk_liftBands_eq a' z δ h hg hg abs_one (hΓ.sameOrder_cross h hg (by linarith)) hρ₁ hρ4 hr,
    hΓ.mk_liftBands_eq a' z δ h hg hg' he hord₂ hρ₂ hρ4 hr']
  have hp := hΓ.isBandFamily_crossBands h hg abs_one hρ₁ hρ4 (right_mem_Icc.2 zero_le_one)
  have hm := hΓ.isBandFamily_crossBands h hg he hρ₂ hρ4 (right_mem_Icc.2 zero_le_one)
  have hball : IsOrientedBall (thickenedOrientation o) (crossingBall Γ) := hΓ.isOrientedBall_chart
  have hi : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatBands W 1 γ Γ g 1 ρ i₁ (t₁ + a * x, 1 * s) = crossingBall Γ (overStrip (x, s)) ∧
      flatBands W 1 γ Γ g (-1) ρ i₁ (t₁ + a * x, 1 * s) =
        crossingBall Γ (oppositeUnderStrip (x, s)) := fun x hx s _ => by
    constructor
    · rw [hΓ.flatBands_fst h g 1 ρ (abs_le.2 hx), one_mul, one_mul]; rfl
    · rw [hΓ.flatBands_fst h g (-1) ρ (abs_le.2 hx), one_mul, neg_one_mul]; rfl
  have hj : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatBands W 1 γ Γ g 1 ρ i₂ (t₂ + a * y, -1 * s) = crossingBall Γ (underStrip (y, s)) ∧
      flatBands W 1 γ Γ g (-1) ρ i₂ (t₂ + a * y, -1 * s) =
        crossingBall Γ (oppositeOverStrip (y, s)) := fun y hy s _ => by
    constructor
    · have := hΓ.flatBands_snd h g 1 ρ (abs_le.2 hy) (-1 * s)
      simp only [one_mul] at this
      rw [this]
      congr 1
      simp [underStrip, neg_div]
    · have := hΓ.flatBands_snd h g (-1) ρ (abs_le.2 hy) (-1 * s)
      simp only [one_mul] at this
      rw [this]
      congr 1
      simp [oppositeOverStrip, neg_div]
  have hinter : bandSet (flatBands W 1 γ Γ g 1 ρ) ∩ crossingBall Γ '' standardBall =
      crossingBall Γ '' (crossingTangle ∩ standardBall) := by
    rw [hΓ.bandSet_flatBands_inter h g 1 ρ, signedTangle_one]
  obtain ⟨m, bz, hz, hset, hcore, hr₀, hr₀', hlocal⟩ :=
    exists_bands_of_oriented_smoothing_local hp hball hΓ.pos hΓ.pos
      (fun x hx s hs => (hi x hx s hs).1) (fun y hy s hs => (hj y hy s hs).1) hinter
  obtain ⟨hdiag, hsub⟩ := hΓ.isDiagram_coreShadow h hne heq hg ρ hz hcore hlocal
  refine ⟨m, bz, hz, hdiag, hsub, FramedSkein.mk_triple hp hm hz ?_⟩
  refine ⟨_, hball, hp, hm, hz, ⟨i₁, t₁, a, 1, hΓ.pos, abs_one, hi⟩,
    ⟨i₂, t₂, a, -1, hΓ.pos, by simp, hj⟩, hinter,
    fun k s u hu hout => hΓ.flatBands_eq_of_notMem h g (by simp) (-1) ρ hu hout, ?_, ?_, hr₀, hr₀'⟩
  · rw [hset, union_inter_distrib_right, sdiff_inter_self, empty_union]
    exact inter_eq_left.2 (image_mono inter_subset_right)
  · rw [hset, union_sdiff_distrib, sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]

end IsCrossingChart

/-- **Changing one double point.**  If two systems of heights over a diagram differ in the order
at one double point only, the difference of the two links is a multiple of a link over a diagram
with fewer double points. -/
theorem IsDiagram.exists_switch [T2Space F] (o : Manifold.Orientation J F) (h : IsDiagram J γ)
    (hE : finrank ℝ E = 2) {i₁ i₂ : Fin n} {t₁ t₂ : ℝ} (heq : γ i₁ t₁ = γ i₂ t₂)
    (hne : ¬ SameParam i₁ t₁ i₂ t₂) {g g' : Fin n → ℝ → ℝ} (hg : IsHeights γ g)
    (hg' : IsHeights γ g') (hgt : g i₂ t₂ < g i₁ t₁) (hlt : g' i₁ t₁ < g' i₂ t₂)
    (hsame : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → γ i t ≠ γ i₁ t₁ →
      g i t < g j t' → g' i t < g' j t')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r') :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → F × ℝ) (hz : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bz) (c : R),
      IsDiagram J (coreShadow bz) ∧ doublePoints (coreShadow bz) ⊂ doublePoints γ ∧
      FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg.contDiff hg.periodic hr) -
          FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') =
        c • FramedSkein.mk (thickenedOrientation o) a' z δ bz hz := by
  obtain ⟨A, hA0, hA⟩ := h.exists_crossingChart o hE heq hne
  obtain ⟨B, hB0, hB⟩ := h.exists_crossingChart o hE heq.symm fun hs => hne hs.symm
  obtain ⟨Γ, hΓ⟩ := hA A hA0 le_rfl
  obtain ⟨Γ', hΓ'⟩ := hB B hB0 le_rfl
  rcases crossSign_eq_one_or_swap (o := o) hE (γ i₁ t₁) (h.transverse _ _ _ _ heq hne) with
    hs | hs
  · rw [hs] at hΓ
    obtain ⟨m, bz, hz, h1, h2, h3⟩ := hΓ.exists_switch_smaller (a' := a') (z := z) (δ := δ) h heq
      hne hg hg' hgt hlt hsame hr hr'
    exact ⟨m, bz, hz, z, h1, h2, h3⟩
  · rw [← heq, hs] at hΓ'
    obtain ⟨m, bz, hz, h1, h2, h3⟩ := hΓ'.exists_switch_smaller (a' := a') (z := z) (δ := δ) h
      heq.symm (fun hs => hne hs.symm) hg' hg hlt hgt (fun i t j t' he hn hx hl => by
        rcases lt_or_gt_of_ne (hg.ne i t j t' he hn) with hc | hc
        · exact hc
        · exact absurd hl (hsame j t' i t he.symm (fun hs => hn hs.symm)
            (fun hx' => hx (he.trans (hx'.trans heq))) hc).not_gt) hr' hr
    exact ⟨m, bz, hz, -z, h1, h2, by rw [neg_smul, ← h3, neg_sub]⟩

end Goldman
