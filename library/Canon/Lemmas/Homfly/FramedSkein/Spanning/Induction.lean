/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.Angle
import Canon.Lemmas.Goldman.Turaev.MulAbove
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CoreMem
import Canon.Lemmas.Homfly.FramedSkein.Spanning.DiagramSwitch

/-!
# Spanning the skein algebra of a surface by knots

Let `S` be a subalgebra of the framed HOMFLYPT skein algebra of an oriented surface at a unit
framing parameter, and let it contain, over every diagram of one curve, some knot with that
shadow.  Then it contains every link whose centre lines project to a diagram: changing the order
at one double point costs a link with fewer double points, and a link whose components lie one
above the other is the product of its components.

## Main results

* `Goldman.mk_liftBands_eq_of_sameOrder`: the same order gives the same class.
* `Goldman.IsDiagram.mk_liftBands_mem_of_exists`: one order suffices, up to smaller diagrams.
* `Goldman.mk_mem_of_knots`: knots suffice.
-/

open Set Function Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

open Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  {o : Manifold.Orientation J F} {R : Type*} [CommRing R] {a z δ : R}
  {n : ℕ} {γ : Fin n → ℝ → F}

omit [T2Space F] in
/-- Vertical bands over a diagram at heights with the same order have one class. -/
theorem mk_liftBands_eq_of_sameOrder (h : IsDiagram J γ) {g g' : Fin n → ℝ → ℝ}
    (hg : IsHeights γ g) (hg' : IsHeights γ g') (hord : SameOrder γ g g') {r r' : ℝ}
    (hr : IsGap γ g r) (hr' : IsGap γ g' r') :
    FramedSkein.mk (thickenedOrientation o) a z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) =
      FramedSkein.mk (thickenedOrientation o) a z δ _
        (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') := by
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_liftFamily h hg hg' hr hr' hord
  exact FramedSkein.mk_congr _ a z δ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨B, Equiv.refl _, fun _ => 1, h1, h2, fun _ => abs_one, h3, fun i s t => by simp [h4]⟩))

/-- The thickened surface is three-dimensional. -/
theorem finrank_prod_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) :
    finrank ℝ (E × ℝ) = 3 := by
  rw [finrank_prod, hE, finrank_self]

/-- The set `S` contains every vertical link over the diagram `γ`. -/
def LiftsMem (S : Submodule R (FramedSkein (thickenedOrientation o) a z δ)) {n : ℕ}
    {γ : Fin n → ℝ → F} (h : IsDiagram J γ) : Prop :=
  ∀ (g : Fin n → ℝ → ℝ) (hg : IsHeights γ g) (r : ℝ) (hr : IsGap γ g r),
    FramedSkein.mk (thickenedOrientation o) a z δ _
      (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S

variable {S : Submodule R (FramedSkein (thickenedOrientation o) a z δ)}

/-- If the links over all smaller diagrams lie in `S`, it is enough that one link over `γ` does. -/
theorem IsDiagram.mk_liftBands_mem_of_exists (h : IsDiagram J γ) (ha : IsUnit a)
    (hE : finrank ℝ E = 2)
    (hsmall : ∀ (m : ℕ) (γ' : Fin m → ℝ → F) (h' : IsDiagram J γ'),
      doublePoints γ' ⊂ doublePoints γ → LiftsMem S h')
    {g₀ : Fin n → ℝ → ℝ} (hg₀ : IsHeights γ g₀) {r₀ : ℝ} (hr₀ : IsGap γ g₀ r₀)
    (hmem : FramedSkein.mk (thickenedOrientation o) a z δ _
      (isBandFamily_liftBands h hg₀.contDiff hg₀.periodic hr₀) ∈ S) : LiftsMem S h := by
  let D : (Fin n → ℝ → ℝ) → Set F := fun g => {x | ∃ i t j t', γ i t = x ∧ γ j t' = x ∧
    ¬ SameParam i t j t' ∧ g i t < g j t' ∧ g₀ j t' < g₀ i t}
  suffices key : ∀ (N : ℕ) (g : Fin n → ℝ → ℝ) (hg : IsHeights γ g), (D g).ncard ≤ N →
      ∀ (r : ℝ) (hr : IsGap γ g r), FramedSkein.mk (thickenedOrientation o) a z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S from
    fun g hg r hr => key _ g hg le_rfl r hr
  have hDfin : ∀ g, (D g).Finite := fun g => h.finite_doublePoints.subset
    fun x ⟨i, t, j, t', h1, h2, h3, _⟩ => ⟨i, t, j, t', h1, h2, h3⟩
  intro N
  induction N using Nat.strong_induction_on with | _ N ih =>
  intro g hg hN r hr
  rcases (D g).eq_empty_or_nonempty with hempty | ⟨x, i, t, j, t', rfl, hx, hne, hgx, hg₀x⟩
  · have hord : SameOrder γ g g₀ := fun i t j t' heq hne hlt => by
      rcases lt_or_gt_of_ne (hg₀.ne i t j t' heq hne) with hc | hc
      · exact hc
      · exact absurd (show γ i t ∈ D g from ⟨i, t, j, t', rfl, heq.symm, hne, hlt, hc⟩)
          (hempty ▸ notMem_empty _)
    rwa [mk_liftBands_eq_of_sameOrder h hg hg₀ hord hr hr₀]
  obtain ⟨A, hA0, hA⟩ := h.exists_crossingChart o hE hx.symm hne
  obtain ⟨Γ, hΓ⟩ := hA A hA0 le_rfl
  set σ := crossSign o (γ i t) (pathVelocity J (γ i) t) (pathVelocity J (γ j) t')
  set f := crossHeights (crossWindows i t j t' σ A) g 1 with hfdef
  have hf : IsHeights γ f := hΓ.isHeights_cross h hg one_ne_zero
  have hkeep : ∀ k u l u', γ k u = γ l u' → ¬ SameParam k u l u' → γ k u ≠ γ i t →
      f k u = g k u ∧ f l u' = g l u' := by
    intro k u l u' he hn hx'
    rcases hΓ.crossHeights_meeting h g 1 he hn with ⟨e1, e2, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
    · exact ⟨e1, e2⟩
    · exact absurd (h.apply_eq_of_sameParam hs) hx'
    · exact absurd ((h.apply_eq_of_sameParam hs).trans hx) hx'
  have hfx : f j t' < f i t := by
    rcases hΓ.crossHeights_meeting h g 1 hx.symm hne with ⟨-, -, hn, -⟩ | ⟨-, -, e1, e2⟩ | ⟨hs, -⟩
    · exact absurd (SameParam.refl i t) hn
    · rw [hfdef, e1, e2]; norm_num
    · exact absurd hs.symm hne
  have hDf : D f ⊂ D g := by
    refine Set.ssubset_iff_exists.2 ⟨?_, γ i t, ⟨i, t, j, t', rfl, hx, hne, hgx, hg₀x⟩, ?_⟩
    · rintro y ⟨k, u, l, u', rfl, hy, hn, hlt, hlt₀⟩
      by_cases hxy : γ k u = γ i t
      · exact ⟨i, t, j, t', hxy.symm, hx.trans hxy.symm, hne, hgx, hg₀x⟩
      · obtain ⟨e1, e2⟩ := hkeep k u l u' hy.symm hn hxy
        exact ⟨k, u, l, u', rfl, hy, hn, e1 ▸ e2 ▸ hlt, hlt₀⟩
    · rintro ⟨k, u, l, u', hk, hl, hn, hlt, hlt₀⟩
      rcases hΓ.crossHeights_meeting h g 1 (hk.trans hl.symm) hn with ⟨-, -, hn₁, hn₂⟩ |
        ⟨-, -, e1, e2⟩ | ⟨hs, hs', -⟩
      · exact (h.eq_or_eq i t j t' k u hx.symm hk.symm hne).elim hn₁ hn₂
      · rw [hfdef, e1, e2] at hlt
        norm_num at hlt
      · obtain ⟨rfl, p, rfl⟩ := hs
        obtain ⟨rfl, q, rfl⟩ := hs'
        have hper : ∀ (k : Fin n) (u : ℝ) (l : ℤ), g₀ k (u + l) = g₀ k u := fun k u l => by
          simpa using (hg₀.periodic k).int_mul l u
        rw [hper, hper] at hlt₀
        exact lt_irrefl _ (hlt₀.trans hg₀x)
  obtain ⟨ρ, hρ⟩ := hf.exists_isGap h
  have hfS := ih _ (lt_of_lt_of_le (ncard_lt_ncard hDf (hDfin g)) hN) f hf le_rfl ρ hρ
  obtain ⟨m, bz, hz, c, hd, hsub, hdiff⟩ := h.exists_switch (a' := a) (z := z) (δ := δ) o hE
    hx.symm hne hf hg hfx hgx (fun k u l u' he hn hx' hlt => by
      obtain ⟨e1, e2⟩ := hkeep k u l u' he hn hx'
      rwa [e1, e2] at hlt) hρ hr
  have hH := isHeights_coreShadow hz
  obtain ⟨r', hr'⟩ := hH.exists_isGap hd
  have hzS := (FramedSkein.mk_mem_iff_of_core_eq (S := S) ha (finrank_prod_real hE)
    (isBandFamily_liftBands hd hH.contDiff hH.periodic hr') hz fun k s => by
      simp [liftBands_apply, coreShadow]).1 (hsmall m _ hd hsub _ hH r' hr')
  have h' := S.sub_mem hfS (S.smul_mem c hzS)
  rwa [← hdiff, sub_sub_cancel] at h'

section Subalgebra

variable {A : Subalgebra R (FramedSkeinAlgebra o a z δ)}

/-- If over each component of a diagram some knot lies in a subalgebra, so does some link over the
diagram: the one with the components one above the other. -/
theorem exists_mem_of_components (h : IsDiagram J γ)
    (hcomp : ∀ i (hi : IsDiagram J fun _ : Fin 1 => γ i),
      ∃ (g : Fin 1 → ℝ → ℝ) (hg : IsHeights (fun _ : Fin 1 => γ i) g) (r : ℝ)
        (hr : IsGap (fun _ : Fin 1 => γ i) g r), FramedSkein.mk (thickenedOrientation o) a z δ _
          (isBandFamily_liftBands hi hg.contDiff hg.periodic hr) ∈ Subalgebra.toSubmodule A) :
    ∃ (g : Fin n → ℝ → ℝ) (hg : IsHeights γ g) (r : ℝ) (hr : IsGap γ g r),
      FramedSkein.mk (thickenedOrientation o) a z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ Subalgebra.toSubmodule A := by
  induction n with
  | zero =>
    refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, 1,
      ⟨one_pos, fun i => i.elim0⟩, ?_⟩
    rw [FramedSkein.mk_congr _ a z δ (b' := Fin.elim0)
      (hb' := IsBandFamily.of_fin_zero _)
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0)]
    exact A.one_mem
  | succ m ih =>
    have hinj : Injective (fun i : Fin m => i.succ) := Fin.succ_injective m
    have ht : IsDiagram J (γ ∘ fun i : Fin m => i.succ) := h.comp hinj
    have hh : IsDiagram J fun _ : Fin 1 => γ 0 :=
      h.comp (e := fun _ : Fin 1 => (0 : Fin (m + 1))) (injective_of_subsingleton _)
    obtain ⟨g', hg', r', hr', hT⟩ := ih ht fun i hi => hcomp i.succ hi
    obtain ⟨g₀, hg₀, r₀, hr₀, hH⟩ := hcomp 0 hh
    have hbdd : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Periodic f 1 → ∃ B, ∀ t, |f t| ≤ B :=
        fun f hf hp => by
      obtain ⟨B, hB⟩ :=
        ((hp.compact_of_continuous one_ne_zero hf.continuous).isBounded).exists_norm_le
      exact ⟨B, fun t => hB _ ⟨t, rfl⟩⟩
    obtain ⟨B₀, hB₀⟩ := hbdd _ (hg₀.contDiff 0) (hg₀.periodic 0)
    choose B hB using fun i => hbdd _ (hg'.contDiff i) (hg'.periodic i)
    set C := |B₀| + ∑ i, |B i| + 3 with hC
    let G : Fin (m + 1) → ℝ → ℝ := Fin.cons (fun t => g₀ 0 t + C) g'
    have habove : ∀ t i t', g' i t' + 2 < g₀ 0 t + C := fun t i t' => by
      have h1 : |B i| ≤ ∑ k, |B k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (B k)) (Finset.mem_univ i)
      have h2 := abs_le.1 ((hB₀ t).trans (le_abs_self _))
      have h3 := abs_le.1 ((hB i t').trans ((le_abs_self _).trans h1))
      simp only [hC]
      linarith [h2.1, h3.2]
    have hG : IsHeights γ G := by
      refine ⟨fun i => ?_, fun i => ?_, fun i t j t' heq hne => ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) i
        · exact (hg₀.contDiff 0).add contDiff_const
        · simpa [G] using hg'.contDiff k
      · refine Fin.cases ?_ (fun k => ?_) i
        · exact fun t => congrArg (· + C) (hg₀.periodic 0 t)
        · simpa [G] using hg'.periodic k
      · induction i using Fin.cases <;> induction j using Fin.cases <;>
          simp only [G, Fin.cons_zero, Fin.cons_succ]
        · exact fun he => hg₀.ne 0 t 0 t' heq (fun hs => hne ⟨rfl, hs.2⟩) (add_right_cancel he)
        · exact fun he => by linarith [habove t ‹_› t']
        · exact fun he => by linarith [habove t' ‹_› t]
        · exact hg'.ne _ t _ t' heq fun hs => hne ⟨congrArg Fin.succ hs.1, hs.2⟩
    obtain ⟨ρ, hρ⟩ := hG.exists_isGap h
    set r := min ρ (1 / 2)
    have hr : IsGap γ G r := hρ.mono (lt_min hρ.1 (by norm_num)) (min_le_left _ _)
    let g₁ : Fin 1 → ℝ → ℝ := fun _ t => g₀ 0 t + C
    have hg₁ : IsHeights (fun _ : Fin 1 => γ 0) g₁ :=
      ⟨fun _ => (hg₀.contDiff 0).add contDiff_const,
        fun _ t => congrArg (· + C) (hg₀.periodic 0 t), fun i t j t' heq hne he =>
          hg₀.ne i t j t' heq hne (by fin_cases i; fin_cases j; exact add_right_cancel he)⟩
    have hr₁ : IsGap (fun _ : Fin 1 => γ 0) g₁ r :=
      ⟨hr.1, fun i t j t' heq hne => by
        simpa [G, g₁] using hr.2 0 t 0 t' heq fun hs => hne ⟨Subsingleton.elim _ _, hs.2⟩⟩
    have hr₂ : IsGap (γ ∘ fun i : Fin m => i.succ) g' r :=
      ⟨hr.1, fun i t j t' heq hne => by
        simpa [G] using hr.2 i.succ t j.succ t' heq fun hs =>
          hne ⟨Fin.succ_injective m hs.1, hs.2⟩⟩
    rw [mk_liftBands_eq_of_sameOrder hh hg₀ hg₁ (fun i t j t' _ _ hlt => by
      fin_cases i; fin_cases j; exact (add_lt_add_iff_right C).2 hlt) hr₀ hr₁] at hH
    rw [mk_liftBands_eq_of_sameOrder ht hg' hg' (fun _ _ _ _ _ _ hlt => hlt) hr' hr₂] at hT
    have hb := isBandFamily_liftBands h hG.contDiff hG.periodic hr
    have hσ : ∀ k : Fin (1 + m), Fin.append (liftBands (fun _ : Fin 1 => γ 0) g₁ r)
        (liftBands (γ ∘ fun i : Fin m => i.succ) g' r) k =
        liftBands γ G r (finCongr (Nat.add_comm 1 m) k) := by
      intro k
      induction k using Fin.addCases with
      | left i =>
        have : finCongr (Nat.add_comm 1 m) (Fin.castAdd m i) = 0 := Fin.ext (by simp)
        rw [this, Fin.append_left]
        funext p
        simp [G, g₁]
      | right i =>
        have : finCongr (Nat.add_comm 1 m) (Fin.natAdd 1 i) = i.succ :=
          Fin.ext (by simp)
        rw [this, Fin.append_right]
        funext p
        simp [G]
    refine ⟨G, hG, r, hr, ?_⟩
    have hu : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (Fin.append (liftBands (fun _ : Fin 1 => γ 0) g₁ r)
        (liftBands (γ ∘ fun i : Fin m => i.succ) g' r)) := by
      rw [funext hσ]
      exact hb.reindex (finCongr _).injective
    rw [← FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex hu hb _ hσ),
      ← mul_mk_of_above (isBandFamily_liftBands hh hg₁.contDiff hg₁.periodic hr₁)
        (isBandFamily_liftBands ht hg'.contDiff hg'.periodic hr₂) ?_ hu]
    · exact A.mul_mem hH hT
    · rintro _ ⟨k, s, t, hts, rfl⟩ _ ⟨l, s', t', hts', rfl⟩ -
      simp only [liftBands_apply, g₁]
      have h2 : r ≤ 1 / 2 := min_le_right _ _
      have h4 := abs_le.1 hts
      have h5 := abs_le.1 hts'
      nlinarith [habove s l s', hr.1]

/-- **Knots suffice.**  A subalgebra of the skein algebra which contains some knot over every
diagram of one curve contains every link with a diagram as shadow. -/
theorem mk_mem_of_knots (ha : IsUnit a) (hE : finrank ℝ E = 2)
    (hknot : ∀ (γ : Fin 1 → ℝ → F) (h : IsDiagram J γ),
      ∃ (g : Fin 1 → ℝ → ℝ) (hg : IsHeights γ g) (r : ℝ) (hr : IsGap γ g r),
        FramedSkein.mk (thickenedOrientation o) a z δ _
          (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ Subalgebra.toSubmodule A)
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b)
    (hd : IsDiagram J (coreShadow b)) :
    FramedSkein.mk (thickenedOrientation o) a z δ b hb ∈ A := by
  suffices key : ∀ (N m : ℕ) (γ : Fin m → ℝ → F) (h : IsDiagram J γ),
      (doublePoints γ).ncard ≤ N → LiftsMem (Subalgebra.toSubmodule A) h by
    have hH := isHeights_coreShadow hb
    obtain ⟨r, hr⟩ := hH.exists_isGap hd
    exact (FramedSkein.mk_mem_iff_of_core_eq (S := Subalgebra.toSubmodule A) ha
      (finrank_prod_real hE) (isBandFamily_liftBands hd hH.contDiff hH.periodic hr) hb
      fun k s => by simp [liftBands_apply, coreShadow]).1 (key _ n _ hd le_rfl _ hH r hr)
  intro N
  induction N using Nat.strong_induction_on with | _ N ih =>
  intro m γ h hN
  have hfin := h.finite_doublePoints
  have hsmall : ∀ (k : ℕ) (γ' : Fin k → ℝ → F) (h' : IsDiagram J γ'),
      doublePoints γ' ⊂ doublePoints γ → LiftsMem (Subalgebra.toSubmodule A) h' :=
    fun k γ' h' hsub => ih _ (lt_of_lt_of_le (ncard_lt_ncard hsub hfin) hN) k γ' h' le_rfl
  obtain ⟨g, hg, r, hr, hmem⟩ := exists_mem_of_components (A := A) h fun i hi => by
    obtain ⟨g, hg, r, hr, hmem⟩ := hknot _ hi
    refine ⟨g, hg, r, hr, hi.mk_liftBands_mem_of_exists ha hE (fun k γ' h' hsub =>
      hsmall k γ' h' (hsub.trans_subset ?_)) hg hr hmem g hg r hr⟩
    rintro x ⟨k, t, l, t', hk, hl, hne⟩
    exact ⟨i, t, i, t', hk, hl, fun hs => hne ⟨Subsingleton.elim _ _, hs.2⟩⟩
  exact h.mk_liftBands_mem_of_exists ha hE hsmall hg hr hmem

end Subalgebra

end Goldman
