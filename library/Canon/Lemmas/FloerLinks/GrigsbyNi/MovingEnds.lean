/-
Isotopy extension for upward arcs whose ends move in the end discs.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.UpArcs
import Canon.Lemmas.FloerLinks.GrigsbyNi.PlaneMotion

/-!
# Motions of upward arcs with moving ends

The motions of the end points are undone by a family of diffeomorphisms of the plane at each
height.  What remains fixes the ends, so isotopy extension applies.  Hence arcs that a motion
joins to rising arcs are carried to rising arcs by an ambient isotopy relative to the cylinder.

## Main results

* `FloerLinks.GrigsbyNi.exists_isotopy_rising_of_motion`
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot IsotopyExtension

/-- The height of the velocity is that of the curve before a level preserving map. -/
theorem deriv_snd_comp_level {Φ : ℂ × ℝ → ℂ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hlev : ∀ x, (Φ x).2 = x.2) {a : ℝ → ℂ × ℝ} (ha : ContDiff ℝ ∞ a) (t : ℝ) :
    (deriv (fun t => Φ (a t)) t).2 = (deriv a t).2 := by
  have h1 : HasDerivAt (fun t => (Φ (a t)).2) (deriv (fun t => Φ (a t)) t).2 t :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hΦ.comp ha).differentiable (by simp) t).hasDerivAt
  simp only [hlev] at h1
  exact h1.unique ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
    (ha.differentiable (by simp) t).hasDerivAt)

/-- Curves that agree on `[0, 1]` have the same velocities there. -/
theorem deriv_eq_of_eqOn {a b : ℝ → ℂ × ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : EqOn a b (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : deriv a t = deriv b t := by
  rw [← (ha.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
    ← (hb.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
    derivWithin_congr h (h ht)]

/-- Two planar families run against one another over the height. -/
def levelMap (f g : ℝ → ℂ → ℂ) (u : ℝ) (x : ℂ × ℝ) : ℂ × ℝ :=
  (f (u * (1 - Real.smoothTransition x.2)) (g (u * Real.smoothTransition x.2) x.1), x.2)

/-- The inverse of `levelMap`. -/
def levelInv (f g : ℝ → ℂ → ℂ) (u : ℝ) (x : ℂ × ℝ) : ℂ × ℝ :=
  (g (u * Real.smoothTransition x.2) (f (u * (1 - Real.smoothTransition x.2)) x.1), x.2)

/-- `levelMap` is smooth. -/
theorem contDiff_levelMap {f g : ℝ → ℂ → ℂ} (hf : ContDiff ℝ ∞ fun p : ℝ × ℂ => f p.1 p.2)
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => g p.1 p.2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => levelMap f g p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => levelInv f g p.1 p.2) := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.1 * Real.smoothTransition p.2.2 :=
    contDiff_fst.mul (Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_snd))
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.1 * (1 - Real.smoothTransition p.2.2) :=
    contDiff_fst.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_snd)))
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  exact ⟨(hf.comp (hm.prodMk (hg.comp (hl.prodMk hz)))).prodMk (contDiff_snd.comp contDiff_snd),
    (hg.comp (hl.prodMk (hf.comp (hm.prodMk hz)))).prodMk (contDiff_snd.comp contDiff_snd)⟩

/-- A planar family that keeps the open disc and fixes its outside keeps the cylinder, the open
cylinder and their complements. -/
theorem levelMap_mem {f g : ℝ → ℂ → ℂ}
    (hf : ∀ u z, (1 ≤ ‖z‖ → f u z = z) ∧ (‖z‖ < 1 → ‖f u z‖ < 1))
    (hg : ∀ u z, (1 ≤ ‖z‖ → g u z = z) ∧ (‖z‖ < 1 → ‖g u z‖ < 1)) (u : ℝ) (x : ℂ × ℝ) :
    ((levelMap f g u x ∈ cylinder ↔ x ∈ cylinder) ∧
      (levelMap f g u x ∈ openCylinder ↔ x ∈ openCylinder)) ∧
    ((levelInv f g u x ∈ cylinder ↔ x ∈ cylinder) ∧
      (levelInv f g u x ∈ openCylinder ↔ x ∈ openCylinder)) := by
  have key : ∀ (p q : ℝ → ℂ → ℂ), (∀ u z, (1 ≤ ‖z‖ → p u z = z) ∧ (‖z‖ < 1 → ‖p u z‖ < 1)) →
      (∀ u z, (1 ≤ ‖z‖ → q u z = z) ∧ (‖z‖ < 1 → ‖q u z‖ < 1)) → ∀ a b z,
      (‖p a (q b z)‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧ (‖p a (q b z)‖ < 1 ↔ ‖z‖ < 1) := fun p q hp hq a b z => by
    rcases lt_or_ge ‖z‖ 1 with h | h
    · have := (hp a _).2 ((hq b z).2 h)
      exact ⟨iff_of_true this.le h.le, iff_of_true this h⟩
    · rw [(hq b z).1 h, (hp a z).1 h]
      exact ⟨Iff.rfl, Iff.rfl⟩
  simp only [levelMap, levelInv, cylinder, openCylinder, mem_prod, mem_closedBall_zero_iff,
    mem_ball_zero_iff, key f g hf hg, key g f hg hf, iff_self, and_self]

/-- Conjugating an ambient isotopy relative to the cylinder by a diffeomorphism that keeps the
cylinder and the open cylinder. -/
theorem isAmbientIsotopyRel_conj {H : ℝ → ℂ × ℝ → ℂ × ℝ} (hH : IsAmbientIsotopyRel cylinder H)
    {Φ Ψ : ℂ × ℝ → ℂ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hl : Function.LeftInverse Ψ Φ) (hr : Function.RightInverse Ψ Φ)
    (hΦmem : ∀ x, (Φ x ∈ cylinder ↔ x ∈ cylinder) ∧ (Φ x ∈ openCylinder ↔ x ∈ openCylinder))
    (hΨmem : ∀ x, (Ψ x ∈ cylinder ↔ x ∈ cylinder) ∧ (Ψ x ∈ openCylinder ↔ x ∈ openCylinder)) :
    IsAmbientIsotopyRel cylinder fun u x => Φ (H u (Ψ x)) := by
  refine ⟨hΦ.comp (hH.1.comp (contDiff_fst.prodMk (hΨ.comp contDiff_snd))),
    fun x => by simp only [hH.2.1, hr x], fun u => ?_⟩
  obtain ⟨⟨K, hK, hKl, hKr⟩, hfix, hB, hC⟩ := hH.2.2 u
  refine ⟨⟨fun x => Φ (K (Ψ x)), hΦ.comp (hK.comp hΨ), fun x => ?_, fun x => ?_⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show Φ (K (Ψ (Φ (H u (Ψ x))))) = x
    rw [hl, hKl, hr]
  · show Φ (H u (Ψ (Φ (K (Ψ x))))) = x
    rw [hl, hKr, hr]
  · rw [frontier_cylinder] at hx
    show Φ (H u (Ψ x)) = x
    rw [hfix (Ψ x) (by
      rw [frontier_cylinder]
      exact ⟨(hΨmem x).1.2 hx.1, fun h => hx.2 ((hΨmem x).2.1 h)⟩), hr x]
  · exact (hΦmem _).1.2 (hB ((hΨmem x).1.2 hx))
  · exact fun h => hC (show Ψ x ∈ cylinderᶜ from fun h' => hx ((hΨmem x).1.1 h'))
      ((hΦmem _).1.1 h)

/-- Curves of a system are separated. -/
theorem exists_separating_nhds {ι : Type*} [Finite ι] {c : ι → ℝ → ℂ × ℝ}
    (hc : ∀ i, Continuous (c i))
    (hinj : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, c i t = c j t' → i = j ∧ t = t')
    (i : ι) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (c i t₁), ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, c j t ∈ U → j = i ∧ |t - t₁| < ε := by
  set C : Set (ℂ × ℝ) := (⋃ j ∈ {j | j ≠ i}, c j '' Icc (0 : ℝ) 1) ∪
    c i '' (Icc (0 : ℝ) 1 \ Ioo (t₁ - ε) (t₁ + ε))
  have hC : IsCompact C := ((Set.toFinite _).isCompact_biUnion
    fun j _ => isCompact_Icc.image (hc j)).union ((isCompact_Icc.diff isOpen_Ioo).image (hc i))
  refine ⟨Cᶜ, hC.isClosed.isOpen_compl.mem_nhds ?_, fun j t ht htU => ?_⟩
  · rintro (h | ⟨t, ⟨ht, hn⟩, he⟩)
    · obtain ⟨j, hj, t, ht, he⟩ := mem_iUnion₂.1 h
      exact hj (hinj j i t ht t₁ ht₁ he).1
    · rw [(hinj i i t ht t₁ ht₁ he).2] at hn
      exact hn ⟨by linarith, by linarith⟩
  · by_cases hj : j = i
    · subst hj
      refine ⟨rfl, not_le.1 fun h => htU ?_⟩
      refine mem_union_right _ (mem_image_of_mem _ (mem_sdiff_of_mem ht fun hm => ?_))
      rw [le_abs] at h
      rcases h with h | h <;> linarith [hm.1, hm.2]
    · exact absurd (mem_union_left _
        (mem_iUnion₂_of_mem (show j ∈ {j | j ≠ i} from hj) (mem_image_of_mem (c j) ht))) htU

/-- **Arcs joined to rising arcs by a motion with moving ends rise after an ambient isotopy
relative to the cylinder.** -/
theorem exists_isotopy_rising_of_motion {ι : Type*} [Fintype ι] (a : ℝ → ι → ℝ → ℂ × ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 i p.2) (hup : ∀ u, IsUpSystem (a u))
    (hr : ∀ i, IsRising (a 0 i)) :
    ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ, IsAmbientIsotopyRel cylinder H ∧
      ∀ i, IsRising fun t => H 1 (a 1 i t) := by
  set σ := Real.smoothTransition
  -- the motions of the ends
  have hend : ∀ t, ∀ i, ContDiff ℝ ∞ fun u => (a u i t).1 := fun t i =>
    contDiff_fst.comp ((ha i).comp (contDiff_id.prodMk contDiff_const))
  obtain ⟨g₀, χ₀, hg₀, hχ₀, hχg₀, hgχ₀, hg₀0, hfix₀, hball₀, htrack₀⟩ :=
    exists_plane_isotopy (fun i u => (a u i 0).1) (hend 0)
      (fun i u _ => ((hup u).arc i).zero.1) fun i j u _ he =>
        (hup u).disjoint i j 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
          (Prod.ext he (((hup u).arc i).zero.2.trans ((hup u).arc j).zero.2.symm))
  obtain ⟨g₁, χ₁, hg₁, hχ₁, hχg₁, hgχ₁, hg₁0, hfix₁, hball₁, htrack₁⟩ :=
    exists_plane_isotopy (fun i u => (a u i 1).1) (hend 1)
      (fun i u _ => ((hup u).arc i).one.1) fun i j u _ he =>
        (hup u).disjoint i j 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
          (Prod.ext he (((hup u).arc i).one.2.trans ((hup u).arc j).one.2.symm))
  have hχ₀0 : ∀ z, χ₀ 0 z = z := fun z => by conv_lhs => rw [← hg₀0 z, hχg₀]
  have hχ₁0 : ∀ z, χ₁ 0 z = z := fun z => by conv_lhs => rw [← hg₁0 z, hχg₁]
  set K : ℝ → ℂ × ℝ → ℂ × ℝ := levelMap g₀ g₁
  set L : ℝ → ℂ × ℝ → ℂ × ℝ := levelInv χ₀ χ₁
  have hKs : ∀ u, ContDiff ℝ ∞ (K u) := fun u =>
    (contDiff_levelMap hg₀ hg₁).1.comp (contDiff_const.prodMk contDiff_id)
  have hLs : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => L p.1 p.2 := (contDiff_levelMap hχ₀ hχ₁).2
  have hLu : ∀ u, ContDiff ℝ ∞ (L u) := fun u => hLs.comp (contDiff_const.prodMk contDiff_id)
  have hKL : ∀ u, Function.LeftInverse (K u) (L u) := fun u x => by
    simp [K, L, levelMap, levelInv, hgχ₀, hgχ₁]
  have hLK : ∀ u, Function.LeftInverse (L u) (K u) := fun u x => by
    simp [K, L, levelMap, levelInv, hχg₀, hχg₁]
  have hKmem : ∀ u x, (K u x ∈ cylinder ↔ x ∈ cylinder) ∧
      (K u x ∈ openCylinder ↔ x ∈ openCylinder) := fun u x => (levelMap_mem
    (fun u z => ⟨fun h => (hfix₀ u z h).1, fun h => (hball₀ u z h).1⟩)
    (fun u z => ⟨fun h => (hfix₁ u z h).1, fun h => (hball₁ u z h).1⟩) u x).1
  have hLmem : ∀ u x, (L u x ∈ cylinder ↔ x ∈ cylinder) ∧
      (L u x ∈ openCylinder ↔ x ∈ openCylinder) := fun u x => (levelMap_mem
    (fun u z => ⟨fun h => (hfix₀ u z h).2, fun h => (hball₀ u z h).2⟩)
    (fun u z => ⟨fun h => (hfix₁ u z h).2, fun h => (hball₁ u z h).2⟩) u x).2
  -- the motion with fixed ends
  set c : ι → ℝ → ℝ → ℂ × ℝ := fun i u t => L u (a (σ u) i t) with hc
  have hcs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c i p.1 p.2 := fun i =>
    hLs.comp (contDiff_fst.prodMk
      ((ha i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)))
  have hlevel : ∀ u i t, (deriv (c i u) t).2 = (deriv (a (σ u) i) t).2 := fun u i t =>
    deriv_snd_comp_level (hLu u) (fun x => rfl) ((hup (σ u)).arc i).contDiff t
  have hbot : ∀ u i, c i u 0 = ((a 0 i 0).1, 0) := fun u i => by
    simp only [hc, L, levelInv, ((hup (σ u)).arc i).zero.2, Real.smoothTransition.zero,
      sub_zero, mul_one, mul_zero, hχ₁0, ← htrack₀ u i, σ, hχg₀]
  have htop : ∀ u i, c i u 1 = ((a 0 i 1).1, 1) := fun u i => by
    simp only [hc, L, levelInv, ((hup (σ u)).arc i).one.2, Real.smoothTransition.one,
      sub_self, mul_one, mul_zero, hχ₀0, ← htrack₁ u i, σ, hχg₁]
  obtain ⟨H, hH, hH1⟩ := exists_isAmbientIsotopyRel_of_family isClosed_cylinder
    (fun _ : ι => Icc (0 : ℝ) 1) c hcs
    (fun u => isCompact_iUnion fun i => isCompact_Icc.image
      ((hcs i).continuous.comp (continuous_const.prodMk continuous_id)))
    (fun u i t₁ ht₁ ε hε => by
      obtain ⟨U, hU, hsep⟩ := exists_separating_nhds (c := fun i t => c i u t)
        (fun i => (hcs i).continuous.comp (continuous_const.prodMk continuous_id))
        (fun i j t ht t' ht' he => by
          have he' := (hKL u).injective he
          obtain rfl := (hup (σ u)).disjoint i j t ht t' ht' he'
          exact ⟨rfl, ((hup (σ u)).arc i).injOn ht ht' he'⟩) i ht₁ hε
      refine ⟨U, hU, fun j t ht htU => ?_⟩
      obtain ⟨rfl, hlt⟩ := hsep j t ht htU
      exact ⟨t, hlt, fun _ => rfl⟩)
    (fun u i t₁ ht₁ => by
      rcases eq_or_lt_of_le ht₁.1 with e | h0
      · subst e
        refine Or.inr ⟨ContinuousLinearMap.snd ℝ ℂ ℝ, ?_, ?_,
          fun s => (hbot s i).trans (hbot u i).symm⟩
        · simpa [hlevel] using ((hup (σ u)).arc i).transverse 0 (Or.inl rfl)
        · rw [hbot]
          filter_upwards [continuous_fst.norm.continuousAt.eventually
            (eventually_lt_nhds ((hup 0).arc i).zero.1), continuous_snd.continuousAt.eventually
            (eventually_lt_nhds (zero_lt_one' ℝ))] with x hx hx' hxf
          rw [frontier_cylinder] at hxf
          show x.2 = 0
          by_contra hne
          exact hxf.2 ⟨mem_ball_zero_iff.2 hx, lt_of_le_of_ne hxf.1.2.1 (Ne.symm hne), hx'⟩
      rcases eq_or_lt_of_le ht₁.2 with e | h1
      · subst e
        refine Or.inr ⟨ContinuousLinearMap.snd ℝ ℂ ℝ, ?_, ?_,
          fun s => (htop s i).trans (htop u i).symm⟩
        · simpa [hlevel] using ((hup (σ u)).arc i).transverse 1 (Or.inr rfl)
        · rw [htop]
          filter_upwards [continuous_fst.norm.continuousAt.eventually
            (eventually_lt_nhds ((hup 0).arc i).one.1), continuous_snd.continuousAt.eventually
            (eventually_gt_nhds (zero_lt_one' ℝ))] with x hx hx' hxf
          rw [frontier_cylinder] at hxf
          show x.2 = 1
          by_contra hne
          exact hxf.2 ⟨mem_ball_zero_iff.2 hx, hx', lt_of_le_of_ne hxf.1.2.2 hne⟩
      refine Or.inl ⟨fun h => ((hup (σ u)).arc i).deriv_ne_zero t₁ ht₁ ?_, ?_⟩
      · have hd : deriv (c i u) t₁ = fderiv ℝ (L u) (a (σ u) i t₁) (deriv (a (σ u) i) t₁) :=
          (((hLu u).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t₁
            (((hup (σ u)).arc i).contDiff.differentiable (by simp) t₁).hasDerivAt).deriv
        exact injective_fderiv_of_leftInverse (hLu u) (hKs u) (hKL u) _
          ((hd.symm.trans h).trans (map_zero _).symm)
      · rw [frontier_cylinder]
        exact fun hm => hm.2 ((hLmem u _).2.2
          (((hup (σ u)).arc i).mem_openCylinder t₁ ⟨h0, h1⟩)))
  obtain ⟨H', hH', hrev⟩ := hH.exists_reverse
  refine ⟨fun u x => K 1 (H' u (L 1 x)),
    isAmbientIsotopyRel_conj hH' (hKs 1) (hLu 1) (hLK 1) (hKL 1) (hKmem 1) (hLmem 1),
    fun i t ht => ?_⟩
  have he : EqOn (fun t => K 1 (H' 1 (L 1 (a 1 i t)))) (fun t => K 1 (a 0 i t)) (Icc 0 1) :=
    fun s hs => by
    have h1 : c i 1 s = L 1 (a 1 i s) := by simp [hc, σ]
    have h0 : c i 0 s = a 0 i s := by simp [hc, σ, L, levelInv, hχ₀0, hχ₁0]
    simp only
    rw [← h1, ← hH1 i s hs, hrev, h0]
  have hd : deriv (fun t => K 1 (H' 1 (L 1 (a 1 i t)))) t = deriv (fun t => K 1 (a 0 i t)) t :=
    deriv_eq_of_eqOn ((hKs 1).comp ((contDiff_stage hH' 1).comp
      ((hLu 1).comp ((hup 1).arc i).contDiff))) ((hKs 1).comp ((hup 0).arc i).contDiff) he ht
  show 0 < (deriv (fun t => K 1 (H' 1 (L 1 (a 1 i t)))) t).2
  rw [hd, deriv_snd_comp_level (hKs 1) (fun x => rfl) ((hup 0).arc i).contDiff]
  exact hr i t ht

end GrigsbyNi

end FloerLinks
