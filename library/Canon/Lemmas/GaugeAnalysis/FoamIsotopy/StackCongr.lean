/-
Stacking of foams respects isotopy.
-/
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.Flattening

/-!
# Stacking respects isotopy

Isotopies of the two halves of a composite that are supported in the open halves glue to one
isotopy of the composite.

## Main results

* `GaugeAnalysis.FoamIsotopy.isIsotopic_stack_congr`: composites of isotopic foams are isotopic.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.FoamIsotopy

open InstantonWeb

/-- A family of maps of space-time put into the half of the slab that `Foam.rescale c` spreads
over the slab. -/
def halved (c : ℝ) (h : ℝ × SpaceTime → SpaceTime) (p : ℝ × SpaceTime) : SpaceTime :=
  (Foam.rescale c).symm (h (p.1, Foam.rescale c p.2))

variable {h k : ℝ × SpaceTime → SpaceTime} {c : ℝ}

/-- In the stretched coordinates the halved family is the family itself. -/
theorem rescale_halved (c : ℝ) (h : ℝ × SpaceTime → SpaceTime) (p : ℝ × SpaceTime) :
    Foam.rescale c (halved c h p) = h (p.1, Foam.rescale c p.2) :=
  Homeomorph.apply_symm_apply _ _

/-- Halving keeps smoothness. -/
theorem contDiff_halved (hh : ContDiff ℝ ∞ h) (c : ℝ) : ContDiff ℝ ∞ (halved c h) := by
  have e1 : ((Foam.rescale c).symm : SpaceTime → SpaceTime) =
      fun q => (2⁻¹ * (q.1 + c), q.2) := funext (Foam.rescale_symm_apply c)
  have e2 : (fun p : ℝ × SpaceTime => (p.1, Foam.rescale c p.2)) =
      fun p => (p.1, (2 * p.2.1 + -c, p.2.2)) := rfl
  have h1 : ContDiff ℝ ∞ ((Foam.rescale c).symm : SpaceTime → SpaceTime) := by
    rw [e1]
    exact (contDiff_const.mul (contDiff_fst.add contDiff_const)).prodMk contDiff_snd
  refine h1.comp (hh.comp ?_)
  rw [e2]
  exact contDiff_fst.prodMk (((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add
    contDiff_const).prodMk (contDiff_snd.comp contDiff_snd))

/-- Halved inverse families are inverse. -/
theorem halved_inv (hinv : ∀ s q, k (s, h (s, q)) = q) (c : ℝ) (s : ℝ) (q : SpaceTime) :
    halved c k (s, halved c h (s, q)) = q := by
  rw [halved, rescale_halved, hinv, Homeomorph.symm_apply_apply]

/-- A halved family fixes the events outside its half. -/
theorem halved_eq_self (hfix : ∀ s q, q.1 ∉ Ioo (0 : ℝ) 1 → h (s, q) = q) (s : ℝ) {q : SpaceTime}
    (hq : 2 * q.1 + -c ∉ Ioo (0 : ℝ) 1) : halved c h (s, q) = q := by
  rw [halved, hfix s _ (by rw [Foam.rescale_apply]; exact hq), Homeomorph.symm_apply_apply]

/-- A halved family keeps its half. -/
theorem halved_mem (hfix : ∀ s q, q.1 ∉ Ioo (0 : ℝ) 1 → h (s, q) = q)
    (hinv : ∀ s q, k (s, h (s, q)) = q) (s : ℝ) {q : SpaceTime}
    (hq : 2 * q.1 + -c ∈ Ioo (0 : ℝ) 1) : 2 * (halved c h (s, q)).1 + -c ∈ Ioo (0 : ℝ) 1 := by
  by_contra hn
  have e := halved_eq_self (c := c) hfix s hn
  have hqq : halved c h (s, q) = q := by
    have h1 := congrArg (fun z => halved c k (s, z)) e
    simpa [halved_inv hinv] using h1
  exact hn (hqq.symm ▸ hq)

/-- **Composites of isotopic foams are isotopic.** -/
theorem isIsotopic_stack_congr {K₀ K₁ K₂ : Web} {G G' : Foam K₁ K₂} {F F' : Foam K₀ K₁}
    (hG : G.IsIsotopic G') (hF : F.IsIsotopic F') :
    (G.stack F).IsIsotopic (G'.stack F') := by
  obtain ⟨h, k, hh, hk, hinv, hfix, h0, hmem⟩ := exists_flat_of_isIsotopic hF
  obtain ⟨g, l, hg, hl, ginv, gfix, g0, gmem⟩ := exists_flat_of_isIsotopic hG
  let H : ℝ × SpaceTime → SpaceTime := fun p => halved 0 h (p.1, halved 1 g p)
  let I : ℝ × SpaceTime → SpaceTime := fun p => halved 1 l (p.1, halved 0 k p)
  have hIH : ∀ s q, I (s, H (s, q)) = q := fun s q => by
    simp only [H, I]
    rw [halved_inv (fun s q => (hinv s q).1), halved_inv fun s q => (ginv s q).1]
  have hHI : ∀ s q, H (s, I (s, q)) = q := fun s q => by
    simp only [H, I]
    rw [halved_inv (fun s q => (ginv s q).2), halved_inv fun s q => (hinv s q).2]
  have hout : ∀ s (q : SpaceTime), q.1 ∉ Ioo (0 : ℝ) 1 → H (s, q) = q := fun s q hq => by
    simp only [H]
    rw [halved_eq_self gfix s fun hI => hq ⟨by linarith [hI.1], by linarith [hI.2]⟩,
      halved_eq_self hfix s fun hI => hq ⟨by linarith [hI.1], by linarith [hI.2]⟩]
  have hmaps : ∀ s, ∀ q ∈ Foam.slab, H (s, q) ∈ Foam.slab ∧ I (s, q) ∈ Foam.slab := by
    intro s q hq
    refine ⟨?_, ?_⟩
    · by_contra hn
      have e := hout s (H (s, q)) fun hI => hn ⟨Ioo_subset_Icc_self hI, mem_univ _⟩
      have hqq : H (s, q) = q := by
        have h1 := congrArg (fun z => I (s, z)) e
        simpa [hIH] using h1
      exact hn (hqq.symm ▸ hq)
    · by_contra hn
      have e := hout s (I (s, q)) fun hI => hn ⟨Ioo_subset_Icc_self hI, mem_univ _⟩
      rw [hHI] at e
      exact hn (e ▸ hq)
  have hkey : ∀ q, H (1, q) ∈ (G'.stack F').carrier ↔ q ∈ (G.stack F).carrier := by
    intro q
    simp only [Foam.stack, mem_union, mem_preimage, H]
    -- the first half
    have h1 : Foam.rescale 0 (halved 0 h (1, halved 1 g (1, q))) ∈ F'.carrier ↔
        Foam.rescale 0 q ∈ F.carrier := by
      rw [rescale_halved, hmem]
      by_cases hq : 2 * q.1 + -1 ∈ Ioo (0 : ℝ) 1
      · have hm := halved_mem gfix (fun s q => (ginv s q).1) 1 hq
        refine iff_of_false (fun hF => ?_) fun hF => ?_ <;>
          have h2 := (F.subset_slab hF).1.2 <;>
          simp only [Foam.rescale_apply] at h2
        · linarith [hm.1]
        · linarith [hq.1]
      · rw [halved_eq_self gfix 1 hq]
    -- the second half
    have h2 : Foam.rescale 1 (halved 0 h (1, halved 1 g (1, q))) ∈ G'.carrier ↔
        Foam.rescale 1 q ∈ G.carrier := by
      rw [← gmem (Foam.rescale 1 q), ← rescale_halved 1 g (1, q)]
      by_cases hq : 2 * (halved 1 g (1, q)).1 + -0 ∈ Ioo (0 : ℝ) 1
      · have hm := halved_mem hfix (fun s q => (hinv s q).1) 1 hq
        refine iff_of_false (fun hG => ?_) fun hG => ?_ <;>
          have h2 := (G'.subset_slab hG).1.1 <;>
          simp only [Foam.rescale_apply] at h2
        · linarith [hm.2]
        · linarith [hq.2]
      · rw [halved_eq_self hfix 1 hq]
    rw [h1, h2]
  refine ⟨H, I, ((contDiff_halved hh 0).comp (contDiff_fst.prodMk (contDiff_halved hg 1))
      ).contDiffOn, ((contDiff_halved hl 1).comp (contDiff_fst.prodMk (contDiff_halved hk 0))
      ).contDiffOn, fun s => ⟨fun q hq => (hmaps s q hq).1, fun q hq => (hmaps s q hq).2,
        fun q _ => ⟨hIH s q, hHI s q, fun hb => hout s q ?_⟩⟩, fun q _ => ?_, ?_⟩
  · rcases hb with hb | hb <;> simp [hb]
  · simp [H, halved, h0, g0]
  · refine Subset.antisymm ?_ fun z hz => ⟨I (1, z), ?_, hHI 1 z⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (hkey q).2 hq
    · exact (hkey _).1 (by rwa [hHI 1 z])

end GaugeAnalysis.FoamIsotopy

end
