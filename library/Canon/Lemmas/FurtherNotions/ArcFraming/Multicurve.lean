/-
Framings of the relative multicurves of a surface in an `I`-bundle.
-/
import Canon.Lemmas.FurtherNotions.ArcFraming.Existence
import Canon.Lemmas.FurtherNotions.ArcFraming.Section
import Canon.Lemmas.Skein.RelFibred.ClosedTail
import Canon.Surface.SmoothRelMulticurve

/-!
# Framings of multicurves in the zero section

Let `p : W → F` be an `I`-bundle over a surface, with a three-manifold `W` and the zero section `s`.
Every smooth relative multicurve of `F` whose end points lie under the centres of framed points of
`W` on the zero section has a framing in `W`: its image under `s` is the system of the centre lines
of a relative framed link.

## Main results

* `FurtherNotions.ArcFraming.exists_isRelFramingOf_zeroSection`: the framing.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherNotions.ArcFraming

open Skein Surface FurtherNotions.TransverseEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W}

/-- **Relative multicurves have framings.** Let the centres of the framed points `ξ` lie on the zero
section `s` of an `I`-bundle, and let `C` be a smooth relative multicurve of the base whose end
points are the points under these centres. Then some relative framed link is a framing of the image
of `C` under `s`. -/
theorem exists_isRelFramingOf_zeroSection (hE : Module.finrank ℝ E = 3)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ) (hξs : ∀ i, ξ i 0 ∈ range s) {C : Set F}
    (hC : IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C) :
    ∃ L, IsRelFramingOf I univ ξ L (s '' C) := by
  have hps' : Fibred.IsSectioned I (𝓡∂ 2) p s := hps.isSectioned
  have hs : Function.Injective s := fun x y h => by
    rw [← hps'.proj_section x, h, hps'.proj_section]
  obtain ⟨n, m, K, γ, hK, hγ, hKd, hγd, hKγ, rfl, hP⟩ := hC
  obtain ⟨c, hc, hcs, hcK⟩ := Fibred.exists_isCoreSystem_zeroSection_of_curves hps'
    (fun i => (hK i).1) hKd
  have hend : ∀ e : Bool, (endFlip e (0, 0)).1 = 0 ∨ (endFlip e (0, 0)).1 = 1 := fun e =>
    (endFlip_fst_eq_iff e _).2 (Or.inl rfl)
  have hτ : ∀ j (e : Bool), ∃ i, ξ i 0 = s (γ j (endFlip e (0, 0)).1) := fun j e => by
    have h1 : γ j (endFlip e (0, 0)).1 ∈ {x : F | ∃ i, s x = ξ i 0} := by
      rw [hP]
      exact ⟨j, (hend e).imp (fun h => by rw [h]) fun h => by rw [h]⟩
    exact h1.imp fun i hi => hi.symm
  choose τ hτ using hτ
  have hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ γ j '' Icc 0 1 := fun j t ht =>
    mem_image_of_mem _ ht
  have hcK' : ∀ i t, p (c i t) ∈ K i := fun i t => hcK i ▸ mem_range_self t
  have hnhds : ∀ t ∈ Ioo (0 : ℝ) 1, Icc (0 : ℝ) 1 ∈ 𝓝 t := fun t ht => Icc_mem_nhds ht.1 ht.2
  refine (exists_isRelFramingOf hE hξ hc (g := fun j t => s (γ j t)) (τ := τ)
    (fun j => hps'.contMDiff_section.comp_contMDiffOn (hγ j).1) (fun j t ht h0 => ?_)
    (fun j t ht => ?_) (fun j j' t ht t' ht' h => ?_) (fun i j t t' ht' h => ?_) hτ (fun i => ?_)
    fun j e f hf => ?_).imp fun L hL => ?_
  · -- the velocity of `s ∘ γ j` is nonzero, since `p ∘ s ∘ γ j = γ j`
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) t :=
      (((hγ j).1 t (Ioo_subset_Icc_self ht)).contMDiffAt (hnhds t ht)).mdifferentiableAt (by simp)
    have h1 : p ∘ (fun t => s (γ j t)) = γ j := funext fun t => hps'.proj_section _
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓡∂ 2) (g := p)
      (f := fun t => s (γ j t)) t ((hps'.contMDiff_proj _).mdifferentiableAt (by simp))
      (((hps'.contMDiff_section _).mdifferentiableAt (by simp)).comp t hγt)
    rw [h1, h0, ContinuousLinearMap.comp_zero, ← mfderivWithin_of_mem_nhds (hnhds t ht)] at h2
    exact (hγ j).2.1 t (Ioo_subset_Icc_self ht) h2
  · refine hps'.isInteriorPoint_section ?_
    by_contra h
    exact ((hγ j).2.2.2.1 t (Ioo_subset_Icc_self ht)).not.2 (not_or.2 ⟨ht.1.ne', ht.2.ne⟩)
      (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 h)
  · have h1 := hs h
    obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (hγd hne) (hmem j t ht) (h1 ▸ hmem j' t' ht')
    exact ⟨rfl, (hγ j).2.2.1 ht ht' h1⟩
  · refine disjoint_left.1 (hKγ i j) (hcK' i t) ?_
    rw [h, hps'.proj_section]
    exact hmem j t' ht'
  · obtain ⟨x, hx⟩ := hξs i
    obtain ⟨j, hj⟩ : ∃ j, γ j 0 = x ∨ γ j 1 = x := by
      have h1 : x ∈ {x : F | ∃ i, s x = ξ i 0} := ⟨i, hx⟩
      rwa [hP] at h1
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨j, ?_⟩
    rcases hj with rfl | rfl
    · exact ⟨false, (hξ.2.2.1 _ _ 0 h0 0 h0 ((hτ j false).trans hx)).1⟩
    · refine ⟨true, (hξ.2.2.1 _ _ 0 h0 0 h0 ((hτ j true).trans ?_)).1⟩
      rw [← hx, show (endFlip true (0, 0)).1 = 1 from sub_zero 1]
  · rw [hτ] at hf
    have h1 : (endFlip e (0, 0)).1 ∈ Icc (0 : ℝ) 1 := by
      rcases hend e with h | h <;> rw [h] <;> norm_num
    have h2 := derivWithin_section_pos hps (hγ j).1 (hend e)
      (((hγ j).2.2.2.1 _ h1).2 (hend e)) ((hγ j).2.2.2.2 _ (hend e)) hf
    have h3 : ∀ u : ℝ, (endFlip e (u, 0)).1 =
        (endFlip e (0, 0)).1 + (1 - 2 * (endFlip e (0, 0)).1) * u := fun u => by
      cases e
      · show u = 0 + (1 - 2 * 0) * u
        ring
      · show 1 - u = 1 - 0 + (1 - 2 * (1 - 0)) * u
        ring
    exact h2.trans_eq (congrArg (fun φ : ℝ → ℝ => derivWithin φ (Icc 0 1) 0)
      (funext fun u => congrArg (fun r => f (s (γ j r))) (h3 u).symm))
  · have h1 : s '' ((⋃ i, K i) ∪ ⋃ j, γ j '' Icc 0 1) =
        {x | (∃ i t, c i t = x) ∨ ∃ j t, 0 ≤ t ∧ t ≤ 1 ∧ s (γ j t) = x} := by
      ext z
      simp only [mem_image, mem_union, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨i, hy⟩ | ⟨j, t, ht, rfl⟩, rfl⟩
        · rw [← hcK i] at hy
          obtain ⟨t, rfl⟩ := hy
          exact Or.inl ⟨i, t, hcs i t⟩
        · exact Or.inr ⟨j, t, ht.1, ht.2, rfl⟩
      · rintro (⟨i, t, rfl⟩ | ⟨j, t, h0, h1, rfl⟩)
        · exact ⟨p (c i t), Or.inl ⟨i, hcK' i t⟩, (hcs i t).symm⟩
        · exact ⟨γ j t, Or.inr ⟨j, t, ⟨h0, h1⟩, rfl⟩, rfl⟩
    rwa [h1]

end FurtherNotions.ArcFraming
