/-
Homotopic circles off a set that meets all pieces of the surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Isotopy
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.IsotopyHomotopic

/-!
# Isotopies off a set of basepoints

Let disjoint circles cut a Riemann surface into pieces each of which meets a closed set.  Then no
circle is null-homotopic off this set, so circles that are homotopic to them off the set are
isotopic to them there.

## Main results

* `FurtherProofs.TautFoliation.isSmoothCircleIsotopy_off`: the isotopy.
-/

open Set Function Topology TopologicalSpace FloerAnalysis
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.TautFoliation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {A : Set S} {b b' : Fin n → Circle → S}

/-- A circle of a family whose pieces all meet a closed set is not null-homotopic off this set. -/
theorem not_loopHomotopic_off {U : Opens S} {c : Fin n → Circle → U}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hU : ∀ p ∉ ⋃ i, range fun u => (c i u : S),
      ∃ a ∉ U, a ∈ connectedComponentIn (⋃ i, range fun u => (c i u : S))ᶜ p) (i : Fin n) (x : U) :
    ¬ Surface.LoopHomotopic (MOV.unitLoop (c i)) fun _ => x := by
  intro h
  obtain ⟨Δ, hΔ, hK, hdis, hcl⟩ := MOV.exists_disc_of_loopHomotopic_const (hc i) h
  have hne : Δ.Nonempty := closure_nonempty_iff.1 ((range_nonempty (c i)).mono hcl)
  obtain ⟨p, hp, hpc⟩ := (dense_compl_iUnion_range
    (Diag.isCurveFamily_of_isSmoothEmbedding hc hd)).inter_open_nonempty Δ hΔ hne
  set K : Set S := ⋃ i, range fun u => (c i u : S)
  have hpK : (p : S) ∉ K := fun h => hpc (by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨j, u, Subtype.ext hu⟩)
  obtain ⟨a, ha, hap⟩ := hU p hpK
  have hoff : connectedComponentIn Kᶜ (p : S) ⊆ Subtype.val '' Δ := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (U.isOpen.isOpenMap_subtype_val Δ hΔ) (hK.image continuous_subtype_val).isClosed.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (image_mono subset_union_left hy)) (fun y hy => ?_)
      ⟨p, mem_connectedComponentIn hpK, p, hp, rfl⟩
    by_cases hyK : y ∈ Subtype.val '' (Δ ∪ range (c i))
    · refine .inl ?_
      rw [image_union] at hyK
      refine hyK.resolve_right fun hyr => connectedComponentIn_subset _ _ hy ?_
      obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hyr
      exact mem_iUnion.2 ⟨i, u, rfl⟩
    · exact .inr hyK
  obtain ⟨y, -, rfl⟩ := hoff hap
  exact ha y.2

/-- **Circles that are homotopic off a closed set are isotopic off it**, if each component of the
surface without the circles meets the set. -/
theorem isSmoothCircleIsotopy_off (hA : IsClosed A)
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hd' : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)))
    (hcomp : ∀ p ∉ ⋃ i, range (b i), ∃ a ∈ A, a ∈ connectedComponentIn (⋃ i, range (b i))ᶜ p)
    (hhom : ∀ i, ∃ F : I × Circle → S, Continuous F ∧ (∀ p, F p ∉ A) ∧
      (Injective fun u => F (0, u)) ∧ (Injective fun u => F (1, u)) ∧
      (range fun u => F (0, u)) = range (b i) ∧ (range fun u => F (1, u)) = range (b' i)) :
    IsSmoothCircleIsotopy A b b' := by
  set U : Opens S := ⟨Aᶜ, hA.isOpen_compl⟩
  choose F hF hFA hi0 hi1 hr0 hr1 using hhom
  have hbU (i : Fin n) (u : Circle) : b i u ∈ U := by
    obtain ⟨v, hv⟩ := (hr0 i).symm.subset (mem_range_self u)
    exact hv ▸ hFA i (0, v)
  have hbU' (i : Fin n) (u : Circle) : b' i u ∈ U := by
    obtain ⟨v, hv⟩ := (hr1 i).symm.subset (mem_range_self u)
    exact hv ▸ hFA i (1, v)
  set c : Fin n → Circle → U := fun i u => ⟨b i u, hbU i u⟩
  set c' : Fin n → Circle → U := fun i u => ⟨b' i u, hbU' i u⟩
  have hc (i : Fin n) := FloerTheory.AbsoluteGrading.isSmoothEmbedding_codRestrict (hb i) (hbU i)
  have hc' (i : Fin n) := FloerTheory.AbsoluteGrading.isSmoothEmbedding_codRestrict (hb' i) (hbU' i)
  have hdis {f g : Circle → U} (h : Disjoint (range (Subtype.val ∘ f)) (range (Subtype.val ∘ g))) :
      Disjoint (range f) (range g) := by
    rw [range_comp, range_comp] at h
    exact h.of_image
  have hran {f g : Circle → U} (h : range (Subtype.val ∘ f) = range (Subtype.val ∘ g)) :
      range f = range g := by
    rw [range_comp, range_comp] at h
    exact Subtype.val_injective.image_injective h
  obtain ⟨G, hG, h0, h1, ht⟩ := MOV.isSmoothCircleIsotopy_of_homotopy hc
    (fun i j hij => hdis (hd hij)) hc' (fun i j hij => hdis (hd' hij))
    (not_loopHomotopic_off hc (fun i j hij => hdis (hd hij)) fun p hp => by
      obtain ⟨a, ha, hap⟩ := hcomp p hp
      exact ⟨a, fun h => h ha, hap⟩)
    fun i => ⟨fun p => ⟨F i p, hFA i p⟩, (hF i).subtype_mk _,
      fun u v h => hi0 i (congrArg Subtype.val h), fun u v h => hi1 i (congrArg Subtype.val h),
      hran (hr0 i), hran (hr1 i)⟩
  have hr (f : Fin n → Circle → U) : (range fun i => range fun u => (f i u : S)) =
      image Subtype.val '' range (range ∘ f) := by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp Subtype.val (f i))
  refine ⟨fun i => Subtype.val ∘ G i, fun i => contMDiff_subtype_val.comp (hG i),
    (hr fun i u => G i (0, u)).trans ((congrArg _ h0).trans (hr c).symm),
    (hr fun i u => G i (1, u)).trans ((congrArg _ h1).trans (hr c').symm), fun t hmem =>
      ⟨fun i => ⟨FloerTheory.AbsoluteGrading.isSmoothEmbedding_coe_comp ((ht t hmem).1 i).1,
        disjoint_left.2 ?_⟩, fun i j hij => ?_⟩⟩
  · rintro _ ⟨u, rfl⟩ hu
    exact (G i (t, u)).2 hu
  · change Disjoint (range (Subtype.val ∘ fun u => G i (t, u)))
      (range (Subtype.val ∘ fun u => G j (t, u)))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective Subtype.val_injective ((ht t hmem).2 hij)

end FurtherProofs.TautFoliation
