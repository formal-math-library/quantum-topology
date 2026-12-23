/-
A 3-manifold cut along a two-sided surface.
-/
import Canon.Lemmas.FurtherTheory.CutAlongSurface.Unique
import Canon.Lemmas.Manifold3.CutAlongUnique
import Canon.Lemmas.SkeinStructure.StateSurface.CollarCut

/-!
# Cutting along a two-sided surface

Over a two-sided surface a cut manifold has two disjoint copies of the surface, which the map to the
3-manifold folds together.  So cutting along a two-sided surface is the same as removing an open
product neighbourhood of it.

## Main results

* `FurtherTheory.isCutAlongSurface_of_copies`: a map that folds two copies together is a cutting.
* `FurtherTheory.exists_isCutAlongSurface`: what is left on removing an open product neighbourhood
  of a surface is the manifold cut along the surface.
-/

open Set Filter Topology TopManifold Manifold3

namespace FurtherTheory

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {S : Set M} {π : X → M}

/-- A gluing map that folds two disjoint copies of `S` in the boundary onto `S`, and is one-to-one
elsewhere, cuts along `S`. -/
theorem isCutAlongSurface_of_copies [CompactSpace X] (hX : IsTopologicalManifold 3 X)
    (hc : Continuous π) (hs : Function.Surjective π) (hinj : InjOn π (π ⁻¹' S)ᶜ) {P Q : Set X}
    (hP : IsClosed P) (hQ : IsClosed Q) (hd : Disjoint P Q) (h : π ⁻¹' S = P ∪ Q)
    (hPS : BijOn π P S) (hQS : BijOn π Q S) (hb : P ∪ Q ⊆ boundary 3 X) :
    IsCutAlongSurface S π := by
  have key : ∀ {P Q : Set X}, π ⁻¹' S = P ∪ Q → InjOn π P → InjOn π Qᶜ := by
    intro P Q h hPi a ha b hb hab
    by_cases haS : π a ∈ S
    · exact hPi ((h.subset haS).resolve_right ha)
        ((h.subset (show π b ∈ S from hab ▸ haS)).resolve_right hb) hab
    · exact hinj haS (show π b ∉ S from hab ▸ haS) hab
  refine ⟨inferInstance, hX, hc, hs, hinj, h ▸ hb, fun y hy => ?_, fun x => ?_⟩
  · obtain ⟨a, ha, hay⟩ := hPS.surjOn hy
    obtain ⟨b, hb, hby⟩ := hQS.surjOn hy
    refine ncard_eq_two.2 ⟨a, b, fun hab => hd.notMem_of_mem_left ha (hab ▸ hb), ?_⟩
    ext x
    constructor
    · rintro (rfl : π x = y)
      exact (h.subset hy).imp (fun hx => hPS.injOn hx ha hay.symm)
        fun hx => hQS.injOn hx hb hby.symm
    · rintro (rfl | rfl)
      exacts [hay, hby]
  · by_cases hx : x ∈ Q
    · exact ⟨Pᶜ, hP.isOpen_compl.mem_nhds (hd.notMem_of_mem_right hx),
        key (h.trans (union_comm _ _)) hQS.injOn⟩
    · exact ⟨Qᶜ, hQ.isOpen_compl.mem_nhds hx, key h hPS.injOn⟩

/-- **Cutting along a two-sided surface is removing an open product neighbourhood of it**: what is
left has a map to the 3-manifold which cuts along the surface. -/
theorem exists_isCutAlongSurface [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    (hS : IsTopologicalManifold 2 S) {A : Set M} (h : IsCutAlong S A) :
    ∃ π : A → M, IsCutAlongSurface S π := by
  obtain ⟨c, hc, h0, hcl, rfl⟩ := h
  have := hM.t2Space
  have hSc : CompactSpace S := by
    have h1 : IsCompact {p : S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} :=
      hc.isEmbedding.isCompact_iff.2 hcl.isCompact
    refine isCompact_univ_iff.1 ((h1.image continuous_fst).of_isClosed_subset isClosed_univ ?_)
    exact fun s _ => ⟨(s, 0), by norm_num, rfl⟩
  have hband : {p : S × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1} = univ ×ˢ Ioo (-1 : ℝ) 1 := by ext; simp
  have hAc : CompactSpace ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := isCompact_iff_compactSpace.1
    (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl.isCompact
  have hval : ∀ (s : S) {σ : ℝ}, |σ| = 1 → collapseBand c (c (s, σ)) = s := fun s σ hσ => by
    rw [collapseBand_apply hc, collapseLine_of_abs_le_one hσ.le, h0]
  have hmem : ∀ (s : S) {σ : ℝ}, |σ| = 1 → c (s, σ) ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
    rintro s σ hσ ⟨p, hp, hps⟩
    rw [hc.injective hps] at hp
    exact (abs_lt.2 hp).ne hσ
  let P : ℝ → Set ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := fun σ => {a | ∃ s, c (s, σ) = a}
  have hPcl : ∀ σ, IsClosed (P σ) := fun σ => by
    have : IsCompact (range fun s : S => c (s, σ)) :=
      isCompact_range (hc.continuous.comp (by fun_prop))
    exact this.isClosed.preimage continuous_subtype_val
  have hPS : ∀ {σ : ℝ}, |σ| = 1 → BijOn (fun a : ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ =>
      collapseBand c a) (P σ) S := fun {σ} hσ => by
    refine ⟨?_, ?_, fun s hs => ⟨⟨c (⟨s, hs⟩, σ), hmem _ hσ⟩, ⟨_, rfl⟩, hval _ hσ⟩⟩
    · rintro a ⟨s, hs⟩
      show collapseBand c a ∈ S
      rw [← hs, hval s hσ]
      exact s.2
    · rintro a ⟨s, hs⟩ b ⟨t, ht⟩ hab
      have hab' : collapseBand c a = collapseBand c b := hab
      rw [← hs, ← ht, hval s hσ, hval t hσ] at hab'
      exact Subtype.ext (hs.symm.trans ((congrArg (fun s => c (s, σ)) (Subtype.ext hab')).trans ht))
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by norm_num
  refine ⟨fun a => collapseBand c a, isCutAlongSurface_of_copies ?_
    ((continuous_collapseBand hc).comp continuous_subtype_val) (fun m => ?_)
    (fun a ha b _ hab => Subtype.ext (collapseBand_inj hc h0 ha hab)) (hPcl 1) (hPcl (-1)) ?_ ?_
    (hPS h1) (hPS h1') ?_⟩
  · have := SkeinStructure.CollarCut.isTopologicalManifold_compl_band hM hS hc
    rwa [← hband] at this
  · by_cases hm : m ∈ S
    · exact ⟨⟨c (⟨m, hm⟩, 1), hmem _ h1⟩, hval _ h1⟩
    · obtain ⟨y, hy, hym⟩ := exists_collapseBand_eq hc h0 hm
      exact ⟨⟨y, hy⟩, hym⟩
  · refine disjoint_left.2 fun a ⟨s, hs⟩ ⟨t, ht⟩ => ?_
    have := congrArg Prod.snd (hc.injective (hs.trans ht.symm))
    norm_num at this
  · ext a
    refine (collapseBand_mem_iff hc h0).trans ⟨fun ⟨⟨s, σ⟩, hσ, hsa⟩ => ?_, ?_⟩
    · have := one_le_abs_of_mem (hsa ▸ a.2)
      rcases eq_or_eq_neg_of_abs_eq (le_antisymm hσ this) with h | h
      · exact Or.inl ⟨s, (congrArg (fun τ => c (s, τ)) h.symm).trans hsa⟩
      · exact Or.inr ⟨s, (congrArg (fun τ => c (s, τ)) h.symm).trans hsa⟩
    · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
      exacts [⟨_, h1.le, hs⟩, ⟨_, h1'.le, hs⟩]
  · have := SkeinStructure.CollarCut.mem_boundary_compl_band_iff hM hS hc
    rw [← hband] at this
    rintro a (⟨s, hs⟩ | ⟨s, hs⟩)
    exacts [(this a).2 (Or.inr ⟨(s, 1), by simp, hs⟩), (this a).2 (Or.inr ⟨(s, -1), by simp, hs⟩)]

end FurtherTheory
