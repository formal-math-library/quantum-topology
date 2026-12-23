import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.LiftedSheets

/-!
# The sheets of a map that is lifted to a double cover

Let a map be one to one off finitely many sheets with handles.  The lifted map is one to one off
the sheets in the cover, two for each sheet, which the deck transformation exchanges.

## Main results

* `HandleCalculus.Gompf.RootCover.Lift.exists_forall_isHandleSheet`: the sheets in the cover.
-/

open Set Function Filter Topology
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf.RootCover.Lift

variable {M Z : ClosedFour} {c : RootCover M Z} {Y : Type} [TopologicalSpace Y]
  {F : C(M.carrier, Y)} {h : M.carrier ≃ₜ Y} (L : c.Lift fun x => h.symm (F x))
  (hF : ∀ x ∉ c.base, F x = h x)
include L hF

/-- Where a map is one to one, the lifted map is one to one. -/
theorem eventually_existsUnique {z : Z.carrier}
    (hz : z ∈ range c.incl → ∀ᶠ q in 𝓝 (h (c.proj z)), ∃! x, F x = q) :
    ∀ᶠ z' in 𝓝 z, ∃! y, L.map y = z' := by
  by_cases hzi : z ∈ range c.incl
  · filter_upwards [c.isOpenEmbedding_incl.isOpen_range.mem_nhds hzi,
      (h.continuous.comp c.proj.continuous).continuousAt.eventually (hz hzi)] with z' hz' hx
    obtain ⟨q, rfl⟩ := hz'
    rw [comp_apply, c.proj_incl] at hx
    obtain ⟨x, hx, hu⟩ := hx
    refine ⟨_, (L.map_eq_incl_iff hF).2 ⟨x, hx, rfl⟩, fun y hy => ?_⟩
    obtain ⟨x', hx', rfl⟩ := (L.map_eq_incl_iff hF).1 hy
    obtain rfl := hu x' hx'
    rfl
  · have h1 : IsClosed (c.liftSet L.support) := isClosed_image_cover c.continuousOn_value
      c.isOpenEmbedding_incl.continuous L.isCompact_support L.support_subset
    obtain ⟨K, -, hK1, hK, hK'⟩ := L.exists_homotopy
    filter_upwards [h1.isOpen_compl.mem_nhds fun h => hzi (image_subset_range _ _ h)] with z' hz'
    refine ⟨z', (hK1 z').symm.trans (hK 1 z' hz'), fun y hy => ?_⟩
    by_cases hy' : y ∈ c.liftSet L.support
    · exact absurd (hy ▸ hK1 y ▸ hK' 1 y hy') hz'
    · exact (hK 1 y hy').symm.trans ((hK1 y).trans hy)

variable {W : Set Y} {ι : Type*} {g : ι → ℕ} {φ : ι → CellModel 2 2 → Y}
  {e : ∀ s, Fin (g s) → HandleModel → M.carrier}

/-- **The sheets in the cover.**  If a map is one to one off some disjoint sheets with handles, the
lifted map is one to one off two sheets in the cover for each of them.  The deck transformation
exchanges the two, and the parities are the same. -/
theorem exists_forall_isHandleSheet [ConnectedSpace Z.carrier] [ConnectedSpace M.carrier]
    {z : Z.carrier} (hz : ¬TurnBounds univ z) {m : M.carrier} (hm : ¬TurnBounds univ m)
    (hs : ∀ s, IsHandleSheet F W (φ s) (e s))
    (hd : Pairwise fun s t => Disjoint (range (φ s)) (range (φ t)))
    (hφ : ∀ s p, h.symm (φ s p) ∈ c.base)
    (hW : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, F x = q') :
    ∃ (ψ : ι × Bool → CellModel 2 2 → Z.carrier)
      (e' : ∀ s : ι × Bool, Fin (g s.1) → HandleModel → Z.carrier),
      (∀ s, IsHandleSheet L.map (c.liftSet (h ⁻¹' W)) (ψ s) (e' s)) ∧
      (Pairwise fun s t => Disjoint (range (ψ s)) (range (ψ t))) ∧
      (∀ s p, ψ s p ∈ range c.incl ∧ c.proj (ψ s p) = h.symm (φ s.1 p)) ∧
      (∀ s b i, ∀ p ∈ wedge, ∀ᶠ q in 𝓝 ((p, 0) : HandleModel), ∀ A,
        ∀ hA : e' (s, b) i q ∈ c.liftSet A, (c.deck A ⟨_, hA⟩ : Z.carrier) = e' (s, !b) i q) ∧
      (∀ s i, tubeParity (firstTube (e' s i)) = tubeParity (firstTube (e s.1 i)) ∧
        tubeParity (secondTube (e' s i)) = tubeParity (secondTube (e s.1 i))) ∧
      ∀ z ∉ c.liftSet (h ⁻¹' W), (∃ s, z ∈ range (ψ s)) ∨ ∀ᶠ z' in 𝓝 z, ∃! y, L.map y = z' := by
  choose r hr using fun s => exists_isRoot (c := c)
    (h.symm.continuous.comp (hs s).isOpenEmbedding.continuous) (hφ s)
  have hr' : ∀ s : ι × Bool, c.IsRoot (h.symm ∘ φ s.1) (if s.2 then -r s.1 else r s.1) := by
    rintro ⟨s, b⟩
    cases b
    exacts [hr s, (hr s).neg]
  choose e' he' hf using fun s : ι × Bool => L.exists_isHandleSheet hF (hs s.1) (hr' s)
  refine ⟨fun s => (hr' s).tube, e', he', fun s t hst => ?_,
    fun s p => ⟨mem_range_self _, (hr' s).proj_tube p⟩, fun s b i p hp => ?_,
    fun s i => ⟨L.tubeParity_firstTube_eq hz hm (hs s.1) (he' s) (hf s) i,
      L.tubeParity_secondTube_eq hz hm (hs s.1) (he' s) (hf s) i⟩, fun z hzW => ?_⟩
  · by_cases h1 : s.1 = t.1
    · obtain ⟨s, b⟩ := s
      obtain ⟨t, b'⟩ := t
      obtain rfl : s = t := h1
      have h2 := (hr s).disjoint_range_neg (h.symm.injective.comp (hs s).isOpenEmbedding.injective)
      cases b <;> cases b'
      exacts [absurd rfl hst, h2, h2.symm, absurd rfl hst]
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      refine Set.disjoint_left.1 (hd h1) (mem_range_self p) ⟨q, h.symm.injective ?_⟩
      exact ((hr' t).proj_tube q).symm.trans ((congrArg c.proj hq).trans ((hr' s).proj_tube p))
  · obtain ⟨δ, -, h1⟩ := (hs s).exists_normal
    filter_upwards [h1 i p hp] with q ⟨x, hx⟩ A hA
    refine deck_eq (hf (s, b)) (hf (s, !b)) (fun p => ?_) hx hA
    cases b
    exacts [rfl, (neg_neg _).symm]
  · refine or_iff_not_imp_left.2 fun hzs => L.eventually_existsUnique hF fun hzi => ?_
    obtain ⟨q, rfl⟩ := hzi
    refine (hW _ fun h => hzW ?_).resolve_left ?_
    · rw [c.proj_incl] at h
      exact c.incl_mem_liftSet.2 h
    · rintro ⟨s, p, hp⟩
      have h1 : c.incl q ∈ c.liftSet (range (h.symm ∘ φ s)) := c.incl_mem_liftSet.2 ⟨p, by
        rw [comp_apply, hp, h.symm_apply_apply, c.proj_incl]⟩
      rw [← (hr s).range_union_range_neg] at h1
      exact h1.elim (fun h => hzs ⟨(s, false), h⟩) fun h => hzs ⟨(s, true), h⟩

end HandleCalculus.Gompf.RootCover.Lift
