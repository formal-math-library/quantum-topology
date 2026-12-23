import Canon.Lemmas.FurtherTheory.OrientedRegluing.Thickening

/-!
# Smooth surgery along any surface is an oriented regluing

Surgery along a compact two-sided surface reglues two pieces of the manifold also when the surface
has boundary or does not separate: one of the pieces is a thickening of the surface.

## Main results

* `FurtherTheory.isOrientedRegluing_of_isCutSurgery_of_support`: surgery is a regluing of the two
  pieces along any closed surface that contains the support of the diffeomorphism.
* `FurtherTheory.exists_isOrientedRegluing_of_isCutSurgery`: there are always such pieces.
-/

open Set Filter Topology Function TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **Surgery as a regluing of two pieces.**  Let `N` result from surgery on the compact manifold
`M` along any two-sided surface by the diffeomorphism `f`, with the orientation of `M` off the
support of `f`.  If `M` is split into two pieces by a closed surface which contains the copy `K₀` of
the support, with the lower side of `K₀` in the first piece and the upper one in the second, then
`N` is reglued from the pieces by the map which is `f` on `K₀` and the identity elsewhere. -/
theorem isOrientedRegluing_of_isCutSurgery_of_support {E V H : Type*} [TopologicalSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
    [ChartedSpace H E] [IsManifold J ∞ E] [CompactSpace M] [T2Space M] [T2Space N]
    {c : E × ℝ → M} {f : Diffeomorph J J E E ∞} {ι : M → N} {φ : E × ℝ → N}
    (hs : Manifold.IsCutSurgery (𝓡 3) J c f ι φ)
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
    (hH : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hneg : ∀ x ∈ Manifold.movedSupport f, ∀ᶠ p in 𝓝 (x, (0 : ℝ)), c p ∈ H₁ ↔ p.2 ≤ 0)
    (hpos : ∀ x ∈ Manifold.movedSupport f, ∀ᶠ p in 𝓝 (x, (0 : ℝ)), c p ∈ H₂ ↔ 0 ≤ p.2)
    (ho : ∀ y ∉ c '' (Manifold.movedSupport f ×ˢ {0}), oM.PreservesAt oN ι y)
    {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
    (hψ : ∀ (y : ↥(H₁ ∩ H₂)), ∀ x ∈ Manifold.movedSupport f, (y : M) = c (x, 0) →
      (ψ y : M) = c (f x, 0))
    (hψ' : ∀ (y : ↥(H₁ ∩ H₂)), (y : M) ∉ c '' (Manifold.movedSupport f ×ˢ {0}) → ψ y = y) :
    Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oN := by
  classical
  have hKi := hs.support_subset_interior
  have hKc := hs.isClosed_image_support
  obtain ⟨hc, -, hι, hιi, hφ, hφi, hlow, hfix, hhigh, hcompl⟩ := hs
  set K := Manifold.movedSupport f with hKdef
  set K₀ := c '' (K ×ˢ {(0 : ℝ)}) with hK
  set D : Set (E × ℝ) := J.interior E ×ˢ Ioo (-1 : ℝ) 1 with hD
  have hint : IsOpen (J.interior E) := J.isOpen_interior (n := ∞) (by simp)
  have hDo : IsOpen D := hint.prod isOpen_Ioo
  have hci : InjOn c D := hc.injOn.mono (prod_mono (subset_univ _) Ioo_subset_Icc_self)
  have hnhds : ∀ p ∈ D, map c (𝓝 p) = 𝓝 (c p) := fun p hp => by
    obtain ⟨Φ, hΦ, he⟩ := hc.2.2.2 ⟨p, hp⟩
    rw [Filter.map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)), he hΦ]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
  have hmem0 : ∀ x ∈ K, (x, (0 : ℝ)) ∈ D := fun x hx => ⟨hKi hx, by norm_num⟩
  have hmemK : ∀ x ∈ K, c (x, 0) ∈ K₀ := fun x hx => ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  have honK : ∀ {p}, p ∈ D → c p ∈ K₀ → p.1 ∈ K ∧ p.2 = 0 := by
    rintro p hp ⟨⟨z, u⟩, ⟨hz, rfl : u = 0⟩, e⟩
    obtain rfl := hci (hmem0 z hz) hp e
    exact ⟨hz, rfl⟩
  -- the diffeomorphism on its support
  have hfK : ∀ x ∈ K, f x ∈ K := fun x hx => map_mem_closure f.continuous hx fun y hy h =>
    hy (f.injective h)
  have hfix' : ∀ x ∉ K, f x = x := fun x hx => Manifold.apply_eq_of_notMem_movedSupport hx
  have hfs : ∀ x ∉ K, f.symm x = x := fun x hx =>
    (congrArg f.symm (hfix' x hx)).symm.trans (f.symm_apply_apply x)
  have hfsK : ∀ x ∈ K, f.symm x ∈ K := fun x hx => by
    by_contra h
    exact h (mem_of_eq_of_mem ((hfix' _ h).symm.trans (f.apply_symm_apply x)) hx)
  -- the two maps
  have hcK : Injective fun x : K => c (x, 0) := fun x y h =>
    Subtype.ext (congrArg Prod.fst (hci (hmem0 x x.2) (hmem0 y y.2) h))
  let j (g : E → E) : M → N := extend (fun x : K => c (x, 0)) (fun x => φ (g x, 0)) ι
  have hjK : ∀ g, ∀ x ∈ K, j g (c (x, 0)) = φ (g x, 0) := fun g x hx =>
    hcK.extend_apply _ _ (⟨x, hx⟩ : K)
  have hjι : ∀ g y, y ∉ K₀ → j g y = ι y := fun g y hy =>
    extend_apply' _ _ _ fun ⟨x, hx⟩ => hy (hx ▸ hmemK x x.2)
  have hφι : ∀ x ∈ K, ∀ y, y ∉ K₀ → φ (x, 0) ≠ ι y := fun x hx y hy h =>
    hcompl.disjoint.le_bot ⟨⟨y, hy, rfl⟩, ⟨(x, 0), ⟨hx, rfl⟩, h⟩⟩
  have hoff : ∀ g, ∀ y ∉ K₀, j g =ᶠ[𝓝 y] ι := fun g y hy =>
    eventually_of_mem (hKc.isOpen_compl.mem_nhds hy) fun z hz => hjι g z hz
  have hιd : ∀ y ∉ K₀, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι y := fun y hy => hι ⟨y, hy⟩
  -- the continuity of each map on its piece
  have hcont : ∀ (g : E → E) (A : Set M), (∀ x ∈ K, c (x, 0) ∈ A → ∃ k : E × ℝ → N,
      ContinuousAt k (x, 0) ∧ ∀ᶠ p in 𝓝 (x, (0 : ℝ)), c p ∈ A → j g (c p) = k p) →
      ContinuousOn (j g) A := by
    intro g A hA y hy
    by_cases hyK : y ∈ K₀
    · obtain ⟨⟨x, u⟩, ⟨hx, rfl : u = 0⟩, rfl⟩ := hyK
      obtain ⟨k, hk, hjk⟩ := hA x hx hy
      show Tendsto (j g) (𝓝 (c (x, 0)) ⊓ 𝓟 A) (𝓝 (j g (c (x, 0))))
      rw [← hnhds _ (hmem0 x hx), ← Filter.push_pull, hjk.self_of_nhds hy, comap_principal,
        tendsto_map'_iff]
      refine Tendsto.congr' ?_ (hk.tendsto.mono_left inf_le_left)
      filter_upwards [mem_inf_of_left hjk, mem_inf_of_right (mem_principal_self _)] with q hq hqA
      exact (hq hqA).symm
    · exact ((hιd y hyK).contMDiffAt.continuousAt.congr (hoff g y hyK).symm).continuousWithinAt
  have hφc : ∀ x ∈ K, ContinuousAt φ (x, 0) := fun x hx =>
    (hφ ⟨_, hmem0 x hx⟩).contMDiffAt.continuousAt
  have hc₁ : ContinuousOn (j id) H₁ := hcont id H₁ fun x hx _ => by
    refine ⟨φ, hφc x hx, ?_⟩
    filter_upwards [hneg x hx, hDo.mem_nhds (hmem0 x hx)] with p hp hpD hpA
    obtain ⟨z, t⟩ := p
    by_cases hzK : c (z, t) ∈ K₀
    · obtain ⟨hz, rfl : t = 0⟩ := honK hpD hzK
      exact hjK id z hz
    · rw [hjι _ _ hzK]
      rcases (hp.1 hpA).lt_or_eq with ht | rfl
      · exact (hlow z hpD.1 t ⟨hpD.2.1, ht⟩).symm
      · exact (hfix z hpD.1 fun hz => hzK (hmemK z hz)).symm
  have hfi : ∀ x ∈ J.interior E, f.symm x ∈ J.interior E := fun x hx =>
    (f.symm.preimage_interior (by simp)).symm.subset hx
  have hc₂ : ContinuousOn (j f.symm) H₂ := hcont f.symm H₂ fun x hx _ => by
    refine ⟨fun p => φ (f.symm p.1, p.2), ?_, ?_⟩
    · exact (hφc _ (hfsK x hx)).comp (f := fun p : E × ℝ => (f.symm p.1, p.2))
        (x := (x, (0 : ℝ))) ((f.symm.continuous.comp continuous_fst).prodMk
          continuous_snd).continuousAt
    filter_upwards [hpos x hx, hDo.mem_nhds (hmem0 x hx)] with p hp hpD hpA
    obtain ⟨z, t⟩ := p
    by_cases hzK : c (z, t) ∈ K₀
    · obtain ⟨hz, rfl : t = 0⟩ := honK hpD hzK
      exact hjK _ z hz
    · rw [hjι _ _ hzK]
      rcases (hp.1 hpA).lt_or_eq with ht | rfl
      · have h := hhigh (f.symm z) (hfi z hpD.1) t ⟨ht, hpD.2.2⟩
        rw [f.apply_symm_apply] at h
        exact h.symm
      · have hz : z ∉ K := fun hz => hzK (hmemK z hz)
        simp only [hfs z hz]
        exact (hfix z hpD.1 hz).symm
  have hinj : ∀ g : E → E, Injective g → MapsTo g K K → Injective (j g) := by
    intro g hg hgK a b h
    by_cases ha : a ∈ K₀ <;> by_cases hb : b ∈ K₀
    · obtain ⟨⟨x, u⟩, ⟨hx, rfl : u = 0⟩, rfl⟩ := ha
      obtain ⟨⟨y, v⟩, ⟨hy, rfl : v = 0⟩, rfl⟩ := hb
      rw [hjK g x hx, hjK g y hy] at h
      exact congrArg (fun z => c (z, 0))
        (hg (congrArg Prod.fst (hφi (hmem0 _ (hgK hx)) (hmem0 _ (hgK hy)) h)))
    · obtain ⟨⟨x, u⟩, ⟨hx, rfl : u = 0⟩, rfl⟩ := ha
      rw [hjK g x hx, hjι _ _ hb] at h
      exact absurd h (hφι _ (hgK hx) _ hb)
    · obtain ⟨⟨y, v⟩, ⟨hy, rfl : v = 0⟩, rfl⟩ := hb
      rw [hjK g y hy, hjι _ _ ha] at h
      exact absurd h.symm (hφι _ (hgK hy) _ ha)
    · rw [hjι _ _ ha, hjι _ _ hb] at h
      exact hιi ha hb h
  have hi₁ : Injective (j id) := hinj id injective_id fun x hx => hx
  have hi₂ : Injective (j f.symm) := hinj _ f.symm.injective fun x hx => hfsK x hx
  have hclosed : ∀ (g : E → E) (A : Set M), Injective (j g) → IsClosed A → ContinuousOn (j g) A →
      IsClosedEmbedding (A.domRestrict (j g)) := fun g A hg hA hgc => by
    have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
    exact (continuousOn_iff_continuous_domRestrict.1 hgc).isClosedEmbedding
      (hg.comp Subtype.val_injective)
  -- the support lies in the surface, so off the interiors
  have hKH : ∀ x ∈ K, c (x, 0) ∈ H₁ ∩ H₂ := fun x hx =>
    ⟨(hneg x hx).self_of_nhds.2 le_rfl, (hpos x hx).self_of_nhds.2 le_rfl⟩
  have hin : ∀ (A : Set M) (s : ℝ), s ≠ 0 →
      (∀ x ∈ K, ∀ᶠ p in 𝓝 (x, (0 : ℝ)), c p ∈ A → s * p.2 ≤ 0) →
      ∀ y ∈ interior A, y ∉ K₀ := by
    rintro A s hs hA y hy ⟨⟨x, u⟩, ⟨hx, rfl : u = 0⟩, rfl⟩
    have h : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), c p ∈ A :=
      (hnhds _ (hmem0 x hx)).le (mem_interior_iff_mem_nhds.1 hy)
    have hl : Tendsto (fun t : ℝ => (x, s * t)) (𝓝[>] 0) (𝓝 (x, 0)) := by
      have : Continuous fun t : ℝ => (x, s * t) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht, ht'⟩, ht0 : 0 < t⟩ := ((hl.eventually (h.and (hA x hx))).and
      self_mem_nhdsWithin).exists
    have := ht' ht
    nlinarith [sq_pos_of_ne_zero hs, mul_pos (sq_pos_of_ne_zero hs) ht0]
  have hin₁ : ∀ y ∈ interior H₁, y ∉ K₀ := hin H₁ 1 one_ne_zero fun x hx =>
    (hneg x hx).mono fun p hp h => by simpa using hp.1 h
  have hin₂ : ∀ y ∈ interior H₂, y ∉ K₀ := hin H₂ (-1) (by norm_num) fun x hx =>
    (hpos x hx).mono fun p hp h => by simpa using hp.1 h
  have hglue : ∀ y : ↥(H₁ ∩ H₂), j id y = j f.symm (ψ y) := fun y => by
    by_cases hy : (y : M) ∈ K₀
    · obtain ⟨⟨x, u⟩, ⟨hx, rfl : u = 0⟩, e⟩ := hy
      rw [hψ y x hx e.symm, ← e, hjK _ x hx, hjK _ _ (hfK x hx), f.symm_apply_apply, id]
    · rw [hψ' y hy, hjι _ _ hy, hjι _ _ hy]
  have hψh : IsHomeomorph ψ := by
    have hS : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 hH.2.2.2.1
    have hψc : Continuous ψ := by
      have h₂ := (hclosed f.symm _ hi₂ (hH.1.inter hH.2.1) (hc₂.mono inter_subset_right))
      refine h₂.continuous_iff.2 ?_
      refine (continuousOn_iff_continuous_domRestrict.1 (hc₁.mono inter_subset_left)).congr
        fun y => hglue y
    refine isHomeomorph_iff_continuous_bijective.2 ⟨hψc, fun y z h => ?_, fun y => ?_⟩
    · exact Subtype.ext (hi₁ ((hglue y).trans
        ((congrArg (fun w => j f.symm w) (congrArg Subtype.val h)).trans (hglue z).symm)))
    · by_cases hy : (y : M) ∈ K₀
      · obtain ⟨⟨x, u⟩, ⟨hx, rfl : u = 0⟩, e⟩ := hy
        refine ⟨⟨c (f.symm x, 0), hKH _ (hfsK x hx)⟩, Subtype.ext ?_⟩
        rw [hψ _ _ (hfsK x hx) rfl, f.apply_symm_apply, e]
      · exact ⟨y, hψ' y hy⟩
  have hsm : ∀ g, ∀ y ∉ K₀, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (j g) y ∧ oM.PreservesAt oN (j g) y :=
    fun g y hy => ⟨(hιd y hy).contMDiffAt.congr_of_eventuallyEq (hoff g y hy),
      (ho y hy).congr_of_eventuallyEq (hoff g y hy).symm⟩
  refine ⟨hH, hψh, j id, j f.symm, hclosed _ _ hi₁ hH.1 hc₁, hclosed _ _ hi₂ hH.2.1 hc₂,
    eq_univ_of_forall fun y => ?_, ?_, hglue, fun x hx => hsm _ x (hin₂ x hx),
    fun x hx => hsm _ x (hin₁ x hx)⟩
  · rcases (hcompl.sup_eq_top.symm.subset (mem_univ y) :
      y ∈ ι '' K₀ᶜ ∪ φ '' (K ×ˢ {(0 : ℝ)})) with
      ⟨z, hz, rfl⟩ | ⟨⟨x, u⟩, ⟨hx, rfl : u = 0⟩, rfl⟩
    · exact (hH.2.2.1.symm.subset (mem_univ z)).imp (fun h => ⟨z, h, hjι _ z hz⟩)
        fun h => ⟨z, h, hjι _ z hz⟩
    · exact Or.inl ⟨c (x, 0), (hKH x hx).1, hjK id x hx⟩
  · refine Subset.antisymm ?_ ?_
    · rintro y ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
      refine mem_image_of_mem _ ⟨ha, ?_⟩
      by_cases haK : a ∈ K₀
      · obtain ⟨⟨x, u⟩, ⟨hx, rfl : u = 0⟩, rfl⟩ := haK
        exact (hKH x hx).2
      rw [hjι id a haK] at hab
      by_cases hbK : b ∈ K₀
      · obtain ⟨⟨x, u⟩, ⟨hx, rfl : u = 0⟩, rfl⟩ := hbK
        rw [hjK _ x hx] at hab
        exact absurd hab (hφι _ (hfsK x hx) _ haK)
      · rw [hjι _ b hbK] at hab
        exact hιi hbK haK hab ▸ hb
    · rintro y ⟨a, ha, rfl⟩
      exact ⟨mem_image_of_mem _ ha.1, _, (ψ ⟨a, ha⟩).2.2, (hglue ⟨a, ha⟩).symm⟩

/-- **Surgery along any surface is a regluing of two pieces.**  Let `N` result from surgery on the
compact manifold `M` along a compact two-sided surface `E`, which may have boundary and need not
separate `M`, by the diffeomorphism `f`, with the orientation of `M` off the support of `f`.  Then
`N` is reglued from two pieces of `M`, the second a thickening of a part of `E` on the upper side of
its bicollar, by the map which is `f` on the support and the identity elsewhere. -/
theorem exists_isOrientedRegluing_of_isCutSurgery {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [ChartedSpace (EuclideanHalfSpace 2) E] [IsManifold (𝓡∂ 2) ∞ E] [CompactSpace M] [T2Space M]
    [T2Space N] {c : E × ℝ → M} {f : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) E E ∞} {ι : M → N}
    {φ : E × ℝ → N} (hs : Manifold.IsCutSurgery (𝓡 3) (𝓡∂ 2) c f ι φ)
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    (ho : ∀ y ∉ c '' (Manifold.movedSupport f ×ˢ {0}), oM.PreservesAt oN ι y) :
    ∃ (H₁ H₂ : Set M) (ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)), H₂ ⊆ c '' ((univ : Set E) ×ˢ Icc 0 1) ∧
      (∀ x ∈ Manifold.movedSupport f, ∃ h : c (x, 0) ∈ H₁ ∩ H₂, (ψ ⟨_, h⟩ : M) = c (f x, 0)) ∧
      (∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ c '' (Manifold.movedSupport f ×ˢ {0}) → ψ y = y) ∧
      Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oN := by
  have hKi := hs.support_subset_interior
  have hcont : Continuous fun x : E => c (x, 0) := by
    have h := hs.1.2.2.1.continuous
    exact h.comp (f := fun x : E => (⟨(x, 0), trivial, by norm_num⟩ :
      ↥((univ : Set E) ×ˢ Icc (-1 : ℝ) 1))) (by fun_prop)
  have hT : T2Space E := T2Space.of_injective_continuous (f := fun x : E => c (x, 0))
    (fun x y h => congrArg Prod.fst (hs.1.injOn ⟨trivial, by norm_num⟩ ⟨trivial, by norm_num⟩ h))
    hcont
  have hb : boundary 2 E = (𝓡∂ 2).boundary E := boundary_eq_modelBoundary
  obtain ⟨v, m, hv, hm, hvK, hvb, hm1, hvm, hmm⟩ := exists_gauge
    (isTopologicalManifold_of_compactSpace (n := 2) (X := E)
      fun x => ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩)
    (Manifold.isClosed_movedSupport f) (hb ▸ disjoint_left.2 fun x hx hx' =>
      ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx' (hKi hx))
  have hD : ∀ {p : E × ℝ}, v p.1 < 1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      p ∈ (𝓡∂ 2).interior E ×ˢ Ioo (-1 : ℝ) 1 := fun {p} hp ht => by
    refine ⟨?_, ht⟩
    by_contra h
    exact hvb _ hp (hb.symm.subset (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint p.1).2 h))
  have hnhds : ∀ p : E × ℝ, v p.1 < 1 → p.2 ∈ Ioo (-1 : ℝ) 1 → map c (𝓝 p) = 𝓝 (c p) :=
      fun p hp ht => by
    obtain ⟨Φ, hΦ, he⟩ := hs.1.2.2.2 ⟨p, hD hp ht⟩
    rw [Filter.map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)), he hΦ]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
  have hci : InjOn c {p | v p.1 < 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1} :=
    fun p hp q hq h => hs.1.injOn ⟨trivial, hp.2.1.le, hp.2.2.le⟩ ⟨trivial, hq.2.1.le, hq.2.2.le⟩ h
  have hsplit := isTwoSidedSplitting_thickening hv hm hm1 hvm hmm hnhds hci
  set H₁ := (c '' {p | 2 * v p.1 < 1 ∧ p.2 ∈ Ioo (0 : ℝ) (1 / 2)})ᶜ with hH₁
  set H₂ := c '' {p | 2 * v p.1 ≤ 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 / 2)} with hH₂
  have hin : ∀ {p : E × ℝ}, 2 * v p.1 < 1 → p.2 ∈ Ioo (-1 : ℝ) (1 / 2) →
      (c p ∈ H₁ ↔ p.2 ≤ 0) ∧ (c p ∈ H₂ ↔ 0 ≤ p.2) := fun {p} hp ht => by
    have hpD : p ∈ {p : E × ℝ | v p.1 < 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1} :=
      ⟨by linarith, ht.1, by linarith [ht.2]⟩
    constructor
    · rw [hH₁, mem_compl_iff, hci.mem_image_iff
        (s₁ := {p | 2 * v p.1 < 1 ∧ p.2 ∈ Ioo (0 : ℝ) (1 / 2)}) (fun q hq => ?_) hpD]
      · exact ⟨fun h => not_lt.1 fun h' => h ⟨hp, h', ht.2⟩, fun h h' => h'.2.1.not_ge h⟩
      · exact ⟨by linarith [hq.1], by linarith [hq.2.1], by linarith [hq.2.2]⟩
    · rw [hH₂, hci.mem_image_iff
        (s₁ := {p | 2 * v p.1 ≤ 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 / 2)}) (fun q hq => ?_) hpD]
      · exact ⟨fun h => h.2.1, fun h => ⟨hp.le, h, ht.2.le⟩⟩
      · exact ⟨by linarith [hq.1], by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hnear : ∀ x ∈ Manifold.movedSupport f, ∀ᶠ p in 𝓝 (x, (0 : ℝ)),
      (c p ∈ H₁ ↔ p.2 ≤ 0) ∧ (c p ∈ H₂ ↔ 0 ≤ p.2) := fun x hx => by
    have h₁ : ∀ᶠ p : E × ℝ in 𝓝 (x, (0 : ℝ)), 2 * v p.1 < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hvK x hx])
    have h₂ : ∀ᶠ p : E × ℝ in 𝓝 (x, (0 : ℝ)), p.2 ∈ Ioo (-1 : ℝ) (1 / 2) :=
      (isOpen_Ioo.preimage continuous_snd).mem_nhds (by norm_num)
    filter_upwards [h₁, h₂] with p hp ht using hin hp ht
  have hK : ∀ x ∈ Manifold.movedSupport f, c (x, 0) ∈ H₁ ∩ H₂ := fun x hx =>
    have h := (hnear x hx).self_of_nhds
    ⟨h.1.2 le_rfl, h.2.2 le_rfl⟩
  have hc0 : Injective fun x : E => c (x, 0) := fun x y h =>
    congrArg Prod.fst (hs.1.injOn ⟨trivial, by norm_num⟩ ⟨trivial, by norm_num⟩ h)
  have hψ : ∀ y : ↥(H₁ ∩ H₂), ∃ z : ↥(H₁ ∩ H₂),
      (∀ x ∈ Manifold.movedSupport f, (y : M) = c (x, 0) → (z : M) = c (f x, 0)) ∧
      ((y : M) ∉ c '' (Manifold.movedSupport f ×ˢ {0}) → z = y) := fun y => by
    by_cases hy : (y : M) ∈ c '' (Manifold.movedSupport f ×ˢ {0})
    · obtain ⟨⟨x, t⟩, ⟨hx, rfl : t = 0⟩, e⟩ := hy
      refine ⟨⟨c (f x, 0), hK _ (map_mem_closure f.continuous hx fun z hz h =>
        hz (f.injective h))⟩, fun x' _ h => ?_, fun h => absurd ⟨(x, 0), ⟨hx, rfl⟩, e⟩ h⟩
      exact congrArg (fun z => c (f z, 0)) (hc0 (e.trans h))
    · exact ⟨y, fun x hx h => absurd ⟨(x, 0), ⟨hx, rfl⟩, h.symm⟩ hy, fun _ => rfl⟩
  choose ψ hψ using hψ
  refine ⟨H₁, H₂, ψ, image_mono fun p hp => ?_, fun x hx => ⟨hK x hx, (hψ _).1 x hx rfl⟩,
    fun y => (hψ y).2, isOrientedRegluing_of_isCutSurgery_of_support hs hsplit
      (fun x hx => (hnear x hx).mono fun p hp => hp.1)
      (fun x hx => (hnear x hx).mono fun p hp => hp.2) ho (fun y => (hψ y).1) fun y => (hψ y).2⟩
  exact ⟨trivial, hp.2.1, by linarith [hp.2.2]⟩

end FurtherTheory
