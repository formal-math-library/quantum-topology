import Canon.Lemmas.HandleCalculus.KirbyDiagram.Gluing
import Canon.Lemmas.Manifold.CutSurgery
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Manifold3.OrientedRegluing
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Smooth surgery along a separating surface is an oriented regluing

For a closed smooth surface which separates a compact oriented 3-manifold, surgery along it by a
diffeomorphism of the surface gives an oriented regluing, as soon as the orientation of the result
is the given one off the cut.

## Main results

* `FurtherTheory.isOrientedRegluing_of_isCutSurgery`: surgery along a cut is an oriented regluing.
* `FurtherTheory.isOrientedRegluing_iff_exists_homeomorph`: all others are carried to it by a
  homeomorphism that is smooth and preserves orientation off the seam.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- The line is an open interval about zero, by a homeomorphism which fixes zero and keeps
signs. -/
theorem exists_homeomorph_Ioo : ∃ σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1, (σ 0 : ℝ) = 0 ∧
    ∀ t, ((σ t : ℝ) ≤ 0 ↔ t ≤ 0) ∧ (0 ≤ (σ t : ℝ) ↔ 0 ≤ t) := by
  let h := orderIsoIooNegOneOne ℝ
  let z : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.addRight (h.symm z)).trans h.toHomeomorph
  have hmono : StrictMono fun t => (σ t : ℝ) := fun a b hab =>
    h.strictMono (add_lt_add_left hab (h.symm z))
  have h0 : (σ 0 : ℝ) = 0 := by simp [σ, z]
  refine ⟨σ, h0, fun t => ⟨?_, ?_⟩⟩
  · simpa only [h0] using hmono.le_iff_le (a := t) (b := 0)
  · simpa only [h0] using hmono.le_iff_le (a := 0) (b := t)

variable {E : Type*} [TopologicalSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) E]
  [IsManifold (𝓡 2) ∞ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Let `E` be a closed surface with bicollar `c` which separates the compact manifold `M` into the
closed pieces `H₁`, with the negative levels, and `H₂`, with the positive ones.  If `N` results from
surgery along `E` by the diffeomorphism `f`, then the two pieces embed in `N` as closed subsets
which cover it and meet in the image of the surface, a point `x` of the first being glued to `f x`
in the second; off the surface both embeddings are the inclusion of the surgery, a local
diffeomorphism. -/
theorem exists_embeddings_of_isCutSurgery [CompactSpace E] [CompactSpace M] [T2Space M]
    [T2Space N] {c : E × ℝ → M} {f : Diffeomorph (𝓡 2) (𝓡 2) E E ∞} {ι : M → N}
    {φ : E × ℝ → N} (hs : Manifold.IsCutSurgery (𝓡 3) (𝓡 2) c f ι φ)
    {H₁ H₂ : Set M} (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hu : H₁ ∪ H₂ = univ)
    (hE : H₁ ∩ H₂ = c '' ((univ : Set E) ×ˢ {0}))
    (hneg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 0, c (x, t) ∈ H₁)
    (hpos : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) ∈ H₂)
    {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
    (hψ : ∀ (x : ↥(H₁ ∩ H₂)) (y : E), (x : M) = c (y, 0) → (ψ x : M) = c (f y, 0)) :
    Manifold3.IsTwoSidedSplitting H₁ H₂ ∧ IsHomeomorph ψ ∧
      ∃ (j₁ j₂ : M → N), IsClosedEmbedding (H₁.domRestrict j₁) ∧
        IsClosedEmbedding (H₂.domRestrict j₂) ∧
        j₁ '' H₁ ∪ j₂ '' H₂ = univ ∧ j₁ '' H₁ ∩ j₂ '' H₂ = j₁ '' (H₁ ∩ H₂) ∧
        (∀ x : ↥(H₁ ∩ H₂), j₁ x = j₂ (ψ x)) ∧
        (∀ x ∈ interior H₂, x ∉ c '' ((univ : Set E) ×ˢ {0})) ∧
        (∀ x ∈ interior H₁, x ∉ c '' ((univ : Set E) ×ˢ {0})) ∧
        ∀ x ∉ c '' ((univ : Set E) ×ˢ {0}),
          IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι x ∧ j₁ =ᶠ[𝓝 x] ι ∧ j₂ =ᶠ[𝓝 x] ι := by
  classical
  obtain ⟨hc, -, hι, hιi, hφ, hφi, hlow, hfix, hhigh, hcompl⟩ := hs
  have hint : (𝓡 2).interior E = univ := ModelWithCorners.interior_eq_univ
  simp only [hint, mem_univ, forall_const] at hφ hφi hlow hfix hhigh
  set D : Set (E × ℝ) := (univ : Set E) ×ˢ Ioo (-1 : ℝ) 1 with hD
  have hDo : IsOpen D := isOpen_univ.prod isOpen_Ioo
  have hcD : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c D := by
    have h := hc.2.2.2
    rwa [hint] at h
  have hci : InjOn c D := hc.injOn.mono (prod_mono_right Ioo_subset_Icc_self)
  have hnhds : ∀ p ∈ D, map c (𝓝 p) = 𝓝 (c p) := fun p hp => by
    obtain ⟨Φ, hΦ, he⟩ := hcD ⟨p, hp⟩
    rw [Filter.map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)), he hΦ]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
  have hmem0 : ∀ x : E, (x, (0 : ℝ)) ∈ D := fun x => ⟨trivial, by norm_num⟩
  set Y := c '' ((univ : Set E) ×ˢ {(0 : ℝ)}) with hY
  set K₀ := c '' (Manifold.movedSupport f ×ˢ {(0 : ℝ)}) with hK
  have hKY : K₀ ⊆ Y := image_mono (prod_mono_left (subset_univ _))
  have hYc : IsClosed Y := hc.isClosed_image (isClosed_univ.prod isClosed_singleton)
    (prod_mono_right (singleton_subset_iff.2 (by norm_num)))
  have hmemY : ∀ x, c (x, 0) ∈ Y := fun x => ⟨(x, 0), ⟨trivial, rfl⟩, rfl⟩
  have honY : ∀ {p}, p ∈ D → c p ∈ Y → p.2 = 0 := by
    rintro p hp ⟨⟨z, u⟩, ⟨-, rfl : u = 0⟩, e⟩
    exact (congrArg Prod.snd (hci (hmem0 z) hp e)).symm
  have hiff₁ : ∀ {p}, p ∈ D → (c p ∈ H₁ ↔ p.2 ≤ 0) := fun {p} hp => by
    refine ⟨fun h => le_of_not_gt fun ht => ?_, fun ht => hneg p.1 p.2 ⟨hp.2.1.le, ht⟩⟩
    exact ht.ne' (honY hp (hE ▸ ⟨h, hpos p.1 p.2 ⟨ht.le, hp.2.2.le⟩⟩))
  have hiff₂ : ∀ {p}, p ∈ D → (c p ∈ H₂ ↔ 0 ≤ p.2) := fun {p} hp => by
    refine ⟨fun h => le_of_not_gt fun ht => ?_, fun ht => hpos p.1 p.2 ⟨ht, hp.2.2.le⟩⟩
    exact ht.ne (honY hp (hE ▸ ⟨hneg p.1 p.2 ⟨hp.2.1.le, ht.le⟩, h⟩))
  -- the surface as the abstract one, and the gluing map on it
  have hcE : Continuous fun x : E => c (x, 0) := continuous_iff_continuousAt.2 fun x =>
    (hcD ⟨_, hmem0 x⟩).contMDiffAt.continuousAt.comp (f := fun y : E => (y, (0 : ℝ)))
      (by fun_prop)
  let b : E ≃ ↥(H₁ ∩ H₂) := Equiv.ofBijective (fun x => ⟨c (x, 0), hE.symm ▸ hmemY x⟩)
    ⟨fun x y h => congrArg Prod.fst (hci (hmem0 x) (hmem0 y) (congrArg Subtype.val h)), by
      rintro ⟨y, hy⟩
      obtain ⟨⟨z, u⟩, ⟨-, rfl : u = 0⟩, e⟩ := hE ▸ hy
      exact ⟨z, Subtype.ext e⟩⟩
  let e : E ≃ₜ ↥(H₁ ∩ H₂) := Continuous.homeoOfEquivCompactToT2 (f := b) (hcE.subtype_mk _)
  have he : ∀ x, (e x : M) = c (x, 0) := fun _ => rfl
  have hψh : IsHomeomorph ψ := by
    convert (e.symm.trans (f.toHomeomorph.trans e)).isHomeomorph using 1
    funext x
    exact Subtype.ext (hψ x (e.symm x) (by rw [← he, e.apply_symm_apply]))
  -- the splitting
  have hsplit : Manifold3.IsTwoSidedSplitting H₁ H₂ := by
    obtain ⟨σ, hσ0, hσ⟩ := exists_homeomorph_Ioo
    let ν : ↥(H₁ ∩ H₂) × ℝ → E × ℝ := fun p => (e.symm p.1, (σ p.2 : ℝ))
    have hν : IsOpenEmbedding ν := e.symm.isOpenEmbedding.prodMap
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp σ.isOpenEmbedding)
    have hνD : ∀ p, ν p ∈ D := fun p => ⟨trivial, (σ p.2).2⟩
    refine ⟨h₁, h₂, hu, isCompact_iff_compactSpace.2 e.compactSpace, c ∘ ν,
      IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, fun x => ⟨?_, fun t => ?_⟩⟩
    · exact continuous_iff_continuousAt.2 fun p =>
        ((hcD ⟨_, hνD p⟩).contMDiffAt.continuousAt).comp (f := ν) hν.continuous.continuousAt
    · exact fun p q h => hν.injective (hci (hνD p) (hνD q) h)
    · exact isOpenMap_iff_nhds_le.2 fun p => le_of_eq <| by
        rw [← Filter.map_map, hν.map_nhds_eq, hnhds _ (hνD p)]; rfl
    · simp only [comp_apply, ν, hσ0]
      exact congrArg Subtype.val (e.apply_symm_apply x)
    · exact ⟨(hiff₁ (hνD (x, t))).trans (hσ t).1, (hiff₂ (hνD (x, t))).trans (hσ t).2⟩
  -- the two maps
  let j (g : E → E) : M → N := fun y =>
    if h : y ∈ H₁ ∩ H₂ then φ (g (e.symm ⟨y, h⟩), 0) else ι y
  have hjY : ∀ g x, j g (c (x, 0)) = φ (g x, 0) := fun g x => by
    have hx : c (x, 0) ∈ H₁ ∩ H₂ := hE.symm ▸ hmemY x
    simp only [j, dif_pos hx]
    rw [show (⟨c (x, 0), hx⟩ : ↥(H₁ ∩ H₂)) = e x from rfl, e.symm_apply_apply]
  have hjι : ∀ g y, y ∉ Y → j g y = ι y := fun g y hy => dif_neg (hE.symm ▸ hy)
  have hφι : ∀ x y, y ∉ Y → φ (x, 0) ≠ ι y := fun x y hy h => by
    by_cases hx : x ∈ Manifold.movedSupport f
    · exact hcompl.disjoint.le_bot
        ⟨⟨y, fun hh => hy (hKY hh), rfl⟩, ⟨(x, 0), ⟨hx, rfl⟩, h⟩⟩
    · refine hy ?_
      rw [← hιi ?_ (fun hh => hy (hKY hh)) ((hfix x hx).symm.trans h)]
      · exact hmemY x
      · rintro ⟨⟨z, u⟩, ⟨hz, rfl : u = 0⟩, ez⟩
        obtain rfl : z = x := congrArg Prod.fst (hci (hmem0 z) (hmem0 x) ez)
        exact hx hz
  have hoff : ∀ g, ∀ y ∉ Y, j g =ᶠ[𝓝 y] ι := fun g y hy =>
    eventually_of_mem (hYc.isOpen_compl.mem_nhds hy) fun z hz => hjι g z hz
  have hιd : ∀ y ∉ Y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι y := fun y hy =>
    hι ⟨y, fun hh => hy (hKY hh)⟩
  -- the continuity of each map on its piece
  have hcont : ∀ (g : E → E) (A : Set M) (k : E × ℝ → N), (∀ p ∈ D, ContinuousAt k p) →
      (∀ p ∈ D, c p ∈ A → j g (c p) = k p) → ContinuousOn (j g) A := by
    intro g A k hk hjk y hy
    by_cases hyY : y ∈ Y
    · obtain ⟨⟨x, u⟩, ⟨-, rfl : u = 0⟩, rfl⟩ := hyY
      show Tendsto (j g) (𝓝 (c (x, 0)) ⊓ 𝓟 A) (𝓝 (j g (c (x, 0))))
      rw [← hnhds _ (hmem0 x), ← Filter.push_pull, hjk _ (hmem0 x) hy, comap_principal,
        tendsto_map'_iff]
      refine Tendsto.congr' ?_ ((hk _ (hmem0 x)).tendsto.mono_left inf_le_left)
      filter_upwards [mem_inf_of_left (hDo.mem_nhds (hmem0 x)),
        mem_inf_of_right (mem_principal_self _)] with q hq hqA
      exact (hjk q hq hqA).symm
    · exact ((hιd y hyY).contMDiffAt.continuousAt.congr (hoff g y hyY).symm).continuousWithinAt
  have hf : Continuous f.symm := f.symm.continuous
  have hc₁ : ContinuousOn (j id) H₁ := hcont id H₁ φ
      (fun p hp => (hφ ⟨p, hp⟩).contMDiffAt.continuousAt) fun p hp hA => by
    rcases ((hiff₁ hp).1 hA).lt_or_eq with ht | ht
    · rw [hjι _ _ fun h => ht.ne (honY hp h)]
      exact (hlow p.1 p.2 ⟨hp.2.1, ht⟩).symm
    · obtain ⟨x, t⟩ := p
      cases ht
      exact hjY id x
  have hup : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, φ (f.symm x, t) = ι (c (x, t)) := fun x t ht => by
    have := hhigh (f.symm x) t ht
    rwa [f.apply_symm_apply] at this
  have hc₂ : ContinuousOn (j f.symm) H₂ := hcont f.symm H₂ (fun p => φ (f.symm p.1, p.2))
      (fun p hp => ((hφ ⟨(f.symm p.1, p.2), trivial, hp.2⟩).contMDiffAt.continuousAt).comp
        (f := fun q : E × ℝ => (f.symm q.1, q.2)) (by fun_prop)) fun p hp hA => by
    rcases ((hiff₂ hp).1 hA).lt_or_eq with ht | ht
    · rw [hjι _ _ fun h => ht.ne' (honY hp h)]
      exact (hup p.1 p.2 ⟨ht, hp.2.2⟩).symm
    · obtain ⟨x, t⟩ := p
      cases ht
      exact hjY _ x
  have hinj : ∀ g : E → E, Injective g → InjOn (j g) univ := by
    intro g hg a _ b _ h
    by_cases ha : a ∈ Y <;> by_cases hb : b ∈ Y
    · obtain ⟨⟨x, u⟩, ⟨-, rfl : u = 0⟩, rfl⟩ := ha
      obtain ⟨⟨y, v⟩, ⟨-, rfl : v = 0⟩, rfl⟩ := hb
      rw [hjY, hjY] at h
      rw [hg (congrArg Prod.fst (hφi (hmem0 _) (hmem0 _) h))]
    · obtain ⟨⟨x, u⟩, ⟨-, rfl : u = 0⟩, rfl⟩ := ha
      rw [hjY, hjι _ _ hb] at h
      exact absurd h (hφι _ _ hb)
    · obtain ⟨⟨y, v⟩, ⟨-, rfl : v = 0⟩, rfl⟩ := hb
      rw [hjY, hjι _ _ ha] at h
      exact absurd h.symm (hφι _ _ ha)
    · rw [hjι _ _ ha, hjι _ _ hb] at h
      exact hιi (fun hh => ha (hKY hh)) (fun hh => hb (hKY hh)) h
  have hne : ∀ A : Set M, (∀ x, ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → c (x, t) ∈ A → c (x, -t) ∉ A) →
      ∀ y ∈ interior A, y ∉ Y := by
    rintro A hA y hy ⟨⟨x, u⟩, ⟨-, rfl : u = 0⟩, rfl⟩
    have h : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), c q ∈ A :=
      (hcD ⟨_, hmem0 x⟩).contMDiffAt.continuousAt (mem_interior_iff_mem_nhds.1 hy)
    have hl : Tendsto (fun t : ℝ => (x, t)) (𝓝 0) (𝓝 (x, 0)) := Continuous.tendsto (by fun_prop) _
    have hr : Tendsto (fun t : ℝ => (x, -t)) (𝓝 0) (𝓝 (x, 0)) := by
      simpa using (Continuous.tendsto (f := fun t : ℝ => (x, -t)) (by fun_prop) 0)
    obtain ⟨t, ⟨⟨ht₁, ht₂⟩, ht⟩, ht0⟩ := (((hl.eventually h).and (hr.eventually h)).and
      (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1))).filter_mono
        (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and self_mem_nhdsWithin |>.exists
    exact hA x t ht ht0 ht₁ ht₂
  have hin₁ : ∀ y ∈ interior H₁, y ∉ Y := hne H₁ fun x t ht ht0 h h' => by
    have h₁' := (hiff₁ (p := (x, t)) ⟨trivial, ht⟩).1 h
    have h₂' := (hiff₁ (p := (x, -t)) ⟨trivial, by constructor <;> linarith [ht.1, ht.2]⟩).1 h'
    exact ht0 (le_antisymm h₁' (neg_nonpos.1 h₂'))
  have hin₂ : ∀ y ∈ interior H₂, y ∉ Y := hne H₂ fun x t ht ht0 h h' => by
    have h₁' := (hiff₂ (p := (x, t)) ⟨trivial, ht⟩).1 h
    have h₂' := (hiff₂ (p := (x, -t)) ⟨trivial, by constructor <;> linarith [ht.1, ht.2]⟩).1 h'
    exact ht0 (le_antisymm (neg_nonneg.1 h₂') h₁')
  have hglue : ∀ x : ↥(H₁ ∩ H₂), j id x = j f.symm (ψ x) := fun x => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hψ (e z) z (he z), he, hjY, hjY, f.symm_apply_apply]
    rfl
  have hclosed : ∀ (g : E → E) (A : Set M), Injective g → IsClosed A → ContinuousOn (j g) A →
      IsClosedEmbedding (A.domRestrict (j g)) := fun g A hg hA hgc => by
    have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
    exact (continuousOn_iff_continuous_domRestrict.1 hgc).isClosedEmbedding
      (injOn_iff_injective.1 ((hinj g hg).mono (subset_univ _)))
  refine ⟨hsplit, hψh, j id, j f.symm, hclosed id H₁ injective_id h₁ hc₁,
    hclosed _ H₂ f.symm.injective h₂ hc₂, eq_univ_of_forall fun m => ?_, ?_, hglue,
    hin₂, hin₁, fun y hy => ⟨hιd y hy, hoff _ y hy, hoff _ y hy⟩⟩
  · have hz : ∀ x, φ (x, 0) ∈ j id '' H₁ := fun x =>
      ⟨c (x, 0), hneg x 0 (by norm_num), hjY id x⟩
    rcases (hcompl.sup_eq_top.symm.subset (mem_univ m) :
      m ∈ ι '' K₀ᶜ ∪ φ '' (Manifold.movedSupport f ×ˢ {(0 : ℝ)})) with
      ⟨y, hy, rfl⟩ | ⟨⟨x, u⟩, ⟨-, rfl : u = 0⟩, rfl⟩
    · by_cases hyY : y ∈ Y
      · obtain ⟨⟨x, u⟩, ⟨-, rfl : u = 0⟩, rfl⟩ := hyY
        rw [← hfix x fun hx => hy ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩]
        exact Or.inl (hz x)
      · rcases (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂) with h | h
        exacts [Or.inl ⟨y, h, hjι id y hyY⟩, Or.inr ⟨y, h, hjι _ y hyY⟩]
    · exact Or.inl (hz x)
  · refine Subset.antisymm ?_ ?_
    · rintro m ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
      refine mem_image_of_mem _ ⟨ha, ?_⟩
      by_contra ha'
      have haY : a ∉ Y := fun h => ha' (hE.symm ▸ h : a ∈ H₁ ∩ H₂).2
      rw [hjι id a haY] at hab
      by_cases hbY : b ∈ Y
      · obtain ⟨⟨x, u⟩, ⟨-, rfl : u = 0⟩, rfl⟩ := hbY
        rw [hjY] at hab
        exact hφι _ _ haY hab
      · rw [hjι _ b hbY] at hab
        exact ha' (hιi (fun h => hbY (hKY h)) (fun h => haY (hKY h)) hab ▸ hb)
    · rintro m ⟨a, ha, rfl⟩
      exact ⟨mem_image_of_mem _ ha.1, _, (ψ ⟨a, ha⟩).2.2, (hglue ⟨a, ha⟩).symm⟩

/-- **Smooth surgery is an oriented regluing.**  Let `E` be a closed surface with bicollar `c`
which separates the compact manifold `M` into the closed pieces `H₁`, with the negative levels,
and `H₂`, with the positive ones.  If `N` results from surgery along `E` by the diffeomorphism
`f`, and its orientation is that of `M` off the cut, then `N` is the oriented regluing of the two
pieces by `f`, a point `x` of the first being glued to `f x` in the second. -/
theorem isOrientedRegluing_of_isCutSurgery [CompactSpace E] [CompactSpace M] [T2Space M]
    [T2Space N] {c : E × ℝ → M} {f : Diffeomorph (𝓡 2) (𝓡 2) E E ∞} {ι : M → N}
    {φ : E × ℝ → N} (hs : Manifold.IsCutSurgery (𝓡 3) (𝓡 2) c f ι φ)
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
    (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hu : H₁ ∪ H₂ = univ)
    (hE : H₁ ∩ H₂ = c '' ((univ : Set E) ×ˢ {0}))
    (hneg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 0, c (x, t) ∈ H₁)
    (hpos : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) ∈ H₂)
    (ho : ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}), oM.PreservesAt oN ι y)
    {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
    (hψ : ∀ (x : ↥(H₁ ∩ H₂)) (y : E), (x : M) = c (y, 0) → (ψ x : M) = c (f y, 0)) :
    Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oN := by
  obtain ⟨hsp, hψ', j₁, j₂, e₁, e₂, hj, hi, hg, hr, hl, hoff⟩ :=
    exists_embeddings_of_isCutSurgery hs h₁ h₂ hu hE hneg hpos hψ
  exact ⟨hsp, hψ', j₁, j₂, e₁, e₂, hj, hi, hg, fun x hx =>
      have ⟨h, _, h'⟩ := hoff x (hr x hx)
      ⟨h.contMDiffAt.congr_of_eventuallyEq h', (ho x (hr x hx)).congr_of_eventuallyEq h'.symm⟩,
    fun x hx =>
      have ⟨h, h', _⟩ := hoff x (hl x hx)
      ⟨h.contMDiffAt.congr_of_eventuallyEq h', (ho x (hl x hx)).congr_of_eventuallyEq h'.symm⟩⟩

/-- Two embedded pieces meet exactly where the gluing map says so. -/
theorem eq_iff_of_glued {M N : Type*} {H₁ H₂ : Set M} {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
    {j₁ j₂ : M → N} (h₁ : InjOn j₁ H₁) (h₂ : InjOn j₂ H₂)
    (hi : j₁ '' H₁ ∩ j₂ '' H₂ = j₁ '' (H₁ ∩ H₂)) (hg : ∀ x : ↥(H₁ ∩ H₂), j₁ x = j₂ (ψ x))
    {a b : M} (ha : a ∈ H₁) (hb : b ∈ H₂) :
    j₁ a = j₂ b ↔ ∃ h : a ∈ H₁ ∩ H₂, (ψ ⟨a, h⟩ : M) = b := by
  constructor
  · intro hab
    obtain ⟨x, hx, hxa⟩ : j₁ a ∈ j₁ '' (H₁ ∩ H₂) := hi ▸ ⟨⟨a, ha, rfl⟩, b, hb, hab.symm⟩
    obtain rfl := h₁ hx.1 ha hxa
    exact ⟨hx, h₂ (ψ ⟨x, hx⟩).2.2 hb ((hg ⟨x, hx⟩).symm.trans hab)⟩
  · rintro ⟨h, rfl⟩
    exact hg ⟨a, h⟩

/-- **The oriented regluings along a smooth surface.**  In the setting of
`isOrientedRegluing_of_isCutSurgery`, the oriented regluings of the two pieces by `f` are exactly
the oriented manifolds to which the result `N` of the smooth surgery is carried by a homeomorphism
that is smooth and preserves orientation off the seam. -/
theorem isOrientedRegluing_iff_exists_homeomorph [CompactSpace E] [CompactSpace M] [T2Space M]
    [T2Space N] {c : E × ℝ → M} {f : Diffeomorph (𝓡 2) (𝓡 2) E E ∞} {ι : M → N}
    {φ : E × ℝ → N} (hs : Manifold.IsCutSurgery (𝓡 3) (𝓡 2) c f ι φ)
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
    (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hu : H₁ ∪ H₂ = univ)
    (hE : H₁ ∩ H₂ = c '' ((univ : Set E) ×ˢ {0}))
    (hneg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 0, c (x, t) ∈ H₁)
    (hpos : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) ∈ H₂)
    (ho : ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}), oM.PreservesAt oN ι y)
    {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
    (hψ : ∀ (x : ↥(H₁ ∩ H₂)) (y : E), (x : M) = c (y, 0) → (ψ x : M) = c (f y, 0))
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} :
    Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oZ ↔ ∃ Φ : N ≃ₜ Z,
      ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}),
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ (ι y) ∧ oN.PreservesAt oZ Φ (ι y) := by
  obtain ⟨hsp, hψ', j₁, j₂, e₁, e₂, hj, hi, hg, hr, hl, hoff⟩ :=
    exists_embeddings_of_isCutSurgery hs h₁ h₂ hu hE hneg hpos hψ
  constructor
  · rintro ⟨-, -, k₁, k₂, d₁, d₂, hk, hki, hkg, hkr, hkl⟩
    have : CompactSpace H₁ := isCompact_iff_compactSpace.1 h₁.isCompact
    have : CompactSpace H₂ := isCompact_iff_compactSpace.1 h₂.isCompact
    have : CompactSpace Z := ⟨by
      rw [← hk, ← range_domRestrict, ← range_domRestrict]
      exact (isCompact_range d₁.continuous).union (isCompact_range d₂.continuous)⟩
    obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := HandleCalculus.exists_homeomorph_of_union d₁ d₂ e₁ e₂
      (by rwa [range_domRestrict, range_domRestrict])
      (by rwa [range_domRestrict, range_domRestrict]) (Homeomorph.refl _) (Homeomorph.refl _)
      fun a b => (eq_iff_of_glued (injOn_iff_injective.2 d₁.injective)
        (injOn_iff_injective.2 d₂.injective) hki hkg a.2 b.2).trans
        (eq_iff_of_glued (injOn_iff_injective.2 e₁.injective)
        (injOn_iff_injective.2 e₂.injective) hi hg a.2 b.2).symm
    have step : ∀ (A : Set M) (j : M → N) (k : M → Z), (∀ a : A, Ψ (k a) = j a) →
        (∀ x ∈ interior A, ContMDiffAt (𝓡 3) (𝓡 3) ∞ k x ∧ oM.PreservesAt oZ k x) →
        (∀ y ∉ c '' ((univ : Set E) ×ˢ {0}), j =ᶠ[𝓝 y] ι) →
        ∀ y ∈ interior A, y ∉ c '' ((univ : Set E) ×ˢ {0}) →
          ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ.symm (ι y) ∧ oN.PreservesAt oZ Ψ.symm (ι y) := by
      intro A j k hΨ hk hjι y hy hyY
      have hn : interior A ∈ 𝓝 y := isOpen_interior.mem_nhds hy
      have he : Ψ.symm ∘ ι =ᶠ[𝓝 y] k := by
        filter_upwards [hn, hjι y hyY] with z hz hz'
        rw [comp_apply, ← hz', ← hΨ ⟨z, interior_subset hz⟩, Ψ.symm_apply_apply]
      have hk' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k y := (hk y hy).2.isLocalDiffeomorphAt
        BoundarylessManifold.isInteriorPoint (eventually_of_mem hn fun z hz => (hk z hz).1)
      have hd := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hoff y hyY).1 hk' he
      exact ⟨hd.contMDiffAt, (ho y hyY).of_comp_right
        ((hk y hy).2.congr_of_eventuallyEq he.symm) (hd.contMDiffAt.mdifferentiableAt (by simp))
        ((hoff y hyY).1.contMDiffAt.mdifferentiableAt (by simp))⟩
    refine ⟨Ψ.symm, fun y hy => ?_⟩
    rcases (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂) with h | h
    · refine step H₁ j₁ k₁ hΨ₁ hkl (fun y hy => (hoff y hy).2.1) y ?_ hy
      exact interior_maximal (fun z hz => (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_right hz)
        h₂.isOpen_compl fun h' => hy (hE ▸ ⟨h, h'⟩)
    · refine step H₂ j₂ k₂ hΨ₂ hkr (fun y hy => (hoff y hy).2.2) y ?_ hy
      exact interior_maximal (fun z hz => (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_left hz)
        h₁.isOpen_compl fun h' => hy (hE ▸ ⟨h', h⟩)
  · rintro ⟨Φ, hΦ⟩
    have step : ∀ (j : M → N), ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}), j =ᶠ[𝓝 y] ι →
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Φ ∘ j) y ∧ oM.PreservesAt oZ (Φ ∘ j) y := by
      intro j y hy hj
      have hΦj : Φ ∘ j =ᶠ[𝓝 y] Φ ∘ ι := hj.fun_comp Φ
      have hι := (hoff y hy).1.contMDiffAt
      exact ⟨((hΦ y hy).1.comp y hι).congr_of_eventuallyEq hΦj,
        ((hΦ y hy).2.comp (ho y hy) ((hΦ y hy).1.mdifferentiableAt (by simp))
          (hι.mdifferentiableAt (by simp))).congr_of_eventuallyEq hΦj.symm⟩
    refine ⟨hsp, hψ', Φ ∘ j₁, Φ ∘ j₂, Φ.isClosedEmbedding.comp e₁, Φ.isClosedEmbedding.comp e₂,
      ?_, ?_, fun x => congrArg Φ (hg x), fun x hx => step j₂ x (hr x hx) (hoff x (hr x hx)).2.2,
      fun x hx => step j₁ x (hl x hx) (hoff x (hl x hx)).2.1⟩
    · rw [image_comp, image_comp, ← image_union, hj, image_univ, Φ.surjective.range_eq]
    · rw [image_comp, image_comp, image_comp, ← image_inter Φ.injective, hi]

end FurtherTheory
