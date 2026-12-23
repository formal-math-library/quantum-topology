/-
The surface that arises from the Y-graphs of a diagram by joining their bands.
-/
import Canon.Lemmas.FurtherTheory.ClasperFusion.YSystem

/-!
# The surface of a diagram split into Y-graphs

A diagram is split into disjoint Y-graphs, one for each vertex, so that the leaves at the two halves
of an inner edge form a Hopf link in a ball which meets nothing else but their bands.  Joining the
bands in these balls gives a surface of the shape of the diagram.

## Main results

* `FurtherTheory.ClasperFusion.exists_fused`: the surface and its charts.
-/

open Set Filter Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n m : ℕ}

/-- The core circle of a leaf lies in the standard annulus. -/
theorem exp_mem_stdAnnulus (t : ℝ) : ((0 : ℝ), Complex.exp (t * Complex.I)) ∈ stdAnnulus := by
  have h := Complex.norm_exp_ofReal_mul_I t
  refine ⟨⟨rfl, by rw [h]; norm_num, fun k => (Complex.re_le_norm _).trans ?_⟩,
    by rw [h]; norm_num⟩
  rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul, h]
  norm_num

/-- **The joined surface.** -/
theorem exists_fused {D : Jacobi.Diagram (Fin n) (Fin m)} (hD : D.LegsOnVertices)
    {S : Fin n → GraphClasper o (∅ : Set M)} (hY : ∀ v, (S v).IsYGraph)
    (hdis : Pairwise fun v w => Disjoint (S v).carrier (S w).carrier)
    {ends' : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
      Fin (S v).numEdges × Bool}
    {χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M}
    {leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves}
    {φ : Fin n × Fin 3 → EuclideanSpace ℝ (Fin 3) → M}
    (hχ : ∀ v, IsAtlas o ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends' v)
      (fun _ => false) (χ v))
    (hleaf : ∀ v, Function.Bijective (leafAt v))
    (hslot : ∀ v i u, (ends' v (.inl (leafAt v i))).1 = (ends' v (.inr (.inr (u, i)))).1)
    (hballs : ∀ a b a' b', toLex a < toLex b → toLex a' < toLex b' →
      D.pair (.inl a) = .inl b → D.pair (.inl a') = .inl b' → a ≠ a' →
      Disjoint (range (φ a)) (range (φ a')))
    (hball : ∀ a b, toLex a < toLex b → D.pair (.inl a) = .inl b →
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ a) ∧ Function.Injective (φ a) ∧
      (∀ x ∈ ({a, b} : Set (Fin n × Fin 3)), (S x.1).leaf (leafAt x.1 x.2) ⊆ range (φ a)) ∧
      (∀ w, (S w).carrier ∩ range (φ a) ⊆
        ⋃ x ∈ {x : Fin n × Fin 3 | x = a ∨ x = b}, ⋃ (_ : x.1 = w),
          (S x.1).leaf (leafAt x.1 x.2) ∪
            (S x.1).edge (ends' x.1 (.inl (leafAt x.1 x.2))).1) ∧
      ∀ t : ℝ, χ a.1 (.inl (leafAt a.1 a.2)) (0, Complex.exp (t * Complex.I)) =
          φ a (hopfCircle false 1 t) ∧
        χ b.1 (.inl (leafAt b.1 b.2)) (0, Complex.exp (t * Complex.I)) = φ a (hopfCircle true 1 t))
    {F : Type*} {ends : Fin m ⊕ Fin n × Fin 3 ≃ F × Bool}
    (hends : ∀ x y, (ends x.swap).1 = (ends y.swap).1 ↔ x = y ∨ x = D.pair y) :
    ∃ ψ : Fin m ⊕ Fin n → ℝ × ℂ → M, IsSurfaceAtlas o ends ψ ∧
      (∀ v, ∃ u, ψ (.inr v) '' stdDisc = (S v).node u) ∧
      (∀ v i l, D.pair (.inl (v, i)) = .inr l →
        EqOn (ψ (.inl l)) (χ v (.inl (leafAt v i))) stdAnnulus) ∧
      (⋃ c, ψ c '' closedStar c) \ ⋃ a ∈ {a | ∃ b, toLex a < toLex b ∧
          D.pair (.inl a) = .inl b}, range (φ a) =
        (⋃ v, (S v).carrier) \ ⋃ a ∈ {a | ∃ b, toLex a < toLex b ∧ D.pair (.inl a) = .inl b},
          range (φ a) ∧
      ∀ a ∈ {a | ∃ b, toLex a < toLex b ∧ D.pair (.inl a) = .inl b},
        ∃ x, (⋃ c, ψ c '' closedStar c) ∩ range (φ a) ⊆
          ψ (HomologyCylinders.placeStar x) ''
            (slotRot (HomologyCylinders.placeSlot x) '' stdBand) := by
  obtain ⟨L, N, hS, hLχ, hLe, hNn, hcar⟩ := exists_isYSystem hY hdis hχ hleaf hslot
  set A : Set (Fin n × Fin 3) := {a | ∃ b, toLex a < toLex b ∧ D.pair (.inl a) = .inl b} with hA
  have hLl : ∀ v i, L (v, i) '' stdAnnulus = (S v).leaf (leafAt v i) := fun v i => by
    rw [(hLχ v i).image_eq, (hχ v).2.2.1]
  -- the joined bands
  have hE : ∀ a, ∃ E : ℝ × ℂ → M, ∀ b, toLex a < toLex b → D.pair (.inl a) = .inl b →
      IsJoinedBand o (L a) (L b) (range (φ a)) E := by
    intro a
    by_cases ha : ∃ b, toLex a < toLex b ∧ D.pair (.inl a) = .inl b
    · obtain ⟨b, hlt, hab⟩ := ha
      obtain ⟨h1, h2, h3, -, h4⟩ := hball a b hlt hab
      have hne : a ≠ b := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      obtain ⟨E, hE⟩ := exists_joinedBand (hS.leaf_smooth a) (hS.leaf_smooth b) (hS.leaf_pos a)
        (hS.leaf_pos b) (fun p hp q hq e => (hS.leaf_eq a a p hp q hq e).2)
        (fun p hp q hq e => (hS.leaf_eq b b p hp q hq e).2)
        (fun p hp q hq e => hne (hS.leaf_eq a b p hp q hq e).1) h1 h2
        ((hLl a.1 a.2).subset.trans (h3 a (.inl rfl)))
        ((hLl b.1 b.2).subset.trans (h3 b (.inr rfl)))
        (fun t => (hLχ a.1 a.2 (exp_mem_stdAnnulus t)).trans (h4 t).1)
        (fun t => (hLχ b.1 b.2 (exp_mem_stdAnnulus t)).trans (h4 t).2)
      exact ⟨E, fun b' _ hab' => Sum.inl_injective (hab.symm.trans hab') ▸ hE⟩
    · exact ⟨L a, fun b h1 h2 => absurd ⟨b, h1, h2⟩ ha⟩
  choose E hE using hE
  have hlt : ∀ a ∈ A, ∀ b, D.pair (.inl a) = .inl b → toLex a < toLex b := fun a ha b hb => by
    obtain ⟨b', h1, h2⟩ := ha
    rwa [Sum.inl_injective (hb.symm.trans h2)]
  have hmeet : ∀ a ∈ A, ∀ w, ∀ y ∈ (S w).carrier, y ∈ range (φ a) →
      ∃ x, SameEdge D a x ∧ ∃ p ∈ stdAnnulus ∪ stdBand, L x p = y := by
    rintro a ⟨b, h1, h2⟩ w y hy hyU
    obtain ⟨x, hx, hy'⟩ := mem_iUnion₂.1 ((hball a b h1 h2).2.2.2.1 w ⟨hy, hyU⟩)
    obtain ⟨-, hy'⟩ := mem_iUnion.1 hy'
    refine ⟨x, hx.imp Eq.symm fun e => by rw [e, h2], ?_⟩
    rwa [← hLl, ← hLe, ← image_union] at hy'
  have hdom : stdAnnulus ∪ stdBand ⊆ leafDomain := union_subset stdAnnulus_subset_leafDomain
    (stdBand_subset_stdOverlap.trans stdOverlap_subset_leafDomain)
  have hchord : ∀ a ∈ A, ∀ v, ∀ p ∈ stdDisc, N v p ∈ range (φ a) →
      ∃ k, (slotRotInv k p).2.re = 2 := fun a ha v p hp hpU => by
    obtain ⟨x, -, q, hq, e⟩ := hmeet a ha v _ (by rw [hcar]; exact .inl ⟨p, hp, rfl⟩) hpU
    obtain ⟨-, -, e1⟩ := hS.leaf_node x v q (hdom hq) p (stdDisc_subset_nodeDomain hp) e
    have h1 : (slotRotInv x.2 p).2.re ≤ 2 := hp.2.2 x.2
    have h2 : (slotRotInv x.2 p).2.re = 26 / 5 - q.2.re := by
      rw [e1, slotRotInv_slotRot, stdFlip_re]
    refine ⟨x.2, le_antisymm h1 ?_⟩
    rcases hq with hq | hq
    · have h3 : (slotRotInv 0 q).2.re ≤ 2 := hq.1.2.2 0
      rw [← slotRot_zero q, slotRotInv_slotRot] at h3
      linarith
    · linarith [hq.2.2.1]
  have hF : IsFusion o D L N A (fun a => range (φ a)) E := by
    refine ⟨fun a ⟨b, hb⟩ => ⟨b, hb.2⟩, fun a b hab => ?_,
      fun a ha b hb => hE a b (hlt a ha b hb) hb,
      fun a ha y hy p hp hpU => ?_, fun a ha v p hp hpU => ?_, fun a ha a' ha' hne => ?_⟩
    · have hba : D.pair (.inl b) = .inl a := by rw [← hab, D.pair_pair]
      refine ⟨fun ha hb => lt_asymm (hlt a ha b hab) (hlt b hb a hba), fun hb => ?_⟩
      rcases lt_trichotomy (toLex a) (toLex b) with h | h | h
      · exact ⟨b, h, hab⟩
      · exact absurd (by rw [hab, toLex.injective h]) (D.pair_ne (.inl a))
      · exact absurd ⟨a, h, hba⟩ hb
    · obtain ⟨x, hx, q, hq, e⟩ := hmeet a ha y.1 (L y p)
        (by rw [hcar]; exact .inr (mem_iUnion.2 ⟨y.2, p, hp, rfl⟩)) hpU
      exact hy ((hS.leaf_eq x y q (hdom hq) p (hdom hp) e).1 ▸ hx)
    · obtain ⟨b, h1, h2⟩ := id ha
      have hc : ContinuousAt (fun s : ℝ => N v (s • p)) 1 := by
        refine ContinuousAt.comp (g := N v) ?_ (by fun_prop)
        rw [one_smul]
        exact (hS.node_smooth v).continuousOn.continuousAt
          (isOpen_nodeDomain.mem_nhds (stdDisc_subset_nodeDomain hp))
      have hev : ∀ᶠ s : ℝ in 𝓝[<] 1, N v (s • p) ∈ range (φ a) :=
        (hc.eventually_mem ((hball a b h1 h2).1.isOpen_range.mem_nhds
          (by simpa using hpU))).filter_mono nhdsWithin_le_nhds
      obtain ⟨s, hs, hs0, hs1⟩ := (hev.and (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
      have hre : ∀ k, (slotRotInv k (s • p)).2.re = s * (slotRotInv k p).2.re := fun k => by
        simp only [slotRotInv, Prod.smul_snd, Complex.real_smul]
        rw [mul_left_comm, Complex.re_ofReal_mul]
      have hlt2 : ∀ k, (slotRotInv k (s • p)).2.re < 2 := fun k => by
        have h3 : (slotRotInv k p).2.re ≤ 2 := hp.2.2 k
        rw [hre]
        nlinarith
      obtain ⟨k, hk⟩ := hchord a ha v (s • p) ⟨by simp [hp.1], by
        rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs0.le]
        nlinarith [hp.2.1, norm_nonneg p.2], fun k => (hlt2 k).le⟩ hs
      exact (hlt2 k).ne hk
    · obtain ⟨b, h1, h2⟩ := ha
      obtain ⟨b', h1', h2'⟩ := ha'
      exact hballs a b a' b' h1 h1' h2 h2' hne
  obtain ⟨ψ, hψ, hψv, hψl, hψb⟩ := hF.exists_isSurfaceAtlas hS hD hends
  refine ⟨ψ, hψ, fun v => ?_, fun v i l hl => ?_, ?_, fun a ha => ⟨.inr a,
    hF.iUnion_closedStar_inter hS hψv hψl hψb hD ha⟩⟩
  · obtain ⟨u, hu⟩ := hNn v
    exact ⟨u, (hψv v).image_eq.trans hu⟩
  · rw [hψl l (v, i) (D.pair_eq_iff.1 hl).symm]
    exact hLχ v i
  · rw [hF.iUnion_closedStar_diff hS hψv hψl hψb hD ?_]
    · simp only [hcar]
    · rintro a ha y hy
      obtain ⟨b, h1, h2⟩ := ha
      refine (hLl y.1 y.2).subset.trans ((hball a b h1 h2).2.2.1 y ?_)
      exact hy.imp Eq.symm fun e => Sum.inl_injective (e.symm.trans h2)

end FurtherTheory.ClasperFusion

end
