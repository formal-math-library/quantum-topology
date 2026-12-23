/-
Cycles of the four-manifold of a Heegaard triple cut along its pieces.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.HeegaardFloer.TripleManifold.Wall

/-!
# Cutting cycles of the four-manifold of a Heegaard triple

The four-manifold of a Heegaard triple is the union of the product of the triangle with the surface
and of the products of the sides with the handlebodies.  A cycle of the manifold is homologous to a
sum of chains of these pieces whose boundaries lie in the first one, and a chain of one handlebody
piece which is a part of a boundary has in the first piece a chain with the same boundary.

## Main definitions

* `FloerAnalysis.TripleManifold.IsSideCover h U V H`: open sets around the pieces.

## Main results

* `FloerAnalysis.TripleManifold.exists_isSideCover`: there are such sets.
* `FloerAnalysis.TripleManifold.IsSideCover.exists_eq_sum_add`: every cycle is cut.
* `FloerAnalysis.TripleManifold.IsSideCover.exists_boundary_eq`: chains that are a part of a
  boundary.
-/

open Set Topology Function AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] {h : Space ι ≃ₜ X}

/-- The open set `V i` lies in the piece of the `i`-th side, the open set `U i` contains all other
pieces, and `H` moves the points of `U i` off the `i`-th piece. -/
structure IsSideCover (h : Space ι ≃ₜ X) (U V : Fin 3 → Set X) (H : C(I × X, X)) : Prop where
  /-- The sets around all pieces but one are open. -/
  isOpen_outer : ∀ i, IsOpen (U i)
  /-- The sets in the pieces are open. -/
  isOpen_inner : ∀ i, IsOpen (V i)
  /-- A point outside `U i` lies in `V i`. -/
  mem_inner : ∀ i, ∀ x ∉ U i, x ∈ V i
  /-- The set in a piece lies in the neighbourhoods of the others. -/
  subset : ∀ i k, i ≠ k → V i ⊆ U k
  /-- The set `U i` contains all pieces but the `i`-th. -/
  part_subset : ∀ i, part h {i}ᶜ ⊆ U i
  /-- The deformation starts at the identity. -/
  start : ∀ x, H (0, x) = x
  /-- The deformation fixes the product of the triangle and the surface. -/
  fixed : ∀ s, ∀ x ∈ part h ∅, H (s, x) = x
  /-- The deformation ends off the pieces whose outer sets contain the point. -/
  end_mem : ∀ J x, (∀ i ∉ J, x ∈ U i) → H (1, x) ∈ part h J

/-- The parts grow with the set of sides. -/
theorem part_mono {J K : Set (Fin 3)} (hJK : J ⊆ K) : part h J ⊆ part h K :=
  union_subset_union_right _ (biUnion_subset_biUnion_left hJK)

/-- **There are such sets.** -/
theorem exists_isSideCover [CompactSpace S] [T2Space X] [Nonempty X] (hι : ∀ i, Injective (ι i))
    {Y : Set (Manifold3.handlebody d)} {ρ : C(Manifold3.handlebody d, ℝ)}
    {G : C(I × Manifold3.handlebody d, Manifold3.handlebody d)}
    (hρ : TopManifold.IsCollarSqueeze Y ρ G) (hY : ∀ i, range (ι i) = Y) :
    ∃ U V H, IsSideCover h U V H := by
  have hY' : ∀ i p, ι i p ∈ Y := fun i p => hY i ▸ mem_range_self p
  obtain ⟨W, H, hW⟩ := exists_isWall (h := h) hι hρ hY'
  -- the heights in the pieces
  have hr : ∀ i : Fin 3, ∃ r : C(X, ℝ), (∀ q, r (base h q) = 0) ∧
      (∀ q, r (handle h i q) = ρ q.2) ∧ ∀ k, k ≠ i → ∀ q, r (handle h k q) = 0 := fun i => by
    obtain ⟨r, hr, hr₀, hri⟩ := exists_continuousOn_lift h hι univ (f₀ := fun _ => (0 : ℝ))
      (f := fun k z => if k = i then ρ z.2.2 else 0) continuous_const (fun k _ => by
        by_cases hk : k = i
        · simp only [hk, if_true]
          fun_prop
        · simp only [hk, if_false]
          fun_prop) fun k _ s t p => by
        rw [hρ.eq_zero _ (hY' k p), ite_self]
    rw [part_univ, univ_prod_univ, continuousOn_univ] at hr
    exact ⟨⟨fun x => r (0, x), by fun_prop⟩, hr₀ 0, fun q => (hri i trivial 0 q).trans (if_pos rfl),
      fun k hk q => (hri k trivial 0 q).trans (if_neg hk)⟩
  choose r hr₀ hri hrk using hr
  have hcases : ∀ x : X, (∃ q, base h q = x) ∨ ∃ k q, handle h k q = x := fun x => by
    rcases (part_univ h).symm ▸ mem_univ x with hx | hx
    · exact Or.inl hx
    · obtain ⟨k, -, q, rfl⟩ := mem_iUnion₂.1 hx
      exact Or.inr ⟨k, q, rfl⟩
  refine ⟨fun i => {x | r i x < 1 / 4}, fun i => {x | 0 < r i x}, H, fun i =>
    isOpen_lt (r i).continuous continuous_const, fun i =>
    isOpen_lt continuous_const (r i).continuous, fun i x hx => ?_, fun i k hik x hx => ?_,
    fun i x hx => ?_, hW.push_zero hρ, fun s x hx => ?_, fun J x hx => ?_⟩
  · have h1 : 1 / 4 ≤ r i x := not_lt.1 hx
    show 0 < r i x
    linarith
  · show r k x < 1 / 4
    change 0 < r i x at hx
    rcases hcases x with ⟨q, rfl⟩ | ⟨l, q, rfl⟩
    · rw [hr₀]
      norm_num
    · rcases eq_or_ne l k with rfl | hl
      · exact absurd hx (by rw [hrk i l hik.symm q]; exact lt_irrefl 0)
      · rw [hrk k l hl]
        norm_num
  · show r i x < 1 / 4
    rcases hx with ⟨q, rfl⟩ | hx
    · rw [hr₀]
      norm_num
    · obtain ⟨k, hk, q, rfl⟩ := mem_iUnion₂.1 hx
      rw [hrk i k hk]
      norm_num
  · rcases hx with ⟨q, rfl⟩ | hx
    · exact hW.push_base s q
    · obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 hx
      exact absurd hk (notMem_empty k)
  · rcases hcases x with ⟨q, rfl⟩ | ⟨k, q, rfl⟩
    · exact Or.inl ⟨q, (hW.push_base 1 q).symm⟩
    · rw [hW.push_handle]
      by_cases hk : k ∈ J
      · exact Or.inr (mem_iUnion₂.2 ⟨k, hk, _, rfl⟩)
      · have h1 : r k (handle h k q) < 1 / 4 := hx k hk
        rw [hri] at h1
        obtain ⟨p, hp⟩ := (hY k).symm ▸ hρ.end_mem q.2 (h1.le.trans (by norm_num))
        exact Or.inl ⟨(⟨q.1, q.1.2.1⟩, p), by rw [← hp]; exact base_eq_handle h k q.1 p⟩

variable {U V : Fin 3 → Set X} {H : C(I × X, X)}

/-- A two-cycle is homologous to the sum of chains in the pieces of some sides and of a chain off
these pieces. -/
theorem IsSideCover.exists_split (hc : IsSideCover h U V H) {ζ : singularChain X 2}
    (hζ : singularChainBoundary X 2 ζ = 0) (J : Finset (Fin 3)) :
    ∃ (q : Fin 3 → singularChain X 2) (a : singularChain X 2) (e : singularChain X 3),
      (∀ i, q i ∈ singularChainsIn X (V i) 2) ∧
        (∀ i, singularChainBoundary X 2 (q i) ∈ singularChainsIn X (⋂ k, U k) _) ∧
        a ∈ singularChainsIn X (⋂ k ∈ J, U k) 2 ∧
        ζ = ∑ i ∈ J, q i + a + singularChainBoundary X 3 e := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨0, ζ, 0, fun i => Submodule.zero_mem _, fun i => by simp, (mem_singularChainsIn_iff _).2
      (by simp), by simp⟩
  | insert i J hi ih =>
    obtain ⟨q, a, e, hq, hdq, ha, hζe⟩ := ih
    have hda : singularChainBoundary X 2 a ∈ singularChainsIn X (⋂ k, U k) _ := by
      have h1 := congrArg (singularChainBoundary X 2) hζe
      rw [hζ, map_add, map_add, map_sum, singularChainBoundary_singularChainBoundary,
        add_zero] at h1
      rw [← neg_eq_of_add_eq_zero_right h1.symm]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => hdq i)
    have hUJ : (⋂ k, U k) ⊆ (⋂ k ∈ J, U k) ∩ U i := fun x hx =>
      ⟨mem_iInter₂.2 fun k _ => mem_iInter.1 hx k, mem_iInter.1 hx i⟩
    obtain ⟨e', -, c, hcV, a', ha', he'⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
      (V := (⋂ k ∈ J, U k) ∩ U i) (hc.isOpen_inner i)
      ((isOpen_biInter_finset fun k _ => hc.isOpen_outer k).inter (hc.isOpen_outer i))
      (singularChainsIn_mono (fun x hx => or_iff_not_imp_left.2 fun hxV =>
        ⟨hx, by_contra fun h => hxV (hc.mem_inner i x h)⟩) 2 ha)
      (Submodule.mem_sup_right (singularChainsIn_mono hUJ _ hda))
    have hdc : singularChainBoundary X 2 c ∈ singularChainsIn X (⋂ k, U k) _ := by
      have h1 : singularChainBoundary X 2 c =
          singularChainBoundary X 2 a - singularChainBoundary X 2 a' := by
        have h2 := congrArg (singularChainBoundary X 2) he'
        rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub] at h2
        rw [eq_sub_iff_add_eq]
        exact (sub_eq_zero.1 (by rw [sub_add_eq_sub_sub, ← h2])).symm
      have h2 : singularChainBoundary X 2 c ∈ singularChainsIn X ((⋂ k ∈ J, U k) ∩ U i) _ := by
        rw [h1]
        exact Submodule.sub_mem _ (singularChainsIn_mono hUJ _ hda)
          (singularChainBoundary_mem_singularChainsIn ha')
      refine singularChainsIn_mono (fun x hx => mem_iInter.2 fun k => ?_) _
        (mem_singularChainsIn_inter h2 (singularChainBoundary_mem_singularChainsIn hcV))
      rcases eq_or_ne i k with rfl | hik
      · exact hx.1.2
      · exact hc.subset i k hik hx.2
    refine ⟨update q i c, a', e + e', fun k => ?_, fun k => ?_, ?_, ?_⟩
    · rcases eq_or_ne k i with rfl | hk
      · rwa [update_self]
      · rw [update_of_ne hk]
        exact hq k
    · rcases eq_or_ne k i with rfl | hk
      · rwa [update_self]
      · rw [update_of_ne hk]
        exact hdq k
    · rwa [Finset.set_biInter_insert, inter_comm]
    · rw [Finset.sum_insert hi, update_self, Finset.sum_congr rfl fun k hk => update_of_ne
        (ne_of_mem_of_not_mem hk hi) _ _, map_add, he', hζe]
      abel

/-- The deformation starts at the identity map. -/
theorem IsSideCover.homotopySlice_zero (hc : IsSideCover h U V H) :
    homotopySlice H 0 = ContinuousMap.id X :=
  ContinuousMap.ext hc.start

/-- **Cutting a two-cycle** along the pieces of the manifold. -/
theorem IsSideCover.exists_eq_sum_add (hc : IsSideCover h U V H) {ζ : singularChain X 2}
    (hζ : singularChainBoundary X 2 ζ = 0) :
    ∃ (q : Fin 3 → singularChain X 2) (a : singularChain X 2) (e : singularChain X 3),
      (∀ i, q i ∈ singularChainsIn X (part h {i}) 2) ∧
        (∀ i, singularChainBoundary X 2 (q i) ∈ singularChainsIn X (part h ∅) _) ∧
        a ∈ singularChainsIn X (part h ∅) 2 ∧ ζ = ∑ i, q i + a + singularChainBoundary X 3 e := by
  obtain ⟨q, a, e, hq, hdq, ha, hζe⟩ := hc.exists_split hζ Finset.univ
  have h0 : ∀ x ∈ ⋂ k, U k, homotopySlice H 1 x ∈ part h ∅ := fun x hx =>
    hc.end_mem ∅ x fun k _ => mem_iInter.1 hx k
  refine ⟨fun i => singularChainPush 2 (homotopySlice H 1) (q i),
    singularChainPush 2 (homotopySlice H 1) a,
    singularChainPush 3 (homotopySlice H 1) e - prismOperator H 2 ζ, fun i => ?_, fun i => ?_, ?_,
    ?_⟩
  · exact singularChainPush_mem_singularChainsIn 2 _ (fun x hx =>
      hc.end_mem {i} x fun k hk => hc.subset i k (Ne.symm hk) hx) (hq i)
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ h0 (hdq i)
  · exact singularChainPush_mem_singularChainsIn 2 _ (fun x hx => h0 x (by simpa using hx)) ha
  · have h1 := singularChainBoundary_prismOperator_succ H 1 ζ
    rw [hζ, map_zero, sub_zero, hc.homotopySlice_zero,
      show singularChainPush (1 + 1) (ContinuousMap.id X) ζ = ζ from Finsupp.mapDomain_id] at h1
    rw [map_sub, h1, singularChainBoundary_singularChainPush, ← map_sum]
    conv_lhs => rw [← sub_sub_cancel (singularChainPush 2 (homotopySlice H 1) ζ) ζ]
    conv_lhs => enter [1]; rw [hζe]
    rw [map_add, map_add]
    abel

/-- A boundary which is a sum of chains in two open sets is a sum of cycles in them, when the sets
cover the space. -/
theorem exists_boundary_eq_add {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    {w : singularChain X 3} (hw : w ∈ singularChainsIn X (A ∪ B) 3)
    (hd : singularChainBoundary X 3 w ∈ singularChainsIn X A _ ⊔ singularChainsIn X B _) :
    ∃ a ∈ singularChainsIn X A 2, singularChainBoundary X 2 a = 0 ∧
      ∃ b ∈ singularChainsIn X B 2, singularChainBoundary X 3 w = a + b := by
  obtain ⟨e, -, a, ha, b, hb, he⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hA hB hw hd
  have h1 : singularChainBoundary X 3 w =
      singularChainBoundary X 3 a + singularChainBoundary X 3 b := by
    have h2 := congrArg (singularChainBoundary X 3) he
    rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub, sub_sub] at h2
    exact sub_eq_zero.1 h2.symm
  have h2 := singularChainBoundary_mem_singularChainsIn ha
  have h3 := singularChainBoundary_mem_singularChainsIn hb
  have h4 := singularChainBoundary_singularChainBoundary _ a
  generalize singularChainBoundary X 3 a = a' at *
  generalize singularChainBoundary X 3 b = b' at *
  exact ⟨a', h2, h4, b', h3, h1⟩

/-- **A chain in a piece which is a part of a boundary** has the boundary of a chain in the product
of the triangle and the surface. -/
theorem IsSideCover.exists_boundary_eq (hc : IsSideCover h U V H) {i : Fin 3}
    {u v : singularChain X 2} (hu : u ∈ singularChainsIn X (part h {i}) 2)
    (hv : v ∈ singularChainsIn X (part h {i}ᶜ) 2)
    (hdu : singularChainBoundary X 2 u ∈ singularChainsIn X (part h ∅) _) {w : singularChain X 3}
    (hw : singularChainBoundary X 3 w = u + v) :
    ∃ e ∈ singularChainsIn X (part h ∅) 2,
      singularChainBoundary X 2 e = singularChainBoundary X 2 u := by
  have hA : part h {i} ⊆ ⋂ k ∈ ({i}ᶜ : Set (Fin 3)), U k := fun x hx => mem_iInter₂.2 fun k hk =>
    hc.part_subset k (part_mono (singleton_subset_iff.2 (Ne.symm hk)) hx)
  obtain ⟨a, ha, hda, b, hb, hab⟩ := exists_boundary_eq_add
    (A := ⋂ k ∈ ({i}ᶜ : Set (Fin 3)), U k) (B := U i) (w := w)
    ((toFinite _).isOpen_biInter fun k _ => hc.isOpen_outer k) (hc.isOpen_outer i)
    ((mem_singularChainsIn_iff _).2 fun _ _ t => or_iff_not_imp_right.2 fun hx =>
      mem_iInter₂.2 fun k hk => hc.subset i k (Ne.symm hk) (hc.mem_inner i _ hx))
    (hw ▸ Submodule.add_mem_sup (singularChainsIn_mono hA 2 hu)
      (singularChainsIn_mono (hc.part_subset i) 2 hv))
  have h1 : u - a = b - v := sub_eq_sub_iff_add_eq_add.2
    ((hw.symm.trans hab).trans (add_comm _ _))
  have h2 : u - a ∈ singularChainsIn X (⋂ k, U k) 2 := by
    refine singularChainsIn_mono (fun x hx => mem_iInter.2 fun k => ?_) _
      (mem_singularChainsIn_inter (Submodule.sub_mem _ (singularChainsIn_mono hA 2 hu) ha)
        (h1 ▸ Submodule.sub_mem _ hb (singularChainsIn_mono (hc.part_subset i) 2 hv)))
    rcases eq_or_ne k i with rfl | hk
    · exact hx.2
    · exact mem_iInter₂.1 hx.1 k hk
  refine ⟨singularChainPush 2 (homotopySlice H 1) (u - a),
    singularChainPush_mem_singularChainsIn 2 _ (fun x hx =>
      hc.end_mem ∅ x fun k _ => mem_iInter.1 hx k) h2, ?_⟩
  rw [singularChainBoundary_singularChainPush, map_sub, hda, sub_zero]
  obtain ⟨u', hu'⟩ := hdu
  rw [← hu']
  refine (singularChainPush_comp _ _ _ _).symm.trans (congrArg (singularChainPush _ · u') ?_)
  exact ContinuousMap.ext fun x => hc.fixed 1 x x.2

end FloerAnalysis.TripleManifold
