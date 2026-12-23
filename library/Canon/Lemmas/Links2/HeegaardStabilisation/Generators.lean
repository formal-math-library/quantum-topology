/-
The points of a generator on the circles of a diagram and of its stabilisation.
-/
import Canon.Lemmas.SymmetricProduct.Basic
import Canon.Published2.HeegaardStabilisation

/-!
# Generators of a stabilisation

A generator of a pointed Heegaard diagram is a tuple with one point on every circle of each family.
So the generators of a stabilisation are those of the old diagram with the crossing of the two new
circles added.

## Main results

* `Published2.HeegaardStabilisation.mem_torus_iff`: a tuple is on the torus of disjoint sets exactly
  when every set contains one of its points.
* `Published2.HeegaardStabilisation.IsSumMap.exists_crossing`: the crossing of the new circles.
* `Published2.HeegaardStabilisation.IsSumMap.mem_of_cons`, `IsSumMap.exists_cons_eq`,
  `IsSumMap.eq_of_cons_eq`: the generators.
-/

open Set Function FloerAnalysis HeegaardFloer

namespace Published2.HeegaardStabilisation

open SymmetricProductSpace (points)

section Torus

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d d' : ℕ}

/-- A tuple of `d` points is on the torus of `d` disjoint sets exactly when each set contains one of
its points. -/
theorem mem_torus_iff {γ : Fin d → Set S} (hγ : Pairwise (Disjoint on γ))
    {s : SymmetricProductSpace S d} : s ∈ torus γ ↔ ∀ i, ∃ u ∈ points s, u ∈ γ i := by
  constructor
  · rintro ⟨p, hp, rfl⟩ i
    exact ⟨p i, SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩, hp i⟩
  · intro h
    choose p hp hpγ using h
    have hinj : Injective p := fun i j hij => by
      by_contra hne
      exact disjoint_left.1 (hγ hne) (hpγ i) (hij ▸ hpγ j)
    refine ⟨p, hpγ, SymmetricProductSpace.ext ?_⟩
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset ?_).2 fun u hu => ?_) ?_
    · rw [SymmetricProductSpace.points_mk]
      exact Multiset.coe_nodup.2 (List.nodup_ofFn.2 hinj)
    · obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hu
      exact hp i
    · rw [SymmetricProductSpace.card_points, SymmetricProductSpace.card_points]

variable {γ : Fin d → Set S} {γ' : Fin d' → Set S'} {N : Set S'} {f : OpenPartialHomeomorph S S'}

/-- Adding a point of the new set to a tuple on the old torus gives one on the new torus. -/
theorem mem_torus_of_cons (hγ' : Pairwise (Disjoint on γ'))
    (h : range γ' = insert N (range fun i => f '' γ i)) {s : SymmetricProductSpace S d}
    (hs : s ∈ torus γ) {c : S'} (hc : c ∈ N) {s' : SymmetricProductSpace S' d'}
    (hs' : points s' = c ::ₘ (points s).map f) : s' ∈ torus γ' := by
  refine (mem_torus_iff hγ').2 fun i => ?_
  rw [hs']
  obtain hi | ⟨j, hj⟩ : γ' i ∈ insert N (range fun i => f '' γ i) := h ▸ mem_range_self i
  · exact ⟨c, Multiset.mem_cons_self _ _, hi ▸ hc⟩
  · obtain ⟨p, hp, rfl⟩ := hs
    exact ⟨f (p j), Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem f
      (SymmetricProductSpace.mem_points_mk.2 ⟨j, rfl⟩)), hj ▸ mem_image_of_mem f (hp j)⟩

/-- A tuple on the new torus has one point in the new set, and its other points come from the old
surface. -/
theorem exists_cons_eq_of_mem_torus (hγ' : Pairwise (Disjoint on γ')) (hγ : ∀ i, γ i ⊆ f.source)
    (h : range γ' = insert N (range fun i => f '' γ i)) {s' : SymmetricProductSpace S' d'}
    (hs' : s' ∈ torus γ') : ∃ u ∈ N, ∃ r, points s' = u ::ₘ r ∧ ∀ v ∈ r, v ∈ f.target := by
  obtain ⟨p, hp, rfl⟩ := hs'
  obtain ⟨a, rfl⟩ : N ∈ range γ' := h ▸ mem_insert _ _
  have hinj : Injective p := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hγ' hne) (hp i) (hij ▸ hp j)
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem
    (SymmetricProductSpace.mem_points_mk.2 ⟨a, rfl⟩ : p a ∈ points (SymmetricProductSpace.mk p))
  refine ⟨p a, hp a, r, hr, fun v hv => ?_⟩
  have hnd : (p a ::ₘ r).Nodup := by
    rw [← hr, SymmetricProductSpace.points_mk]
    exact Multiset.coe_nodup.2 (List.nodup_ofFn.2 hinj)
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hr ▸ Multiset.mem_cons_of_mem hv)
  have hk : k ≠ a := fun hk => (Multiset.nodup_cons.1 hnd).1 (hk ▸ hv)
  obtain hi | ⟨j, hj⟩ : γ' k ∈ insert (γ' a) (range fun i => f '' γ i) := h ▸ mem_range_self k
  · exact absurd (hi ▸ hp k) (disjoint_left.1 (hγ' hk) (hp k))
  · obtain ⟨u, hu, hu'⟩ := (show f '' γ j = γ' k from hj) ▸ hp k
    exact hu' ▸ f.map_source (hγ j hu)

/-- The new family has one more member than the old one. -/
theorem card_eq_of_range_eq (hγ' : Pairwise (Disjoint on γ')) (hne' : ∀ i, (γ' i).Nonempty)
    (hγ : Pairwise (Disjoint on γ)) (hne : ∀ i, (γ i).Nonempty) (hs : ∀ i, γ i ⊆ f.source)
    (hN : Disjoint N f.target) (hN' : N.Nonempty)
    (h : range γ' = insert N (range fun i => f '' γ i)) : d' = d + 1 := by
  have hinj' : Injective γ' := fun i j hij => by
    by_contra hne
    exact (hne' i).ne_empty (disjoint_self.1 (by simpa [Function.onFun, hij] using hγ' hne))
  have hinj : Injective fun i => f '' γ i := fun i j hij => by
    by_contra hij'
    obtain ⟨u, hu⟩ := hne i
    obtain ⟨v, hv, hvu⟩ := (show f '' γ i = f '' γ j from hij) ▸ mem_image_of_mem f hu
    exact disjoint_left.1 (hγ hij') hu (f.injOn (hs j hv) (hs i hu) hvu ▸ hv)
  have hnot : N ∉ range fun i => f '' γ i := by
    rintro ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := hN'
    obtain ⟨v, hv, rfl⟩ := hu
    exact disjoint_left.1 hN ⟨v, hv, rfl⟩ (f.map_source (hs i hv))
  have h1 := congrArg Set.ncard h
  rwa [Set.ncard_insert_of_notMem hnot (Set.finite_range _), ← image_univ, ← image_univ,
    Set.ncard_image_of_injective _ hinj', Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Set.ncard_univ, Nat.card_fin, Nat.card_fin] at h1

end Torus

variable {D : PointedDiagram} {z : Set D.Surface} {D' : PointedDiagram} {z' : Set D'.Surface}
  {p : D.Surface} {f : OpenPartialHomeomorph D.Surface D'.Surface}

namespace IsSumMap

theorem lower_subset (hf : IsSumMap D z D' z' p f) (i : Fin D.d) : range (D.lower i) ⊆ f.source :=
  fun _ hu => hf.source_eq ▸ fun h => hf.notMem (.inl (.inl (.inl (mem_iUnion.2 ⟨i, h ▸ hu⟩))))

theorem upper_subset (hf : IsSumMap D z D' z' p f) (i : Fin D.d) : range (D.upper i) ⊆ f.source :=
  fun _ hu => hf.source_eq ▸ fun h => hf.notMem (.inl (.inl (.inr (mem_iUnion.2 ⟨i, h ▸ hu⟩))))

/-- The two new circles, which meet in one point, and the families of circles. -/
theorem exists_new (hf : IsSumMap D z D' z' p f) : ∃ (A B : Set D'.Surface) (c : D'.Surface),
    A ∩ B = {c} ∧ f.target = (A ∪ B)ᶜ ∧
      range (range ∘ D'.lower) = insert A (range fun i => f '' (range ∘ D.lower) i) ∧
      range (range ∘ D'.upper) = insert B (range fun i => f '' (range ∘ D.upper) i) := by
  obtain ⟨a, b, ⟨c, hc⟩, ht, hl, hu⟩ := hf.exists_circles
  simp only [fun i => range_comp f (D.lower i)] at hl
  simp only [fun i => range_comp f (D.upper i)] at hu
  exact ⟨_, _, c, hc, ht, hl, hu⟩

/-- A stabilisation has one circle more in each family. -/
theorem d_eq (hf : IsSumMap D z D' z' p f) : D'.d = D.d + 1 := by
  obtain ⟨A, B, c, hc, ht, hl, -⟩ := hf.exists_new
  exact card_eq_of_range_eq D'.lower_disjoint (fun _ => range_nonempty _) D.lower_disjoint
    (fun _ => range_nonempty _) hf.lower_subset
    (ht ▸ disjoint_compl_right_iff_subset.2 subset_union_left)
    ⟨c, (hc.symm.subset rfl).1⟩ hl

/-- The crossing of the new circles is the only common point of a lower and an upper circle that
does not come from the old surface. -/
theorem inter_diff_eq (hf : IsSumMap D z D' z' p f) {A B : Set D'.Surface} (ht : f.target = (A ∪ B)ᶜ)
    (hl : range (range ∘ D'.lower) = insert A (range fun i => f '' (range ∘ D.lower) i))
    (hu : range (range ∘ D'.upper) = insert B (range fun i => f '' (range ∘ D.upper) i)) :
    ((⋃ i, range (D'.lower i)) ∩ ⋃ i, range (D'.upper i)) \ f.target = A ∩ B := by
  have hlow : ⋃ i, range (D'.lower i) = A ∪ ⋃ i, f '' range (D.lower i) := by
    simpa [sUnion_range] using congrArg sUnion hl
  have hupp : ⋃ i, range (D'.upper i) = B ∪ ⋃ i, f '' range (D.upper i) := by
    simpa [sUnion_range] using congrArg sUnion hu
  have hl' : ⋃ i, f '' range (D.lower i) ⊆ f.target := iUnion_subset fun i =>
    image_subset_iff.2 fun u hu => f.map_source (hf.lower_subset i hu)
  have hu' : ⋃ i, f '' range (D.upper i) ⊆ f.target := iUnion_subset fun i =>
    image_subset_iff.2 fun u hu => f.map_source (hf.upper_subset i hu)
  rw [hlow, hupp]
  ext v
  constructor
  · rintro ⟨⟨h1 | h1, h2 | h2⟩, hv⟩
    exacts [⟨h1, h2⟩, absurd (hu' h2) hv, absurd (hl' h1) hv, absurd (hl' h1) hv]
  · exact fun h => ⟨⟨.inl h.1, .inl h.2⟩, fun hv => (ht ▸ hv : v ∈ (A ∪ B)ᶜ) (.inl h.1)⟩

/-- There is one such point. -/
theorem exists_crossing (hf : IsSumMap D z D' z' p f) :
    ∃ c, ((⋃ i, range (D'.lower i)) ∩ ⋃ i, range (D'.upper i)) \ f.target = {c} := by
  obtain ⟨A, B, c, hc, ht, hl, hu⟩ := hf.exists_new
  exact ⟨c, (hf.inter_diff_eq ht hl hu).trans hc⟩

variable {c : D'.Surface}

/-- A generator with the crossing is a generator of the stabilisation. -/
theorem mem_of_cons (hf : IsSumMap D z D' z' p f)
    (hc : ((⋃ i, range (D'.lower i)) ∩ ⋃ i, range (D'.upper i)) \ f.target = {c}) (x : D.Generator)
    {s' : SymmetricProductSpace D'.Surface D'.d} (hs' : points s' = c ::ₘ (points x.1).map f) :
    s' ∈ torus (range ∘ D'.lower) ∩ torus (range ∘ D'.upper) := by
  obtain ⟨A, B, c', hc', ht, hl, hu⟩ := hf.exists_new
  have h : c ∈ A ∩ B := hf.inter_diff_eq ht hl hu ▸ hc.symm.subset rfl
  exact ⟨mem_torus_of_cons D'.lower_disjoint hl x.2.1 h.1 hs',
    mem_torus_of_cons D'.upper_disjoint hu x.2.2 h.2 hs'⟩

/-- Every generator of the stabilisation is one with the crossing. -/
theorem exists_cons_eq (hf : IsSumMap D z D' z' p f)
    (hc : ((⋃ i, range (D'.lower i)) ∩ ⋃ i, range (D'.upper i)) \ f.target = {c})
    (x' : D'.Generator) : ∃ x : D.Generator, points x'.1 = c ::ₘ (points x.1).map f := by
  obtain ⟨A, B, c', hc', ht, hl, hu⟩ := hf.exists_new
  have hcAB : A ∩ B = {c} := (hf.inter_diff_eq ht hl hu).symm.trans hc
  obtain ⟨u, huA, r, hr, hrt⟩ :=
    exists_cons_eq_of_mem_torus D'.lower_disjoint hf.lower_subset hl x'.2.1
  obtain ⟨v, hvB, r', hr', hrt'⟩ :=
    exists_cons_eq_of_mem_torus D'.upper_disjoint hf.upper_subset hu x'.2.2
  have hA : u ∉ f.target := fun h => (ht ▸ h : u ∈ (A ∪ B)ᶜ) (.inl huA)
  obtain rfl : u = v := (Multiset.mem_cons.1 (hr' ▸ hr ▸ Multiset.mem_cons_self u r)).resolve_right
    fun h => hA (hrt' u h)
  obtain rfl : u = c := hcAB.subset ⟨huA, hvB⟩
  have hfr : (r.map f.symm).map f = r := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun w hw => f.right_inv (hrt w hw)).trans (Multiset.map_id' r)
  have hcard : Multiset.card (r.map f.symm) = D.d := by
    have h := SymmetricProductSpace.card_points x'.1
    rw [hr, Multiset.card_cons, hf.d_eq] at h
    rw [Multiset.card_map]
    exact Nat.succ_injective h
  have hold {γ : Fin D.d → Circle → D.Surface} (hγ : ∀ i, range (γ i) ⊆ f.source)
      (hd : Pairwise (Disjoint on range ∘ γ)) (h : ∀ i, ∃ w ∈ points x'.1, w ∈ f '' range (γ i)) :
      (⟨r.map f.symm, hcard⟩ : Sym D.Surface D.d) ∈ torus (range ∘ γ) :=
    (mem_torus_iff hd).2 fun i => by
      obtain ⟨_, hw, w, hwi, rfl⟩ := h i
      have hw' : f w ∈ r := (Multiset.mem_cons.1 (hr ▸ hw)).resolve_left
        fun (h : f w = u) => hA (h ▸ f.map_source (hγ i hwi))
      exact ⟨w, Multiset.mem_map.2 ⟨f w, hw', f.left_inv (hγ i hwi)⟩, hwi⟩
  have hon {γ : Fin D.d → Circle → D.Surface} {γ' : Fin D'.d → Circle → D'.Surface} {N : Set D'.Surface}
      (h : range (range ∘ γ') = insert N (range fun i => f '' (range ∘ γ) i))
      (hx : x'.1 ∈ torus (range ∘ γ')) (i : Fin D.d) : ∃ w ∈ points x'.1, w ∈ f '' range (γ i) := by
    obtain ⟨j, hj⟩ : f '' range (γ i) ∈ range (range ∘ γ') := h ▸ .inr ⟨i, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hx
    exact ⟨p j, hpx ▸ SymmetricProductSpace.mem_points_mk.2 ⟨j, rfl⟩, hj ▸ hp j⟩
  exact ⟨⟨_, hold hf.lower_subset D.lower_disjoint (hon hl x'.2.1),
    hold hf.upper_subset D.upper_disjoint (hon hu x'.2.2)⟩, hr.trans (congrArg (u ::ₘ ·) hfr.symm)⟩

/-- A generator is determined by the generator of the stabilisation. -/
theorem eq_of_cons_eq (hf : IsSumMap D z D' z' p f) {x y : D.Generator}
    (h : c ::ₘ (points x.1).map f = c ::ₘ (points y.1).map f) : x = y := by
  have hsymm (x : D.Generator) : ((points x.1).map f).map f.symm = points x.1 := by
    obtain ⟨q, hq, hqx⟩ := x.2.1
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun u hu => ?_).trans (Multiset.map_id' _)
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hqx ▸ hu)
    exact f.left_inv (hf.lower_subset k (hq k))
  exact Subtype.ext (SymmetricProductSpace.ext
    ((hsymm x).symm.trans ((congrArg (Multiset.map f.symm) ((Multiset.cons_inj_right c).1 h)).trans
      (hsymm y))))

end IsSumMap

end Published2.HeegaardStabilisation
