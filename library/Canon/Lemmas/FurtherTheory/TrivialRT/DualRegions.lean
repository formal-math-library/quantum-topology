import Canon.DefectTQFT.TrivialRT.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.DualCells

/-!
# The regions of a decorated dual

The regions of the decorated dual of a complex of dimension three are dual to its vertices, and a
region consists of the chains of simplices that begin with its vertex.  The chains from a vertex to
a simplex `s` around it add up to `(-1) ^ #s`.

## Main results

* `DefectTQFT.regionWeight_dualComplex`: the factor of the insertions in the regions of a
  decorated dual.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open DualCells

section Chains

variable {α : Type*} [DecidableEq α]

open Classical in
/-- The chains of sets from the singleton of `v` to the set `s`. -/
def chainsFromTo (v : α) (s : Finset α) : Finset (Finset (Finset α)) :=
  s.powerset.powerset.filter fun c =>
    IsChain (· ⊆ ·) (c : Set (Finset α)) ∧ {v} ∈ c ∧ s ∈ c ∧ ∀ u ∈ c, v ∈ u

theorem mem_chainsFromTo {v : α} {s : Finset α} {c : Finset (Finset α)} :
    c ∈ chainsFromTo v s ↔ IsChain (· ⊆ ·) (c : Set (Finset α)) ∧ {v} ∈ c ∧ s ∈ c ∧
      (∀ u ∈ c, v ∈ u) ∧ ∀ u ∈ c, u ⊆ s := by
  simp only [chainsFromTo, mem_filter, mem_powerset]
  refine ⟨fun ⟨h, h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄, fun u hu => mem_powerset.1 (h hu)⟩,
    fun ⟨h₁, h₂, h₃, h₄, h⟩ => ⟨fun u hu => mem_powerset.2 (h u hu), h₁, h₂, h₃, h₄⟩⟩

/-- The union of such a chain is the set where it ends. -/
theorem sup_of_mem_chainsFromTo {v : α} {s : Finset α} {c : Finset (Finset α)}
    (hc : c ∈ chainsFromTo v s) : c.sup id = s := by
  obtain ⟨-, -, hs, -, hsub⟩ := mem_chainsFromTo.1 hc
  exact (Finset.sup_le fun u hu => hsub u hu).antisymm (le_sup (f := id) hs)

/-- The alternating sum over the sets between the singleton of `v` and `s` vanishes. -/
theorem sum_powerset_filter_mem {v : α} {s : Finset α} (hv : v ∈ s) (hs : s ≠ {v}) :
    ∑ u ∈ s.powerset.filter (v ∈ ·), (-1 : ℤ) ^ u.card = 0 := by
  have hne : (s.erase v).Nonempty :=
    nonempty_iff_ne_empty.2 fun h => hs (by rw [← insert_erase hv, h, insert_empty_eq])
  have hrw : s.powerset.filter (v ∈ ·) = (s.erase v).powerset.image (insert v) := by
    ext u
    simp only [mem_filter, mem_powerset, mem_image]
    refine ⟨fun ⟨hu, hvu⟩ => ⟨u.erase v, erase_subset_erase v hu, insert_erase hvu⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact ⟨insert_subset hv (hw.trans (erase_subset _ _)), mem_insert_self _ _⟩
  have hv' : ∀ w ∈ (s.erase v).powerset, v ∉ w := fun w hw h =>
    notMem_erase v s (mem_powerset.1 hw h)
  rw [hrw, sum_image fun w hw w' hw' h => by
      rw [← erase_insert (hv' w hw), ← erase_insert (hv' w' hw'), h],
    sum_congr rfl fun w hw => show (-1 : ℤ) ^ (insert v w).card = -(-1) ^ w.card by
      rw [card_insert_of_notMem (hv' w hw), pow_succ, mul_neg_one],
    sum_neg_distrib, sum_powerset_neg_one_pow_card_of_nonempty hne, neg_zero]

/-- A chain to a larger set is a chain to a smaller one and that set. -/
theorem chainsFromTo_eq {v : α} {s : Finset α} (hv : v ∈ s) (hs : s ≠ {v}) :
    chainsFromTo v s =
      (((s.powerset.filter (v ∈ ·)).erase s).biUnion (chainsFromTo v)).image (insert s) := by
  ext c
  simp only [mem_image, mem_biUnion, mem_erase, mem_filter, mem_powerset]
  constructor
  · intro hc
    obtain ⟨hchain, hvc, hsc, hmem, hsub⟩ := mem_chainsFromTo.1 hc
    obtain ⟨u, hu, hmax⟩ := (c.erase s).exists_max_image card
      ⟨{v}, mem_erase.2 ⟨hs.symm, hvc⟩⟩
    have huc := mem_of_mem_erase hu
    refine ⟨c.erase s, ⟨u, ⟨(mem_erase.1 hu).1, hsub u huc, hmem u huc⟩, mem_chainsFromTo.2
      ⟨hchain.mono (coe_subset.2 (erase_subset _ _)), mem_erase.2 ⟨hs.symm, hvc⟩, hu,
        fun w hw => hmem w (mem_of_mem_erase hw), fun w hw => ?_⟩⟩, insert_erase hsc⟩
    rcases hchain.total huc (mem_of_mem_erase hw) with h | h
    · exact (eq_of_subset_of_card_le h (hmax w hw)).ge
    · exact h
  · rintro ⟨d, ⟨u, ⟨-, hus, hvu⟩, hd⟩, rfl⟩
    obtain ⟨hchain, hvd, -, hmem, hsub⟩ := mem_chainsFromTo.1 hd
    refine mem_chainsFromTo.2 ⟨?_, mem_insert_of_mem hvd, mem_insert_self _ _, ?_, ?_⟩
    · rw [coe_insert]
      exact hchain.insert fun w hw _ => Or.inr ((hsub w hw).trans hus)
    · exact forall_mem_insert _ _ _ |>.2 ⟨hv, hmem⟩
    · exact forall_mem_insert _ _ _ |>.2 ⟨Subset.rfl, fun w hw => (hsub w hw).trans hus⟩

/-- The chains from the singleton of `v` to `s` add up to `(-1) ^ #s`. -/
theorem sum_chainsFromTo {v : α} (s : Finset α) :
    v ∈ s → ∑ c ∈ chainsFromTo v s, (-1 : ℤ) ^ c.card = (-1) ^ s.card := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro hv
    rcases eq_or_ne s {v} with rfl | hs
    · have h : chainsFromTo v {v} = {{{v}}} := by
        ext c
        rw [mem_chainsFromTo, mem_singleton]
        refine ⟨fun ⟨_, hc, _, hmem, hsub⟩ => eq_singleton_iff_unique_mem.2 ⟨hc, fun u hu =>
          (subset_singleton_iff.1 (hsub u hu)).resolve_left
            fun h => by simpa [h] using hmem u hu⟩, ?_⟩
        rintro rfl
        simp
      simp [h]
    · set T := (s.powerset.filter (v ∈ ·)).erase s with hT
      have hT' : ∀ u ∈ T, v ∈ u ∧ u ⊂ s := fun u hu => by
        obtain ⟨hne, hu⟩ := mem_erase.1 hu
        exact ⟨(mem_filter.1 hu).2, (mem_powerset.1 (mem_filter.1 hu).1).ssubset_of_ne hne⟩
      have hns : ∀ u ∈ T, ∀ d ∈ chainsFromTo v u, s ∉ d := fun u hu d hd h =>
        (hT' u hu).2.not_subset ((mem_chainsFromTo.1 hd).2.2.2.2 s h)
      have hins : ∀ d ∈ T.biUnion (chainsFromTo v), s ∉ d := fun d hd => by
        obtain ⟨u, hu, hd⟩ := mem_biUnion.1 hd
        exact hns u hu d hd
      rw [chainsFromTo_eq hv hs, ← hT, sum_image fun d hd d' hd' h => by
          rw [← erase_insert (hins d hd), ← erase_insert (hins d' hd'), h],
        sum_biUnion fun u _ u' _ hne => disjoint_left.2 fun d hd hd' => hne <| by
          rw [← sup_of_mem_chainsFromTo hd, sup_of_mem_chainsFromTo hd'],
        sum_congr rfl fun u hu => show _ = -(-1 : ℤ) ^ u.card by
          rw [← ih u (hT' u hu).2 (hT' u hu).1, ← sum_neg_distrib]
          exact sum_congr rfl fun d hd => by
            rw [card_insert_of_notMem (hns u hu d hd), pow_succ, mul_neg_one],
        sum_neg_distrib, hT,
        sum_erase_eq_sub (mem_filter.2 ⟨mem_powerset.2 Subset.rfl, hv⟩),
        sum_powerset_filter_mem hv hs, zero_sub, neg_neg]

end Chains

section Regions

variable {k : Type u} [Field k] {N : ℕ} (K : PreAbstractSimplicialComplex (Fin N))

open Classical in
/-- The chains in the regions of a dual: those that begin with the singleton of a vertex. -/
def regionChains : Finset (Finset (Finset (Fin N))) :=
  univ.biUnion fun v => (univ.filter fun s => s ∈ K.faces ∧ v ∈ s).biUnion (chainsFromTo v)

theorem mem_regionChains {c : Finset (Finset (Fin N))} :
    c ∈ regionChains K ↔ c ∈ (barycentricSubdivision K).faces ∧ (dualCell c).card = 1 := by
  classical
  simp only [regionChains, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, s, ⟨hs, -⟩, hc⟩
    obtain ⟨hchain, hvc, -, hmem, hsub⟩ := mem_chainsFromTo.1 hc
    have hface : c ∈ (barycentricSubdivision K).faces :=
      ⟨⟨_, hvc⟩, fun u hu => (K.isRelLowerSet_faces hs).2 (hsub u hu) ⟨v, hmem u hu⟩, hchain⟩
    refine ⟨hface, ?_⟩
    rw [dualCell_eq _ hface hvc fun u hu => singleton_subset_iff.2 (hmem u hu), card_singleton]
  · rintro ⟨hc, h1⟩
    obtain ⟨v, hv⟩ := card_eq_one.1 h1
    obtain ⟨hd, hle⟩ := dualCell_mem_subset _ hc
    obtain ⟨s, hs, hmax⟩ := c.exists_max_image card hc.1
    rw [hv] at hd hle
    refine ⟨v, s, ⟨hc.2.1 s hs, singleton_subset_iff.1 (hle s hs)⟩, mem_chainsFromTo.2
      ⟨hc.2.2, hd, hs, fun u hu => singleton_subset_iff.1 (hle u hu), fun u hu => ?_⟩⟩
    rcases hc.2.2.total hs hu with h | h
    · exact (eq_of_subset_of_card_le h (hmax u hu)).ge
    · exact h

open Classical in
/-- A weight on faces, summed with signs over the chains in the regions, is summed with signs over
the stars of the vertices. -/
theorem sum_regionChains (w : Finset (Fin N) → ℤ) :
    ∑ c ∈ regionChains K, (-1 : ℤ) ^ c.card * w (c.sup id) =
      ∑ v : Fin N, ∑ s with s ∈ K.faces ∧ v ∈ s, (-1 : ℤ) ^ s.card * w s := by
  rw [regionChains, sum_biUnion fun v _ v' _ hne => disjoint_left.2 fun c hc hc' => hne <| by
    obtain ⟨s, -, hs⟩ := mem_biUnion.1 hc
    obtain ⟨s', -, hs'⟩ := mem_biUnion.1 hc'
    exact mem_singleton.1
      ((mem_chainsFromTo.1 hs).2.2.2.1 _ (mem_chainsFromTo.1 hs').2.1)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_biUnion fun s _ s' _ hne => disjoint_left.2 fun c hc hc' => hne <|
    (sup_of_mem_chainsFromTo hc).symm.trans (sup_of_mem_chainsFromTo hc')]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_congr rfl fun c hc => by rw [sup_of_mem_chainsFromTo hc], ← sum_mul,
    sum_chainsFromTo s (mem_filter.1 hs).2.2]

open Classical in
/-- The factor of the insertions in the regions of a decorated dual, for weights read off from the
greatest members of the chains. -/
theorem regionWeight_dualComplex {sgn : Finset (Fin N) → ℤˣ}
    {A : OrbifoldLabels (trivialRTData k)} {φ : kˣ}
    (hA : (A.label 2 : trivialRTLabel k 3) = ULift.up φ) (hK : ∀ s ∈ K.faces, s.card ≤ 4)
    {M M' : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} (w : Finset (Fin N) → ℤ)
    (hw : ∀ c ∈ (barycentricSubdivision K).faces, ∀ m ∈ c, (∀ s ∈ c, s ⊆ m) →
      simplexWeight M M' fi fo (chainCell c) = w m)
    (g : GraphChoices (A.dualComplex 0 K sgn)) :
    g.regionWeight M M' fi fo =
      ((φ ^ (∑ v : Fin N, ∑ s with s ∈ K.faces ∧ v ∈ s, (-1 : ℤ) ^ s.card * w s) : kˣ) : k) := by
  have hstratum : ∀ ε, A.stratum 1 ε = regionLabel φ := fun ε => by
    rw [OrbifoldLabels.stratum, dif_pos (by norm_num : 1 ≤ 3), dif_pos one_pos]
    exact congrArg (Sigma.mk _) hA
  have hlab : ∀ d ∈ regionChains K,
      (A.dualComplex 0 K sgn).label (chainCell d) = some (regionLabel φ) := fun d hd => by
    obtain ⟨hd, h1⟩ := (mem_regionChains K).1 hd
    rw [label_chainCell _ _ A hd fun s hs => hK s (hd.2.1 s hs), h1, hstratum]
    rfl
  let e : regionChains K →
      {p : Finset ℕ × kˣ // (A.dualComplex 0 K sgn).label p.1 = some (regionLabel p.2)} :=
    fun d => ⟨(chainCell d.1, φ), hlab d.1 d.2⟩
  have he : Function.Bijective e := by
    refine ⟨fun d d' h => Subtype.ext ?_, fun ⟨⟨u, φ'⟩, hu⟩ => ?_⟩
    · have h' : chainCell d.1 = chainCell d'.1 := congrArg (fun p => p.1.1) h
      rw [← chainOf_chainCell d.1, h', chainOf_chainCell]
    · obtain ⟨d, rfl, hd, hcard, hx⟩ := exists_chainCell _ _ A hu
      have hpos : 0 < (dualCell d).card :=
        card_pos.2 (K.isRelLowerSet_faces (hd.2.1 _ (dualCell_mem_subset _ hd).1)).1
      have h1 : (dualCell d).card = 1 := by
        have h := congrArg (fun x : Σ i, (trivialRTData k).Label i => (x.1 : ℕ)) hx
        rw [stratum_fst A hpos (hcard _ (dualCell_mem_subset _ hd).1)] at h
        have : (3 : ℕ) = 4 - (dualCell d).card := h
        omega
      refine ⟨⟨d, (mem_regionChains K).2 ⟨hd, h1⟩⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      rw [h1, hstratum] at hx
      exact (ULift.up.injEq .. ▸ eq_of_heq (Sigma.mk.inj hx).2 : φ' = φ).symm
  unfold GraphChoices.regionWeight
  refine (finprod_eq_of_bijective e he fun _ => rfl).symm.trans ?_
  rw [finprod_eq_prod_of_fintype, ← sum_regionChains, ← sum_coe_sort]
  have hexp : ∀ d : regionChains K, (-1 : ℤ) ^ (e d).1.1.card *
      simplexWeight M M' fi fo (e d).1.1 = (-1 : ℤ) ^ d.1.card * w (d.1.sup id) := fun d => by
    obtain ⟨hd, -⟩ := (mem_regionChains K).1 d.2
    obtain ⟨s, hs, hmax⟩ := d.1.exists_max_image card hd.1
    have hle : ∀ u ∈ d.1, u ⊆ s := fun u hu => by
      rcases hd.2.2.total hs hu with h | h
      exacts [(eq_of_subset_of_card_le h (hmax u hu)).ge, h]
    rw [show d.1.sup id = s from (Finset.sup_le hle).antisymm (le_sup (f := id) hs)]
    exact congrArg₂ (fun (i : ℕ) w => (-1 : ℤ) ^ i * w) (card_chainCell d.1) (hw _ hd s hs hle)
  simp only [← hexp]
  refine (map_prod (Units.coeHom k) _ _).symm.trans (congrArg Units.val ?_)
  generalize (univ : Finset (regionChains K)) = l
  induction l using Finset.cons_induction with
  | empty => simp
  | cons d l hd ih => rw [prod_cons, sum_cons, zpow_add, ih]

end Regions

end DefectTQFT
