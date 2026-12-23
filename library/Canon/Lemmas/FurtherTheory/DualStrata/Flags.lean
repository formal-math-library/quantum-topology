import Canon.Lemmas.DefectTQFT.Orbifold.CycleSigns
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts

/-!
# Labels and orientations along the flags of a simplex

Let `g` list the vertices of a top simplex, the first `j + 1` of them in increasing order.  The
barycentres of the sets of the first `j + 1`, `j + 2`, … vertices span a piece of the stratum dual
to the simplex on the first `j + 1`.  Its label is that of the stratum, and its orientation is
that of the listing, up to the sign of moving the stratum in front of the simplex.

## Main definitions

* `FurtherTheory.DualStrata.flag g j`: the numbers of these barycentres.

## Main results

* `FurtherTheory.DualStrata.label_flag`, `FurtherTheory.DualStrata.orient_flag`
* `FurtherTheory.DualStrata.orient_simplex`: for a simplex of a triangulation, with the vertices
  listed by a permutation.
-/

noncomputable section

open Finset DefectTQFT

namespace FurtherTheory.DualStrata

universe u

variable {N k : ℕ}

/-- A larger set has a larger number. -/
theorem barycentreNumber_lt {s t : Finset (Fin N)} (h : s ⊂ t) :
    barycentreNumber s < barycentreNumber t := by
  obtain ⟨x, hx, hxs⟩ := exists_of_ssubset h
  exact sum_lt_sum_of_subset h.subset hx hxs (by positivity) fun _ _ _ => Nat.zero_le _

/-- The first vertices of a listing, up to the place `i`. -/
def initial (g : Fin k → Fin N) (i : Fin k) : Finset (Fin N) :=
  (Iic i).image g

theorem initial_mono (g : Fin k → Fin N) {i i' : Fin k} (h : i ≤ i') :
    initial g i ⊆ initial g i' :=
  image_subset_image (Iic_subset_Iic.2 h)

/-- The numbers of the barycentres of the first vertices, from the place `j` on. -/
def flag (g : Fin k → Fin N) (j : Fin k) : Finset ℕ :=
  (Ici j).image fun i => barycentreNumber (initial g i)

theorem chainOf_flag (g : Fin k → Fin N) (j : Fin k) :
    chainOf N (flag g j) = (Ici j).image (initial g) := by
  rw [chainOf, flag, image_image]
  exact image_congr fun i _ => vertexSetOf_barycentreNumber _

/-- The flag lies on the dual of the simplex on the first vertices. -/
theorem dualCell_flag (g : Fin k → Fin N) (j : Fin k) :
    dualCell (chainOf N (flag g j)) = initial g j := by
  rw [chainOf_flag, dualCell, dif_pos (nonempty_Ici.image _)]
  refine le_antisymm (inf'_le id (mem_image_of_mem _ (mem_Ici.2 le_rfl))) (le_inf' _ _ ?_)
  rintro _ hs
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
  exact initial_mono g (mem_Ici.1 hi)

/-- At the last place the flag is the middle of the simplex. -/
theorem flag_last (g : Fin (k + 1) → Fin N) :
    flag g (Fin.last k) = {barycentreNumber (univ.image g)} := by
  rw [flag, show Ici (Fin.last k) = {Fin.last k} by ext i; simp [Fin.last_le_iff],
    image_singleton, initial, show Iic (Fin.last k) = univ by ext i; simp [Fin.le_last]]

/-- The places up to `j` and those after it. -/
theorem mem_take_places {i j : Fin k} : i ∈ (List.finRange k).take (j + 1) ↔ i ≤ j := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.getElem_finRange]
    exact Fin.mk_le_mk.2 (by simp at ha; omega)
  · exact fun h => ⟨i, by simp; omega, by rw [List.getElem_finRange]; rfl⟩

theorem mem_drop_places {i j : Fin k} : i ∈ (List.finRange k).drop j ↔ j ≤ i := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.getElem_finRange]
    exact Fin.mk_le_mk.2 (Nat.le_add_right _ _)
  · exact fun h => ⟨i - j, by simp; omega, by
      rw [List.getElem_finRange]; exact Fin.ext (Nat.add_sub_of_le h)⟩

theorem drop_places (j : Fin k) :
    (List.finRange k).drop j = j :: (List.finRange k).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange]
  rfl

variable {g : Fin k → Fin N} (hg : Function.Injective g)

include hg

theorem card_initial (i : Fin k) : (initial g i).card = i + 1 := by
  rw [initial, card_image_of_injective _ hg, Fin.card_Iic]

theorem initial_ssubset {i i' : Fin k} (h : i < i') : initial g i ⊂ initial g i' := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨initial_mono g h.le, fun e => ?_⟩
  have := congrArg card e
  rw [card_initial hg, card_initial hg] at this
  omega

theorem initial_sdiff {i i' : Fin k} (h : (i' : ℕ) = i + 1) :
    initial g i' \ initial g i = {g i'} := by
  ext x
  simp only [initial, mem_sdiff, mem_image, mem_Iic, mem_singleton]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hn⟩
    refine congrArg g (Fin.ext ?_)
    by_contra hne
    exact hn ⟨a, by omega, rfl⟩
  · rintro rfl
    exact ⟨⟨i', le_rfl, rfl⟩, fun ⟨a, ha, e⟩ => by rw [hg e] at ha; omega⟩

/-- Along the flag the vertices appear in the order of the listing. -/
theorem flagList_initial (i : Fin k) (l : List (Fin k))
    (hl : (i :: l).IsChain fun a b : Fin k => (b : ℕ) = a + 1) :
    flagList (initial g i) (l.map (initial g)) = l.map g := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h, h'⟩ := List.isChain_cons_cons.1 hl
    rw [List.map_cons, flagList, initial_sdiff hg h, sort_singleton, ih a h']
    rfl

/-- The numbers of the flag in increasing order. -/
theorem sort_flag (j : Fin k) :
    (flag g j).sort (· ≤ ·) =
      ((List.finRange k).drop j).map fun i => barycentreNumber (initial g i) := by
  have hp : (((List.finRange k).drop j).map
      fun i => barycentreNumber (initial g i)).Pairwise (· < ·) :=
    List.pairwise_map.2 (((List.pairwise_lt_finRange k).drop).imp
      fun h => barycentreNumber_lt (initial_ssubset hg h))
  rw [← (List.toFinset_sort (r := (· ≤ ·)) hp.nodup).2 (hp.imp le_of_lt)]
  congr 1
  ext x
  simp only [flag, mem_image, mem_Ici, List.mem_toFinset, List.mem_map, mem_drop_places]

omit hg in
/-- The first vertices in increasing order are the first part of the listing. -/
theorem sort_initial {j : Fin k} (hj : StrictMonoOn g (Set.Iic j)) :
    (initial g j).sort (· ≤ ·) = ((List.finRange k).take (j + 1)).map g := by
  have hp : (((List.finRange k).take (j + 1)).map g).Pairwise (· < ·) :=
    List.pairwise_map.2 (((List.pairwise_lt_finRange k).take).imp_of_mem fun ha hb h =>
      hj (mem_take_places.1 ha) (mem_take_places.1 hb) h)
  rw [← (List.toFinset_sort (r := (· ≤ ·)) hp.nodup).2 (hp.imp le_of_lt)]
  congr 1
  ext x
  simp only [initial, mem_image, mem_Iic, List.mem_toFinset, List.mem_map, mem_take_places]

variable {n c : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)
  {K : PreAbstractSimplicialComplex (Fin N)} {σ : Finset (Fin N) → ℤˣ}

/-- **The label of a piece of the stratum dual to the simplex on the first vertices.** -/
theorem label_flag (hK : univ.image g ∈ K.faces) (hc : k + c ≤ n + 1) (j : Fin k) :
    (A.dualComplex c K σ).label (flag g j) = some (A.stratum (j + 1) (σ (initial g j))) := by
  show OrbifoldLabels.dualLabel _ c K σ _ = _
  rw [OrbifoldLabels.dualLabel, if_pos, dualCell_flag, card_initial hg]
  have hmem : ∀ s ∈ chainOf N (flag g j), ∃ i, initial g i = s := fun s hs => by
    obtain ⟨i, -, h⟩ := mem_image.1 (chainOf_flag g j ▸ hs)
    exact ⟨i, h⟩
  refine ⟨⟨fun x hx => ?_, ?_, fun s hs => ?_, ?_⟩, fun s hs => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rw [vertexSetOf_barycentreNumber]
  · rw [chainOf_flag]
    exact nonempty_Ici.image _
  · obtain ⟨i, rfl⟩ := hmem s hs
    exact (K.isRelLowerSet_faces hK).2 (image_subset_image (subset_univ _)) (nonempty_Iic.image g)
  · rintro s hs s' hs' -
    obtain ⟨i, rfl⟩ := hmem s hs
    obtain ⟨i', rfl⟩ := hmem s' hs'
    exact (le_total i i').imp (initial_mono g) (initial_mono g)
  · obtain ⟨i, rfl⟩ := hmem s hs
    rw [card_initial hg]
    omega

omit hg in
/-- The label of the middle of a simplex. -/
theorem label_singleton {s : Finset (Fin N)} (hs : s ∈ K.faces) (hc : s.card + c ≤ n + 1) :
    (A.dualComplex c K σ).label {barycentreNumber s} = some (A.stratum s.card (σ s)) := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_one.2 (K.isRelLowerSet_faces hs).1.card_pos
  have h := label_flag (s.orderEmbOfFin hp).injective A (c := c) (K := K) (σ := σ)
    (by rwa [image_orderEmbOfFin_univ]) (by omega) (Fin.last p)
  rwa [← dualCell_flag, flag_last, image_orderEmbOfFin_univ, Fin.val_last, ← hp,
    show dualCell (chainOf N {barycentreNumber s}) = s by
      simp [chainOf, vertexSetOf_barycentreNumber, dualCell]] at h

/-- **The orientation of a piece of the stratum dual to the simplex on the first vertices**, these
being listed in increasing order. -/
theorem orient_flag (hK : univ.image g ∈ K.faces) (hc : k + c = n + 1) (j : Fin k)
    (hj : StrictMonoOn g (Set.Iic j)) :
    (A.dualComplex c K σ).orient (flag g j) = (-1) ^ (c * (n + 1 - j)) *
      ((-1) ^ ((j : ℕ) * (k - 1 - j)) * (σ (univ.image g) * (-1) ^ inversions (List.ofFn g))) := by
  classical
  have htop : (A.dualComplex c K σ).IsTop (flag g j) := by
    refine ⟨_, label_flag hg A hK hc.le j, ?_⟩
    have hcard : (flag g j).card = k - j := by
      rw [← length_sort (· ≤ ·), sort_flag hg, List.length_map, List.length_drop,
        List.length_finRange]
    rw [hcard]
    unfold OrbifoldLabels.stratum
    split_ifs with h₁
    · simp only [Fin.val_succ]
      omega
    all_goals
      show _ = 0 + 1
      omega
  refine (if_pos htop).trans ?_
  have hchain : ((List.finRange k).drop j).IsChain fun a b : Fin k => (b : ℕ) = a + 1 :=
    List.IsChain.drop (R := fun a b : Fin k => (b : ℕ) = a + 1)
      (List.isChain_iff_getElem.2 fun i hi => by
        rw [List.getElem_finRange, List.getElem_finRange]
        rfl) _
  have hmap : ((List.finRange k).drop j).map
      (vertexSetOf N ∘ fun i => barycentreNumber (initial g i)) =
        initial g j :: ((List.finRange k).drop (j + 1)).map (initial g) := by
    rw [drop_places, List.map_cons]
    simp [Function.comp_def, vertexSetOf_barycentreNumber]
  rw [dualCell_flag, card_initial hg, sort_flag hg, List.map_map, hmap, dualOrientation, flagSign,
    flagList, flagList_initial hg j _ (drop_places j ▸ hchain), sdiff_empty, sort_initial hj,
    ← List.map_append, List.take_append_drop, card_initial hg, List.length_map, List.length_drop,
    List.length_finRange, Nat.add_sub_cancel, listingSign, ← List.ofFn_eq_map, endFactor,
    show n + 1 - (j + 1) + 1 = n + 1 - j by omega, show k - (j + 1) = k - 1 - j by omega]
  congr 4
  ext x
  simp

omit hg in
/-- The orientation of the middle of a top simplex. -/
theorem orient_singleton {s : Finset (Fin N)} (hs : s ∈ K.faces) (hc : s.card + c = n + 1) :
    (A.dualComplex c K σ).orient {barycentreNumber s} = σ s := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_one.2 (K.isRelLowerSet_faces hs).1.card_pos
  have h := orient_flag (s.orderEmbOfFin hp).injective A (c := c) (K := K) (σ := σ)
    (by rwa [image_orderEmbOfFin_univ]) (by omega) (Fin.last p)
    ((s.orderEmbOfFin hp).strictMono.strictMonoOn _)
  rw [flag_last, image_orderEmbOfFin_univ, inversions_eq_zero (List.pairwise_ofFn.2 fun i j hij =>
    ((s.orderEmbOfFin hp).strictMono hij).le), Fin.val_last, Nat.add_sub_cancel, Nat.sub_self,
    show n + 1 - p = c + 1 by omega, (Nat.even_mul_succ_self c).neg_one_pow] at h
  simpa using h

omit hg in
/-- The orientation for a simplex of a triangulation whose vertices are listed by a permutation. -/
theorem orient_simplex {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}
    (A : OrbifoldLabels D) (hd : d + c = n) (ε : T.Simplex d → ℤˣ) (s : T.Simplex d)
    (π : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 1)) (hj : StrictMonoOn π (Set.Iic j)) :
    (A.dualComplex c T.complex.toPreAbstractSimplicialComplex (extendSign ε)).orient
        (flag (s.vertex ∘ π) j) =
      (-1) ^ (c * (n + 1 - j)) * (-1) ^ ((j : ℕ) * (d - j)) * Equiv.Perm.sign π * ε s := by
  have hu : univ.image (s.vertex ∘ π) = s.1 := by
    rw [← image_image, image_univ_equiv, TriangulationB.Simplex.vertex, image_orderEmbOfFin_univ]
  have hs : extendSign ε s.1 = ε s := dif_pos s.2
  have hsign : (-1 : ℤˣ) ^ inversions (List.ofFn (s.vertex ∘ π)) = Equiv.Perm.sign π := by
    rw [← inversions_map_val, List.map_ofFn]
    exact neg_one_pow_inversions_ofFn (s.vertex.trans (Fin.valOrderEmb _)) π
  rw [orient_flag (s.vertex.injective.comp π.injective) A (hu ▸ s.2.1) (by omega) j
    (s.vertex.strictMono.comp_strictMonoOn hj), hu, hs, hsign]
  simp only [Nat.add_sub_cancel, mul_assoc, mul_comm (ε s)]

end FurtherTheory.DualStrata

end
