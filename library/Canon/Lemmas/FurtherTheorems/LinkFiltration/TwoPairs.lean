/-
Two pairs of loops, one above the other, and surgery on an edge in each pair.
-/
import Canon.Lemmas.Clasper.ClaspLinking
import Canon.Lemmas.Clasper.HexSurgery
import Canon.Lemmas.Clasper.ShiftedEdges
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Clasper.TubeRegluing

/-!
# Two pairs of loops

The link of four loops in `ℝ × ℂ` formed by the two loops `Clasper.leafLoops` through the
disk-leaves of the standard edge and by their translates at the height `10`.  The standard edge and
its translate are two disjoint tree claspers for it, and surgery on either of them clasps the loops
of its pair and leaves the other pair as it is.

## Main definitions and results

* `FurtherTheorems.LinkFiltration.twoPairs`: the link.
* `FurtherTheorems.LinkFiltration.pairEdge i`: the edge in the pair `i`.
* `FurtherTheorems.LinkFiltration.claspedPairs s`: the result of surgery on the edges of the pairs in
  `s`.
* `FurtherTheorems.LinkFiltration.pairProduct`: the product of the linking integrals in the two pairs,
  an invariant of links which `FurtherTheorems.LinkFiltration.pairProduct_sum` computes on the
  alternating sum of the results of these surgeries.
-/

open Clasper Clasper.Link Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LinkFiltration

/-! ### The link -/

/-- The vector along which the standard edge is moved into the pair `i`. -/
def pairVec (i : Fin 2) : ℝ × ℂ := (10 * (i : ℕ), 0)

/-- The pair of the loop `j`. -/
def pairOf (j : Fin 4) : Fin 2 := ![0, 0, 1, 1] j

/-- The place of the loop `j` in its pair. -/
def placeOf (j : Fin 4) : Fin 2 := ![0, 1, 0, 1] j

/-- A loop is determined by its pair and its place. -/
theorem eq_of_pairOf_eq : ∀ i j : Fin 4, pairOf i = pairOf j → placeOf i = placeOf j → i = j := by
  decide

/-- Every place in every pair is taken by a loop. -/
theorem exists_pairOf_eq : ∀ i k : Fin 2, ∃ j, pairOf j = i ∧ placeOf j = k := by
  decide

/-- The loops of the standard pair lie between the heights `-2` and `2`. -/
theorem abs_leafLoops_fst_lt (k : Fin 2) (t : ℝ) : |(leafLoops k t).1| < 5 := by
  have h : (leafLoops k t).1 = 2 * Real.sin t := by
    fin_cases k
    · exact leafLoop_fst t
    · show (stdFlip false (leafLoop t)).1 = _
      rw [stdFlip_false_apply]
      exact leafLoop_fst t
  rw [h, abs_mul, abs_two]
  linarith [Real.abs_sin_le_one t]

/-- Points at heights less than `5` in two different pairs are different. -/
theorem eq_of_shiftMap_eq {i i' : Fin 2} {p q : ℝ × ℂ} (hp : |p.1| < 5) (hq : |q.1| < 5)
    (h : shiftMap (pairVec i) p = shiftMap (pairVec i') q) : i = i' ∧ p = q := by
  have h1 : p.1 + 10 * (i : ℕ) = q.1 + 10 * (i' : ℕ) := congrArg Prod.fst h
  rw [abs_lt] at hp hq
  have h2 : i = i' := by
    fin_cases i <;> fin_cases i' <;> first | rfl | (norm_num at h1; exfalso; linarith [hp.1, hp.2])
  subst h2
  exact ⟨rfl, injective_shiftMap _ h⟩

/-- The link of two pairs of loops, the second pair at the height `10` above the first. -/
def twoPairs : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 4 :=
  ofLink
    { toFun := fun j t => shiftMap (pairVec (pairOf j)) (leafLoops (placeOf j) t)
      contMDiff' := fun j => (contMDiff_shiftMap _).comp (leafLoops.contMDiff (placeOf j))
      periodic' := fun j t => congrArg (shiftMap _) (leafLoops.periodic (placeOf j) t)
      mfderiv_ne_zero' := fun j t => by
        have h := leafLoops.mfderiv_ne_zero (placeOf j) t
        rw [mfderiv_eq_fderiv] at h ⊢
        have e : (fun t => shiftMap (pairVec (pairOf j)) (leafLoops (placeOf j) t)) =
            fun t => leafLoops (placeOf j) t + pairVec (pairOf j) := rfl
        rwa [e, fderiv_add_const]
      injective' := fun i j s t h => by
        obtain ⟨h1, h2⟩ :=
          eq_of_shiftMap_eq (abs_leafLoops_fst_lt _ _) (abs_leafLoops_fst_lt _ _) h
        obtain ⟨h3, h4⟩ := leafLoops.injective h2
        exact ⟨eq_of_pairOf_eq i j h1 h3, h4⟩ }

/-- In the part of a pair the link is the translate of the standard pair. -/
theorem shiftMap_mem_carrier_twoPairs_iff (i : Fin 2) {p : ℝ × ℂ} (hp : |p.1| < 5) :
    shiftMap (pairVec i) p ∈ twoPairs.carrier ↔ p ∈ leafLoops.carrier := by
  rw [carrier_eq_toLink_carrier]
  simp only [Knot.Link.carrier, mem_iUnion, mem_range]
  constructor
  · rintro ⟨j, t, h⟩
    exact ⟨placeOf j, t, (eq_of_shiftMap_eq (abs_leafLoops_fst_lt _ _) hp h).2⟩
  · rintro ⟨k, t, rfl⟩
    obtain ⟨j, rfl, rfl⟩ := exists_pairOf_eq i k
    exact ⟨j, t, rfl⟩

/-! ### The edges -/

/-- The height of a point of the neighbourhood of the standard edge. -/
theorem abs_fst_lt_five {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain ∪ stdFlip false '' diskLeafDomain) :
    |p.1| < 5 :=
  (abs_fst_lt_one_of_mem_edgeTree_nhd hp).trans (by norm_num)

/-- The link, moved so that the pair `i` is in the standard place, is in standard position for the
standard edge. -/
theorem exChart_mem_preimage_iff (i : Fin 2) (d : Fin 2) :
    ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
      exChart (Sum.inr (Sum.inl d)) p ∈ shiftMap (pairVec i) ⁻¹' twoPairs.carrier ↔ p.2 ∈ F :=
  exChart_mem_iff_of_segments
    (fun _ hp => (shiftMap_mem_carrier_twoPairs_iff i (abs_fst_lt_five (Or.inl hp))).trans
      (mem_carrier_leafLoops_iff hp))
    (fun _ hp => (shiftMap_mem_carrier_twoPairs_iff i
      (abs_fst_lt_five (Or.inr (mem_image_of_mem _ hp)))).trans
      (stdFlip_mem_carrier_leafLoops_iff hp)) d

/-- The translate of the standard edge in the pair `i`, a tree clasper for the link. -/
def pairEdge (i : Fin 2) : TreeClasper stdOr twoPairs.carrier where
  toGraphClasper := (edgeTree _ (exChart_mem_preimage_iff i)).map stdOr twoPairs.carrier
    (shiftMap (pairVec i)) (contMDiff_shiftMap _) (injective_shiftMap _) (preserves_shiftMap _)
    (shiftMap_mem_interior _) fun _ => Iff.rfl
  isTree := GraphClasper.IsTree.map (contMDiff_shiftMap _) (injective_shiftMap _)
    (preserves_shiftMap _) (shiftMap_mem_interior _) (fun _ => Iff.rfl) (isTree_edgeTree _ _)
    (isEmbedding_shiftMap _)

/-- The edges are strict tree claspers of degree `1`. -/
theorem pairEdge_spec (i : Fin 2) : (pairEdge i).IsStrict ∧ (pairEdge i).degree = 1 :=
  ⟨⟨Nat.two_pos, rfl⟩, rfl⟩

/-- The neighbourhood of the edge in the pair `i`. -/
def pairNhd (i : Fin 2) : Set (ℝ × ℂ) :=
  shiftMap (pairVec i) '' (diskLeafDomain ∪ stdFlip false '' diskLeafDomain)

/-- The solid tori of the edge in the pair `i`. -/
theorem isSurgeryTube_pairEdge (i : Fin 2) : (pairEdge i).IsSurgeryTube (pairNhd i)
    fun x : Fin 1 × Bool => shiftMap (pairVec i) ∘
      if x.2 then stdFlip false ∘ stdTube else stdTube :=
  GraphClasper.IsSurgeryTube.map (contMDiff_shiftMap _) (injective_shiftMap _)
    (preserves_shiftMap _) (shiftMap_mem_interior _) (fun _ => Iff.rfl)
    (isSurgeryTube_edgeTree _ (exChart_mem_preimage_iff i))

/-- The neighbourhoods of the two edges are disjoint. -/
theorem disjoint_pairNhd : Disjoint (pairNhd 0) (pairNhd 1) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  exact absurd (eq_of_shiftMap_eq (abs_fst_lt_five hq) (abs_fst_lt_five hp) h).1 (by decide)

/-- The edges are apart. -/
theorem apart_pairEdge : (pairEdge 0).toGraphClasper.Apart (pairEdge 1).toGraphClasper :=
  ⟨_, _, _, _, isSurgeryTube_pairEdge 0, isSurgeryTube_pairEdge 1, disjoint_pairNhd⟩

/-! ### Surgery -/

/-- The surgery map of the edge in the pair `i`. -/
def pairSurgery (i : Fin 2) : ℝ × ℂ → ℝ × ℂ :=
  Function.extend (shiftMap (pairVec i)) (shiftMap (pairVec i) ∘ claspSurgery) id

/-- The surgery map of a pair on the translates of points. -/
theorem pairSurgery_shiftMap (i : Fin 2) (p : ℝ × ℂ) :
    pairSurgery i (shiftMap (pairVec i) p) = shiftMap (pairVec i) (claspSurgery p) :=
  (injective_shiftMap _).extend_apply _ _ p

/-- The surgery map of the edge in a pair is the identity away from a compact part of its
neighbourhood, and it realises the surgery along the solid tori. -/
theorem pairSurgery_spec (i : Fin 2) :
    (∃ K, IsCompact K ∧ K ⊆ pairNhd i ∧ ∀ p, p ∉ K → pairSurgery i p = p) ∧
    ∃ ν, IsTubeExchange stdOr (fun x : Fin 1 × Bool => shiftMap (pairVec i) ∘
      if x.2 then stdFlip false ∘ stdTube else stdTube) ν (pairSurgery i) := by
  obtain ⟨⟨K, hK, hKN, hid⟩, h⟩ := claspSurgery_spec
  refine ⟨⟨shiftMap (pairVec i) '' K, hK.image (contMDiff_shiftMap _).continuous,
    image_mono hKN, fun q hq => ?_⟩, _, IsTubeExchange.map (isTubeRegluing_of_t2 h)
      (isSurgeryTube_edgeTree _ (exChart_mem_preimage_iff i)).isCompact_tubeCores.isClosed hK hid
      (contMDiff_shiftMap _) (injective_shiftMap _) (preserves_shiftMap _)⟩
  obtain ⟨p, rfl⟩ : ∃ p, shiftMap (pairVec i) p = q := ⟨q - pairVec i, sub_add_cancel _ _⟩
  rw [pairSurgery_shiftMap, hid p fun hp => hq (mem_image_of_mem _ hp)]

/-- The surgery map of a pair leaves the other pair as it is. -/
theorem pairSurgery_shiftMap_of_ne {i i' : Fin 2} (h : i' ≠ i) {p : ℝ × ℂ} (hp : |p.1| < 5) :
    pairSurgery i (shiftMap (pairVec i') p) = shiftMap (pairVec i') p := by
  obtain ⟨⟨K, -, hKN, hid⟩, -⟩ := pairSurgery_spec i
  refine hid _ fun hK => ?_
  obtain ⟨q, hq, hqp⟩ := hKN hK
  exact h (eq_of_shiftMap_eq (abs_fst_lt_five hq) hp hqp).1.symm

/-- The clasped loops lie at heights less than `5`. -/
theorem abs_claspSurgery_leafLoops_fst_lt (k : Fin 2) (t : ℝ) :
    |(claspSurgery (leafLoops k t)).1| < 5 := by
  obtain ⟨⟨K, -, hKN, hid⟩, -, hinj, -⟩ := claspSurgery_spec
  have hκ := isSurgeryTube_edgeTree leafLoops.carrier (exChart_mem_iff_of_segments
    (fun _ hp => mem_carrier_leafLoops_iff hp) fun _ hp => stdFlip_mem_carrier_leafLoops_iff hp)
  by_cases hN : claspSurgery (leafLoops k t) ∈ diskLeafDomain ∪ stdFlip false '' diskLeafDomain
  · exact abs_fst_lt_five hN
  · have h1 : claspSurgery (leafLoops k t) ∈ claspCoresᶜ := fun h => by
      obtain ⟨x, u, hu⟩ := mem_iUnion.1 h
      exact hN (hu ▸ hκ.apply_mem x u (w := 0) (by simp))
    rw [hinj h1 (hκ.subset_compl_tubeCores (mem_iUnion.2 ⟨k, t, rfl⟩))
      (hid _ fun hK => hN (hKN hK))]
    exact abs_leafLoops_fst_lt k t

/-- The loops of the standard pair, clasped or not. -/
def claspedLoops (b : Prop) [Decidable b] (k : Fin 2) (t : ℝ) : ℝ × ℂ :=
  if b then claspSurgery (leafLoops k t) else leafLoops k t

/-- The surgery map of the edge in the pair `i` realises surgery on it and clasps the loops of this
pair. -/
theorem isSurgeryMap_pairSurgery (i : Fin 2) : (pairEdge i).IsSurgeryMap (pairSurgery i) ∧
    ∀ j t, pairSurgery i (twoPairs.toFun j t) = shiftMap (pairVec (pairOf j))
      (claspedLoops (pairOf j ∈ ({i} : Finset (Fin 2))) (placeOf j) t) := by
  obtain ⟨hK, ν, hν⟩ := pairSurgery_spec i
  refine ⟨GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2
    ⟨_, _, ν, isSurgeryTube_pairEdge i, hK, hν⟩, fun j t => ?_⟩
  rw [claspedLoops]
  split_ifs with h
  · rw [← Finset.mem_singleton.1 h]
    exact pairSurgery_shiftMap _ _
  · exact pairSurgery_shiftMap_of_ne (fun h' => h (Finset.mem_singleton.2 h'))
      (abs_leafLoops_fst_lt _ _)

/-- Surgery on the edges of a nonempty set `s` of pairs: a forest clasper whose components are these
edges, and a map that realises surgery on it and clasps the loops of the pairs in `s`. -/
theorem exists_isSurgeryMap_twoPairs {s : Finset (Fin 2)} (hs : s.Nonempty) :
    ∃ F : ForestClasper stdOr twoPairs.carrier, range F.tree = pairEdge '' s ∧
      ∃ g, F.IsSurgeryMap g ∧ ∀ j t, g (twoPairs.toFun j t) =
        shiftMap (pairVec (pairOf j)) (claspedLoops (pairOf j ∈ s) (placeOf j) t) := by
  have h1 : ∀ i, range (ForestClasper.ofTree (pairEdge i)).tree =
      pairEdge '' (({i} : Finset (Fin 2)) : Set (Fin 2)) := fun i => by
    rw [Finset.coe_singleton, image_singleton]
    exact range_const (ι := Fin 1)
  have hs' : s = {0} ∨ s = {1} ∨ s = {0, 1} := by
    revert s
    decide
  rcases hs' with rfl | rfl | rfl
  · exact ⟨.ofTree (pairEdge 0), h1 0, _, isSurgeryMap_pairSurgery 0⟩
  · exact ⟨.ofTree (pairEdge 1), h1 1, _, isSurgeryMap_pairSurgery 1⟩
  · obtain ⟨⟨K₀, hK₀, hK₀N, hid₀⟩, ν₀, hν₀⟩ := pairSurgery_spec 0
    obtain ⟨⟨K₁, hK₁, hK₁N, hid₁⟩, ν₁, hν₁⟩ := pairSurgery_spec 1
    refine ⟨.pair (pairEdge 0) (pairEdge 1) apart_pairEdge, ?_, pairSurgery 1 ∘ pairSurgery 0,
      GraphClasper.isSurgeryMap_sum apart_pairEdge (isSurgeryTube_pairEdge 0)
        (isSurgeryTube_pairEdge 1) disjoint_pairNhd hK₀ hK₀N hid₀ hK₁ hK₁N hid₁ hν₀ hν₁,
      fun j t => ?_⟩
    · rw [Finset.coe_pair, image_pair]
      exact Matrix.range_cons_cons_empty _ _ _
    · have hj : pairOf j ∈ ({0, 1} : Finset (Fin 2)) := by
        revert j
        decide
      rw [claspedLoops, if_pos hj]
      show pairSurgery 1 (pairSurgery 0 (shiftMap (pairVec (pairOf j)) (leafLoops (placeOf j) t))) =
        _
      rcases (by revert j; decide : pairOf j = 0 ∨ pairOf j = 1) with h | h
      · rw [h, pairSurgery_shiftMap, pairSurgery_shiftMap_of_ne (by decide)
          (abs_claspSurgery_leafLoops_fst_lt _ _)]
      · rw [h, pairSurgery_shiftMap_of_ne (by decide) (abs_leafLoops_fst_lt _ _),
          pairSurgery_shiftMap]

/-- Surgery on the graph clasper without constituents leaves a link as it is. -/
theorem isSurgery_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}
    (o : Manifold.Orientation I M) (γ : Link I M P c) :
    γ.IsSurgery (GraphClasper.empty o γ.carrier) γ := by
  obtain ⟨ends, twist, χ, h⟩ := (GraphClasper.empty o γ.carrier).exists_atlas'
  have : IsEmpty (Fin (GraphClasper.empty o γ.carrier).numEdges × Bool) :=
    inferInstanceAs (IsEmpty (Fin 0 × Bool))
  exact ⟨id, GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2 ⟨_, fun x => isEmptyElim x,
    fun x => isEmptyElim x, ⟨ends, twist, χ, h, rfl, fun x => isEmptyElim (ends x)⟩,
    ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, isTubeExchange_id_of_isEmpty _ _ _⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Surgery on the edges of any set `s` of pairs turns the two pairs of loops into a link in which
the loops of the pairs in `s` are clasped. -/
theorem exists_isSurgery_twoPairs (s : Finset (Fin 2)) :
    ∃ γ : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 4,
      (∃ F : ForestClasper stdOr twoPairs.carrier, range F.tree = pairEdge '' s ∧
        twoPairs.IsSurgery F.toGraphClasper γ) ∧
      ∀ j t, γ.toFun j t =
        shiftMap (pairVec (pairOf j)) (claspedLoops (pairOf j ∈ s) (placeOf j) t) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨twoPairs, ⟨.empty stdOr twoPairs.carrier, ?_, isSurgery_empty _ _⟩, fun j t => ?_⟩
    · rw [Finset.coe_empty, image_empty]
      exact range_eq_empty_iff.2 Fin.isEmpty'
    · rw [claspedLoops, if_neg (Finset.notMem_empty _)]
      rfl
  · obtain ⟨F, hF, g, hg, h⟩ := exists_isSurgeryMap_twoPairs hs
    obtain ⟨γ, h1, -, h2⟩ := exists_isSurgery_of_isSurgeryMap hg
    exact ⟨γ, ⟨F, hF, h1⟩, fun j t => (h2 j t).trans (h j t)⟩

/-- The two pairs of loops with the loops of the pairs in `s` clasped. -/
def claspedPairs (s : Finset (Fin 2)) :
    Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 4 :=
  (exists_isSurgery_twoPairs s).choose

/-- The clasped pairs are results of surgery on the edges of the pairs. -/
theorem isSurgery_claspedPairs (s : Finset (Fin 2)) :
    ∃ F : ForestClasper stdOr twoPairs.carrier, range F.tree = pairEdge '' s ∧
      twoPairs.IsSurgery F.toGraphClasper (claspedPairs s) :=
  (exists_isSurgery_twoPairs s).choose_spec.1

/-- The loops of the clasped pairs. -/
theorem claspedPairs_apply (s : Finset (Fin 2)) (j : Fin 4) (t : ℝ) :
    (claspedPairs s).toFun j t =
      shiftMap (pairVec (pairOf j)) (claspedLoops (pairOf j ∈ s) (placeOf j) t) :=
  (exists_isSurgery_twoPairs s).choose_spec.2 j t

/-- If no pair is clasped, the link is the link of the two pairs. -/
theorem claspedPairs_empty : claspedPairs ∅ = twoPairs :=
  Link.ext (fun i => i.elim0) fun j t => by
    rw [claspedPairs_apply, claspedLoops, if_neg (Finset.notMem_empty _)]
    rfl

/-- Clasping one pair is a `C_1`-move. -/
theorem isCMove_claspedPairs (i : Fin 2) : twoPairs.IsCMove stdOr 1 (claspedPairs {i}) :=
  ⟨(pairEdge i).toGraphClasper, claspedPairs {i}, (pairEdge i).isTree,
    GraphClasper.IsStrict.map (contMDiff_shiftMap _) (injective_shiftMap _) (preserves_shiftMap _)
      (shiftMap_mem_interior _) (fun _ => Iff.rfl) (isStrict_edgeTree _ _), rfl,
    ⟨pairSurgery i, (isSurgeryMap_pairSurgery i).1, fun e => e.elim0, fun j t => by
      rw [claspedPairs_apply, (isSurgeryMap_pairSurgery i).2]⟩, Equivalent.refl _⟩

/-! ### The linking integrals in the pairs -/

/-- Translations do not change the linking integral of two loops of a link. -/
theorem modelLinking_shiftMap (γ : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 4)
    {i j : Fin 4} (hij : i ≠ j) {v : ℝ × ℂ} {α β : ℝ → ℝ × ℂ}
    (hi : ∀ t, γ.toFun i t = shiftMap v (α t)) (hj : ∀ t, γ.toFun j t = shiftMap v (β t)) :
    modelLinking (γ.toFun i) (γ.toFun j) = modelLinking α β := by
  have hc : ∀ k, ContDiff ℝ 2 fun p : ℝ × ℝ => γ.toFun k p.2 + p.1 • v := fun k =>
    (((γ.toLink.contMDiff k).contDiff.of_le (by norm_cast)).comp contDiff_snd).add
      (contDiff_fst.smul contDiff_const)
  have key := modelLinking_eq_of_family (g₁ := fun u t => γ.toFun i t + u • v)
    (g₂ := fun u t => γ.toFun j t + u • v) (hc i) (hc j)
    (fun u t => congrArg (· + u • v) (γ.toLink.periodic i t))
    (fun u t => congrArg (· + u • v) (γ.toLink.periodic j t))
    (fun u s t h => hij (γ.toLink.injective (add_right_cancel h)).1) 0 (-1)
  have h0 : ∀ k, (fun t => γ.toFun k t + (0 : ℝ) • v) = γ.toFun k := fun k =>
    funext fun t => by rw [zero_smul, add_zero]
  have h1 : ∀ (k : Fin 4) (δ : ℝ → ℝ × ℂ), (∀ t, γ.toFun k t = shiftMap v (δ t)) →
      (fun t => γ.toFun k t + (-1 : ℝ) • v) = δ := fun k δ hδ => funext fun t => by
    rw [hδ, neg_one_smul]
    exact add_neg_cancel_right _ _
  rwa [h0, h0, h1 i α hi, h1 j β hj] at key

/-- The linking integrals in the two pairs after surgery on the edges of the pairs in `s`: they are
`4π` for the pairs in `s` and `0` for the others. -/
theorem modelLinking_claspedPairs (s : Finset (Fin 2)) :
    modelLinking ((claspedPairs s).toFun 0) ((claspedPairs s).toFun 1) =
        (if 0 ∈ s then 4 * Real.pi else 0) ∧
      modelLinking ((claspedPairs s).toFun 2) ((claspedPairs s).toFun 3) =
        if 1 ∈ s then 4 * Real.pi else 0 := by
  have key : ∀ (b : Prop) [Decidable b], modelLinking (claspedLoops b 0) (claspedLoops b 1) =
      if b then 4 * Real.pi else 0 := by
    intro b _
    have e : ∀ k, claspedLoops b k = fun t => if b then claspSurgery (leafLoops k t) else
      leafLoops k t := fun k => rfl
    rw [e, e]
    split_ifs
    · exact modelLinking_claspSurgery_leafLoops
    · exact modelLinking_leafLoops
  exact ⟨(modelLinking_shiftMap _ (by decide) (claspedPairs_apply s 0)
      (claspedPairs_apply s 1)).trans (key _),
    (modelLinking_shiftMap _ (by decide) (claspedPairs_apply s 2)
      (claspedPairs_apply s 3)).trans (key _)⟩

/-- The product of the linking integrals in the two pairs, on the formal sums of classes of links of
four loops. -/
def pairProduct : FreeAbelianGroup (Quot (Equivalent (I := 𝓘(ℝ, ℝ × ℂ)) (M := ℝ × ℂ)
    (P := fun e : Fin 0 × Bool => e.1.elim0) (c := 4))) →+ ℝ :=
  FreeAbelianGroup.lift (Quot.lift (fun γ =>
    modelLinking (γ.toFun 0) (γ.toFun 1) * modelLinking (γ.toFun 2) (γ.toFun 3)) fun _ _ h => by
      rw [h.modelLinking_eq (by decide), h.modelLinking_eq (by decide)])

/-- The sum over the subfamilies of a family with two members. -/
theorem sum_finset_fin_two {A : Type*} [AddCommGroup A] (f : Finset (Fin 2) → A) :
    ∑ s : Finset (Fin 2), (-1 : ℤ) ^ (2 - s.card) • f s = f {0, 1} - f {0} - f {1} + f ∅ := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp
  abel

/-- The product of the linking integrals on the alternating sum of the clasped pairs. -/
theorem pairProduct_sum : pairProduct (∑ s : Finset (Fin 2), (-1 : ℤ) ^ (2 - s.card) •
    FreeAbelianGroup.of (Quot.mk _ (claspedPairs s))) = (4 * Real.pi) ^ 2 := by
  have hv : ∀ s, pairProduct (FreeAbelianGroup.of (Quot.mk _ (claspedPairs s))) =
      (if 0 ∈ s then 4 * Real.pi else 0) * if 1 ∈ s then 4 * Real.pi else 0 := fun s => by
    obtain ⟨h2, h3⟩ := modelLinking_claspedPairs s
    rw [pairProduct, FreeAbelianGroup.lift_apply_of, ← h2, ← h3]
  rw [sum_finset_fin_two fun s => FreeAbelianGroup.of (Quot.mk _ (claspedPairs s))]
  simp only [map_add, map_sub, hv]
  simp
  ring

end FurtherTheorems.LinkFiltration
