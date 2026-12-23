/-
Crossingless tangles in the square: official version and compact connected pieces.
-/
import Canon.Lemmas.Checks.TemperleyLieb.DrawnArcs
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Lemmas.Links2.TemperleyLieb.Smoothing
import Canon.Lemmas.Links2.TemperleyLieb.StripChart
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.PlanarTangle
import Canon.Published2.TemperleyLieb.PlanarTangle

/-!
# Planar tangles of a Temperley–Lieb diagram

The official planar tangles of a diagram are smooth 1-manifolds in the unit square, with chosen
points of its edges as boundary.  The proofs on finitely generated skein modules use a wider notion:
subsets of any strip, with ends anywhere on its sides, which consist of compact connected pieces,
one for each arc of a planar matching and one for each circle.  A piece need not be smooth, nor an
arc or a circle.  Each notion determines the other.

## Main results

* `Published2.Links.TemperleyLieb.isPlanarTangle_iff`: for all strips and all positions of the ends,
  the planar tangles of the proofs are the compact sets that meet the sides of the strip in the ends
  alone and have the components of an official planar tangle of the same diagram with as many
  circles.
* `Published2.Links.TemperleyLieb.isPlanarTangle_matchingEquiv_iff`: the official planar tangles are
  the planar tangles of the proofs in the unit square that end at the chosen points and are smooth
  1-manifolds.
* `Published2.Links.TemperleyLieb.exists_isPlanarTangle_near`: if the ends are numbered from the
  left, every planar tangle of the proofs is a limit of official planar tangles of its diagram with
  as many circles, drawn in the strip.
* `Published2.Links.TemperleyLieb.isPlanarTangle_singleton`: a point is a planar tangle of the
  proofs with one circle, but no official one.
-/

open Set Sum Function Metric Checks.DrawnArcs TemperleyLieb

namespace Published2.Links.TemperleyLieb

section Components

variable {X : Type*} [TopologicalSpace X]

/-- The connected components of a set. -/
def components (T : Set X) : Set (Set X) := connectedComponentIn T '' T

/-- Two components of a set with a common point are equal. -/
theorem eq_of_mem_components {T S S' : Set X} (hS : S ∈ components T) (hS' : S' ∈ components T)
    {p : X} (hp : p ∈ S) (hp' : p ∈ S') : S = S' := by
  obtain ⟨q, -, rfl⟩ := hS
  obtain ⟨q', -, rfl⟩ := hS'
  exact (connectedComponentIn_eq hp).trans (connectedComponentIn_eq hp').symm

/-- The components of a compact set are compact. -/
theorem isCompact_of_mem_components {T S : Set X} (hT : IsCompact T) (hS : S ∈ components T) :
    IsCompact S := by
  obtain ⟨p, hp, rfl⟩ := hS
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  rw [connectedComponentIn_eq_image hp]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- The components of a finite union of connected compact sets, any two of which are equal or
disjoint, are these sets. -/
theorem connectedComponentIn_iUnion [T2Space X] {ι : Type*} [Finite ι] {P : ι → Set X}
    (hP : ∀ i, IsCompact (P i) ∧ IsConnected (P i))
    (hd : ∀ i j, P i = P j ∨ Disjoint (P i) (P j)) {i : ι} {p : X} (hp : p ∈ P i) :
    connectedComponentIn (⋃ i, P i) p = P i := by
  refine Subset.antisymm ?_ ((hP i).2.isPreconnected.subset_connectedComponentIn hp
    (subset_iUnion P i))
  have hrest : IsClosed (⋃ j ∈ {j | Disjoint (P i) (P j)}, P j) :=
    ((toFinite _).isCompact_biUnion fun j _ => (hP j).1).isClosed
  have hdis : Disjoint (P i) (⋃ j ∈ {j | Disjoint (P i) (P j)}, P j) :=
    disjoint_iUnion₂_right.2 fun j hj => hj
  have hcover : connectedComponentIn (⋃ i, P i) p ⊆ P i ∪ ⋃ j ∈ {j | Disjoint (P i) (P j)}, P j :=
    (connectedComponentIn_subset _ _).trans (iUnion_subset fun j => (hd i j).elim
      (fun h => h ▸ subset_union_left) fun h => subset_union_of_subset_right
        (subset_biUnion_of_mem (u := P) (show j ∈ {j | Disjoint (P i) (P j)} from h)) _)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (hP i).1.isClosed hrest hcover (by rw [hdis.inter_eq, inter_empty])).resolve_right fun hr => ?_
  exact disjoint_left.1 hdis hp (hr (mem_connectedComponentIn (mem_iUnion.2 ⟨i, hp⟩)))

/-- The set of these components. -/
theorem components_iUnion [T2Space X] {ι : Type*} [Finite ι] {P : ι → Set X}
    (hP : ∀ i, IsCompact (P i) ∧ IsConnected (P i))
    (hd : ∀ i j, P i = P j ∨ Disjoint (P i) (P j)) : components (⋃ i, P i) = range P := by
  ext S
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ⟨i, (connectedComponentIn_iUnion hP hd hi).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨p, hp⟩ := (hP i).2.nonempty
    exact ⟨p, mem_iUnion.2 ⟨i, hp⟩, connectedComponentIn_iUnion hP hd hp⟩

end Components

variable {m n c : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b : ℝ} {T : Set (ℝ × ℝ)}
  {D : Canon.PlanarMatching m n}

/-- The pieces of a planar tangle of the proofs, one for each end and one for each circle, are its
components; the pieces of two ends are equal exactly if the ends are joined. -/
theorem exists_components (h : Canon.Skein.IsPlanarTangle x y a b T D c) :
    ∃ P : (Fin m ⊕ Fin n) ⊕ Fin c → Set (ℝ × ℝ), IsCompact T ∧ range P = components T ∧
      (∀ z, Canon.Skein.stripEnd x y a b z ∈ P (inl z)) ∧
      (∀ z w, P (inl z) = P (inl w) ↔ w = z ∨ w = D.partner z) ∧
      (∀ z i, P (inl z) ≠ P (inr i)) ∧ (∀ i j, P (inr i) = P (inr j) → i = j) ∧
      (∀ p ∈ T, p.2 ∈ Icc a b) ∧
      T ∩ {p | p.2 = a ∨ p.2 = b} = range (Canon.Skein.stripEnd x y a b) := by
  obtain ⟨K, O, rfl, hK, hO, hKK, hKO, hOO⟩ := h.exists_pieces
  let P := Sum.elim K O
  have hne : ∀ {s t}, Disjoint (P s) (P t) → (P s).Nonempty → P s ≠ P t := fun hd hn e =>
    hn.ne_empty (disjoint_self.1 (e ▸ hd))
  have hKK' : ∀ z w, K z = K w ∨ Disjoint (K z) (K w) := fun z w => by
    by_cases h1 : w = z
    · exact Or.inl (by rw [h1])
    by_cases h2 : w = D.partner z
    · exact Or.inl (by rw [h2, (hK z).2.2.2.1])
    · exact Or.inr (hKK z w h1 h2)
  have hP : ∀ s, IsCompact (P s) ∧ IsConnected (P s) := by
    rintro (z | i)
    exacts [⟨(hK z).1, (hK z).2.1⟩, ⟨(hO i).1, (hO i).2.1⟩]
  have hd : ∀ s t, P s = P t ∨ Disjoint (P s) (P t) := by
    rintro (z | i) (w | j)
    · exact hKK' z w
    · exact Or.inr (hKO z j)
    · exact Or.inr (hKO w i).symm
    · exact (eq_or_ne i j).imp (congrArg O) fun h => hOO h
  have hU : (⋃ z, K z) ∪ ⋃ i, O i = ⋃ s, P s := (iUnion_sum (s := P)).symm
  refine ⟨P, ?_, by rw [hU, components_iUnion hP hd], fun z => (hK z).2.2.1,
    fun z w => ⟨fun e => ?_, ?_⟩, fun z i => hne (hKO z i) (hK z).2.1.nonempty, fun i j e => ?_,
    fun p hp => ?_, ?_⟩
  · exact hU ▸ isCompact_iUnion fun s => (hP s).1
  · by_contra hzw
    rw [not_or] at hzw
    exact hne (s := inl z) (t := inl w) (hKK z w hzw.1 hzw.2) (hK z).2.1.nonempty e
  · rintro (rfl | rfl)
    exacts [rfl, ((hK z).2.2.2.1).symm]
  · by_contra hij
    exact hne (s := inr i) (t := inr j) (hOO hij) (hO i).2.1.nonempty e
  · rcases hp with hp | hp <;> obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    exacts [((hK z).2.2.2.2 p hz).1, Ioo_subset_Icc_self ((hO z).2.2 p hz)]
  · ext p
    constructor
    · rintro ⟨hp | hp, hs⟩ <;> obtain ⟨z, hz⟩ := mem_iUnion.1 hp
      · rcases ((hK z).2.2.2.2 p hz).2 hs with rfl | rfl
        exacts [mem_range_self _, mem_range_self _]
      · exact (hs.elim ((hO z).2.2 p hz).1.ne' ((hO z).2.2 p hz).2.ne).elim
    · rintro ⟨z, rfl⟩
      refine ⟨Or.inl (mem_iUnion.2 ⟨z, (hK z).2.2.1⟩), ?_⟩
      cases z
      exacts [Or.inl rfl, Or.inr rfl]

/-- A compact subset of the strip which meets the sides in the ends alone is a planar tangle of the
proofs if its components are named by the ends and the circles, two ends having the same component
exactly if they are joined. -/
theorem isPlanarTangle_of_components {P : (Fin m ⊕ Fin n) ⊕ Fin c → Set (ℝ × ℝ)} (hT : IsCompact T)
    (hP : range P = components T) (he : ∀ z, Canon.Skein.stripEnd x y a b z ∈ P (inl z))
    (hKK : ∀ z w, P (inl z) = P (inl w) ↔ w = z ∨ w = D.partner z)
    (hKO : ∀ z i, P (inl z) ≠ P (inr i)) (hOO : ∀ i j, P (inr i) = P (inr j) → i = j)
    (hab : ∀ p ∈ T, p.2 ∈ Icc a b)
    (hs : T ∩ {p | p.2 = a ∨ p.2 = b} = range (Canon.Skein.stripEnd x y a b)) :
    Canon.Skein.IsPlanarTangle x y a b T D c := by
  have hmem : ∀ s, P s ∈ components T := fun s => hP ▸ mem_range_self s
  have hsub : ∀ s, P s ⊆ T := fun s => by
    obtain ⟨p, -, e⟩ := hmem s
    exact e ▸ connectedComponentIn_subset T p
  have hcon : ∀ s, IsCompact (P s) ∧ IsConnected (P s) := fun s => by
    refine ⟨isCompact_of_mem_components hT (hmem s), ?_⟩
    obtain ⟨p, hp, e⟩ := hmem s
    exact e ▸ isConnected_connectedComponentIn_iff.2 hp
  have hdis : ∀ {s t}, P s ≠ P t → Disjoint (P s) (P t) := fun h =>
    disjoint_left.2 fun p hp hp' => h (eq_of_mem_components (hmem _) (hmem _) hp hp')
  -- a piece with a point on a side has an end there
  have hend : ∀ s, ∀ p ∈ P s, p.2 = a ∨ p.2 = b →
      ∃ z, p = Canon.Skein.stripEnd x y a b z ∧ P s = P (inl z) := fun s p hp h => by
    obtain ⟨z, rfl⟩ : p ∈ range (Canon.Skein.stripEnd x y a b) := hs ▸ ⟨hsub s hp, h⟩
    exact ⟨z, rfl, eq_of_mem_components (hmem _) (hmem _) hp (he z)⟩
  refine ⟨fun z => P (inl z), fun i => P (inr i), ?_, fun z => ⟨(hcon _).1, (hcon _).2, he z,
    ((hKK _ _).2 (Or.inr rfl)).symm, fun p hp => ⟨hab p (hsub _ hp), fun h => ?_⟩⟩,
    fun i => ⟨(hcon _).1, (hcon _).2, fun p hp => ?_⟩, fun z w h1 h2 => hdis fun h =>
      ((hKK z w).1 h).elim h1 h2, fun z i => hdis (hKO z i), fun i j hij => hdis fun h =>
      hij (hOO i j h)⟩
  · rw [← iUnion_sum (s := P)]
    refine Subset.antisymm (fun p hp => ?_) (iUnion_subset hsub)
    obtain ⟨s, hs⟩ : connectedComponentIn T p ∈ range P := hP ▸ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨s, hs ▸ mem_connectedComponentIn hp⟩
  · obtain ⟨w, rfl, h'⟩ := hend _ p hp h
    exact ((hKK z w).1 h').imp (congrArg _) (congrArg _)
  · have hI := hab p (hsub _ hp)
    have hn : ¬ (p.2 = a ∨ p.2 = b) := fun h => by
      obtain ⟨w, -, h⟩ := hend _ p hp h
      exact hKO w i h.symm
    rw [not_or] at hn
    exact ⟨lt_of_le_of_ne hI.1 (Ne.symm hn.1), lt_of_le_of_ne hI.2 hn.2⟩

/-- The official version draws the ends of the arcs at the chosen points of the edges. -/
theorem endPoint_eq (z : Fin m ⊕ Fin n) : Published2.TemperleyLieb.endPoint z = mark z := by
  cases z <;> rfl

/-- The version of the proofs has the same ends in the square, for suitable positions. -/
theorem stripEnd_eq (z : Fin m ⊕ Fin n) :
    Canon.Skein.stripEnd (fun i : Fin m => ((i : ℝ) + 1) / (m + 1))
      (fun j : Fin n => ((j : ℝ) + 1) / (n + 1)) 0 1 z = mark z := by
  cases z <;> rfl

/-- A smoothly embedded 1-manifold in the square consists of compact connected pieces for the arcs
and circles of its planar matching. -/
theorem isPlanarTangle_of_joins {a : ℕ} {arc : Fin a → ℝ → ℝ × ℝ} {circle : Fin c → ℝ → ℝ × ℝ}
    (h : IsParametrisation m n arc circle) {D : Canon.PlanarMatching m n}
    (hD : Joins arc D.partner) :
    Canon.Skein.IsPlanarTangle (fun i : Fin m => ((i : ℝ) + 1) / (m + 1))
      (fun j : Fin n => ((j : ℝ) + 1) / (n + 1)) 0 1 (picture arc circle) D c := by
  choose i hi using hD
  have hends : ∀ x (p : ℝ × ℝ), p = arc (i x) 0 ∨ p = arc (i x) 1 ↔
      p = mark x ∨ p = mark (D.partner x) := fun x p => by simpa using Set.ext_iff.1 (hi x) p
  have hmark : ∀ x y, mark y ∈ arc (i x) '' Icc 0 1 → y = x ∨ y = D.partner x := by
    rintro x y ⟨t, ht, hty⟩
    have := (hends x (mark y)).1 (by
      rcases eq_or_eq_of_arc_eq_mark h ht hty with rfl | rfl
      exacts [Or.inl hty.symm, Or.inr hty.symm])
    exact this.imp (fun e => mark_injective e) fun e => mark_injective e
  have hmem : ∀ x y, y = x ∨ y = D.partner x → mark y ∈ arc (i x) '' Icc 0 1 := fun x y hy => by
    rcases (hends x (mark y)).2 (hy.imp (congrArg mark) (congrArg mark)) with e | e
    exacts [⟨0, by simp, e.symm⟩, ⟨1, by simp, e.symm⟩]
  have hiu : ∀ x j, (arc (i x) '' Icc 0 1 ∩ arc j '' Icc 0 1).Nonempty → i x = j := by
    rintro x j ⟨_, ⟨s, hs, rfl⟩, t, ht, e⟩
    exact (h.2.2.1 _ _ s hs t ht e.symm).1
  refine ⟨fun x => arc (i x) '' Icc 0 1, fun j => range (circle j), ?_, fun x => ?_, fun j => ?_,
    fun x y h₁ h₂ => ?_, fun x j => ?_, fun j j' hj => ?_⟩
  · refine congrArg (· ∪ _) (Subset.antisymm (iUnion_subset fun j => ?_)
      (iUnion_subset fun x => subset_iUnion (fun j => arc j '' Icc 0 1) (i x)))
    obtain ⟨x, hx⟩ : arc j 0 ∈ range (mark : Fin m ⊕ Fin n → ℝ × ℝ) := by
      rw [range_mark, ← h.2.2.2.2.2]
      exact mem_iUnion.2 ⟨j, Or.inl rfl⟩
    rw [← hiu x j ⟨_, hmem x x (.inl rfl), hx ▸ ⟨0, by simp, rfl⟩⟩]
    exact subset_iUnion (fun x => arc (i x) '' Icc 0 1) x
  · refine ⟨isCompact_Icc.image (h.1 _).1.continuous, (isConnected_Icc zero_le_one).image _
      (h.1 _).1.continuous.continuousOn, ?_, ?_, ?_⟩
    · rw [stripEnd_eq]
      exact hmem x x (.inl rfl)
    · exact congrArg (fun j => arc j '' Icc 0 1)
        (hiu (D.partner x) (i x) ⟨_, hmem _ _ (.inl rfl), hmem _ _ (.inr rfl)⟩)
    · rintro _ ⟨t, ht, rfl⟩
      simp only [stripEnd_eq]
      have hb : ∀ y : Fin m ⊕ Fin n, (mark y).2 ∈ Icc (0 : ℝ) 1 := by
        rintro (i | j) <;> simp [mark]
      rcases ht.1.eq_or_lt with rfl | h0
      · have := (hends x _).1 (.inl rfl)
        exact ⟨by rcases this with e | e <;> exact e ▸ hb _, fun _ => this⟩
      rcases ht.2.eq_or_lt with rfl | h1
      · have := (hends x _).1 (.inr rfl)
        exact ⟨by rcases this with e | e <;> exact e ▸ hb _, fun _ => this⟩
      have := ((h.1 (i x)).2.2 t ⟨h0, h1⟩).2
      exact ⟨Ioo_subset_Icc_self this, fun e => (e.elim this.1.ne' this.2.ne).elim⟩
  · refine ⟨h.isCompact_range j, isConnected_range (h.2.1 j).1.continuous, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ((h.2.1 j).2.2.2 t).2
  · refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hne => ?_)
    have e := hiu x (i y) hne
    exact (hmark x y (e ▸ hmem y y (.inl rfl))).elim h₁ h₂
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, e⟩
    exact h.2.2.2.2.1 _ j s hs t e.symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, e⟩
    exact hj (h.2.2.2.1 _ _ t s e).1.symm

/-- A smooth 1-manifold whose arcs join the chosen points as a diagram does is an official planar
tangle of this diagram. -/
theorem isPlanarTangle_of_isParametrisation {k : ℕ} {arc : Fin k → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle)
    {E : TemperleyLiebB.Diagram m n} (hE : Joins arc E.1) :
    Published2.TemperleyLieb.IsPlanarTangle E c (picture arc circle) := by
  refine ⟨⟨k, c, arc, circle, h, rfl⟩, h.ncard_circleComponents, fun z => ?_⟩
  rw [endPoint_eq, endPoint_eq]
  exact (mark_mem_component_iff h hE z _).2 (Or.inr rfl)

/-- A smooth 1-manifold in the square does not meet its vertical edges. -/
theorem mem_of_mem_picture {k : ℕ} {arc : Fin k → ℝ → ℝ × ℝ} {circle : Fin c → ℝ → ℝ × ℝ}
    (h : IsParametrisation m n arc circle) {p : ℝ × ℝ} (hp : p ∈ picture arc circle) :
    p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  have hm : ∀ p ∈ diagramBoundary m n, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
    rw [← range_mark]
    rintro _ ⟨z, rfl⟩
    exact ⟨mark_fst_mem z, by rcases mark_snd z with h | h <;> simp [h]⟩
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hm _ (h.2.2.2.2.2 ▸ mem_iUnion.2 ⟨i, Or.inl rfl⟩)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact hm _ (h.2.2.2.2.2 ▸ mem_iUnion.2 ⟨i, Or.inr rfl⟩)
    · exact ⟨((h.1 i).2.2 t ⟨h0, h1⟩).1, Ioo_subset_Icc_self ((h.1 i).2.2 t ⟨h0, h1⟩).2⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact ⟨((h.2.1 i).2.2.2 t).1, Ioo_subset_Icc_self ((h.2.1 i).2.2.2 t).2⟩

/-- Every diagram has official planar tangles with any number of circles. -/
theorem exists_isPlanarTangle (E : TemperleyLiebB.Diagram m n) (c : ℕ) :
    ∃ C, Published2.TemperleyLieb.IsPlanarTangle E c C := by
  obtain ⟨k, arc, h, hE⟩ := exists_joins E.2
  set A := picture arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ)
  have hAc : IsCompact A := (isCompact_iUnion fun i => isCompact_Icc.image
    (h.1 i).1.continuous).union (isCompact_iUnion fun j => j.elim0)
  have hAs : ∀ p ∈ A, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := fun p => mem_of_mem_picture h
  -- points to the left of all arcs
  obtain ⟨μ, hμ, hμ1, hμA⟩ : ∃ μ > (0 : ℝ), μ ≤ 1 ∧ ∀ p ∈ A, μ ≤ p.1 := by
    rcases A.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, le_rfl, by simp [h0]⟩
    · obtain ⟨p, hp, hm⟩ := hAc.exists_isMinOn h0 continuous_fst.continuousOn
      exact ⟨p.1, (hAs p hp).1.1, (hAs p hp).1.2.le, fun q hq => hm hq⟩
  obtain ⟨τ, hτ, hτI⟩ := exists_params (Fin c)
  have hτμ : ∀ i, μ * τ i ∈ Ioo 0 μ := fun i =>
    ⟨mul_pos hμ (hτI i).1, mul_lt_of_lt_one_right hμ (hτI i).2⟩
  have hmem : ∀ z : Fin m ⊕ Fin n, mark z ∈ A := fun z =>
    connectedComponentIn_subset _ _ ((mark_mem_component_iff h hE z z).2 (Or.inl rfl))
  have hcomp : ∀ z : Fin m ⊕ Fin n, connectedComponentIn A (mark z) ∈ components A := fun z =>
    ⟨_, hmem z, rfl⟩
  have hdis : ∀ z w, w ≠ z → w ≠ E.1 z →
      Disjoint (connectedComponentIn A (mark z)) (connectedComponentIn A (mark w)) :=
    fun z w h1 h2 => disjoint_left.2 fun p hp hp' => by
      have e := eq_of_mem_components (hcomp z) (hcomp w) hp hp'
      exact ((mark_mem_component_iff h hE z w).1 (e ▸ mem_connectedComponentIn (hmem w))).elim h1 h2
  obtain ⟨k', arc', circle, h', hE', -⟩ := exists_isParametrisation E.2.1 E.2.2.1
    (K := fun z => connectedComponentIn A (mark z))
    (O := fun i : Fin c => {(μ * τ i, (1 / 2 : ℝ))})
    (fun z => ⟨isCompact_of_mem_components hAc (hcomp z),
      isConnected_connectedComponentIn_iff.2 (hmem z), fun p hp =>
        ⟨Ioo_subset_Icc_self (hAs p (connectedComponentIn_subset _ _ hp)).1,
          (hAs p (connectedComponentIn_subset _ _ hp)).2⟩⟩)
    (fun z => mem_connectedComponentIn (hmem z))
    (fun z => (connectedComponentIn_eq ((mark_mem_component_iff h hE z _).2 (Or.inr rfl))).symm)
    (fun i => ⟨isCompact_singleton, isConnected_singleton, singleton_subset_iff.2
      ⟨⟨(hτμ i).1.le, (hτμ i).2.le.trans hμ1⟩, by norm_num⟩⟩) hdis
    (fun z i => disjoint_singleton_right.2 fun hp =>
      (hτμ i).2.not_ge (hμA _ (connectedComponentIn_subset _ _ hp)))
    (fun i j hij => disjoint_singleton.2 fun e => hij (hτ (mul_left_cancel₀ hμ.ne'
      (congrArg Prod.fst e)))) one_pos
  exact ⟨_, isPlanarTangle_of_isParametrisation h' hE'⟩

/-- A subset of the square that consists of compact connected pieces has as many components without
boundary points as there are circles, and each of its other components joins two paired points. -/
theorem ncard_circleComponents_of_isPlanarTangle {C : Set (ℝ × ℝ)}
    (h : Canon.Skein.IsPlanarTangle (fun i : Fin m => ((i : ℝ) + 1) / (m + 1))
      (fun j : Fin n => ((j : ℝ) + 1) / (n + 1)) 0 1 C D c) :
    (circleComponents m n C).ncard = c ∧
      ∀ z, mark (D.partner z) ∈ connectedComponentIn C (mark z) := by
  obtain ⟨P, -, hP, he, hKK, hKO, hOO, -, -⟩ := exists_components h
  simp only [stripEnd_eq] at he
  have hmem : ∀ s, P s ∈ components C := fun s => hP ▸ mem_range_self s
  have hcomp : ∀ s, ∀ p ∈ P s, connectedComponentIn C p = P s := fun s p hp => by
    obtain ⟨q, -, e⟩ := hmem s
    rw [← e] at hp ⊢
    exact (connectedComponentIn_eq hp).symm
  refine ⟨?_, fun z => ?_⟩
  · have hcirc : circleComponents m n C = range fun i => P (inr i) := by
      ext S
      constructor
      · rintro ⟨hS, hd⟩
        obtain ⟨z | i, rfl⟩ : S ∈ range P := hP ▸ hS
        · exact (disjoint_left.1 hd (he z) (range_mark (m := m) (n := n) ▸ mem_range_self z)).elim
        · exact mem_range_self i
      · rintro ⟨i, rfl⟩
        refine ⟨hmem _, disjoint_left.2 fun p hp hp' => ?_⟩
        rw [← range_mark] at hp'
        obtain ⟨w, rfl⟩ := hp'
        exact hKO w i (eq_of_mem_components (hmem _) (hmem _) (he w) hp)
    rw [hcirc, ← image_univ, ncard_image_of_injective _ hOO, ncard_univ, Nat.card_fin]
  · rw [hcomp _ _ (he z), (hKK z _).2 (Or.inr rfl)]
    exact he _

/-- A subset of the square is an official planar tangle of a Temperley–Lieb diagram with `c` circles
exactly if it is a smoothly embedded 1-manifold and consists of compact connected pieces, one for
each arc of the planar matching and `c` others. -/
theorem isPlanarTangle_matchingEquiv_iff (D : Canon.PlanarMatching m n) (C : Set (ℝ × ℝ)) :
    Published2.TemperleyLieb.IsPlanarTangle (matchingEquiv m n D) c C ↔
      IsEmbeddedDiagram m n C ∧
        Canon.Skein.IsPlanarTangle (fun i : Fin m => ((i : ℝ) + 1) / (m + 1))
          (fun j : Fin n => ((j : ℝ) + 1) / (n + 1)) 0 1 C D c := by
  constructor
  · rintro ⟨hC, hc, hj⟩
    refine ⟨hC, ?_⟩
    obtain ⟨a, c', arc, circle, h, rfl⟩ := hC
    obtain rfl : c' = c := h.ncard_circleComponents.symm.trans hc
    obtain ⟨f, hf⟩ := exists_joins_of_isParametrisation h
    refine isPlanarTangle_of_joins h ?_
    convert hf using 1
    funext x
    have := hj x
    rw [endPoint_eq, endPoint_eq, mark_mem_component_iff h hf] at this
    exact this.resolve_left (D.partner_ne x)
  · rintro ⟨hC, h⟩
    obtain ⟨h₁, h₂⟩ := ncard_circleComponents_of_isPlanarTangle h
    exact ⟨hC, h₁, fun x => by rw [endPoint_eq, endPoint_eq]; exact h₂ x⟩

/-- **The planar tangles of the proofs are the compact sets with the components of an official
planar tangle.**  A subset `T` of the strip between the levels `a` and `b` is a planar tangle of the
proofs for the diagram `D` and `c` circles, with ends at the positions `x` below and `y` above,
exactly if it is compact, meets the sides of the strip in these ends alone, and its components
correspond to those of an official planar tangle of `D` with `c` circles, the component of each end
to that of the chosen point with the same name.  Conversely `isPlanarTangle_matchingEquiv_iff`
describes the official planar tangles by those of the proofs. -/
theorem isPlanarTangle_iff (x : Fin m → ℝ) (y : Fin n → ℝ) (a b : ℝ) (T : Set (ℝ × ℝ))
    (D : Canon.PlanarMatching m n) (c : ℕ) :
    Canon.Skein.IsPlanarTangle x y a b T D c ↔
      IsCompact T ∧ (∀ p ∈ T, p.2 ∈ Icc a b) ∧
      T ∩ {p | p.2 = a ∨ p.2 = b} = range (Canon.Skein.stripEnd x y a b) ∧
      ∃ C, Published2.TemperleyLieb.IsPlanarTangle (matchingEquiv m n D) c C ∧
        ∃ β, BijOn β (components C) (components T) ∧ ∀ z, Canon.Skein.stripEnd x y a b z ∈
          β (connectedComponentIn C (Published2.TemperleyLieb.endPoint z)) := by
  -- the pieces of an official planar tangle
  have hoff : ∀ {C}, Published2.TemperleyLieb.IsPlanarTangle (matchingEquiv m n D) c C →
      ∃ Q : (Fin m ⊕ Fin n) ⊕ Fin c → Set (ℝ × ℝ), range Q = components C ∧
        (∀ z, connectedComponentIn C (Published2.TemperleyLieb.endPoint z) = Q (inl z)) ∧
        (∀ z w, Q (inl z) = Q (inl w) ↔ w = z ∨ w = D.partner z) ∧
        (∀ z i, Q (inl z) ≠ Q (inr i)) ∧ ∀ i j, Q (inr i) = Q (inr j) → i = j := fun {C} hC => by
    obtain ⟨Q, -, hQ, he, hKK, hKO, hOO, -, -⟩ :=
      exists_components ((isPlanarTangle_matchingEquiv_iff D C).1 hC).2
    refine ⟨Q, hQ, fun z => ?_, hKK, hKO, hOO⟩
    have hz : Published2.TemperleyLieb.endPoint z ∈ Q (inl z) := by
      rw [endPoint_eq, ← stripEnd_eq]
      exact he z
    obtain ⟨q, -, e⟩ : Q (inl z) ∈ components C := hQ ▸ mem_range_self _
    rw [← e] at hz ⊢
    exact (connectedComponentIn_eq hz).symm
  constructor
  · intro h
    obtain ⟨P, hT, hP, he, hKK, hKO, hOO, hab, hs⟩ := exists_components h
    obtain ⟨C, hC⟩ := exists_isPlanarTangle (matchingEquiv m n D) c
    obtain ⟨Q, hQ, heQ, hKK', hKO', hOO'⟩ := hoff hC
    have hker : ∀ s t, Q s = Q t ↔ P s = P t := by
      rintro (z | i) (w | j)
      · rw [hKK, hKK']
      · exact iff_of_false (hKO' z j) (hKO z j)
      · exact iff_of_false (hKO' w i).symm (hKO w i).symm
      · exact ⟨fun h => by rw [hOO' i j h], fun h => by rw [hOO i j h]⟩
    obtain ⟨β, hβ⟩ := (factorsThrough_iff P).1 fun s t h => (hker s t).1 h
    have hβ' : ∀ s, β (Q s) = P s := fun s => (congrFun hβ s).symm
    refine ⟨hT, hab, hs, C, hC, β, ?_, fun z => by rw [heQ, hβ']; exact he z⟩
    rw [← hQ, ← hP]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨s, (hβ' s).symm⟩
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
      rw [hβ', hβ'] at h
      exact (hker s t).2 h
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, mem_range_self s, hβ' s⟩
  · rintro ⟨hT, hab, hs, C, hC, β, hβ, he⟩
    obtain ⟨Q, hQ, heQ, hKK, hKO, hOO⟩ := hoff hC
    have hinj : ∀ {s t}, β (Q s) = β (Q t) ↔ Q s = Q t := fun {s t} =>
      hβ.injOn.eq_iff (hQ ▸ mem_range_self s) (hQ ▸ mem_range_self t)
    refine isPlanarTangle_of_components (P := β ∘ Q) hT ?_ (fun z => by simpa [heQ] using he z)
      (fun z w => hinj.trans (hKK z w)) (fun z i => mt hinj.1 (hKO z i))
      (fun i j h => hOO i j (hinj.1 h)) hab hs
    rw [range_comp, hQ, hβ.image_eq]

/-- **The planar tangles of the proofs are limits of official ones.**  Let the ends of a strip be
numbered from the left.  For a planar tangle `T` of the proofs, the unit square can be drawn in the
strip such that there are, as near to `T` as one likes, official planar tangles of the same diagram
with as many circles. -/
theorem exists_isPlanarTangle_near (hx : StrictMono x) (hy : StrictMono y) (hab : a < b)
    (h : Canon.Skein.IsPlanarTangle x y a b T D c) :
    ∃ g, IsStripChart x y a b g ∧ ∀ ε > 0, ∃ C,
      Published2.TemperleyLieb.IsPlanarTangle (matchingEquiv m n D) c C ∧
        hausdorffEDist (g '' C) T ≤ ENNReal.ofReal ε := by
  obtain ⟨K, O, hT, hK, hO, hKK, hKO, hOO⟩ := h.exists_pieces
  obtain ⟨-, hTc, -, -, -, -, -, hTab, -⟩ := exists_components h
  obtain ⟨R, hR⟩ := (hTc.image continuous_fst).isBounded.exists_norm_le
  obtain ⟨g, hg, hgQ⟩ := exists_isStripChart hx hy hab R
  have hKT : ∀ z, K z ⊆ T := fun z => hT ▸ (subset_iUnion K z).trans subset_union_left
  have hOT : ∀ i, O i ⊆ T := fun i => hT ▸ (subset_iUnion O i).trans subset_union_right
  have hsub : ∀ S ⊆ T, g.symm '' S ⊆ Icc 0 1 ×ˢ Icc 0 1 := fun S hS => image_subset_iff.2
    fun p hp => hgQ p (hR _ ⟨p, hS hp, rfl⟩) (hTab p (hS hp))
  refine ⟨g, hg, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc.prod
    isCompact_Icc).uniformContinuousOn_of_continuous (f := g) (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    g.continuous.continuousOn) ε hε
  have hc := g.symm.continuous
  obtain ⟨k, arc, circle, hC, hD, hd⟩ := exists_isParametrisation D.partner_partner D.partner_ne
    (K := fun z => g.symm '' K z) (O := fun i => g.symm '' O i)
    (fun z => ⟨(hK z).1.image hc, (hK z).2.1.image _ hc.continuousOn, hsub _ (hKT z)⟩)
    (fun z => ⟨_, (hK z).2.2.1, by
      rw [show Canon.Skein.stripEnd x y a b z = g (mark z) from (hg.apply_endPoint z).symm]
      exact g.symm_apply_apply _⟩)
    (fun z => congrArg _ (hK z).2.2.2.1)
    (fun i => ⟨(hO i).1.image hc, (hO i).2.1.image _ hc.continuousOn, hsub _ (hOT i)⟩)
    (fun z w h1 h2 => (disjoint_image_iff g.symm.injective).2 (hKK z w h1 h2))
    (fun z i => (disjoint_image_iff g.symm.injective).2 (hKO z i))
    (fun i j hij => (disjoint_image_iff g.symm.injective).2 (hOO hij)) (half_pos hδ)
  refine ⟨_, isPlanarTangle_of_isParametrisation hC hD, ?_⟩
  rw [← image_iUnion, ← image_iUnion, ← image_union, ← hT] at hd
  replace hd := hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).2 (half_lt_self hδ))
  have key : ∀ p ∈ picture arc circle, ∀ q ∈ T, edist p (g.symm q) < ENNReal.ofReal δ →
      edist (g p) q ≤ ENNReal.ofReal ε := fun p hp q hq hpq => by
    have := hgδ p ((mem_of_mem_picture hC hp).imp_left (Ioo_subset_Icc_self ·)) _
      (hsub T subset_rfl ⟨q, hq, rfl⟩) (edist_lt_ofReal.1 hpq)
    rw [g.apply_symm_apply] at this
    exact (edist_lt_ofReal.2 this).le
  refine hausdorffEDist_le_of_mem_edist ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ := exists_edist_lt_of_hausdorffEDist_lt hp hd
    exact ⟨q, hq, key p hp q hq hpq⟩
  · rw [hausdorffEDist_comm] at hd
    obtain ⟨p, hp, hpq⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_image_of_mem g.symm hq) hd
    rw [edist_comm] at hpq
    exact ⟨g p, ⟨p, hp, rfl⟩, (edist_comm _ _).trans_le (key p hp q hq hpq)⟩

/-- A point of the open square is a planar tangle of the proofs with one circle and no ends, but no
official one. -/
theorem isPlanarTangle_singleton (x y : Fin 0 → ℝ) (D : Canon.PlanarMatching 0 0) :
    Canon.Skein.IsPlanarTangle x y 0 1 {(1 / 2, 1 / 2)} D 1 ∧
      ¬ Published2.TemperleyLieb.IsPlanarTangle (matchingEquiv 0 0 D) 1 {(1 / 2, 1 / 2)} := by
  refine ⟨⟨isEmptyElim, fun _ => {(1 / 2, 1 / 2)}, by simp, isEmptyElim, fun _ =>
    ⟨isCompact_singleton, isConnected_singleton, by norm_num⟩, isEmptyElim, isEmptyElim,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩, ?_⟩
  rintro ⟨⟨k, c, arc, circle, h, e⟩, hc, -⟩
  rw [← e, h.ncard_circleComponents] at hc
  subst hc
  have hconst : circle 0 = fun _ => (1 / 2, 1 / 2) := funext fun t => by
    have : circle 0 t ∈ picture arc circle := Or.inr (mem_iUnion.2 ⟨0, t, rfl⟩)
    rwa [e] at this
  exact (h.2.1 0).2.2.1 0 (by rw [hconst, deriv_const])

end Published2.Links.TemperleyLieb
