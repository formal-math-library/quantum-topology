/-
Lemmas only: the faces of an acute sector at a vertex.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSides

/-!
# The faces of an acute sector

On each axis an acute sector at a vertex has a side beyond which it reaches no sheet.  So its
octants on one side of an axis are joined round the edge there, two of its faces that leave the
vertex along a common edge are joined round that edge, and all its faces are chained by common
edges.

## Main results

* `FloerLinks.Lattice.IsAcuteAt.reflTransGen_isEdgeStep`: octants on one side are joined.
* `FloerLinks.Lattice.IsAcuteAt.edgeJoinedAt`: faces with a common edge are joined.
* `FloerLinks.Lattice.IsAcuteAt.isNegConnectedAt_of_uniform`: one sign in a sector.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

variable {sheets : Set Square} {neg : Square → Bool} {v : Vertex} {o a b : Octant} {p q r : Plane}

/-- A sector reaches sheets on an axis from one side at most. -/
theorem IsAcuteAt.exists_side (h : IsAcuteAt sheets v) (o : Octant) (p : Plane) :
    ∃ t : Bool, ∀ a, SameSector sheets v o a → a.side p ≠ t → ¬IsExposed sheets v a p := by
  by_cases he : ∃ b, SameSector sheets v o b ∧ IsExposed sheets v b p
  · obtain ⟨b, hb, heb⟩ := he
    exact ⟨b.side p, fun a ha hne hea => hne (h a b p (ha.symm.trans hb) hea heb)⟩
  · exact ⟨true, fun a ha _ hea => he ⟨a, ha, hea⟩⟩

/-- In an acute sector the octants on one side of an axis are joined round the edge there. -/
theorem IsAcuteAt.reflTransGen_isEdgeStep (h : IsAcuteAt sheets v) (ha : SameSector sheets v o a)
    (hb : SameSector sheets v o b) (hr : a.side r = b.side r) :
    Relation.ReflTransGen (IsEdgeStep sheets v r) a b := by
  choose t ht using h.exists_side o
  have hsymm : ∀ {c d}, Relation.ReflTransGen (IsEdgeStep sheets v r) c d →
      Relation.ReflTransGen (IsEdgeStep sheets v r) d c := fun hcd => by
    refine Relation.ReflTransGen.mono (fun c d hcd => ?_) _ _ hcd.swap
    obtain ⟨q, hqr, hq, rfl⟩ := hcd
    exact ⟨q, hqr, fun he => hq (isExposed_flip_iff.1 he), by simp⟩
  have move : ∀ q, q ≠ r → ∀ c, SameSector sheets v o c → ∃ c', SameSector sheets v o c' ∧
      Relation.ReflTransGen (IsEdgeStep sheets v r) c c' ∧ c'.side q = t q ∧
      ∀ q', q' ≠ q → c'.side q' = c.side q' := by
    intro q hq c hc
    by_cases hct : c.side q = t q
    · exact ⟨c, hc, .refl, hct, fun _ _ => rfl⟩
    · have he := ht q c hc hct
      refine ⟨c.flip q, hc.trans (SameSector.flip he), .single ⟨q, hq, he, rfl⟩, ?_,
        fun q' hq' => c.side_flip_of_ne hq'⟩
      rw [Octant.side_flip_self]
      cases hb : c.side q <;> cases hq' : t q <;> simp_all
  obtain ⟨q₁, q₂, hq₁, hq₂, hne, hall⟩ :
      ∃ q₁ q₂ : Plane, q₁ ≠ r ∧ q₂ ≠ r ∧ q₁ ≠ q₂ ∧ ∀ q, q = r ∨ q = q₁ ∨ q = q₂ := by
    cases r
    exacts [⟨.xz, .yz, by decide, by decide, by decide, fun q => by cases q <;> simp⟩,
      ⟨.xy, .yz, by decide, by decide, by decide, fun q => by cases q <;> simp⟩,
      ⟨.xy, .xz, by decide, by decide, by decide, fun q => by cases q <;> simp⟩]
  have main : ∀ c, SameSector sheets v o c → ∃ c',
      Relation.ReflTransGen (IsEdgeStep sheets v r) c c' ∧ c'.side r = c.side r ∧
        c'.side q₁ = t q₁ ∧ c'.side q₂ = t q₂ := by
    intro c hc
    obtain ⟨c₁, hc₁, r₁, e₁, k₁⟩ := move q₁ hq₁ c hc
    obtain ⟨c₂, -, r₂, e₂, k₂⟩ := move q₂ hq₂ c₁ hc₁
    exact ⟨c₂, r₁.trans r₂, (k₂ r hq₂.symm).trans (k₁ r hq₁.symm), (k₂ q₁ hne).trans e₁, e₂⟩
  obtain ⟨a', ra, a₀, a₁, a₂⟩ := main a ha
  obtain ⟨b', rb, b₀, b₁, b₂⟩ := main b hb
  have e : a' = b' := by
    have key : ∀ q, a'.side q = b'.side q := fun q => by
      rcases hall q with rfl | rfl | rfl
      exacts [a₀.trans (hr.trans b₀.symm), a₁.trans b₁.symm, a₂.trans b₂.symm]
    exact Prod.ext (key .yz) (Prod.ext (key .xz) (key .xy))
  exact ra.trans (e ▸ hsymm rb)

/-- **Two faces of an acute sector with a common edge are joined round it.** -/
theorem IsAcuteAt.edgeJoinedAt (h : IsAcuteAt sheets v) (hab : SameSector sheets v a b)
    (hb : IsNegFace sheets neg v b q) (hp : p ≠ r) (hq : q ≠ r) (hr : a.side r = b.side r) :
    EdgeJoinedAt sheets neg v (a, p) (b, q) :=
  ⟨hb, r, hp, hq, h.reflTransGen_isEdgeStep .refl hab hr⟩

/-- Two faces of one octant are joined round their common edge. -/
theorem IsAcuteAt.edgeJoinedAt_self (h : IsAcuteAt sheets v) (hb : IsNegFace sheets neg v a q)
    (p : Plane) : EdgeJoinedAt sheets neg v (a, p) (a, q) := by
  obtain ⟨r, hp, hq⟩ : ∃ r : Plane, p ≠ r ∧ q ≠ r := by
    cases p <;> cases q <;>
      first
        | exact ⟨.xy, by decide, by decide⟩
        | exact ⟨.xz, by decide, by decide⟩
        | exact ⟨.yz, by decide, by decide⟩
  exact h.edgeJoinedAt .refl hb hp hq rfl

/-- Two faces that leave the vertex along a common edge. -/
def sharesEdge (f g : Octant × Plane) : Bool :=
  [Plane.xy, Plane.xz, Plane.yz].any fun r =>
    decide (f.2 ≠ r) && decide (g.2 ≠ r) && (f.1.side r == g.1.side r)

/-- The octant is in the body with the given eight values. -/
def inBody (n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : Bool) (o : Octant) : Bool :=
  bif o.1 then (bif o.2.1 then (bif o.2.2 then n₇ else n₆) else (bif o.2.2 then n₅ else n₄))
  else (bif o.2.1 then (bif o.2.2 then n₃ else n₂) else (bif o.2.2 then n₁ else n₀))

/-- The twenty-four faces at a vertex, seen from their octants. -/
def allFaces : List (Octant × Plane) :=
  [false, true].flatMap fun x => [false, true].flatMap fun y => [false, true].flatMap fun z =>
    [Plane.xy, Plane.xz, Plane.yz].map fun p => ((x, y, z), p)

/-- Every face is in the list. -/
theorem mem_allFaces (f : Octant × Plane) : f ∈ allFaces := by
  obtain ⟨⟨x, y, z⟩, p⟩ := f
  cases x <;> cases y <;> cases z <;> cases p <;> simp [allFaces]

/-- The faces of a body. -/
def bodyFaces (N : Octant → Bool) : List (Octant × Plane) :=
  allFaces.filter fun f => N f.1 && !N (f.1.flip f.2)

/-- The faces reached from some of them in one more step. -/
def nextFaces (F S : List (Octant × Plane)) : List (Octant × Plane) :=
  F.filter fun g => S.any fun f => sharesEdge f g

/-- On each axis the body is closed under the step to one side. -/
def isDownBody (N : Octant → Bool) : Bool :=
  [Plane.xy, Plane.xz, Plane.yz].all fun p => [false, true].any fun t =>
    allFaces.all fun f => !(decide (f.2 = p) && N f.1 && (f.1.side p != t)) || N (f.1.flip p)

/-- The faces of every closed body are reached from the first one in three steps. -/
theorem bodyFaces_connected : ∀ n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : Bool,
    isDownBody (inBody n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇) = true →
      (let F := bodyFaces (inBody n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇)
      let S := nextFaces F (nextFaces F (nextFaces F F.head?.toList))
      F.all fun g => S.contains g) = true := by
  decide +kernel

/-- Steps along common edges among the given faces. -/
def EdgeStepIn (F : List (Octant × Plane)) (f g : Octant × Plane) : Prop :=
  g ∈ F ∧ f ∈ F ∧ sharesEdge f g = true

/-- Sharing an edge is symmetric. -/
theorem sharesEdge_comm (f g : Octant × Plane) : sharesEdge f g = sharesEdge g f := by
  simp only [sharesEdge, List.any_cons, List.any_nil]
  rw [Bool.and_comm (decide (f.2 ≠ Plane.xy)), Bool.and_comm (decide (f.2 ≠ Plane.xz)),
    Bool.and_comm (decide (f.2 ≠ Plane.yz))]
  simp only [Bool.beq_comm]

/-- All faces of a closed body are chained by common edges. -/
theorem reflTransGen_edgeStepIn {N : Octant → Bool} (hN : isDownBody N = true)
    {f g : Octant × Plane} (hf : f ∈ bodyFaces N) (hg : g ∈ bodyFaces N) :
    Relation.ReflTransGen (EdgeStepIn (bodyFaces N)) f g := by
  have hN' : N = inBody (N (false, false, false)) (N (false, false, true)) (N (false, true, false))
      (N (false, true, true)) (N (true, false, false)) (N (true, false, true))
      (N (true, true, false)) (N (true, true, true)) :=
    funext fun ⟨x, y, z⟩ => by cases x <;> cases y <;> cases z <;> rfl
  have hall := bodyFaces_connected _ _ _ _ _ _ _ _ (hN' ▸ hN)
  rw [← hN'] at hall
  set F := bodyFaces N with hF
  obtain ⟨f₀, rest, hcons⟩ : ∃ f₀ rest, F = f₀ :: rest := List.exists_cons_of_ne_nil
    (List.ne_nil_of_mem hf)
  have hf₀ : f₀ ∈ F := hcons ▸ List.mem_cons_self
  have grow : ∀ S, (∀ x ∈ S, x ∈ F ∧ Relation.ReflTransGen (EdgeStepIn F) f₀ x) →
      ∀ x ∈ nextFaces F S, x ∈ F ∧ Relation.ReflTransGen (EdgeStepIn F) f₀ x := by
    intro S hS x hx
    simp only [nextFaces, List.mem_filter, List.any_eq_true] at hx
    obtain ⟨hxF, y, hy, hyx⟩ := hx
    exact ⟨hxF, (hS y hy).2.tail ⟨hxF, (hS y hy).1, hyx⟩⟩
  have reach : ∀ x ∈ F, Relation.ReflTransGen (EdgeStepIn F) f₀ x := fun x hx => by
    simp only [List.all_eq_true, List.contains_iff_mem] at hall
    refine (grow _ (grow _ (grow _ ?_)) x (hall x hx)).2
    intro y hy
    simp [hcons] at hy
    subst hy
    exact ⟨hf₀, .refl⟩
  refine Relation.ReflTransGen.trans ?_ (reach g hg)
  refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ (reach f hf).swap
  exact ⟨hxy.2.1, hxy.1, (sharesEdge_comm x y).trans hxy.2.2⟩

open Classical in
/-- **One sign in a sector.**  If all faces of an acute sector have one sign, its negative faces
are chained by common edges. -/
theorem IsAcuteAt.reflTransGen_edgeJoinedAt (h : IsAcuteAt sheets v) {o' : Octant} {p' : Plane}
    (hs : SameSector sheets v o o') (hp : IsNegFace sheets neg v o p)
    (hp' : IsNegFace sheets neg v o' p')
    (hsign : ∀ a b p q, SameSector sheets v o a → SameSector sheets v o b →
      IsExposed sheets v a p → IsExposed sheets v b q → IsNegFace sheets neg v a p →
        IsNegFace sheets neg v b q) :
    Relation.ReflTransGen (EdgeJoinedAt sheets neg v) (o, p) (o', p') := by
  let N : Octant → Bool := fun a => decide (SameSector sheets v o a)
  have hmem : ∀ a, N a = true ↔ SameSector sheets v o a := fun a => decide_eq_true_iff
  have hN : isDownBody N = true := by
    simp only [isDownBody, List.all_eq_true, List.any_eq_true]
    intro p _
    obtain ⟨t, ht⟩ := h.exists_side o p
    refine ⟨t, by cases t <;> simp, fun f _ => ?_⟩
    by_cases hf : f.2 = p ∧ SameSector sheets v o f.1 ∧ f.1.side p ≠ t
    · obtain ⟨-, hf₂, hf₃⟩ := hf
      simp [(hmem _).2 (hf₂.trans (SameSector.flip (ht _ hf₂ hf₃)))]
    · simp only [N, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not,
        bne_eq_false_iff_eq]
      left
      tauto
  have hface : ∀ a q, (a, q) ∈ bodyFaces N ↔
      SameSector sheets v o a ∧ IsExposed sheets v a q := by
    intro a q
    simp only [bodyFaces, List.mem_filter, mem_allFaces, true_and, Bool.and_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, hmem]
    refine and_congr_right fun ha => ?_
    constructor
    · intro hn
      by_contra he
      exact hn (ha.trans (SameSector.flip he))
    · exact fun he hfl => (h.sameSector_flip_iff.1 (ha.symm.trans hfl)) he
  have hchain := reflTransGen_edgeStepIn hN ((hface o p).2 ⟨.refl, hp.1⟩)
    ((hface o' p').2 ⟨hs, hp'.1⟩)
  refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ hchain
  obtain ⟨hy, hx, hxy⟩ := hxy
  obtain ⟨hxs, hxe⟩ := (hface x.1 x.2).1 hx
  obtain ⟨hys, hye⟩ := (hface y.1 y.2).1 hy
  simp only [sharesEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxy
  obtain ⟨r, -, ⟨hxr, hyr⟩, hr⟩ := hxy
  exact h.edgeJoinedAt (hxs.symm.trans hys) (hsign o _ p _ .refl hys hp.1 hye hp) hxr hyr hr

/-- If all faces of each acute sector have one sign, the negative faces of each sector are chained
by common edges. -/
theorem IsAcuteAt.isNegConnectedAt_of_uniform (h : IsAcuteAt sheets v)
    (hsign : ∀ o a b p q, SameSector sheets v o a → SameSector sheets v o b →
      IsExposed sheets v a p → IsExposed sheets v b q → IsNegFace sheets neg v a p →
        IsNegFace sheets neg v b q) :
    IsNegConnectedAt sheets neg v :=
  fun o _ _ _ hs hp hp' => h.reflTransGen_edgeJoinedAt hs hp hp' (hsign o)

end FloerLinks.Lattice
