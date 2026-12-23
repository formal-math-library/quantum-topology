/-
The relators of Jacobi diagrams: those of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.DiagramIso
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Space

/-!
# The relators of Jacobi diagrams

The proofs divide by the combinations of Jacobi diagrams in `Canon.FiniteType.jacobiRelations`, the
official space `JacobiSpace` by those in `JacobiDiagram.Relator` for `asihx = true`.  Both are the
same: isomorphic diagrams are equal, antisymmetry, IHX and STU, on every skeleton and for every set
of colours of the legs.  A diagram of the proofs is the official diagram `toOfficial`, and every
official diagram is isomorphic to such a diagram.

The proofs allow every edge between two trivalent vertices in a relation IHX, the official relator
asks for an edge between the half-edges with number `0`.  In a relation STU the proofs number the
points on the skeleton anew after the merging.  Up to isomorphism neither makes a difference.

## Main statements

* `Published2.Links.JacobiRelators.mem_span_jacobiRelations_iff`: a combination of diagrams of the
  proofs lies in the span of their relations exactly if the same combination of official diagrams
  lies in the span of the official relators.
* `Published2.Links.JacobiRelators.exists_isIso_toOfficial`: every official diagram is isomorphic to
  a diagram of the proofs.
-/

noncomputable section

open JacobiDiagram (HalfEdge)
open Canon.FiniteType.JacobiDiagram (End vertexEnd pointEnd legEnd)

namespace Published2.Links.JacobiRelators

open Published2.Links.JacobiDiagram

variable {X : TangleSkeleton} {C : Type*}

/-! ### Names for the half-edges -/

section Placement

variable {v l : ℕ} {k : Fin X.circles ⊕ Fin X.arcs → ℕ}

/-- Official names for the half-edges of a diagram of the proofs: the half-edges at a trivalent
vertex get the names of those at a trivalent vertex in the same cyclic order, the legs get names
with their colour, and the feet on a component get names on it in the same order. -/
structure IsPlacement (c : Fin l → C) (f : End v k l → HalfEdge X C) : Prop where
  /-- Different half-edges have different names. -/
  injective : Function.Injective f
  /-- The half-edges at a trivalent vertex keep their cyclic order. -/
  vertex (w : Fin v) : ∃ n r, ∀ i, f (vertexEnd w i) = .inner n (i + r)
  /-- The feet on a component keep their order. -/
  point (x) : ∃ t : Fin (k x) → ℕ, StrictMono t ∧ ∀ p, f (pointEnd x p) = .foot x (t p)
  /-- The legs keep their colours. -/
  leg (a : Fin l) : ∃ n, f (legEnd a) = .leg (c a) n

/-- The names used for a diagram of the proofs as an official diagram. -/
theorem isPlacement_halfEdge (c : Fin l → C) : IsPlacement c (halfEdge v k c) where
  injective := (halfEdge v k c).injective
  vertex w := ⟨w, 0, fun i => by rw [add_zero]; rfl⟩
  point _ := ⟨Fin.val, Fin.val_strictMono, fun _ => rfl⟩
  leg a := ⟨a, rfl⟩

/-- The renaming of the half-edges that renames the vertices by `ν`, turns the half-edges at the
vertex `n` by `ρ n`, renumbers the legs of the colour `y` by `τ y` and the feet on the component `x`
by `π x`. -/
def renameEnds (ν : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (τ : C → Equiv.Perm ℕ)
    (π : Fin X.circles ⊕ Fin X.arcs → Equiv.Perm ℕ) : Equiv.Perm (HalfEdge X C) where
  toFun
    | .inner n i => .inner (ν n) (i + ρ n)
    | .leg y n => .leg y (τ y n)
    | .foot x t => .foot x (π x t)
  invFun
    | .inner n i => .inner (ν.symm n) (i - ρ (ν.symm n))
    | .leg y n => .leg y ((τ y).symm n)
    | .foot x t => .foot x ((π x).symm t)
  left_inv := by rintro (⟨n, i⟩ | ⟨y, n⟩ | ⟨x, t⟩) <;> simp
  right_inv := by rintro (⟨n, i⟩ | ⟨y, n⟩ | ⟨x, t⟩) <;> simp

end Placement

/-- The official diagram `D` has the edges of the diagram `E` of the proofs, with the names `f` for
its half-edges, and no others.  For names with `IsPlacement`, which are different for different
half-edges and keep their kinds, orders and colours, `D` is then the diagram `E`; without it the
names may run together, and then this says little. -/
structure IsReading (D : JacobiDiagram X C) (E : Canon.FiniteType.JacobiDiagram (skeleton X) C)
    (f : E.Ends → HalfEdge X C) : Prop where
  /-- The edges are the same. -/
  pair (a : E.Ends) : D.pair (f a) = f (E.mate a)
  /-- Other half-edges are not in use. -/
  pair_eq (e : HalfEdge X C) : e ∉ Set.range f → D.pair e = e

variable {E E' : Canon.FiniteType.JacobiDiagram (skeleton X) C} {D D' : JacobiDiagram X C}
  {f g : E.Ends → HalfEdge X C}

/-- The half-edges in use are those with a name. -/
theorem IsReading.mem_ends (h : IsReading D E f) (hf : Function.Injective f) {e : HalfEdge X C} :
    e ∈ D.ends ↔ e ∈ Set.range f := by
  rw [← not_iff_not, ← D.pair_eq_self]
  refine ⟨?_, h.pair_eq e⟩
  rintro he ⟨a, rfl⟩
  exact E.mate_ne a (hf ((h.pair a).symm.trans he))

/-- A foot in use is a point of the diagram of the proofs. -/
theorem IsReading.exists_point (h : IsReading D E f) (hf : IsPlacement E.colour f) {x} {s : ℕ}
    (hs : .foot x s ∈ D.ends) : ∃ p, f (pointEnd x p) = .foot x s := by
  obtain ⟨⟨w, i⟩ | ⟨x', p⟩ | j, he⟩ := (h.mem_ends hf.injective).1 hs
  · obtain ⟨m, r, hm⟩ := hf.vertex w
    cases (hm i).symm.trans he
  · obtain ⟨t, -, ht⟩ := hf.point x'
    obtain ⟨rfl, -⟩ := HalfEdge.foot.inj ((ht p).symm.trans he)
    exact ⟨p, he⟩
  · obtain ⟨m, hm⟩ := hf.leg j
    cases hm.symm.trans he

/-- Two official diagrams that are the same diagram of the proofs, with other names for the
half-edges, are isomorphic. -/
theorem isIso_of_isReading (hf : IsPlacement E.colour f) (hg : IsPlacement E.colour g)
    (h : IsReading D E f) (h' : IsReading D' E g) : D.IsIso D' := by
  choose n r hn using hf.vertex
  choose m q hm using hg.vertex
  choose t ht hft using hf.point
  choose u hu hgu using hg.point
  choose a ha using hf.leg
  choose b hb using hg.leg
  have hninj : Function.Injective n := fun w w' hw => congrArg Prod.fst <| Sum.inl_injective <|
    hf.injective (a₁ := vertexEnd w (r w')) (a₂ := vertexEnd w' (r w)) <| by
      rw [hn, hn, hw, add_comm]
  have hminj : Function.Injective m := fun w w' hw => congrArg Prod.fst <| Sum.inl_injective <|
    hg.injective (a₁ := vertexEnd w (q w')) (a₂ := vertexEnd w' (q w)) <| by
      rw [hm, hm, hw, add_comm]
  obtain ⟨ν, hν⟩ := Equiv.Perm.exists_extending_pair n m hninj hminj
  have hπ := fun x => Equiv.Perm.exists_extending_pair (t x) (u x) (ht x).injective (hu x).injective
  choose π hπ using hπ
  have hτ : ∀ y, ∃ τ : Equiv.Perm ℕ, ∀ j : {j // E.colour j = y}, τ (a j) = b j := fun y =>
    Equiv.Perm.exists_extending_pair _ _ (fun i j hij => Subtype.ext <| Sum.inr_injective <|
      Sum.inr_injective <| hf.injective <| by
        rw [← legEnd, ← legEnd, ha, ha, hij, i.2, j.2]) fun i j hij => Subtype.ext <|
          Sum.inr_injective <| Sum.inr_injective <| hg.injective <| by
            rw [← legEnd, ← legEnd, hb, hb, hij, i.2, j.2]
  choose τ hτ using hτ
  let σ : Equiv.Perm (HalfEdge X C) := renameEnds ν (Function.extend n (fun w => q w - r w) 0) τ π
  have key : ∀ e, σ (f e) = g e := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
    · rw [hn, hm]
      change HalfEdge.inner (ν (n w)) (i + r w + Function.extend n _ 0 (n w)) = _
      rw [hν, hninj.extend_apply, add_add_sub_cancel]
    · rw [hft, hgu]
      exact congrArg _ (hπ x p)
    · rw [ha, hb]
      exact congrArg _ (hτ _ ⟨j, rfl⟩)
  have hfoot : ∀ {x s}, .foot x s ∈ D.ends → ∃ p, t x p = s := fun hs =>
    (h.exists_point hf hs).imp fun p hp => (HalfEdge.foot.inj ((hft _ p).symm.trans hp)).2
  refine ⟨σ, fun e => ?_, fun w => ⟨ν w, _, fun i => rfl⟩, fun y s => ⟨τ y s, rfl⟩,
    fun x => π x, fun x s => rfl, fun c s s' hs hs' hss => ?_,
    fun x s s' s'' hs hs' hs'' h₁ h₂ => ?_⟩
  · by_cases he : e ∈ Set.range f
    · obtain ⟨e, rfl⟩ := he
      rw [key, h'.pair, h.pair, key]
    · rw [h.pair_eq e he, h'.pair_eq]
      rintro ⟨e', he'⟩
      exact he ⟨e', σ.injective ((key e').trans he')⟩
  · obtain ⟨p, rfl⟩ := hfoot hs
    obtain ⟨p', rfl⟩ := hfoot hs'
    dsimp only
    rw [hπ, hπ]
    exact hu _ ((ht _).lt_iff_lt.1 hss)
  · obtain ⟨p, rfl⟩ := hfoot hs
    obtain ⟨p', rfl⟩ := hfoot hs'
    obtain ⟨p'', rfl⟩ := hfoot hs''
    dsimp only
    rw [hπ, hπ, hπ]
    exact .inl ⟨hu _ ((ht _).lt_iff_lt.1 h₁), hu _ ((ht _).lt_iff_lt.1 h₂)⟩

/-- Every choice of names gives an official diagram. -/
theorem IsPlacement.exists_isReading (hf : IsPlacement E.colour f) : ∃ D, IsReading D E f := by
  let F : E.Ends ↪ HalfEdge X C := ⟨f, hf.injective⟩
  have hF : ∀ a, E.mate_involutive.toPerm.viaEmbedding F (f a) = f (E.mate a) :=
    Equiv.Perm.viaEmbedding_apply _ F
  have hF' : ∀ e, e ∉ Set.range f → E.mate_involutive.toPerm.viaEmbedding F e = e :=
    Equiv.Perm.viaEmbedding_apply_of_notMem _ F
  refine ⟨⟨Finset.univ.map F, E.mate_involutive.toPerm.viaEmbedding F, fun e => ?_, fun e => ?_,
    fun n i i' h => ?_⟩, hF, hF'⟩
  · by_cases he : e ∈ Set.range f
    · obtain ⟨a, rfl⟩ := he
      rw [hF, hF, E.mate_mate]
    · rw [hF' e he, hF' e he]
  · by_cases he : e ∈ Set.range f
    · obtain ⟨a, rfl⟩ := he
      rw [hF]
      exact iff_of_false (fun h => E.mate_ne a (hf.injective h))
        fun h => h (Finset.mem_map_of_mem F (Finset.mem_univ a))
    · refine iff_of_true (hF' e he) fun h => he ?_
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
      exact ⟨a, ha⟩
  · obtain ⟨⟨w, j⟩ | ⟨x, p⟩ | a, -, h⟩ := Finset.mem_map.1 h
    · obtain ⟨m, r, hm⟩ := hf.vertex w
      obtain ⟨rfl, -⟩ := HalfEdge.inner.inj ((hm j).symm.trans h)
      exact Finset.mem_map.2 ⟨vertexEnd w (i' - r), Finset.mem_univ _,
        (hm _).trans (by rw [sub_add_cancel])⟩
    · obtain ⟨t, -, ht⟩ := hf.point x
      cases (ht p).symm.trans h
    · obtain ⟨m, hm⟩ := hf.leg a
      cases hm.symm.trans h

/-- Every official diagram is a diagram of the proofs with other names for the half-edges. -/
theorem exists_isReading (D : JacobiDiagram X C) :
    ∃ (E : Canon.FiniteType.JacobiDiagram (skeleton X) C) (f : E.Ends → HalfEdge X C),
      IsPlacement E.colour f ∧ IsReading D E f ∧ ∀ w, ∃ n, ∀ i, f (vertexEnd w i) = .inner n i := by
  let V : Finset ℕ := D.ends.preimage (fun n => .inner n 0) fun _ _ _ _ h =>
    (HalfEdge.inner.inj h).1
  let P (x) : Finset ℕ := D.ends.preimage (fun t => .foot x t) fun _ _ _ _ h =>
    (HalfEdge.foot.inj h).2
  let L : Finset (C × ℕ) := D.ends.preimage (fun q => .leg q.1 q.2) fun _ _ _ _ h =>
    Prod.ext (HalfEdge.leg.inj h).1 (HalfEdge.leg.inj h).2
  let c (a : Fin L.card) : C := (L.equivFin.symm a).1.1
  let f : End V.card (fun x => (P x).card) L.card → HalfEdge X C :=
    Sum.elim (fun q => .inner (V.orderEmbOfFin rfl q.1) q.2)
      (Sum.elim (fun q => .foot q.1 ((P q.1).orderEmbOfFin rfl q.2))
        fun a => .leg (c a) (L.equivFin.symm a).1.2)
  have hf : IsPlacement c f := by
    refine ⟨?_, fun w => ⟨V.orderEmbOfFin rfl w, 0, fun i => by rw [add_zero]; rfl⟩,
      fun x => ⟨(P x).orderEmbOfFin rfl, ((P x).orderEmbOfFin rfl).strictMono, fun p => rfl⟩,
      fun a => ⟨(L.equivFin.symm a).1.2, rfl⟩⟩
    rintro (⟨w, i⟩ | ⟨x, p⟩ | a) (⟨w', i'⟩ | ⟨x', p'⟩ | a') h
    · obtain ⟨h, rfl⟩ := HalfEdge.inner.inj h
      obtain rfl : w = w' := (V.orderEmbOfFin rfl).injective h
      rfl
    · cases h
    · cases h
    · cases h
    · obtain ⟨rfl, h⟩ := HalfEdge.foot.inj h
      obtain rfl : p = p' := ((P x).orderEmbOfFin rfl).injective h
      rfl
    · cases h
    · cases h
    · cases h
    · obtain ⟨h, h'⟩ := HalfEdge.leg.inj h
      rw [L.equivFin.symm.injective (Subtype.ext (Prod.ext h h'))]
  have hmem : ∀ e, e ∈ D.ends ↔ e ∈ Set.range f := by
    rintro (⟨n, i⟩ | ⟨y, n⟩ | ⟨x, t⟩)
    · have hn : n ∈ V ↔ .inner n i ∈ D.ends :=
        Finset.mem_preimage.trans ⟨D.inner_mem n 0 i, D.inner_mem n i 0⟩
      rw [← hn, ← Finset.mem_coe, ← V.range_orderEmbOfFin rfl]
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨vertexEnd w i, rfl⟩
      · rintro ⟨⟨w, j⟩ | ⟨x, p⟩ | a, h⟩
        · exact ⟨w, (HalfEdge.inner.inj h).1⟩
        · cases h
        · cases h
    · have hn : (y, n) ∈ L ↔ .leg y n ∈ D.ends := Finset.mem_preimage
      rw [← hn]
      constructor
      · exact fun h => ⟨legEnd (L.equivFin ⟨_, h⟩), by simp [f, c]⟩
      · rintro ⟨⟨w, j⟩ | ⟨x, p⟩ | a, h⟩
        · cases h
        · cases h
        · obtain ⟨rfl, rfl⟩ := HalfEdge.leg.inj h
          exact (L.equivFin.symm a).2
    · have hn : t ∈ P x ↔ .foot x t ∈ D.ends := Finset.mem_preimage
      rw [← hn, ← Finset.mem_coe, ← (P x).range_orderEmbOfFin rfl]
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨pointEnd x p, rfl⟩
      · rintro ⟨⟨w, j⟩ | ⟨x, p⟩ | a, h⟩
        · cases h
        · obtain ⟨rfl, hp⟩ := HalfEdge.foot.inj h
          exact ⟨p, hp⟩
        · cases h
  have hpair : ∀ a, ∃ b, f b = D.pair (f a) := fun a => (hmem _).1 <| by
    by_contra h
    have h' := (D.pair_eq_self _).2 h
    rw [D.pair_pair] at h'
    exact (D.pair_eq_self _).1 h'.symm ((hmem _).2 ⟨a, rfl⟩)
  choose m hm using hpair
  exact ⟨⟨V.card, fun x => (P x).card, L.card, c, m,
    fun a => hf.injective (by rw [hm, hm, D.pair_pair]),
    fun a h => (D.pair_eq_self _).1 (by rw [← hm, h]) ((hmem _).2 ⟨a, rfl⟩)⟩, f, hf,
    ⟨fun a => (hm a).symm, fun e he => (D.pair_eq_self e).2 (mt (hmem e).1 he)⟩,
    fun w => ⟨V.orderEmbOfFin rfl w, fun i => rfl⟩⟩

/-- The official diagram `D` is the diagram `E` of the proofs with some names for its
half-edges. -/
def Reads (D : JacobiDiagram X C) (E : Canon.FiniteType.JacobiDiagram (skeleton X) C) : Prop :=
  ∃ f, IsPlacement E.colour f ∧ IsReading D E f

/-- Two official diagrams that are the same diagram of the proofs are isomorphic. -/
theorem Reads.isIso (h : Reads D E) (h' : Reads D' E) : D.IsIso D' := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact isIso_of_isReading hf hg h h'

/-- A diagram of the proofs as an official diagram has the names `halfEdge`. -/
theorem isReading_toOfficial (E : Canon.FiniteType.JacobiDiagram (skeleton X) C) :
    IsReading (toOfficial E) E (halfEdge E.numVertices E.numPoints E.colour) where
  pair := pair_halfEdge E
  pair_eq _ he := Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he

/-- The official diagram `toOfficial E` is the diagram `E`. -/
theorem reads_toOfficial (E : Canon.FiniteType.JacobiDiagram (skeleton X) C) :
    Reads (toOfficial E) E :=
  ⟨_, isPlacement_halfEdge _, isReading_toOfficial E⟩

/-! ### Antisymmetry and IHX -/

/-- A renaming of the half-edges of an official diagram is a rewiring of the diagram of the
proofs. -/
theorem IsReading.isRelabel_iff (h : IsReading D E f) {σ : Equiv.Perm (HalfEdge X C)}
    {γ : Equiv.Perm E.Ends} (hσ : ∀ a, σ (f a) = f (γ a)) :
    JacobiDiagram.IsRelabel σ D D' ↔ IsReading D' (E.rewire γ) f := by
  have hrange : ∀ e, e ∈ Set.range f ↔ σ e ∈ Set.range f := fun e => by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨γ a, (hσ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨γ.symm a, σ.injective ?_⟩
      rw [hσ, γ.apply_symm_apply, ha]
  constructor
  · refine fun hD => ⟨fun a => ?_, fun e he => ?_⟩
    · obtain ⟨a, rfl⟩ := γ.surjective a
      rw [← hσ, hD, h.pair, hσ]
      exact congrArg f (E.rewire_mate γ a).symm
    · obtain ⟨e, rfl⟩ := σ.surjective e
      rw [hD, h.pair_eq e (mt (hrange e).1 he)]
  · refine fun hD e => ?_
    by_cases he : e ∈ Set.range f
    · obtain ⟨a, rfl⟩ := he
      rw [hσ, h.pair, hσ]
      exact (hD.pair _).trans (congrArg f (E.rewire_mate γ a))
    · rw [h.pair_eq e he, hD.pair_eq _ (mt (hrange e).2 he)]

open Classical in
/-- Every relation of antisymmetry of the proofs is an official one. -/
theorem exists_isAS (E : Canon.FiniteType.JacobiDiagram (skeleton X) C) (w : Fin E.numVertices) :
    ∃ D D', JacobiDiagram.IsAS D D' ∧ Reads D E ∧ Reads D' (E.flipVertex w) := by
  have hf : IsPlacement (E.flipVertex w).colour (halfEdge E.numVertices E.numPoints E.colour) :=
    isPlacement_halfEdge _
  obtain ⟨D', hD'⟩ := hf.exists_isReading
  refine ⟨toOfficial E, D', ⟨w, inner_mem_ends.2 w.2, ((isReading_toOfficial E).isRelabel_iff
    fun a => ?_).2 hD'⟩, reads_toOfficial E, _, hf, hD'⟩
  exact (halfEdge E.numVertices E.numPoints E.colour).injective.swap_apply (vertexEnd w 1)
    (vertexEnd w 2) a

/-- A trivalent vertex in use has a vertex of the proofs. -/
theorem exists_vertexEnd_eq (hf : IsPlacement E.colour f) (h : IsReading D E f)
    (hs : ∀ w, ∃ n, ∀ i, f (vertexEnd w i) = .inner n i) {n : ℕ} (hn : .inner n 0 ∈ D.ends) :
    ∃ w, ∀ i, f (vertexEnd w i) = .inner n i := by
  obtain ⟨⟨w, j⟩ | ⟨x, p⟩ | a, he⟩ := (h.mem_ends hf.injective).1 hn
  · obtain ⟨m, hm⟩ := hs w
    obtain ⟨rfl, -⟩ := HalfEdge.inner.inj ((hm j).symm.trans he)
    exact ⟨w, hm⟩
  · obtain ⟨t, -, ht⟩ := hf.point x
    cases (ht p).symm.trans he
  · obtain ⟨m, hm⟩ := hf.leg a
    cases hm.symm.trans he

open Classical in
/-- Every official relation of antisymmetry is one of the proofs. -/
theorem exists_of_isAS (h : JacobiDiagram.IsAS D D') :
    ∃ (E : Canon.FiniteType.JacobiDiagram (skeleton X) C) (w : Fin E.numVertices),
      Reads D E ∧ Reads D' (E.flipVertex w) := by
  obtain ⟨n, hn, hσ⟩ := h
  obtain ⟨E, f, hf, hR, hs⟩ := exists_isReading D
  obtain ⟨w, hw⟩ := exists_vertexEnd_eq hf hR hs hn
  refine ⟨E, w, ⟨f, hf, hR⟩, f, hf, (hR.isRelabel_iff fun a => ?_).1 hσ⟩
  rw [← hw, ← hw]
  exact hf.injective.swap_apply _ _ _

open Classical in
/-- Every IHX relation of the proofs is an official one. -/
theorem exists_isIHX (E : Canon.FiniteType.JacobiDiagram (skeleton X) C)
    {u w : Fin E.numVertices} {i j : Fin 3} (huw : u ≠ w)
    (h : E.mate (vertexEnd u i) = vertexEnd w j) :
    ∃ D₁ D₂ D₃, JacobiDiagram.IsIHX D₁ D₂ D₃ ∧ Reads D₁ E ∧
      Reads D₂ (E.rewire (E.ihxCycle u i w j)) ∧
      Reads D₃ (E.rewire (E.ihxCycle u i w j * E.ihxCycle u i w j)) := by
  let ρ (n : ℕ) : Fin 3 := if n = u then -i else if n = w then -j else 0
  let f : E.Ends → HalfEdge X C :=
    renameEnds 1 ρ 1 1 ∘ halfEdge E.numVertices E.numPoints E.colour
  have hfu : ∀ s, f (vertexEnd u (i + s)) = .inner u s := fun s => by
    change HalfEdge.inner (u : ℕ) (i + s + ρ u) = _
    rw [show ρ u = -i from if_pos rfl, add_comm i, add_neg_cancel_right]
  have hfw : ∀ s, f (vertexEnd w (j + s)) = .inner w s := fun s => by
    change HalfEdge.inner (w : ℕ) (j + s + ρ w) = _
    rw [show ρ w = -j from (if_neg fun h => huw (Fin.ext h.symm)).trans (if_pos rfl), add_comm j,
      add_neg_cancel_right]
  have hf : IsPlacement E.colour f := by
    refine ⟨(renameEnds 1 ρ 1 1).injective.comp (halfEdge _ _ _).injective,
      fun w => ⟨w, ρ w, fun i => rfl⟩, fun x => ⟨Fin.val, Fin.val_strictMono, fun p => rfl⟩,
      fun a => ⟨a, rfl⟩⟩
  let γ := E.ihxCycle u i w j
  have hf₂ : IsPlacement (E.rewire γ).colour f := hf
  have hf₃ : IsPlacement ((E.rewire γ).rewire γ).colour f := hf
  obtain ⟨D₁, hD₁⟩ := hf.exists_isReading
  obtain ⟨D₂, hD₂⟩ := hf₂.exists_isReading
  obtain ⟨D₃, hD₃⟩ := hf₃.exists_isReading
  have hγ : ∀ a, (Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1) :
      Equiv.Perm (HalfEdge X C)) (f a) = f (γ a) := fun a => by
    rw [← hfu, ← hfu, ← hfw, Equiv.Perm.mul_apply, hf.injective.swap_apply,
      hf.injective.swap_apply]
    rfl
  refine ⟨D₁, D₂, D₃, ⟨u, w, fun h => huw (Fin.ext h), ?_, (hD₁.isRelabel_iff hγ).2 hD₂,
    (hD₂.isRelabel_iff hγ).2 hD₃⟩, ⟨f, hf, hD₁⟩, ⟨f, hf, hD₂⟩, f, hf, hD₃⟩
  rw [← hfu, ← hfw, hD₁.pair, add_zero, h, add_zero]

open Classical in
/-- Every official IHX relation is one of the proofs. -/
theorem exists_of_isIHX {D₁ D₂ D₃ : JacobiDiagram X C} (h : JacobiDiagram.IsIHX D₁ D₂ D₃) :
    ∃ (E : Canon.FiniteType.JacobiDiagram (skeleton X) C) (u w : Fin E.numVertices),
      u ≠ w ∧ E.mate (vertexEnd u 0) = vertexEnd w 0 ∧ Reads D₁ E ∧
      Reads D₂ (E.rewire (E.ihxCycle u 0 w 0)) ∧
      Reads D₃ (E.rewire (E.ihxCycle u 0 w 0 * E.ihxCycle u 0 w 0)) := by
  obtain ⟨n, m, hnm, hp, h₁₂, h₂₃⟩ := h
  obtain ⟨E, f, hf, hR, hs⟩ := exists_isReading D₁
  have hp' : D₁.pair (.inner m 0) = .inner n 0 := by rw [← hp, D₁.pair_pair]
  obtain ⟨u, hu⟩ := exists_vertexEnd_eq hf hR hs (n := n) <| by
    by_contra h
    rw [← D₁.pair_eq_self, hp] at h
    exact hnm (HalfEdge.inner.inj h).1.symm
  obtain ⟨w, hw⟩ := exists_vertexEnd_eq hf hR hs (n := m) <| by
    by_contra h
    rw [← D₁.pair_eq_self, hp'] at h
    exact hnm (HalfEdge.inner.inj h).1
  have hγ : ∀ a, (Equiv.swap (.inner n 1) (.inner n 2) * Equiv.swap (.inner n 2) (.inner m 1) :
      Equiv.Perm (HalfEdge X C)) (f a) = f (E.ihxCycle u 0 w 0 a) := fun a => by
    rw [← hu, ← hu, ← hw, Equiv.Perm.mul_apply, hf.injective.swap_apply,
      hf.injective.swap_apply]
    rfl
  have hD₂ := (hR.isRelabel_iff hγ).1 h₁₂
  have hD₃ := (hD₂.isRelabel_iff hγ).1 h₂₃
  refine ⟨E, u, w, ?_, hf.injective ?_, ⟨f, hf, hR⟩, ⟨f, hf, hD₂⟩, f, hf, hD₃⟩
  · rintro rfl
    exact hnm (HalfEdge.inner.inj ((hu 0).symm.trans (hw 0))).1
  · rw [← hR.pair, hu, hp, hw]

/-! ### STU -/

section STU

open Classical

/-- The exchange of the half-edges `a` and `b` with two half-edges at the vertex `n`. -/
def stuSwap (n : ℕ) (a b : HalfEdge X C) : Equiv.Perm (HalfEdge X C) :=
  Equiv.swap (.inner n 2) a * Equiv.swap (.inner n 1) b

variable {n : ℕ} {a b : HalfEdge X C}

/-- The values of the exchange. -/
theorem stuSwap_values (hab : a ≠ b) (ha : ∀ k, a ≠ .inner n k) (hb : ∀ k, b ≠ .inner n k) :
    stuSwap n a b a = .inner n 2 ∧ stuSwap n a b b = .inner n 1 ∧ stuSwap n a b (.inner n 0) =
      .inner n 0 ∧ stuSwap n a b (.inner n 1) = b ∧ stuSwap n a b (.inner n 2) = a ∧
        ∀ e, e ≠ a → e ≠ b → e ≠ .inner n 1 → e ≠ .inner n 2 → stuSwap n a b e = e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun e h₁ h₂ h₃ h₄ => ?_⟩ <;> rw [stuSwap, Equiv.Perm.mul_apply]
  · rw [Equiv.swap_apply_of_ne_of_ne (ha 1) hab, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp) (ha 1).symm]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (hb 0).symm,
      Equiv.swap_apply_of_ne_of_ne (by simp) (ha 0).symm]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hb 2) hab.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (hb 2).symm, Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne h₃ h₂, Equiv.swap_apply_of_ne_of_ne h₄ h₁]

/-- The exchange is an involution. -/
theorem stuSwap_stuSwap (hab : a ≠ b) (ha : ∀ k, a ≠ .inner n k) (hb : ∀ k, b ≠ .inner n k)
    (e : HalfEdge X C) : stuSwap n a b (stuSwap n a b e) = e := by
  obtain ⟨h₁, h₂, -, h₃, h₄, h⟩ := stuSwap_values hab ha hb
  by_cases e₁ : e = a
  · rw [e₁, h₁, h₄]
  by_cases e₂ : e = b
  · rw [e₂, h₂, h₃]
  by_cases e₃ : e = .inner n 1
  · rw [e₃, h₃, h₂]
  by_cases e₄ : e = .inner n 2
  · rw [e₄, h₄, h₁]
  rw [h e e₁ e₂ e₃ e₄, h e e₁ e₂ e₃ e₄]

/-- The edges of the diagram `T` of an official relation STU: in the diagram `S` leave out the edge
from the vertex `n` to the skeleton and put the two other edges at `n` on the skeleton. -/
theorem stu_pair_eq {S : JacobiDiagram X C} (hab : a ≠ b) (ha : ∀ k, a ≠ .inner n k)
    (hb : ∀ k, b ≠ .inner n k) (h₀ : S.pair (.inner n 0) = a) (hS : S.pair b = b)
    (e : HalfEdge X C) :
    (if e = a then (if S.pair (.inner n 1) = .inner n 2 then b else S.pair (.inner n 2))
      else if e = b then (if S.pair (.inner n 1) = .inner n 2 then a else S.pair (.inner n 1))
      else if ∃ k, e = .inner n k then e else if e = S.pair (.inner n 1) then b else
      if e = S.pair (.inner n 2) then a else S.pair e) =
    stuSwap n a b (S.pair (Equiv.swap (.inner n 0) a (stuSwap n a b e))) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h⟩ := stuSwap_values hab ha hb
  have hSa : S.pair a = .inner n 0 := by rw [← h₀, S.pair_pair]
  have hne : ∀ k, S.pair (.inner n k) ≠ .inner n k := fun k h => (S.pair_eq_self _).1 h <|
    S.inner_mem n 0 k <| by
      by_contra h'
      exact ha 0 (h₀.symm.trans ((S.pair_eq_self _).2 h'))
  have hinj : ∀ {e e'}, S.pair e = S.pair e' → e = e' := fun {e e'} h => by
    rw [← S.pair_pair e, h, S.pair_pair]
  have h₁₂ : S.pair (.inner n 1) = .inner n 2 ↔ S.pair (.inner n 2) = .inner n 1 :=
    ⟨fun h => by rw [← h, S.pair_pair], fun h => by rw [← h, S.pair_pair]⟩
  by_cases e₁ : e = a
  · rw [if_pos e₁, e₁, h₁, Equiv.swap_apply_of_ne_of_ne (by simp) (ha 2).symm]
    split_ifs with h'
    · rw [h₁₂.1 h', h₄]
    · refine (h _ (fun h => ?_) (fun h => ?_) (mt h₁₂.2 h') (hne 2)).symm
      · cases hinj (h.trans h₀.symm)
      · exact hb 2 (hinj (hS.trans h.symm))
  by_cases e₂ : e = b
  · rw [if_neg e₁, if_pos e₂, e₂, h₂, Equiv.swap_apply_of_ne_of_ne (by simp) (ha 1).symm]
    split_ifs with h'
    · rw [h', h₅]
    · refine (h _ (fun h => ?_) (fun h => ?_) (hne 1) h').symm
      · cases hinj (h.trans h₀.symm)
      · exact hb 1 (hinj (hS.trans h.symm))
  by_cases e₃ : ∃ k, e = .inner n k
  · rw [if_neg e₁, if_neg e₂, if_pos e₃]
    obtain ⟨k, rfl⟩ := e₃
    match k with
    | 0 => rw [h₃, Equiv.swap_apply_left, hSa, h₃]
    | 1 => rw [h₄, Equiv.swap_apply_of_ne_of_ne (hb 0) hab.symm, hS, h₂]
    | 2 => rw [h₅, Equiv.swap_apply_right, h₀, h₁]
  have e₄ := not_exists.1 e₃
  rw [if_neg e₁, if_neg e₂, if_neg e₃, h e e₁ e₂ (e₄ 1) (e₄ 2),
    Equiv.swap_apply_of_ne_of_ne (e₄ 0) e₁]
  split_ifs with h' h''
  · rw [h', S.pair_pair, h₄]
  · rw [h'', S.pair_pair, h₅]
  · refine (h _ (fun h => ?_) (fun h => ?_) (fun h => ?_) fun h => ?_).symm
    · exact e₄ 0 (hinj (h.trans h₀.symm))
    · exact e₂ (hinj (h.trans hS.symm))
    · exact h' (by rw [← h, S.pair_pair])
    · exact h'' (by rw [← h, S.pair_pair])


variable (x : Fin X.circles ⊕ Fin X.arcs) (p : ℕ) (hp : p + 1 < E.numPoints x)

/-- The point before the merging. -/
theorem unmerge_lt {y} (q : Fin ((E.mergePoints x p hp).numPoints y)) :
    (if y = x ∧ p < q then (q : ℕ) + 1 else q) < E.numPoints y := by
  have hq : (q : ℕ) < if y = x then E.numPoints y - 1 else E.numPoints y := q.2
  rcases eq_or_ne y x with rfl | hy
  · simp only [if_true, true_and] at hq ⊢
    split_ifs <;> omega
  · simpa [hy] using hq

/-- The names for the half-edges after the points `p` and `p + 1` on the component `x` have been
merged: the new vertex is called `n`, and the name of the point `p + 1` is no longer used. -/
def mergePlace (f : E.Ends → HalfEdge X C) (n : ℕ) : (E.mergePoints x p hp).Ends → HalfEdge X C
  | .inl (w, i) => if h : w < E.numVertices then f (vertexEnd ⟨w, h⟩ i) else .inner n i
  | .inr (.inl ⟨y, q⟩) => f (pointEnd y ⟨_, unmerge_lt x p hp q⟩)
  | .inr (.inr a) => f (legEnd a)

/-- The first of the two neighbouring points. -/
abbrev fstPoint : E.Ends := pointEnd x ⟨p, by omega⟩

/-- The second of the two neighbouring points. -/
abbrev sndPoint : E.Ends := pointEnd x ⟨p + 1, hp⟩

variable {x p hp}

/-- The half-edges from before the merging keep their names up to the exchange `stuSwap`. -/
theorem mergePlace_inl (hf : Function.Injective f) (hn : ∀ e k, f e ≠ .inner n k) (e : E.Ends) :
    mergePlace x p hp f n (E.mergeEnd x p hp (.inl e)) =
      stuSwap n (f (fstPoint x p hp)) (f (sndPoint x p hp)) (f e) := by
  obtain ⟨h₁, h₂, -, -, -, h⟩ := stuSwap_values
    (hf.ne (show fstPoint x p hp ≠ sndPoint x p hp by simp)) (hn _) (hn _)
  rcases e with ⟨w, i⟩ | ⟨y, j⟩ | a
  · rw [h _ (hf.ne (by simp)) (hf.ne (by simp)) (hn _ _) (hn _ _)]
    exact dif_pos w.2
  · by_cases hj : y = x ∧ (j : ℕ) = p
    · obtain ⟨rfl, hj⟩ := hj
      obtain rfl : j = ⟨p, Nat.lt_of_succ_lt hp⟩ := Fin.ext hj
      have he : E.mergeEnd y p hp (.inl (fstPoint y p hp)) = vertexEnd (Fin.last _) 2 :=
        dif_pos ⟨rfl, rfl⟩
      rw [h₁]
      exact (congrArg _ he).trans (dif_neg (lt_irrefl _))
    by_cases hj' : y = x ∧ (j : ℕ) = p + 1
    · obtain ⟨rfl, hj'⟩ := hj'
      obtain rfl : j = ⟨p + 1, hp⟩ := Fin.ext hj'
      have he : E.mergeEnd y p hp (.inl (sndPoint y p hp)) = vertexEnd (Fin.last _) 1 :=
        (dif_neg hj).trans (dif_pos ⟨rfl, rfl⟩)
      rw [h₂]
      exact (congrArg _ he).trans (dif_neg (lt_irrefl _))
    · rw [h _ (hf.ne fun h => hj (by cases h; exact ⟨rfl, rfl⟩))
        (hf.ne fun h => hj' (by cases h; exact ⟨rfl, rfl⟩)) (hn _ _) (hn _ _)]
      refine (congrArg (mergePlace x p hp f n) ((dif_neg hj).trans (dif_neg hj'))).trans ?_
      refine congrArg (fun i => f (pointEnd y i)) (Fin.ext ?_)
      rcases eq_or_ne y x with rfl | hy
      · simp only [true_and] at hj hj' ⊢
        split_ifs <;> omega
      · simp [hy]
  · rw [h _ (hf.ne (by simp)) (hf.ne (by simp)) (hn _ _) (hn _ _)]
    rfl

/-- The two half-edges of the new edge after the merging. -/
theorem mergePlace_inr :
    mergePlace x p hp f n (E.mergeEnd x p hp (.inr 0)) = .inner n 0 ∧
      mergePlace x p hp f n (E.mergeEnd x p hp (.inr 1)) = f (fstPoint x p hp) := by
  refine ⟨dif_neg (lt_irrefl _), ?_⟩
  refine congrArg (fun i => f (pointEnd x i)) (Fin.ext ?_)
  simp

/-- After the merging the half-edges still have names of the right kind. -/
theorem isPlacement_mergePlace (hf : IsPlacement E.colour f) (hn : ∀ e k, f e ≠ .inner n k) :
    IsPlacement (E.mergePoints x p hp).colour (mergePlace x p hp f n) := by
  obtain ⟨-, -, h₀, -, h₂, -⟩ := stuSwap_values
    (hf.injective.ne (show fstPoint x p hp ≠ sndPoint x p hp by simp)) (hn _) (hn _)
  have hne : ∀ e i, mergePlace x p hp f n (E.mergeEnd x p hp (.inl e)) ≠
      mergePlace x p hp f n (E.mergeEnd x p hp (.inr i)) := fun e i h => by
    rw [mergePlace_inl hf.injective hn] at h
    match i with
    | 0 => exact hn e 0 ((stuSwap n _ _).injective ((h.trans mergePlace_inr.1).trans h₀.symm))
    | 1 => exact hn e 2 ((stuSwap n _ _).injective ((h.trans mergePlace_inr.2).trans h₂.symm))
  refine ⟨fun e e' h => ?_, fun w => ?_, fun y => ?_, hf.leg⟩
  · obtain ⟨e | i, rfl⟩ := (E.mergeEnd_bijective x p hp).2 e <;>
      obtain ⟨e' | i', rfl⟩ := (E.mergeEnd_bijective x p hp).2 e'
    · rw [mergePlace_inl hf.injective hn, mergePlace_inl hf.injective hn] at h
      rw [hf.injective ((stuSwap n _ _).injective h)]
    · exact absurd h (hne e i')
    · exact absurd h.symm (hne e' i)
    · have h' := mergePlace_inr (x := x) (p := p) (hp := hp) (f := f) (n := n)
      match i, i' with
      | 0, 0 => rfl
      | 0, 1 => exact absurd ((h'.2.symm.trans h.symm).trans h'.1) (hn _ _)
      | 1, 0 => exact absurd ((h'.2.symm.trans h).trans h'.1) (hn _ _)
      | 1, 1 => rfl
  · by_cases hw : (w : ℕ) < E.numVertices
    · obtain ⟨m, r, hm⟩ := hf.vertex ⟨w, hw⟩
      exact ⟨m, r, fun i => (dif_pos hw).trans (hm i)⟩
    · exact ⟨n, 0, fun i => (dif_neg hw).trans (by rw [add_zero])⟩
  · obtain ⟨t, ht, hft⟩ := hf.point y
    refine ⟨fun q => t ⟨_, unmerge_lt x p hp q⟩, fun q q' hq => ht ?_, fun q => hft _⟩
    rw [Fin.lt_def] at hq ⊢
    rcases eq_or_ne y x with rfl | hy
    · simp only [true_and]
      split_ifs <;> omega
    · simpa [hy] using hq

/-- The official diagrams `S` of a relation STU are those of the diagram of the proofs with the two
points merged. -/
theorem isReading_mergePoints_iff (hf : Function.Injective f) (hn : ∀ e k, f e ≠ .inner n k)
    (hD : IsReading D E f) {S : JacobiDiagram X C} :
    IsReading S (E.mergePoints x p hp) (mergePlace x p hp f n) ↔
      S.pair (.inner n 0) = f (fstPoint x p hp) ∧
        S.pair (f (sndPoint x p hp)) = f (sndPoint x p hp) ∧
          ∀ e, D.pair e = stuSwap n (f (fstPoint x p hp)) (f (sndPoint x p hp))
            (S.pair (Equiv.swap (.inner n 0) (f (fstPoint x p hp))
              (stuSwap n (f (fstPoint x p hp)) (f (sndPoint x p hp)) e))) := by
  have hab := hf.ne (show fstPoint x p hp ≠ sndPoint x p hp by simp)
  have hinl := mergePlace_inl (x := x) (p := p) (hp := hp) hf hn
  have hinr := mergePlace_inr (x := x) (p := p) (hp := hp) (f := f) (n := n)
  have hg := stuSwap_stuSwap hab (hn _) (hn _)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := stuSwap_values hab (hn _) (hn _)
  set a := f (fstPoint x p hp)
  set b := f (sndPoint x p hp)
  set g := stuSwap n a b
  have hne : ∀ c, g (f c) ≠ .inner n 0 ∧ g (f c) ≠ a := fun c =>
    ⟨fun h => hn c 0 (g.injective (h.trans h₃.symm)),
      fun h => hn c 2 (g.injective (h.trans h₅.symm))⟩
  have hrange : ∀ u, u ∈ Set.range (mergePlace x p hp f n) ↔
      u = .inner n 0 ∨ u = a ∨ g u ∈ Set.range f := fun u => by
    constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨c | i, rfl⟩ := (E.mergeEnd_bijective x p hp).2 e
      · exact .inr (.inr ⟨c, by rw [hinl, hg]⟩)
      · match i with
        | 0 => exact .inl hinr.1
        | 1 => exact .inr (.inl hinr.2)
    · rintro (rfl | rfl | ⟨c, hc⟩)
      · exact ⟨_, hinr.1⟩
      · exact ⟨_, hinr.2⟩
      · exact ⟨_, (hinl c).trans (by rw [hc, hg])⟩
  constructor
  · intro h
    have hpair : ∀ c, S.pair (mergePlace x p hp f n (E.mergeEnd x p hp c)) =
        mergePlace x p hp f n (E.mergeEnd x p hp (Sum.map E.mate Fin.rev c)) := fun c =>
      (h.pair _).trans (congrArg _ (E.mate_mergePoints x p hp c))
    have hS₀ : S.pair (.inner n 0) = a := by
      rw [← hinr.1, hpair]
      exact hinr.2
    have hSa : S.pair a = .inner n 0 := by rw [← hS₀, S.pair_pair]
    refine ⟨hS₀, h.pair_eq b (mt (hrange b).1 ?_), fun e => ?_⟩
    · rintro (h | h | ⟨c, hc⟩)
      · exact hn _ _ h
      · exact hab h.symm
      · exact hn c 1 (hc.trans h₂)
    by_cases he : e ∈ Set.range f
    · obtain ⟨c, rfl⟩ := he
      rw [Equiv.swap_apply_of_ne_of_ne (hne c).1 (hne c).2, ← hinl, hpair, Sum.map_inl, hinl, hg,
        hD.pair]
    · rw [hD.pair_eq e he]
      by_cases e₁ : g e = .inner n 0
      · rw [e₁, Equiv.swap_apply_left, hSa, ← e₁, hg]
      by_cases e₂ : g e = a
      · rw [e₂, Equiv.swap_apply_right, hS₀, ← e₂, hg]
      rw [Equiv.swap_apply_of_ne_of_ne e₁ e₂, h.pair_eq _ (mt (hrange _).1 ?_), hg]
      rintro (h | h | h)
      · exact e₁ h
      · exact e₂ h
      · exact he (by rwa [hg] at h)
  · rintro ⟨hS₀, hSb, h⟩
    have hSa : S.pair a = .inner n 0 := by rw [← hS₀, S.pair_pair]
    refine ⟨fun e => ?_, fun u hu => ?_⟩
    · obtain ⟨c, rfl⟩ := (E.mergeEnd_bijective x p hp).2 e
      refine Eq.trans ?_ (congrArg (mergePlace x p hp f n) (E.mate_mergePoints x p hp c).symm)
      match c with
      | .inl c =>
        rw [Sum.map_inl, hinl, hinl, ← hD.pair, h, hg,
          Equiv.swap_apply_of_ne_of_ne (hne c).1 (hne c).2]
      | .inr 0 => exact (congrArg _ hinr.1).trans (hS₀.trans hinr.2.symm)
      | .inr 1 => exact (congrArg _ hinr.2).trans (hSa.trans hinr.1.symm)
    · rw [hrange, not_or, not_or] at hu
      have hu' := h (g u)
      rw [hD.pair_eq _ hu.2.2, hg, Equiv.swap_apply_of_ne_of_ne hu.1 hu.2.1] at hu'
      exact (g.injective hu').symm

variable (E x p hp) in
/-- Every relation STU of the proofs is an official one. -/
theorem exists_isSTU : ∃ S T U, JacobiDiagram.IsSTU S T U ∧ Reads S (E.mergePoints x p hp) ∧
    Reads T E ∧ Reads U (E.swapPoints x p hp) := by
  let f := halfEdge E.numVertices E.numPoints E.colour
  have hf : IsPlacement E.colour f := isPlacement_halfEdge _
  have hfU : IsPlacement (E.swapPoints x p hp).colour f := hf
  have hT := isReading_toOfficial E
  have hn : ∀ e k, f e ≠ .inner E.numVertices k := fun e k h =>
    lt_irrefl _ (inner_mem_ends.1 (mem_ends_toOfficial.2 ⟨e, h⟩))
  have hfS := isPlacement_mergePlace (x := x) (p := p) (hp := hp) hf hn
  obtain ⟨S, hS⟩ := hfS.exists_isReading
  obtain ⟨U, hU⟩ := hfU.exists_isReading
  obtain ⟨hS₀, hS₁, h⟩ := (isReading_mergePoints_iff hf.injective hn hT).1 hS
  refine ⟨S, toOfficial E, U, ⟨E.numVertices, x, p, p + 1, p.lt_succ_self, hS₀, fun s hs hs' => ?_,
    ?_, fun e => ?_⟩, ⟨_, hfS, hS⟩, reads_toOfficial E, f, hf, hU⟩
  · obtain rfl : s = p + 1 := by omega
    exact (S.pair_eq_self _).1 hS₁
  · refine (hT.isRelabel_iff fun a => ?_).2 hU
    exact hf.injective.swap_apply (fstPoint x p hp) (sndPoint x p hp) a
  · rw [h]
    exact (stu_pair_eq (by simp) (hn _) (hn _) hS₀ hS₁ e).symm

/-- Every official relation STU is one of the proofs. -/
theorem exists_of_isSTU {S T U : JacobiDiagram X C} (h : JacobiDiagram.IsSTU S T U) :
    ∃ (E : Canon.FiniteType.JacobiDiagram (skeleton X) C) (x : (skeleton X).Component) (p : ℕ)
      (hp : p + 1 < E.numPoints x),
      Reads S (E.mergePoints x p hp) ∧ Reads T E ∧ Reads U (E.swapPoints x p hp) := by
  obtain ⟨n, x, t, t', htt, hS₀, hfree, hTU, hT⟩ := h
  have hSb := (S.pair_eq_self _).2 (hfree t' htt le_rfl)
  have hab : HalfEdge.foot (Y := C) x t ≠ .foot x t' := fun h => htt.ne (HalfEdge.foot.inj h).2
  replace hT := fun e => (hT e).trans (stu_pair_eq hab (by simp) (by simp) hS₀ hSb e)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h⟩ := stuSwap_values (n := n) hab (by simp) (by simp)
  obtain ⟨E, f, hf, hR, -⟩ := exists_isReading T
  have hSa : S.pair (.foot x t) = .inner n 0 := by rw [← hS₀, S.pair_pair]
  have hSv : ∀ k, S.pair (.inner n k) ≠ .inner n k := fun k hk =>
    (S.pair_eq_self _).1 hk <| S.inner_mem n 0 k <| by
      by_contra h'
      cases hS₀.symm.trans ((S.pair_eq_self _).2 h')
  have hn : ∀ e k, f e ≠ .inner n k := fun e k he => by
    refine (T.pair_eq_self _).1 ?_ ((hR.mem_ends hf.injective).2 ⟨e, he⟩)
    rw [hT]
    match k with
    | 0 => rw [h₃, Equiv.swap_apply_left, hSa, h₃]
    | 1 => rw [h₄, Equiv.swap_apply_of_ne_of_ne (by simp) hab.symm, hSb, h₂]
    | 2 => rw [h₅, Equiv.swap_apply_right, hS₀, h₁]
  obtain ⟨u, hu, hfu⟩ := hf.point x
  have hfoot : ∀ {s}, T.pair (.foot x s) ≠ .foot x s → ∃ p, u p = s := fun hs =>
    (hR.exists_point hf (not_not.1 (mt (T.pair_eq_self _).2 hs))).imp fun p hp =>
      (HalfEdge.foot.inj ((hfu p).symm.trans hp)).2
  obtain ⟨p, rfl⟩ := hfoot (s := t) fun h' => by
    rw [hT, h₁, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h'
    exact hSv 2 ((stuSwap n _ _).injective (h'.trans h₅.symm))
  obtain ⟨p', rfl⟩ := hfoot (s := t') fun h' => by
    rw [hT, h₂, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h'
    exact hSv 1 ((stuSwap n _ _).injective (h'.trans h₄.symm))
  have hlt : p < p' := hu.lt_iff_lt.1 htt
  have hpp : (p' : ℕ) = p + 1 := by
    by_contra hne
    let q : Fin (E.numPoints x) := ⟨p + 1, by omega⟩
    have hq : u p < u q := hu (Fin.lt_def.2 p.1.lt_succ_self)
    have hq' : u q < u p' := hu (Fin.lt_def.2 (by change (p : ℕ) + 1 < p'; omega))
    have hS := (S.pair_eq_self _).2 (hfree _ hq hq'.le)
    have he := h (.foot x (u q)) (by simp [hq.ne']) (by simp [hq'.ne]) (by simp) (by simp)
    refine (T.pair_eq_self (.foot x (u q))).1 ?_ ((hR.mem_ends hf.injective).2 ⟨_, hfu q⟩)
    rw [hT, he, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hq.ne']), hS, he]
  have hp : (p : ℕ) + 1 < E.numPoints x := hpp ▸ p'.2
  obtain rfl : p' = ⟨p + 1, hp⟩ := Fin.ext hpp
  rw [← hfu, ← hfu] at hT
  rw [← hfu] at hS₀ hSb
  exact ⟨E, x, p, hp, ⟨_, isPlacement_mergePlace hf hn,
    (isReading_mergePoints_iff hf.injective hn hR).2 ⟨hS₀, hSb, hT⟩⟩, ⟨f, hf, hR⟩, f, hf,
    (hR.isRelabel_iff fun a => by
      rw [← hfu, ← hfu]
      exact hf.injective.swap_apply _ _ a).1 hTU⟩

end STU

/-! ### The combinations of diagrams that are relations -/

/-- Isomorphic official diagrams are isomorphic diagrams of the proofs. -/
theorem Reads.nonempty_iso (h : Reads D E) (h' : Reads D' E') (hD : D.IsIso D') :
    Nonempty (E.Iso E') :=
  have e := JacobiDiagram.isIso_equivalence (X := X) (Y := C)
  nonempty_iso_of_isIso (e.trans ((reads_toOfficial E).isIso h)
    (e.trans hD (h'.isIso (reads_toOfficial E'))))

variable (R : Type*) [CommRing R]

/-- The class of an official diagram modulo the relations of the proofs. -/
def relationClass (D : JacobiDiagram X C) : (Canon.FiniteType.JacobiDiagram (skeleton X) C →₀ R) ⧸
    Submodule.span R (Canon.FiniteType.jacobiRelations R) :=
  Submodule.Quotient.mk (.single (exists_isReading D).choose 1)

/-- The class of an official diagram is that of every diagram of the proofs that it is. -/
theorem relationClass_eq (h : Reads D E) :
    relationClass R D = Submodule.Quotient.mk (.single E 1) := by
  obtain ⟨f, hf, hR, -⟩ := (exists_isReading D).choose_spec
  have e := Reads.nonempty_iso ⟨f, hf, hR⟩ h ((JacobiDiagram.isIso_equivalence).refl D)
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span (.inl (.inl (.inl ⟨_, _, e, rfl⟩))))

variable {R}

/-- Every official diagram is isomorphic to a diagram of the proofs. -/
theorem exists_isIso_toOfficial (D : JacobiDiagram X C) :
    ∃ E : Canon.FiniteType.JacobiDiagram (skeleton X) C, D.IsIso (toOfficial E) := by
  obtain ⟨E, f, hf, h, -⟩ := exists_isReading D
  exact ⟨E, Reads.isIso ⟨f, hf, h⟩ (reads_toOfficial E)⟩

/-- **The relations between Jacobi diagrams.**  A combination of diagrams of the proofs, on any
skeleton and with legs of any colours, lies in the span of the relations of the proofs exactly if
the same combination of official diagrams lies in the span of the official relators: isomorphism,
antisymmetry, IHX and STU. -/
theorem mem_span_jacobiRelations_iff (r : Canon.FiniteType.JacobiDiagram (skeleton X) C →₀ R) :
    r ∈ Submodule.span R (Canon.FiniteType.jacobiRelations R) ↔
      r.mapDomain toOfficial ∈ Submodule.span R {s | JacobiDiagram.Relator R true s} := by
  constructor
  · let F := (Submodule.span R {s : JacobiDiagram X C →₀ R | JacobiDiagram.Relator R true s}).mkQ ∘ₗ
      Finsupp.lmapDomain R R toOfficial
    have hF : ∀ {D E}, Reads D E → F (.single E 1) = Submodule.Quotient.mk (.single D 1) := by
      intro D E h
      refine (congrArg _ Finsupp.mapDomain_single).trans ((Submodule.Quotient.eq _).2 ?_)
      exact Submodule.subset_span (.iso ((reads_toOfficial E).isIso h))
    have hzero : ∀ {s : JacobiDiagram X C →₀ R}, JacobiDiagram.Relator R true s →
        (Submodule.Quotient.mk s : JacobiSpace R X C) = 0 := fun h =>
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
    refine fun hr => (Submodule.Quotient.mk_eq_zero _).1
      (LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker F)).2 ?_ hr))
    rintro _ (((⟨D, D', ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩) <;> rw [SetLike.mem_coe, LinearMap.mem_ker]
    · rw [map_sub, hF (reads_toOfficial D), hF (reads_toOfficial D')]
      exact hzero (.iso (isIso_of_iso e))
    · obtain ⟨D₁, D₂, hD, h₁, h₂⟩ := exists_isAS D w
      rw [map_add, hF h₁, hF h₂]
      exact hzero (.as rfl hD)
    · obtain ⟨D₁, D₂, D₃, hD, h₁, h₂, h₃⟩ := exists_isIHX D huw h
      rw [map_add, map_add, hF h₁, hF h₂, hF h₃]
      exact hzero (.ihx rfl hD)
    · obtain ⟨S, T', U, hS, h₁, h₂, h₃⟩ := exists_isSTU T x p hp
      rw [map_add, map_sub, hF h₁, hF h₂, hF h₃]
      exact hzero (.stu hS)
  · let G := Finsupp.linearCombination R (relationClass (X := X) (C := C) R)
    have hG : ∀ {D E}, Reads D E → G (.single D 1) = Submodule.Quotient.mk (.single E 1) := by
      intro D E h
      rw [Finsupp.linearCombination_single, one_smul, relationClass_eq R h]
    have hzero : ∀ {s}, s ∈ Canon.FiniteType.jacobiRelations R → (Submodule.Quotient.mk s :
        (Canon.FiniteType.JacobiDiagram (skeleton X) C →₀ R) ⧸
          Submodule.span R (Canon.FiniteType.jacobiRelations R)) = 0 := fun h =>
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
    have hle : Submodule.span R {s | JacobiDiagram.Relator R true s} ≤ LinearMap.ker G := by
      rw [Submodule.span_le]
      intro s hs
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      cases hs with
      | @iso D D' h =>
        obtain ⟨E, f, hf, hR, -⟩ := exists_isReading D
        obtain ⟨E', f', hf', hR', -⟩ := exists_isReading D'
        rw [map_sub, hG ⟨f, hf, hR⟩, hG ⟨f', hf', hR'⟩]
        have e := Reads.nonempty_iso ⟨f, hf, hR⟩ ⟨f', hf', hR'⟩ h
        exact hzero (.inl (.inl (.inl ⟨_, _, e, rfl⟩)))
      | as _ h =>
        obtain ⟨E, w, h₁, h₂⟩ := exists_of_isAS h
        rw [map_add, hG h₁, hG h₂]
        exact hzero (.inl (.inl (.inr ⟨E, w, rfl⟩)))
      | ihx _ h =>
        obtain ⟨E, u, w, huw, h, h₁, h₂, h₃⟩ := exists_of_isIHX h
        rw [map_add, map_add, hG h₁, hG h₂, hG h₃]
        exact hzero (.inl (.inr ⟨E, u, 0, w, 0, huw, h, rfl⟩))
      | stu h =>
        obtain ⟨E, x, p, hp, h₁, h₂, h₃⟩ := exists_of_isSTU h
        rw [map_add, map_sub, hG h₁, hG h₂, hG h₃]
        exact hzero (.inr ⟨E, x, p, hp, rfl⟩)
    have hcomp : G ∘ₗ Finsupp.lmapDomain R R toOfficial = Submodule.mkQ _ :=
      Finsupp.lhom_ext' fun E => LinearMap.ext_ring <|
        (congrArg G Finsupp.mapDomain_single).trans (hG (reads_toOfficial E))
    exact fun hr => (Submodule.Quotient.mk_eq_zero _).1
      ((DFunLike.congr_fun hcomp r).symm.trans (LinearMap.mem_ker.1 (hle hr)))

end Published2.Links.JacobiRelators
