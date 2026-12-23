import Canon.Lemmas.FareySet.FlipSquare
import Canon.Lemmas.FareySet.ModelSurface
import Canon.Lemmas.Links2.Proofs.Farey.Region

/-!
# The flips of the Farey model and the official flips

The proofs carry out diagonal exchanges on triangulations of the Farey model: sets of chords between
the cusps of the Farey tessellation, one set for each component of a surface, kept by a group of
words (`Canon.Farey.Triangulation.flip`). The library records an ideal triangulation of a surface by
its lift to the universal cover, and says when two of them differ by a diagonal exchange
(`FareySet.IdealTriangulation.IsFlip`). This file proves that the two agree, for every triangulation
of the model and every edge with different faces on its two sides.

A component of the model may have boundary edges, whose chords are turned round by the group. They
cut the disc into regions, and one region is the universal cover of the component; the official
ideal triangulation lives on the cusps of this region. Without boundary edges the region has all
cusps.

## Main definitions

* `Published2.Links.Farey.IsComponent`: an official ideal triangulation is a component of a
  triangulation of the model.

## Main results

* `Published2.Links.Farey.isFlip_iff`: one component is the official flip of another exactly when
  the triangulations of the model differ by a flip.
* `Published2.Links.Farey.exists_isFlip`: every flip of the model is an official flip.
-/

namespace Published2.Links.Farey

open Canon Canon.Farey Canon.Farey.Triangulation

variable {I : Type*} {G : I → Subgroup ModularWord} {S E : Type*} [TopologicalSpace S]
  [TopologicalSpace E] {Γ C : Type*} [Group Γ] [CircularOrder C] [MulAction Γ C] [MulAction Γ E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Two pairs of cusps of the Farey tessellation cross in the official sense exactly when they cross
in the sense of the proofs. -/
theorem crosses_iff {a b c d : FareyCusp} :
    FareySet.Crosses s(a, b) s(c, d) ↔ FareyCusp.Crosses a b c d := by
  rw [FareyCusp.crosses_iff_sbtw]
  constructor
  · rintro ⟨a', b', c', d', h₁, h₂, h₃, h₄⟩
    rcases Sym2.eq_iff.1 h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨h₃, h₄⟩, Or.inr ⟨h₃, h₄⟩, Or.inr ⟨h₄, h₃⟩, Or.inl ⟨h₄, h₃⟩]
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨a, b, c, d, rfl, rfl, h₁, h₂⟩
    · exact ⟨a, b, d, c, rfl, Sym2.eq_swap, h₁, h₂⟩

/-- The ideal triangulation `T` of a surface is the component `i` of the triangulation `P` of the
Farey model, read on the cusps of the universal cover of the surface. The map `ψ` places these among
the cusps of the Farey tessellation, in their cyclic order; deck transformations are elements of the
group of the component; the lifted edges are the chords between such cusps; every chord of the
component is carried to one of these by the group, and two of them that the group carries to each
other are lifts of the same edge. -/
structure IsComponent (P : Triangulation G) (i : I) (T : FareySet.IdealTriangulation Γ p cusp ι)
    (ψ : C → FareyCusp) : Prop where
  sbtw_iff : ∀ a b c, sbtw (ψ a) (ψ b) (ψ c) ↔ sbtw a b c
  exists_eq_smul : ∀ γ : Γ, ∃ g ∈ G i, ∀ c, ψ (γ • c) = g • ψ c
  isEdge_iff : ∀ a b, T.IsEdge s(a, b) ↔ P.chord i (ψ a) (ψ b)
  exists_smul_eq : ∀ u v, P.chord i u v → ∃ g ∈ G i, ∃ a b, g • u = ψ a ∧ g • v = ψ b
  label_eq : ∀ a b c d, T.IsEdge s(a, b) → (∃ g ∈ G i, g • ψ a = ψ c ∧ g • ψ b = ψ d) →
    T.label s(a, b) = T.label s(c, d)

variable {P Q : Triangulation G} {i : I} {T T' : FareySet.IdealTriangulation Γ p cusp ι}
  {ψ : C → FareyCusp}

/-- Lifts of one edge are one edge of the model. -/
theorem IsComponent.edgeAt_eq (h : IsComponent P i T ψ) {x : P.Dart} (hx : x.idx = i) {a₀ c₀ : C}
    (ha : ψ a₀ = x.src) (hc : ψ c₀ = x.dst) {a b : C} (he : T.label s(a, b) = T.label s(a₀, c₀))
    (hab : P.chord i (ψ a) (ψ b)) : P.edgeAt ⟨i, ψ a, ψ b, hab⟩ = P.edgeAt x := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((h.isEdge_iff a b).2 hab)
  obtain ⟨γ, hγ⟩ := T.exists_smul_eq _ _ j hj (he ▸ hj)
  obtain ⟨g, hg, hg'⟩ := h.exists_eq_smul γ
  refine edgeAt_eq_iff.2 ⟨hx.symm, g, hg, ?_⟩
  rw [Sym2.map_mk] at hγ
  change g • ψ a = x.src ∧ g • ψ b = x.dst ∨ g • ψ a = x.dst ∧ g • ψ b = x.src
  rw [← hg', ← hg', ← ha, ← hc]
  rcases Sym2.eq_iff.1 hγ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact Or.inl ⟨congrArg ψ e₁, congrArg ψ e₂⟩
  · exact Or.inr ⟨congrArg ψ e₁, congrArg ψ e₂⟩

/-- Let the ideal triangulations `T` and `T'` of a surface be the component `i` of the
triangulations `P` and `Q` of the Farey model, which have the same chords in the other components,
and let `e` be the edge of `T` on the dart `x`. Then `T'` is the official flip of `T` in `e` if and
only if the two sides of `x` are different faces, `Q` is the flip of `P` at `x` and the other edges
keep their indices. -/
theorem isFlip_iff (hT : IsComponent P i T ψ) (hT' : IsComponent Q i T' ψ)
    (hPQ : ∀ j, j ≠ i → ∀ u v, P.chord j u v → Q.chord j u v) (x : P.Dart) (hx : x.idx = i)
    {a₀ c₀ : C} (ha : ψ a₀ = x.src) (hc : ψ c₀ = x.dst) {e : ι} (he : T.label s(a₀, c₀) = some e) :
    T.IsFlip T' e ↔ (∃ h : P.faceAt x ≠ P.faceAt x.rev, Q = flip h) ∧
      ∀ s j, j ≠ e → T'.IsEdge s → T.label s = some j → T'.label s = some j := by
  constructor
  · rintro ⟨hne, hlab⟩
    refine ⟨exists_eq_flip_of_keep ?_ ?_, fun s j hj _ hs => (hlab s j hj).1 hs⟩
    · rintro j u v ⟨huv, hk⟩
      rcases ne_or_eq j i with hj | rfl
      · exact hPQ j hj u v huv
      obtain ⟨g, hg, a, b, hu, hv⟩ := hT.exists_smul_eq u v huv
      have hab : P.chord j (ψ a) (ψ b) := hu ▸ hv ▸ P.invariant j g hg _ _ huv
      obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.1 ((hT.isEdge_iff a b).2 hab)
      have hke : k ≠ e := by
        rintro rfl
        refine hk (Eq.trans ?_ (hT.edgeAt_eq hx ha hc (hk'.trans he.symm) hab))
        exact edgeAt_eq_iff.2 ⟨rfl, g, hg, Or.inl ⟨hu, hv⟩⟩
      have hQ : Q.chord j (ψ a) (ψ b) :=
        (hT'.isEdge_iff a b).1 (Option.isSome_iff_exists.2 ⟨k, (hlab _ k hke).1 hk'⟩)
      have := Q.invariant j g⁻¹ (inv_mem hg) _ _ hQ
      rwa [← hu, ← hv, inv_smul_smul, inv_smul_smul] at this
    · rintro rfl
      refine hne ?_
      have hl : T.label = T'.label := by
        funext s
        induction s using Sym2.ind with
        | _ a b =>
          cases h : T.label s(a, b) with
          | none =>
            cases h' : T'.label s(a, b) with
            | none => rfl
            | some k =>
              exfalso
              have h1 := (hT.isEdge_iff a b).2
                ((hT'.isEdge_iff a b).1 (Option.isSome_iff_exists.2 ⟨k, h'⟩))
              rw [FareySet.IdealTriangulation.IsEdge, h] at h1
              exact absurd h1 (by simp)
          | some k =>
            rcases ne_or_eq k e with hk | rfl
            · exact ((hlab _ k hk).1 h).symm
            · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1
                ((hT'.isEdge_iff a b).2 ((hT.isEdge_iff a b).1 (Option.isSome_iff_exists.2 ⟨k, h⟩)))
              rcases ne_or_eq k' k with hk | rfl
              · exact absurd (((hlab _ k' hk).2 hk').symm.trans h) (by simpa using hk)
              · exact hk'.symm
      exact FareySet.IdealTriangulation.ext_label hl
  · rintro ⟨⟨hxf, rfl⟩, hlab⟩
    have hx₀ : P.chord i (ψ a₀) (ψ c₀) := by rw [ha, hc, ← hx]; exact x.chord
    -- the edges other than `e` are kept
    have keep : ∀ a b j, j ≠ e → T.label s(a, b) = some j → Keep x i (ψ a) (ψ b) := by
      intro a b j hj hab
      have hE : T.IsEdge s(a, b) := Option.isSome_iff_exists.2 ⟨j, hab⟩
      refine ⟨(hT.isEdge_iff a b).1 hE, fun h => hj ?_⟩
      obtain ⟨-, g, hg, h⟩ := edgeAt_eq_iff.1 h
      change g • ψ a = x.src ∧ g • ψ b = x.dst ∨ g • ψ a = x.dst ∧ g • ψ b = x.src at h
      rw [← ha, ← hc] at h
      have h' : T.label s(a, b) = T.label s(a₀, c₀) := by
        rcases h with h | ⟨h₁, h₂⟩
        · exact hT.label_eq a b a₀ c₀ hE ⟨g, hg, h⟩
        · rw [Sym2.eq_swap (a := a₀)]
          exact hT.label_eq a b c₀ a₀ hE ⟨g, hg, h₁, h₂⟩
      exact Option.some_injective _ (hab.symm.trans (h'.trans he))
    have fwd : ∀ s j, j ≠ e → T.label s = some j → T'.label s = some j := by
      intro s j hj hs
      refine hlab s j hj ?_ hs
      induction s using Sym2.ind with
      | _ a b => exact (hT'.isEdge_iff a b).2 (Or.inl (keep a b j hj hs))
    refine ⟨?_, fun s j hj => ⟨fwd s j hj, fun hs => ?_⟩⟩
    · rintro rfl
      rcases (hT'.isEdge_iff a₀ c₀).1 (Option.isSome_iff_exists.2 ⟨e, he⟩) with h | h
      · exact h.2 (hT.edgeAt_eq hx ha hc rfl hx₀)
      · exact h.not_chord hx₀
    · induction s using Sym2.ind with
      | _ a b =>
        rcases (hT'.isEdge_iff a b).1 (Option.isSome_iff_exists.2 ⟨j, hs⟩) with h | h
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((hT.isEdge_iff a b).2 h.1)
          have hke : k ≠ e := by
            rintro rfl
            exact h.2 (hT.edgeAt_eq hx ha hc (hk.trans he.symm) h.1)
          rw [hk]
          exact (fwd _ k hke hk).symm.trans hs
        · exfalso
          obtain ⟨s', hs'⟩ := T.exists_label_eq j
          induction s' using Sym2.ind with
          | _ a' b' =>
            obtain ⟨γ, hγ⟩ := T'.exists_smul_eq _ _ j hs (fwd _ j hj hs')
            obtain ⟨g, hg, hg'⟩ := hT.exists_eq_smul γ
            have h' := h.smul hg
            rw [← hg', ← hg'] at h'
            have hch := (hT.isEdge_iff a' b').1 (Option.isSome_iff_exists.2 ⟨j, hs'⟩)
            rw [Sym2.map_mk] at hγ
            rcases Sym2.eq_iff.1 hγ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
            · exact h'.not_chord (e₁ ▸ e₂ ▸ hch)
            · exact h'.not_chord (e₁ ▸ e₂ ▸ P.symm _ _ _ hch)

/-! ### The surface of a triangulation of the model -/

/-- The cusps of a region, the cusps of the universal cover of a component. -/
def RegionCusp (R : Set FareyCusp) : Type := R

/-- The cyclic order of the cusps of a region is that of the Farey tessellation. -/
instance (R : Set FareyCusp) : CircularOrder (RegionCusp R) where
  btw a b c := btw a.1 b.1 c.1
  sbtw a b c := sbtw a.1 b.1 c.1
  btw_refl a := btw_refl a.1
  btw_cyclic_left h := btw_cyclic_left h
  sbtw_iff_btw_not_btw := sbtw_iff_btw_not_btw
  sbtw_trans_left h h' := sbtw_trans_left h h'
  btw_antisymm h h' := (btw_antisymm h h').imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
  btw_total a b c := btw_total a.1 b.1 c.1

/-- The words of the group `K` that keep the region `R`, its deck transformations. -/
def deckGroup (K : Subgroup ModularWord) (R : Set FareyCusp) : Subgroup ModularWord where
  carrier := {g | g ∈ K ∧ ∀ z, g • z ∈ R ↔ z ∈ R}
  mul_mem' := fun {g h} hg hh => ⟨mul_mem hg.1 hh.1, fun z => by rw [mul_smul, hg.2, hh.2]⟩
  one_mem' := ⟨one_mem _, fun z => by rw [one_smul]⟩
  inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun z => by rw [← hg.2, smul_inv_smul]⟩

/-- Deck transformations act on the cusps of the region. -/
instance (K : Subgroup ModularWord) (R : Set FareyCusp) :
    MulAction (deckGroup K R) (RegionCusp R) where
  smul g z := ⟨g.1 • z.1, (g.2.2 z.1).2 z.2⟩
  one_smul z := Subtype.ext (one_smul ModularWord z.1)
  mul_smul g h z := Subtype.ext (mul_smul g.1 h.1 z.1)

/-- Two pairs of cusps of a region cross when they cross among the cusps of the Farey
tessellation. -/
theorem crosses_region_iff {R : Set FareyCusp} {a b c d : RegionCusp R} :
    FareySet.Crosses s(a, b) s(c, d) ↔ FareyCusp.Crosses a.1 b.1 c.1 d.1 := by
  rw [FareyCusp.crosses_iff_sbtw]
  constructor
  · rintro ⟨a', b', c', d', h₁, h₂, h₃, h₄⟩
    rcases Sym2.eq_iff.1 h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨h₃, h₄⟩, Or.inr ⟨h₃, h₄⟩, Or.inr ⟨h₄, h₃⟩, Or.inl ⟨h₄, h₃⟩]
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨a, b, c, d, rfl, rfl, h₁, h₂⟩
    · exact ⟨a, b, d, c, rfl, Sym2.eq_swap, h₁, h₂⟩

/-- A chord that crosses a pair of cusps of a region has its ends in the region. -/
theorem mem_region_of_crosses {A : Set FareyCusp} {a b u v : FareyCusp}
    (ha : a ∈ region P i A) (hb : b ∈ region P i A) (huv : P.chord i u v)
    (h : FareyCusp.Crosses a b u v) : u ∈ region P i A := by
  intro p q hf t ht hc
  have h₁ := ha p q hf t ht
  have h₂ := hb p q hf t ht
  have h₃ := P.noncrossing i p q u v hf.1 huv
  clear ha hb huv hf ht
  rw [FareyCusp.crosses_iff_sbtw] at *
  simp only [sbtw_iff_lt] at *
  grind (splits := 20)

/-- For every region of a component and every indexing of the edges of the component there is an
ideal triangulation of a surface that is this component. Its universal cover is the same for all
triangulations with this region. -/
theorem exists_isComponent {A R : Set FareyCusp} (hA : IsSpread A) (hR : region P i A = R)
    (hAA : A ⊆ R) {x : P.Dart} (hx : x.idx = i) (hx₁ : x.src ∈ R) (hx₂ : x.dst ∈ R) {ι : Type*}
    [Finite ι]
    (lab : FareyCusp → FareyCusp → Option ι) (hsymm : ∀ u v, lab u v = lab v u)
    (hsome : ∀ u v, (lab u v).isSome ↔ P.chord i u v)
    (horbit : ∀ u v u' v', P.chord i u v → (lab u v = lab u' v' ↔
      ∃ g ∈ G i, g • u = u' ∧ g • v = v' ∨ g • u = v' ∧ g • v = u'))
    (hsurj : ∀ j, ∃ u v, lab u v = some j) :
    ∃ T : FareySet.ModelTriangulation (deckGroup (G i) R) (RegionCusp R) ι,
      (∀ a b, T.label s(a, b) = lab a.1 b.1) ∧ IsComponent P i T Subtype.val := by
  subst hR
  let label : Sym2 (RegionCusp (region P i A)) → Option ι := Sym2.lift ⟨fun a b => lab a.1 b.1,
    fun a b => hsymm a.1 b.1⟩
  have hsmul : ∀ g ∈ G i, ∀ u v, lab (g • u) (g • v) = lab u v := by
    intro g hg u v
    by_cases h : P.chord i u v
    · exact ((horbit _ _ _ _ h).2 ⟨g, hg, Or.inl ⟨rfl, rfl⟩⟩).symm
    · have h' : ¬P.chord i (g • u) (g • v) := fun h' => h (by
        have := P.invariant i g⁻¹ (inv_mem hg) _ _ h'
        rwa [inv_smul_smul, inv_smul_smul] at this)
      rw [← hsome, Option.not_isSome_iff_eq_none] at h h'
      rw [h, h']
  refine ⟨FareySet.ModelMarking.ofLaws label ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun a b => rfl, ?_⟩
  · intro g a b hab ha hb
    exact Subtype.ext (eq_one_of_smul_eq (fun e => hab (Subtype.ext e)) (congrArg Subtype.val ha)
      (congrArg Subtype.val hb))
  · intro g n hn hg
    refine Subtype.ext (eq_one_of_isOfFinOrder hA hAA g.2.1 g.2.2
      (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, ?_⟩))
    exact congrArg Subtype.val hg
  · intro g a b c h
    rw [btw_iff_not_sbtw] at h ⊢
    exact fun h' => h ((ModularWord.sbtw_smul g.1).1 h')
  · intro g s
    induction s using Sym2.ind with
    | _ a b => exact hsmul g.1 g.2.1 a.1 b.1
  · intro s t j hs ht
    induction s using Sym2.ind with
    | _ a b =>
      induction t using Sym2.ind with
      | _ c d =>
        have hab : P.chord i a.1 b.1 := (hsome _ _).1 (Option.isSome_iff_exists.2 ⟨j, hs⟩)
        obtain ⟨g, hg, h⟩ := (horbit _ _ _ _ hab).1
          (show lab a.1 b.1 = lab c.1 d.1 from hs.trans ht.symm)
        let y : P.Dart := ⟨i, a.1, b.1, hab⟩
        have hga : g • a.1 ∈ region P i A ∧ g • b.1 ∈ region P i A := by
          rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
          exacts [⟨c.2, d.2⟩, ⟨d.2, c.2⟩]
        obtain ⟨k, hk, hkA, h'⟩ := exists_smul_eq hA hAA (x := y) rfl a.2 b.2 hg hga.1 hga.2
        refine ⟨⟨k, hk, hkA⟩, ?_⟩
        rw [Sym2.map_mk, Sym2.eq_iff]
        change k • a.1 = g • a.1 ∧ k • b.1 = g • b.1 ∨ k • a.1 = g • b.1 ∧ k • b.1 = g • a.1 at h'
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at h' <;>
          rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
        exacts [Or.inl ⟨Subtype.ext h₃, Subtype.ext h₄⟩, Or.inr ⟨Subtype.ext h₃, Subtype.ext h₄⟩,
          Or.inr ⟨Subtype.ext h₃, Subtype.ext h₄⟩, Or.inl ⟨Subtype.ext h₃, Subtype.ext h₄⟩]
  · intro j
    obtain ⟨u, v, huv⟩ := hsurj j
    obtain ⟨g, hg, hu, hv⟩ := exists_smul_mem hAA hx hx₁ hx₂
      ((hsome u v).1 (Option.isSome_iff_exists.2 ⟨j, huv⟩))
    exact ⟨s(⟨g • u, hu⟩, ⟨g • v, hv⟩), (hsmul g hg u v).trans huv⟩
  · intro s hs
    induction s using Sym2.ind with
    | _ a b =>
      obtain rfl : a = b := hs
      exact Option.not_isSome_iff_eq_none.1 fun h => P.ne _ _ _ ((hsome _ _).1 h) rfl
  · intro s t hs ht
    induction s using Sym2.ind with
    | _ a b =>
      induction t using Sym2.ind with
      | _ c d =>
        rw [crosses_region_iff]
        exact P.noncrossing _ _ _ _ _ ((hsome _ _).1 hs) ((hsome _ _).1 ht)
  · intro s
    induction s using Sym2.ind with
    | _ a b =>
      refine (((P.finite_crossing i a.1 b.1).image fun p => s(p.1, p.2)).preimage
        (f := Sym2.map Subtype.val) (Sym2.map.injective Subtype.val_injective).injOn).subset ?_
      rintro t ⟨ht, hc⟩
      induction t using Sym2.ind with
      | _ c d => exact ⟨(c.1, d.1), ⟨(hsome _ _).1 ht, crosses_region_iff.1 hc⟩, rfl⟩
  · intro s hs h
    induction s using Sym2.ind with
    | _ a b =>
      have hab : ¬P.chord i a.1 b.1 := fun h' => by
        have := (hsome _ _).2 h'
        rw [show lab a.1 b.1 = none from h] at this
        exact absurd this (by simp)
      obtain ⟨u, v, huv, hc⟩ := exists_crosses_chord (P := P)
        (fun e => hs (Subtype.ext e : a = b)) hab
      have hu := mem_region_of_crosses a.2 b.2 huv hc
      have hv := mem_region_of_crosses a.2 b.2 (P.symm _ _ _ huv)
        (FareyCusp.crosses_swap_right.1 hc)
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (hsome u v).2 huv, crosses_region_iff.2 hc⟩
  · obtain ⟨a, ha, -⟩ := hA x.src x.src
    obtain ⟨b, hb, hba, -⟩ := hA a a
    obtain ⟨c, hc, hca, hcb⟩ := hA a b
    exact ⟨⟨a, hAA ha⟩, ⟨b, hAA hb⟩, ⟨c, hAA hc⟩, fun e => hba (congrArg Subtype.val e).symm,
      fun e => hcb (congrArg Subtype.val e).symm, fun e => hca (congrArg Subtype.val e).symm⟩
  · refine ⟨fun _ _ _ => Iff.rfl, fun γ => ⟨γ.1, γ.2.1, fun _ => rfl⟩, fun a b => hsome a.1 b.1,
      fun u v huv => ?_, fun a b c d hab => ?_⟩
    · obtain ⟨g, hg, hu, hv⟩ := exists_smul_mem hAA hx hx₁ hx₂ huv
      exact ⟨g, hg, ⟨_, hu⟩, ⟨_, hv⟩, rfl, rfl⟩
    · rintro ⟨g, hg, h₁, h₂⟩
      exact (horbit a.1 b.1 c.1 d.1 ((hsome _ _).1 hab)).2 ⟨g, hg, Or.inl ⟨h₁, h₂⟩⟩

/-- A dart with different faces on its two sides is not folded. -/
theorem not_folded {x : P.Dart} (hx : P.faceAt x ≠ P.faceAt x.rev) {g : ModularWord}
    (hg : g ∈ G x.idx) (h₁ : g • x.src = x.dst) (h₂ : g • x.dst = x.src) : False :=
  hx (congrArg P.faceOf (mkDart_eq_iff.2 ⟨rfl, g, hg, h₁, h₂⟩))

/-- A flip keeps the folded chords, the boundary edges. -/
theorem isFolded_flip_iff {x : P.Dart} (hx : P.faceAt x ≠ P.faceAt x.rev) {u v : FareyCusp} :
    IsFolded (flip hx) x.idx u v ↔ IsFolded P x.idx u v := by
  constructor
  · rintro ⟨h | h, g, hg, h₁, h₂⟩
    · exact ⟨h.1, g, hg, h₁, h₂⟩
    · exfalso
      obtain ⟨-, k, hk, h⟩ := h
      have hg' : k⁻¹ * g * k ∈ G x.idx := mul_mem (mul_mem (inv_mem hk) hg) hk
      have hbd : (k⁻¹ * g * k) • x.rev.apex = x.apex ∧ (k⁻¹ * g * k) • x.apex = x.rev.apex := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mul_smul, h₁, h₂, inv_smul_smul]
      obtain ⟨e₁, e₂⟩ := smul_src_of_smul_opposite hg' hbd.1 hbd.2
      exact not_folded hx hg' e₁ e₂
  · rintro ⟨h, g, hg, h₁, h₂⟩
    refine ⟨Or.inl ⟨h, fun e => ?_⟩, g, hg, h₁, h₂⟩
    obtain ⟨-, k, hk, h'⟩ := edgeAt_eq_iff.1 e
    change k ∈ G x.idx at hk
    change k • u = x.src ∧ k • v = x.dst ∨ k • u = x.dst ∧ k • v = x.src at h'
    refine not_folded hx (g := k * g * k⁻¹) (mul_mem (mul_mem hk hg) (inv_mem hk)) ?_ ?_ <;>
      rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rw [← h₃, ← h₄, mul_smul, inv_smul_smul, mul_smul]
    exacts [congrArg _ h₁, congrArg _ h₂, congrArg _ h₂, congrArg _ h₁]

open Classical in
/-- **Every flip of the Farey model is an official flip.** Let the two sides of the dart `x` of a
triangulation `P` of the Farey model be different faces. There are ideal triangulations `T` and `T'`
of one surface that are the components of `x` in `P` and in the flip of `P` at `x`, and `T'` is the
official flip of `T` in the edge of `x`. -/
theorem exists_isFlip.{u} {I : Type u} {G : I → Subgroup ModularWord} {P : Triangulation G}
    (x : P.Dart) (hx : P.faceAt x ≠ P.faceAt x.rev) :
    ∃ (R : Set FareyCusp) (ι : Type u)
      (T T' : FareySet.ModelTriangulation (deckGroup (G x.idx) R) (RegionCusp R) ι)
      (a c : RegionCusp R) (e : ι), a.1 = x.src ∧ c.1 = x.dst ∧ T.label s(a, c) = some e ∧
      IsComponent P x.idx T Subtype.val ∧ IsComponent (flip hx) x.idx T' Subtype.val ∧
        T.IsFlip T' e := by
  let ι := {e : P.Edge // ∃ y : P.Dart, y.idx = x.idx ∧ P.edgeAt y = e}
  let e₀ : ι := ⟨P.edgeAt x, x, rfl, rfl⟩
  let lab₀ : FareyCusp → FareyCusp → Option ι := fun u v =>
    if h : P.chord x.idx u v then some ⟨P.edgeAt ⟨x.idx, u, v, h⟩, ⟨x.idx, u, v, h⟩, rfl, rfl⟩
    else none
  let lab₁ : FareyCusp → FareyCusp → Option ι := fun u v =>
    if Keep x x.idx u v then lab₀ u v else if IsOpposite x x.idx u v then some e₀ else none
  have hR := corners_subset x
  have hR' : region (flip hx) x.idx (corners x) = region P x.idx (corners x) := by
    ext z
    simp only [region, isFolded_flip_iff hx]
  have hsrc : x.src ∈ region P x.idx (corners x) := hR (Or.inl rfl)
  have hdst : x.dst ∈ region P x.idx (corners x) := hR (Or.inr (Or.inl rfl))
  have hapex : x.apex ∈ region P x.idx (corners x) := hR (Or.inr (Or.inr rfl))
  have h₀ : ∀ u v (h : P.chord x.idx u v),
      lab₀ u v = some ⟨P.edgeAt ⟨x.idx, u, v, h⟩, ⟨x.idx, u, v, h⟩, rfl, rfl⟩ :=
    fun u v h => dif_pos h
  have h₀' : ∀ u v, ¬P.chord x.idx u v → lab₀ u v = none := fun u v h => dif_neg h
  have hι : ∀ j : ι, ∃ u v, ∃ h : P.chord x.idx u v,
      (⟨P.edgeAt ⟨x.idx, u, v, h⟩, ⟨x.idx, u, v, h⟩, rfl, rfl⟩ : ι) = j := by
    rintro ⟨e, ⟨j, u, v, h⟩, hj, rfl⟩
    change j = x.idx at hj
    subst hj
    exact ⟨u, v, h, rfl⟩
  have hsome₀ : ∀ u v, (lab₀ u v).isSome ↔ P.chord x.idx u v := fun u v => by
    by_cases h : P.chord x.idx u v
    · simp [h₀ u v h, h]
    · simp [h₀' u v h, h]
  have hsymm₀ : ∀ u v, lab₀ u v = lab₀ v u := fun u v => by
    by_cases h : P.chord x.idx u v
    · rw [h₀ u v h, h₀ v u (P.symm _ _ _ h)]
      exact congrArg some (Subtype.ext (edgeAt_rev (⟨x.idx, u, v, h⟩ : P.Dart)).symm)
    · rw [h₀' u v h, h₀' v u fun h' => h (P.symm _ _ _ h')]
  have horbit₀ : ∀ u v u' v', P.chord x.idx u v → (lab₀ u v = lab₀ u' v' ↔
      ∃ g ∈ G x.idx, g • u = u' ∧ g • v = v' ∨ g • u = v' ∧ g • v = u') := by
    intro u v u' v' h
    by_cases h' : P.chord x.idx u' v'
    · rw [h₀ u v h, h₀ u' v' h', Option.some_inj, Subtype.mk.injEq, edgeAt_eq_iff]
      exact and_iff_right rfl
    · rw [h₀ u v h, h₀' u' v' h']
      refine iff_of_false (by simp) ?_
      rintro ⟨g, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h' (P.invariant _ g hg _ _ h)
      · exact h' (P.symm _ _ _ (P.invariant _ g hg _ _ h))
  obtain ⟨T, hTl, hT⟩ := exists_isComponent (isSpread_corners x) rfl hR rfl hsrc hdst lab₀ hsymm₀
    hsome₀ horbit₀ fun j => by
      obtain ⟨u, v, h, rfl⟩ := hι j
      exact ⟨u, v, h₀ u v h⟩
  have hop : IsOpposite x x.idx x.rev.apex x.apex :=
    ⟨rfl, 1, one_mem _, Or.inl ⟨one_smul _ _, one_smul _ _⟩⟩
  have h₁ : ∀ u v, Keep x x.idx u v → lab₁ u v = lab₀ u v := fun u v h => if_pos h
  have h₁' : ∀ u v, IsOpposite x x.idx u v → lab₁ u v = some e₀ := fun u v h =>
    (if_neg fun h' => h.not_chord h'.1).trans (if_pos h)
  have h₁'' : ∀ u v, ¬(flip hx).chord x.idx u v → lab₁ u v = none := fun u v h =>
    (if_neg fun h' => h (Or.inl h')).trans (if_neg fun h' => h (Or.inr h'))
  obtain ⟨T', hTl', hT'⟩ := exists_isComponent (P := flip hx) (isSpread_corners x) hR' hR
    (x := ⟨x.idx, x.dst, x.apex, Or.inl (keep_sides hx).2.2.1⟩) rfl hdst hapex lab₁ (fun u v => by
      by_cases h : (flip hx).chord x.idx u v
      · rcases h with h | h
        · rw [h₁ u v h, h₁ v u h.symm, hsymm₀]
        · rw [h₁' u v h, h₁' v u h.symm]
      · rw [h₁'' u v h, h₁'' v u fun h' => h ((flip hx).symm _ _ _ h')])
    (fun u v => by
      by_cases h : (flip hx).chord x.idx u v
      · refine iff_of_true ?_ h
        rcases h with h | h
        · rw [h₁ u v h, hsome₀]; exact h.1
        · rw [h₁' u v h]; rfl
      · rw [h₁'' u v h]
        exact iff_of_false (by simp) h)
    (fun u v u' v' h => by
      have hke : ∀ {u v}, Keep x x.idx u v → lab₁ u v ≠ some e₀ := fun {u v} h e => by
        rw [h₁ u v h, h₀ u v h.1, Option.some_inj, Subtype.mk.injEq] at e
        exact h.2 e
      have hcase : (flip hx).chord x.idx u' v' ∨ lab₁ u' v' = none :=
        or_iff_not_imp_left.2 (h₁'' u' v')
      rcases h with h | h
      · constructor
        · intro e
          rcases hcase with (h' | h') | h'
          · rw [h₁ u v h, h₁ u' v' h'] at e
            exact (horbit₀ u v u' v' h.1).1 e
          · exact absurd (e.trans (h₁' u' v' h')) (hke h)
          · rw [h₁ u v h, h₀ u v h.1, h'] at e
            exact absurd e (by simp)
        · rintro ⟨g, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · rw [h₁ u v h, h₁ _ _ (h.smul hg)]
            exact (horbit₀ _ _ _ _ h.1).2 ⟨g, hg, Or.inl ⟨rfl, rfl⟩⟩
          · rw [h₁ u v h, h₁ _ _ (h.smul hg).symm]
            exact (horbit₀ _ _ _ _ h.1).2 ⟨g, hg, Or.inr ⟨rfl, rfl⟩⟩
      · rw [h₁' u v h]
        constructor
        · intro e
          rcases hcase with (h' | h') | h'
          · exact absurd e.symm (hke h')
          · obtain ⟨-, g, hg, h⟩ := h
            obtain ⟨-, k, hk, h'⟩ := h'
            refine ⟨k * g⁻¹, mul_mem hk (inv_mem hg), ?_⟩
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp only [mul_smul, inv_smul_smul]
            · exact h'.imp id And.symm
            · exact h'.symm.imp id And.symm
          · rw [h'] at e
            exact absurd e (by simp)
        · rintro ⟨g, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact (h₁' _ _ (h.smul hg)).symm
          · exact (h₁' _ _ (h.smul hg).symm).symm)
    (fun j => by
      obtain ⟨u, v, h, rfl⟩ := hι j
      by_cases he : P.edgeAt ⟨_, u, v, h⟩ = P.edgeAt x
      · exact ⟨_, _, (h₁' _ _ hop).trans (congrArg some (Subtype.ext he.symm))⟩
      · exact ⟨u, v, (h₁ u v ⟨h, he⟩).trans (h₀ u v h)⟩)
  have he₀ : T.label s(⟨x.src, hsrc⟩, ⟨x.dst, hdst⟩) = some e₀ :=
    (hTl ⟨x.src, hsrc⟩ ⟨x.dst, hdst⟩).trans (h₀ _ _ x.chord)
  refine ⟨_, ι, T, T', ⟨x.src, hsrc⟩, ⟨x.dst, hdst⟩, e₀, rfl, rfl, he₀, hT, hT', ?_⟩
  refine (isFlip_iff hT hT' ?_ x rfl rfl rfl he₀).2 ⟨⟨hx, rfl⟩, ?_⟩
  · exact fun j hj u v h => Or.inl ⟨h, fun e => hj (edgeAt_eq_iff.1 e).1⟩
  · intro s j hj hs h
    induction s using Sym2.ind with
    | _ a b =>
      rw [hTl] at h
      have hab : P.chord x.idx a.1 b.1 := (hsome₀ _ _).1 (Option.isSome_iff_exists.2 ⟨j, h⟩)
      rw [hTl', h₁ _ _ ⟨hab, fun e => hj ?_⟩]
      · exact h
      · rw [h₀ _ _ hab, Option.some_inj] at h
        exact h ▸ Subtype.ext e

end Published2.Links.Farey
