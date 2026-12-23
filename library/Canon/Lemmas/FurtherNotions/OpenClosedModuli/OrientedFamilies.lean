/-
Oriented families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CompositeExists
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.EndLines
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluedOrientations
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Pullback
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.ThinExists
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Powers

/-!
# Oriented families of surfaces with open and closed boundaries

An orientation of a family of surfaces is a generator of the determinant line of its cohomology
relative to all outgoing boundaries.  Orientations are pulled back along maps of simplices.

## Main definitions

* `FurtherNotions.OpenClosedModuli.OrientedFamily`: families with an orientation.
-/

open AlgebraicTopology CategoryTheory ChainFactorization DetCohomology Function Module Set
  StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions PairOrientation

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {l m n : ℕ}

theorem degree_eq_eulerChar (X : OpenClosedFamily α β n) :
    X.degree = eulerChar (relCoboundary (outgoingEnds X)) := by
  rw [degree_eq, (relH0Equiv _).finrank_eq, (relH1Equiv _).finrank_eq]
  rfl

/-- A family of surfaces over a simplex, with an orientation of the determinant line of its
cohomology relative to the outgoing boundaries. -/
abbrev OrientedFamily (α β : OpenClosedBoundary L) (n : ℕ) : Type _ :=
  (X : OpenClosedFamily α β n) × PairOrientation (outgoingEnds X)

namespace OrientedFamily

/-- The pullback of an orientation along a map of simplices. -/
abbrev pull (x : OrientedFamily α β n) {X : OpenClosedFamily α β m}
    (f : X.simplex ⟶ x.1.simplex) : OrientedFamily α β m :=
  ⟨X, x.2.pull (ModuliSimplex.total f) (mapsTo_outgoingEnds f) (bijective_total f)⟩

/-- The pullback of a family along a map of vertices. -/
abbrev comap (x : OrientedFamily α β n) (θ : Fin (m + 1) → Fin (n + 1)) : OrientedFamily α β m :=
  x.pull (ModuliSimplex.proj θ x.1)

/-- Isomorphism of oriented families. -/
def IsIso (x y : OrientedFamily α β n) : Prop :=
  ∃ f : x.1.simplex ⟶ y.1.simplex, f.1.1 = id ∧ y.pull f = x

/-- The oriented family `z` is glued from `x` and the later `y`. -/
def IsComposite (x : OrientedFamily α β n) (y : OrientedFamily β γ n) (z : OrientedFamily α γ n) :
    Prop :=
  ∃ i j, ∃ h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j,
    PairOrientation.IsGlued (totalMap h.left.1.1) (totalMap h.right.1.1) x.2 y.2 z.2

/-- The oriented family `z` is the union of `x` and `y`, where `x` is the later piece for the
orientation. -/
def IsUnion (x : OrientedFamily α α' n) (y : OrientedFamily β β' n)
    (z : OrientedFamily (α.union β) (α'.union β') n) : Prop :=
  ∃ i j, ∃ h : OpenClosedFamily.IsUnion x.1 y.1 z.1 i j,
    PairOrientation.IsGlued (totalMap h.right.1.1) (totalMap h.left.1.1) y.2 x.2 z.2

/-- The oriented family `x` consists of the thinnest strips and annuli of `e`. -/
def IsThin (e : BoundaryIso α β) (x : OrientedFamily α β n) : Prop :=
  StatementNotions.OpenModuli.OpenClosedFamily.IsThin e x.1 ∧ x.2.IsOne

theorem total_eq {X Y : OpenClosedFamily α β n} (f : X.simplex ⟶ Y.simplex) (hf : f.1.1 = id)
    (h : X.IsIso Y f.1.2) : ModuliSimplex.total f = totalMap h.isEmbeddingFamily :=
  ContinuousMap.ext fun q => Prod.ext (by
    rw [totalMap_apply, ← simplexMap_id q.1, ← hf]
    rfl) rfl

theorem isIso_iff {x y : OrientedFamily α β n} : x.IsIso y ↔ ∃ φ, ∃ h : x.1.IsIso y.1 φ,
    PairOrientation.IsPullback (totalMap h.isEmbeddingFamily) x.2 y.2 := by
  constructor
  · rintro ⟨f, hf, e⟩
    have h := ModuliSimplex.isIso_of_eq_id f hf
    refine ⟨_, h, ?_⟩
    rw [← total_eq f hf h]
    exact ⟨mapsTo_outgoingEnds f, bijective_total f, eq_of_heq (Sigma.ext_iff.1 e).2⟩
  · rintro ⟨φ, h, hm, hb, e⟩
    let f : x.1.simplex ⟶ y.1.simplex :=
      ⟨(id, φ), h.trans (OpenClosedFamily.isIso_of_eq y.1.comap_id.symm)⟩
    refine ⟨f, rfl, congrArg (Sigma.mk x.1) (Eq.trans ?_ e)⟩
    exact PairOrientation.pull_congr (total_eq f rfl h) y.2

section Isomorphisms

variable {x y z : OrientedFamily α β n}

theorem isPullback_pull (x : OrientedFamily α β n) {X : OpenClosedFamily α β m}
    (f : X.simplex ⟶ x.1.simplex) : IsPullback (ModuliSimplex.total f) (x.pull f).2 x.2 :=
  ⟨mapsTo_outgoingEnds f, bijective_total f, rfl⟩

theorem isPairIso_totalMap {X Y : OpenClosedFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : X.IsIso Y φ) :
    IsPairIso (outgoingEnds X) (outgoingEnds Y) (totalMap h.isEmbeddingFamily) :=
  ⟨isOpenEmbedding_totalMap _, h.surjective_totalMap, mem_outgoingEnds_iff h⟩

theorem IsIso.refl (x : OrientedFamily α β n) : x.IsIso x :=
  isIso_iff.2 ⟨_, .refl x.1, isPullback_of_eq_id (fun _ => rfl) _⟩

theorem IsIso.symm (h : x.IsIso y) : y.IsIso x := by
  obtain ⟨φ, h, H⟩ := isIso_iff.1 h
  obtain ⟨ψ, h', e⟩ := h.exists_symm
  exact isIso_iff.2 ⟨ψ, h', H.symm (isPairIso_totalMap h').mapsTo (isPairIso_totalMap h').bijective
    fun q => Prod.ext rfl (e q.1 q.2)⟩

theorem IsIso.trans (h : x.IsIso y) (h' : y.IsIso z) : x.IsIso z := by
  obtain ⟨φ, h, H⟩ := isIso_iff.1 h
  obtain ⟨ψ, h', H'⟩ := isIso_iff.1 h'
  exact isIso_iff.2 ⟨_, h.trans h', H.trans H'⟩

theorem IsIso.comap (h : x.IsIso y) (θ : Fin (m + 1) → Fin (n + 1)) :
    (x.comap θ).IsIso (y.comap θ) := by
  obtain ⟨φ, h, H⟩ := isIso_iff.1 h
  have h' := h.comap θ
  refine isIso_iff.2 ⟨_, h', ?_⟩
  exact ((x.isPullback_pull (ModuliSimplex.proj θ x.1)).trans H).of_comp
    (y.isPullback_pull (ModuliSimplex.proj θ y.1)) (fun _ => rfl) (isPairIso_totalMap h').mapsTo
      (isPairIso_totalMap h').bijective

theorem isIso_comap_id (x : OrientedFamily α β n) : (x.comap id).IsIso x :=
  ⟨ModuliSimplex.proj id x.1, rfl, rfl⟩

theorem isIso_comap_comp (x : OrientedFamily α β n) (η : Fin (m + 1) → Fin (n + 1))
    (θ : Fin (l + 1) → Fin (m + 1)) : (x.comap (η ∘ θ)).IsIso ((x.comap η).comap θ) := by
  have h := OpenClosedFamily.isIso_of_eq (x.1.comap_comp η θ)
  refine isIso_iff.2 ⟨_, h, ?_⟩
  exact (x.isPullback_pull (ModuliSimplex.proj (η ∘ θ) x.1)).of_comp
    (((x.comap η).isPullback_pull (ModuliSimplex.proj θ (x.1.comap η))).trans
      (x.isPullback_pull (ModuliSimplex.proj η x.1)))
    (fun q => Prod.ext (simplexMap_comp η θ q.1).symm rfl) (isPairIso_totalMap h).mapsTo
      (isPairIso_totalMap h).bijective

theorem IsIso.neg (h : x.IsIso y) : IsIso ⟨x.1, -x.2⟩ ⟨y.1, -y.2⟩ := by
  obtain ⟨φ, h, H⟩ := isIso_iff.1 h
  refine isIso_iff.2 ⟨φ, h, ?_⟩
  exact H.neg

theorem degree_comap (x : OrientedFamily α β n) (θ : Fin (m + 1) → Fin (n + 1)) :
    (x.comap θ).1.degree = x.1.degree := by
  have := ModuliSimplex.degree_eq (ModuliSimplex.proj θ x.1)
  exact this

theorem IsIso.degree_eq (h : x.IsIso y) : x.1.degree = y.1.degree := by
  obtain ⟨f, -⟩ := h
  have := ModuliSimplex.degree_eq f
  exact this

end Isomorphisms

section Composites

variable {x x' : OrientedFamily α β n} {y y' : OrientedFamily β γ n} {z z' : OrientedFamily α γ n}

theorem exists_isComposite (x : OrientedFamily α β n) (y : OrientedFamily β γ n) :
    ∃ z, IsComposite x y z := by
  obtain ⟨Z, i, j, h⟩ := OpenClosedModuli.exists_isComposite x.1 y.1
  obtain ⟨o, ho⟩ := (isPairGluing_composite h).exists_isGlued x.2 y.2
  exact ⟨⟨Z, o⟩, i, j, h, ho⟩

theorem IsComposite.isIso (h : IsComposite x y z) (h' : IsComposite x' y' z') (hx : x.IsIso x')
    (hy : y.IsIso y') : z.IsIso z' := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨i', j', h', H'⟩ := h'
  obtain ⟨φ, hφ, Hφ⟩ := isIso_iff.1 hx
  obtain ⟨ψ, hψ, Hψ⟩ := isIso_iff.1 hy
  obtain ⟨χ, hχ, e₁, e₂⟩ := h.exists_isIso_pieces h' hφ hψ
  refine isIso_iff.2 ⟨χ, hχ, ?_⟩
  exact (isPairGluing_composite h').isPullback_of_isGlued (isPairGluing_composite h)
    (u := totalMap hφ.isEmbeddingFamily) (v := totalMap hψ.isEmbeddingFamily)
    (fun q => Prod.ext rfl (e₁ q.1 q.2)) (fun q => Prod.ext rfl (e₂ q.1 q.2))
      (isPairIso_totalMap hχ).bijective Hφ Hψ H' H

theorem IsComposite.comap (h : IsComposite x y z) (θ : Fin (m + 1) → Fin (n + 1)) :
    IsComposite (x.comap θ) (y.comap θ) (z.comap θ) := by
  obtain ⟨i, j, h, H⟩ := h
  refine ⟨_, _, h.comap θ, ?_⟩
  exact (isPairGluing_composite h).isGlued_of_isPullback (isPairGluing_composite (h.comap θ))
    (fun _ => rfl) (fun _ => rfl) (x.isPullback_pull (ModuliSimplex.proj θ x.1))
    (y.isPullback_pull (ModuliSimplex.proj θ y.1)) (z.isPullback_pull (ModuliSimplex.proj θ z.1)) H

theorem IsComposite.neg_left (h : IsComposite x y z) : IsComposite ⟨x.1, -x.2⟩ y ⟨z.1, -z.2⟩ := by
  obtain ⟨i, j, h, H⟩ := h
  exact ⟨i, j, h, H.neg_left⟩

theorem IsComposite.neg_right (h : IsComposite x y z) : IsComposite x ⟨y.1, -y.2⟩ ⟨z.1, -z.2⟩ := by
  obtain ⟨i, j, h, H⟩ := h
  exact ⟨i, j, h, H.neg_right⟩

theorem IsComposite.degree_eq (h : IsComposite x y z) : z.1.degree = y.1.degree + x.1.degree := by
  obtain ⟨i, j, h, H⟩ := h
  have hd := (isPairGluing_composite h).eulerChar_eq
  rw [← degree_eq_eulerChar, ← degree_eq_eulerChar, ← degree_eq_eulerChar] at hd
  exact hd.trans (add_comm _ _)

theorem IsComposite.assoc {δ : OpenClosedBoundary L} {w : OrientedFamily γ δ n}
    {v : OrientedFamily β δ n} {t : OrientedFamily α δ n} (h : IsComposite x y z)
    (hv : IsComposite y w v) (ht : IsComposite z w t) : IsComposite x v t := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨p, q, hv, Hv⟩ := hv
  obtain ⟨k, l, ht, Ht⟩ := ht
  obtain ⟨m, hm, e₁, e₂⟩ := h.assoc ht hv
  refine ⟨_, m, hm, ?_⟩
  exact (isPairGluing_composite h).isGlued_assoc (isPairGluing_composite ht)
    (isPairGluing_composite hv) (isPairGluing_composite hm) (fun q => Prod.ext rfl (e₁ q.1 q.2))
      (fun q => Prod.ext rfl (e₂ q.1 q.2)) H Ht Hv

end Composites

section Unions

variable {α'' β'' : OpenClosedBoundary L} {x x' : OrientedFamily α α' n}
  {y y' : OrientedFamily β β' n} {z z' : OrientedFamily (α.union β) (α'.union β') n}

theorem exists_isUnion (x : OrientedFamily α α' n) (y : OrientedFamily β β' n) :
    ∃ z, IsUnion x y z := by
  obtain ⟨Z, i, j, h⟩ := x.1.exists_isUnion y.1
  obtain ⟨o, ho⟩ := (isPairGluing_union h).exists_isGlued y.2 x.2
  exact ⟨⟨Z, o⟩, i, j, h, ho⟩

theorem IsUnion.isIso (h : IsUnion x y z) (h' : IsUnion x' y' z') (hx : x.IsIso x')
    (hy : y.IsIso y') : z.IsIso z' := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨i', j', h', H'⟩ := h'
  obtain ⟨φ, hφ, Hφ⟩ := isIso_iff.1 hx
  obtain ⟨ψ, hψ, Hψ⟩ := isIso_iff.1 hy
  obtain ⟨χ, hχ, e₁, e₂⟩ := h.exists_isIso_pieces h' hφ hψ
  refine isIso_iff.2 ⟨χ, hχ, ?_⟩
  exact (isPairGluing_union h').isPullback_of_isGlued (isPairGluing_union h)
    (u := totalMap hψ.isEmbeddingFamily) (v := totalMap hφ.isEmbeddingFamily)
    (fun q => Prod.ext rfl (e₂ q.1 q.2)) (fun q => Prod.ext rfl (e₁ q.1 q.2))
      (isPairIso_totalMap hχ).bijective Hψ Hφ H' H

theorem IsUnion.comap (h : IsUnion x y z) (θ : Fin (m + 1) → Fin (n + 1)) :
    IsUnion (x.comap θ) (y.comap θ) (z.comap θ) := by
  obtain ⟨i, j, h, H⟩ := h
  refine ⟨_, _, h.comap θ, ?_⟩
  exact (isPairGluing_union h).isGlued_of_isPullback (isPairGluing_union (h.comap θ))
    (fun _ => rfl) (fun _ => rfl) (y.isPullback_pull (ModuliSimplex.proj θ y.1))
    (x.isPullback_pull (ModuliSimplex.proj θ x.1)) (z.isPullback_pull (ModuliSimplex.proj θ z.1)) H

theorem IsUnion.neg_left (h : IsUnion x y z) : IsUnion ⟨x.1, -x.2⟩ y ⟨z.1, -z.2⟩ := by
  obtain ⟨i, j, h, H⟩ := h
  exact ⟨i, j, h, H.neg_right⟩

theorem IsUnion.neg_right (h : IsUnion x y z) : IsUnion x ⟨y.1, -y.2⟩ ⟨z.1, -z.2⟩ := by
  obtain ⟨i, j, h, H⟩ := h
  exact ⟨i, j, h, H.neg_left⟩

theorem IsUnion.degree_eq (h : IsUnion x y z) : z.1.degree = x.1.degree + y.1.degree := by
  obtain ⟨i, j, h, H⟩ := h
  have hd := (isPairGluing_union h).eulerChar_eq
  rw [← degree_eq_eulerChar, ← degree_eq_eulerChar, ← degree_eq_eulerChar] at hd
  exact hd.trans (add_comm _ _)

/-- Unions of composites are composites of unions, up to the sign of the exchange. -/
theorem IsUnion.interchange {w : OrientedFamily α' α'' n} {w' : OrientedFamily β' β'' n}
    {u : OrientedFamily (α'.union β') (α''.union β'') n}
    {s : OrientedFamily (α.union β) (α''.union β'') n} {v : OrientedFamily α α'' n}
    {v' : OrientedFamily β β'' n} (h : IsUnion x y z) (hu : IsUnion w w' u)
    (hs : IsComposite z u s) (hv : IsComposite x w v) (hv' : IsComposite y w' v') :
    IsUnion v v' (if Even (w'.1.degree * x.1.degree) then s else ⟨s.1, -s.2⟩) := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨i', j', hu, Hu⟩ := hu
  obtain ⟨k, k', hs, Hs⟩ := hs
  obtain ⟨p, p', hv, Hv⟩ := hv
  obtain ⟨q, q', hv', Hv'⟩ := hv'
  obtain ⟨f, g, hfg, e₁, e₂, e₃, e₄⟩ := h.interchange hu hs hv hv'
  have key := (isPairGluing_composite hs).isGlued_interchange (isPairGluing_union h)
    (isPairGluing_union hu) (isPairGluing_union hfg) (isPairGluing_composite hv')
    (isPairGluing_composite hv) (fun q => Prod.ext rfl (e₁ q.1 q.2))
    (fun q => Prod.ext rfl (e₂ q.1 q.2)) (fun q => Prod.ext rfl (e₃ q.1 q.2))
    (fun q => Prod.ext rfl (e₄ q.1 q.2)) Hs H Hu Hv' Hv
  rw [← degree_eq_eulerChar, ← degree_eq_eulerChar] at key
  split_ifs with hE
  · rw [if_pos hE] at key
    exact ⟨f, g, hfg, key⟩
  · rw [if_neg hE] at key
    exact ⟨f, g, hfg, key⟩

end Unions

section Thin

variable {e : BoundaryIso α β}

theorem forall_mem_outgoingEnds {X : OpenClosedFamily α β n} (h : X.IsThin e)
    (q : ExtendedSimplex n × X.carrier) : q ∈ outgoingEnds X := by
  obtain ⟨p, hp⟩ := h.exists_eq q.1 q.2
  exact mk_mem_outgoingEnds_iff.2 ⟨_, (h.outgoing q.1 p).trans hp⟩

/-- Thin surfaces glued to the outgoing boundaries do not change the pair of a family. -/
theorem isPairIso_left {S : OpenClosedFamily α β n} (hS : S.IsThin e) {X : OpenClosedFamily γ α n}
    {Z : OpenClosedFamily γ β n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → S.carrier → Z.carrier} (h : X.IsComposite S Z i j) :
    IsPairIso (outgoingEnds X) (outgoingEnds Z) (totalMap h.left.1.1) := by
  refine ⟨isOpenEmbedding_totalMap _, fun ⟨b, z⟩ => ?_, fun ⟨b, x⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := hS.surjective_left h b z
    exact ⟨(b, x), rfl⟩
  · rw [totalMap_apply, mk_mem_outgoingEnds_iff, mk_mem_outgoingEnds_iff]
    refine ⟨fun ⟨p, hp⟩ => ⟨p.map e, ?_⟩, fun ⟨p, hp⟩ => ?_⟩
    · rw [hS.outgoing_eq h, hp]
    · obtain ⟨p, rfl⟩ := EndPoint.map_surjective e p
      exact ⟨p, h.left.injective b ((hS.outgoing_eq h b p).symm.trans hp)⟩

/-- Thin surfaces glued to the incoming boundaries do not change the pair of a family. -/
theorem isPairIso_right {S : OpenClosedFamily α β n} (hS : S.IsThin e) {X : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → S.carrier → Z.carrier}
    {j : ExtendedSimplex n → X.carrier → Z.carrier} (h : S.IsComposite X Z i j) :
    IsPairIso (outgoingEnds X) (outgoingEnds Z) (totalMap h.right.1.1) := by
  refine ⟨isOpenEmbedding_totalMap _, fun ⟨b, z⟩ => ?_, fun ⟨b, x⟩ => exists_congr fun k =>
    exists_congr fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := hS.surjective_right h b z
    exact ⟨(b, x), rfl⟩
  · change _ ↔ Z.outgoing k b z = j b x
    rw [h.outgoing, (h.right.injective b).eq_iff]

/-- The empty surface does not change a union. -/
theorem isPairIso_union {O : OpenClosedFamily α β n} (hO : O.IsThin e) (hα : IsEmpty (EndPoint α))
    {X : OpenClosedFamily α' β' n} {Z : OpenClosedFamily (α.union α') (β.union β') n}
    {i : ExtendedSimplex n → O.carrier → Z.carrier} {j : ExtendedSimplex n → X.carrier → Z.carrier}
    (h : O.IsUnion X Z i j) :
    IsPairIso (outgoingEnds X) (outgoingEnds Z) (totalMap h.right.1.1) := by
  refine ⟨isOpenEmbedding_totalMap _, fun ⟨b, z⟩ => ?_, fun ⟨b, x⟩ => ?_⟩
  · rcases h.mem_range b z with ⟨x, -⟩ | ⟨x, rfl⟩
    · exact isEmptyElim (hO.exists_eq b x).choose
    · exact ⟨(b, x), rfl⟩
  · rw [totalMap_apply, mk_mem_outgoingEnds_iff, mk_mem_outgoingEnds_iff]
    refine ⟨fun ⟨p, hp⟩ => ⟨.inr β p, ?_⟩, fun ⟨p, hp⟩ => ?_⟩
    · rw [h.outPoint_inr, hp]
    · obtain ⟨q, -, hq⟩ := h.outPoint_eq_right_iff.1 hp
      exact ⟨q, hq⟩

end Thin

section Units

variable {e : BoundaryIso α β} {x y : OrientedFamily α β n}

theorem exists_isThin (n : ℕ) (e : BoundaryIso α β) : ∃ x : OrientedFamily α β n, IsThin e x := by
  obtain ⟨X, hX⟩ := StatementNotions.OpenModuli.OpenClosedFamily.exists_isThin n e
  obtain ⟨o, ho⟩ := exists_isOne (forall_mem_outgoingEnds hX)
  exact ⟨⟨X, o⟩, hX, ho⟩

theorem IsThin.isIso (h : IsThin e x) (h' : IsThin e y) : x.IsIso y := by
  obtain ⟨φ, hφ⟩ := h.1.exists_isIso h'.1
  refine isIso_iff.2 ⟨φ, hφ, ?_⟩
  have hp := isPairIso_totalMap hφ
  have H : IsPullback (totalMap hφ.isEmbeddingFamily) (y.2.pull _ hp.mapsTo hp.bijective) y.2 :=
    ⟨hp.mapsTo, hp.bijective, rfl⟩
  rwa [(H.isOne_iff.2 h'.2).unique h.2] at H

theorem IsThin.comap (h : IsThin e x) (θ : Fin (m + 1) → Fin (n + 1)) : IsThin e (x.comap θ) :=
  ⟨h.1.comap θ, (x.isPullback_pull (ModuliSimplex.proj θ x.1)).isOne_iff.2 h.2⟩

theorem IsThin.degree_eq (h : IsThin e x) : x.1.degree = 0 :=
  (degree_eq_eulerChar x.1).trans
    (eulerChar_eq_of_res ⟨_, isQuis_zeroApprox_of_forall_mem (forall_mem_outgoingEnds h.1)⟩)

/-- Thin surfaces with their standard orientation, glued to the outgoing boundaries, can be left
out. -/
theorem IsThin.isGlued_right_iff (h : IsThin e y) {x : OrientedFamily γ α n}
    {z : OrientedFamily γ β n} {i : ExtendedSimplex n → x.1.carrier → z.1.carrier}
    {j : ExtendedSimplex n → y.1.carrier → z.1.carrier} (hc : x.1.IsComposite y.1 z.1 i j) :
    PairOrientation.IsGlued (totalMap hc.left.1.1) (totalMap hc.right.1.1) x.2 y.2 z.2 ↔
      IsPullback (totalMap hc.left.1.1) x.2 z.2 :=
  (isPairGluing_composite hc).isGlued_one_right_iff h.2 (isPairIso_left h.1 hc).isQuis

/-- Thin surfaces with their standard orientation, glued to the incoming boundaries, can be left
out. -/
theorem IsThin.isGlued_left_iff (h : IsThin e x) {y : OrientedFamily β γ n}
    {z : OrientedFamily α γ n} {i : ExtendedSimplex n → x.1.carrier → z.1.carrier}
    {j : ExtendedSimplex n → y.1.carrier → z.1.carrier} (hc : x.1.IsComposite y.1 z.1 i j) :
    PairOrientation.IsGlued (totalMap hc.left.1.1) (totalMap hc.right.1.1) x.2 y.2 z.2 ↔
      IsPullback (totalMap hc.right.1.1) y.2 z.2 :=
  (isPairGluing_composite hc).isGlued_one_left_iff h.2 (isPairIso_right h.1 hc).isQuis

theorem isComposite_thin (x : OrientedFamily α β n) {s : OrientedFamily β β n}
    (hs : IsThin (.refl β) s) : IsComposite x s x := by
  obtain ⟨j, h⟩ :=
    StatementNotions.OpenModuli.OpenClosedFamily.exists_isComposite_refl_right hs.1 x.1
  exact ⟨_, j, h, (hs.isGlued_right_iff h).2 (isPullback_of_eq_id (fun _ => rfl) x.2)⟩

theorem thin_isComposite (x : OrientedFamily α β n) {s : OrientedFamily α α n}
    (hs : IsThin (.refl α) s) : IsComposite s x x := by
  obtain ⟨j, h⟩ :=
    StatementNotions.OpenModuli.OpenClosedFamily.exists_isComposite_refl_left hs.1 x.1
  exact ⟨j, _, h, (hs.isGlued_left_iff h).2 (isPullback_of_eq_id (fun _ => rfl) x.2)⟩

theorem IsThin.trans (hx : IsThin e x) {f : BoundaryIso β γ} {y : OrientedFamily β γ n}
    (hy : IsThin f y) {z : OrientedFamily α γ n} (h : IsComposite x y z) :
    IsThin (e.trans f) z := by
  obtain ⟨i, j, h, H⟩ := h
  exact ⟨hx.1.trans hy.1 h, ((hx.isGlued_left_iff h).1 H).isOne_iff.1 hy.2⟩

theorem IsUnion.isThin {e : BoundaryIso α α'} {f : BoundaryIso β β'} {x : OrientedFamily α α' n}
    {y : OrientedFamily β β' n} {z : OrientedFamily (α.union β) (α'.union β') n}
    (h : IsUnion x y z) (hx : IsThin e x) (hy : IsThin f y) : IsThin (e.union f) z := by
  obtain ⟨i, j, h, H⟩ := h
  have hz := h.isThin hx.1 hy.1
  refine ⟨hz, (((isPairGluing_union h).isGlued_one_left_iff hy.2 ?_).1 H).isOne_iff.1 hx.2⟩
  exact isQuis_of_acyclic (isQuis_zeroApprox_of_forall_mem (forall_mem_outgoingEnds hz))
    (isQuis_zeroApprox_of_forall_mem (forall_mem_outgoingEnds hx.1))

end Units

section Exchange

variable {γ' : OpenClosedBoundary L} {x : OrientedFamily α α' n} {y : OrientedFamily β β' n}

/-- Unions are associative up to thin surfaces that rebracket the boundaries. -/
theorem IsUnion.assoc {z : OrientedFamily (α.union β) (α'.union β') n} {u : OrientedFamily γ γ' n}
    {v : OrientedFamily ((α.union β).union γ) ((α'.union β').union γ') n}
    {a : OrientedFamily ((α'.union β').union γ') (α'.union (β'.union γ')) n}
    {t t' : OrientedFamily ((α.union β).union γ) (α'.union (β'.union γ')) n}
    {w : OrientedFamily (β.union γ) (β'.union γ') n}
    {q : OrientedFamily (α.union (β.union γ)) (α'.union (β'.union γ')) n}
    {b : OrientedFamily ((α.union β).union γ) (α.union (β.union γ)) n}
    (h : IsUnion x y z) (hv : IsUnion z u v) (ha : IsThin (.assoc α' β' γ') a)
    (ht : IsComposite v a t) (hw : IsUnion y u w) (hq : IsUnion x w q)
    (hb : IsThin (.assoc α β γ) b) (ht' : IsComposite b q t') : t.IsIso t' := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨k, l, hv, Hv⟩ := hv
  obtain ⟨p, p', ht, Ht⟩ := ht
  obtain ⟨r, s, hw, Hw⟩ := hw
  obtain ⟨f, g, hq, Hq⟩ := hq
  obtain ⟨c, m, hm, e₁, e₂, e₃⟩ := h.assoc hv ha.1 ht hw hq hb.1
  refine IsComposite.isIso ⟨c, m, hm, (hb.isGlued_left_iff hm).2 ?_⟩ ht' (.refl b) (.refl q)
  exact ((isPairGluing_union hw).isPullback_assoc_iff (isPairGluing_union hq)
    (isPairGluing_union h) (isPairGluing_union hv) (isPairIso_right hb.1 hm)
    (isPairIso_left ha.1 ht) (fun q => Prod.ext rfl (e₃ q.1 q.2).symm)
    (fun q => Prod.ext rfl (e₂ q.1 q.2).symm) (fun q => Prod.ext rfl (e₁ q.1 q.2).symm) Hw Hq H
    Hv).2 ((ha.isGlued_right_iff ht).1 Ht)

/-- Unions can be exchanged up to sign and thin surfaces that exchange the boundaries. -/
theorem IsUnion.swap {z : OrientedFamily (α.union β) (α'.union β') n}
    {a : OrientedFamily (α'.union β') (β'.union α') n}
    {t t' : OrientedFamily (α.union β) (β'.union α') n}
    {q : OrientedFamily (β.union α) (β'.union α') n}
    {b : OrientedFamily (α.union β) (β.union α) n} (h : IsUnion x y z)
    (ha : IsThin (.swap α' β') a) (ht : IsComposite z a t) (hq : IsUnion y x q)
    (hb : IsThin (.swap α β) b) (ht' : IsComposite b q t') :
    t.IsIso (if Even (x.1.degree * y.1.degree) then t' else ⟨t'.1, -t'.2⟩) := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨p, p', ht, Ht⟩ := ht
  obtain ⟨f, g, hq, Hq⟩ := hq
  obtain ⟨c, m, hm, e₁, e₂⟩ := h.swap ha.1 ht hq hb.1
  have key := (isPairGluing_union h).isPullback_swap (isPairGluing_union hq)
    (isPairIso_left ha.1 ht) (isPairIso_right hb.1 hm) (fun q => Prod.ext rfl (e₂ q.1 q.2))
    (fun q => Prod.ext rfl (e₁ q.1 q.2)) H Hq ((ha.isGlued_right_iff ht).1 Ht)
  rw [← degree_eq_eulerChar, ← degree_eq_eulerChar, mul_comm] at key
  split_ifs with hE
  · rw [if_pos hE] at key
    exact IsComposite.isIso ⟨c, m, hm, (hb.isGlued_left_iff hm).2 key⟩ ht' (.refl b) (.refl q)
  · rw [if_neg hE] at key
    have h₁ : IsComposite b q ⟨t.1, -t.2⟩ :=
      ⟨c, m, hm, (hb.isGlued_left_iff (z := ⟨t.1, -t.2⟩) hm).2 key⟩
    have h₂ := (h₁.isIso ht' (.refl b) (.refl q)).neg
    rwa [PairOrientation.neg_neg] at h₂

/-- The union with the empty surface is the surface, up to thin surfaces that renumber the
boundaries. -/
theorem IsUnion.empty {o : OrientedFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 n}
    {x : OrientedFamily α β n}
    {u : OrientedFamily ((OpenBoundary.empty L).1.union α) ((OpenBoundary.empty L).1.union β) n}
    {a : OrientedFamily ((OpenBoundary.empty L).1.union β) β n}
    {b : OrientedFamily ((OpenBoundary.empty L).1.union α) α n}
    {t t' : OrientedFamily ((OpenBoundary.empty L).1.union α) β n} (h : IsUnion o x u)
    (ho : IsThin (.refl _) o) (ha : IsThin (emptyUnion β) a) (ht : IsComposite u a t)
    (hb : IsThin (emptyUnion α) b) (ht' : IsComposite b x t') : t.IsIso t' := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨p, p', ht, Ht⟩ := ht
  obtain ⟨c, hm⟩ := StatementNotions.OpenModuli.OpenClosedFamily.IsUnion.empty ho.1 h ha.1 ht hb.1
  refine IsComposite.isIso ⟨c, _, hm, (hb.isGlued_left_iff hm).2 ?_⟩ ht' (.refl b) (.refl x)
  exact (((isPairGluing_union h).isGlued_one_right_iff ho.2
    (isPairIso_union ho.1 (EndPoint.isEmpty_empty L) h).isQuis).1 H).trans
      ((ha.isGlued_right_iff ht).1 Ht)

end Exchange

end OrientedFamily

end FurtherNotions.OpenClosedModuli
