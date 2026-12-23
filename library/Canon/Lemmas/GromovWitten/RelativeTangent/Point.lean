/-
The point of a stable curve which the last marked point becomes when it is forgotten.
-/
import Canon.Lemmas.GromovWitten.Forget.SectionCurve

/-!
# The place of the last marked point

When the last marked point of a stable curve is forgotten it becomes a point of the stabilised
curve.  This is a point of the given curve unless the last marked point lies with the mark `i` and
one branch of a node on a sphere, which is then contracted: here it is the other branch of the node.

## Main definitions

* `GromovWitten.verticalPoint`: this point, on the normalisation of the given curve.

## Main results

* `GromovWitten.verticalPoint_eq_mark`, `GromovWitten.IsTailPoint.verticalPoint_eq`: its values.
* `GromovWitten.apply_verticalPoint`: isomorphisms of curves respect it.
-/

open Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The point `p` is glued to a sphere with three special points, among them the last marked point
and another one. -/
def IsTailPoint (C : StableNodalCurve g (n + 1)) (p : C.carrier) : Prop :=
  Surface.genus (connectedComponent (C.mark (Fin.last n))) = 0 ∧ ∃ (r : C.carrier) (i : Fin n),
    s(p, r) ∈ C.nodePairs ∧ (range C.mark ∪ C.branchSet) ∩
      connectedComponent (C.mark (Fin.last n)) = {C.mark i.castSucc, C.mark (Fin.last n), r}

open Classical in
/-- **The place of the last marked point** on the normalisation of the curve once it is forgotten:
the point itself, or the point glued to its sphere, when this sphere is contracted to a marked
point. -/
def verticalPoint (C : StableNodalCurve g (n + 1)) : C.carrier :=
  if h : ∃ p, IsTailPoint C p then h.choose else C.mark (Fin.last n)

/-- There is at most one such point. -/
theorem IsTailPoint.unique {C : StableNodalCurve g (n + 1)} {p q : C.carrier}
    (hp : IsTailPoint C p) (hq : IsTailPoint C q) : p = q := by
  obtain ⟨-, r, i, hpr, h⟩ := hp
  obtain ⟨-, r', i', hqr, h'⟩ := hq
  have hr : r ∈ C.branchSet := mem_branchSet_iff.2 ⟨_, hpr, Sym2.mem_mk_right _ _⟩
  have : r ∈ ({C.mark i'.castSucc, C.mark (Fin.last n), r'} : Set C.carrier) := by
    rw [← h', h]
    simp
  obtain rfl | rfl | rfl := this
  exacts [absurd hr (mark_notMem_branchSet C _), absurd hr (mark_notMem_branchSet C _),
    eq_of_pairs hpr hqr]

/-- The value at a tail. -/
theorem IsTailPoint.verticalPoint_eq {C : StableNodalCurve g (n + 1)} {p : C.carrier}
    (hp : IsTailPoint C p) : verticalPoint C = p := by
  have h : ∃ p, IsTailPoint C p := ⟨p, hp⟩
  rw [verticalPoint, dif_pos h]
  exact h.choose_spec.unique hp

/-- Isomorphisms respect such points. -/
theorem IsTailPoint.map {C D : StableNodalCurve g (n + 1)} {p : C.carrier} (hp : IsTailPoint C p)
    {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e) :
    IsTailPoint D (e.toEquiv p) := by
  obtain ⟨h0, r, i, hpr, h⟩ := hp
  have hc : connectedComponent (D.mark (Fin.last n)) =
      e.toEquiv '' connectedComponent (C.mark (Fin.last n)) := by
    rw [he.2]
    exact (image_connectedComponent_eq (biholHomeomorph e).isOpenEmbedding
      (biholHomeomorph e).isClosedEmbedding.isClosed_range _).symm
  refine ⟨?_, e.toEquiv r, i, ?_, ?_⟩
  · rw [hc, ← h0]
    exact genus_eq_of_homeomorph ((biholHomeomorph e).isEmbedding.homeomorphImage _).symm
  · rw [← he.1]
    exact ⟨_, hpr, Sym2.map_mk _ _ _⟩
  · rw [hc, union_comm, ← he.image_special, ← image_inter e.toEquiv.injective, union_comm, h,
      he.2, he.2]
    simp only [image_insert_eq, image_singleton]

/-- **Isomorphisms respect the place** of the last marked point. -/
theorem apply_verticalPoint {C D : StableNodalCurve g (n + 1)}
    {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e) :
    e.toEquiv (verticalPoint C) = verticalPoint D := by
  by_cases h : ∃ p, IsTailPoint C p
  · obtain ⟨p, hp⟩ := h
    rw [hp.verticalPoint_eq, (hp.map he).verticalPoint_eq]
  · have h' : ¬∃ p, IsTailPoint D p := fun ⟨p, hp⟩ => h ⟨_, hp.map he.symm⟩
    rw [verticalPoint, verticalPoint, dif_neg h, dif_neg h', he.2]

/-- The place is the last marked point when this is on no contracted tail. -/
theorem verticalPoint_eq_mark {C : StableNodalCurve g (n + 1)} (h : ∀ p, ¬IsTailPoint C p) :
    verticalPoint C = C.mark (Fin.last n) := by
  rw [verticalPoint, dif_neg (not_exists.2 h)]

variable {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n} {i₀ : C.carrier → C'.carrier}
  {i : Fin n}

/-- **The tail of a curve on a section** is glued to the mark `i` of the stabilised curve. -/
theorem _root_.StableMappingClass.Moduli.IsStabilisationMap.isTailPoint
    (H : IsStabilisationMap C' C i₀)
    (hi : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last n)))
    (hl : C'.mark (Fin.last n) ∉ range i₀) : IsTailPoint C' (i₀ (C.mark i)) := by
  obtain ⟨-, -, ⟨hsurj, -⟩ | ⟨P, rfl, hgK, hcard, -, -, hm⟩⟩ := H
  · exact absurd (hsurj _) hl
  obtain ⟨r, hrK, har⟩ := ((hm i).resolve_left fun h => h.1 hi).2
  have hrb : r ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, har, Sym2.mem_mk_right _ _⟩
  refine ⟨hgK, r, i, har, (eq_of_subset_of_ncard_le ?_ ?_
    (((finite_range _).union (finite_branchSet _)).inter_of_left _)).symm⟩
  · rintro y (rfl | rfl | rfl)
    exacts [⟨Or.inl ⟨_, rfl⟩, hi⟩, ⟨Or.inl ⟨_, rfl⟩, mem_connectedComponent⟩, ⟨Or.inr hrb, hrK⟩]
  · rw [hcard, ncard_insert_of_notMem, ncard_pair]
    · exact fun he => mark_notMem_branchSet C' _ (he ▸ hrb)
    · rintro (he | he)
      exacts [(Fin.castSucc_lt_last _).ne (C'.injective_mark he),
        mark_notMem_branchSet C' _ (he ▸ hrb)]

/-- A point glued to a tail is a marked point of the stabilised curve. -/
theorem _root_.StableMappingClass.Moduli.IsStabilisationMap.exists_of_isTailPoint
    (H : IsStabilisationMap C' C i₀) {p : C'.carrier} (hp : IsTailPoint C' p) :
    C'.mark (Fin.last n) ∉ range i₀ ∧ ∃ i : Fin n,
      C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last n)) ∧ p = i₀ (C.mark i) := by
  obtain ⟨h0, r, i, hpr, h⟩ := id hp
  have hi : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last n)) :=
    (h.superset (mem_insert _ _)).2
  have hrb : r ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, hpr, Sym2.mem_mk_right _ _⟩
  have hl : C'.mark (Fin.last n) ∉ range i₀ := by
    obtain ⟨-, hi₀, ⟨hs, hn, hm⟩ | ⟨P, rfl, -, -, hr, -⟩⟩ := H
    · refine absurd ?_ (not_contracted_of_surjective hi₀ hs hn hm h0)
      rw [h, ncard_insert_of_notMem, ncard_pair]
      · exact fun he => mark_notMem_branchSet C' _ (he ▸ hrb)
      · rintro (he | he)
        exacts [(Fin.castSucc_lt_last _).ne (C'.injective_mark he),
          mark_notMem_branchSet C' _ (he ▸ hrb)]
    · exact fun hl => hr.subset hl mem_connectedComponent
  exact ⟨hl, i, hi, hp.unique (H.isTailPoint hi hl)⟩

end GromovWitten
