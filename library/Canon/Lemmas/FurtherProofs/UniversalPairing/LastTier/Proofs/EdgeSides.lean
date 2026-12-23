/-
The marks of a closed manifold next to the tori of a part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Footprints
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.NextMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Regions
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Proofs.Neighbours

/-!
# The marks next to the tori of a part

A part of a closed manifold is cut along tori, and the closed manifold is cut along these tori and
further ones.  Next to a torus of the part, on each side, there is a piece of the closed manifold.
Its mark is seen in the part when its footprint is large enough.  A hyperbolic piece behind a torus
of the common boundary is not seen.  Then the mark on this side is the fibre class on the other side
of the torus, or the torus itself if no fibre class meets it.

## Main definitions

* `UniversalPairing.IsEndFootprint`: the visible footprint of the piece next to a torus.
* `UniversalPairing.nearFootprint`, `UniversalPairing.torusFootprint`: the footprints next to a
  torus and of the torus itself.
* `UniversalPairing.nearMark`, `UniversalPairing.torusMark`: these footprints as points of the part.

## Main results

* `UniversalPairing.IsSideMap.nearFootprint_smul`: the footprints are equivariant.
-/

open Function SimpleGraph MulAction

noncomputable section

namespace UniversalPairing

/-- The marks of vertices are equivariant. -/
theorem Mark.IsAtVertex.smul {Γ V : Type} [Group Γ] [MulAction Γ V] {T : SimpleGraph V} {v : V}
    {m : Mark Γ} (hT : IsTorusTree Γ T)
    (hV : ∀ v, IsLatticeVertex Γ T v ∨ (∃ t : Γ, IsSeifertVertex T v t) ∨ IsKleinVertex Γ T v)
    (h : m.IsAtVertex T v) (g : Γ) : (m.map (MulAut.conj g)).IsAtVertex T (g • v) := by
  cases m with
  | fibre c hc =>
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨g * t * g⁻¹, ht.smul hT g, rfl⟩
  | rigid K hK =>
    obtain ⟨-, rfl⟩ := h
    have hK' := (isSolidPiece_map_equiv_iff (MulAut.conj g)).2 hK
    obtain ⟨u, hu, e⟩ := (hT.isSolidPiece_iff hV).1 hK'
    have e' : stabilizer Γ (g • v) = (stabilizer Γ v).map (MulAut.conj g).toMonoidHom :=
      stabilizer_smul_eq_stabilizer_map_conj g v
    obtain rfl : u = g • v := (hu.isUnsplit.existsUnique_le_stabilizer hT.isCommutativeTree).unique
      le_rfl (e.trans e'.symm).le
    exact ⟨hu, e'⟩
  | torus => exact h

section Footprint

variable {G Γ V U : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] (f : G →* Γ)
  (R : SimpleGraph U) (u : V → V → U) (d : V × V)

/-- **The footprint of the piece next to a torus**, on the side of the first end of the edge `d`, if
it is visible. -/
def IsEndFootprint (t : Footprint G) : Prop :=
  t.IsVisible ∧ ∃ m : Mark Γ, m.IsAtVertex R (u d.1 d.2) ∧ m.footprint f = t

/-- The footprint of the torus of an edge. -/
def torusFootprint : Footprint G :=
  ⟨2, stabilizer G d, stabilizer G d⟩

open Classical in
/-- **The footprint next to a torus**: that of the piece on the side of the first end if it is
visible, or that of the fibre class on the other side, or that of the torus. -/
def nearFootprint : Footprint G :=
  if h : ∃ t, IsEndFootprint f R u d t then h.choose
  else if h : ∃ t, IsEndFootprint f R u d.swap t ∧ t.colour = 0 then h.choose
  else torusFootprint d

open Classical in
/-- **The mark next to a torus**, as a point of a set of footprints.  What is not in the set is sent
to a given point. -/
def nearMark {M : Set (Footprint G)} (w : M) : M :=
  if h : nearFootprint f R u d ∈ M then ⟨_, h⟩ else w

open Classical in
/-- **The mark of a torus**, or that next to it if the torus is no mark. -/
def torusMark {M : Set (Footprint G)} (w : M) : M :=
  if h : torusFootprint d ∈ M then ⟨_, h⟩ else nearMark f R u d w

variable {f R u d}

omit [MulAction G V] in
/-- There is at most one visible piece on each side of a torus. -/
theorem IsEndFootprint.eq {t t' : Footprint G} (h : IsEndFootprint f R u d t)
    (h' : IsEndFootprint f R u d t') : t = t' := by
  obtain ⟨-, m, hm, rfl⟩ := h
  obtain ⟨-, m', hm', rfl⟩ := h'
  rw [hm.eq hm']

/-- A visible piece is the one next to the torus. -/
theorem IsEndFootprint.nearFootprint_eq {t : Footprint G} (h : IsEndFootprint f R u d t) :
    nearFootprint f R u d = t := by
  rw [nearFootprint, dif_pos ⟨t, h⟩]
  exact (Exists.choose_spec (⟨t, h⟩ : ∃ t, IsEndFootprint f R u d t)).eq h

/-- The footprint of a torus is equivariant. -/
theorem torusFootprint_smul (x : G) (d : V × V) :
    (torusFootprint (x • d) : Footprint G) = x • torusFootprint d := by
  have h : stabilizer G (x • d) = (stabilizer G d).comap (MulAut.conj x⁻¹).toMonoidHom := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, map_inv]
    exact Subgroup.map_equiv_eq_comap_symm (MulAut.conj x) _
  exact Footprint.ext rfl (congrArg SetLike.coe h) h

variable {Q : Type} [MulAction Γ Q] {T : SimpleGraph V} {r : V → Q} {κ : U → Q}
  (h : IsSideMap f T R u r κ) (hR : IsTorusTree Γ R)
  (hV : ∀ v, IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v)
include h hR hV

theorem IsSideMap.isEndFootprint_smul (hd : T.Adj d.1 d.2) {t : Footprint G}
    (ht : IsEndFootprint f R u d t) (x : G) : IsEndFootprint f R u (x • d) (x • t) := by
  obtain ⟨hv, m, hm, rfl⟩ := ht
  refine ⟨hv.smul x, m.map (MulAut.conj (f x)), ?_, Mark.footprint_map_conj f x m⟩
  have := hm.smul hR hV (f x)
  rwa [← h.smul_side x hd] at this

/-- **The footprints next to the tori are equivariant.** -/
theorem IsSideMap.nearFootprint_smul (hadj : ∀ (x : G) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
    (hd : T.Adj d.1 d.2) (x : G) : nearFootprint f R u (x • d) = x • nearFootprint f R u d := by
  have key : ∀ {d : V × V}, T.Adj d.1 d.2 → ∀ {t}, IsEndFootprint f R u (x • d) t →
      IsEndFootprint f R u d (x⁻¹ • t) := fun {d} hd {t} ht => by
    have h1 := h.isEndFootprint_smul hR hV (hadj x hd) ht x⁻¹
    rwa [inv_smul_smul] at h1
  by_cases h1 : ∃ t, IsEndFootprint f R u d t
  · obtain ⟨t, ht⟩ := h1
    rw [ht.nearFootprint_eq, (h.isEndFootprint_smul hR hV hd ht x).nearFootprint_eq]
  have h1' : ¬ ∃ t, IsEndFootprint f R u (x • d) t := fun ⟨t, ht⟩ => h1 ⟨_, key hd ht⟩
  by_cases h2 : ∃ t, IsEndFootprint f R u d.swap t ∧ t.colour = 0
  · have h2' : ∃ t, IsEndFootprint f R u (x • d).swap t ∧ t.colour = 0 := by
      obtain ⟨t, ht, h0⟩ := h2
      exact ⟨x • t, h.isEndFootprint_smul hR hV hd.symm ht x, h0⟩
    rw [nearFootprint, nearFootprint, dif_neg h1, dif_neg h1', dif_pos h2, dif_pos h2']
    exact h2'.choose_spec.1.eq (h.isEndFootprint_smul hR hV hd.symm h2.choose_spec.1 x)
  · have h2' : ¬ ∃ t, IsEndFootprint f R u (x • d).swap t ∧ t.colour = 0 := fun ⟨t, ht, h0⟩ =>
      h2 ⟨_, key hd.symm ht, h0⟩
    rw [nearFootprint, nearFootprint, dif_neg h1, dif_neg h1', dif_neg h2, dif_neg h2',
      torusFootprint_smul]

end Footprint

end UniversalPairing
