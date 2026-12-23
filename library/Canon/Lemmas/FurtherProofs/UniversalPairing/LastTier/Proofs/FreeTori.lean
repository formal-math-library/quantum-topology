/-
The marks next to a torus of a manifold over a surface are free.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.KindPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SolidGroups
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.TorusPieces

/-!
# The pieces at the tori of a manifold over a surface

A manifold over a surface is a part of its double.  Next to each torus that it is cut along there is
a solid piece or a fibre class of the double.  A solid piece and the mark beyond the torus, or two
fibre classes, are not both marks of one component of the boundary.  So they are free, and the part
knows the piece of the double that joins them.

## Main definitions

* `UniversalPairing.edgeKinds`: the kinds of pieces at tori.

## Main results

* `UniversalPairing.IsTorusSide.isFree_of_solid`, `UniversalPairing.IsTorusSide.isFree_of_fibre`:
  marks next to a torus are free.
* `UniversalPairing.exists_dart_kindPieces`, `UniversalPairing.exists_torus_kindPieces`: the pieces
  at a torus.
-/

noncomputable section

open BordismB Function MulAction Set FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

/-- The footprint of a mark that is moved together with the group. -/
theorem Footprint.comap_smul_conj {P P' : Type*} [Group P] [Group P'] (c : P') (m : Footprint P')
    (f : P →* P') : (c • m).comap ((MulAut.conj c).toMonoidHom.comp f) = m.comap f := by
  rw [smul_def, comap_comap]
  congr 1
  ext p
  simp [mul_assoc]

/-- The visible footprints of solid pieces. -/
theorem Footprint.IsVisible.exists_not_commute {P : Type*} [Group P] {m : Footprint P}
    (hm : m.IsVisible) (h : m.colour = 1) : ∃ p ∈ m.keeper, ∃ q ∈ m.keeper, ¬ Commute p q := by
  obtain ⟨c, M, K⟩ := m
  obtain rfl : c = 1 := h
  exact hm

/-- The visible footprints of fibre classes. -/
theorem Footprint.IsVisible.nonempty_or {P : Type*} [Group P] {m : Footprint P}
    (hm : m.IsVisible) (h : m.colour = 0) : m.members.Nonempty ∨ IsLarge m.keeper := by
  obtain ⟨c, M, K⟩ := m
  obtain rfl : c = 0 := h
  exact hm

section Keepers

variable {P Γ : Type} [Group P] [Group Γ]

/-- The keepers of a mark keep its footprint. -/
theorem Mark.smul_footprint_eq {f : P →* Γ} {m : Mark Γ} {y : P}
    (hy : y ∈ (m.footprint f).keeper) : y • m.footprint f = m.footprint f := by
  rw [← footprint_map_conj]
  cases m with
  | fibre c hc =>
    have h : c.map (MulAut.conj (f y)).toMonoidHom = c := hy
    simp only [Mark.map, h]
  | rigid K hK =>
    have h : K.map (MulAut.conj (f y)).toMonoidHom = K :=
      Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer hy)
    simp only [Mark.map, h]
  | torus T hT =>
    have h : T.map (MulAut.conj (f y)).toMonoidHom = T :=
      Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer hy)
    simp only [Mark.map, h]

/-- The marks of colour `1` are the solid pieces. -/
theorem Mark.exists_isRigid {m : Mark Γ} (h : m.colour = 1) : ∃ K, m.IsRigid K := by
  cases m with
  | fibre => exact absurd (show (0 : Fin 3) = 1 from h) (by decide)
  | rigid K hK => exact ⟨K, hK, rfl⟩
  | torus => exact absurd (show (2 : Fin 3) = 1 from h) (by decide)

/-- A fibre class, or a bare torus, is at a flat with its footprint. -/
theorem Mark.isAt_map {f : P →* Γ} {E : Subgroup P} (hE : IsFlat (E.map f)) {m : Mark Γ}
    (hm : (∃ y ∈ E, (m.footprint f).IsFibre y) ∨ m.footprint f = ⟨2, E, E⟩) :
    m.IsAt (E.map f) := by
  obtain ⟨y, hy, hm⟩ | hm := hm
  · obtain ⟨hc, rfl⟩ := Mark.isFibre_footprint.1 hm
    exact ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
  · cases m with
    | fibre => exact absurd (show (0 : Fin 3) = 2 from congrArg Footprint.colour hm) (by decide)
    | rigid => exact absurd (show (1 : Fin 3) = 2 from congrArg Footprint.colour hm) (by decide)
    | torus T hT =>
      have e : T.comap f = E := congrArg Footprint.keeper hm
      have hle : E.map f ≤ T := Subgroup.map_le_iff_le_comap.2 e.ge
      exact hT.toIsFlat.eq_of_commute hE fun p hp q hq => hT.commute hp (hle hq)

/-- **Solid pieces are their own normalisers.** -/
theorem IsToral.mem_of_map_conj_eq {X : ClosedOrientedManifold 3} (h : IsToral X) {x : X.carrier}
    {K : Subgroup (FundamentalGroup X.carrier x)} (hK : IsSolidPiece K)
    {y : FundamentalGroup X.carrier x} (hy : K.map (MulAut.conj y).toMonoidHom = K) : y ∈ K := by
  obtain ⟨V, _, T, hT, hV, -⟩ := h.exists_isTorusTree x
  obtain ⟨v, hv, rfl⟩ := (hT.isSolidPiece_iff hV).1 hK
  exact (hv.isUnsplit.existsUnique_le_stabilizer hT.isCommutativeTree).unique
    (hy.symm.trans (stabilizer_smul_eq_stabilizer_map_conj _ _).symm).le le_rfl

end Keepers

section Members

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {x : Bool} {w : sideMarks a x} {y p : FundamentalGroup (A x).carrier (a x)}

/-- The members of a fibre class in a part of a union are the elements with a common power. -/
theorem MarksAgree.isFibre_iff (hA : MarksAgree A) (hy : w.1.IsFibre y) :
    w.1.IsFibre p ↔ PowerClass.mk p = .mk y := by
  obtain ⟨X, a', b', i, j, h⟩ := SigmaManifold.exists_isUnion (A x) (A x)
  rw [← footprint_sideMark hA (isPart_left h), Mark.isFibre_footprint] at hy ⊢
  obtain ⟨hc, e⟩ := hy
  rw [e]
  refine ⟨fun ⟨_, e⟩ => PowerClass.map_injective (hA.injective_map (isPart_left h) _)
    (Mark.fibre.inj e).symm, fun e => ?_⟩
  have e' := congrArg (PowerClass.map (FundamentalGroup.map (unionLeft h) (a x))) e
  rw [PowerClass.map_mk, PowerClass.map_mk] at e'
  exact ⟨e' ▸ hc, by simp only [e']⟩

/-- The members of fibre classes have infinite order. -/
theorem MarksAgree.ne_one (hA : MarksAgree A) (hy : w.1.IsFibre y) : y ≠ 1 := by
  obtain ⟨X, a', b', i, j, h⟩ := SigmaManifold.exists_isUnion (A x) (A x)
  rw [← footprint_sideMark hA (isPart_left h), Mark.isFibre_footprint] at hy
  obtain ⟨hc, -⟩ := hy
  rintro rfl
  exact hc.ne_one (congrArg PowerClass.mk (map_one _))

end Members

namespace IsTorusSide

section Tree

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
  (h : IsTorusSide C g) {W : Type*}
  {ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W}
  {near torus : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
    (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W}
  [ConnectedSpace A.carrier] [Nonempty S.carrier]
  {d e : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
    (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier))}
  {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}

/-- **Two elements of a torus without common powers** fix no vertex beyond the two sides. -/
theorem eq_or_eq_of_smul_eq (hde : (h.edgeMarks ν near torus).IsOpposite d e)
    {y y' : FundamentalGroup A.carrier a} (hy : y ≠ 1) (hy' : y' ≠ 1)
    (hne : PowerClass.mk y ≠ .mk y') (hyd : y • d = d) (hyd' : y' • d = d)
    (hv : v ∈ h.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) h.vertex)
    (hyv : y • v = v) (hyv' : y' • v = v) : v = d.1 ∨ v = e.1 := by
  have hT := h.isTorusTree
  -- at most one edge at a vertex that is no Klein vertex
  have key : ∀ {u b c}, ¬ IsKleinVertex (FundamentalGroup A.carrier a) h.tree u → h.tree.Adj u b →
      h.tree.Adj u c → y • u = u → y' • u = u → y • b = b → y' • b = b → y • c = c → y' • c = c →
        b = c := fun {u b c} hu hb hc h1 h1' h2 h2' h3 h3' => by
    by_contra hbc
    rcases h.isCuspVertex_or u with h4 | ⟨t, h4⟩ | h4
    · exact hbc (h4.eq_of_smul_eq hb hc hy h1 h2 h3)
    · exact hne ((h4.mk_eq_mk hb hc hbc hy h1 h2 h3).trans
        (h4.mk_eq_mk hb hc hbc hy' h1' h2' h3').symm)
    · exact hu h4
  have hK : ∀ {u}, u ∈ h.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) h.vertex →
      ¬ IsKleinVertex (FundamentalGroup A.carrier a) h.tree u := fun hu hk => hu.elim
    (fun h1 => h1.2 hk) fun h1 => hk.not_isCuspVertex (fun x _ _ => hT.smul_adj x)
      (h.isCuspVertex h1)
  obtain ⟨hda, hea, hdm, hem, hne', hsw⟩ := hde
  obtain ⟨d, k⟩ := d
  obtain ⟨e, k'⟩ := e
  have hd : y • d = d ∧ y' • d = d := ⟨congrArg Prod.fst hyd, congrArg Prod.fst hyd'⟩
  have hk : y • k = k ∧ y' • k = k := ⟨congrArg Prod.snd hyd, congrArg Prod.snd hyd'⟩
  by_contra! hno
  dsimp only at hda hea hdm hem hne' hsw hno
  -- the way from the first side to the vertex
  obtain ⟨b, hb, hdb, hfix⟩ := hT.exists_adj (Ne.symm hno.1)
  obtain rfl : b = k := key (hK hdm) hb hda hd.1 hd.2 (hfix y hd.1 hyv) (hfix y' hd.2 hyv')
    hk.1 hk.2
  have hkv : b ≠ v := by
    rintro rfl
    rcases hsw with h1 | h1
    exacts [hno.2 (congrArg Prod.fst h1).symm, h1.2 hv]
  obtain ⟨c, hc, hdc, hfix⟩ := hT.exists_adj hkv
  have hcd : c ≠ d := by
    rintro rfl
    omega
  have hcy := hfix y hk.1 hyv
  have hcy' := hfix y' hk.2 hyv'
  have hbK : IsKleinVertex (FundamentalGroup A.carrier a) h.tree b := by
    by_contra h1
    exact hcd (key h1 hc hda.symm hk.1 hk.2 hcy hcy' hd.1 hd.2)
  obtain ⟨h1, -⟩ := hsw.resolve_left fun h1 => hK hem <| by
    rwa [show e = b from congrArg Prod.fst h1]
  obtain rfl : b = k' := h1
  obtain ⟨x, -, -, hall, -⟩ := hbK.exists_exchange (fun x _ _ => hT.smul_adj x) hda.symm
  obtain rfl : c = e := ((hall c hc).resolve_left hcd).trans
    ((hall e hea.symm).resolve_left (Ne.symm hne')).symm
  obtain ⟨f, hf, hdf, hfix⟩ := hT.exists_adj (Ne.symm hno.2)
  obtain rfl : f = b := key (hK hem) hf hea hcy hcy' (hfix y hcy hyv) (hfix y' hcy' hyv') hk.1 hk.2
  omega

/-- An element that keeps the group of a torus keeps or exchanges its sides. -/
theorem mul_self_smul_eq (hde : (h.edgeMarks ν near torus).IsOpposite d e)
    {y : FundamentalGroup A.carrier a} (hy : stabilizer (FundamentalGroup A.carrier a) (y • d) =
      stabilizer (FundamentalGroup A.carrier a) d) : (y * y) • d = d := by
  have hs := h.isSeparated (E := h.edgeMarks ν near torus) rfl rfl rfl isCompletionMap_toPermLimit
  have hd : (h.edgeMarks ν near torus).IsSide d := ⟨hde.adj_left, hde.mem_left⟩
  rw [mul_smul]
  rcases hs.eq_or_eq hde (hs.smul y hd) hy with h1 | h1
  · rw [h1, h1]
  · refine (hs.eq_or_eq hde (hs.smul y (hs.smul y hd)) ?_).resolve_right fun h2 => ?_
    · rw [stabilizer_smul_eq_stabilizer_map_conj, hy, ← stabilizer_smul_eq_stabilizer_map_conj, hy]
    · have h3 : y • d = d := smul_left_cancel y (h2.trans h1.symm)
      exact hde.ne (congrArg Prod.fst (h3.symm.trans h1))

end Tree

section Free

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier), Path (a x) (boundaryInclusion (A x)
    (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)} {x : Bool}
  {C : TwoSidedCut (A x).carrier} (h : IsTorusSide C (g x))
include h

/-- **The marks of a component of the boundary** are visible in its group, which keeps a vertex. -/
theorem exists_isVisible (k : ConnectedComponents S.carrier)
    (c : FundamentalGroup (A x).carrier (a x)) (z : seamMarks g k) :
    ∃ φ : FundamentalGroup S.carrier (Quotient.out k) →* FundamentalGroup (A x).carrier (a x),
      Injective φ ∧ (∀ p, φ p • c • h.vertex k = c • h.vertex k) ∧
        ((c • seamMark g hA hinj x k z).1.comap φ).IsVisible := by
  refine ⟨(MulAut.conj c).toMonoidHom.comp (peripheral (boundaryInclusion (A x)) (g x k)),
    (MulAut.conj c).injective.comp ((peripheral_injective_iff _ _).2 (hinj x _)), fun p => ?_, ?_⟩
  · change (c * peripheral (boundaryInclusion (A x)) (g x k) p * c⁻¹) • c • h.vertex k = _
    rw [mul_smul, inv_smul_smul, mul_smul, h.peripheral_smul_vertex]
  · exact ((Footprint.comap_smul_conj c _ _).trans (comap_seamMark g hA hinj x k z)).symm ▸ z.2.1

variable [Nonempty S.carrier] [ConnectedSpace (A x).carrier]
  {v u : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}

/-- Elements that do not commute fix one vertex only. -/
theorem eq_of_not_commute {p q : FundamentalGroup (A x).carrier (a x)} (hpq : ¬ Commute p q)
    (hp : p • v = v) (hq : q • v = v) (hp' : p • u = u) (hq' : q • u = u) : u = v := by
  have hT := h.isTorusTree
  by_contra hne
  exact hpq (Canon.TreeSplitting.commute_of_fix_two hT.isTree (fun g _ _ h => hT.smul_adj g h)
    hT.isCommutativeTree.commute (Ne.symm hne) hp hp' hq hq')

/-- **A solid piece that keeps a vertex** is visible at no other component of the boundary. -/
theorem smul_vertex_eq {w : sideMarks a x} (h1 : w.1.colour = 1) (hv : ∀ y ∈ w.1.keeper, y • v = v)
    {k : ConnectedComponents S.carrier} {c : FundamentalGroup (A x).carrier (a x)}
    {z : seamMarks g k} (hw : w = c • seamMark g hA hinj x k z) : c • h.vertex k = v := by
  obtain ⟨φ, hφ, hfix, hvis⟩ := h.exists_isVisible (hA := hA) (hinj := hinj) k c z
  rw [← hw] at hvis
  obtain ⟨p, hp, q, hq, hpq⟩ := hvis.exists_not_commute h1
  exact h.eq_of_not_commute (fun e => hpq (e.of_map hφ)) (hv _ hp) (hv _ hq) (hfix p) (hfix q)

/-- **A fibre class next to a torus** that is the mark of a component of the boundary: the torus is
at the vertex of this component, or the component contains a member of the class. -/
theorem smul_vertex_eq_or
    {d : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
      (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier))}
    (hd : h.tree.Adj d.1 d.2) {w : sideMarks a x} (h0 : w.1.colour = 0)
    (hw : (∀ y ∈ w.1.keeper, y • d.1 = d.1) ∨ ∀ y ∈ w.1.keeper, (y * y) • d = d)
    {k : ConnectedComponents S.carrier} {c : FundamentalGroup (A x).carrier (a x)}
    {z : seamMarks g k} (hwz : w = c • seamMark g hA hinj x k z) :
    c • h.vertex k = d.1 ∨ ∃ p, w.1.IsFibre p ∧ p • c • h.vertex k = c • h.vertex k := by
  obtain ⟨φ, hφ, hfix, hvis⟩ := h.exists_isVisible (hA := hA) (hinj := hinj) k c z
  rw [← hwz] at hvis
  obtain ⟨p, hp⟩ | hl := hvis.nonempty_or h0
  · exact .inr ⟨φ p, ⟨h0, hp⟩, hfix p⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := hl.exists_not_commute
    have hpq' : ¬ Commute (φ p * φ p) (φ q * φ q) := fun e => hpq
      (Commute.of_map hφ (by rwa [map_mul, map_mul]))
    refine .inl ?_
    rcases hw with hw | hw
    · exact h.eq_of_not_commute hpq' (by rw [mul_smul, hw _ hp, hw _ hp])
        (by rw [mul_smul, hw _ hq, hw _ hq]) (by rw [mul_smul, hfix, hfix])
        (by rw [mul_smul, hfix, hfix])
    · exact (hpq' (h.isFlat hd |>.commute (hw _ hp) (hw _ hq))).elim

variable {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x))
    (sideMarks a x))} {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)} {w : Bool → sideMarks a x}

/-- **A solid piece that keeps a vertex**, and a mark that is not visible there, are free. -/
theorem isFree_of_solid (h1 : (w false).1.colour = 1) (hv : ∀ y ∈ (w false).1.keeper, y • v = v)
    (hne : ∀ k (c : FundamentalGroup (A x).carrier (a x)) (z : seamMarks g k),
      c • h.vertex k = v → w true ≠ c • seamMark g hA hinj x k z) :
    (basedMarks g hA hinj hfin (s := s) (t := t) outer x).IsFree w := by
  refine fun k c => by_contra fun hno => ?_
  push Not at hno
  obtain ⟨z, hz⟩ := hno false
  obtain ⟨z', hz'⟩ := hno true
  exact hne k c z' (h.smul_vertex_eq (hA := hA) (hinj := hinj) h1 hv hz) hz'

variable {W : Type*} {ν : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → W}
  {near torus : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → W}
  {d e : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier))}

/-- **Two fibre classes next to a torus** are free, if neither is visible on the other side. -/
theorem isFree_of_fibre (hde : (h.edgeMarks ν near torus).IsOpposite d e) (hne : w false ≠ w true)
    {y : Bool → FundamentalGroup (A x).carrier (a x)} (hy : ∀ o, (w o).1.IsFibre (y o))
    (hyd : ∀ o, y o • d = d)
    (hkd : (∀ p ∈ (w false).1.keeper, p • d.1 = d.1) ∨ ∀ p ∈ (w false).1.keeper, (p * p) • d = d)
    (hke : (∀ p ∈ (w true).1.keeper, p • e.1 = e.1) ∨ ∀ p ∈ (w true).1.keeper, (p * p) • e = e)
    (hd : ∀ k (c : FundamentalGroup (A x).carrier (a x)) (z : seamMarks g k),
      c • h.vertex k = d.1 → w true ≠ c • seamMark g hA hinj x k z)
    (he : ∀ k (c : FundamentalGroup (A x).carrier (a x)) (z : seamMarks g k),
      c • h.vertex k = e.1 → w false ≠ c • seamMark g hA hinj x k z) :
    (basedMarks g hA hinj hfin (s := s) (t := t) outer x).IsFree w := by
  refine fun k (c : FundamentalGroup (A x).carrier (a x)) => by_contra fun hno => ?_
  push Not at hno
  obtain ⟨z, hz⟩ := hno false
  obtain ⟨z', hz'⟩ := hno true
  suffices key : c • h.vertex k = d.1 ∨ c • h.vertex k = e.1 from
    key.elim (fun e => hd k c z' e hz') fun e => he k c z e hz
  obtain h1 | ⟨p, hp, hpv⟩ := h.smul_vertex_eq_or (hA := hA) (hinj := hinj) hde.adj_left
    (hy false).1 hkd hz
  · exact .inl h1
  obtain h1 | ⟨q, hq, hqv⟩ := h.smul_vertex_eq_or (hA := hA) (hinj := hinj) hde.adj_right
    (hy true).1 hke hz'
  · exact .inr h1
  -- powers of the members in the torus
  obtain ⟨i, j, hi, hj, e1⟩ := PowerClass.mk_eq_mk.1 ((hA.isFibre_iff (hy false)).1 hp)
  obtain ⟨i', j', hi', hj', e2⟩ := PowerClass.mk_eq_mk.1 ((hA.isFibre_iff (hy true)).1 hq)
  have hT := h.isTorusTree
  have hpow : ∀ {x : FundamentalGroup (A x).carrier (a x)} {n : ℤ}, x ≠ 1 → n ≠ 0 → x ^ n ≠ 1 :=
    fun {x n} hx hn e => hT.mk_ne_mk_one hx (PowerClass.mk_eq_mk_one.2 ⟨n, hn, e⟩)
  refine h.eq_or_eq_of_smul_eq hde (hpow (hA.ne_one (hy false)) hj)
    (hpow (hA.ne_one (hy true)) hj') ?_ ((stabilizer _ d).zpow_mem (hyd false) j)
    ((stabilizer _ d).zpow_mem (hyd true) j') (.inr ⟨k, c, rfl⟩)
    (e1 ▸ (stabilizer _ (c • h.vertex k)).zpow_mem hpv i)
    (e2 ▸ (stabilizer _ (c • h.vertex k)).zpow_mem hqv i')
  rw [PowerClass.mk_zpow _ hj, PowerClass.mk_zpow _ hj']
  exact fun e => hne (hA.eq_of_isFibre (hy false) ((hA.isFibre_iff (hy true)).2 e))

end Free

end IsTorusSide

/-- **The kinds of pieces at tori**: darts of solid pieces, and tori between two fibre classes. -/
def edgeKinds : Set PieceKind :=
  {k | (∃ Q g hQ T₀ hT₀, k = @PieceKind.dart Q g hQ T₀ hT₀) ∨ ∃ m n, k = .torus m n}

section Pieces

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {J : Type} {s t : J → ConnectedComponents S.carrier}
  {outer : ∀ x, J → FundamentalGroup (A x).carrier (a x)}
  {U : UnionMarks marks (basedMarks g hA hinj hfin (s := s) (t := t) outer)}
  {X₀ : Bool → ClosedOrientedManifold 3}
  {a₀ b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {i₀ j₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
  {h₀ : ∀ x, (A x).IsUnionAlong (A x) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x)} {x : Bool}
  (hX : IsToral (X₀ x)) (hU : ∀ v : sideMarks a x, (U.mark (isPart_left (h₀ x)) v).footprint
    (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) = v.1)
  {E : Subgroup (FundamentalGroup (A x).carrier (a x))}
  (hE : IsFlat (E.map (FundamentalGroup.map (unionLeft (h₀ x)) (a x)))) {w : Bool → sideMarks a x}
  (hfree : (basedMarks g hA hinj hfin (s := s) (t := t) outer x).IsFree w)
include hX hU hE hfree

/-- **The dart of a solid piece** that contains a flat, with a mark at the flat. -/
theorem exists_dart_kindPieces (h1 : (w false).1.colour = 1) (hEw : ∀ y ∈ E, y • w false = w false)
    (hw : (∃ y ∈ E, (w true).1.IsFibre y) ∨ (w true).1 = ⟨2, E, E⟩) :
    ∃ l ∈ edgeKinds, ∃ p : (U.kindPieces h₀ l x).Pt,
      range (fun q => (U.kindPieces h₀ l x).val q p) =
          (E : Set (FundamentalGroup (A x).carrier (a x))) ∧
        ∀ o, (U.kindPieces h₀ l x).op o p = w o := by
  have hf := hA.injective_map (isPart_left (h₀ x)) (a x)
  obtain ⟨K, hK, e⟩ := Mark.exists_isRigid ((U.col_mark (isPart_left (h₀ x)) (w false)).trans h1)
  have hEK : E.map (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) ≤ K := by
    rintro _ ⟨y, hy, rfl⟩
    have h2 := (U.mark_smul (isPart_left (h₀ x)) y (w false)).symm.trans
      (congrArg (U.mark (isPart_left (h₀ x))) (hEw y hy))
    rw [e] at h2
    exact hX.mem_of_map_conj_eq hK (Mark.rigid.inj h2)
  obtain ⟨T₀, hT₀, p, h2, h3⟩ := U.exists_dart (h₀ x) hf (hX.isLatticeGroup hK) hE hEK ⟨hK, e⟩
    (w := w) (Mark.isAt_map hE ((hU _).symm ▸ hw)) hfree
  exact ⟨_, .inl ⟨_, _, _, T₀, hT₀, rfl⟩, p, h2, h3⟩

/-- **The torus between two fibre classes**, for a flat that is free abelian of rank two. -/
theorem exists_torus_kindPieces (e : E ≃* Multiplicative (ℤ × ℤ)) (hne : w false ≠ w true)
    (hw : ∀ o, ∃ y ∈ E, (w o).1.IsFibre y) :
    ∃ l ∈ edgeKinds, ∃ p : (U.kindPieces h₀ l x).Pt,
      range (fun q => (U.kindPieces h₀ l x).val q p) =
          (E : Set (FundamentalGroup (A x).carrier (a x))) ∧
        ∀ o, (U.kindPieces h₀ l x).op o p = w o := by
  have hf := hA.injective_map (isPart_left (h₀ x)) (a x)
  choose y hy hyw using hw
  have h1 : ∀ o, (U.mark (isPart_left (h₀ x)) (w o)).IsFibre
      (FundamentalGroup.map (unionLeft (h₀ x)) (a x) (y o)) := fun o =>
    Mark.isFibre_footprint.1 ((hU _).symm ▸ hyw o)
  have h2 : PowerClass.mk (FundamentalGroup.map (unionLeft (h₀ x)) (a x) (y false)) ≠
      .mk (FundamentalGroup.map (unionLeft (h₀ x)) (a x) (y true)) := fun h2 => by
    have h3 := PowerClass.map_injective hf (a₁ := .mk (y false)) (a₂ := .mk (y true)) h2
    exact hne (hA.eq_of_isFibre (hyw false) ((hA.isFibre_iff (hyw true)).2 h3))
  obtain ⟨m, n, p, h3, h4⟩ := U.exists_torus (h₀ x) hf e hy h1 h2
    (hX.stabilizer_inf_eq (h1 false).choose (h1 true).choose h2 hE ⟨_, ⟨_, hy false, rfl⟩, rfl⟩
      ⟨_, ⟨_, hy true, rfl⟩, rfl⟩) hfree
  exact ⟨_, .inr ⟨m, n, rfl⟩, p, h3, h4⟩

end Pieces

end UniversalPairing
