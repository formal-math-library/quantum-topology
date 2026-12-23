import Canon.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.Links.Proofs.BarNatan.ArcCode

/-!
# Planar arc diagrams, recorded in two ways

A planar arc diagram is a disc with holes, in which disjoint arcs join marked points of the boundary
circles or are closed, up to planar isotopy. The library has two types of them. A diagram
`Canon.PlanarArcDiagram` is a code, the pairing of the marked points with the number of closed arcs,
together with a class of trees of regions. A diagram `BarNatan.PlanarArcDiagram` is a class of
records, each of a wiring diagram with its regions. They are the same diagrams, with and without
directions. That the composition of diagrams is the same too is proved in
`Canon.Lemmas.Links.Proofs.BarNatan.PlanarArcComposition`.

## Main results

* `Published.Links.PlanarArcDiagram.planarEquiv`: the two types of planar arc diagrams are in
  bijection; `planarEquiv_ofRegions` and `toArcDiagram_planarEquiv` say that arcs, closed arcs and
  regions correspond.
* `Published.Links.PlanarArcDiagram.orientedEquiv`: the two types of oriented planar arc diagrams
  are in bijection; `orientedEquiv_ofRegions` says that the directions correspond too, and
  `toPlanarArcDiagram_orientedEquiv` that forgetting them does.
-/

open Function Canon

namespace Published.Links.PlanarArcDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The values `base` at the base points of the boundary circles are those of a function `region`
of the marked points: a base point lies between the last and the first marked point. -/
def IsBase {R : Type*} (region : ArcCode.Point k l → R) (base : Option (Fin d) → R) : Prop :=
  (∀ q : Fin l, (q : ℕ) + 1 = l → region (.inr q) = base none) ∧
    ∀ (i : Fin d) (p : Fin (k i)), (p : ℕ) = 0 → region (.inl ⟨i, p⟩) = base (some i)

/-- The trees of regions of a code are the regions of its wiring diagram. -/
theorem isTree_iff_isRegions (D : ArcCode k l) {R : ℕ} {region : ArcCode.Point k l → Fin R}
    {circleRegion : Fin D.numFreeCircles → Bool → Fin R} {base : Option (Fin d) → Fin R}
    (hb : IsBase region base) :
    RegionTree.IsTree D.arc (ArcCode.turn k l) D.numFreeCircles region circleRegion ↔
      (wiring D).IsRegions R (fun x => region ((pointEquiv k l).symm x)) base
        fun i => s(circleRegion i false, circleRegion i true) := by
  have h1 : (∀ x, region (ArcCode.turn k l (D.arc x)) = region x) ↔
      ∀ x, region ((pointEquiv k l).symm
        (BarNatan.ArcDiagram.rotPerm (Fin d) k l ((wiring D).pair x))) =
          region ((pointEquiv k l).symm x) := by
    rw [(pointEquiv k l).forall_congr_left]
    refine forall_congr' fun x => ?_
    rw [← (pointEquiv k l).apply_symm_apply x, wiring_pair, ← pointEquiv_turn]
    simp only [Equiv.symm_apply_apply]
  have hf := numFaces_eq (wiring_pair D)
  have hp := numPieces_eq (wiring_pair D)
  have hl : (wiring D).loops = D.numFreeCircles := rfl
  constructor
  · rintro ⟨h2, h3, h4⟩
    refine ⟨(isPlanarPairing_iff (wiring_pair D)).1 D.isPlanar, h1.1 h2,
      ⟨fun q hq => hb.1 q hq, fun i p hp => hb.2 i p hp⟩, fun f hfp hfl => h4 f (fun x => ?_)
        fun i => by simpa using hfl i, by omega⟩
    have h5 := hfp (pointEquiv k l (D.arc x))
    rw [wiring_pair, D.arc_arc] at h5
    simp only [Equiv.symm_apply_apply] at h5
    rw [h5, ← h2 (D.arc x), D.arc_arc]
  · rintro ⟨-, h2, -, h4, h5⟩
    have h2 := h1.2 h2
    refine ⟨h2, by omega, fun f hfp hfl => h4 f (fun x => ?_) fun i => by simpa using hfl i⟩
    rw [← (pointEquiv k l).apply_symm_apply x, wiring_pair]
    simp only [Equiv.symm_apply_apply]
    rw [hfp (D.arc _), h2]

/-- The region at the base point of a boundary circle of a drawing: that of the circle if it has no
marked points, and that of the corner between its last and its first marked point otherwise. -/
def baseRegion (D : ArcCode k l) (t : D.Regions) : Option (Fin d) → Fin t.numRegions
  | none => if h : l = 0 then t.emptyRegion ⟨none, h⟩ else
      t.region (.inr ⟨l - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩)
  | some i => if h : k i = 0 then t.emptyRegion ⟨some i, h⟩ else
      t.region (.inl ⟨i, ⟨0, Nat.pos_of_ne_zero h⟩⟩)

/-- The region at a base point is that of the corner on which it lies. -/
theorem isBase_baseRegion (D : ArcCode k l) (t : D.Regions) : IsBase t.region (baseRegion D t) := by
  refine ⟨fun q hq => ?_, fun i p hp => ?_⟩
  · rw [baseRegion, dif_neg q.pos.ne']
    exact congrArg (fun q => t.region (.inr q)) (Fin.ext (by simp only; omega))
  · rw [baseRegion, dif_neg p.pos.ne']
    exact congrArg (fun p => t.region (.inl ⟨i, p⟩)) (Fin.ext hp)

/-- The region at the base point of a circle without marked points. -/
theorem baseRegion_of_empty (D : ArcCode k l) (t : D.Regions) (b : ArcCode.EmptyComponent k l) :
    baseRegion D t b.1 = t.emptyRegion b := by
  obtain ⟨_ | i, h⟩ := b <;> exact dif_pos h

/-- Any function that gives the regions at the base points is `baseRegion`. -/
theorem baseRegion_eq (D : ArcCode k l) (t : D.Regions) {base : Option (Fin d) → Fin t.numRegions}
    (hb : IsBase t.region base) (he : ∀ b, t.emptyRegion b = base b.1) (c : Option (Fin d)) :
    baseRegion D t c = base c := by
  by_cases hc : c.elim l k = 0
  · exact (baseRegion_of_empty D t ⟨c, hc⟩).trans (he ⟨c, hc⟩)
  · have h := isBase_baseRegion D t
    rcases c with _ | i
    · have hl : l ≠ 0 := hc
      have hq : l - 1 + 1 = l := by omega
      exact (h.1 ⟨l - 1, by omega⟩ hq).symm.trans (hb.1 ⟨l - 1, by omega⟩ hq)
    · have hi : 0 < k i := Nat.pos_of_ne_zero hc
      exact (h.2 i ⟨0, hi⟩ rfl).symm.trans (hb.2 i ⟨0, hi⟩ rfl)

/-- The record of the drawing of a code with given regions. -/
def record (D : ArcCode k l) (t : D.Regions) : BarNatan.PlanarArcCode (Fin d) k l :=
  .mk (wiring D) t.numRegions (fun x => t.region ((pointEquiv k l).symm x)) (baseRegion D t)
    t.circleSides ((isTree_iff_isRegions D (isBase_baseRegion D t)).1 t.isTree)

/-- Regions at base points correspond under a renumbering of the regions. -/
theorem baseRegion_of_isRelabelling {D : ArcCode k l} {t t' : D.Regions} {ρ σ flip}
    (h : t.IsRelabelling t' ρ σ flip) (c : Option (Fin d)) :
    baseRegion D t' c = ρ (baseRegion D t c) := by
  rcases c with _ | i
  · by_cases hl : l = 0
    · rw [baseRegion, baseRegion, dif_pos hl, dif_pos hl, h.2.1]
    · rw [baseRegion, baseRegion, dif_neg hl, dif_neg hl, h.1]
  · by_cases hi : k i = 0
    · rw [baseRegion, baseRegion, dif_pos hi, dif_pos hi, h.2.1]
    · rw [baseRegion, baseRegion, dif_neg hi, dif_neg hi, h.1]

/-- A renumbering of a tree of regions is a renaming of its record. -/
theorem isRenaming_record {D : ArcCode k l} {t t' : D.Regions} {ρ σ flip}
    (h : t.IsRelabelling t' ρ σ flip) : (record D t).IsRenaming (record D t') σ ρ := by
  have h1 (i : Fin D.numFreeCircles) : t'.circleSides (σ i) = (t.circleSides i).map ρ := by
    rw [RegionTree.circleSides, h.2.2, h.2.2, RegionTree.circleSides, Sym2.map_mk]
    cases flip i
    · rfl
    · exact Sym2.eq_swap
  exact ⟨fun _ => rfl, fun x => h.1 _, fun c => baseRegion_of_isRelabelling h c, h1⟩

/-- A renaming of the record of a tree of regions is a renumbering of the tree. -/
theorem exists_isRelabelling {D : ArcCode k l} {t t' : D.Regions}
    {σ : Fin D.numFreeCircles ≃ Fin D.numFreeCircles} {ρ : Fin t.numRegions ≃ Fin t'.numRegions}
    (h : (record D t).IsRenaming (record D t') σ ρ) : ∃ flip, t.IsRelabelling t' ρ σ flip := by
  have h1 : ∀ i, ∃ b : Bool, ∀ s, t'.circleRegion (σ i) s = ρ (t.circleRegion i (s ^^ b)) := by
    intro i
    have h2 : s(t'.circleRegion (σ i) false, t'.circleRegion (σ i) true) =
        s(ρ (t.circleRegion i false), ρ (t.circleRegion i true)) := h.2.2.2 i
    rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨false, fun s => by cases s <;> [exact h3; exact h4]⟩
    · exact ⟨true, fun s => by cases s <;> [exact h3; exact h4]⟩
  choose flip hflip using h1
  refine ⟨flip, fun x => ?_, fun b => ?_, hflip⟩
  · have h2 : t'.region ((pointEquiv k l).symm (pointEquiv k l x)) =
        ρ (t.region ((pointEquiv k l).symm (pointEquiv k l x))) := h.2.1 (pointEquiv k l x)
    rwa [Equiv.symm_apply_apply] at h2
  · rw [← baseRegion_of_empty, ← baseRegion_of_empty]
    exact h.2.2.1 b.1

/-- Every record is, up to the numbering, the record of a drawing of a code, in which a chosen side
of every closed arc is its side `true`. -/
theorem exists_record (E : BarNatan.PlanarArcCode (Fin d) k l)
    (left : Fin E.toArcDiagram.loops → Fin E.regions) (hleft : ∀ i, left i ∈ E.sides i) :
    ∃ (D : ArcCode k l) (t : D.Regions) (σ : Fin D.numFreeCircles ≃ Fin E.toArcDiagram.loops)
      (ρ : Fin t.numRegions ≃ Fin E.regions), (record D t).IsRenaming E σ ρ ∧
        ∀ i, left (σ i) = ρ (t.circleRegion i true) := by
  obtain ⟨W, n, ⟨region, base, sides⟩, h⟩ := E
  obtain ⟨D, rfl⟩ : ∃ D, wiring D = W :=
    ⟨_, congrArg Subtype.val (arcCodeEquiv.apply_symm_apply ⟨W, h.1⟩)⟩
  choose right hright using hleft
  obtain ⟨f, g, hf, hg⟩ : ∃ f g : Fin D.numFreeCircles → Fin n,
      f = left ∧ sides = fun i => s(g i, f i) :=
    ⟨left, right, rfl, funext fun i => (hright i).trans Sym2.eq_swap⟩
  subst hf
  clear hright right
  subst hg
  have hb : IsBase (fun x => region (pointEquiv k l x)) base := h.2.2.1
  let t : D.Regions := .mk n (fun x => region (pointEquiv k l x)) (fun b => base b.1)
    (fun i b => cond b (f i) (g i))
    ((isTree_iff_isRegions D hb).2 (by simp only [Equiv.apply_symm_apply]; exact h))
  refine ⟨D, t, Equiv.refl _, Equiv.refl _, ⟨fun _ => rfl, fun x => ?_, fun a => ?_, fun i => ?_⟩,
    fun _ => rfl⟩
  · exact congrArg region ((pointEquiv k l).apply_symm_apply x).symm
  · exact (baseRegion_eq D t hb (fun _ => rfl) a).symm
  · rfl

/-- The drawing with given regions of a planar arc diagram, as a class of records. -/
def planarFun (D : Canon.PlanarArcDiagram k l) : BarNatan.PlanarArcDiagram (Fin d) k l :=
  Quotient.lift (fun t : D.toArcCode.Regions => .mk (record D.toArcCode t))
    (fun _ _ h => by
      obtain ⟨ρ, σ, _, h⟩ := h
      exact BarNatan.PlanarArcDiagram.mk_eq_mk_iff.2 ⟨σ, ρ, isRenaming_record h⟩) D.2

/-- Codes with the same wiring diagram are equal. -/
theorem wiring_injective : Injective (wiring (k := k) (l := l)) := fun _ _ h =>
  arcCodeEquiv.injective (Subtype.ext h)

theorem planarFun_bijective : Bijective (planarFun (k := k) (l := l)) := by
  constructor
  · rintro ⟨D, t⟩ ⟨D', t'⟩ h
    induction t using Quotient.inductionOn with | _ t => ?_
    induction t' using Quotient.inductionOn with | _ t' => ?_
    have h1 : (record D t).Iso (record D' t') := BarNatan.PlanarArcDiagram.mk_eq_mk_iff.1 h
    obtain rfl : D = D' := wiring_injective h1.toArcDiagram_eq
    obtain ⟨σ, ρ, h2⟩ := h1
    obtain ⟨flip, h3⟩ := exists_isRelabelling h2
    exact congrArg (Sigma.mk D) (Quotient.sound ⟨ρ, σ, flip, h3⟩)
  · intro E
    obtain ⟨E, rfl⟩ := E.exists_mk
    obtain ⟨D, t, σ, ρ, h, -⟩ := exists_record E (fun i => (E.sides i).out.1) fun i =>
      Sym2.out_fst_mem _
    exact ⟨.ofRegions D t, BarNatan.PlanarArcDiagram.mk_eq_mk_iff.2 ⟨σ, ρ, h⟩⟩

/-- **The two types of planar arc diagrams are in bijection.** A diagram `Canon.PlanarArcDiagram`
with `d` numbered holes, `k i` marked points on hole `i` and `l` on the rim corresponds to the
diagram `BarNatan.PlanarArcDiagram` with the same arcs, the same closed arcs and the same
regions. -/
noncomputable def planarEquiv :
    Canon.PlanarArcDiagram k l ≃ BarNatan.PlanarArcDiagram (Fin d) k l :=
  Equiv.ofBijective planarFun planarFun_bijective

/-- The diagram drawn with given regions corresponds to the class of the record of these
regions. -/
theorem planarEquiv_ofRegions (D : ArcCode k l) (t : D.Regions) :
    planarEquiv (.ofRegions D t) = .mk (record D t) :=
  rfl

/-- Corresponding planar arc diagrams have the same arcs and the same number of closed arcs. -/
theorem toArcDiagram_planarEquiv (D : Canon.PlanarArcDiagram k l) :
    (planarEquiv D).toArcDiagram = wiring D.toArcCode := by
  obtain ⟨D, t⟩ := D
  induction t using Quotient.inductionOn with | _ t => ?_
  rfl

section Oriented

variable {ss : Fin d → List Bool} {s : List Bool}

/-- The arcs of a code run as strings of in and out symbols say exactly when those of its wiring
diagram do. -/
theorem isDirected_iff (D : ArcCode (fun i => (ss i).length) s.length) :
    D.IsDirected (fun i => (ss i).get) s.get ↔ (wiring D).IsOrientedBy ss s := by
  have h1 (x : ArcCode.Point (fun i => (ss i).length) s.length) :
      BarNatan.ArcDiagram.isStart ss s (pointEquiv _ _ x) =
        Sum.elim (fun y => !(ss y.1).get y.2) s.get x := by
    rcases x with x | x <;> rfl
  rw [BarNatan.ArcDiagram.IsOrientedBy, ← (pointEquiv _ _).forall_congr_right]
  refine forall_congr' fun x => ?_
  rw [wiring_pair, h1, h1]

/-- The record of the oriented drawing of a code with given regions: on the left of a closed arc is
its side `true`. -/
def orientedRecord (D : ArcCode (fun i => (ss i).length) s.length)
    (hD : D.IsDirected (fun i => (ss i).get) s.get) (t : D.Regions) :
    BarNatan.OrientedPlanarArcCode (Fin d) ss s :=
  .mk (record D t) (fun i => t.circleRegion i true) (fun _ => Sym2.mem_mk_right _ _)
    ((isDirected_iff D).1 hD)

/-- The oriented drawing with given regions, as a class of records. -/
def orientedFun (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get) :
    BarNatan.OrientedPlanarArcDiagram (Fin d) ss s :=
  Quotient.lift (fun t : D.toArcCode.Regions => .mk (orientedRecord D.toArcCode D.isDirected t))
    (fun _ _ h => by
      obtain ⟨ρ, σ, h⟩ := h
      exact BarNatan.OrientedPlanarArcDiagram.mk_eq_mk_iff.2
        ⟨σ, ρ, isRenaming_record h, fun i => h.2.2 i true⟩) D.2

theorem orientedFun_bijective : Bijective (orientedFun (ss := ss) (s := s)) := by
  constructor
  · rintro ⟨⟨D, hD⟩, t⟩ ⟨⟨D', hD'⟩, t'⟩ h
    induction t using Quotient.inductionOn with | _ t => ?_
    induction t' using Quotient.inductionOn with | _ t' => ?_
    have h1 : (orientedRecord D hD t).Iso (orientedRecord D' hD' t') :=
      BarNatan.OrientedPlanarArcDiagram.mk_eq_mk_iff.1 h
    obtain rfl : D = D' := wiring_injective h1.toPlanarArcCode_iso.toArcDiagram_eq
    obtain ⟨σ, ρ, h2, h3⟩ := h1
    obtain ⟨flip, h4⟩ := exists_isRelabelling h2
    refine congrArg (Sigma.mk _) (Quotient.sound ⟨ρ, σ, h4.1, h4.2.1, fun i b => ?_⟩)
    have h5 : t'.circleRegion (σ i) true = ρ (t.circleRegion i true) := h3 i
    have h6 := h4.2.2 i
    cases hf : flip i
    · rw [hf] at h6
      exact h6 b
    · rw [hf] at h6
      cases b
      · exact (h6 false).trans (h5.symm.trans (h6 true))
      · exact h5
  · intro E
    obtain ⟨E, rfl⟩ := E.exists_mk
    obtain ⟨D, t, σ, ρ, h, h1⟩ := exists_record E.toPlanarArcCode E.left E.left_mem
    have h2 : wiring D = E.toPlanarArcCode.toArcDiagram :=
      BarNatan.PlanarArcCode.Iso.toArcDiagram_eq (D := record D t) ⟨σ, ρ, h⟩
    have hD : D.IsDirected (fun i => (ss i).get) s.get :=
      (isDirected_iff D).2 (h2 ▸ E.oriented)
    have h3 : (orientedRecord D hD t).Iso E := ⟨σ, ρ, h, h1⟩
    exact ⟨.ofRegions D hD t, BarNatan.OrientedPlanarArcDiagram.mk_eq_mk_iff.2 h3⟩

/-- **The two types of oriented planar arc diagrams are in bijection.** A diagram
`Canon.OrientedPlanarArcDiagram` whose strings of in and out symbols are the lists `ss i` at the
holes and `s` at the rim corresponds to the diagram `BarNatan.OrientedPlanarArcDiagram` with the
same arcs, closed arcs and regions and with the same directions. -/
noncomputable def orientedEquiv : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get ≃
    BarNatan.OrientedPlanarArcDiagram (Fin d) ss s :=
  Equiv.ofBijective orientedFun orientedFun_bijective

/-- The oriented diagram drawn with given regions corresponds to the class of the record of these
regions, in which the side `true` of a closed arc is on its left. -/
theorem orientedEquiv_ofRegions (D : ArcCode (fun i => (ss i).length) s.length)
    (hD : D.IsDirected (fun i => (ss i).get) s.get) (t : D.Regions) :
    orientedEquiv (.ofRegions D hD t) = .mk (orientedRecord D hD t) :=
  rfl

/-- Forgetting the directions of the arcs is the same for the two types. -/
theorem toPlanarArcDiagram_orientedEquiv
    (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get) :
    (orientedEquiv D).toPlanarArcDiagram = planarEquiv D.toPlanarArcDiagram := by
  obtain ⟨D, t⟩ := D
  induction t using Quotient.inductionOn with | _ t => ?_
  rfl

end Oriented

end Published.Links.PlanarArcDiagram
