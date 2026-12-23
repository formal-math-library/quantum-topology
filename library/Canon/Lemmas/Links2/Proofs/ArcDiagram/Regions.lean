import Canon.Lemmas.BarNatan.RegionSubstClass
import Canon.Lemmas.BarNatan.RegionSubstExists
import Canon.Lemmas.Links2.Proofs.ArcDiagram.Gluing
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Composite

/-!
# Planar arc diagrams and their regions

In the proofs a planar arc diagram is a code with a tree of regions, up to renumbering. Officially
it is the class of a wiring diagram with its regions.

## Main definitions and results

* `planarArcDiagram`: the two notions of a planar arc diagram agree.
* `isComposite_iff`: so do the two notions of placing diagrams into the holes of a diagram.
-/

namespace Published2.Links.ArcDiagram

open BarNatan Canon Canon.ArcCode Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The regions of a code form a tree exactly when they are regions of its wiring diagram, if the
regions at the base points are those at the marked points next to them. -/
theorem isTree_iff (D : Canon.ArcCode k l) {R : ℕ} {region : Point k l → Fin R}
    {base : Option (Fin d) → Fin R} {z : Fin D.numFreeCircles → Bool → Fin R}
    (hb : (∀ q : Fin l, (q : ℕ) + 1 = l → region (inr q) = base none) ∧
      ∀ (i : Fin d) (p : Fin (k i)), (p : ℕ) = 0 → region (inl ⟨i, p⟩) = base (some i)) :
    RegionTree.IsTree D.arc (turn k l) D.numFreeCircles region z ↔
      (wiring D).IsRegions R (fun x => region ((pointEquiv k l).symm x)) base
        fun i => s(z i false, z i true) := by
  have hturn : (∀ x, region (turn k l (D.arc x)) = region x) ↔
      ∀ x, region ((pointEquiv k l).symm (ArcDiagram.rotPerm (Fin d) k l ((wiring D).pair x))) =
        region ((pointEquiv k l).symm x) := by
    refine (pointEquiv k l).forall_congr fun x => ?_
    rw [← pointEquiv_arc, ← pointEquiv_turn, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hcount : RegionTree.numFaces D.arc (turn k l) + 2 * D.numFreeCircles + 1 =
      RegionTree.numPieces D.arc (turn k l) + D.numFreeCircles + R ↔
      (wiring D).numFaces + (wiring D).loops + 1 = (wiring D).numPieces + R := by
    rw [RegionTree.numFaces, RegionTree.numPieces,
      numClassesUnder_faces (wiring D) (pointEquiv_arc D),
      numClassesUnder_pieces (wiring D) (pointEquiv_arc D)]
    show _ ↔ _ + D.numFreeCircles + 1 = _
    omega
  have hconn (h : ∀ x, region (turn k l (D.arc x)) = region x) (F : Fin R → Bool) :
      (∀ x, F (region x) = F (region (turn k l x))) ↔
        ∀ x, F (region ((pointEquiv k l).symm ((wiring D).pair x))) =
          F (region ((pointEquiv k l).symm x)) := by
    refine (pointEquiv k l).forall_congr fun x => ?_
    have hx := h (D.arc x)
    rw [D.arc_arc] at hx
    rw [← pointEquiv_arc, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hx, eq_comm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨isDrawable_wiring D, hturn.1 h1, hb, fun F hF => h3 F ((hconn h1 F).2 hF),
      hcount.1 h2⟩
  · rintro ⟨-, h1, -, h3, h2⟩
    exact ⟨hturn.2 h1, hcount.2 h2, fun F hF => h3 F ((hconn (hturn.2 h1) F).1 hF)⟩

/-- The marked point next to the base point of a boundary circle, on the piece of circle through the
base point: the last one of the rim and the first one of a hole. -/
def lastPoint : (b : Option (Fin d)) → b.elim l k ≠ 0 → Point k l
  | none, h => inr ⟨l - 1, Nat.sub_one_lt h⟩
  | some i, h => inl ⟨i, ⟨0, Nat.pos_of_ne_zero h⟩⟩

/-- The region at the base point of a boundary circle. -/
def baseRegion {D : Canon.ArcCode k l} (t : D.Regions) (b : Option (Fin d)) : Fin t.numRegions :=
  if h : b.elim l k = 0 then t.emptyRegion ⟨b, h⟩ else t.region (lastPoint b h)

/-- The base points of the circles with marked points lie next to the last point of the rim and to
the first points of the holes. -/
theorem region_eq_baseRegion {D : Canon.ArcCode k l} (t : D.Regions) :
    (∀ q : Fin l, (q : ℕ) + 1 = l → t.region (inr q) = baseRegion t none) ∧
      ∀ (i : Fin d) (p : Fin (k i)), (p : ℕ) = 0 →
        t.region (inl ⟨i, p⟩) = baseRegion t (some i) := by
  refine ⟨fun q hq => ?_, fun i p hp => ?_⟩
  · rw [baseRegion, dif_neg (show ¬ none.elim l k = 0 from q.pos.ne')]
    exact congrArg (fun q => t.region (inr q)) (Fin.ext (show (q : ℕ) = l - 1 by omega))
  · rw [baseRegion, dif_neg (show ¬ (some i).elim l k = 0 from p.pos.ne')]
    exact congrArg (fun p => t.region (inl ⟨i, p⟩)) (Fin.ext hp)

/-- The official record of a code with a tree of regions. -/
def record (D : Canon.ArcCode k l) (t : D.Regions) : PlanarArcCode (Fin d) k l :=
  PlanarArcCode.mk (wiring D) t.numRegions (fun x => t.region ((pointEquiv k l).symm x))
    (baseRegion t) t.circleSides ((isTree_iff D (region_eq_baseRegion t)).1 t.isTree)

/-- Two ordered pairs have the same entries exactly when they agree up to an exchange. -/
theorem mk_eq_mk_iff_exists_xor {X : Type*} {f g : Bool → X} :
    s(g false, g true) = s(f false, f true) ↔ ∃ c, ∀ b, g b = f (b ^^ c) := by
  simp only [Sym2.eq_iff, Bool.exists_bool, Bool.forall_bool, Bool.xor_false, Bool.xor_true,
    Bool.not_false, Bool.not_true]

/-- The region at the base point of a circle without marked points. -/
theorem baseRegion_of_eq_zero {D : Canon.ArcCode k l} (t : D.Regions) (b : EmptyComponent k l) :
    baseRegion t b.1 = t.emptyRegion b :=
  dif_pos b.2

/-- Renumbering the closed arcs and the regions of a record is relabelling the tree of regions. -/
theorem isRenaming_record_iff {D : Canon.ArcCode k l} {t t' : D.Regions}
    (σ : Fin D.numFreeCircles ≃ Fin D.numFreeCircles) (ρ : Fin t.numRegions ≃ Fin t'.numRegions) :
    (record D t).IsRenaming (record D t') σ ρ ↔ ∃ flip, t.IsRelabelling t' ρ σ flip := by
  have key (i) := mk_eq_mk_iff_exists_xor (g := t'.circleRegion (σ i))
    (f := fun b => ρ (t.circleRegion i b))
  constructor
  · rintro ⟨-, hr, hb, hs⟩
    choose flip hf using fun i => (key i).1 (hs i)
    refine ⟨flip, fun x => ?_, fun b => ?_, hf⟩
    · have h := hr (pointEquiv k l x)
      exact (congrArg t'.region ((pointEquiv k l).symm_apply_apply x)).symm.trans
        (h.trans (congrArg (fun x => ρ (t.region x)) ((pointEquiv k l).symm_apply_apply x)))
    · rw [← baseRegion_of_eq_zero, ← baseRegion_of_eq_zero]
      exact hb b.1
  · rintro ⟨flip, hr, he, hz⟩
    refine ⟨fun _ => rfl, fun x => hr _, fun b => ?_, fun i => (key i).2 ⟨flip i, hz i⟩⟩
    show baseRegion t' b = ρ (baseRegion t b)
    unfold baseRegion
    split_ifs
    exacts [he _, hr _]

/-- Two trees of regions of a code differ by a relabelling exactly when their records do. -/
theorem iso_record_iff {D : Canon.ArcCode k l} {t t' : D.Regions} :
    (record D t).Iso (record D t') ↔ ∃ ρ σ flip, t.IsRelabelling t' ρ σ flip :=
  ⟨fun ⟨σ, ρ, h⟩ => ⟨ρ, σ, (isRenaming_record_iff σ ρ).1 h⟩,
    fun ⟨ρ, σ, h⟩ => ⟨σ, ρ, (isRenaming_record_iff σ ρ).2 h⟩⟩

/-- Every official record is, up to the numbering of the closed arcs and of the regions, the record
of a code with a tree of regions, in which given regions are at the second sides of the closed
arcs. -/
theorem exists_isRenaming_record (P : PlanarArcCode (Fin d) k l)
    {left : Fin P.toArcDiagram.loops → Fin P.regions} (hl : ∀ i, left i ∈ P.sides i) :
    ∃ (D : Canon.ArcCode k l) (t : D.Regions) (σ : Fin D.numFreeCircles ≃ _)
      (ρ : Fin t.numRegions ≃ _), (record D t).IsRenaming P σ ρ ∧
        ∀ i, left (σ i) = ρ (t.circleRegion i true) := by
  obtain ⟨A, n, ⟨⟨region, base, sides⟩, h⟩⟩ := P
  obtain ⟨D, hD⟩ := (wiringEquiv k l).surjective ⟨A, h.1⟩
  obtain rfl : wiring D = A := congrArg Subtype.val hD
  choose right hr using hl
  let z : Fin D.numFreeCircles → Bool → Fin n := fun i b => bif b then left i else right i
  have hz : (fun i => s(z i false, z i true)) = sides :=
    funext fun i => Sym2.eq_swap.trans (hr i).symm
  refine ⟨D, RegionTree.mk n (fun x => region (pointEquiv k l x)) (fun b => base b.1) z
    ((isTree_iff D (base := base) h.2.2.1).2 ?_), Equiv.refl _, Equiv.refl _, ⟨fun _ => rfl,
      fun x => congrArg region ((pointEquiv k l).apply_symm_apply x).symm, fun b => ?_,
      fun i => (congrFun hz i).symm⟩, fun _ => rfl⟩
  · exact (congrArg₂ (fun r z => (wiring D).IsRegions n r base z)
      (funext fun x => congrArg region ((pointEquiv k l).apply_symm_apply x)) hz).mpr h
  · show base b = dite _ _ _
    split_ifs with hb
    · rfl
    · rcases b with _ | i
      exacts [(h.2.2.1.1 _ (Nat.sub_one_add_one hb)).symm, (h.2.2.1.2 i _ rfl).symm]

/-- **Planar arc diagrams agree**: the official planar arc diagram of a planar arc diagram. -/
def planarArcDiagram (D : Canon.PlanarArcDiagram k l) : BarNatan.PlanarArcDiagram (Fin d) k l :=
  Quotient.lift (fun t => PlanarArcDiagram.mk (record D.1 t))
    (fun _ _ h => PlanarArcDiagram.mk_eq_mk_iff.2 (iso_record_iff.2 h)) D.2

/-- A drawing of a planar arc diagram gives a record of the official one. -/
theorem mk_record {D : Canon.PlanarArcDiagram k l} {t : D.toArcCode.Regions}
    (h : D.IsDrawnWith t) : PlanarArcDiagram.mk (record D.1 t) = planarArcDiagram D := by
  rw [planarArcDiagram, ← show Quotient.mk _ t = D.2 from h]
  rfl

/-- **Planar arc diagrams agree**: every official planar arc diagram comes from exactly one planar
arc diagram of the proofs. -/
theorem planarArcDiagram_bijective : Bijective (planarArcDiagram (k := k) (l := l)) := by
  constructor
  · rintro ⟨D, q⟩ ⟨D', q'⟩ h
    obtain ⟨t, rfl⟩ := Quotient.exists_rep q
    obtain ⟨t', rfl⟩ := Quotient.exists_rep q'
    have h := PlanarArcDiagram.mk_eq_mk_iff.1 h
    obtain rfl := wiring_injective h.toArcDiagram_eq
    exact congrArg (Sigma.mk D) (Quotient.sound (iso_record_iff.1 h))
  · intro P
    obtain ⟨P, rfl⟩ := P.exists_mk
    obtain ⟨D, t, σ, ρ, h, -⟩ := exists_isRenaming_record P fun i => (P.sides i).out_fst_mem
    exact ⟨.ofRegions D t, PlanarArcDiagram.mk_eq_mk_iff.2 ⟨σ, ρ, h⟩⟩

/-! ### Placing diagrams into the holes -/

/-- A marked point of a hole lies on a closed curve exactly when its class is a loop. -/
theorem onSubstLoop_iff {A : Fin d → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {κ : Fin d → Type} {ls : ∀ i, κ i → ℕ} {α : ∀ i, A i ≃ Σ j, Fin (ls i j)}
    (D : Canon.ArcCode k l) {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))}
    {E : ∀ i, ArcDiagram (κ i) (ls i) (k i)}
    (hE : ∀ i x, pieceEquiv α i (e i x) = (E i).pair (pieceEquiv α i x))
    (he : ∀ i x, e i (e i x) = x) (i : Fin d) (p : Fin (k i)) :
    PlanarArcCode.OnSubstLoop (wiring D) E i p ↔ D.glueClass e (inr (inl ⟨i, p⟩)) ∈ D.loops e := by
  constructor
  · intro h
    refine (D.exists_glueSetoid_or_mem_loops he _).resolve_left fun ⟨a, ha⟩ => ?_
    refine h _ ((glueSetoid_iff D hE).1 ha) ?_
    rw [glueEquiv_remainingIncl, ArcDiagram.substSeam_substIncl]
  · intro h x hx hs
    obtain ⟨x, rfl⟩ := (glueEquiv k l α).surjective x
    rw [← glueEquiv_glueSwap, (glueEquiv k l α).apply_eq_iff_eq, glueSwap_eq_self_iff] at hs
    obtain ⟨a, rfl⟩ := hs
    exact (Finset.mem_filter.1 h).2 a ((D.mem_glueClass_iff he).2 ((glueSetoid_iff D hE).2 hx))

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {D : Canon.ArcCode k l}
  {E : ∀ i, Canon.ArcCode (k' i) (k i)}

/-- Glued trees of regions have glued records. -/
theorem isSubst_record {t : (D.comp E).Regions} {u : D.Regions} {v : ∀ i, (E i).Regions}
    {π : Fin u.numRegions → Fin t.numRegions} {π' : ∀ i, Fin (v i).numRegions → Fin t.numRegions}
    (h : IsGluing t u v π π')
    (e : Fin D.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
      {S // S ∈ D.loops fun i => (E i).arc} ≃ Fin (D.comp E).numFreeCircles)
    (hz : ∀ x, t.circleSides (e x) = compSides u v π π' x) :
    (record D u).IsSubst (fun i => record (E i) (v i)) finSigmaFinEquiv (record (D.comp E) t) := by
  have he : ∀ i x, (E i).arc ((E i).arc x) = x := fun i => (E i).arc_arc
  have hhole : ∀ c (p : Fin (compHoles k' c)), t.region (inl ⟨c, p⟩) =
      π' _ ((v _).region (inl ⟨(finSigmaFinEquiv.symm c).2, p⟩)) := fun c p =>
    (congrArg t.region ((compPointEquiv k' l).apply_symm_apply (inl ⟨c, p⟩))).symm.trans
      (h.2.2.1 (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2 p)
  have hside : ∀ i, (record (D.comp E) t).sides (e (inl i)) = ((record D u).sides i).map π :=
    fun i => (hz (inl i)).trans rfl
  have hside' : ∀ i c, (record (D.comp E) t).sides (e (inr (inl ⟨i, c⟩))) =
      ((record (E i) (v i)).sides c).map (π' i) := fun i c => (hz (inr (inl ⟨i, c⟩))).trans rfl
  have hloop : ∀ (S : {S // S ∈ D.loops fun i => (E i).arc}) i p, inr (inl ⟨i, p⟩) ∈ S.1 →
      (record (D.comp E) t).sides (e (inr (inr S))) = s(π ((record D u).region (inr ⟨i, p⟩)),
        π ((record D u).region ((record D u).toArcDiagram.pair (inr ⟨i, p⟩)))) := fun S i p hp =>
    ((hz _).trans (compSides_loop u v ⟨h.1, h.2.1⟩ S hp)).trans
      (congrArg (fun r => s(π (u.region (inl ⟨i, p⟩)), π r))
        ((record D u).region_rotPerm (inr ⟨i, p⟩)))
  refine ⟨wiring_comp D E, Sum.elim π fun y => π' y.1 y.2, fun r => ?_, fun i p => (h.1 i p).symm,
    fun i => ?_, fun f hs hb a b hab => ?_, fun q => h.2.2.2.1 q, hhole, ?_, fun c => ?_,
    fun s => ⟨?_, ?_⟩⟩
  · by_contra hr
    have hr : ∀ a, Sum.elim π (fun y : Σ i, Fin (v i).numRegions => π' y.1 y.2) a ≠ r :=
      fun a ha => hr ⟨a, ha⟩
    obtain ⟨f, -, hf⟩ := h.existsUnique_factor u v e hz (η := fun _ => True)
      (η' := fun _ _ => True) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have h1 := hf (fun _ => True) ⟨fun _ => rfl, fun _ _ => rfl⟩
    have h2 := hf (fun x => x ≠ r)
      ⟨fun a => eq_true (hr (inl a)), fun i a => eq_true (hr (inr ⟨i, a⟩))⟩
    exact cast (congrFun (h1.trans h2.symm) r) trivial rfl
  · show π (baseRegion u (some i)) = π' i (baseRegion (v i) none)
    by_cases hi : k i = 0
    · rw [baseRegion_of_eq_zero u ⟨some i, hi⟩, baseRegion_of_eq_zero (v i) ⟨none, hi⟩]
      exact (h.2.1 i hi).symm
    · have hp := h.1 i ⟨0, Nat.pos_of_ne_zero hi⟩
      rw [(region_eq_baseRegion u).2 i _ rfl,
        (region_eq_baseRegion (v i)).1 _ (val_finRotate_symm_add_one _ rfl)] at hp
      exact hp.symm
  · obtain ⟨g, ⟨hg, hg'⟩, -⟩ := h.existsUnique_factor u v e hz (η := fun a => f (inl a))
      (η' := fun i a => f (inr ⟨i, a⟩)) ⟨fun i j => (hs i j).symm, fun i hi => by
        have h1 := congrArg (fun a => f (inl a)) (baseRegion_of_eq_zero u ⟨some i, hi⟩)
        have h2 := congrArg (fun a => f (inr ⟨i, a⟩)) (baseRegion_of_eq_zero (v i) ⟨none, hi⟩)
        exact h2.symm.trans ((hb i).symm.trans h1)⟩
    have key : ∀ a, g (Sum.elim π (fun y : Σ i, Fin (v i).numRegions => π' y.1 y.2) a) = f a := by
      rintro (a | ⟨i, a⟩)
      exacts [hg a, hg' i a]
    exact (key a).symm.trans ((congrArg g hab).trans (key b))
  · show baseRegion t none = π (baseRegion u none)
    by_cases hl : l = 0
    · rw [baseRegion_of_eq_zero t ⟨none, hl⟩, baseRegion_of_eq_zero u ⟨none, hl⟩]
      exact h.2.2.2.2.2 hl
    · have hq := h.2.2.2.1 ⟨l - 1, Nat.sub_one_lt hl⟩
      rwa [(region_eq_baseRegion t).1 _ (Nat.sub_one_add_one hl),
        (region_eq_baseRegion u).1 _ (Nat.sub_one_add_one hl)] at hq
  · show baseRegion t (some c) = π' _ (baseRegion (v _) (some (finSigmaFinEquiv.symm c).2))
    by_cases hc : compHoles k' c = 0
    · rw [baseRegion_of_eq_zero t ⟨some c, hc⟩,
        baseRegion_of_eq_zero (v _) ⟨some (finSigmaFinEquiv.symm c).2, hc⟩]
      exact h.2.2.2.2.1 c hc
    · have hp := hhole c ⟨0, Nat.pos_of_ne_zero hc⟩
      rwa [(region_eq_baseRegion t).2 c _ rfl, (region_eq_baseRegion (v _)).2 _ _ rfl] at hp
  · rintro ⟨x, rfl⟩
    obtain ⟨i | ⟨i, c⟩ | S, rfl⟩ := e.surjective x
    · exact .inl ⟨i, (hside i).symm⟩
    · exact .inr (.inl ⟨i, c, (hside' i c).symm⟩)
    · obtain ⟨i, p, hp⟩ := D.exists_mem_gluedLoop E S.2
      refine .inr (.inr ⟨i, p, (onSubstLoop_iff D (pieceEquiv_arc E) he i p).2 ?_,
        (hloop S i p hp).symm⟩)
      convert S.2 using 1
      exact Finset.ext fun y => (D.mem_glueClass_iff he).trans (D.mem_loop_iff he S.2 hp).symm
  · rintro (⟨i, rfl⟩ | ⟨i, c, rfl⟩ | ⟨i, p, hp, rfl⟩)
    · exact ⟨e (inl i), hside i⟩
    · exact ⟨e (inr (inl ⟨i, c⟩)), hside' i c⟩
    · exact ⟨_, hloop ⟨_, (onSubstLoop_iff D (pieceEquiv_arc E) he i p).1 hp⟩ i p
        ((D.mem_glueClass_iff he).2 (.refl _))⟩

/-- **Composites of planar arc diagrams agree**: a planar arc diagram is what placing planar arc
diagrams into the holes of another gives exactly when this holds for the official diagrams. -/
theorem isComposite_iff {C : Canon.PlanarArcDiagram (compHoles k') l}
    {D : Canon.PlanarArcDiagram k l} {E : ∀ i, Canon.PlanarArcDiagram (k' i) (k i)} :
    C.IsComposite D E ↔ (planarArcDiagram D).IsSubst (fun i => planarArcDiagram (E i))
      finSigmaFinEquiv (planarArcDiagram C) := by
  have key {C : Canon.PlanarArcDiagram (compHoles k') l} (h : C.IsComposite D E) :
      (planarArcDiagram D).IsSubst (fun i => planarArcDiagram (E i)) finSigmaFinEquiv
        (planarArcDiagram C) := by
    obtain ⟨C, q⟩ := C
    obtain ⟨rfl, t, u, v, ht, hu, hv, π, π', e, hg, hz⟩ := h
    refine ⟨record D.1 u, fun i => record (E i).1 (v i), record _ t, mk_record hu,
      fun i => mk_record (hv i), mk_record ht, isSubst_record hg e ?_⟩
    rintro (i | ⟨i, c⟩ | S)
    · exact (hz.1 i).trans rfl
    · exact (hz.2.1 i c).trans rfl
    · obtain ⟨i, j, hj⟩ := D.toArcCode.exists_mem_gluedLoop _ S.2
      exact (hz.2.2 S i j hj).trans (compSides_loop u v ⟨hg.1, hg.2.1⟩ S hj).symm
  refine ⟨key, fun h => ?_⟩
  obtain ⟨C', hC'⟩ := PlanarArcDiagram.exists_isComposite D E
  exact planarArcDiagram_bijective.1 (h.unique (key hC')) ▸ hC'

end Published2.Links.ArcDiagram
