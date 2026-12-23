import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Group
import Canon.Published3.Knot.WirtingerLabelling

/-!
# The Wirtinger presentation of a diagram and of its code

The official presentation of the group of an oriented link diagram `(P, o)` has a generator for each
arc and a relator for each crossing. The presentation of the proofs is written for the code
`P.toLinkDiagram o`. It has a generator for each end of an edge and for each free circle, relators
that identify the generators of one arc, and a relator for each crossing. The two groups are
isomorphic, and the generator of an end of an edge corresponds to the inverse of the meridian of its
arc, because the two presentations compose loops in opposite orders. The codes `P.toLinkDiagram o`
are all the planar codes (`Published3.Links.exists_toLinkDiagram_eq`).

## Main definitions

* `Published3.Links.Wirtinger.indexArc`: the arc to which a generator of the code belongs.
* `Published3.Links.Wirtinger.labellingEquiv`: the labellings of the arcs and those of the code.
* `Published3.Links.Wirtinger.groupEquiv`: the isomorphism of the two groups.

## Main results

* `Published3.Links.Wirtinger.indexArc_surjective`,
  `Published3.Links.Wirtinger.indexArc_inl_eq_iff`: the arcs are the classes of generators.
* `Published3.Links.Wirtinger.groupEquiv_arcGen`, `Published3.Links.Wirtinger.groupEquiv_circleGen`:
  the generators.
* `Published3.Links.Wirtinger.normalClosure_wirtingerRels`: the relators.
* `Published3.Links.Wirtinger.hom_eq`, `Published3.Links.Wirtinger.wirtingerHomEquiv_comp`: the
  homomorphisms given by labellings.
-/

noncomputable section

namespace Published3.Links.Wirtinger

open Diagram Published3.Wirtinger

variable {P : PD} (o : P.Orientation) {G : Type*} [Group G]

/-! ### Arcs -/

/-- The ends of an edge lie on one arc. -/
theorem arcOf_edge (d : P.Dart) : arcOf (P.edge d) = arcOf d :=
  congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl))))

/-- The two ends of an upper strand at a crossing lie on one arc. -/
theorem arcOf_opp {d : P.Dart} (h : P.isOver d = true) : arcOf (P.opp d) = arcOf d :=
  congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (Or.inr ⟨h, rfl⟩))))

/-- The arc to which a generator of the code belongs: the arc through an end of an edge, or the arc
that is a free circle. -/
def indexArc : (P.toLinkDiagram o).WirtingerIndex → Arc P :=
  Sum.elim (fun x => arcOf (P.slotDart o x)) loopArc

/-- Every arc has a generator. -/
theorem indexArc_surjective : Function.Surjective (indexArc o) := by
  rintro (q | k)
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    exact ⟨.inl ((P.slotDart o).symm d), congrArg arcOf ((P.slotDart o).apply_symm_apply d)⟩
  · exact ⟨.inr k, rfl⟩

/-- The generators of the ends of an edge belong to one arc. -/
theorem indexArc_edge (x : Fin P.numCrossings × Fin 4) :
    indexArc o (.inl ((P.toLinkDiagram o).edge x)) = indexArc o (.inl x) :=
  (congrArg arcOf (P.slotDart_toLinkDiagram_edge o x)).trans (arcOf_edge _)

/-- The generators of the two ends of an upper strand at a crossing belong to one arc. -/
theorem indexArc_opposite {x : Fin P.numCrossings × Fin 4} (h : x.2 = 1 ∨ x.2 = 3) :
    indexArc o (.inl ((P.toLinkDiagram o).opposite x)) = indexArc o (.inl x) :=
  (congrArg arcOf (P.slotDart_opposite o x)).trans
    (arcOf_opp ((P.isOver_slotDart o x).trans (decide_eq_true h)))

/-- **Generators of the Wirtinger presentation.** Two ends of edges belong to one arc exactly when
they are joined by edges and by upper strands at crossings. -/
theorem indexArc_inl_eq_iff (x y : Fin P.numCrossings × Fin 4) :
    indexArc o (.inl x) = indexArc o (.inl y) ↔
      Relation.EqvGen (fun a b => b = (P.toLinkDiagram o).edge a ∨
        (a.2 = 1 ∨ a.2 = 3) ∧ b = (P.toLinkDiagram o).opposite a) x y := by
  constructor
  · intro h
    have h' : Relation.EqvGen (fun d e => e = P.edge d ∨ P.isOver d = true ∧ e = P.opp d)
        (P.slotDart o x) (P.slotDart o y) := Quotient.exact (Sum.inl_injective h)
    suffices H : ∀ a b, Relation.EqvGen
        (fun d e => e = P.edge d ∨ P.isOver d = true ∧ e = P.opp d) a b →
        Relation.EqvGen (fun a b => b = (P.toLinkDiagram o).edge a ∨
          (a.2 = 1 ∨ a.2 = 3) ∧ b = (P.toLinkDiagram o).opposite a)
          ((P.slotDart o).symm a) ((P.slotDart o).symm b) by
      simpa using H _ _ h'
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨a, rfl⟩ := (P.slotDart o).surjective a
      rw [← PD.slotDart_toLinkDiagram_edge, ← PD.slotDart_opposite, PD.isOver_slotDart,
        decide_eq_true_iff] at h
      rw [Equiv.symm_apply_apply]
      exact .rel _ _ (h.imp (fun h => (Equiv.symm_apply_eq _).2 h)
        fun h => ⟨h.1, (Equiv.symm_apply_eq _).2 h.2⟩)
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    induction h with
    | rel a b h =>
      rcases h with rfl | ⟨h, rfl⟩
      · exact (indexArc_edge o a).symm
      · exact (indexArc_opposite o h).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'

/-! ### Labellings -/

/-- The relation of a crossing for elements of a group is the relation of its code for their
inverses. -/
theorem relation_iff (c : P.Crossing) (u v w : G) :
    v * u ^ P.sign o c = u ^ P.sign o c * w ↔
      w⁻¹ = if (P.toLinkDiagram o).isPositive c then u⁻¹ * v⁻¹ * (u⁻¹)⁻¹
        else (u⁻¹)⁻¹ * v⁻¹ * u⁻¹ := by
  have key : ∀ t : G, v * t = t * w ↔ w⁻¹ = t⁻¹ * v⁻¹ * t := fun t => by
    rw [← inv_inj, mul_inv_rev, mul_inv_rev, ← mul_inv_eq_iff_eq_mul, eq_comm, inv_inv]
  rw [P.sign_eq_ite_isPositiveAt, key, P.toLinkDiagram_isPositive]
  cases P.isPositiveAt o c <;> simp

/-- The arcs that lie above and that leave below at a crossing of the code. -/
theorem indexArc_slot (c : P.Crossing) :
    arcOf (P.rot (P.slotDart o (c, 0))) = indexArc o (.inl (c, 1)) ∧
      arcOf (P.opp (P.slotDart o (c, 0))) = indexArc o (.inl (c, 2)) :=
  ⟨congrArg arcOf (P.slotDart_turn o (c, 0)).symm,
    congrArg arcOf (P.slotDart_opposite o (c, 0)).symm⟩

/-- Elements of a group, one for each arc, form a labelling exactly when their inverses satisfy the
relations of the code. -/
theorem isLabelling_iff (x : Arc P → G) :
    IsLabelling o x ↔ (P.toLinkDiagram o).IsWirtingerLabelling
      fun s => (x (indexArc o (.inl s)))⁻¹ := by
  have key : ∀ c : P.Crossing, x (arcOf (P.slotDart o (c, 0))) *
      x (arcOf (P.rot (P.slotDart o (c, 0)))) ^ P.sign o c =
        x (arcOf (P.rot (P.slotDart o (c, 0)))) ^ P.sign o c *
          x (arcOf (P.opp (P.slotDart o (c, 0)))) ↔ _ := fun c => relation_iff o c _ _ _
  constructor
  · intro hx
    refine ⟨fun s => congrArg (fun a => (x a)⁻¹) (indexArc_edge o s), fun c =>
      congrArg (fun a => (x a)⁻¹) (indexArc_opposite o (x := (c, 3)) (Or.inr rfl)), fun c => ?_⟩
    have h := (key c).1 (hx _ (P.isOver_slotDart o (c, 0)) (P.out_slotDart o (c, 0)))
    rwa [(indexArc_slot o c).1, (indexArc_slot o c).2] at h
  · intro hx d hd ho
    obtain ⟨⟨c, s⟩, rfl⟩ := (P.slotDart o).surjective d
    have h0 : ∀ (s : Fin 4) (q : Bool), decide (s = 1 ∨ s = 3) = false →
        ![false, q, true, !q] s = false → s = 0 := by decide
    obtain rfl : s = 0 :=
      h0 s _ ((P.isOver_slotDart o (c, s)).symm.trans hd) ((P.out_slotDart o (c, s)).symm.trans ho)
    refine (key c).2 ?_
    rw [(indexArc_slot o c).1, (indexArc_slot o c).2]
    exact hx.lower c

/-- Labels for the generators of the code that satisfy its relations are constant on arcs. -/
theorem elim_eq_of_indexArc_eq {g : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → G}
    (hg : (P.toLinkDiagram o).IsWirtingerLabelling g)
    (t : Fin (P.toLinkDiagram o).numFreeCircles → G)
    {a b : (P.toLinkDiagram o).WirtingerIndex} (h : indexArc o a = indexArc o b) :
    Sum.elim g t a = Sum.elim g t b := by
  rcases a with a | k <;> rcases b with b | l
  · have h' := (indexArc_inl_eq_iff o a b).1 h
    clear h
    induction h' with
    | rel a b h =>
      rcases h with rfl | ⟨h, rfl⟩
      · exact (hg.edge a).symm
      · obtain ⟨c, s⟩ := a
        rcases h with rfl | rfl
        · exact hg.upper c
        · exact (hg.upper c).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · cases h
  · cases h
  · exact congrArg t (Sum.inr_injective h)

/-- **Labellings.** The labellings of the arcs correspond to the labellings of the ends of the edges
together with a value at each free circle: the labels are inverse to each other. -/
def labellingEquiv : {x : Arc P → G // IsLabelling o x} ≃
    {g : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → G //
      (P.toLinkDiagram o).IsWirtingerLabelling g} ×
        (Fin (P.toLinkDiagram o).numFreeCircles → G) :=
  Equiv.ofBijective (fun x =>
    (⟨fun s => (x.1 (indexArc o (.inl s)))⁻¹, (isLabelling_iff o x.1).1 x.2⟩,
      fun k => (x.1 (indexArc o (.inr k)))⁻¹)) <| by
  constructor
  · intro x y h
    refine Subtype.ext (funext fun a => ?_)
    obtain ⟨i, rfl⟩ := indexArc_surjective o a
    rcases i with s | k
    · exact inv_injective (congrFun (congrArg (fun p => p.1.1) h) s)
    · exact inv_injective (congrFun (congrArg Prod.snd h) k)
  · rintro ⟨⟨g, hg⟩, t⟩
    set x : Arc P → G := fun a => (Sum.elim g t (Function.surjInv (indexArc_surjective o) a))⁻¹
    have hx : ∀ i, (x (indexArc o i))⁻¹ = Sum.elim g t i := fun i =>
      (inv_inv _).trans (elim_eq_of_indexArc_eq o hg t (Function.surjInv_eq _ _))
    have h₁ : (fun s => (x (indexArc o (.inl s)))⁻¹) = g := funext fun s => hx (.inl s)
    exact ⟨⟨x, (isLabelling_iff o x).2 (h₁.symm ▸ hg)⟩,
      Prod.ext (Subtype.ext h₁) (funext fun k => hx (.inr k))⟩

/-- The label of an end of an edge is inverse to the label of its arc. -/
theorem labellingEquiv_fst (x : {x : Arc P → G // IsLabelling o x})
    (s : Fin (P.toLinkDiagram o).numCrossings × Fin 4) :
    (labellingEquiv o x).1.1 s = (x.1 (arcOf (P.slotDart o s)))⁻¹ := rfl

/-- The value at a free circle is inverse to the label of its arc. -/
theorem labellingEquiv_snd (x : {x : Arc P → G // IsLabelling o x})
    (k : Fin (P.toLinkDiagram o).numFreeCircles) :
    (labellingEquiv o x).2 k = (x.1 (loopArc k))⁻¹ := rfl

/-! ### Groups -/

/-- The homomorphisms from the group of a diagram correspond to those from the group of its code, by
way of labellings. -/
def homCongr : (LinkGroup P o →* G) ≃ ((P.toLinkDiagram o).WirtingerGroup →* G) :=
  (homEquiv G o).trans ((labellingEquiv o).trans Canon.LinkDiagram.wirtingerHomEquiv.symm)

/-- Corresponding homomorphisms take the generator of an end of an edge and the meridian of its arc
to inverse elements. -/
theorem homCongr_arcGen (φ : LinkGroup P o →* G)
    (s : Fin (P.toLinkDiagram o).numCrossings × Fin 4) :
    homCongr o φ ((P.toLinkDiagram o).arcGen s) = (φ (meridian o (indexArc o (.inl s))))⁻¹ :=
  (labellingEquiv o (homEquiv G o φ)).1.2.hom_arcGen _ s

/-- Corresponding homomorphisms take the generator of a free circle and its meridian to inverse
elements. -/
theorem homCongr_circleGen (φ : LinkGroup P o →* G) (k : Fin (P.toLinkDiagram o).numFreeCircles) :
    homCongr o φ ((P.toLinkDiagram o).circleGen k) = (φ (meridian o (indexArc o (.inr k))))⁻¹ :=
  (labellingEquiv o (homEquiv G o φ)).1.2.hom_circleGen _ k

/-- **The Wirtinger group.** The group presented by the code of an oriented diagram is isomorphic to
the group presented by the diagram. -/
def groupEquiv : (P.toLinkDiagram o).WirtingerGroup ≃* LinkGroup P o :=
  MonoidHom.toMulEquiv (homCongr o (MonoidHom.id _)) ((homCongr o).symm (MonoidHom.id _))
    (by
      refine Canon.LinkDiagram.WirtingerGroup.hom_ext (fun s => ?_) fun k => ?_
      · rw [MonoidHom.comp_apply, homCongr_arcGen, MonoidHom.id_apply, map_inv, ← homCongr_arcGen,
          Equiv.apply_symm_apply]
      · rw [MonoidHom.comp_apply, homCongr_circleGen, MonoidHom.id_apply, map_inv,
          ← homCongr_circleGen, Equiv.apply_symm_apply])
    (by
      refine PresentedGroup.ext fun a => ?_
      obtain ⟨i, rfl⟩ := indexArc_surjective o a
      show homCongr o (MonoidHom.id _) ((homCongr o).symm (MonoidHom.id _)
        (meridian o (indexArc o i))) = meridian o (indexArc o i)
      rcases i with s | k
      · rw [← inv_inj, ← map_inv, ← homCongr_arcGen, Equiv.apply_symm_apply, MonoidHom.id_apply,
          homCongr_arcGen, MonoidHom.id_apply]
      · rw [← inv_inj, ← map_inv, ← homCongr_circleGen, Equiv.apply_symm_apply, MonoidHom.id_apply,
          homCongr_circleGen, MonoidHom.id_apply])

/-- The generator of an end of an edge goes to the inverse of the meridian of its arc. -/
theorem groupEquiv_arcGen (s : Fin (P.toLinkDiagram o).numCrossings × Fin 4) :
    groupEquiv o ((P.toLinkDiagram o).arcGen s) = (meridian o (arcOf (P.slotDart o s)))⁻¹ :=
  homCongr_arcGen o (MonoidHom.id _) s

/-- The generator of a free circle goes to the inverse of its meridian. -/
theorem groupEquiv_circleGen (k : Fin (P.toLinkDiagram o).numFreeCircles) :
    groupEquiv o ((P.toLinkDiagram o).circleGen k) = (meridian o (loopArc k))⁻¹ :=
  homCongr_circleGen o (MonoidHom.id _) k

/-- The isomorphism replaces each generator in a word by the inverse of the meridian of its arc. -/
theorem groupEquiv_mk (w : FreeGroup (P.toLinkDiagram o).WirtingerIndex) :
    groupEquiv o (PresentedGroup.mk _ w) = PresentedGroup.mk (relators P o)
      (FreeGroup.lift (fun i => (FreeGroup.of (indexArc o i))⁻¹) w) := by
  let f : FreeGroup (P.toLinkDiagram o).WirtingerIndex →* LinkGroup P o :=
    (groupEquiv o).toMonoidHom.comp (PresentedGroup.mk (P.toLinkDiagram o).wirtingerRels)
  let f' : FreeGroup (P.toLinkDiagram o).WirtingerIndex →* LinkGroup P o :=
    (PresentedGroup.mk (relators P o)).comp
      (FreeGroup.lift fun i => (FreeGroup.of (indexArc o i))⁻¹)
  have h : f = f' := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    have h' : f' (FreeGroup.of i) = (meridian o (indexArc o i))⁻¹ :=
      congrArg (PresentedGroup.mk (relators P o)) FreeGroup.lift_apply_of
    rcases i with s | k
    · exact (groupEquiv_arcGen o s).trans h'.symm
    · exact (groupEquiv_circleGen o k).trans h'.symm
  exact DFunLike.congr_fun h w

/-- **Wirtinger relators.** A word in the generators of the code follows from its relators exactly
when the word in the arcs, with each generator replaced by the inverse of its arc, follows from the
relators of the diagram. -/
theorem normalClosure_wirtingerRels :
    Subgroup.normalClosure (P.toLinkDiagram o).wirtingerRels =
      (Subgroup.normalClosure (relators P o)).comap
        (FreeGroup.lift fun i => (FreeGroup.of (indexArc o i))⁻¹) := by
  ext w
  rw [Subgroup.mem_comap, ← PresentedGroup.mk_eq_one_iff, ← PresentedGroup.mk_eq_one_iff,
    ← groupEquiv_mk]
  exact (EmbeddingLike.map_eq_one_iff (f := groupEquiv o)).symm

/-! ### Homomorphisms -/

/-- Homomorphisms that correspond by way of labellings are the same after the identification of the
groups. -/
theorem homCongr_eq_comp (φ : LinkGroup P o →* G) :
    homCongr o φ = φ.comp (groupEquiv o).toMonoidHom := by
  refine Canon.LinkDiagram.WirtingerGroup.hom_ext (fun s => ?_) fun k => ?_
  · exact (homCongr_arcGen o φ s).trans ((congrArg φ (groupEquiv_arcGen o s)).trans
      (map_inv φ _)).symm
  · exact (homCongr_circleGen o φ k).trans ((congrArg φ (groupEquiv_circleGen o k)).trans
      (map_inv φ _)).symm

/-- **Homomorphisms and labellings.** A homomorphism from the group of the diagram gives the same
labelling in both ways. -/
theorem wirtingerHomEquiv_comp (φ : LinkGroup P o →* G) :
    Canon.LinkDiagram.wirtingerHomEquiv (φ.comp (groupEquiv o).toMonoidHom) =
      labellingEquiv o (homEquiv G o φ) := by
  rw [← homCongr_eq_comp]
  exact Equiv.apply_symm_apply _ _

/-- **The homomorphism of a labelling.** The homomorphism that a labelling of the code determines is
the one that the corresponding labelling of the arcs determines. -/
theorem hom_eq {g : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → G}
    (hg : (P.toLinkDiagram o).IsWirtingerLabelling g)
    (t : Fin (P.toLinkDiagram o).numFreeCircles → G) :
    hg.hom t = ((homEquiv G o).symm ((labellingEquiv o).symm (⟨g, hg⟩, t))).comp
      (groupEquiv o).toMonoidHom := by
  rw [← homCongr_eq_comp, homCongr, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rfl

end Published3.Links.Wirtinger
