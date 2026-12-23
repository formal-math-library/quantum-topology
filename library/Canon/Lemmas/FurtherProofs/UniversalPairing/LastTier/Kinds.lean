/-
Marks and labelled pieces of a group: fibre classes, solid pieces and tori.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Lattice
import Canon.Lemmas.FurtherProofs.UniversalPairing.NaturalPoints
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Flats
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Framed
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Solid

/-!
# Marks and labelled pieces of a group

The marks of a group are its fibre classes, its solid pieces and its bare tori.  For the group of a
closed three-manifold they are the Seifert pieces, the hyperbolic pieces and the tori between pieces
that are not Seifert.

Four kinds of labelled pieces carry elements of the group: solid pieces with an isomorphism from a
given group, exceptional fibres, tori between two fibre classes with a basis, and cusps of solid
pieces with an isomorphism from a given group, of which only the values on the cusp are used.  Each
of them sees two marks: the pieces on its two sides.

## Main definitions

* `UniversalPairing.Mark`, `UniversalPairing.marks`: the marks of a group.
* `UniversalPairing.markedRigidPieces`, `UniversalPairing.exceptionalFibres`,
  `UniversalPairing.framedTori`, `UniversalPairing.framedDarts`: the labelled pieces.
* `UniversalPairing.PieceKind`: their kinds.
* `UniversalPairing.LabelData`, `UniversalPairing.LabelData.labelling`: natural labels of flat
  bundles on closed manifolds from finitely many kinds of pieces.
-/

open Function Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace UniversalPairing

/-- **The marks of a group.** -/
inductive Mark (Γ : Type) [Group Γ] : Type
  /-- A fibre class. -/
  | fibre (c : PowerClass Γ) (hc : IsFibreClass c) : Mark Γ
  /-- A solid piece. -/
  | rigid (K : Subgroup Γ) (hK : IsSolidPiece K) : Mark Γ
  /-- A bare torus. -/
  | torus (T : Subgroup Γ) (hT : IsBareTorus T) : Mark Γ

namespace Mark

variable {Γ Γ' Γ'' : Type} [Group Γ] [Group Γ'] [Group Γ'']

/-- The image of a mark under an isomorphism. -/
def map (e : Γ ≃* Γ') : Mark Γ → Mark Γ'
  | fibre c hc => fibre (c.map e.toMonoidHom) ((isFibreClass_map_equiv_iff e).2 hc)
  | rigid K hK => rigid (K.map e.toMonoidHom) ((isSolidPiece_map_equiv_iff e).2 hK)
  | torus T hT => torus (T.map e.toMonoidHom) (hT.map e)

/-- The colour of a mark. -/
def colour : Mark Γ → Fin 3
  | fibre _ _ => 0
  | rigid _ _ => 1
  | torus _ _ => 2

/-- A mark is at a flat when it is the flat or a fibre class that meets it. -/
def IsAt (T : Subgroup Γ) : Mark Γ → Prop
  | fibre c _ => c.Meets T
  | rigid _ _ => False
  | torus T' _ => T' = T

/-- A mark is the solid piece `K`. -/
def IsRigid (K : Subgroup Γ) (w : Mark Γ) : Prop :=
  ∃ hK, w = rigid K hK

/-- A mark is the fibre class of `h`. -/
def IsFibre (h : Γ) (w : Mark Γ) : Prop :=
  ∃ hh, w = fibre (.mk h) hh

theorem IsRigid.map {K : Subgroup Γ} {w : Mark Γ} (h : w.IsRigid K) (e : Γ ≃* Γ') :
    (w.map e).IsRigid (K.map e.toMonoidHom) := by
  obtain ⟨hK, rfl⟩ := h
  exact ⟨_, rfl⟩

theorem IsFibre.map {h : Γ} {w : Mark Γ} (hw : w.IsFibre h) (e : Γ ≃* Γ') :
    (w.map e).IsFibre (e h) := by
  obtain ⟨hh, rfl⟩ := hw
  exact ⟨_, rfl⟩

theorem IsAt.map {T : Subgroup Γ} {w : Mark Γ} (h : w.IsAt T) (e : Γ ≃* Γ') :
    (w.map e).IsAt (T.map e.toMonoidHom) := by
  cases w with
  | fibre c hc => exact PowerClass.Meets.map h _
  | rigid K hK => exact h
  | torus T' hT => exact congrArg (Subgroup.map e.toMonoidHom) h

end Mark

/-- **The marks of groups**, with their colours. -/
def marks : GroupPoints (Fin 3) where
  Pt Γ := Mark Γ
  map := Mark.map
  map_refl w := by
    cases w with
    | fibre c hc =>
      obtain ⟨h, rfl⟩ := PowerClass.mk_surjective c
      rfl
    | rigid K hK =>
      have h : K.map (MonoidHom.id _) = K := K.map_id
      simp only [Mark.map]
      congr
    | torus T hT =>
      have h : T.map (MonoidHom.id _) = T := T.map_id
      simp only [Mark.map]
      congr
  map_trans e e' w := by
    cases w with
    | fibre c hc =>
      obtain ⟨h, rfl⟩ := PowerClass.mk_surjective c
      rfl
    | rigid K hK =>
      have h := K.map_map e'.toMonoidHom e.toMonoidHom
      simp only [Mark.map]
      congr 1
      exact h.symm
    | torus T hT =>
      have h := T.map_map e'.toMonoidHom e.toMonoidHom
      simp only [Mark.map]
      congr 1
      exact h.symm
  col := Mark.colour
  col_map e w := by cases w <;> rfl

section Pieces

/-- Pieces that are homomorphisms of a group `Q` with two marks.  They carry their values at the
elements `r i`. -/
def GroupPieces.ofHom {R Q : Type} [Group Q] (r : R → Q)
    (P : ∀ {Γ : Type} [Group Γ], (Q →* Γ) → Mark Γ → Mark Γ → Prop)
    (hP : ∀ {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (θ : Q →* Γ) (v w : Mark Γ),
      P θ v w → P (e.toMonoidHom.comp θ) (v.map e) (w.map e)) : GroupPieces marks Bool R where
  Pt Γ := {a : (Q →* Γ) × (Bool → Mark Γ) // P a.1 (a.2 false) (a.2 true)}
  map e a := ⟨(e.toMonoidHom.comp a.1.1, fun o => (a.1.2 o).map e), hP e _ _ _ a.2⟩
  map_refl a := Subtype.ext (Prod.ext rfl (funext fun o => marks.map_refl (a.1.2 o)))
  map_trans e e' a := Subtype.ext (Prod.ext rfl (funext fun o => marks.map_trans e e' (a.1.2 o)))
  op o := fun a => a.1.2 o
  val i := fun a => a.1.1 (r i)
  op_map _ := fun _ _ => rfl
  val_map _ := fun _ _ => rfl

/-- **Marked rigid pieces**: the isomorphisms of `Q` with solid pieces.  They see the solid
piece. -/
def markedRigidPieces (Q : Type) [Group Q] : GroupPieces marks Bool Q :=
  .ofHom id (fun θ v w => IsRigidMarking θ ∧ v.IsRigid θ.range ∧ w.IsRigid θ.range)
    fun e θ v w ⟨h, hv, hw⟩ => by
      rw [MonoidHom.range_comp]
      exact ⟨(isRigidMarking_equiv_comp_iff e).2 h, hv.map e, hw.map e⟩

/-- **Exceptional fibres**, with a direction.  They see their fibre class. -/
def exceptionalFibres : GroupPieces marks Bool (Multiplicative ℤ) :=
  .ofHom id (fun θ v w => IsExceptionalMarking {c | IsFibreClass c} θ ∧
      v.IsFibre (θ (.ofAdd 1)) ∧ w.IsFibre (θ (.ofAdd 1)))
    fun e θ v w ⟨h, hv, hw⟩ => by
      refine ⟨(isExceptionalMarking_equiv_comp_iff e).2 ?_, hv.map e, hw.map e⟩
      exact (congrArg (IsExceptionalMarking · θ) (preimage_isFibreClass e)).mpr h

/-- **Tori between two fibre classes**, with a basis of the kind `(a, b)`.  They see both fibre
classes. -/
def framedTori (a b : ℤ) : GroupPieces marks Bool (Multiplicative (ℤ × ℤ)) :=
  .ofHom id (fun τ v w => IsTorusMarking {c | IsFibreClass c} τ a b ∧
      v.IsFibre (τ (.ofAdd (1, 0))) ∧ w.IsFibre (τ (.ofAdd (a, b))))
    fun e τ v w ⟨h, hv, hw⟩ => by
      refine ⟨(isTorusMarking_equiv_comp_iff e).2 ?_, hv.map e, hw.map e⟩
      exact (congrArg (IsTorusMarking · τ a b) (preimage_isFibreClass e)).mpr h

/-- **Framed darts**: the isomorphisms of `Q` with solid pieces, with a mark at the image of the
subgroup `T₀`.  They see this mark and the solid piece, but they carry the values on `T₀` alone. -/
def framedDarts {Q : Type} [Group Q] (T₀ : Subgroup Q) : GroupPieces marks Bool T₀ :=
  .ofHom Subtype.val (fun θ v w => (IsRigidMarking θ ∧ v.IsRigid θ.range) ∧ w.IsAt (T₀.map θ))
    fun e θ v w ⟨⟨h, hv⟩, hw⟩ => by
      rw [MonoidHom.range_comp, ← Subgroup.map_map]
      exact ⟨⟨(isRigidMarking_equiv_comp_iff e).2 h, hv.map e⟩, hw.map e⟩

/-- A group that is isomorphic to a torsion-free lattice in the isometries of hyperbolic space. -/
structure IsLatticeGroup (Q : Type) [Group Q] : Prop where
  /-- The group is finitely generated. -/
  fg : Group.FG Q
  exists_lattice : ∃ r : Q →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2),
    Injective r ∧ IsTorsionFreeLattice r.range

/-- **The kinds of labelled pieces.** -/
inductive PieceKind : Type 1
  /-- Solid pieces with an isomorphism from `Q`. -/
  | rigid (Q : Type) [Group Q] (hQ : IsLatticeGroup Q) : PieceKind
  /-- Cusps of such pieces. -/
  | dart (Q : Type) [Group Q] (hQ : IsLatticeGroup Q) (T₀ : Subgroup Q) (hT₀ : IsFlat T₀) :
    PieceKind
  /-- Exceptional fibres. -/
  | fibre : PieceKind
  /-- Tori between two fibre classes. -/
  | torus (a b : ℤ) : PieceKind

/-- The elements that the pieces of a kind carry. -/
def PieceKind.Index : PieceKind → Type
  | rigid Q _ => Q
  | dart _ _ T₀ _ => T₀
  | fibre => Multiplicative ℤ
  | torus _ _ => Multiplicative (ℤ × ℤ)

/-- The pieces of a kind. -/
def PieceKind.pieces : ∀ k : PieceKind, GroupPieces marks Bool k.Index
  | rigid Q _ => markedRigidPieces Q
  | dart _ _ T₀ _ => framedDarts T₀
  | fibre => exceptionalFibres
  | torus a b => framedTori a b

end Pieces

/-- **Data for labels** from a list of kinds of pieces: a finite group with a coloured finite set,
and functions of the pieces of finitely many kinds, which carry the elements `Q k`. -/
structure LabelData {K : Type*} (Q : K → Type) where
  /-- The group. -/
  G : Type
  /-- The set of values of the marks. -/
  E : Type
  /-- The family of kinds. -/
  ι : Type
  group : Group G
  finite_group : Finite G
  mulAction : MulAction G E
  finite_set : Finite E
  fintype : Fintype ι
  /-- The colours. -/
  colour : E → Fin 3
  colour_smul (g : G) (e : E) : colour (g • e) = colour e
  /-- The kinds of pieces. -/
  kind : ι → K
  /-- The functions. -/
  weight (i : ι) : PieceWeight G E Bool (Q (kind i))

/-- **The natural labels** of flat bundles on closed manifolds that belong to the data. -/
def LabelData.labelling {K : Type*} {Q : K → Type} (L : ∀ k, GroupPieces marks Bool (Q k))
    (l : LabelData Q) (n : ℕ) :
    let _ := l.group
    ClosedLabelling n l.G :=
  let _ := l.group
  let _ := l.mulAction
  let _ := l.fintype
  closedLabelling (fun i => L (l.kind i)) l.weight l.colour l.colour_smul n

end UniversalPairing
