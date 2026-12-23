import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.LocalDouble
import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.LocalMatrix
import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Reindex

/-!
# The states of a boundary in the double

The half-edges at the vertices of a set `N` have copies in the double along `N`, in the same
cyclic order and with the same orientation of their links. With the links within `N` labelled
anew in the copy and all others as in the graph, the states of the boundary of a plaquette with
all its vertices in `N` are the states of its copy.

## Main definitions

* `FurtherTheory.StringNet.doubleOrientation`, `FurtherTheory.StringNet.doubleFirst`: the
  orientation and first half-edges of the double.
* `FurtherTheory.StringNet.doubleLabel`: the labels of the double.
* `FurtherTheory.StringNet.AgreesOutside`: labellings equal away from the links within `N`.
* `FurtherTheory.StringNet.doubleIndexEquiv`: the states of the boundary and of its copy.
-/

universe v u

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat _root_.StringNet Function
open scoped Classical

section Cells

variable {D V E F : Type} [Finite D] (Γ : CombinatorialMapB D V E F) (N : V → Prop) (p : F)

/-- The orientation of the double: that of the graph, reversed on the mirror image. -/
def doubleOrientation (o : Orientation Γ.dual) : Orientation (doubleMap Γ N).dual :=
  ⟨fun x => xor x.2 (o.1 x.1), fun ⟨h, b⟩ => by
    change xor (doubleFlip Γ N (h, b)).2 (o.1 (doubleFlip Γ N (h, b)).1) = !xor b (o.1 h)
    by_cases hn : IsNear Γ N h ∧ IsNear Γ N (Γ.flip h)
    · rw [doubleFlip_of_near Γ N b hn.1 hn.2]
      simp [show o.1 (Γ.flip h) = !o.1 h from o.2 h]
    · rw [doubleFlip_of_not_near Γ N b hn]
      simp⟩

/-- The vertex of the double is the copy of a vertex in `N`. -/
def IsCopy (v : DoubleVert Γ N) : Prop :=
  ∃ h, IsNear Γ N h ∧ (doubleMap Γ N).vert (h, false) = v

/-- The first half-edges of the double: those of the graph at the copies of the vertices in
`N`. -/
noncomputable def doubleFirst (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) :
    {a : DoubleVert Γ N → D × Bool // ∀ v, (doubleMap Γ N).vert (a v) = v} :=
  ⟨fun v => if IsCopy Γ N v then
      (first.1 (Γ.vert (surjInv (doubleMap Γ N).vert_surjective v).1), false)
    else surjInv (doubleMap Γ N).vert_surjective v, fun v => by
    by_cases hv : IsCopy Γ N v
    · simp only [if_pos hv]
      obtain ⟨h, hn, rfl⟩ := hv
      have e := (vert_double_imp Γ N (surjInv_eq (doubleMap Γ N).vert_surjective
        ((doubleMap Γ N).vert (h, false)))).1
      refine (vert_double_eq Γ N false hn ?_).symm
      rw [first.2, e]
    · simp only [if_neg hv]
      exact surjInv_eq _ v⟩

/-- The copy of a half-edge of the dual decomposition at the cell of a vertex in `N`. -/
noncomputable def doubleDart (d : D) : D × Bool :=
  doubleFlip Γ N (Γ.flip d, false)

variable {d : D} (hd : IsNear Γ N (Γ.flip d))

include hd in
/-- The copies follow the cell. -/
theorem doubleDart_next :
    doubleDart Γ N ((Γ.dual.rot⁻¹ * Γ.dual.flip) d) =
      ((doubleMap Γ N).dual.rot⁻¹ * (doubleMap Γ N).dual.flip) (doubleDart Γ N d) := by
  have e1 : Γ.flip ((Γ.dual.rot⁻¹ * Γ.dual.flip) d) = Γ.rot (Γ.flip d) := by
    change Γ.flip ((Γ.rot⁻¹ * Γ.flip)⁻¹ (Γ.flip d)) = _
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    exact Γ.flip.apply_symm_apply _
  have e2 : ((doubleMap Γ N).dual.rot⁻¹ * (doubleMap Γ N).dual.flip) (doubleDart Γ N d) =
      doubleFlip Γ N (doubleRot Γ N (doubleFlip Γ N (doubleDart Γ N d))) := by
    change ((doubleRot Γ N)⁻¹ * doubleFlip Γ N)⁻¹ (doubleFlip Γ N _) = _
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    rfl
  rw [e2, doubleDart, doubleDart, doubleFlip_doubleFlip, e1]
  exact congrArg (doubleFlip Γ N) (if_pos hd : doubleRot Γ N (Γ.flip d, false) = _).symm

/-- The copy of a half-edge has the same sign. -/
theorem doubleOrientation_doubleDart (o : Orientation Γ.dual) :
    (doubleOrientation Γ N o).1 (doubleDart Γ N d) = o.1 d := by
  have h := (doubleOrientation Γ N o).2 (Γ.flip d, false)
  change (doubleOrientation Γ N o).1 (doubleDart Γ N d) = _ at h
  rw [h]
  change (!xor false (o.1 (Γ.flip d))) = _
  rw [show o.1 (Γ.flip d) = !o.1 d from o.2 d]
  simp

variable (hp : ∀ v, PlaquetteHasVertex Γ p v → N v)

include hd hp in
/-- The copy of a half-edge runs along the copy of `p` exactly when it runs along `p`. -/
theorem face_doubleDart_iff :
    (doubleMap Γ N).face (doubleDart Γ N d) = doublePlaquette Γ N p ↔ Γ.face d = p := by
  rw [face_double_iff Γ N p hp, doubleDart]
  constructor
  · intro h
    by_cases hn : IsNear Γ N d
    · rw [doubleFlip_of_near Γ N false hd (by rwa [Γ.flip_flip]), Γ.flip_flip] at h
      exact h.2
    · rw [doubleFlip_of_not_near Γ N false (by rw [Γ.flip_flip]; exact fun h' => hn h'.2)] at h
      simp at h
  · intro h
    rw [doubleFlip_of_near Γ N false hd (by rw [Γ.flip_flip]; exact hp _ ⟨d, h, rfl⟩), Γ.flip_flip]
    exact ⟨rfl, h⟩

/-- The copy of a half-edge is on the link of the copy of its other half. -/
theorem edge_doubleDart (d : D) :
    (doubleMap Γ N).edge (doubleDart Γ N d) = (doubleMap Γ N).edge (Γ.flip d, false) :=
  (doubleMap Γ N).edge_flip_eq _

include hp in
/-- The copy of a half-edge crosses the boundary of the copy of `p` exactly when it crosses that
of `p`. -/
theorem plaquetteHasLink_doubleDart_iff (d : D) :
    PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p)
      ((doubleMap Γ N).edge (doubleDart Γ N d)) ↔ PlaquetteHasLink Γ p (Γ.edge d) := by
  rw [edge_doubleDart, plaquetteHasLink_double_iff Γ N p hp, Γ.edge_flip_eq]
  exact and_iff_right rfl

/-- The links of the boundary and of its copy. -/
noncomputable def boundaryLinkEquiv : {e // PlaquetteHasLink Γ p e} ≃
    {e // PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) e} where
  toFun e := ⟨(doubleMap Γ N).edge (surjInv Γ.edge_surjective e.1, false),
    (plaquetteHasLink_double_iff Γ N p hp _).2
      ⟨rfl, by rw [surjInv_eq Γ.edge_surjective]; exact e.2⟩⟩
  invFun e := ⟨Γ.edge (surjInv (doubleMap Γ N).edge_surjective e.1).1,
    ((plaquetteHasLink_double_iff Γ N p hp _).1
      (by rw [surjInv_eq (doubleMap Γ N).edge_surjective]; exact e.2)).2⟩
  left_inv e := by
    refine Subtype.ext ?_
    obtain ⟨h₁, h₂⟩ := isNear_of_plaquetteHasLink Γ N p hp
      (h := surjInv Γ.edge_surjective e.1) (by rw [surjInv_eq Γ.edge_surjective]; exact e.2)
    rcases ((doubleMap Γ N).edge_eq_iff _ _).1 (surjInv_eq (doubleMap Γ N).edge_surjective
      ((doubleMap Γ N).edge (surjInv Γ.edge_surjective e.1, false))).symm with h | h
    · exact (congrArg (fun x => Γ.edge x.1) h).trans (surjInv_eq Γ.edge_surjective e.1)
    · exact (congrArg (fun x : D × Bool => Γ.edge x.1)
        (h.trans (doubleFlip_of_near Γ N false h₁ h₂))).trans
          ((Γ.edge_flip_eq _).trans (surjInv_eq Γ.edge_surjective e.1))
  right_inv e := by
    refine Subtype.ext ?_
    obtain ⟨x, hx⟩ := (doubleMap Γ N).edge_surjective e.1
    have hy := surjInv_eq (doubleMap Γ N).edge_surjective e.1
    obtain ⟨hb, hl⟩ := (plaquetteHasLink_double_iff Γ N p hp
      (surjInv (doubleMap Γ N).edge_surjective e.1)).1 (by rw [hy]; exact e.2)
    change (doubleMap Γ N).edge (surjInv Γ.edge_surjective
      (Γ.edge (surjInv (doubleMap Γ N).edge_surjective e.1).1), false) = e.1
    generalize surjInv (doubleMap Γ N).edge_surjective e.1 = y at hy hb hl ⊢
    obtain ⟨g, b⟩ := y
    change b = false at hb
    subst hb
    refine Eq.trans ?_ hy
    rcases (Γ.edge_eq_iff _ _).1 (surjInv_eq Γ.edge_surjective (Γ.edge g)).symm with h | h
    · exact congrArg (fun g => (doubleMap Γ N).edge (g, false)) h
    · obtain ⟨h₁, h₂⟩ := isNear_of_plaquetteHasLink Γ N p hp hl
      refine (congrArg (fun g => (doubleMap Γ N).edge (g, false)) h).trans ?_
      exact (congrArg (doubleMap Γ N).edge (doubleFlip_of_near Γ N false h₁ h₂).symm).trans
        ((doubleMap Γ N).edge_flip_eq _)

/-- The copy of a link of the boundary is the link of the copy of each of its halves. -/
theorem boundaryLinkEquiv_apply (d : D) (hl : PlaquetteHasLink Γ p (Γ.edge d)) :
    (boundaryLinkEquiv Γ N p hp ⟨Γ.edge d, hl⟩).1 = (doubleMap Γ N).edge (doubleDart Γ N d) := by
  obtain ⟨h₁, h₂⟩ := isNear_of_plaquetteHasLink Γ N p hp hl
  change (doubleMap Γ N).edge (surjInv Γ.edge_surjective (Γ.edge d), false) = _
  rw [edge_doubleDart]
  rcases (Γ.edge_eq_iff _ _).1 (surjInv_eq Γ.edge_surjective (Γ.edge d)).symm with h | h
  · rw [h]
    exact ((doubleMap Γ N).edge_flip_eq _).symm.trans
      (congrArg (doubleMap Γ N).edge (doubleFlip_of_near Γ N false h₁ h₂))
  · rw [h]

/-- The vertices of the boundary and of its copy. -/
noncomputable def boundaryVertexEquiv (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) :
    {v // PlaquetteHasVertex Γ p v} ≃
      {v // PlaquetteHasVertex (doubleMap Γ N) (doublePlaquette Γ N p) v} where
  toFun v := ⟨(doubleMap Γ N).vert (first.1 v.1, false),
    (plaquetteHasVertex_double_iff Γ N p hp _).2
      ⟨first.1 v.1, by rw [first.2]; exact v.2, rfl⟩⟩
  invFun v := ⟨Γ.vert (surjInv (doubleMap Γ N).vert_surjective v.1).1, by
    obtain ⟨h, hn, he⟩ := (plaquetteHasVertex_double_iff Γ N p hp v.1).1 v.2
    rw [(vert_double_imp Γ N ((surjInv_eq (doubleMap Γ N).vert_surjective v.1).trans he.symm)).1]
    exact hn⟩
  left_inv v := Subtype.ext ((vert_double_imp Γ N
    (surjInv_eq (doubleMap Γ N).vert_surjective _)).1.trans (first.2 v.1))
  right_inv v := by
    refine Subtype.ext ?_
    obtain ⟨h, hn, he⟩ := (plaquetteHasVertex_double_iff Γ N p hp v.1).1 v.2
    change (doubleMap Γ N).vert (first.1 (Γ.vert _), false) = v.1
    rw [(vert_double_imp Γ N ((surjInv_eq (doubleMap Γ N).vert_surjective v.1).trans he.symm)).1]
    exact (vert_double_eq Γ N false (hp _ hn) (first.2 _).symm).symm.trans he

/-- The first half-edge of the copy of a vertex in `N` is the copy of the first one. -/
theorem doubleFirst_copy (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) {v : V} (hv : N v) :
    (doubleFirst Γ N first).1 ((doubleMap Γ N).vert (first.1 v, false)) = (first.1 v, false) := by
  refine (if_pos ⟨first.1 v, by rw [IsNear, first.2]; exact hv, rfl⟩).trans ?_
  exact congrArg (fun v : V => (first.1 v, false))
    ((vert_double_imp Γ N (surjInv_eq (doubleMap Γ N).vert_surjective _)).1.trans (first.2 v))

end Cells

section Labels

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C]
  {D V E F : Type} [Fintype D] (Γ : CombinatorialMapB D V E F) (N : V → Prop) (p : F)

/-- The labels of the double: `l` on the copies of the links within `N`, `l₀` elsewhere. -/
noncomputable def doubleLabel {L : Type*} (l₀ l : E → L) (e : DoubleLink Γ N) : L :=
  let x := surjInv (doubleMap Γ N).edge_surjective e
  if x.2 = false ∧ IsNear Γ N x.1 ∧ IsNear Γ N (Γ.flip x.1) then l (Γ.edge x.1)
  else l₀ (Γ.edge x.1)

/-- The labelling `l` is `l₀` away from the links within `N`. -/
def AgreesOutside {L : Type*} (l₀ l : E → L) : Prop :=
  ∀ h, ¬ (IsNear Γ N h ∧ IsNear Γ N (Γ.flip h)) → l (Γ.edge h) = l₀ (Γ.edge h)

/-- A change on the boundary of a plaquette with all its vertices in `N` is within `N`. -/
theorem agreesOutside_of_boundary {L : Type*}
    (hp : ∀ v, PlaquetteHasVertex Γ p v → N v) {l₀ l : E → L}
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l e = l₀ e) : AgreesOutside Γ N l₀ l :=
  fun _ hh => hl _ fun he => hh (isNear_of_plaquetteHasLink Γ N p hp he)

/-- The labels at a half-edge of the double. -/
theorem doubleLabel_edge {L : Type*} (l₀ l : E → L) (x : D × Bool) :
    doubleLabel Γ N l₀ l ((doubleMap Γ N).edge x) =
      if x.2 = false ∧ IsNear Γ N x.1 ∧ IsNear Γ N (Γ.flip x.1) then l (Γ.edge x.1)
      else l₀ (Γ.edge x.1) := by
  obtain ⟨g, b⟩ := x
  rw [doubleLabel]
  rcases ((doubleMap Γ N).edge_eq_iff _ _).1
    (surjInv_eq (doubleMap Γ N).edge_surjective ((doubleMap Γ N).edge (g, b))).symm with h | h
  · rw [h]
  · rw [h]
    by_cases hn : IsNear Γ N g ∧ IsNear Γ N (Γ.flip g)
    · rw [show (doubleMap Γ N).flip (g, b) = (Γ.flip g, b) from
        doubleFlip_of_near Γ N b hn.1 hn.2]
      simp only [Γ.flip_flip, Γ.edge_flip_eq]
      exact if_congr (and_congr_right fun _ => and_comm) rfl rfl
    · rw [show (doubleMap Γ N).flip (g, b) = (g, !b) from doubleFlip_of_not_near Γ N b hn,
        if_neg fun h' => hn h'.2, if_neg fun h' => hn h'.2]

/-- The copy of a half-edge carries the label of its link. -/
theorem doubleLabel_doubleDart {L : Type*} {l₀ l : E → L} (hl : AgreesOutside Γ N l₀ l) (d : D) :
    doubleLabel Γ N l₀ l ((doubleMap Γ N).edge (doubleDart Γ N d)) = l (Γ.edge d) := by
  rw [edge_doubleDart, doubleLabel_edge, Γ.edge_flip_eq, Γ.flip_flip]
  split_ifs with h
  · rfl
  · have := hl d fun h' => h ⟨rfl, h'.2, h'.1⟩
    exact this.symm

variable {Γ N p} {o : Orientation Γ.dual} {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

omit [Linear ℂ C] in
/-- The word at the copy of a vertex in `N` is the word at the vertex. -/
theorem boundaryWord_double {l₀ l : E → SimpleClass C}
    (hl : AgreesOutside Γ N l₀ l) {v : V} (hv : N v) :
    boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o)
        (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
        (fun e => (doubleLabel Γ N l₀ l e).out) ((doubleMap Γ N).vert (first.1 v, false)) =
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v := by
  have hn : ∀ d, Γ.dual.face d = v → IsNear Γ N (Γ.flip d) := fun d hd =>
    (congrArg N hd).mpr hv
  refine boundaryWord_rename (φ := doubleDart Γ N) dual_face_first
    (fun d hd => doubleDart_next Γ N (hn d hd))
    (fun d d' _ _ h => Γ.flip.injective (congrArg Prod.fst ((doubleFlip Γ N).injective h))) ?_
    (fun d _ => doubleOrientation_doubleDart Γ N o)
    fun d _ => congrArg (fun x : SimpleClass C => x.out) (doubleLabel_doubleDart Γ N hl d)
  rw [doubleFirst_copy Γ N first hv, doubleDart, Γ.flip_flip]
  rfl

variable [IsFusion ℂ C] (first)

/-- The labellings around the boundary and around its copy. -/
noncomputable def doubleLabelEquiv (Γ : CombinatorialMapB D V E F) (N : V → Prop) (p : F)
    (hp : ∀ v, PlaquetteHasVertex Γ p v → N v) (l₀ : E → SimpleClass C) :
    BoundaryLabel Γ p l₀ ≃
      BoundaryLabel (doubleMap Γ N) (doublePlaquette Γ N p) (doubleLabel Γ N l₀ l₀) where
  toFun l := ⟨doubleLabel Γ N l₀ l.1, fun e he => by
    obtain ⟨⟨g, b⟩, rfl⟩ := (doubleMap Γ N).edge_surjective e
    rw [plaquetteHasLink_double_iff Γ N p hp] at he
    rw [doubleLabel_edge, doubleLabel_edge]
    split_ifs with h
    · exact l.2 _ fun hl => he ⟨h.1, hl⟩
    · rfl⟩
  invFun l' := ⟨fun e => if he : PlaquetteHasLink Γ p e then
      l'.1 (boundaryLinkEquiv Γ N p hp ⟨e, he⟩).1
    else l₀ e, fun e he => dif_neg he⟩
  left_inv l := by
    refine Subtype.ext (funext fun e => ?_)
    by_cases he : PlaquetteHasLink Γ p e
    · simp only [dif_pos he]
      obtain ⟨d, rfl⟩ := Γ.edge_surjective e
      rw [boundaryLinkEquiv_apply,
        doubleLabel_doubleDart Γ N (agreesOutside_of_boundary Γ N p hp l.2)]
    · simp only [dif_neg he, l.2 e he]
  right_inv l' := by
    refine Subtype.ext (funext fun e => ?_)
    by_cases he : PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) e
    · obtain ⟨x, hx⟩ : ∃ x, (boundaryLinkEquiv Γ N p hp x).1 = e :=
        ⟨(boundaryLinkEquiv Γ N p hp).symm ⟨e, he⟩,
          congrArg Subtype.val ((boundaryLinkEquiv Γ N p hp).apply_symm_apply _)⟩
      subst hx
      obtain ⟨e, hl⟩ := x
      obtain ⟨d, rfl⟩ := Γ.edge_surjective e
      rw [boundaryLinkEquiv_apply Γ N p hp d hl]
      have hag := agreesOutside_of_boundary Γ N p hp
        (l := fun e => if he : PlaquetteHasLink Γ p e then
          l'.1 (boundaryLinkEquiv Γ N p hp ⟨e, he⟩).1 else l₀ e)
        (l₀ := l₀) fun e he => dif_neg he
      dsimp only
      rw [doubleLabel_doubleDart Γ N hag, dif_pos hl,
        boundaryLinkEquiv_apply Γ N p hp d hl]
    · refine Eq.trans ?_ (l'.2 e he).symm
      obtain ⟨⟨g, b⟩, rfl⟩ := (doubleMap Γ N).edge_surjective e
      rw [plaquetteHasLink_double_iff Γ N p hp] at he
      dsimp only
      rw [doubleLabel_edge, doubleLabel_edge]
      split_ifs with h hl
      · exact absurd ⟨h.1, hl⟩ he
      · rfl
      · rfl

variable (Γ N p o) (hp : ∀ v, PlaquetteHasVertex Γ p v → N v)

/-- The states of the boundary and of its copy. -/
noncomputable def doubleIndexEquiv (l₀ : E → SimpleClass C) :
    LocalIndex Γ o first p l₀ ≃ LocalIndex (doubleMap Γ N) (doubleOrientation Γ N o)
      (doubleFirst Γ N first) (doublePlaquette Γ N p) (doubleLabel Γ N l₀ l₀) :=
  Equiv.sigmaCongr (doubleLabelEquiv Γ N p hp l₀) fun l =>
    Equiv.piCongr (boundaryVertexEquiv Γ N p hp first) fun v => finCongr
      (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
        (boundaryWord_double (agreesOutside_of_boundary Γ N p hp l.2) (hp _ v.2))).symm

end Labels

end FurtherTheory.StringNet
