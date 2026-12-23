import Canon.Lemmas.LanglandsTheory.Hecke.TensorBaseChange

/-!
# Values around squares of parts

A square of maps of parts with transports on its sides gives a change of spaces, as the two
composite transports are joined by a cylinder, and the isomorphism of this change carries the
composite of the values through the left upper side to that through the right lower side.

## Main definitions and results

* `LanglandsTheory.Hecke.PartSquare`: squares of parts with transports, with
  `LanglandsTheory.Hecke.partSquare`.
* `LanglandsTheory.Hecke.partsChange`: the family of changes of squares on one map of parts.
* `LanglandsTheory.Hecke.valueHom_square`: the values around a square.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Hecke

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {l : ℕ} {σ : ComposableArrows O l}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {x y : SubOperation π σ}

/-- A transport, along an equal map of parts. -/
def castTransport {f f' : x ⟶ y} (e : f = f') (T : PartTransport ω β f) : PartTransport ω β f' :=
  e ▸ T

/-- It has the same map of spaces. -/
theorem castTransport_target {f f' : x ⟶ y} (e : f = f') (T : PartTransport ω β f) :
    (castTransport e T).target = T.target := by
  subst e
  rfl

/-- It has the same arrow of sections. -/
theorem castTransport_valueHom {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    {f f' : x ⟶ y} (e : f = f') (T : PartTransport ω β f) :
    (castTransport e T).valueHom hs ≍ T.valueHom hs := by
  subst e
  rfl

/-- A square of parts on a map of parts with a transport: a part on each side with transports
along the other three maps, composites of them and a cylinder between these. -/
structure PartSquare {f : x ⟶ y} (T : PartTransport ω β f) where
  /-- The part under the source. -/
  left : SubOperation π σ
  /-- The part under the target. -/
  right : SubOperation π σ
  /-- The map to the part under the source. -/
  toLeft : x ⟶ left
  /-- The map below. -/
  push : left ⟶ right
  /-- The map to the part under the target. -/
  toRight : y ⟶ right
  /-- Its transport. -/
  leftTransport : PartTransport ω β toLeft
  /-- Its transport. -/
  pushTransport : PartTransport ω β push
  /-- Its transport. -/
  rightTransport : PartTransport ω β toRight
  /-- The transport through the part under the source. -/
  viaLeft : PartTransport ω β (toLeft ≫ push)
  /-- It is composite. -/
  viaLeft_isComposite : PartTransport.IsComposite leftTransport pushTransport viaLeft
  /-- The transport through the target. -/
  viaRight : PartTransport ω β (f ≫ toRight)
  /-- It is composite. -/
  viaRight_isComposite : PartTransport.IsComposite T rightTransport viaRight
  /-- The square commutes. -/
  comm : toLeft ≫ push = f ≫ toRight
  /-- The cylinder. -/
  cylinder : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ partSpace ω right
  /-- It joins the composite transports. -/
  isCylinder : PartTransport.IsCylinder (castTransport comm viaLeft) viaRight cylinder

/-- The square with chosen transports on a commutative square of parts. -/
def partSquare (hW : leftFibrations (lift ω β)) {f : x ⟶ y}
    (T : PartTransport ω β f) {x' z : SubOperation π σ} (a : x ⟶ x') (h : x' ⟶ z) (g : y ⟶ z)
    (e : a ≫ h = f ≫ g) : PartSquare T where
  left := x'
  right := z
  toLeft := a
  push := h
  toRight := g
  leftTransport := (exists_partTransport hW a).some
  pushTransport := (exists_partTransport hW h).some
  rightTransport := (exists_partTransport hW g).some
  viaLeft := (PartTransport.exists_isComposite hW _ _).choose
  viaLeft_isComposite := (PartTransport.exists_isComposite hW _ _).choose_spec
  viaRight := (PartTransport.exists_isComposite hW _ _).choose
  viaRight_isComposite := (PartTransport.exists_isComposite hW _ _).choose_spec
  comm := e
  cylinder := (PartTransport.exists_cylinder hW _ _).choose
  isCylinder := (PartTransport.exists_cylinder hW _ _).choose_spec

variable {f : x ⟶ y} {T : PartTransport ω β f} {n : ℕ} (S : Fin n → PartSquare T)

variable (T) in
/-- The family of changes of spaces of squares on one map of parts. -/
def partsChange : ChangeFamily (partSpace.base ω β x) (partSpace.base ω β y) n where
  src i := partSpace ω (S i).left
  srcBase i := partSpace.base ω β (S i).left
  tgt i := partSpace ω (S i).right
  tgtBase i := partSpace.base ω β (S i).right
  base := T.target
  base_over := T.target_base
  left i := (S i).leftTransport.target
  left_over i := (S i).leftTransport.target_base
  push i := (S i).pushTransport.target
  push_over i := (S i).pushTransport.target_base
  right i := (S i).rightTransport.target
  right_over i := (S i).rightTransport.target_base
  path i := (S i).cylinder
  path_over i := (S i).isCylinder.2.2.1
  ι₀_path i := (S i).isCylinder.1.trans
    ((castTransport_target _ _).trans (S i).viaLeft_isComposite.1)
  ι₁_path i := (S i).isCylinder.2.1.trans (S i).viaRight_isComposite.1

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p) {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s)

/-- **The values around a square** correspond under the isomorphism of its change. -/
theorem valueHom_square (i : Fin n) :
    ((S i).leftTransport.valueHom hs ≫
        ((S i).leftTransport.pullFunctor p).map ((S i).pushTransport.valueHom hs)) ≫
          (partsChange T S).compare hp i (valueObj hs (S i).right) =
      T.valueHom hs ≫ (T.pullFunctor p).map ((S i).rightTransport.valueHom hs) := by
  obtain ⟨e, e₀, e₁⟩ := (S i).isCylinder.exists_valueEdge hs
  have := isEquivalence_sectionsFunctor_fst hp (partSpace.base ω β x)
  let Θ : (sectionsFunctor p (fst (partSpace ω x) Δ[1])
      (rfl : fst _ _ ≫ partSpace.base ω β x = _)).obj (valueObj hs x) ⟶
        (sectionsFunctor p (S i).cylinder (S i).isCylinder.2.2.1).obj
          (valueObj hs (S i).right) :=
    HomotopyCategory.homMk e.toTruncated
  have hX : (sectionsFunctor p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _)).obj
      ((sectionsFunctor p (fst (partSpace ω x) Δ[1])
        (rfl : fst _ _ ≫ partSpace.base ω β x = _)).obj (valueObj hs x)) = valueObj hs x :=
    mapHomotopyCategory_obj_obj_mk (sectionsPullback p (fst (partSpace ω x) Δ[1]) rfl)
      (sectionsPullback p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _))
      ((e.map _).src_eq.symm.trans ((congrArg _ e₀).trans
        ((castTransport (S i).comm (S i).viaLeft).valueEdge hs).src_eq))
  refine comp_factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl)
    (sectionsFunctor p ((partsChange T S).path i) ((partsChange T S).path_over i))
    (sectionsFunctor_fst_ends p _) ((partsChange T S).path_comp_left p i)
    ((partsChange T S).path_comp_right p i) _ ((partsChange T S).iso_def hp i) Θ hX ?_ ?_
  · exact ((S i).viaLeft_isComposite.valueHom_comp hs).symm.trans
      ((castTransport_valueHom hs (S i).comm _).symm.trans
        (homMk_heq_of_edge_eq (sectionsPullback p ι₀ _) e _ e₀))
  · exact ((S i).viaRight_isComposite.valueHom_comp hs).symm.trans
      (homMk_heq_of_edge_eq (sectionsPullback p ι₁ _) e _ e₁)

end LanglandsTheory.Hecke
