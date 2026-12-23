import Canon.Lemmas.LanglandsTheory.UnitAssociative.PartTriangles

/-!
# Values of a section of a family on correspondences at points

A section of the family on correspondences has a section on the points over the parts of every
chain, compatibly with restriction.  At a fixed point, moving the level of a part is an edge of the
points over the parts, and these moves compose; their values under a section are maps of tuples.

## Main definitions and results

* `LanglandsTheory.sectionAt`, `LanglandsTheory.sectionAt_restrict`: the sections on the chains;
* `LanglandsTheory.pointOf`: the point over a part of a point of the space;
* `LanglandsTheory.moveEdge`: the edge moving the level at a point;
* `LanglandsTheory.nonempty_compStruct_moveEdge`: moves at one point compose.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory InfinityCat

namespace LanglandsTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {n m : ℕ}

section Section

variable {B E : SSet.{u + 1}} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}}
  (F : nerve O ⟶ correspondenceFamily ω β p) (hF : F ≫ correspondenceFamily.proj ω β p = 𝟙 _)

include hF in
/-- A section has a section on the parts of each chain. -/
theorem exists_sectionAt (σ : ComposableArrows O n) :
    ∃ s, F.app (op ⦋n⦌) σ = ⟨σ, s⟩ := by
  obtain ⟨σ', s, hx⟩ : ∃ σ' s, F.app (op ⦋n⦌) σ = ⟨σ', s⟩ :=
    ⟨(F.app (op ⦋n⦌) σ).1, (F.app (op ⦋n⦌) σ).2, rfl⟩
  have h : (F.app (op ⦋n⦌) σ).1 = σ := by
    refine ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋n⦌)) ?_
  obtain rfl : σ' = σ := (congrArg Sigma.fst hx).symm.trans h
  exact ⟨s, hx⟩

/-- The section on the points over the parts of a chain. -/
def sectionAt (σ : ComposableArrows O n) : partPoints ω σ ⟶ E :=
  (exists_sectionAt F hF σ).choose.1

/-- It is a section. -/
theorem isCorrespondenceSection_sectionAt (σ : ComposableArrows O n) :
    IsCorrespondenceSection ω β p σ (sectionAt F hF σ) :=
  (exists_sectionAt F hF σ).choose.2

/-- It restricts to the sections on the restricted chains. -/
theorem sectionAt_restrict (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω σ τ ≫ sectionAt F hF σ =
      sectionAt F hF (σ.whiskerLeft τ.monotone.functor) := by
  have h₁ := (exists_sectionAt F hF (σ.whiskerLeft τ.monotone.functor)).choose_spec
  have h₂ := (exists_sectionAt F hF σ).choose_spec
  have h := h₁.symm.trans ((NatTrans.naturality_apply F
    (SimplexCategory.mkHom τ).op (σ : (nerve O).obj (op ⦋n⦌))).trans (congrArg _ h₂))
  exact (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).symm

end Section

variable (π) in
/-- The part of an interval at a level with a given output. -/
abbrev partAtLevel (σ : ComposableArrows O n) {i l j : Fin (n + 1)} (hil : i ≤ l) (hlj : l ≤ j)
    (r : Fin (π.obj (σ.obj j)).card) : SubOperation π σ :=
  ⟨i, l, j, hil, hlj, r⟩

variable (σ : ComposableArrows O n) {i l l' j : Fin (n + 1)} (hil : i ≤ l) (hll : l ≤ l')
  (hlj : l' ≤ j) (r : Fin (π.obj (σ.obj j)).card)

/-- Moving the level forward. -/
def moveHom : partAtLevel π σ hil (hll.trans hlj) r ⟶ partAtLevel π σ (hil.trans hll) hlj r :=
  ⟨le_rfl, hll, le_rfl, by
    rw [show σ.map (homOfLE (le_refl j)) = 𝟙 _ from σ.map_id _, positionMap_id]⟩

/-- Moving the level does not change the operation. -/
theorem toOperation_moveHom :
    (SubOperation.toOperation σ).map (moveHom σ hil hll hlj r) = eqToHom rfl :=
  Operation.Hom.ext (σ.map_id _) (σ.map_id _)

variable {σ}

/-- The point over a part of a point of the space over its operation. -/
def pointOf (x : SubOperation π σ) (a : W _⦋0⦌)
    (h : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj x)) :
    PartPoint ω σ x :=
  (exists_partPoint x a h).choose

/-- It lies over the point. -/
@[simp] theorem val_pointOf (x : SubOperation π σ) (a : W _⦋0⦌)
    (h : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj x)) :
    (pointOf x a h).val = a :=
  (exists_partPoint x a h).choose_spec

variable (a : W _⦋0⦌)
  (ha : ω.app _ a = ComposableArrows.mk₀
    ((SubOperation.toOperation σ).obj (partAtLevel π σ hil (hll.trans hlj) r)))

/-- At a fixed point, moving the level is an edge of the points over the parts. -/
theorem exists_moveEdge :
    ∃ e : SSet.Edge (pointOf (partAtLevel π σ hil (hll.trans hlj) r) a ha).point
        (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha).point,
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
          ComposableArrows.mk₁ (moveHom σ hil hll hlj r) ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge = W.σ 0 a :=
  exists_edge (moveHom σ hil hll hlj r) _ ((ω_σ₀ a ha).trans
    (congrArg ComposableArrows.mk₁ ((toOperation_moveHom σ hil hll hlj r).trans rfl).symm))
    (pointOf _ a ha) (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha)
    ((SSet.δ_comp_σ_succ_apply (S := W) (n := 0) 0 a).trans (val_pointOf _ a ha).symm)
    ((SSet.δ_comp_σ_self_apply (S := W) (n := 0) 0 a).trans
      (val_pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha).symm)

/-- The edge moving the level at a point. -/
def moveEdge : SSet.Edge (pointOf (partAtLevel π σ hil (hll.trans hlj) r) a ha).point
    (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha).point :=
  (exists_moveEdge hil hll hlj r a ha).choose

/-- The move is a degenerate edge of the space. -/
theorem snd_moveEdge :
    (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _
      (moveEdge hil hll hlj r a ha).edge = W.σ 0 a :=
  (exists_moveEdge hil hll hlj r a ha).choose_spec.2

/-- The move is over the map of parts that moves the level. -/
theorem fst_moveEdge :
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _
      (moveEdge hil hll hlj r a ha).edge = ComposableArrows.mk₁ (moveHom σ hil hll hlj r) :=
  (exists_moveEdge hil hll hlj r a ha).choose_spec.1

/-- Moves at one point compose. -/
theorem nonempty_compStruct_moveEdge {l'' : Fin (n + 1)} (hlj' : l' ≤ l'') (hj : l'' ≤ j)
    (ha' : ω.app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation σ).obj (partAtLevel π σ hil ((hll.trans hlj').trans hj) r))) :
    Nonempty (SSet.Edge.CompStruct (moveEdge hil hll (hlj'.trans hj) r a ha')
      (moveEdge (hil.trans hll) hlj' hj r a ha') (moveEdge hil (hll.trans hlj') hj r a ha')) := by
  let A := (SubOperation.toOperation σ).obj (partAtLevel π σ hil ((hll.trans hlj').trans hj) r)
  have hmove : ∀ {p q : Fin (n + 1)} (hip : i ≤ p) (hpq : p ≤ q) (hqj : q ≤ j),
      (SubOperation.toOperation σ).map (moveHom σ hip hpq hqj r) = 𝟙 A :=
    fun hip hpq hqj => (toOperation_moveHom σ hip hpq hqj r).trans rfl
  refine nonempty_compStruct (moveHom σ hil hll (hlj'.trans hj) r)
    (moveHom σ (hil.trans hll) hlj' hj r) (W.σ 0 (W.σ 0 a)) ?_ (fst_moveEdge ..) (fst_moveEdge ..)
    ((fst_moveEdge ..).trans
      (congrArg ComposableArrows.mk₁ (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)))
    ?_ ?_ ?_
  · exact (SSet.σ_naturality_apply ω (0 : Fin 2) (W.σ 0 a)).trans ((congrArg _ (ω_σ₀ a ha')).trans
      ((σ₀_mk₁ (rfl : A = A) (𝟙 A)).trans
        (congrArg₂ (fun u v => ComposableArrows.mk₂ (X₀ := A) (X₁ := A) (X₂ := A) u v)
          (hmove hil hll (hlj'.trans hj)) (hmove (hil.trans hll) hlj' hj)).symm))
  · exact ((SSet.δ_comp_σ_of_gt_apply (S := W) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
      (W.σ 0 a)).trans (congrArg _ (SSet.δ_comp_σ_succ_apply (S := W) (n := 0) 0 a))).trans
        (snd_moveEdge ..).symm
  · exact (SSet.δ_comp_σ_self_apply (S := W) (0 : Fin 2) (W.σ 0 a)).trans (snd_moveEdge ..).symm
  · exact (SSet.δ_comp_σ_succ_apply (S := W) (0 : Fin 2) (W.σ 0 a)).trans (snd_moveEdge ..).symm

end LanglandsTheory

end
