import Canon.Lemmas.InfinityCat.ConeRestriction
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.UnderVertex.Basic
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Arrows out of a vertex over a limit cone

Let `c : nerve P◁ ⟶ X` be a cone whose boundaries of joins all fill.  A boundary of a join of
dimension `m` in the arrows out of a vertex `t` over a join in `X` is a boundary of a join of
dimension `m + 1` in `X` with `t` as its first cone vertex, so it fills.  Hence the projection
from the arrows out of `t` is local along `P ⊆ P◁` over `c`: the maps out of `t` into the cone
point are the compatible families of maps into its base.

See more: Lurie, *Higher topos theory*, §1.2.13 and §4.2.4.

## Main results

* `InfinityCat.ConeCylinder.exists_join_lift`
* `InfinityCat.ConeCylinder.isLocalAlong_forget_of_isLimitCone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.ConeCylinder

variable {P : Type u} [Category.{u} P] {m : ℕ}

variable (P m) in
/-- The functor lowering the levels after the first by one. -/
def lowerFunctor : WithInitial P × Fin (m + 2) ⥤ WithInitial P × Fin (m + 1) :=
  (𝟭 _).prod (Fin.predAbove_right_monotone (0 : Fin (m + 1))).functor

variable (P m) in
/-- The functor raising all levels by one. -/
def raiseFunctor : WithInitial P × Fin (m + 1) ⥤ WithInitial P × Fin (m + 2) :=
  (𝟭 _).prod (Fin.strictMono_succ (n := m + 1)).monotone.functor

/-- Lowering undoes raising. -/
theorem raiseFunctor_comp_lowerFunctor : raiseFunctor P m ⋙ lowerFunctor P m = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.refl _

variable (P m) in
/-- Lowering, on joins. -/
def lowerJoin : (join P (m + 1) : SSet.{u}) ⟶ (join P m : SSet.{u}) :=
  Subcomplex.lift ((join P (m + 1)).ι ≫ nerveMap (lowerFunctor P m)) (by
    rintro d _ ⟨x, rfl⟩ i hi
    show Fin.predAbove 0 ((x.1 : ComposableArrows _ _).obj i).2 = _
    rw [x.2 i hi]
    exact Fin.ext (by simp [Fin.predAbove, Fin.lt_def]))

variable (P m) in
/-- Raising, on joins. -/
def raiseJoin : (join P m : SSet.{u}) ⟶ (join P (m + 1) : SSet.{u}) :=
  Subcomplex.lift ((join P m).ι ≫ nerveMap (raiseFunctor P m)) (by
    rintro d _ ⟨x, rfl⟩ i hi
    exact (congrArg Fin.succ (x.2 i hi)).trans (Fin.succ_last m))

/-- Lowering undoes raising, on joins. -/
theorem raiseJoin_comp_lowerJoin : raiseJoin P m ≫ lowerJoin P m = 𝟙 _ := by
  ext d x
  refine Subtype.ext ?_
  show (x.1 : ComposableArrows _ _) ⋙ raiseFunctor P m ⋙ lowerFunctor P m = x.1
  rw [raiseFunctor_comp_lowerFunctor]
  exact Functor.comp_id _

/-- The position lies at the cone point of the first level. -/
def AtStart {d : SimplexCategory} (x : (join P (m + 1) : SSet.{u}).obj (op d))
    (i : Fin (d.len + 1)) : Prop :=
  (x.1 : ComposableArrows _ _).obj i = (.star, 0)

variable {d d' : SimplexCategory} {x : (join P (m + 1) : SSet.{u}).obj (op d)}

/-- The positions at the start come first. -/
theorem AtStart.of_le {i j : Fin (d.len + 1)} (hij : i ≤ j) (hj : AtStart x j) : AtStart x i :=
  Prod.ext (fst_eq_star _ hij (congrArg Prod.fst hj))
    (le_antisymm ((level_mono _ hij).trans (congrArg Prod.snd hj).le) (Fin.zero_le _))

/-- An endomorphism of positions onto those after the start, fixing them. -/
def IsAfterStart (x : (join P (m + 1) : SSet.{u}).obj (op d)) (ρ : d ⟶ d) : Prop :=
  (∀ i, ¬ AtStart x (ρ.toOrderHom i)) ∧ ∀ i, ¬ AtStart x i → ρ.toOrderHom i = i

/-- A chain that leaves the start can be moved after it. -/
theorem exists_isAfterStart (h : ∃ i, ¬ AtStart x i) : ∃ ρ, IsAfterStart x ρ := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  let s := Finset.univ.filter fun i => ¬ AtStart x i
  have hs : s.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨SimplexCategory.Hom.mk ⟨fun i => max i (s.min' hs),
    fun a b hab => max_le_max hab le_rfl⟩, fun i hi => ?_, fun i hi => ?_⟩
  · exact (Finset.mem_filter.1 (s.min'_mem hs)).2 (AtStart.of_le (le_max_right _ _) hi)
  · exact max_eq_left (s.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))

open scoped Classical in
/-- The map sending the positions at the start to a new first vertex. -/
def collapseStart (x : (join P (m + 1) : SSet.{u}).obj (op d)) : d ⟶ ⦋d.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i => if AtStart x i then 0 else i.succ
      monotone' := fun i j hij => by
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (hj.of_le hij) hi
        · exact Fin.succ_le_succ_iff.2 hij }

/-- The new vertex is the image of the start. -/
theorem collapseStart_apply_of_atStart {i : Fin (d.len + 1)} (h : AtStart x i) :
    (collapseStart x).toOrderHom i = 0 := by
  classical exact if_pos h

/-- The other positions move up by one. -/
theorem collapseStart_apply_of_not_atStart {i : Fin (d.len + 1)} (h : ¬ AtStart x i) :
    (collapseStart x).toOrderHom i = i.succ := by
  classical exact if_neg h

/-- A chain after the start that misses a later level at the cone point lowers into the
boundary. -/
theorem lowerJoin_mem_joinBoundary (y : (join P (m + 1) : SSet.{u}).obj (op d))
    (h₀ : ∀ i, ¬ AtStart y i) (l : Fin (m + 1))
    (hl : ∀ i, (y.1 : ComposableArrows _ _).obj i ≠ (.star, l.succ)) :
    (lowerJoin P m).app _ y ∈ (joinBoundary P m).obj (op d) := by
  refine ⟨l, fun i hi => ?_⟩
  have h₁ : ((y.1 : ComposableArrows _ _).obj i).1 = .star := congrArg Prod.fst hi
  have h₂ : Fin.predAbove 0 ((y.1 : ComposableArrows _ _).obj i).2 = l := congrArg Prod.snd hi
  rcases Fin.eq_zero_or_eq_succ ((y.1 : ComposableArrows _ _).obj i).2 with h | ⟨k, h⟩
  · exact h₀ i (Prod.ext h₁ h)
  · rw [h, Fin.predAbove_zero_succ] at h₂
    exact hl i (Prod.ext h₁ (h.trans (congrArg Fin.succ h₂)))

/-- The part after the start of a chain in the boundary that meets the start. -/
theorem lowerJoin_map_mem (hx : x ∈ (joinBoundary P (m + 1)).obj (op d)) (hs : ∃ i, AtStart x i)
    (ψ : d' ⟶ d) (hψ : ∀ i, ¬ AtStart x (ψ.toOrderHom i)) :
    (lowerJoin P m).app _ ((join P (m + 1) : SSet.{u}).map ψ.op x) ∈
      (joinBoundary P m).obj (op d') := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨i, hi⟩ := hs
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (fun h : l = 0 => hl i (hi.trans (by rw [h])))
  exact lowerJoin_mem_joinBoundary _ hψ l fun i => hl _

variable {X : SSet.{u}} {t : X _⦋0⦌}
variable (σ : (joinBoundary P m : SSet.{u}) ⟶ underVertex t) (τ : (join P m : SSet.{u}) ⟶ X)

/-- The simplex of the part after the start, moved along a map into it. -/
def afterStartValue (hx : x ∈ (joinBoundary P (m + 1)).obj (op d)) (hs : ∃ i, AtStart x i)
    (ψ : d' ⟶ d) (hψ : ∀ i, ¬ AtStart x (ψ.toOrderHom i)) : X.obj (op ⦋d'.len + 1⦌) :=
  (σ.app (op d') ⟨_, lowerJoin_map_mem hx hs ψ hψ⟩).1

/-- The simplices of the part after the start are compatible. -/
theorem map_cons_afterStartValue {e : SimplexCategory}
    (hx : x ∈ (joinBoundary P (m + 1)).obj (op d)) (hs : ∃ i, AtStart x i) (ψ : d' ⟶ d)
    (hψ : ∀ i, ¬ AtStart x (ψ.toOrderHom i)) (φ : e ⟶ d') :
    X.map (underVertex.cons φ).op (afterStartValue σ hx hs ψ hψ) =
      afterStartValue σ hx hs (φ ≫ ψ) fun _ => hψ _ :=
  (congrArg Subtype.val (NatTrans.naturality_apply σ φ.op ⟨_, lowerJoin_map_mem hx hs ψ hψ⟩)).symm.trans
    (congrArg (fun z => (σ.app (op e) z).1) (Subtype.ext
      ((NatTrans.naturality_apply (lowerJoin P m) φ.op _).symm.trans
        (congrArg ((lowerJoin P m).app (op e))
          (Functor.map_comp_apply (join P (m + 1) : SSet.{u}) ψ.op φ.op x).symm))))

open scoped Classical in
/-- The value on a chain in the boundary one dimension up. -/
def startValue (x : (joinBoundary P (m + 1) : SSet.{u}).obj (op d)) : X.obj (op d) :=
  if hs : ∃ i, AtStart x.1 i then
    if h : ∃ i, ¬ AtStart x.1 i then
      X.map (collapseStart x.1).op (afterStartValue σ x.2 hs _ (exists_isAfterStart h).choose_spec.1)
    else X.map (SimplexCategory.const d ⦋0⦌ 0).op t
  else τ.app _ ((lowerJoin P m).app _ x.1)

/-- The value away from the start. -/
theorem startValue_of_forall_not (x : (joinBoundary P (m + 1) : SSet.{u}).obj (op d))
    (h : ∀ i, ¬ AtStart x.1 i) :
    startValue σ τ x = τ.app _ ((lowerJoin P m).app _ x.1) :=
  dif_neg (by simpa using h)

/-- The value at the start. -/
theorem startValue_of_forall (x : (joinBoundary P (m + 1) : SSet.{u}).obj (op d))
    (h : ∀ i, AtStart x.1 i) :
    startValue σ τ x = X.map (SimplexCategory.const d ⦋0⦌ 0).op t := by
  rw [startValue, dif_pos ⟨0, h 0⟩, dif_neg (by simpa using h)]

/-- The value on a chain that leaves the start. -/
theorem startValue_of_isAfterStart (x : (joinBoundary P (m + 1) : SSet.{u}).obj (op d))
    (hs : ∃ i, AtStart x.1 i) (ψ : d ⟶ d) (hψ : IsAfterStart x.1 ψ) :
    startValue σ τ x = X.map (collapseStart x.1).op (afterStartValue σ x.2 hs ψ hψ.1) := by
  have h : ∃ i, ¬ AtStart x.1 i := ⟨_, hψ.1 0⟩
  rw [startValue, dif_pos hs, dif_pos h]
  have hρ := (exists_isAfterStart h).choose_spec
  have e : afterStartValue σ x.2 hs ψ hψ.1 = X.map (underVertex.cons ψ).op
      (afterStartValue σ x.2 hs _ hρ.1) := by
    rw [map_cons_afterStartValue]
    congr 1
    ext i : 3
    exact (hρ.2 _ (hψ.1 i)).symm
  rw [e, ← Functor.map_comp_apply, ← op_comp]
  refine congrArg (fun k => X.map (Quiver.Hom.op k) (afterStartValue σ x.2 hs _ hρ.1)) ?_
  ext i : 3
  show _ = (underVertex.cons ψ).toOrderHom ((collapseStart x.1).toOrderHom i)
  by_cases hi : AtStart x.1 i
  · rw [collapseStart_apply_of_atStart hi, underVertex.cons_zero]
  · rw [collapseStart_apply_of_not_atStart hi, underVertex.cons_succ, hψ.2 i hi]

variable (hστ : σ ≫ underVertex.forget t = (joinBoundary P m).ι ≫ τ)

include hστ in
/-- The values are compatible. -/
theorem startValue_map (x : (joinBoundary P (m + 1) : SSet.{u}).obj (op d)) (φ : d' ⟶ d) :
    startValue σ τ ((joinBoundary P (m + 1) : SSet.{u}).map φ.op x) =
      X.map φ.op (startValue σ τ x) := by
  set x' := (joinBoundary P (m + 1) : SSet.{u}).map φ.op x
  have hiff : ∀ i, AtStart x'.1 i ↔ AtStart x.1 (φ.toOrderHom i) := fun i => Iff.rfl
  by_cases hs : ∃ i, AtStart x.1 i
  swap
  · rw [not_exists] at hs
    rw [startValue_of_forall_not σ τ x hs, startValue_of_forall_not σ τ x' fun i => hs _,
      ← NatTrans.naturality_apply τ φ.op]
    exact congrArg (τ.app _) (NatTrans.naturality_apply (lowerJoin P m) φ.op x.1)
  by_cases h : ∀ i, AtStart x.1 i
  · rw [startValue_of_forall σ τ x h, startValue_of_forall σ τ x' fun i => h _,
      ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun k => X.map (Quiver.Hom.op k) t)
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [not_forall] at h
  obtain ⟨ρ, hρ⟩ := exists_isAfterStart h
  rw [startValue_of_isAfterStart σ τ x hs ρ hρ, ← Functor.map_comp_apply, ← op_comp]
  by_cases h' : ∃ i, ¬ AtStart x'.1 i
  swap
  · rw [not_exists] at h'
    have hall : ∀ i, AtStart x'.1 i := fun i => not_not.1 (h' i)
    rw [startValue_of_forall σ τ x' hall]
    conv_lhs => rw [← (σ.app (op d) ⟨_, lowerJoin_map_mem x.2 hs ρ hρ.1⟩).2,
      ← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun k => X.map (Quiver.Hom.op k) (afterStartValue σ x.2 hs ρ hρ.1)) ?_
    ext i : 3
    exact (collapseStart_apply_of_atStart ((hiff i).1 (hall i))).symm
  obtain ⟨ρ', hρ'⟩ := exists_isAfterStart h'
  have hψ : ∀ i, ¬ AtStart x.1 ((ρ' ≫ φ).toOrderHom i) := fun i => (hiff _).not.1 (hρ'.1 i)
  have hfix : (ρ' ≫ φ) ≫ ρ = ρ' ≫ φ := by
    ext i : 3
    exact hρ.2 _ (hψ i)
  by_cases hs' : ∃ i, AtStart x'.1 i
  · rw [startValue_of_isAfterStart σ τ x' hs' ρ' hρ']
    have e : afterStartValue σ x'.2 hs' ρ' hρ'.1 =
        X.map (underVertex.cons (ρ' ≫ φ)).op (afterStartValue σ x.2 hs ρ hρ.1) := by
      rw [map_cons_afterStartValue]
      refine congrArg (fun z => (σ.app (op d') z).1)
        (Subtype.ext (congrArg ((lowerJoin P m).app (op d')) ?_))
      rw [hfix, op_comp, Functor.map_comp_apply]
      rfl
    rw [e, ← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun k => X.map (Quiver.Hom.op k) (afterStartValue σ x.2 hs ρ hρ.1)) ?_
    ext i : 3
    show (underVertex.cons (ρ' ≫ φ)).toOrderHom ((collapseStart x'.1).toOrderHom i) =
      (collapseStart x.1).toOrderHom (φ.toOrderHom i)
    by_cases hi : AtStart x'.1 i
    · rw [collapseStart_apply_of_atStart hi, underVertex.cons_zero,
        collapseStart_apply_of_atStart ((hiff i).1 hi)]
    · rw [collapseStart_apply_of_not_atStart hi, underVertex.cons_succ,
        collapseStart_apply_of_not_atStart ((hiff i).not.1 hi)]
      exact congrArg Fin.succ (congrArg φ.toOrderHom (hρ'.2 i hi))
  · rw [not_exists] at hs'
    rw [startValue_of_forall_not σ τ x' hs']
    have hφ : φ ≫ ρ = φ := by
      ext i : 3
      exact hρ.2 _ ((hiff i).not.1 (hs' i))
    have hk : φ ≫ collapseStart x.1 = φ ≫ underVertex.tailFace d := by
      ext i : 3
      exact collapseStart_apply_of_not_atStart ((hiff i).not.1 (hs' i))
    rw [hk, op_comp, Functor.map_comp_apply]
    refine Eq.trans ?_ (congrArg (X.map φ.op) (ConcreteCategory.congr_hom
      (NatTrans.congr_app hστ (op d)) ⟨_, lowerJoin_map_mem x.2 hs ρ hρ.1⟩).symm)
    refine Eq.trans (congrArg (τ.app _) ?_) (NatTrans.naturality_apply τ φ.op _)
    refine Eq.trans ?_ (NatTrans.naturality_apply (lowerJoin P m) φ.op _)
    refine congrArg ((lowerJoin P m).app (op d')) ?_
    rw [← Functor.map_comp_apply, ← op_comp, hφ]
    rfl

/-- The boundary one dimension up with `t` as first cone vertex. -/
def startMap : (joinBoundary P (m + 1) : SSet.{u}) ⟶ X where
  app d := ↾fun x => startValue σ τ (d := d.unop) x
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x => startValue_map σ τ hστ x φ.unop

variable (P m) in
/-- The morphism from the start to a chain raised by one. -/
def fromStart (a : WithInitial P × Fin (m + 1)) :
    ((WithInitial.star, 0) : WithInitial P × Fin (m + 2)) ⟶ (raiseFunctor P m).obj a :=
  (WithInitial.starInitial.to a.1, homOfLE (Fin.zero_le _))

/-- A chain of the join with the start put first. -/
def prependStart (y : (join P m : SSet.{u}).obj (op d)) :
    (join P (m + 1) : SSet.{u}).obj (op ⦋d.len + 1⦌) :=
  ⟨ComposableArrows.precomp
    (((raiseJoin P m).app _ y).1 : ComposableArrows (WithInitial P × Fin (m + 2)) d.len)
    (fromStart P m ((y.1 : ComposableArrows (WithInitial P × Fin (m + 1)) d.len).obj 0)), by
    intro i hi
    induction i using Fin.cases with
    | zero => exact absurd rfl hi
    | succ i => exact ((raiseJoin P m).app _ y).2 i hi⟩

/-- The chain after the start. -/
theorem map_tailFace_prependStart (y : (join P m : SSet.{u}).obj (op d)) :
    (join P (m + 1) : SSet.{u}).map (underVertex.tailFace d).op (prependStart y) =
      (raiseJoin P m).app _ y :=
  Subtype.ext (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.refl _)

/-- Putting the start first is natural. -/
theorem map_cons_prependStart (y : (join P m : SSet.{u}).obj (op d)) (φ : d' ⟶ d) :
    (join P (m + 1) : SSet.{u}).map (underVertex.cons φ).op (prependStart y) =
      prependStart ((join P m : SSet.{u}).map φ.op y) := by
  refine Subtype.ext (CategoryTheory.Functor.hext
    (fun i => by induction i using Fin.cases <;> rfl) fun i j f => ?_)
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases <;>
      exact heq_of_eq (Prod.ext (WithInitial.starInitial.hom_ext _ _) (Subsingleton.elim _ _))
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd (leOfHom f) (not_le.2 (Fin.succ_pos i))
    | succ j => exact HEq.refl _

/-- The start as a vertex. -/
theorem map_const_prependStart (y : (join P m : SSet.{u}).obj (op d)) (i : Fin 1) :
    AtStart ((join P (m + 1) : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d.len + 1⦌ 0).op
      (prependStart y)) i :=
  rfl

omit σ τ in
/-- A raised chain does not meet the start. -/
theorem not_atStart_raiseJoin (y : (join P m : SSet.{u}).obj (op d)) (i : Fin (d.len + 1)) :
    ¬ AtStart ((raiseJoin P m).app _ y) i :=
  fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h)

/-- A chain that avoids the start lies in the boundary. -/
theorem mem_joinBoundary_of_forall_not (h : ∀ i, ¬ AtStart x i) :
    x ∈ (joinBoundary P (m + 1)).obj (op d) :=
  ⟨0, h⟩

/-- A boundary of a join in the arrows out of a vertex over a join that ends in a limit cone
fills. -/
theorem exists_join_lift {c : nerve (WithInitial P) ⟶ X}
    (hc : IsLimitCone (stdSimplex.isTerminalObj₀.from X) c)
    (σ : (joinBoundary P m : SSet.{u}) ⟶ underVertex t) (τ : (join P m : SSet.{u}) ⟶ X)
    (hστ : σ ≫ underVertex.forget t = (joinBoundary P m).ι ≫ τ)
    (hτ : Subcomplex.lift _ (range_lastSlice_le_join P m) ≫ τ = c) :
    ∃ F : (join P m : SSet.{u}) ⟶ underVertex t,
      (joinBoundary P m).ι ≫ F = σ ∧ F ≫ underVertex.forget t = τ := by
  obtain ⟨G, hG, -⟩ := hc m (startMap σ τ hστ) (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      ext d a
      refine (startValue_of_forall_not σ τ _ fun i hi => ?_).trans ?_
      · exact Fin.succ_ne_zero (Fin.last m) ((Fin.succ_last m).trans (congrArg Prod.snd hi))
      · refine Eq.trans (congrArg (τ.app d) (Subtype.ext ?_))
          (ConcreteCategory.congr_hom (NatTrans.congr_app hτ d) a)
        exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.refl _)
  have hGv : ∀ {e : SimplexCategory} (z : (join P (m + 1) : SSet.{u}).obj (op e))
      (hz : z ∈ (joinBoundary P (m + 1)).obj (op e)),
      G.app _ z = startValue σ τ ⟨z, hz⟩ := fun z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG _) ⟨z, hz⟩
  have hfirst : ∀ {e : SimplexCategory} (y : (join P m : SSet.{u}).obj (op e)),
      X.map (SimplexCategory.const ⦋0⦌ ⦋e.len + 1⦌ 0).op (G.app _ (prependStart y)) = t := by
    intro e y
    rw [← NatTrans.naturality_apply G]
    refine (hGv _ ?_).trans ?_
    · exact ⟨1, fun i hi => Fin.zero_ne_one
        ((congrArg Prod.snd (map_const_prependStart y i)).symm.trans (congrArg Prod.snd hi))⟩
    refine (startValue_of_forall (d := ⦋0⦌) σ τ _ (map_const_prependStart y)).trans ?_
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
    exact X.map_id_apply _ _
  let F : (join P m : SSet.{u}) ⟶ underVertex t :=
    { app := fun e => ↾fun y => ⟨G.app _ (prependStart (d := e.unop) y), hfirst y⟩
      naturality := fun e e' φ => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (by
        show G.app _ (prependStart _) = X.map (underVertex.cons φ.unop).op (G.app _ (prependStart y))
        rw [← NatTrans.naturality_apply G, map_cons_prependStart]
        rfl) }
  refine ⟨F, ?_, ?_⟩
  · ext ⟨e⟩ ⟨y, hy⟩
    induction e using SimplexCategory.rec with | _ n
    refine Subtype.ext ?_
    show G.app _ (prependStart y) = _
    have hs : ∀ i, AtStart (prependStart y) i ↔ i = 0 := by
      intro i
      induction i using Fin.cases with
      | zero => exact iff_of_true rfl rfl
      | succ i => exact iff_of_false (not_atStart_raiseJoin y i) (Fin.succ_ne_zero i)
    have hmem : prependStart y ∈ (joinBoundary P (m + 1)).obj (op ⦋n + 1⦌) := by
      obtain ⟨l, hl⟩ := hy
      refine ⟨l.succ, fun i hi => ?_⟩
      induction i using Fin.cases with
      | zero => exact Fin.succ_ne_zero l (congrArg Prod.snd hi).symm
      | succ i =>
        exact hl i (Prod.ext (congrArg Prod.fst hi :)
          (Fin.succ_injective _ (congrArg Prod.snd hi :)))
    let ψ : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ :=
      SimplexCategory.σ (0 : Fin (n + 1)) ≫ underVertex.tailFace ⦋n⦌
    have hψ : IsAfterStart (prependStart y) ψ := by
      refine ⟨fun i => ((hs _).not).2 (Fin.succ_ne_zero _), fun i hi => ?_⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 ((hs i).not.1 hi)
      exact congrArg Fin.succ (Fin.predAbove_zero_succ ..)
    have h0 : ∃ i, AtStart (prependStart y) i := ⟨0, (hs 0).2 rfl⟩
    refine (hGv _ hmem).trans ((startValue_of_isAfterStart σ τ _ h0 ψ hψ).trans ?_)
    have e₁ : afterStartValue σ hmem h0 ψ hψ.1 = X.map
        (underVertex.cons (SimplexCategory.σ (0 : Fin (n + 1)))).op (σ.app _ ⟨y, hy⟩).1 := by
      refine (congrArg (fun z => (σ.app _ z).1) (Subtype.ext ?_)).trans
        (congrArg Subtype.val (NatTrans.naturality_apply σ
          (SimplexCategory.σ (0 : Fin (n + 1))).op ⟨y, hy⟩))
      show (lowerJoin P m).app _ _ = (join P m : SSet.{u}).map _ y
      rw [op_comp, Functor.map_comp_apply, map_tailFace_prependStart,
        ← NatTrans.naturality_apply (raiseJoin P m)]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app raiseJoin_comp_lowerJoin _) _
    rw [e₁, ← Functor.map_comp_apply, ← op_comp,
      show collapseStart (prependStart y) ≫ underVertex.cons (SimplexCategory.σ 0) =
        𝟙 ⦋n + 1⦌ from ?_, op_id]
    · exact X.map_id_apply _ _
    ext i : 3
    show (underVertex.cons _).toOrderHom ((collapseStart _).toOrderHom i) = i
    induction i using Fin.cases with
    | zero => rw [collapseStart_apply_of_atStart ((hs 0).2 rfl)]; rfl
    | succ i =>
      rw [collapseStart_apply_of_not_atStart ((hs _).not.2 (Fin.succ_ne_zero i))]
      exact congrArg Fin.succ (Fin.predAbove_zero_succ ..)
  · ext e y
    show X.map (underVertex.tailFace e.unop).op (G.app _ (prependStart (d := e.unop) y)) = _
    rw [← NatTrans.naturality_apply G, map_tailFace_prependStart (d := e.unop),
      hGv _ (mem_joinBoundary_of_forall_not (not_atStart_raiseJoin (d := e.unop) y))]
    refine (startValue_of_forall_not (d := e.unop) σ τ _
      (not_atStart_raiseJoin (d := e.unop) y)).trans ?_
    exact congrArg (τ.app e)
      (ConcreteCategory.congr_hom (NatTrans.congr_app raiseJoin_comp_lowerJoin e) y)

variable [Quasicategory X]

/-- A map on the base of a cylinder over a limit cone extends over the cylinder. -/
theorem exists_cylinder_lift {c : nerve (WithInitial P) ⟶ X}
    (hc : IsLimitCone (stdSimplex.isTerminalObj₀.from X) c) (n : ℕ)
    (u₀ : (base P n : SSet.{u}) ⟶ underVertex t)
    (w : u₀ ≫ underVertex.forget t = (base P n).ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ c) :
    ∃ F : nerve (WithInitial P × Fin (n + 1)) ⟶ underVertex t,
      (base P n).ι ≫ F = u₀ ∧
        F ≫ underVertex.forget t = nerveMap (CategoryTheory.Prod.fst _ _) ≫ c := by
  obtain _ | m := n
  · have hb : ∀ {e} (x : (joinBoundary P 0 : SSet.{u}).obj e), x.1.1 ∈ (base P 0).obj e :=
      fun x => Or.inl fun i hi => by
        obtain ⟨l, hl⟩ := x.2
        exact hl i (Prod.ext hi (Subsingleton.elim (α := Fin 1) _ _))
    let σ : (joinBoundary P 0 : SSet.{u}) ⟶ underVertex t :=
      Subcomplex.lift ((joinBoundary P 0).ι ≫ (join P 0).ι) (by
        rintro e _ ⟨x, rfl⟩
        exact hb x) ≫ u₀
    obtain ⟨F, hF₁, hF₂⟩ := exists_join_lift hc σ
      ((join P 0).ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ c)
      (by rw [Category.assoc, w]; rfl) rfl
    have htop : ∀ e (x : (nerve (WithInitial P × Fin 1)).obj e), x ∈ (join P 0).obj e :=
      fun e x i _ => Subsingleton.elim (α := Fin 1) _ _
    refine ⟨Subcomplex.lift (𝟙 _) (fun e x _ => htop e x) ≫ F, ?_, ?_⟩
    · ext e ⟨x, hx⟩
      have hx' : ∃ l, ∀ i, (x : ComposableArrows _ _).obj i ≠ (WithInitial.star, l) :=
        base_le_punctured e hx
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hF₁ e) ⟨⟨x, htop e x⟩, hx'⟩
    · rw [Category.assoc, hF₂]
      rfl
  · have : InnerFibration (underVertex.forget t) :=
      (underVertex.leftFibrations_forget t).innerFibration
    refine exists_extension u₀ _ w fun n σ τ h₁ h₂ => exists_join_lift hc σ τ h₁ ?_
    have e := congrArg (lastSliceJoin P n ≫ ·) h₁
    change _ = lastSliceJoin P n ≫ (joinBoundary P (n + 1)).ι ≫ τ at e
    rw [← Category.assoc, h₂, Category.assoc, w] at e
    exact e.symm.trans rfl

/-- **The arrows out of a vertex are local along limit cones.** -/
theorem isLocalAlong_forget_of_isLimitCone {c : nerve (WithInitial P) ⟶ X}
    (hc : IsLimitCone (stdSimplex.isTerminalObj₀.from X) c) (t : X _⦋0⦌) :
    IsLocalAlong (Over.homMk (inclMap P) rfl : Over.mk (inclMap P ≫ c) ⟶ Over.mk c)
      (Over.mk (underVertex.forget t)) := by
  refine isLocalAlong_of_restricts (underVertex.leftFibrations_forget t)
    (LeftLocalization.restricts_of_boundary fun n =>
      LeftLocalization.hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_)
  change nerve (WithInitial P) ⊗ (∂Δ[n] : SSet.{u}) ⟶ underVertex t at u
  change nerve P ⊗ Δ[n] ⟶ underVertex t at v
  have : Mono (nerve (WithInitial P) ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun a b h =>
      Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
  have : Mono (inclMap P ▷ (Δ[n] : SSet.{u})) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun a b h =>
      Prod.ext ((mono_iff_injective ((inclMap P).app d)).1 inferInstance (congrArg Prod.fst h :))
        (congrArg Prod.snd h :)
  obtain ⟨G, hG₁, hG₂⟩ := exists_map_on_union (nerve (WithInitial P) ◁ ∂Δ[n].ι)
    (inclMap P ▷ Δ[n]) u v (by
      rintro d ⟨a, s⟩ ⟨a', s'⟩ h
      obtain rfl : a = (inclMap P).app d a' := (congrArg Prod.fst h :)
      obtain rfl : s.1 = s' := (congrArg Prod.snd h :)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app huv d)
        ((a', s) : (nerve P ⊗ (∂Δ[n] : SSet.{u})).obj d))
  let e : (base P n : SSet.{u}) ⟶ _ :=
    Subcomplex.lift ((base P n).ι ≫ (cylinderIso P n).inv) (by
      rintro d _ ⟨x, rfl⟩
      exact baseProd_le_union P n d ((congrArg (fun z => z ∈ (base P n).obj d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderIso P n).inv_hom_id d) x.1)).mpr
          x.2))
  have hw : (e ≫ G) ≫ underVertex.forget t =
      (base P n).ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ c := by
    have hG : G ≫ underVertex.forget t = Subcomplex.ι _ ≫ fst _ _ ≫ c := by
      ext d ⟨z, hz⟩
      rcases hz with ⟨⟨a, s⟩, rfl⟩ | ⟨⟨a, s⟩, rfl⟩
      · exact (congrArg ((underVertex.forget t).app d) (hG₁ d (a, s) _)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hu d)
            ((a, s) : (nerve (WithInitial P) ⊗ (∂Δ[n] : SSet.{u})).obj d))
      · exact (congrArg ((underVertex.forget t).app d) (hG₂ d (a, s) _)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hv d)
            ((a, s) : (nerve P ⊗ Δ[n] : SSet.{u}).obj d))
    rw [Category.assoc, hG]
    rfl
  obtain ⟨F, hF, hFc⟩ := exists_cylinder_lift hc n (e ≫ G) hw
  have hl : ∀ d (z : (nerve (WithInitial P) ⊗ Δ[n] : SSet.{u}).obj d)
      (hz : z ∈ (Subcomplex.range (nerve (WithInitial P) ◁ ∂Δ[n].ι) ⊔
        Subcomplex.range (inclMap P ▷ Δ[n])).obj d)
      (_ : (cylinderIso P n).hom.app d z ∈ (base P n).obj d),
      ((cylinderIso P n).hom ≫ F).app d z = G.app d ⟨z, hz⟩ := fun d z hz hb => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ⟨_, hb⟩).trans ?_
    exact congrArg (G.app d) (Subtype.ext (show
        ((cylinderIso P n).hom ≫ (cylinderIso P n).inv).app d z = z from
      ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderIso P n).hom_inv_id d) z))
  refine ⟨(cylinderIso P n).hom ≫ F, (congrArg ((cylinderIso P n).hom ≫ ·) hFc).trans rfl, ?_, ?_⟩
  · ext d ⟨a, s⟩
    refine (hl d _ (Or.inl ⟨(a, s), rfl⟩) (Or.inr ?_)).trans (hG₁ d (a, s) _)
    obtain ⟨l, hl⟩ := not_forall.1 s.2
    exact ⟨l, fun i hi => hl ⟨i, hi⟩⟩
  · ext d ⟨a, s⟩
    exact (hl d _ (Or.inr ⟨(a, s), rfl⟩) (Or.inl fun i h => by cases h)).trans (hG₂ d (a, s) _)

end InfinityCat.ConeCylinder

end
