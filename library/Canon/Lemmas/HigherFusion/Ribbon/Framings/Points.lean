import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Category
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibres
import Canon.Lemmas.HigherFusion.Ribbon.Framings.FromStraight
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightToFull
import Canon.Lemmas.HigherFusion.Ribbon.Strata.VertexIso

/-!
# Solidly framed manifolds as constructible bundles over the point

A constructible bundle over the point is its fibre.  There are no homotopies of frames in it, so it
is straightened, and its solid framing is that of the fibre.

## Main definitions

* `HigherFusion.ConstructibleBundle.ofFamily`: fibre bundles of solidly framed manifolds as
  constructible bundles over the point.
* `HigherFusion.WalledBundle.SolidChain.ofFamily`: the same as solidly framed bundles.

## Main results

* `HigherFusion.exists_straightToSolid_eq`
-/

open CategoryTheory Opposite Set
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube isSmooth_fst)
open Region (face lower cube_zero_eq)

variable {P : ParameterSpace} {n : ℕ}

namespace ConstructibleBundle

/-- The cube over the only stratum of the point has no coordinates. -/
theorem isEmpty_fin_zero (j : Fin (0 + 1)) : IsEmpty (Fin j) :=
  ⟨fun k => absurd (k.2.trans_le (Nat.lt_succ_iff.1 j.2)) (Nat.not_lt_zero _)⟩

/-- A fibre bundle of solidly framed manifolds with walls, as a family of constructible bundles over
the point. -/
def ofFamily (W : FramedFamily P) (hW : W.IsManifold univ) (hB : W.IsFibreBundle univ) :
    ConstructibleBundle P 0 where
  unzip _ := W.pull Prod.fst
  link _ _ _ := {w | (w.1, w.2.1) ∈ W.space}.indicator Prod.fst
  frame _ _ _ := {w | (w.1, w.2.1) ∈ W.space}.indicator 1
  isManifold j := by
    have h := hW.pull (isSmooth_fst (P := P) (Q := cube j))
    exact (congrArg _ (eq_univ_of_forall fun b k => (isEmpty_fin_zero j).elim k).symm).mp h
  isFibreBundle j := by
    have h := hB.pull (isSmooth_fst (P := P) (Q := cube j))
    exact (congrArg _ (eq_univ_of_forall fun b k => (isEmpty_fin_zero j).elim k).symm).mp h
  isFramedMap i j h := by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    have e : (Prod.map id (lower h) : (P.prod (cube i)).Point → _) = id :=
      funext fun b => Prod.ext rfl (cube_zero_eq _ _)
    have hf := FramedFamily.IsFramedMap.id (W.pull (Q' := P.prod (cube i)) Prod.fst)
      {b | b.2 ∈ face i i} fun w hw => hW.subset hw
    have hs : {w ∈ (W.pull (Q' := P.prod (cube i)) Prod.fst).space | w.2 ∈ {b | b.2 ∈ face i i}} =
        {w | (w.1, w.2.1) ∈ W.space} := sep_eq_self_iff_mem_true.2 fun w _ =>
      ⟨fun k => (isEmpty_fin_zero i).elim k, fun h => absurd h (lt_irrefl _)⟩
    rw [hs] at hf
    exact e ▸ hf
  refl j w hw := by
    rw [indicator_of_mem hw, indicator_of_mem hw]
    exact ⟨rfl, fun _ => rfl⟩
  trans i j k h h' w hw hi hj := by
    have hw' : (w.1, w.2.1, lower h' w.2.2) ∈
      {w : (P.prod (cube j)).Points W.dim | (w.1, w.2.1) ∈ W.space} := hw
    rw [indicator_of_mem hw, indicator_of_mem hw, indicator_of_mem hw', indicator_of_mem hw']
    exact ⟨rfl, fun _ => one_mul _⟩

/-- Constructible bundles over the point are their fibres. -/
theorem ext_fibre {X Y : ConstructibleBundle P 0} (h : X.fibre 0 = Y.fibre 0) : X = Y := by
  have e {N : ℕ} (w : (P.prod (cube (0 : Fin (0 + 1)))).Points N) : (w.1, w.2.1, 1) = w :=
    Prod.ext rfl (Prod.ext rfl (cube_zero_eq _ _))
  have hu (X : ConstructibleBundle P 0) : X.unzip 0 = (X.fibre 0).pull Prod.fst :=
    FramedFamily.ext rfl
      (heq_of_eq (Set.ext fun w => iff_of_eq (congrArg (· ∈ (X.unzip 0).space) (e w).symm)))
      (heq_of_eq (Set.ext fun w => iff_of_eq (congrArg (· ∈ (X.unzip 0).wall) (e w).symm)))
      (heq_of_eq (funext fun w => congrArg (X.unzip 0).frame (e w).symm))
  have h' : X.unzip = Y.unzip := funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    rw [hu X, hu Y, h]
  obtain ⟨u, l, F, _, _, hf, r, _⟩ := X
  obtain ⟨u', l', F', _, _, hf', r', _⟩ := Y
  obtain rfl : u = u' := h'
  have H (i j : Fin (0 + 1)) (h : i ≤ j) (w : (P.prod (cube j)).Points (u j).dim) :
      l i j h w = l' i j h w ∧ F i j h w = F' i j h w := by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    by_cases hw : w ∈ (u i).space
    · exact ⟨(r i w hw).1.trans (r' i w hw).1.symm, funext fun t =>
        ((r i w hw).2 t).trans ((r' i w hw).2 t).symm⟩
    · have k := (hf i i h).eq_zero w fun h => hw h.1
      have k' := (hf' i i h).eq_zero w fun h => hw h.1
      exact ⟨k.1.trans k'.1.symm, k.2.trans k'.2.symm⟩
  exact ConstructibleBundle.ext rfl
    (heq_of_eq (funext fun i => funext fun j => funext fun h => funext fun w => (H i j h w).1))
    (heq_of_eq (funext fun i => funext fun j => funext fun h => funext fun w => (H i j h w).2))

namespace Chain

/-- A bundle as a chain of no isomorphisms. -/
def single (X : ConstructibleBundle P n) : Chain P 0 n where
  bundle _ := X
  iso _ _ := (Hom.id X).map
  isoFrame _ _ := (Hom.id X).mapFrame
  isFramedMap _ _ := (Hom.id X).isFramedMap
  refl _ := Hom.eq_id_iff.1 rfl
  trans _ _ _ := Hom.comp_eq_iff.1 (Category.comp_id (𝟙 X))
  link _ _ := (Hom.id X).link

/-- Chains of no isomorphisms over the point are the fibres of their bundle. -/
theorem ext_fibre {c d : Chain P 0 0} (h : (c.bundle 0).fibre 0 = (d.bundle 0).fibre 0) :
    c = d := by
  have h' : c.bundle = d.bundle := funext fun a => by
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) a 0
    exact ConstructibleBundle.ext_fibre h
  obtain ⟨X, l, F, hf, r, _, _⟩ := c
  obtain ⟨X', l', F', hf', r', _, _⟩ := d
  obtain rfl : X = X' := h'
  have H (a b : Fin (0 + 1)) (j : Fin (0 + 1)) (w : (P.prod (cube j)).Points ((X a).unzip j).dim) :
      l a b j w = l' a b j w ∧ F a b j w = F' a b j w := by
    obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
    by_cases hw : w ∈ ((X a).unzip j).space
    · exact ⟨(r a j w hw).1.trans (r' a j w hw).1.symm, funext fun t =>
        ((r a j w hw).2 t).trans ((r' a j w hw).2 t).symm⟩
    · have k := (hf a a j).eq_zero w fun h => hw h.1
      have k' := (hf' a a j).eq_zero w fun h => hw h.1
      exact ⟨k.1.trans k'.1.symm, k.2.trans k'.2.symm⟩
  exact Chain.ext rfl
    (heq_of_eq (funext fun a => funext fun b => funext fun j => funext fun w => (H a b j w).1))
    (heq_of_eq (funext fun a => funext fun b => funext fun j => funext fun w => (H a b j w).2))

end Chain

/-- Over the point there are no homotopies of frames to straighten. -/
theorem isStraightening_one (X : ConstructibleBundle P 0) :
    X.IsStraightening fun j => (X.unzip j).space.indicator 1 := by
  have h (j) (w) (hw : w ∈ (X.unzip j).space) :
      (X.unzip j).space.indicator 1 w = (1 : unitInterval → Matrix (Fin 3) (Fin 3) ℝ) :=
    indicator_of_mem hw _
  constructor
  case eq_zero => exact fun j w hw => indicator_of_notMem hw _
  case continuousOn =>
    exact fun j => (continuousOn_const (c := 1)).congr fun z hz => congrFun (h j z.1 hz.1) z.2
  case apply_one => exact fun j w hw => congrFun (h j w hw) 1
  case det_pos =>
    intro j w hw t _
    rw [h j w hw, Pi.one_apply, Matrix.det_one]
    exact zero_lt_one
  case injOn =>
    intro j w hw _
    simp only [h j w hw, Pi.one_apply, Matrix.one_mulVec]
    exact ((X.isManifold j).injOn w hw).mono (tangentConeAt_mono fun y hy => hy.1)
  case link =>
    intro i j hij w hw _ t
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    have e : (X.link i i hij w, w.2.1, lower hij w.2.2) = w :=
      Prod.ext (X.refl i w hw).1 (Prod.ext rfl (cube_zero_eq _ _))
    rw [e, (X.refl i w hw).2, mul_one]

/-- A bundle over the point as a straightened bundle. -/
def straight (X : ConstructibleBundle P 0) : StraightChain P 0 0 :=
  (Chain.single X).straighten X.isStraightening_one

end ConstructibleBundle

namespace WalledBundle

/-- The link maps of a bundle over the point are identities, so they are constructible bundles. -/
theorem hasConstructibleLinks_zero (X : WalledBundle P 0) : X.HasConstructibleLinks := by
  intro i j h p Z
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  have e (b : (P.prod (cube i)).Point) : Prod.map id (lower h) b = b :=
    Prod.ext rfl (cube_zero_eq _ _)
  have key (q : Prop) {B : Set ((cube (X.unzip i).dim).prod (P.prod (cube i))).Point}
      (hB : ∀ z ∈ B, z ∈ (X.unzip i).space ∧ (z ∈ (X.unzip i).wall ↔ q)) :
      (((X.unzip i).withFrame 0).fibres (X.link i i h)).IsFibreBundle B := by
    intro b hb
    refine ⟨univ, Filter.univ_mem, fun _ => b.1, fun w => w.2.1,
      fun _ _ => ⟨fun _ => b.1, .of_forall fun _ => contDiffAt_const, .of_forall fun _ => rfl⟩,
      fun _ _ => ⟨fun v => v.2.1, .of_forall fun _ => by fun_prop, .of_forall fun _ => rfl⟩,
      fun w hw hwB => ?_, fun w hw hwB => ?_⟩
    · have hw₁ : w.1 = w.2.1 := (X.refl i _ hw.1).symm.trans hw.2
      have hw' := iff_of_eq (congrArg (fun y => (y, w.2.2) ∈ (X.unzip i).wall) hw₁)
      have hb' := X.refl i b (hB b hb).1
      exact ⟨⟨(hB b hb).1, hb'⟩, hw₁.symm, ((and_iff_left hb').trans (hB b hb).2).trans
        ((hw'.trans (hB w.2 hwB.2).2).symm.trans (and_iff_left hw.2).symm)⟩
    · have hw₁ : w.1 = b.1 := (X.refl i _ hw.1).symm.trans hw.2
      exact ⟨⟨(hB w.2 hwB.2).1, X.refl i _ (hB w.2 hwB.2).1⟩, hw₁.symm⟩
  refine ⟨key True fun z hz => ?_, key False fun z hz => ?_⟩
  · have h := (congrArg (fun b => (z.1, b) ∈ (X.unzip i).wall) (e z.2)).mp hz.1
    exact ⟨(X.isManifold i).subset h, iff_true_intro h⟩
  · have h := (congrArg (fun b => (z.1, b) ∈ (X.unzip i).space \ (X.unzip i).wall) (e z.2)).mp hz.1
    exact ⟨h.1, iff_false_intro h.2⟩

namespace SolidChain

/-- A fibre bundle of solidly framed manifolds with walls, as a family of solidly framed
constructible bundles over the point. -/
def ofFamily (W : FramedFamily P) (hW : W.IsManifold univ) (hB : W.IsFibreBundle univ) :
    SolidChain P 0 0 where
  chain := (ConstructibleBundle.Chain.single (.ofFamily W hW hB)).shape
  framing := (ConstructibleBundle.ofFamily W hW hB).straight.solidFraming
  hasConstructibleLinks _ := hasConstructibleLinks_zero _

/-- Its solid framing is that of the manifolds. -/
theorem map_ofFamily {W : FramedFamily P} (hW : W.IsManifold univ) (hB : W.IsFibreBundle univ)
    {j : Fin (0 + 1)} {x : (P.prod (cube j)).Points W.dim × (Fin W.dim → ℝ)}
    (hx : x ∈ (W.pull Prod.fst).shape.tangents) :
    ((ofFamily W hW hB).framing.framing 0).map j x = W.frame (x.1.1, x.1.2.1) *ᵥ x.2 := by
  let X := ConstructibleBundle.ofFamily W hW hB
  have h : X.straight.straight 0 j x.1 0 = 1 := (congrFun (congrFun (congrFun
    (ConstructibleBundle.Chain.transport_self (c := .single X) (b := 0) X.isStraightening_one)
      j) x.1) 0).trans (congrFun (indicator_of_mem hx.1 1) 0)
  refine (FramedFamily.tangentMap_of_mem (W := W.pull (Q' := P.prod (cube j)) Prod.fst)
    (a := fun w => X.straight.straight 0 j w 0) hx).trans ?_
  rw [h, Matrix.one_mulVec]

end SolidChain

end WalledBundle

open ConstructibleBundle in
open scoped Simplicial in
/-- Every constructible bundle over the point comes from a straightened one, whose solid framing is
that of the fibre. -/
theorem exists_straightToSolid_eq {L : SimplexCategoryᵒᵖ}
    (x : (((fullBundles linkedBundles).obj (op ⦋0⦌)).obj (op ⦋0⦌)).obj L) {W : FramedFamily _}
    (hW : W.IsManifold univ) (hB : W.IsFibreBundle univ) (h : (Chain.bundle x.1 0).fibre 0 = W) :
    ∃ y, (((straightToFull linkedBundles).app _).app _).app L y = x ∧
      ((straightToSolid.app _).app _).app L y =
        WalledBundle.SolidChain.ofFamily W hW hB := by
  obtain ⟨c, hc⟩ := x
  obtain rfl : c = .single (.ofFamily W hW hB) := Chain.ext_fibre h
  exact ⟨⟨(ofFamily W hW hB).straight, hc⟩, rfl, rfl⟩

end HigherFusion

end
