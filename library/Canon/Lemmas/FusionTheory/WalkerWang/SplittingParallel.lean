/-
Two ends that run through one visit side by side.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingSlots
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingTwist

/-!
# Two ends on one visit

Two ends run through a visit, one after the other. When the chords of the visit do not cross, the
moves can be reordered link by link, and then the two ends go as their product, which collects a
monodromy at each chord that passes the middle of the root.

## Main definitions

* `FusionTheory.SplittingVertex.Visit.secondHom`, `Visit.firstHom`: the moves of one of two ends.
* `FusionTheory.SplittingVertex.Visit.parallelTwist`: what two parallel ends collect.

## Main results

* `FusionTheory.SplittingVertex.Visit.blockIso_comp_parallel`: two parallel ends as their product.
* `FusionTheory.SplittingVertex.Visit.splitting_comp_parallelTwist`: on a channel, a scalar.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

namespace SplittingVertex

/-- The moves of the second end along a visit, the first standing at the stop `w`. -/
noncomputable def Visit.secondHom (S S' : T.Obj) (a b : M) (w : Stop) :
    ∀ {x z : Stop}, Visit x z →
      (pairWord S S' (conf w x) [simpleObj T a, simpleObj T b] ≅
        pairWord S S' (conf w z) [simpleObj T a, simpleObj T b])
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons c v =>
    let _ := B.braidedCategory
    moveSecond c.over c.over S S' [simpleObj T a, simpleObj T b] (conf w c.src) (conf w c.tgt) ≪≫
      v.secondHom S S' a b w

/-- The moves of the first end along a visit, the second standing at the stop `w`. -/
noncomputable def Visit.firstHom (S S' : T.Obj) (a b : M) (w : Stop) :
    ∀ {x z : Stop}, Visit x z →
      (pairWord S S' (conf x w) [simpleObj T a, simpleObj T b] ≅
        pairWord S S' (conf z w) [simpleObj T a, simpleObj T b])
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons c v =>
    let _ := B.braidedCategory
    moveFirst c.over c.over S S' [simpleObj T a, simpleObj T b] (conf c.src w) (conf c.tgt w) ≪≫
      v.firstHom S S' a b w

/-- A chord of the first end goes past a visit of the second one that it does not cross. -/
theorem Visit.secondHom_comp_moveFirst (S S' : T.Obj) (a b : M) (c : Chord) :
    ∀ {x z : Stop} (v : Visit x z), (∀ d ∈ v.chords, c.NoCross d) →
      letI := B.braidedCategory
      (v.secondHom B S S' a b c.src).hom ≫ (moveFirst c.over c.over S S'
          [simpleObj T a, simpleObj T b] (conf c.src z) (conf c.tgt z)).hom =
        (moveFirst c.over c.over S S' [simpleObj T a, simpleObj T b] (conf c.src x)
          (conf c.tgt x)).hom ≫ (v.secondHom B S S' a b c.tgt).hom
  | _, _, .nil _, _ => by simp [Visit.secondHom]
  | _, _, .cons d v, h => by
    let _ := B.braidedCategory
    have hs := congrArg Iso.hom (link_square S S' [simpleObj T a, simpleObj T b] gapFirst_conf
      gapSecond_conf (Chord.squareOK (h d (List.mem_cons_self ..))))
    simp only [Iso.trans_hom] at hs
    simp only [Visit.secondHom, Iso.trans_hom, Category.assoc]
    rw [v.secondHom_comp_moveFirst S S' a b c fun e he => h e (List.mem_cons_of_mem _ he),
      reassoc_of% hs]

/-- One link of two adjacent ends, between configurations given by their names. -/
theorem blockIso_comp_link (o o₀ : Bool) (S S' : T.Obj) (a b : M) (i j : ℕ) (m : Slot)
    {p q : Slot} (hp : adjSlot true i = p) (hq : adjSlot true j = q) :
    letI := B.braidedCategory
    (blockIso o₀ S S' [simpleObj T a, simpleObj T b] true i).hom ≫
        eqToHom (congrArg (pairWord S S' · [simpleObj T a, simpleObj T b]) hp) ≫
        (moveSecond o o S S' [simpleObj T a, simpleObj T b] p m).hom ≫
        (moveFirst o o S S' [simpleObj T a, simpleObj T b] m q).hom =
      (move B o (S ⊗ S') a b i j).hom ≫
        insMap (linkTwist o S S' true m.secondBefore).hom [simpleObj T a, simpleObj T b] j ≫
        (blockIso o₀ S S' [simpleObj T a, simpleObj T b] true j).hom ≫
        eqToHom (congrArg (pairWord S S' · [simpleObj T a, simpleObj T b]) hq) := by
  subst hp hq
  let _ := B.braidedCategory
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact link_eq_block' o o₀ S S' _ true i j m

/-- The moves of a visit are natural in the end. -/
theorem Visit.insMap_comp_hom {S S' : T.Obj} (g : S ⟶ S') (a b : M) :
    ∀ {x z : Stop} (v : Visit x z),
      insMap g [simpleObj T a, simpleObj T b] (gap x.pos) ≫ (v.hom B S' a b).hom =
        (v.hom B S a b).hom ≫ insMap g [simpleObj T a, simpleObj T b] (gap z.pos)
  | _, _, .nil _ => by simp [Visit.hom]
  | _, _, .cons c v => by
    let _ := B.braidedCategory
    simp only [Visit.hom, Iso.trans_hom, Category.assoc]
    rw [← v.insMap_comp_hom g a b, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (movePoint_naturality_point c.over g _ _ _)

/-- What two parallel ends collect along a visit. -/
noncomputable def Visit.parallelTwist (S S' : T.Obj) :
    ∀ {x z : Stop}, Visit x z → (S ⊗ S' ≅ S ⊗ S')
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons c v =>
    let _ := B.braidedCategory
    linkTwist c.over S S' true (conf c.src c.tgt).secondBefore ≪≫ v.parallelTwist S S'

/-- Two parallel ends along a visit whose chords do not cross go as their product, with what they
collect. -/
theorem Visit.blockIso_comp_parallel (o₀ : Bool) (S S' : T.Obj) (a b : M) :
    ∀ {x z : Stop} (v : Visit x z), v.chords.Pairwise Chord.NoCross →
      letI := B.braidedCategory
      (blockIso o₀ S S' [simpleObj T a, simpleObj T b] true (gap x.pos)).hom ≫
          eqToHom (congrArg (pairWord S S' · [simpleObj T a, simpleObj T b]) (adjSlot_eq_conf x)) ≫
          (v.secondHom B S S' a b x).hom ≫ (v.firstHom B S S' a b z).hom =
        (v.hom B (S ⊗ S') a b).hom ≫
          insMap (v.parallelTwist B S S').hom [simpleObj T a, simpleObj T b] (gap z.pos) ≫
          (blockIso o₀ S S' [simpleObj T a, simpleObj T b] true (gap z.pos)).hom ≫
          eqToHom (congrArg (pairWord S S' · [simpleObj T a, simpleObj T b]) (adjSlot_eq_conf z))
  | _, _, .nil _, _ => by
    simp [Visit.secondHom, Visit.firstHom, Visit.hom, Visit.parallelTwist, insMap_id]
  | _, _, .cons c v, h => by
    let _ := B.braidedCategory
    rw [Visit.chords, List.pairwise_cons] at h
    simp only [Visit.secondHom, Visit.firstHom, Visit.hom, Visit.parallelTwist, Iso.trans_hom,
      Category.assoc]
    rw [reassoc_of% v.secondHom_comp_moveFirst B S S' a b c h.1,
      reassoc_of% blockIso_comp_link B c.over o₀ S S' a b _ _ _ (adjSlot_eq_conf c.src)
        (adjSlot_eq_conf c.tgt), v.blockIso_comp_parallel o₀ S S' a b h.2,
      reassoc_of% v.insMap_comp_hom B, insMap_comp_assoc]

/-- What two parallel ends collect, on a channel. -/
theorem Visit.splitting_comp_parallelTwist (o₀ : Bool) {t s w : M} (al : T.V t s w) :
    ∀ {x z : Stop} (v : Visit x z),
      letI := B.braidedCategory
      splitting al ≫ (crossing o₀ (simpleObj T s) (simpleObj T t)).inv ≫
          (v.parallelTwist B (simpleObj T s) (simpleObj T t)).hom =
        (v.chords.map fun c =>
            bif (conf c.src c.tgt).secondBefore then 1 else B.monodromy c.over t s w).prod •
          (splitting al ≫ (crossing o₀ (simpleObj T s) (simpleObj T t)).inv)
  | _, _, .nil _ => by simp [Visit.parallelTwist, Visit.chords]
  | _, _, .cons c v => by
    let _ := B.braidedCategory
    simp only [Visit.parallelTwist, Iso.trans_hom, Visit.chords, List.map_cons, List.prod_cons]
    have h := congrArg (· ≫ (v.parallelTwist B (simpleObj T s) (simpleObj T t)).hom)
      (splitting_comp_linkTwist B c.over o₀ al (conf c.src c.tgt).secondBefore)
    simp only [Category.assoc, Linear.smul_comp] at h
    rw [h, v.splitting_comp_parallelTwist o₀ al, smul_smul]

end SplittingVertex

end FusionTheory
