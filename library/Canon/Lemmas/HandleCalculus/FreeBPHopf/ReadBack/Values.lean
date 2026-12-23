/-
The values of the elementary operations on standard states.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.Lemmas.HandleCalculus.BPHopf.Copairing
import Canon.Lemmas.HandleCalculus.BPHopf.OppositeAdjoint
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Planar
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.PowerRank

/-!
# Values on standard states

A standard state has the chords of the pairs of ends `2 r`, `2 r + 1`.  From the values of the
elementary operations on these states the curl of one strand acts as the ribbon morphism and the
crossed and curled pair as the antipode.

## Main definitions

* `HandleCalculus.FreeBP.StdValues`: the values.

## Main results

* `HandleCalculus.FreeBP.StdValues.ribbon`, `StdValues.antipode`: the curls.
-/

open CategoryTheory MonoidalCategory PROB PROB.Presented FreeBPHopfCat
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

/-- The morphism of a generating operation between powers of the generator. -/
abbrev powOp {a b : ℕ} (g : Op a b) :
    pow FreeBPHopfCat.gen a ⟶ pow FreeBPHopfCat.gen b :=
  powHom (Presented.homMk (Word.op g) : (⟨a⟩ : FreeBPHopfCat) ⟶ ⟨b⟩)

/-- The values of the elementary operations on the standard states of the elements over `A`. -/
structure StdValues (O : LayeredOps) {A : FreeBPHopfCat}
    (std : Elem A FreeBPHopfCat.gen → O.St) : Prop where
  size_std (x : Elem A FreeBPHopfCat.gen) : O.size (std x) = 2 * x.1
  mate_std (x : Elem A FreeBPHopfCat.gen) {r : ℕ} :
    r < x.1 → O.mate (std x) (2 * r) = 2 * r + 1
  injective : Function.Injective std
  unit (x : Elem A FreeBPHopfCat.gen) {r : ℕ} : r ≤ x.1 →
    O.cup (2 * r) (std x) = std (place r (powOp Op.unit) x)
  cointegral (x : Elem A FreeBPHopfCat.gen) {r : ℕ} : r ≤ x.1 →
    O.lam (2 * r) (std x) = std (place r (powOp Op.cointegral) x)
  integral (x : Elem A FreeBPHopfCat.gen) {r : ℕ} : r + 1 ≤ x.1 →
    O.cap (2 * r) (std x) = std (place r (powOp Op.integral) x)
  counit (x : Elem A FreeBPHopfCat.gen) {r : ℕ} : r + 1 ≤ x.1 →
    O.erase (2 * r) (std x) = std (place r (powOp Op.counit) x)
  mul (x : Elem A FreeBPHopfCat.gen) {r : ℕ} : r + 2 ≤ x.1 →
    O.cap (2 * r + 1) (std x) = std (place r (powOp Op.mul) x)
  comul (x : Elem A FreeBPHopfCat.gen) {r : ℕ} : r + 1 ≤ x.1 →
    O.cross true (2 * r + 1) (O.cross true (2 * r + 2) (O.dbl (2 * r) (std x))) =
      std (place r (powOp Op.comul) x)
  flip_over (x : Elem A FreeBPHopfCat.gen) {r : ℕ} : r + 1 ≤ x.1 →
    O.cross true (2 * r) (std x) =
      std (place r (powHom (Presented.homMk (Sw.comp v'w) : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩)) x)
  flip_under (x : Elem A FreeBPHopfCat.gen) {r : ℕ} : r + 1 ≤ x.1 →
    O.cross false (2 * r) (std x) =
      std (place r (powHom (Presented.homMk (vw.comp S'w) : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩)) x)
  braiding (x : Elem A FreeBPHopfCat.gen) {r : ℕ} : r + 2 ≤ x.1 →
    O.run (bundleProg true 2 2) (2 * r) (std x) =
      std (place r (powHom (Presented.homMk (Word.braid 1 1) :
        (⟨2⟩ : FreeBPHopfCat) ⟶ ⟨2⟩)) x)

/-- The image of the unit under the ribbon morphism and the inverse antipode multiplies as the
ribbon morphism. -/
theorem one_ribbon_antiInv_mul {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {X : C} (H : BPHopfObj X) : letI := H.hopf
    (η[X] ≫ H.ribbon.hom ≫ H.antipodeInv) ▷ X ≫ μ[X] = (λ_ X).hom ≫ H.ribbon.hom := by
  let := H.hopf
  have e : H.antipodeInv ≫ H.ribbon.hom = H.ribbon.hom ≫ H.antipodeInv := by
    calc _ = H.antipodeInv ≫ (H.ribbon.hom ≫ 𝒮[X]) ≫ H.antipodeInv := by
          rw [Category.assoc, H.antipode_antipodeInv, Category.comp_id]
      _ = (H.antipodeInv ≫ 𝒮[X]) ≫ H.ribbon.hom ≫ H.antipodeInv := by
          rw [H.ribbon_antipode]
          simp only [Category.assoc]
      _ = _ := by rw [H.antipodeInv_antipode, Category.id_comp]
  rw [← e, show η[X] ≫ H.antipodeInv ≫ H.ribbon.hom = η[X] ≫ H.ribbon.hom from
      Integrals.one_antiInv_assoc (BP.integrals H) _,
    comp_whiskerRight, Category.assoc, H.ribbon_mul, MonObj.one_mul_assoc]

/-- Composites between powers of the generator. -/
theorem powHom_comp {a b c : ℕ} (f : (⟨a⟩ : FreeBPHopfCat) ⟶ ⟨b⟩)
    (g : (⟨b⟩ : FreeBPHopfCat) ⟶ ⟨c⟩) : powHom f ≫ powHom g = powHom (f ≫ g) := by
  simp [powHom]

/-- A morphism in front of one more factor is the whiskered morphism. -/
theorem atHead_powHom_one {b : ℕ} (f : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨b⟩) :
    atHead (powHom f) 1 = powHom (a := 1) (b := 1 + b)
      (f ▷ (⟨1⟩ : FreeBPHopfCat) ≫ eqToHom (congrArg Presented.mk (Nat.add_comm b 1))) := by
  simp only [atHead, powJoin_generator, powJoin_generator_inv]
  rw [whiskerRight_congr (powHom f) (pow_generator 1)]
  simp [powHom]

namespace StdValues

variable {O : LayeredOps} {A : FreeBPHopfCat} {std : Elem A FreeBPHopfCat.gen → O.St}
  (L : LayeredLaws O) (V : StdValues O std)

include L V

/-- The curl of one strand of a pair acts as the ribbon morphism. -/
theorem ribbon (x : Elem A FreeBPHopfCat.gen) {r : ℕ} (h : r + 1 ≤ x.1) :
    O.cap (2 * r + 1) (O.cross true (2 * r) (O.cup (2 * r + 1) (std x))) =
      std (place r (powOp Op.ribbon) x) := by
  have hs := V.size_std x
  have hc := L.size_cup (i := 2 * r) (s := std x) (by omega)
  have e := L.cap_cross false (2 * r) (O.cup (2 * r) (std x)) (by omega)
  rw [L.kink_side (2 * r) _ (by omega)]
  refine e.symm.trans ?_
  have h₁ := place_fst (k := r) (powOp Op.unit) (x := x) (by omega)
  have h₂ := place_fst (k := r)
    (powHom (Presented.homMk (vw.comp S'w) : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩))
    (x := place r (powOp Op.unit) x) (by omega)
  rw [V.unit x (by omega), V.flip_under _ (by omega), V.mul _ (by omega)]
  refine congrArg std ?_
  rw [place_place _ _ (show r + 0 ≤ x.1 by omega), powHom_comp,
    ← place_widen _ 1 (show r + (1 + 0) ≤ x.1 by omega), place_place _ _ h, atHead_powHom_one,
    powHom_comp]
  refine congrArg (fun g => place r (powHom g) x) ?_
  rw [eqToHom_refl, Category.comp_id]
  exact (one_ribbon_antiInv_mul FreeBPHopfCat.bpHopfObj).trans (Category.id_comp _)

/-- The crossing of a pair followed by the curl acts as the antipode. -/
theorem antipode (x : Elem A FreeBPHopfCat.gen) {r : ℕ} (h : r + 1 ≤ x.1) :
    O.cap (2 * r + 1) (O.cross true (2 * r) (O.cup (2 * r + 1) (O.cross true (2 * r) (std x)))) =
      std (place r (powOp Op.antipode) x) := by
  have h₁ := place_fst (k := r)
    (powHom (Presented.homMk (Sw.comp v'w) : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩)) (x := x) (by omega)
  rw [V.flip_over x h, V.ribbon L _ (by omega)]
  refine congrArg std ?_
  rw [place_place _ _ h, powHom_comp]
  refine congrArg (fun g => place r (powHom g) x) ?_
  rw [Presented.homMk_comp, Category.assoc,
    show (Presented.homMk v'w : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) ≫ Presented.homMk vw = 𝟙 _ from
      Presented.homMk_sound (.rel .ribbonInv_ribbon), Category.comp_id]

end StdValues

end HandleCalculus.FreeBP
