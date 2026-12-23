/-
Standard states of the free category with their values.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.StdLayout
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.Values
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Mates

/-!
# Standard states

For operations whose morphisms on standard layouts are the generators of the free category, the
standard states have the standard values.

## Main definitions

* `HandleCalculus.FreeBP.OpsData.stdSt`: the standard state of an element.
* `HandleCalculus.FreeBP.StdMaps`: the morphisms on standard layouts are the generators.

## Main results

* `HandleCalculus.FreeBP.OpsData.stdValues`: the standard values.
-/

universe v u

open CategoryTheory MonoidalCategory PROB PROB.Presented FreeBPHopfCat

namespace HandleCalculus.FreeBP

namespace SwapData

variable {E : Type*} (S : SwapData E)

/-- A layout whose keys increase is its sorted form. -/
theorem sort_eq_self {key : Chord → ℕ} : ∀ (k : ℕ) {l : List Chord} (x : E),
    l.Pairwise (fun u v => key u ≤ key v) → S.sort key k l x = (l, x)
  | _, [], _, _ => rfl
  | k, a :: t, x, h => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.1 h
    unfold SwapData.sort
    rw [sort_eq_self (k + 1) x ht]
    cases t with
    | nil => rfl
    | cons b t => exact S.ins_cons_neg key (Nat.not_lt.2 (ha b (List.mem_cons_self ..)))

end SwapData

/-- The left ends of a standard layout increase. -/
theorem stdFrom_keys : ∀ p n : ℕ,
    (stdFrom p n).Pairwise fun u v => posKey [] u ≤ posKey [] v
  | _, 0 => List.Pairwise.nil
  | p, n + 1 => List.pairwise_cons.2 ⟨fun u hu => by
      have h₁ := (mem_stdFrom hu).1
      simp only [posKey]
      omega, stdFrom_keys (p + 2) n⟩

namespace OpsData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X A : C} (d : OpsData X)

/-- The standard state of an element. -/
def stdSt (x : Elem A X) : d.St A :=
  ⟨d.stdState x, stdFrom 0 x.1, x, d.valid_std x, fun u hu => by
    obtain ⟨-, -, h⟩ := mem_stdFrom hu
    rw [length_stdFrom]
    omega, rfl⟩

/-- The number of ends of a standard state. -/
theorem size_stdSt (x : Elem A X) : (d.layeredOps A).size (d.stdSt x) = 2 * x.1 :=
  congrArg (2 * ·) (length_stdFrom 0 x.1)

/-- The mates in a standard state. -/
theorem mate_stdSt (x : Elem A X) {r : ℕ} (h : r < x.1) :
    (d.layeredOps A).mate (d.stdSt x) (2 * r) = 2 * r + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, x.1 = r + (1 + m) := ⟨x.1 - r - 1, by omega⟩
  have hv := d.valid_std_split hm
  simp only [stdFrom, List.nil_append, List.cons_append, Nat.mul_one] at hv
  change (d.swapData A).mate (d.stdState x) (2 * r) = _
  rw [d.stdState_split hm]
  simp only [stdFrom, List.nil_append, List.cons_append, Nat.mul_one]
  exact (mateIn_left hv.good (u := shortChord (2 * r)) (by simp)).1

/-- The left end of a chord of a standard state. -/
theorem isLeftEnd_stdSt (x : Elem A X) {r : ℕ} (h : r < x.1) :
    (d.layeredOps A).IsLeftEnd (d.stdSt x) (2 * r) := by
  refine ⟨?_, ?_⟩ <;> rw [d.mate_stdSt x h]
  · omega
  · rw [d.size_stdSt]; omega

/-- An element is determined by its standard state. -/
theorem stdSt_injective : Function.Injective (d.stdSt (A := A)) := fun x y h => by
  have e := ((d.swapData A).cls_eq_cls_iff (fun _ => posKey_injOn []) (d.valid_std x)
    (d.valid_std y)).1 (congrArg Subtype.val h)
  rw [SwapData.sorted, SwapData.sorted,
    (d.swapData A).sort_eq_self 0 x (stdFrom_keys 0 x.1),
    (d.swapData A).sort_eq_self 0 y (stdFrom_keys 0 y.1)] at e
  exact congrArg Prod.snd e

/-- An operation on a standard state, on states. -/
theorem act_stdSt {g : Gen} {i : ℕ} (x : Elem A X) (h : i + g.arity ≤ 2 * x.1) :
    ((d.layeredOps A).act g i (d.stdSt x)).1 = d.genOp g i (d.stdState x) :=
  d.act_val (show i + g.arity ≤ (d.layeredOps A).size (d.stdSt x) by rw [d.size_stdSt]; exact h)

/-- A new chord at a pair of ends. -/
theorem cup_stdSt (x : Elem A X) {r : ℕ} (h : r ≤ x.1) :
    (d.layeredOps A).cup (2 * r) (d.stdSt x) = d.stdSt (place r (insertMap d.unit) x) :=
  Subtype.ext ((d.act_stdSt x (by simp only [Gen.arity]; omega)).trans
    (d.insert_std d.unit_exch x h))

/-- A new integral chord at a pair of ends. -/
theorem lam_stdSt (x : Elem A X) {r : ℕ} (h : r ≤ x.1) :
    (d.layeredOps A).lam (2 * r) (d.stdSt x) = d.stdSt (place r (insertMap d.integral) x) :=
  Subtype.ext ((d.act_stdSt x (by simp only [Gen.arity]; omega)).trans
    (d.insert_std d.integral_exch x h))

/-- A chord closed. -/
theorem close_stdSt (x : Elem A X) {r : ℕ} (h : r + 1 ≤ x.1) :
    (d.layeredOps A).cap (2 * r) (d.stdSt x) = d.stdSt (place r (removeMap d.close) x) := by
  refine Subtype.ext ((d.act_stdSt x (by simp only [Gen.arity]; omega)).trans ?_)
  rw [genOp, if_pos (show (d.swapData A).mate (d.stdState x) (2 * r) = 2 * r + 1 from
    d.mate_stdSt x h)]
  exact d.remove_std x h

/-- Two neighbouring chords joined. -/
theorem merge_stdSt (x : Elem A X) {r : ℕ} (h : r + 2 ≤ x.1) :
    (d.layeredOps A).cap (2 * r + 1) (d.stdSt x) =
      d.stdSt (place r (joinMap (d.merge 1 (0, 1) (2, 3))) x) := by
  refine Subtype.ext ((d.act_stdSt x (by simp only [Gen.arity]; omega)).trans ?_)
  have hm : (d.swapData A).mate (d.stdState x) (2 * r + 1) ≠ 2 * r + 1 + 1 := by
    have e : (d.swapData A).mate (d.stdState x) (2 * r) = 2 * r + 1 := d.mate_stdSt x (by omega)
    have e' := (d.mate_spec (d.stdSt x) (x := 2 * r) (by rw [d.size_stdSt]; omega)).2.1
    change (d.swapData A).mate (d.stdState x) ((d.swapData A).mate (d.stdState x) (2 * r)) = _ at e'
    rw [e] at e'
    omega
  rw [genOp, if_neg hm]
  exact d.merge_std x h

/-- A chord erased. -/
theorem erase_stdSt (x : Elem A X) {r : ℕ} (h : r + 1 ≤ x.1) :
    (d.layeredOps A).erase (2 * r) (d.stdSt x) = d.stdSt (place r (removeMap d.counit) x) :=
  Subtype.ext ((d.eraseAct_val (d.isLeftEnd_stdSt x h)).trans (d.erase_std x h))

/-- The crossing of the ends of a chord. -/
theorem flip_stdSt (o : Bool) (x : Elem A X) {r : ℕ} (h : r + 1 ≤ x.1) :
    (d.layeredOps A).cross o (2 * r) (d.stdSt x) =
      d.stdSt (place r (oneMap (d.flipMap o)) x) :=
  Subtype.ext ((d.act_stdSt x (by simp only [Gen.arity]; omega)).trans (d.flip_std o x h))

/-- A chord doubled and separated. -/
theorem double_stdSt (x : Elem A X) {r : ℕ} (h : r + 1 ≤ x.1) :
    (d.layeredOps A).cross true (2 * r + 1) ((d.layeredOps A).cross true (2 * r + 2)
        ((d.layeredOps A).dbl (2 * r) (d.stdSt x))) =
      d.stdSt (place r
        (splitMap (d.comul ≫ d.exch (0, 3) (1, 2) ≫ d.exch (2, 3) (0, 1))) x) := by
  have hl := d.isLeftEnd_stdSt x h
  have hs : (d.layeredOps A).size ((d.layeredOps A).dbl (2 * r) (d.stdSt x)) = 2 * x.1 + 2 := by
    rw [d.size_dbl _ _ hl, d.size_stdSt]
  have hs' : (d.layeredOps A).size ((d.layeredOps A).cross true (2 * r + 2)
      ((d.layeredOps A).dbl (2 * r) (d.stdSt x))) = 2 * x.1 + 2 := by
    refine (d.size_act (.cross true) (2 * r + 2) _ ?_).trans ?_ <;>
      simp only [Gen.arity, Gen.coarity] <;> omega
  refine Subtype.ext ((d.act_val (show 2 * r + 1 + (Gen.cross true).arity ≤
    (d.layeredOps A).size _ by rw [hs']; simp only [Gen.arity]; omega)).trans ?_)
  refine Eq.trans ?_ (d.double_std x h)
  refine congrArg (d.genOp (.cross true) (2 * r + 1)) ?_
  refine (d.act_val (show 2 * r + 2 + (Gen.cross true).arity ≤ (d.layeredOps A).size _ by
    rw [hs]; simp only [Gen.arity]; omega)).trans ?_
  exact congrArg (d.genOp (.cross true) (2 * r + 2)) (d.dblAct_val hl)

/-- The crossing of two pairs of ends. -/
theorem bundle_stdSt (x : Elem A X) {r : ℕ} (h : r + 2 ≤ x.1) :
    (d.layeredOps A).run (bundleProg true 2 2) (2 * r) (d.stdSt x) =
      d.stdSt (place r (twoMap (d.exch (2, 3) (0, 1))) x) := by
  let O := d.layeredOps A
  have cs : ∀ (i : ℕ) (s : O.St), i + 2 ≤ O.size s →
      (O.cross true i s).1 = (d.swapData A).cross true i s.1 ∧
        O.size (O.cross true i s) = O.size s :=
    fun i s hi => ⟨d.act_val (g := .cross true) hi,
      (d.size_act (.cross true) i s hi).trans (by simp [Gen.arity, Gen.coarity]; rfl)⟩
  have s₀ : O.size (d.stdSt x) = 2 * x.1 := d.size_stdSt x
  obtain ⟨e₁, s₁⟩ := cs (2 * r + 1) (d.stdSt x) (by omega)
  obtain ⟨e₂, s₂⟩ := cs (2 * r + 2) (O.cross true (2 * r + 1) (d.stdSt x)) (by omega)
  obtain ⟨e₃, s₃⟩ := cs (2 * r)
    (O.cross true (2 * r + 2) (O.cross true (2 * r + 1) (d.stdSt x))) (by omega)
  obtain ⟨e₄, -⟩ := cs (2 * r + 1)
    (O.cross true (2 * r) (O.cross true (2 * r + 2) (O.cross true (2 * r + 1) (d.stdSt x))))
    (by omega)
  refine Subtype.ext ?_
  change (O.cross true (2 * r + 1) (O.cross true (2 * r)
    (O.cross true (2 * r + 2) (O.cross true (2 * r + 1) (d.stdSt x))))).1 = _
  rw [e₄, e₃, e₂, e₁]
  exact d.bundle_std x h

end OpsData

/-- The morphisms of the operations on standard layouts are the generators. -/
structure StdMaps (d : OpsData FreeBPHopfCat.gen) : Prop where
  unit : d.unit = Presented.homMk ηw
  integral : d.integral = Presented.homMk Lamw
  close : d.close = Presented.homMk lamw
  counit : d.counit = Presented.homMk εw
  merge : d.merge 1 (0, 1) (2, 3) = Presented.homMk μw
  flip_over : d.flipMap true = Presented.homMk (Sw.comp v'w)
  flip_under : d.flipMap false = Presented.homMk (vw.comp S'w)
  comul : d.comul ≫ d.exch (0, 3) (1, 2) ≫ d.exch (2, 3) (0, 1) = Presented.homMk Δw
  braiding : d.exch (2, 3) (0, 1) = (β_ FreeBPHopfCat.gen FreeBPHopfCat.gen).hom

/-- The identification of the power with one factor. -/
theorem powOne_generator : (powOne FreeBPHopfCat.gen).hom = eqToHom (pow_generator 1) := rfl

/-- The identification of the power with two factors. -/
theorem powTwo_generator : (powTwo FreeBPHopfCat.gen).hom = eqToHom (pow_generator 2) := by
  change FreeBPHopfCat.gen ◁ (ρ_ FreeBPHopfCat.gen).hom = _
  rw [rightUnitor_eq, eqToIso.hom, whiskerLeft_eqToHom]
  rfl

/-- The inverse identification of the power with one factor. -/
theorem powOne_generator_inv :
    (powOne FreeBPHopfCat.gen).inv = eqToHom (pow_generator 1).symm := rfl

/-- The inverse identification of the power with two factors. -/
theorem powTwo_generator_inv :
    (powTwo FreeBPHopfCat.gen).inv = eqToHom (pow_generator 2).symm := by
  rw [← cancel_epi (powTwo FreeBPHopfCat.gen).hom, Iso.hom_inv_id, powTwo_generator]
  simp

/-- An inserted generator between powers. -/
theorem insertMap_generator (f : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) :
    insertMap (X := FreeBPHopfCat.gen) f = powHom f :=
  (Category.id_comp _).symm

/-- A removed generator between powers. -/
theorem removeMap_generator (f : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨0⟩) :
    removeMap (X := FreeBPHopfCat.gen) f = powHom f :=
  congrArg (_ ≫ ·) (Category.comp_id f).symm

/-- Operations with the generators as morphisms have the standard values. -/
theorem OpsData.stdValues {d : OpsData FreeBPHopfCat.gen} (h : StdMaps d) (A : FreeBPHopfCat) :
    StdValues (d.layeredOps A) (d.stdSt (A := A)) where
  size_std := d.size_stdSt
  mate_std x _ hr := d.mate_stdSt x hr
  injective := d.stdSt_injective
  unit x r hr := (d.cup_stdSt x hr).trans (by rw [h.unit]; erw [insertMap_generator])
  cointegral x r hr := (d.lam_stdSt x hr).trans (by rw [h.integral]; erw [insertMap_generator])
  integral x r hr := (d.close_stdSt x hr).trans (by rw [h.close]; erw [removeMap_generator])
  counit x r hr := (d.erase_stdSt x hr).trans (by rw [h.counit]; erw [removeMap_generator])
  mul x r hr := (d.merge_stdSt x hr).trans (by
    rw [h.merge, joinMap, powTwo_generator, powOne_generator_inv]
    rfl)
  comul x r hr := (d.double_stdSt x hr).trans (by
    rw [h.comul, splitMap, powOne_generator, powTwo_generator_inv]
    rfl)
  flip_over x r hr := (d.flip_stdSt true x hr).trans (by
    rw [h.flip_over, oneMap, powOne_generator, powOne_generator_inv]
    rfl)
  flip_under x r hr := (d.flip_stdSt false x hr).trans (by
    rw [h.flip_under, oneMap, powOne_generator, powOne_generator_inv]
    rfl)
  braiding x r hr := (d.bundle_stdSt x hr).trans (by
    rw [h.braiding, twoMap, powTwo_generator, powTwo_generator_inv]
    rfl)

end HandleCalculus.FreeBP
