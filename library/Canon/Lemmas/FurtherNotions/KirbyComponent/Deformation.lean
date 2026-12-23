/-
2-deformations with cancelling pairs and slides of arbitrary closed components.
-/
import Canon.Lemmas.FurtherNotions.KirbyComponent.Closure

/-!
# 2-deformations with arbitrary closed components

A 2-deformation of Kirby tangles is a sequence of isotopies which keep the piercings of the disks,
pushes of an arc through a disk, births and deaths of cancelling pairs, and slides.  A cancelling
pair may contain, and a slide may pass over, any closed component: it may be knotted, linked with
the other components, and pierce other disks.  `FurtherNotions.KirbyComponent.Deformation` has these
moves in this generality, for diagrams.

## Main definitions

* `FurtherNotions.KirbyComponent.Deformation`: 2-deformations with arbitrary closed components.

## Main results

* `FurtherNotions.KirbyComponent.Deformation.of_twoDeformation`: the relation contains the
  2-deformations whose components are closures of monotone strands.
-/

namespace FurtherNotions.KirbyComponent

open Kirby KirbyDiagram Ends

/-- Two diagrams are related by a 2-deformation: the least equivalence relation, compatible with
stacking and juxtaposition, which contains the isotopies and pushes of
`Kirby.KirbyDiagram.TwoDeformation` and the following moves.  In these a diagram `D.comp E` has one
marked component `C`, and between the ends `p` and `q` at the top of `D` there is a strand of `C`.

* `cancel`: the component `C` is erased together with a dotted unknot whose disk is pierced by this
  strand, once, and by nothing else.
* `slide_left`: a plain strand on the left of this strand is replaced by its band sum with a
  parallel of `C`.
* `slide_right`: the same with a plain strand on the right. -/
inductive Deformation : {a b : ℕ} → KirbyDiagram a b → KirbyDiagram a b → Prop
  | refl {a b : ℕ} (f : KirbyDiagram a b) : Deformation f f
  | symm {a b : ℕ} {f g : KirbyDiagram a b} : Deformation f g → Deformation g f
  | trans {a b : ℕ} {f g h : KirbyDiagram a b} :
      Deformation f g → Deformation g h → Deformation f h
  | comp_congr {a b c : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c} :
      Deformation f f' → Deformation g g' → Deformation (f.comp g) (f'.comp g')
  | tensor_congr {a b c d : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram c d} :
      Deformation f f' → Deformation g g' → Deformation (f.tensor g) (f'.tensor g')
  | id_comp {a b : ℕ} (f : KirbyDiagram a b) : Deformation ((KirbyDiagram.id a).comp f) f
  | comp_id {a b : ℕ} (f : KirbyDiagram a b) : Deformation (f.comp (KirbyDiagram.id b)) f
  | assoc {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c) (h : KirbyDiagram c d) :
      Deformation ((f.comp g).comp h) (f.comp (g.comp h))
  | tensor_id (a b : ℕ) :
      Deformation ((KirbyDiagram.id a).tensor (KirbyDiagram.id b)) (KirbyDiagram.id (a + b))
  | tensor_comp {a b c a' b' c' : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c)
      (f' : KirbyDiagram a' b') (g' : KirbyDiagram b' c') :
      Deformation ((f.comp g).tensor (f'.comp g')) ((f.tensor f').comp (g.tensor g'))
  | tensor_assoc {a b c a' b' c' : ℕ} (f : KirbyDiagram a a') (g : KirbyDiagram b b')
      (h : KirbyDiagram c c') :
      Deformation (((f.tensor g).tensor h).comp (strands (Nat.add_assoc a' b' c')))
        ((strands (Nat.add_assoc a b c)).comp (f.tensor (g.tensor h)))
  | zero_tensor {a b : ℕ} (f : KirbyDiagram a b) :
      Deformation (((KirbyDiagram.id 0).tensor f).comp (strands (Nat.zero_add b)))
        ((strands (Nat.zero_add a)).comp f)
  | tensor_zero {a b : ℕ} (f : KirbyDiagram a b) :
      Deformation (f.tensor (KirbyDiagram.id 0)) f
  | crossing_inv (a b : ℕ) :
      Deformation ((crossing a b).comp (crossingInv a b)) (KirbyDiagram.id (a + b))
  | inv_crossing (a b : ℕ) :
      Deformation ((crossingInv a b).comp (crossing a b)) (KirbyDiagram.id (b + a))
  | crossing_natural {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) :
      Deformation ((f.tensor g).comp (crossing b d)) ((crossing a c).comp (g.tensor f))
  | crossing_add_right (a b c : ℕ) :
      Deformation (crossing a (b + c))
        ((strands (Nat.add_assoc a b c).symm).comp
          (((crossing a b).tensor (KirbyDiagram.id c)).comp
            ((strands (Nat.add_assoc b a c)).comp
              (((KirbyDiagram.id b).tensor (crossing a c)).comp
                (strands (Nat.add_assoc b c a).symm)))))
  | crossing_add_left (a b c : ℕ) :
      Deformation (crossing (a + b) c)
        ((strands (Nat.add_assoc a b c)).comp
          (((KirbyDiagram.id a).tensor (crossing b c)).comp
            ((strands (Nat.add_assoc a c b).symm).comp
              (((crossing a c).tensor (KirbyDiagram.id b)).comp
                (strands (Nat.add_assoc c a b))))))
  | zigzag_left :
      Deformation ((cup.tensor (KirbyDiagram.id 1)).comp ((KirbyDiagram.id 1).tensor cap))
        (KirbyDiagram.id 1)
  | zigzag_right :
      Deformation (((KirbyDiagram.id 1).tensor cup).comp (cap.tensor (KirbyDiagram.id 1)))
        (KirbyDiagram.id 1)
  | kink_side : Deformation (bundleKink true 1) kinkLeft
  | ring_crossing (a b : ℕ) :
      Deformation
        ((ring (a + 2 + b)).comp
          (((KirbyDiagram.id a).tensor (crossing 1 1)).tensor (KirbyDiagram.id b)))
        ((((KirbyDiagram.id a).tensor (crossing 1 1)).tensor (KirbyDiagram.id b)).comp
          (ring (a + 2 + b)))
  | ring_turn (n : ℕ) :
      Deformation (((ring n).tensor (KirbyDiagram.id n)).comp (nestedCap n))
        (((KirbyDiagram.id n).tensor (ring n)).comp (nestedCap n))
  | ring_push_cap (a b : ℕ) :
      Deformation
        ((ring (a + 2 + b)).comp (((KirbyDiagram.id a).tensor cap).tensor (KirbyDiagram.id b)))
        ((((KirbyDiagram.id a).tensor cap).tensor (KirbyDiagram.id b)).comp (ring (a + b)))
  | ring_push_cup (a b : ℕ) :
      Deformation
        ((((KirbyDiagram.id a).tensor cup).tensor (KirbyDiagram.id b)).comp (ring (a + 2 + b)))
        ((ring (a + b)).comp (((KirbyDiagram.id a).tensor cup).tensor (KirbyDiagram.id b)))
  | cancel {a b : ℕ} {p q : Ends} (D : Coloured (plain a) ((p.append (single true)).append q))
      (E : Coloured ((p.append (single true)).append q) (plain b)) : (D.comp E).IsConnected →
      Deformation
        ((D.realize 1).comp
          ((((KirbyDiagram.id (p.width 1)).tensor (ring 1)).tensor
            (KirbyDiagram.id (q.width 1))).comp (E.realize 1)))
        ((D.realize 0).comp (E.realize 0))
  | slide_left {a b : ℕ} {p q : Ends}
      (D : Coloured (plain a) ((p.append ((single false).append (single true))).append q))
      (E : Coloured ((p.append ((single false).append (single true))).append q) (plain b)) :
      (D.comp E).IsConnected →
      Deformation ((D.realize 1).comp (E.realize 1))
        ((D.realize 2).comp
          ((((KirbyDiagram.id (p.width 2)).tensor
            ((cap.comp cup).tensor (KirbyDiagram.id 1))).tensor
              (KirbyDiagram.id (q.width 2))).comp (E.realize 2)))
  | slide_right {a b : ℕ} {p q : Ends}
      (D : Coloured (plain a) ((p.append ((single true).append (single false))).append q))
      (E : Coloured ((p.append ((single true).append (single false))).append q) (plain b)) :
      (D.comp E).IsConnected →
      Deformation ((D.realize 1).comp (E.realize 1))
        ((D.realize 2).comp
          ((((KirbyDiagram.id (p.width 2)).tensor
            ((KirbyDiagram.id 1).tensor (cap.comp cup))).tensor
              (KirbyDiagram.id (q.width 2))).comp (E.realize 2)))

namespace Deformation

/-- One nested minimum is a minimum. -/
theorem nestedCup_one : Deformation (nestedCup 1) cup :=
  (comp_id _).trans ((id_comp _).trans ((tensor_zero _).trans
    ((comp_id _).symm.trans ((zero_tensor cup).trans (id_comp _)))))

/-- One nested maximum is a maximum. -/
theorem nestedCap_one : Deformation (nestedCap 1) cap :=
  (id_comp _).trans ((comp_id _).trans ((tensor_zero _).trans
    ((comp_id _).symm.trans ((zero_tensor cap).trans (id_comp _)))))

/-- Parallel strands below and above a diagram may be left away. -/
theorem id_comp_id {a b : ℕ} {f g : KirbyDiagram a b} (h : Deformation f g) :
    Deformation ((KirbyDiagram.id a).comp (f.comp (KirbyDiagram.id b))) g :=
  (id_comp _).trans ((comp_id _).trans h)

/-- A diagram all strands of which are plain is that diagram, for any number of parallels. -/
theorem realize_ofDiagram (k : ℕ) {a b : ℕ} (f : KirbyDiagram a b) :
    Deformation ((Coloured.ofDiagram f).realize k) f := by
  induction f with
  | id a => exact refl _
  | comp f g hf hg => exact comp_congr hf hg
  | tensor f g hf hg => exact id_comp_id (tensor_congr hf hg)
  | crossing a b => exact id_comp_id (refl _)
  | crossingInv a b => exact id_comp_id (refl _)
  | cup => exact (comp_id _).trans nestedCup_one
  | cap => exact (id_comp _).trans nestedCap_one
  | ring n => exact refl _

/-- The parallels of a monotone strand are the parallels of the marked strand. -/
theorem realize_ofMarkedStrand (k : ℕ) {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    Deformation ((Coloured.ofMarkedStrand T).realize k) (T.realize k) := by
  induction T with
  | side f g =>
    exact tensor_congr (tensor_congr (realize_ofDiagram k f) (refl _)) (realize_ofDiagram k g)
  | comp S T hS hT => exact comp_congr hS hT
  | passRight l r o => cases o <;> exact refl _
  | passLeft l r o => cases o <;> exact refl _
  | kink l r positive =>
    refine tensor_congr (tensor_congr (refl _) ?_) (refl _)
    cases positive <;> exact comp_congr (comp_congr (id_comp _) (refl _))
      (comp_congr (refl _) (comp_congr (refl _) (comp_id _)))
  | ring l i j r => exact refl _

/-- The closure of a monotone strand cancels with a dotted unknot around it. -/
theorem cancel_pair {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    Deformation T.ringedClosure (T.realize 0) := by
  have h := cancel _ _ (Coloured.isConnected_closure T)
  have h₁ : Deformation ((Coloured.closureCup l).realize 1) ((KirbyDiagram.id l).tensor cup) :=
    id_comp_id (tensor_congr (refl _) nestedCup_one)
  have h₂ : Deformation ((Coloured.closureCap T).realize 1)
      (((T.realize 1).tensor (KirbyDiagram.id 1)).comp ((KirbyDiagram.id l').tensor cap)) :=
    (id_comp _).trans (comp_congr (tensor_congr (realize_ofMarkedStrand 1 T) (refl _))
      (id_comp_id (tensor_congr (refl _) nestedCap_one)))
  have h₃ : Deformation ((Coloured.closureCup l).realize 0) (KirbyDiagram.id l) :=
    id_comp_id (tensor_zero _)
  have h₄ : Deformation ((Coloured.closureCap T).realize 0) (T.realize 0) :=
    (id_comp _).trans ((comp_congr ((tensor_zero _).trans (realize_ofMarkedStrand 0 T))
      (id_comp_id (tensor_zero _))).trans (comp_id _))
  refine Deformation.trans ?_ (h.trans ((comp_congr h₃ h₄).trans (id_comp _)))
  refine (Deformation.trans (comp_congr h₁ (comp_congr (tensor_zero _) h₂)) ?_).symm
  refine comp_congr (refl _) ((assoc _ _ _).symm.trans (comp_congr ?_ (refl _)))
  exact (tensor_comp _ _ _ _).symm.trans (tensor_congr (id_comp _) (comp_id _))

/-- Strands beside a stack of two diagrams are strands beside each of them. -/
theorem comp_tensor_id {a b c : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c) (n : ℕ) :
    Deformation ((f.comp g).tensor (KirbyDiagram.id n))
      ((f.tensor (KirbyDiagram.id n)).comp (g.tensor (KirbyDiagram.id n))) :=
  (tensor_congr (refl _) (id_comp _).symm).trans (tensor_comp _ _ _ _)

/-- A plain strand slides over the closure of a monotone strand beside it. -/
theorem slide {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    Deformation (T.closure.tensor (KirbyDiagram.id 1)) T.slid := by
  have h := slide_right _ _ (Coloured.isConnected_slide T)
  have h₁ : Deformation ((Coloured.slideCup l).realize 1)
      (((KirbyDiagram.id l).tensor cup).tensor (KirbyDiagram.id 1)) :=
    id_comp_id (tensor_congr (tensor_congr (refl _) nestedCup_one) (refl _))
  have h₂ : Deformation ((Coloured.slideCap T).realize 1)
      (((T.realize 1).tensor (KirbyDiagram.id (1 + 1))).comp
        (((KirbyDiagram.id l').tensor cap).tensor (KirbyDiagram.id 1))) :=
    (id_comp _).trans (comp_congr (tensor_congr (realize_ofMarkedStrand 1 T) (refl _))
      (id_comp_id (tensor_congr (tensor_congr (refl _) nestedCap_one) (refl _))))
  have h₃ : Deformation ((Coloured.slideCup l).realize 2)
      (((KirbyDiagram.id l).tensor (nestedCup 2)).tensor (KirbyDiagram.id 1)) :=
    id_comp_id (refl _)
  have h₄ : Deformation ((Coloured.slideCap T).realize 2)
      (((T.realize 2).tensor (KirbyDiagram.id (2 + 1))).comp
        (((KirbyDiagram.id l').tensor (nestedCap 2)).tensor (KirbyDiagram.id 1))) :=
    (id_comp _).trans (comp_congr (tensor_congr (realize_ofMarkedStrand 2 T) (refl _))
      (id_comp_id (refl _)))
  refine Deformation.trans ?_ (h.trans ?_)
  · refine Deformation.trans ?_ (comp_congr h₁ h₂).symm
    refine (comp_tensor_id _ _ 1).trans (comp_congr (refl _)
      ((comp_tensor_id _ _ 1).trans (comp_congr ?_ (refl _))))
    exact (comp_id _).symm.trans ((tensor_assoc _ _ _).trans ((id_comp _).trans
      (tensor_congr (refl _) (tensor_id 1 1))))
  · refine Deformation.trans (comp_congr h₃ (comp_congr (tensor_zero _) h₄)) ?_
    refine comp_congr (refl _) (Deformation.trans ?_ (comp_congr (id_comp _) (id_comp _)).symm)
    refine (assoc _ _ _).symm.trans (comp_congr ?_ (refl _))
    exact (tensor_comp _ _ _ _).symm.trans (tensor_congr (id_comp _) (comp_id _))

/-- Every 2-deformation of Kirby diagrams is one with arbitrary closed components. -/
theorem of_twoDeformation {a b : ℕ} {f g : KirbyDiagram a b} (h : TwoDeformation f g) :
    Deformation f g := by
  induction h with
  | refl f => exact refl f
  | symm _ h => exact h.symm
  | trans _ _ h h' => exact h.trans h'
  | comp_congr _ _ h h' => exact comp_congr h h'
  | tensor_congr _ _ h h' => exact tensor_congr h h'
  | id_comp f => exact id_comp f
  | comp_id f => exact comp_id f
  | assoc f g h => exact assoc f g h
  | tensor_id a b => exact tensor_id a b
  | tensor_comp f g f' g' => exact tensor_comp f g f' g'
  | tensor_assoc f g h => exact tensor_assoc f g h
  | zero_tensor f => exact zero_tensor f
  | tensor_zero f => exact tensor_zero f
  | crossing_inv a b => exact crossing_inv a b
  | inv_crossing a b => exact inv_crossing a b
  | crossing_natural f g => exact crossing_natural f g
  | crossing_add_right a b c => exact crossing_add_right a b c
  | crossing_add_left a b c => exact crossing_add_left a b c
  | zigzag_left => exact zigzag_left
  | zigzag_right => exact zigzag_right
  | kink_side => exact kink_side
  | ring_crossing a b => exact ring_crossing a b
  | ring_turn n => exact ring_turn n
  | ring_push_cap a b => exact ring_push_cap a b
  | ring_push_cup a b => exact ring_push_cup a b
  | cancel_pair T => exact cancel_pair T
  | slide T => exact slide T

end Deformation

end FurtherNotions.KirbyComponent
