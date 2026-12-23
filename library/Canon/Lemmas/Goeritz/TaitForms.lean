/-
The corner form as the two forms of the checkerboard graphs, and their behaviour at a resolution.
-/
import Canon.Diagram.Resolve
import Canon.Lemmas.Goeritz.Form
import Canon.Lemmas.Goeritz.GraphStep
import Canon.Lemmas.LinkPoly.JonesPotts
import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Lemmas.Diagram.MergeSplit

/-!
# The forms of the two checkerboard graphs

A checkerboard colouring of a diagram gives a state whose circles are the faces of one colour;
the graph on these circles with an edge at every crossing has a quadratic form, and
`Goeritz.checkerSig` is its signature.  The signature of the corner form is minus the sum of the
two signatures of the two colours.  Smoothing a crossing deletes its edge from one of the graphs
and contracts it in the other.

## Main results

* `Goeritz.cornerSig_eq_neg_checkerSig_add`: the corner signature from the two graphs;
* `Goeritz.checkerSig_resolve_self`: deletion;
* `Goeritz.checkerSig_resolve_not`: contraction.
-/

open Diagram QuadraticMap Module Function

namespace Goeritz

/-- The weight of a crossing in the graph of a state: `-1` at a `B`-smoothing, `1` otherwise. -/
def stateWeight (b : Bool) : ℝ := if b = true then -1 else 1

/-- The form of the graph of a state `t` on labels `r` of its circles. -/
noncomputable def taitForm (D : PD) (t : D.State) {I : Type*} (r : D.Dart → I) :
    QuadraticForm ℝ (I → ℝ) :=
  edgeForm (fun c : D.Crossing => r (c, 0)) (fun c => r (c, 2)) fun c => stateWeight (t c)

/-- The signature of the form of the checkerboard graph of the colour given by `χ`. -/
noncomputable def checkerSig (D : PD) (χ : D.Dart → Bool) : ℤ :=
  sig (taitForm D (D.checkerState χ) (D.circleRoot (D.checkerState χ)))

variable {D : PD}

/-- The first darts label the circles. -/
theorem isCircleLabel_circleRoot (D : PD) (t : D.State) : D.IsCircleLabel t (D.circleRoot t) :=
  D.circleRoot_eq_iff t

/-- The signature of the form of the graph on any labels is that of the form on the classes of
the darts. -/
theorem sig_taitForm_eq_quotient {t : D.State} {I : Type*} [Fintype I] {r : D.Dart → I}
    (hr : D.IsCircleLabel t r) :
    sig (taitForm D t r) = sig (taitForm D t
      (Quotient.mk (StateCircles.circleSetoid D.edge (D.smooth t)))) := by
  classical
  let V := Quotient (StateCircles.circleSetoid D.edge (D.smooth t))
  have hV : Finite V := Finite.of_surjective _ Quotient.mk_surjective
  have : Fintype V := Fintype.ofFinite V
  let ι : V → I := Quotient.lift r fun d d' h => (hr d d').2 h
  have hι : Injective ι := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ d =>
    induction q using Quotient.inductionOn with
    | _ d' => exact fun h => Quotient.sound ((hr d d').1 h)
  have hcomp : taitForm D t r =
      (taitForm D t (Quotient.mk _ : D.Dart → V)).comp (LinearMap.funLeft ℝ ℝ ι) := by
    refine QuadraticMap.ext fun y => ?_
    simp [taitForm, edgeForm_apply, ι, LinearMap.funLeft_apply]
  rw [hcomp, sig_comp_of_surjective _ _ (LinearMap.funLeft_surjective_of_injective ℝ ℝ ι hι)]

/-- The signature of the form of the graph does not depend on the labels. -/
theorem sig_taitForm_eq {t : D.State} {I J : Type*} [Fintype I] [Fintype J] {r : D.Dart → I}
    {r' : D.Dart → J} (hr : D.IsCircleLabel t r) (hr' : D.IsCircleLabel t r') :
    sig (taitForm D t r) = sig (taitForm D t r') := by
  rw [sig_taitForm_eq_quotient hr, sig_taitForm_eq_quotient hr']

variable {χ : D.Dart → Bool}

/-- Any labels compute the signature of the checkerboard graph. -/
theorem checkerSig_eq {I : Type*} [Fintype I] {r : D.Dart → I}
    (hr : D.IsCircleLabel (D.checkerState χ) r) :
    checkerSig D χ = sig (taitForm D (D.checkerState χ) r) :=
  sig_taitForm_eq (isCircleLabel_circleRoot D _) hr

/-- The state of the opposite colouring is the complementary state. -/
theorem checkerState_not (D : PD) (χ : D.Dart → Bool) :
    D.checkerState (fun d => !χ d) = D.compState (D.checkerState χ) := by
  funext c
  simp [PD.checkerState, PD.compState, Bool.bne_not]

/-- A colouring that is opposite to a checkerboard colouring is one. -/
theorem not_checkerboard (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) :
    (∀ d, (fun d => !χ d) (D.rot (D.edge d)) = (fun d => !χ d) d) ∧
      ∀ d, (fun d => !χ d) (D.edge d) = !(fun d => !χ d) d :=
  ⟨fun d => by simp [h1 d], fun d => by simp [h2 d]⟩

/-- Values read at the end of colour `true` of every arc. -/
def atTrue (χ : D.Dart → Bool) (x : D.Dart → ℝ) (d : D.Dart) : ℝ :=
  if χ d = true then x d else x (D.edge d)

/-- A function constant around the faces, read at the end of colour `true` of every arc, is
constant on the circles of the state of the colouring. -/
theorem atTrue_eq_of_circle (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {x : D.Dart → ℝ} (hx : x ∈ faceSpace D) {d d' : D.Dart}
    (h : StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)) d d') :
    atTrue χ x d = atTrue χ x d' := by
  have hedge : ∀ d, atTrue χ x (D.edge d) = atTrue χ x d := by
    intro d
    cases hd : χ d <;> simp [atTrue, h2, hd, D.edge_edge]
  have hχrot : ∀ d, χ (D.rot d) = !χ d := D.checkerboard_rot h1 h2
  have htrue : ∀ d, χ d = true →
      atTrue χ x (D.smooth (D.checkerState χ) d) = atTrue χ x d := by
    rintro ⟨c, i⟩ hd
    have hflip := D.checkerboard_smooth h1 h2 (D.checkerState χ) (c, i)
    rw [hd] at hflip
    -- the smoothing takes a dart of colour `true` to the dart before it
    have hsm : D.rot (D.smooth (D.checkerState χ) (c, i)) = (c, i) := by
      have hp : ∀ j, (D.isOver (c, j) != χ (c, j)) = D.checkerState χ c := by
        have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 1) = !g j) →
            ∀ j, (f j != g j) = (f 0 != g 0) := by decide
        exact key (fun j => D.isOver (c, j)) (fun j => χ (c, j)) (D.isOver_rot c)
          (fun j => hχrot (c, j))
      have hne : ¬ D.isOver (c, i) = D.checkerState χ c := by
        rw [← hp i, hd]
        cases D.isOver (c, i) <;> simp
      unfold PD.smooth
      rw [if_neg hne]
      exact Prod.ext rfl (sub_add_cancel i 1)
    have h := hx (D.edge (D.smooth (D.checkerState χ) (c, i)))
    simp only [D.edge_edge, hsm] at h
    simp [atTrue, hd, hflip, h]
  have hsmooth : ∀ d, atTrue χ x (D.smooth (D.checkerState χ) d) = atTrue χ x d := by
    intro d
    cases hd : χ d
    · have h := htrue (D.smooth (D.checkerState χ) d)
        (by rw [D.checkerboard_smooth h1 h2, hd]; rfl)
      rw [D.smooth_involutive] at h
      exact h.symm
    · exact htrue d hd
  induction h with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact (hedge a).symm
    · exact (hsmooth a).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The part of the corner form on the faces of colour `true`. -/
theorem sum_wt_sq_of_true (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {I : Type*} {r : D.Dart → I}
    (hr : D.IsCircleLabel (D.checkerState χ) r) (y : I → ℝ) :
    ∑ d : D.Dart, (if χ d = true then wt D d * (y (r d) - y (r (D.opp d))) ^ 2 else 0) =
      -(2 * taitForm D (D.checkerState χ) r y) := by
  rw [Fintype.sum_prod_type, taitForm, edgeForm_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hχ : ∀ i, χ (c, i + 1) = !χ (c, i) := fun i => D.checkerboard_rot h1 h2 (c, i)
  have hsum : ∀ f : ZMod 4 → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  have hr0 : r (D.smooth (D.checkerState χ) (c, 0)) = r (c, 0) := hr.apply_smooth _
  have hr2 : r (D.smooth (D.checkerState χ) (c, 2)) = r (c, 2) := hr.apply_smooth _
  have ho1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
  have ho2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    rw [show (2 : ZMod 4) = 1 + 1 from rfl, D.isOver_rot, ho1, Bool.not_not]
  have ho3 : D.isOver (c, 3) = !D.isOver (c, 0) := by
    rw [show (3 : ZMod 4) = 2 + 1 from rfl, D.isOver_rot, ho2]
  have hc1 : χ (c, 1) = !χ (c, 0) := hχ 0
  have hc2 : χ (c, 2) = χ (c, 0) := by
    rw [show (2 : ZMod 4) = 1 + 1 from rfl, hχ, hc1, Bool.not_not]
  have hc3 : χ (c, 3) = !χ (c, 0) := by
    rw [show (3 : ZMod 4) = 2 + 1 from rfl, hχ, hc2]
  have hopp : ∀ i, D.opp (c, i) = (c, i + 2) := fun i => rfl
  rw [hsum, hopp, hopp, hopp, hopp, show (0 : ZMod 4) + 2 = 2 from rfl,
    show (1 : ZMod 4) + 2 = 3 from rfl, show (2 : ZMod 4) + 2 = 0 from rfl,
    show (3 : ZMod 4) + 2 = 1 from rfl]
  simp only [wt, hc1, hc2, hc3, ho1, ho2, ho3, stateWeight, PD.checkerState]
  simp only [PD.smooth, PD.checkerState, ho2] at hr0 hr2
  rcases Bool.eq_false_or_eq_true (χ (c, 0)) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (D.isOver (c, 0)) with hov | hov <;>
    simp only [h0, hov, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
      if_true, if_false, Bool.false_eq_true, reduceIte,
      show (0 : ZMod 4) + 1 = 1 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl] at hr0 hr2 ⊢ <;>
    first
      | (rw [hr0, hr2]; ring)
      | ring

/-- **The corner signature from the two checkerboard graphs.** -/
theorem cornerSig_eq_neg_checkerSig_add (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) :
    cornerSig D = -(checkerSig D χ + checkerSig D fun d => !χ d) := by
  obtain ⟨h1', h2'⟩ := not_checkerboard h1 h2
  let r := D.circleRoot (D.checkerState χ)
  let r' := D.circleRoot (D.checkerState fun d => !χ d)
  have hr : D.IsCircleLabel (D.checkerState χ) r := isCircleLabel_circleRoot D _
  have hr' : D.IsCircleLabel (D.checkerState fun d => !χ d) r' := isCircleLabel_circleRoot D _
  let q := (taitForm D (D.checkerState χ) r).prod (taitForm D (D.checkerState fun d => !χ d) r')
  -- the functions on the faces of the two colours
  let Φ : (D.Dart → ℝ) × (D.Dart → ℝ) →ₗ[ℝ] (D.Dart → ℝ) :=
    { toFun := fun y d => if χ d = true then y.1 (r d) else y.2 (r' d)
      map_add' := fun y z => funext fun d => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> rfl
      map_smul' := fun k y => funext fun d => by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        split_ifs <;> rfl }
  have hmem : ∀ y, Φ y ∈ faceSpace D := by
    intro y d
    show (if χ (D.rot (D.edge d)) = true then y.1 (r (D.rot (D.edge d)))
      else y.2 (r' (D.rot (D.edge d)))) = if χ d = true then y.1 (r d) else y.2 (r' d)
    have hstep : ∀ (η : D.Dart → Bool), (∀ d, η (D.rot (D.edge d)) = η d) →
        (∀ d, η (D.edge d) = !η d) → η d = true → ∀ {ρ : D.Dart → D.Dart},
        D.IsCircleLabel (D.checkerState η) ρ → ρ (D.rot (D.edge d)) = ρ d := by
      intro η g1 g2 hd ρ hρ
      have hsm : D.smooth (D.checkerState η) (D.edge d) = D.rot (D.edge d) := by
        have hp : ∀ j, (D.isOver ((D.edge d).1, j) != η ((D.edge d).1, j)) =
            D.checkerState η (D.edge d).1 := by
          have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
              (∀ j, g (j + 1) = !g j) → ∀ j, (f j != g j) = (f 0 != g 0) := by decide
          exact key (fun j => D.isOver ((D.edge d).1, j)) (fun j => η ((D.edge d).1, j))
            (D.isOver_rot _) (fun j => D.checkerboard_rot g1 g2 ((D.edge d).1, j))
        have he : η (D.edge d) = false := by rw [g2, hd]; rfl
        unfold PD.smooth
        rw [if_pos]
        · rfl
        · rw [← hp (D.edge d).2, Prod.mk.eta, he, Bool.bne_false]
      rw [← hsm, hρ.apply_smooth]
      exact (hρ _ _).2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    rw [h1]
    cases hd : χ d
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
        hstep _ h1' h2' (by simp [hd]) hr']
    · rw [if_pos rfl, if_pos rfl, hstep _ h1 h2 hd hr]
  have hsurj : ∀ x ∈ faceSpace D, ∃ y, Φ y = x := by
    intro x hx
    have hfac : ∀ (η : D.Dart → Bool), (∀ d, η (D.rot (D.edge d)) = η d) →
        (∀ d, η (D.edge d) = !η d) → ∀ d,
        atTrue η x (D.circleRoot (D.checkerState η) d) = atTrue η x d := fun η g1 g2 d =>
      (atTrue_eq_of_circle g1 g2 hx (D.circleSetoid_circleRoot _ d)).symm
    refine ⟨(atTrue χ x, atTrue (fun d => !χ d) x), funext fun d => ?_⟩
    show (if χ d = true then atTrue χ x (r d) else atTrue (fun d => !χ d) x (r' d)) = x d
    rw [hfac χ h1 h2, hfac _ h1' h2']
    cases hd : χ d <;> simp [atTrue, hd]
  let Φ' := Φ.codRestrict (faceSpace D) hmem
  have hform : ((cornerForm D).restrict (faceSpace D)).comp Φ' =
      (-q).comp (Real.sqrt 2 • LinearMap.id) := by
    refine QuadraticMap.ext fun y => ?_
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [QuadraticMap.comp_apply, restrict_apply, LinearMap.smul_apply, LinearMap.id_apply,
      QuadraticMap.map_smul, hsq, smul_eq_mul]
    show cornerForm D (Φ y) = _
    have e1 := sum_wt_sq_of_true h1 h2 hr y.1
    have e2 := sum_wt_sq_of_true h1' h2' hr' y.2
    have hsplit : cornerForm D (Φ y) =
        (∑ d : D.Dart, (if χ d = true then wt D d * (y.1 (r d) - y.1 (r (D.opp d))) ^ 2 else 0)) +
          ∑ d : D.Dart,
            (if (!χ d) = true then wt D d * (y.2 (r' d) - y.2 (r' (D.opp d))) ^ 2 else 0) := by
      rw [cornerForm_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hopp : χ (D.opp d) = χ d := by
        rw [← D.rot_rot, D.checkerboard_rot h1 h2, D.checkerboard_rot h1 h2, Bool.not_not]
      show wt D d * ((if χ d = true then y.1 (r d) else y.2 (r' d)) -
        if χ (D.opp d) = true then y.1 (r (D.opp d)) else y.2 (r' (D.opp d))) ^ 2 = _
      rw [hopp]
      cases χ d <;> simp
    rw [hsplit, e1, e2]
    simp only [q, _root_.neg_apply, QuadraticMap.prod_apply]
    ring
  unfold cornerSig
  rw [← sig_comp_of_surjective _ Φ' (fun x => by
    obtain ⟨y, hy⟩ := hsurj x.1 x.2
    exact ⟨y, Subtype.ext hy⟩), hform, sig_comp_of_surjective _ _ (fun y =>
      ⟨(Real.sqrt 2)⁻¹ • y, by simp [smul_smul]⟩), sig_neg, sig_prod]
  rfl

section Resolve

variable (χ) (c : D.Crossing) (e : Bool)

/-- The colouring of the darts of a smoothed diagram by the colours of the darts they come
from. -/
def resolveColour : (D.resolve c e).Dart → Bool := fun x => χ (D.resolveDart c e x)

/-- The state of the inherited colouring is the restriction of the state. -/
theorem checkerState_resolveColour :
    (D.resolve c e).checkerState (resolveColour χ c e) =
      fun i => D.checkerState χ (PD.skip c i) :=
  rfl

variable {χ}

/-- The inherited colouring is a checkerboard colouring. -/
theorem resolveColour_checkerboard (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) :
    (∀ x, resolveColour χ c e ((D.resolve c e).rot ((D.resolve c e).edge x)) =
        resolveColour χ c e x) ∧
      ∀ x, resolveColour χ c e ((D.resolve c e).edge x) = !resolveColour χ c e x := by
  have hedge : ∀ d, d.1 ≠ c → χ (D.resolveEdge c e d) = !χ d := by
    intro d hd
    unfold PD.resolveEdge
    rw [if_neg hd]
    split_ifs <;> simp [h2, D.checkerboard_smooth h1 h2]
  have hrot := D.checkerboard_rot h1 h2
  have e2 : ∀ x, resolveColour χ c e ((D.resolve c e).edge x) = !resolveColour χ c e x := by
    intro x
    unfold resolveColour
    rw [D.resolveDart_edge c e x, hedge _ (PD.skip_ne c x.1)]
  refine ⟨fun x => ?_, e2⟩
  have hr : ∀ y, resolveColour χ c e ((D.resolve c e).rot y) = !resolveColour χ c e y := fun y =>
    hrot (D.resolveDart c e y)
  rw [hr, e2, Bool.not_not]

/-- A sum over the crossings, split at one of them. -/
theorem sum_crossing_skip (f : D.Crossing → ℝ) :
    ∑ k, f k = f c + ∑ i : (D.resolve c e).Crossing, f (PD.skip c i) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => PD.skip c i)
    (fun i _ => Finset.mem_erase.2 ⟨PD.skip_ne c i, Finset.mem_univ _⟩)
    (fun i _ j _ h => PD.skip_injective c h) (fun k hk => ?_) fun i _ => rfl
  exact ⟨PD.unskip c k (Finset.mem_erase.1 hk).1, Finset.mem_univ _, PD.skip_unskip c k _⟩

/-- Circles of a state of the smoothed diagram, in terms of those of the diagram. -/
theorem circleSetoid_resolve_iff {s : D.State} (hs : s c = e) (x y : (D.resolve c e).Dart) :
    StateCircles.circleSetoid (D.resolve c e).edge
        ((D.resolve c e).smooth fun i => s (PD.skip c i)) x y ↔
      StateCircles.circleSetoid D.edge (D.smooth s) (D.resolveDart c e x)
        (D.resolveDart c e y) := by
  rw [← PD.circleRel_iff_circleSetoid, ← PD.circleRel_iff_circleSetoid]
  exact D.circleRel_resolve_iff c e hs x y

/-- **Deletion.**  The smoothing that the state of the colouring has at `c` deletes the edge of
`c`. -/
theorem checkerSig_resolve_self {I : Type*} [Fintype I] [DecidableEq I] {r : D.Dart → I}
    (hr : D.IsCircleLabel (D.checkerState χ) r) :
    checkerSig (D.resolve c (D.checkerState χ c)) (resolveColour χ c _) =
      sig (edgeForm (fun k : D.Crossing => r (k, 0)) (fun k => r (k, 2))
        (update (fun k => stateWeight (D.checkerState χ k)) c 0)) := by
  have hr' : (D.resolve c (D.checkerState χ c)).IsCircleLabel
      ((D.resolve c (D.checkerState χ c)).checkerState (resolveColour χ c _))
      (r ∘ D.resolveDart c (D.checkerState χ c)) := by
    intro x y
    rw [checkerState_resolveColour]
    exact (hr _ _).trans
      (circleSetoid_resolve_iff (s := D.checkerState χ) c _ rfl x y).symm
  rw [checkerSig_eq hr']
  congr 1
  refine QuadraticMap.ext fun y => ?_
  rw [taitForm, edgeForm_apply, edgeForm_apply, sum_crossing_skip c (D.checkerState χ c)]
  simp only [update_self, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [update_of_ne (PD.skip_ne c i)]
  rfl

/-- When the two circles at `c` differ, flipping the state at `c` merges them. -/
theorem circleSetoid_update_iff (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State)
    (hne : ¬ StateCircles.circleSetoid D.edge (D.smooth s) (c, 0) (c, 2)) (x y : D.Dart) :
    StateCircles.circleSetoid D.edge (D.smooth (update s c (!s c))) x y ↔
      StateCircles.circleSetoid D.edge (D.smooth s) x y ∨
        ((StateCircles.circleSetoid D.edge (D.smooth s) x (c, 0) ∨
            StateCircles.circleSetoid D.edge (D.smooth s) x (c, 2)) ∧
          (StateCircles.circleSetoid D.edge (D.smooth s) y (c, 0) ∨
            StateCircles.circleSetoid D.edge (D.smooth s) y (c, 2))) := by
  simp only [← PD.circleRel_iff_circleSetoid] at hne ⊢
  cases hs : s c
  · rcases PD.circleRel_merge_or_split_of_checkerboard h1 h2 s c hs with ⟨-, -, h⟩ | ⟨h, -, -⟩
    · exact h x y
    · exact absurd h hne
  · have hup : update (update s c false) c true = s := by
      rw [update_idem, ← hs, update_eq_self]
    rcases PD.circleRel_merge_or_split_of_checkerboard h1 h2 (update s c false) c
        (update_self c false s) with ⟨-, h, -⟩ | ⟨-, -, h⟩
    · rw [hup] at h
      exact absurd h hne
    · rw [hup] at h
      exact h x y

/-- **Contraction.**  If the edge of `c` is not a loop, the other smoothing contracts it. -/
theorem checkerSig_resolve_not (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {I : Type*} [Fintype I] [DecidableEq I] {r : D.Dart → I}
    (hr : D.IsCircleLabel (D.checkerState χ) r) (hab : r (c, 0) ≠ r (c, 2)) :
    checkerSig (D.resolve c (!D.checkerState χ c)) (resolveColour χ c _) =
      sig (contractForm (fun k : D.Crossing => r (k, 0)) (fun k => r (k, 2))
        (fun k => stateWeight (D.checkerState χ k)) c) := by
  let q : I → I := fun i => if i = r (c, 0) then r (c, 2) else i
  have hq : ∀ x y, q (r x) = q (r y) ↔ r x = r y ∨
      ((r x = r (c, 0) ∨ r x = r (c, 2)) ∧ (r y = r (c, 0) ∨ r y = r (c, 2))) := by
    intro x y
    simp only [q]
    by_cases hx : r x = r (c, 0) <;> by_cases hy : r y = r (c, 0)
    · simp [hx, hy]
    · simp [hx, hy, eq_comm (a := r (c, 2)), Ne.symm hy]
    · simp [hx, hy]
    · simp only [hx, hy, if_false, false_or]
      exact ⟨Or.inl, fun h => h.elim id fun h => h.1.trans h.2.symm⟩
  have hs : update (D.checkerState χ) c (!D.checkerState χ c) c = !D.checkerState χ c :=
    update_self _ _ _
  have hr' : (D.resolve c (!D.checkerState χ c)).IsCircleLabel
      ((D.resolve c (!D.checkerState χ c)).checkerState (resolveColour χ c _))
      (q ∘ r ∘ D.resolveDart c (!D.checkerState χ c)) := by
    intro x y
    have hst : (fun i => D.checkerState χ (PD.skip c i)) =
        fun i => update (D.checkerState χ) c (!D.checkerState χ c) (PD.skip c i) :=
      funext fun i => (update_of_ne (PD.skip_ne c i) _ _).symm
    rw [checkerState_resolveColour, hst]
    refine Iff.trans ?_ (circleSetoid_resolve_iff (s := update (D.checkerState χ) c
      (!D.checkerState χ c)) c _ hs x y).symm
    rw [circleSetoid_update_iff c h1 h2 _ (fun h => hab ((hr _ _).2 h))]
    show q (r _) = q (r _) ↔ _
    rw [hq, hr, hr, hr, hr, hr]
  rw [checkerSig_eq hr']
  congr 1
  refine QuadraticMap.ext fun y => ?_
  rw [taitForm, contractForm, edgeForm_apply, edgeForm_apply,
    sum_crossing_skip c (!D.checkerState χ c)]
  simp only [if_neg hab.symm, if_true, sub_self, zero_pow two_ne_zero, mul_zero, zero_add,
    Function.comp_apply]
  rfl

end Resolve

end Goeritz
