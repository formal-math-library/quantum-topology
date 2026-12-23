/-
The mirror of a strand code and the mirror image of a diagram.
-/
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.FloerAnalysis.BDC.MirrorRank
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.CodeMirror
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.RayCircles

/-!
# The mirror of a strand code is the strand code of the mirror image

A plane diagram whose meetings with a ray and whose crossings are numbered has a strand code
(`IsCode`), and a code as a link diagram (`Diagram.PD`, read off by `IsMarking`).  In the strand
code the upper passage through a crossing has the name `true` and the lower one the name `false`;
the mirror image exchanges them.

## Main results

* `Published2.Links.StrandCode.isCode_mirror_iff`: a strand code belongs to a plane diagram exactly
  when its mirror, with the two names exchanged, belongs to the mirror image.
* `Published2.Links.StrandCode.isCode_mirror_and_isMarking_mirror`: the mirror of the strand code
  and the mirror image of the link diagram (`Diagram.PD.mirror`) belong to one plane diagram.
* `Published2.Links.StrandCode.exists_arcMap_mirror`: one map from the segments to the arcs matches
  the circles of the strand code with those of the link diagram, and the circles of the mirror of
  the strand code with those of the mirror image of the link diagram.
-/

open Diagram FloerLinks.GrigsbyNi.Seam KhovanovB Reidemeister

namespace Published2.Links.StrandCode

variable {k n m : ℕ} {P : PlaneDiagram k} {α : ℝ} {x : Fin n → Fin k × ℝ}
  {pt : Fin m → Bool → Fin k × ℝ}

/-- The nodes with the names of the two passages through every crossing exchanged. -/
def exchange : Node n m ≃ Node n m :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).prodCongr Bool.involutive_not.toPerm)

/-- The strand code with the names of the two passages through every crossing exchanged. -/
def renamed (S : StrandCode n m) : StrandCode n m where
  succ := exchange.permCongr S.succ
  oriented := S.oriented

/-- A node whose name is exchanged keeps its place when the numbering is exchanged too. -/
theorem pos_exchange (q : Node n m) :
    pos x (fun c b => pt c !b) (exchange q) = pos x pt q := by
  rcases q with j | ⟨c, b⟩ <;> simp [exchange, pos]

/-- The numbering of the mirror image: the upper passages become the lower ones. -/
theorem isRayData_mirror (h : IsRayData P α x pt) :
    IsRayData P.mirror α x fun c b => pt c !b where
  avoid := h.avoid
  mono := h.mono
  ray := h.ray
  hits := h.hits
  transverse := h.transverse
  off := h.off
  shadow c := (h.shadow c).symm
  branches c hs := h.branches c hs.symm
  over c := ⟨⟨_, _, (h.shadow c).symm, fun hs => h.branches c hs.symm⟩,
    (P.isOver_xor (h.shadow c) (h.branches c)).1 (h.over c)⟩
  bij := h.bij.congr fun c _ => h.shadow c
  meets := h.meets

/-- Whether the lower velocity turns to the upper one is answered in opposite ways in the two
orders of the velocities. -/
theorem decide_planeDet_swap (h : IsRayData P α x pt) (c : Fin m) :
    decide (0 < planeDet (deriv (P (pt c true).1) (pt c true).2)
        (deriv (P (pt c false).1) (pt c false).2)) =
      !decide (0 < planeDet (deriv (P (pt c false).1) (pt c false).2)
        (deriv (P (pt c true).1) (pt c true).2)) := by
  have hne := planeDet_ne_zero_of_linearIndependent (P.transversal (h.shadow c) (h.branches c))
  rw [planeDet_swap (deriv (P (pt c true).1) (pt c true).2), ← decide_not, decide_eq_decide,
    not_lt, neg_nonpos]
  exact ⟨le_of_lt, fun h' => h'.lt_of_ne' hne⟩

/-- The next point on a circle does not depend on how the points are named. -/
theorem isNextPassage_comp_iff {κ Q Q' : Type*} (T : κ → ℝ) (p : Q' → κ × ℝ) (e : Q ≃ Q')
    (a b : Q) : IsNextPassage T (p ∘ e) a b ↔ IsNextPassage T p (e a) (e b) := by
  refine and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  exact e.forall_congr_left.trans (by simp)

/-- **The mirror of a strand code is the strand code of the mirror image.**  For every plane diagram
with numbered crossings and numbered meetings with a ray, a strand code `S` is the one of the
diagram exactly when the mirror of `S`, with the names of the two passages through every crossing
exchanged, is the one of the mirror image of the diagram. -/
theorem isCode_mirror_iff (h : IsRayData P α x pt) (S : StrandCode n m) :
    IsCode P.mirror x (fun c b => pt c !b) (renamed S.mirror) ↔ IsCode P x pt S := by
  have hnext : ∀ q, IsNextPassage (period k) (pos x fun c b => pt c !b) (exchange q)
      ((renamed S.mirror).succ (exchange q)) ↔ IsNextPassage (period k) (pos x pt) q (S.succ q) :=
    fun q => by
      rw [show (renamed S.mirror).succ (exchange q) = exchange (S.succ q) by
        simp [renamed, StrandCode.mirror], ← isNextPassage_comp_iff]
      exact iff_of_eq (congrArg (IsNextPassage _ · _ _) (funext pos_exchange))
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun q => (hnext q).1 (h1 _), fun c => Bool.not_inj
      ((h2 c).trans (decide_planeDet_swap h c))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun q => ?_, fun c => (congrArg not (h2 c)).trans (decide_planeDet_swap h c).symm⟩
    obtain ⟨q, rfl⟩ := exchange.surjective q
    exact (hnext q).2 (h1 q)

variable {D : PD} {o : D.Orientation} {comp : D.Dart → Fin k} {par : D.Dart → ℝ}
  {loop : Fin D.loops → Fin k}

/-- **The two mirrors belong to one plane diagram.**  If the strand code `S` and the link diagram
`D` are read off one plane diagram, then the mirror of `S`, with the names of the two passages
through every crossing exchanged, and the mirror image of `D` are read off one plane diagram: the
first one with over and under exchanged at every crossing. -/
theorem isCode_mirror_and_isMarking_mirror {S : StrandCode n m} (h : IsRayData P α x pt)
    (hS : IsCode P x pt S) (hm : D.IsMarking o P comp par) :
    IsCode P.mirror x (fun c b => pt c !b) (renamed S.mirror) ∧
      D.mirror.IsMarking ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ P.mirror comp par :=
  ⟨(isCode_mirror_iff h S).2 hS, hm.mirror⟩

/-- Two arcs lie on one circle of the mirror image exactly when they do for the opposite state of
the diagram. -/
theorem circleOf_mirror_iff (D : PD) (s : D.State) (a b : D.Edge) :
    D.mirror.circleOf (fun c => !s c) a = D.mirror.circleOf (fun c => !s c) b ↔
      D.circleOf s a = D.circleOf s b := by
  rw [← FloerAnalysis.BDC.mirrorCircle_circleOf, ← FloerAnalysis.BDC.mirrorCircle_circleOf]
  exact (FloerAnalysis.BDC.mirrorCircle D s).injective.eq_iff

/-- **The circles of the two mirrors are the same.**  Let `S` be the strand code and `D` the code as
a link diagram of one plane diagram.  One map from the segments of the strand code onto the arcs of
`D`, with one numbering of the crossings, matches the circles of every state of `S` with those of
`D`, and those of the mirror of `S` with those of the mirror image of `D`. -/
theorem exists_arcMap_mirror {S : StrandCode n m} (h : IsRayData P α x pt) (hS : IsCode P x pt S)
    (hm : D.IsMarking o P comp par) (hl : Function.Injective loop)
    (hfree : ∀ l t, P (loop l) t ∉ P.crossings)
    (hloop : ∀ i, (∀ t, P i t ∉ P.crossings) → ∃ l, loop l = i) :
    ∃ (π : Fin m ≃ D.Crossing) (φ : Node n m → D.Edge), Function.Surjective φ ∧
      (∀ s z z', S.circ s z = S.circ s z' ↔
        D.circleOf (CubeRelabel.relabelState π s) (φ z) =
          D.circleOf (CubeRelabel.relabelState π s) (φ z')) ∧
      ∀ s z z', S.mirror.circ s z = S.mirror.circ s z' ↔
        D.mirror.circleOf (CubeRelabel.relabelState π s) (φ z) =
          D.mirror.circleOf (CubeRelabel.relabelState π s) (φ z') := by
  obtain ⟨π, φ, hφ, -, hc, -⟩ := hS.exists_arcMap h hm hl hfree hloop
  refine ⟨π, φ, hφ, hc, fun s z z' => ?_⟩
  have e : (fun c => !CubeRelabel.relabelState π (fun c => !s c) c) =
      CubeRelabel.relabelState π s := funext fun c => by simp
  rw [S.circ_mirror_iff, hc, ← circleOf_mirror_iff]
  exact iff_of_eq (congrArg (fun t : D.State =>
    D.mirror.circleOf t (φ z) = D.mirror.circleOf t (φ z')) e)

end Published2.Links.StrandCode
