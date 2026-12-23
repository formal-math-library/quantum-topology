/-
The model graph in the double of a handlebody and the official pairing of two graphs.
-/
import Canon.Lemmas.Links2.Proofs.HandlebodyPairing.Passages
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.WordValue

/-!
# The model graph is a pairing

The proofs about the Johnson filtration draw one closed graph, `Canon.JohnsonModel.diagram`: a spine
of a handlebody with two coupons, its mirror image, and surgery circles round the right legs of all
holes.  The official notion `Published2.HandlebodyPairing.pairing` glues any two graphs in a
handlebody and in its mirror image.  The discs that cut the right legs of the spine make the first
one an example of the second.

## Main definitions

* `Published2.Links.HandlebodyPairing.discs`: the discs that cut the right legs.
* `Published2.Links.HandlebodyPairing.cutSpine`: the spine cut open along these discs.
* `Published2.Links.HandlebodyPairing.cutMirror`: its mirror image, cut open and bent down.

## Main results

* `Published2.Links.HandlebodyPairing.isotopicB_graph_diagram`: the model graph is the pairing of
  the two.
-/

universe w' w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.HandlebodyPairing

open Canon Canon.SlicedTangle RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon.JohnsonModel (Layout Colouring Boxes holes diagram mem_holes holes_eq_nil holes_succ)
open Published2.HandlebodyPairing hiding ends
open Published2.Links.RibbonTangles

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  {l : Layout} (Q : Colouring l κ)

/-! ### The discs -/

/-- The discs that cut the right legs of the holes `i` with `a ≤ i < b`, the highest hole first. -/
def discs (a b : ℕ) : List (κ × TangleEnd κ) :=
  (holes l a b).map fun i => (Q.circle i, (Q.legEnd i true).flip)

/-- The discs above the hole of the pair, at this hole and below it. -/
theorem discs_genus : discs Q 0 l.genus = discs Q (l.pair + 1) l.genus ++
    (Q.circle ⟨l.pair, l.pair_lt⟩, Q.right.flip) :: discs Q 0 l.pair := by
  have h : holes l 0 l.genus = holes l (l.pair + 1) l.genus ++ holes l 0 (l.pair + 1) := by
    refine (JohnsonModel.eq_holes (List.pairwise_append.2 ⟨JohnsonModel.pairwise_holes,
      JohnsonModel.pairwise_holes, fun i hi j hj => Fin.lt_def.2 ?_⟩) fun i => ?_).symm
    · exact (mem_holes.1 hj).2.trans_le (mem_holes.1 hi).1
    · simp only [List.mem_append, mem_holes]
      omega
  rw [discs, h, holes_succ (Nat.zero_le _) l.pair_lt]
  simp [discs, Colouring.legEnd]

/-- The ends of loops that are cut at their right legs are the legs. -/
theorem cutEnds_discs {a b : ℕ} (hp : ∀ i ∈ holes l a b, i.1 ≠ l.pair) (p : List (TangleEnd κ)) :
    cutEnds p (discs Q a b) = Q.legPairs (holes l a b) ++ p := by
  rw [discs]
  generalize holes l a b = s at hp
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hi := hp i (by simp)
    rw [List.map_cons, cutEnds, ih fun j hj => hp j (by simp [hj])]
    simp [Colouring.legPairs, Colouring.legEnd, hi, TangleEnd.flip_flip]

/-- The handles of the model are the handles at the discs. -/
theorem map_handlesWord (w : List (Slice κ Coupon)) {a top : ℕ} (htop : top ≤ l.genus) (b : ℕ)
    (hab : a ≤ b) : b ≤ top → (∀ i, a ≤ i → i < b → i ≠ l.pair) →
      (handlesWord w (discs Q a b)).map (Slice.whisker · (Q.legPairs (holes l b top))
          (dualEnds (Q.legPairs (holes l b top)))) =
        w.map (Slice.whisker · (Q.legPairs (holes l a top))
          (dualEnds (Q.legPairs (holes l a top)))) ++ JohnsonModel.handlesWord Q a top b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h : JohnsonModel.handlesWord (Coupon := Coupon) Q a top a = [] := by
      cases a with
      | zero => rfl
      | succ a => rw [JohnsonModel.handlesWord, dif_neg (by omega)]
    intros
    rw [h, discs, holes_eq_nil le_rfl]
    simp [handlesWord]
  | succ b hab ih =>
    intro hb hp
    have hb' : b < l.genus := by omega
    have hi : b ≠ l.pair := hp b hab (Nat.lt_succ_self b)
    have e : Q.legPairs (holes l b top) = Q.legPairs (holes l (b + 1) top) ++
        [Q.left ⟨b, hb'⟩, (Q.left ⟨b, hb'⟩).flip] := by
      rw [Q.legPairs_holes (show b < top by omega) hb']
      simp [Colouring.legEnd, hi]
    rw [JohnsonModel.handlesWord, dif_pos ⟨by omega, hb'⟩, ← List.append_assoc,
      ← ih (by omega) fun i h h' => hp i h (by omega), e, discs, holes_succ hab hb',
      List.map_cons, handlesWord]
    simp [discs, handleWord, JohnsonModel.handleWord, JohnsonModel.circleWord, Colouring.legEnd, hi,
      Slice.whisker, Function.comp_def, dualEnds, Colouring.mirrorEnds, TangleEnd.flip_flip]

/-! ### The two graphs -/

/-- The ends of the lower coupon: the legs of the pair and the ends at the discs below. -/
theorem lowerEnds_eq : Q.lowerEnds =
    Q.left ⟨l.pair, l.pair_lt⟩ :: Q.right :: cutEnds (List.ofFn Q.point) (discs Q 0 l.pair) := by
  rw [cutEnds_discs Q fun i hi => (mem_holes.1 hi).2.ne, Q.lowerEnds_eq, Colouring.pointRow,
    holes_succ (Nat.zero_le _) l.pair_lt]
  simp [Colouring.legPairs, Colouring.legEnd]

/-- The lower ends of the upper coupon: the legs of the pair. -/
theorem middleEnds_eq : Q.middleEnds = [Q.left ⟨l.pair, l.pair_lt⟩, Q.right] := by
  simp [Colouring.middleEnds, Colouring.legEnd]

/-- The upper ends of the upper coupon: the ends at the discs above. -/
theorem upperEnds_eq : Q.upperEnds = cutEnds [] (discs Q (l.pair + 1) l.genus) := by
  rw [cutEnds_discs Q fun i hi => by have := (mem_holes.1 hi).1; omega, Q.upperEnds_eq,
    List.append_nil]

variable (B : Boxes Q Coupon)

/-- The coupons of the spine and of its mirror image lead between the legs and the ends at the
discs. -/
theorem isPath_coupons :
    IsPath [] [⟨[], .coupon B.lower, []⟩] (Q.left ⟨l.pair, l.pair_lt⟩ :: Q.right ::
        cutEnds (List.ofFn Q.point) (discs Q 0 l.pair)) ∧
      IsPath [] [⟨[], .coupon B.lowerMirror, []⟩]
        (dualEnds (cutEnds (List.ofFn Q.point) (discs Q 0 l.pair)) ++
          [Q.right.flip, (Q.left ⟨l.pair, l.pair_lt⟩).flip]) ∧
      IsPath [Q.left ⟨l.pair, l.pair_lt⟩, Q.right] [⟨[], .coupon B.upper, []⟩]
        (cutEnds [] (discs Q (l.pair + 1) l.genus)) ∧
      IsPath [Q.right.flip, (Q.left ⟨l.pair, l.pair_lt⟩).flip] [⟨[], .coupon B.upperMirror, []⟩]
        (dualEnds (cutEnds [] (discs Q (l.pair + 1) l.genus))) := by
  simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, lowerEnds_eq, middleEnds_eq,
    upperEnds_eq, Colouring.mirrorEnds_eq_dualEnds, dualEnds]

/-- The spine cut open along the discs: the lower coupon, the right leg of the pair cut at its disc,
and the upper coupon. -/
def cutSpine : SlicedTangle κ Coupon [] (cutEnds (List.ofFn Q.point) (discs Q 0 l.genus)) :=
  ⟨cutWord (Q.left ⟨l.pair, l.pair_lt⟩) Q.right (cutEnds (List.ofFn Q.point) (discs Q 0 l.pair))
    [⟨[], .coupon B.lower, []⟩] [⟨[], .coupon B.upper, []⟩],
      discs_genus Q ▸ isPath_cutWord _ (isPath_coupons Q B).1 (isPath_coupons Q B).2.2.1⟩

/-- The mirror image of the spine cut open along the discs, with its ends bent to the left and down
to be glued to those of the spine. -/
def cutMirror : SlicedTangle κ Coupon (cutEnds (List.ofFn Q.point) (discs Q 0 l.genus)) [] :=
  let M : SlicedTangle κ Coupon [] (dualEnds (cutEnds (List.ofFn Q.point) (discs Q 0 l.genus))) :=
    ⟨mirrorWord (Q.left ⟨l.pair, l.pair_lt⟩) Q.right
      (dualEnds (cutEnds (List.ofFn Q.point) (discs Q 0 l.pair)))
      [⟨[], .coupon B.lowerMirror, []⟩] [⟨[], .coupon B.upperMirror, []⟩],
        discs_genus Q ▸ isPath_mirrorWord _ (isPath_coupons Q B).2.1 (isPath_coupons Q B).2.2.2⟩
  ((M.whiskerLeft _).copy (List.append_nil _) rfl).comp (nestedMaxima _)

/-! ### The pairing -/

/-- The slices of the model graph, with its handles at the discs. -/
theorem slices_diagram : (diagram Q B).slices =
    [⟨[], .coupon B.lower, []⟩] ++
      ([⟨[], .coupon B.lowerMirror, []⟩].map (Slice.whisker · (Q.left ⟨l.pair, l.pair_lt⟩ ::
          Q.right :: cutEnds (List.ofFn Q.point) (discs Q 0 l.pair)) [])
      ++ ((handlesWord (capsWord (List.ofFn Q.point)) (discs Q 0 l.pair)).map (Slice.whisker ·
            [Q.left ⟨l.pair, l.pair_lt⟩, Q.right] [Q.right.flip, (Q.left ⟨l.pair, l.pair_lt⟩).flip])
        ++ ((encirclingWord true [Q.right, Q.right.flip] (Q.circle ⟨l.pair, l.pair_lt⟩)).map
              (Slice.whisker · [Q.left ⟨l.pair, l.pair_lt⟩] [(Q.left ⟨l.pair, l.pair_lt⟩).flip])
          ++ ([⟨[], .coupon B.upper, []⟩].map
                (Slice.whisker · [] [Q.right.flip, (Q.left ⟨l.pair, l.pair_lt⟩).flip])
            ++ ([⟨[], .coupon B.upperMirror, []⟩].map
                  (Slice.whisker · (cutEnds [] (discs Q (l.pair + 1) l.genus)) [])
              ++ handlesWord [] (discs Q (l.pair + 1) l.genus)))))) := by
  have hP : Q.legPairs (holes l l.pair (l.pair + 1)) = [Q.left ⟨l.pair, l.pair_lt⟩, Q.right] := by
    rw [← Q.middleEnds_eq, middleEnds_eq]
  have h₀ := map_handlesWord (Coupon := Coupon) Q (capsWord (List.ofFn Q.point)) (a := 0)
    (top := l.pair + 1) l.pair_lt l.pair (Nat.zero_le _) (Nat.le_succ _) fun i _ h => h.ne
  have h₁ := map_handlesWord (Coupon := Coupon) Q [] (a := l.pair + 1) le_rfl l.genus l.pair_lt
    le_rfl fun i h _ => by omega
  have h₂ := JohnsonModel.pointCaps_eq (Coupon := Coupon) Q l.points le_rfl
  rw [List.take_of_length_le (by simp), Colouring.mirrorEnds_eq_dualEnds] at h₂
  rw [← h₂, hP] at h₀
  rw [holes_eq_nil le_rfl] at h₁
  simp [Colouring.legPairs, dualEnds] at h₀ h₁
  rw [h₀, h₁]
  simp [diagram, JohnsonModel.word, JohnsonModel.circleWord, Colouring.legEnd,
    Colouring.mirrorEnds_eq_dualEnds, dualEnds, lowerEnds_eq, middleEnds_eq, upperEnds_eq,
    Slice.whisker]

/-- The model graph is the cut spine, the passages at the discs and the cut mirror image. -/
theorem wordIsotopic_diagram : WordIsotopic [] []
    ((cutSpine Q B).slices ++ (passagesWord (List.ofFn Q.point) (discs Q 0 l.genus) ++
      (cutMirror Q B).slices)) (diagram Q B).slices := by
  obtain ⟨h, h', k, k'⟩ := isPath_coupons Q B
  have e := wordIsotopic_pairing (Q.circle ⟨l.pair, l.pair_lt⟩) h h' k k'
  rw [← slices_diagram, ← discs_genus] at e
  exact e

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (F : κ → C)
  (G : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    BracketedColour C (s.map (Prod.map F _root_.id)) (t.map (Prod.map F _root_.id)))
  {P : FreeMonoidalCategory (C × Bool)}
  (hP : ends P = (List.ofFn Q.point).map (Prod.map F _root_.id))

include hP in
/-- **The model graph is the official pairing of the cut spine and its mirror image.**  This holds
for every genus, number of points, colouring and choice of coupons, once the colours are read as
objects and the coupons as coupons of ribbon graphs.  The discs are those through the right legs of
all holes, with the circles of the model, and the points are the common ends on the boundary. -/
theorem isotopicB_graph_diagram : IsotopicB
    (graph F G (X := .unit) (Y := .unit) rfl rfl (diagram Q B))
    (pairing P (discRows ((discs Q 0 l.genus).map (Prod.map F (Prod.map F _root_.id))))
      (graph F G rfl (by rw [ends_discRows_left, hP, cutEnds_map]) (cutSpine Q B))
      (graph F G (by rw [ends_discRows_right, hP, cutEnds_map]) rfl (cutMirror Q B))) := by
  obtain ⟨h, _, e⟩ := wordIsotopic_diagram Q B
  have hD := isDrawnBy_passages P ((discs Q 0 l.genus).map (Prod.map F (Prod.map F _root_.id)))
  rw [hP, passagesWord_map F G] at hD
  have hT := (isDrawnBy_graph F G (X := .unit) rfl (by rw [ends_discRows_left, hP, cutEnds_map])
    (cutSpine Q B)).comp (hD.comp (isDrawnBy_graph F G (Y := .unit)
      (by rw [ends_discRows_right, hP, cutEnds_map]) rfl (cutMirror Q B)))
  rw [← List.map_append, ← List.map_append] at hT
  exact (isotopicB_graph F G rfl rfl e).symm.trans
    ((isDrawnBy_graph F G rfl rfl ⟨_, h⟩).isotopicB hT)

end Published2.Links.HandlebodyPairing
