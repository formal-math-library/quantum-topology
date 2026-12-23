/-
Resolutions of a link diagram seen as a tangle without end points.
-/
import Canon.Khovanov.ArcAlgebra.Link
import Canon.Lemmas.Khovanov.ArcAlgebra.SaddleEdgeCoeff
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Tangle.LinkCode

/-!
# The resolutions of a link diagram as a tangle diagram

A link diagram code is a tangle code without end points, and there is one matching of no points.
So the generators at a resolution are the labellings of the circles of the smoothing, and the
saddles have the matrix of Khovanov's edge maps.

## Main definitions and results

* `KhovanovArc.linkCircleEquiv`, `KhovanovArc.linkGeneratorEquiv`: the circles and the generators.
* `KhovanovArc.linkLabel_degree`: the degree is height minus quantum degree.
* `KhovanovArc.saddleCoeff_ofLinkCode`: the saddle is the edge map.
-/

open TangleB Function

noncomputable section

namespace KhovanovArc

/-- There is at most one matching of no points. -/
instance instSubsingletonMatchingZero : Subsingleton (Matching 0) :=
  ⟨fun _ _ => Subtype.ext (funext fun p => p.elim (fun i => i.elim0) fun i => i.elim0)⟩

/-- The matching of no points. -/
def emptyMatching : Matching 0 :=
  ⟨id, fun p => p.elim (fun i => i.elim0) fun i => i.elim0,
    fun p => p.elim (fun i => i.elim0) fun i => i.elim0,
    fun p => p.elim (fun i => i.elim0) fun i => i.elim0⟩

variable (D : Diagram.PD)

/-- The circle of the smoothing through a point of the tangle code. -/
def linkPointCircle (s : D.State) : Point (linkTangle D) → D.Circle s
  | Sum.inl (Sum.inl d) => D.dartCircle s d
  | Sum.inl (Sum.inr p) => p.elim (fun i => i.elim0) fun i => i.elim0
  | Sum.inr l => D.loopCircle s l

/-- The resolutions of the tangle code are the smoothings of the link code. -/
theorem smooth_ofLinkCode (s : D.State) (d : D.Dart) :
    PD.smooth (linkTangle D) s d = D.smooth s d := by
  have h : PD.isOver (linkTangle D) d = D.isOver d := (D.isOver_eq d.1 d.2).symm
  unfold PD.smooth Diagram.PD.smooth
  rw [h]
  rfl

/-- Points on one circle of the closure give one circle of the smoothing. -/
theorem linkPointCircle_eq {s : D.State} {a c : Matching 0} {x y : Point (linkTangle D)}
    (h : circleSetoid (linkTangle D) (closing (linkTangle D) s a c) x y) :
    linkPointCircle D s x = linkPointCircle D s y := by
  induction h with
  | rel x y h =>
    rcases x with (d | i | i) | l <;> rcases y with (d' | j | j) | l'
    all_goals first | exact i.elim0 | exact j.elim0 | skip
    · rcases h with h | h
      · obtain rfl : d' = D.edge d := Sum.inl_injective h
        exact (D.dartCircle_edge s d).symm
      · obtain rfl : d' = D.smooth s d :=
          (Sum.inl_injective (h : Sum.inl d' = Sum.inl (PD.smooth (linkTangle D) s d))).trans
            (smooth_ofLinkCode D s d)
        exact (D.dartCircle_smooth s d).symm
    all_goals exact h.elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Darts on one circle of the smoothing are on one circle of the closure. -/
theorem circleSetoid_of_dartCircle_eq {s : D.State} (a c : Matching 0) {d d' : D.Dart}
    (h : D.dartCircle s d = D.dartCircle s d') :
    circleSetoid (linkTangle D) (closing (linkTangle D) s a c) (Sum.inl (Sum.inl d))
      (Sum.inl (Sum.inl d')) := by
  have h' : Relation.EqvGen (fun d d' : D.Dart => d' = D.edge d ∨ d' = D.smooth s d) d d' :=
    (D.dartCircle_eq_iff_circleSetoid s d d').1 h
  clear h
  induction h' with
  | rel u v h =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (congrArg Sum.inl (smooth_ofLinkCode D s u).symm)
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- The circles of a resolution closed by the empty matchings are those of the smoothing. -/
def linkCircleEquiv (s : D.State) (a c : Matching 0) :
    Circle (linkTangle D) s a c ≃ D.Circle s :=
  Equiv.ofBijective (Quotient.lift (linkPointCircle D s) fun _ _ h => linkPointCircle_eq D h) <| by
    constructor
    · intro x y h
      induction x, y using Quotient.inductionOn₂ with
      | h x y =>
        refine Quotient.sound ?_
        change linkPointCircle D s x = linkPointCircle D s y at h
        rcases x with (d | i | i) | l <;> rcases y with (d' | j | j) | l'
        all_goals first | exact i.elim0 | exact j.elim0 | skip
        · exact circleSetoid_of_dartCircle_eq D a c h
        · exact absurd h (D.dartCircle_ne_loopCircle s d l')
        · exact absurd h.symm (D.dartCircle_ne_loopCircle s d' l)
        · rw [D.loopCircle_injective s h]
    · intro C
      rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨Quotient.mk _ (Sum.inl (Sum.inl d)), rfl⟩
      · exact ⟨Quotient.mk _ (Sum.inr l), rfl⟩

/-- The generators at a resolution are the labellings of the circles of the smoothing. -/
def linkGeneratorEquiv (s : D.State) : Generator (linkTangle D) s ≃ (D.Circle s → Bool) where
  toFun v C := v.2 ((linkCircleEquiv D s v.1.1 v.1.2).symm C)
  invFun ℓ := ⟨(emptyMatching, emptyMatching), fun C =>
    ℓ (linkCircleEquiv D s emptyMatching emptyMatching C)⟩
  left_inv v := by
    obtain ⟨⟨a, c⟩, ℓ⟩ := v
    obtain rfl : a = emptyMatching := Subsingleton.elim _ _
    obtain rfl : c = emptyMatching := Subsingleton.elim _ _
    simp only [Equiv.symm_apply_apply]
    rfl
  right_inv ℓ := funext fun C => by simp

/-- The enhanced state of a generator. -/
def linkLabel (s : D.State) (v : Generator (linkTangle D) s) : KhovanovB.EnhancedState D :=
  ⟨s, linkGeneratorEquiv D s v⟩

/-- The label of the circle through a point. -/
theorem linkGeneratorEquiv_apply (s : D.State) (v : Generator (linkTangle D) s)
    (x : Point (linkTangle D)) :
    linkGeneratorEquiv D s v (linkPointCircle D s x) = v.2 (Quotient.mk _ x) :=
  congrArg v.2 ((linkCircleEquiv D s v.1.1 v.1.2).symm_apply_apply (Quotient.mk _ x) :)

/-- The degree in the tangle complex is the height minus the quantum degree. -/
theorem linkLabel_degree (s : (linkTangle D).State) (v : Generator (linkTangle D) s) :
    v.degree = (linkLabel D s v).height - (linkLabel D s v).qDegree := by
  have h : ∀ b : Bool, (Finset.univ.filter fun C => v.2 C = b).card =
      (Finset.univ.filter fun C => (linkLabel D s v).label C = b).card := fun b =>
    Finset.card_equiv (linkCircleEquiv D s v.1.1 v.1.2) fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show v.2 C = b ↔ v.2 ((linkCircleEquiv D s v.1.1 v.1.2).symm
        (linkCircleEquiv D s v.1.1 v.1.2 C)) = b
      rw [Equiv.symm_apply_apply]
  unfold Generator.degree KhovanovB.EnhancedState.qDegree
  rw [h, h]
  push_cast
  ring

/-- The saddle at a crossing is the edge map of the cube of smoothings. -/
theorem saddleCoeff_ofLinkCode (s : D.State) {k : D.Crossing} (hk : s k = false)
    (v : Generator (linkTangle D) s) (w : Generator (linkTangle D) (update s k true)) :
    saddleCoeff (linkTangle D) s (update s k true) k v w =
      KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D k (linkLabel D s v)
        (linkLabel D (update s k true) w) := by
  classical
  obtain ⟨⟨a, c⟩, ℓ⟩ := v
  obtain ⟨⟨a', c'⟩, ℓ'⟩ := w
  obtain rfl : a' = a := Subsingleton.elim _ _
  obtain rfl : c' = c := Subsingleton.elim _ _
  unfold saddleCoeff
  simp only [and_self, dite_true]
  rw [saddleSurfaceCoeff_eq_edgeCoeff (linkTangle D) s hk]
  set x := linkLabel D s ⟨(a', c'), ℓ⟩ with hx
  set y := linkLabel D (update s k true) ⟨(a', c'), ℓ'⟩ with hy
  have hfst : ∀ {p q : Point (linkTangle D)},
      Quotient.mk (circleSetoid (linkTangle D) (closing (linkTangle D) s a' c')) p =
      Quotient.mk _ q ↔ linkPointCircle D s p = linkPointCircle D s q := fun {p q} =>
    ⟨fun h => linkPointCircle_eq D (Quotient.exact h), fun h =>
      (linkCircleEquiv D s a' c').injective h⟩
  have hsnd : ∀ {p q : Point (linkTangle D)},
      Quotient.mk (circleSetoid (linkTangle D) (closing (linkTangle D) (update s k true) a' c')) p =
          Quotient.mk _ q ↔
        linkPointCircle D (update s k true) p = linkPointCircle D (update s k true) q :=
    fun {p q} => ⟨fun h => linkPointCircle_eq D (Quotient.exact h), fun h =>
      (linkCircleEquiv D _ a' c').injective h⟩
  have hxl : ∀ p : Point (linkTangle D),
      ℓ (Quotient.mk _ p) = x.label (linkPointCircle D s p) := fun p =>
    (linkGeneratorEquiv_apply D s ⟨(a', c'), ℓ⟩ p).symm
  have hyl : ∀ p : Point (linkTangle D),
      ℓ' (Quotient.mk _ p) = y.label (linkPointCircle D (update s k true) p) := fun p =>
    (linkGeneratorEquiv_apply D (update s k true) ⟨(a', c'), ℓ'⟩ p).symm
  have hcond : (∀ z : Point (linkTangle D),
      Quotient.mk (circleSetoid (linkTangle D) (closing (linkTangle D) s a' c')) z ≠
          Quotient.mk _ ((PD.toRaw (linkTangle D)).markFirst k) →
        Quotient.mk (circleSetoid (linkTangle D) (closing (linkTangle D) s a' c')) z ≠
          Quotient.mk _ ((PD.toRaw (linkTangle D)).markSecond k) →
        ℓ' (Quotient.mk _ z) = ℓ (Quotient.mk _ z)) ↔
      x.state k = false ∧ y.state = update x.state k true ∧
        (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (k, 0) →
          D.dartCircle x.state d ≠ D.dartCircle x.state (k, 2) →
          y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
        ∀ l : Fin D.loops,
          y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) := by
    constructor
    · refine fun h => ⟨hk, rfl, fun d h₀ h₂ => ?_, fun l => ?_⟩
      · exact ((hyl (Sum.inl (Sum.inl d))).symm.trans (h _ (fun e => h₀ (hfst.1 e))
          fun e => h₂ (hfst.1 e))).trans (hxl _)
      · exact ((hyl (Sum.inr l)).symm.trans (h _
          (fun e => D.dartCircle_ne_loopCircle s _ l (hfst.1 e).symm)
          fun e => D.dartCircle_ne_loopCircle s _ l (hfst.1 e).symm)).trans (hxl _)
    · rintro ⟨-, -, hd, hl⟩ ((d | i | i) | l) h₀ h₂
      · exact ((hyl (Sum.inl (Sum.inl d))).trans
          (hd d (fun e => h₀ (hfst.2 e)) fun e => h₂ (hfst.2 e))).trans
            (hxl (Sum.inl (Sum.inl d))).symm
      · exact i.elim0
      · exact i.elim0
      · exact ((hyl (Sum.inr l)).trans (hl l)).trans (hxl (Sum.inr l)).symm
  unfold KhovanovB.CubeCommutes.edgeCoeff KhovanovB.edgeIncidence
  have key : ∀ {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} {z z' : ℤ}, (P ↔ Q) →
      (P → z = z') → (if P then z else 0) = if Q then z' else 0 := by
    intro P Q _ _ z z' h h'
    by_cases hP : P
    · rw [if_pos hP, if_pos (h.1 hP), h' hP]
    · rw [if_neg hP, if_neg (mt h.2 hP)]
  refine key hcond fun _ => ?_
  rcases mergeOrSplit_mk (linkTangle D) a' c' s k hk with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩
  · refine (if_neg h₁).trans (Eq.trans ?_ (if_pos ⟨fun e => h₁ (hfst.2 e), hsnd.1 h₂⟩).symm)
    rw [← KhovanovB.mulCoeff_eq_cube]
    exact congr (congrArg₂ KhovanovB.mulCoeff (hxl _) (hxl _)) (hyl _)
  · refine (if_pos h₂).trans (Eq.trans ?_ ((if_neg fun e => e.1 (hfst.1 h₂)).trans
      (if_pos ⟨hfst.1 h₂, fun e => h₁ (hsnd.2 e)⟩)).symm)
    rw [← KhovanovB.comulCoeff_eq_cube]
    exact congr (congrArg₂ KhovanovB.comulCoeff (hxl _) (hyl _)) (hyl _)

/-- The arc algebra on no points has a single generator. -/
def generatorVerticalZero : Generator (vertical 0) (verticalState 0) :=
  ⟨(emptyMatching, emptyMatching), fun _ => false⟩

/-- The arc algebra on no points has a single generator. -/
theorem eq_generatorVerticalZero (v : Generator (vertical 0) (verticalState 0)) :
    v = generatorVerticalZero := by
  obtain ⟨⟨a, c⟩, ℓ⟩ := v
  obtain rfl : a = emptyMatching := Subsingleton.elim _ _
  obtain rfl : c = emptyMatching := Subsingleton.elim _ _
  refine congrArg (Sigma.mk _) (funext fun C => ?_)
  induction C using Quotient.inductionOn with
  | h p =>
    rcases p with (x | i | i) | l
    exacts [x.1.elim0, i.elim0, i.elim0, l.elim0]

/-- The generator of the arc algebra on no points has degree zero. -/
theorem degree_generatorVerticalZero : generatorVerticalZero.degree = 0 := by
  have : IsEmpty (Circle (vertical 0) (verticalState 0) emptyMatching emptyMatching) :=
    ⟨fun C => Quotient.inductionOn C fun p => by
      rcases p with (x | i | i) | l
      exacts [x.1.elim0, i.elim0, i.elim0, l.elim0]⟩
  have hu : ∀ s : Finset (Circle (vertical 0) (verticalState 0) emptyMatching emptyMatching),
      s.card = 0 := fun s => Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty s)
  simp [Generator.degree, generatorVerticalZero, hu]

end KhovanovArc
