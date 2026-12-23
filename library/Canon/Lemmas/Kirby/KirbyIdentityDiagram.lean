import Canon.Kirby.TangleCategory

/-!
# The identity diagram of admissible Kirby tangles is idempotent

The diagram with a bottom arc and a top arc passing together through one dotted unknot squares to
itself: the arc of one copy slides over the closed component which forms in the middle, and the
component then cancels with its dotted unknot.
-/

open CategoryTheory

namespace Kirby.KirbyTangleCat

open KirbyDiagram

/-- Juxtaposition of classes given by numbers of ends. -/
def beside {a b c d : ℕ} (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩)
    (g : (KirbyTangleCat.mk c) ⟶ ⟨d⟩) : (KirbyTangleCat.mk (a + c)) ⟶ ⟨b + d⟩ :=
  tensorClass f g

/-- Juxtaposition of presented classes. -/
theorem beside_homMk {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) :
    beside (homMk f) (homMk g) = homMk (f.tensor g) :=
  rfl

/-- Stacking and juxtaposition commute. -/
theorem beside_comp {a b c a' b' c' : ℕ} (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩)
    (g : (KirbyTangleCat.mk b) ⟶ ⟨c⟩) (f' : (KirbyTangleCat.mk a') ⟶ ⟨b'⟩)
    (g' : (KirbyTangleCat.mk b') ⟶ ⟨c'⟩) :
    beside (f ≫ g) (f' ≫ g') = beside f f' ≫ beside g g' := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  obtain ⟨G, rfl⟩ := homMk_surjective g
  obtain ⟨F', rfl⟩ := homMk_surjective f'
  obtain ⟨G', rfl⟩ := homMk_surjective g'
  exact homMk_sound (TwoDeformation.tensor_comp F G F' G')

/-- Parallel strands juxtaposed are parallel strands. -/
theorem beside_id (a b : ℕ) :
    beside (𝟙 (KirbyTangleCat.mk a)) (𝟙 (KirbyTangleCat.mk b)) = 𝟙 (KirbyTangleCat.mk (a + b)) :=
  id_tensorClass_id _ _

/-- Juxtaposition is associative. -/
theorem beside_assoc {a b c a' b' c' : ℕ} (f : (KirbyTangleCat.mk a) ⟶ ⟨a'⟩)
    (g : (KirbyTangleCat.mk b) ⟶ ⟨b'⟩) (h : (KirbyTangleCat.mk c) ⟶ ⟨c'⟩) :
    HEq (beside (beside f g) h) (beside f (beside g h)) := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  obtain ⟨G, rfl⟩ := homMk_surjective g
  obtain ⟨H, rfl⟩ := homMk_surjective h
  have e := homMk_sound (TwoDeformation.tensor_assoc F G H)
  rw [homMk_comp, homMk_comp, homMk_strands, homMk_strands, comp_eqToHom_iff] at e
  rw [beside_homMk, beside_homMk, beside_homMk, beside_homMk, e]
  simp

/-- The empty diagram is neutral on the left. -/
theorem id_zero_beside {a b : ℕ} (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩) :
    HEq (beside (𝟙 (KirbyTangleCat.mk 0)) f) f := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  have e := homMk_sound (TwoDeformation.zero_tensor F)
  rw [homMk_comp, homMk_comp, homMk_strands, homMk_strands, comp_eqToHom_iff] at e
  rw [← homMk_id, beside_homMk, e]
  simp

/-- The empty diagram is neutral on the right. -/
theorem beside_id_zero {a b : ℕ} (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩) :
    beside f (𝟙 (KirbyTangleCat.mk 0)) = f := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  exact homMk_sound (TwoDeformation.tensor_zero F)

/-- The identity class on `n` ends. -/
abbrev strandsHom (n : ℕ) : (KirbyTangleCat.mk n) ⟶ ⟨n⟩ :=
  𝟙 _

/-- The class of a minimum. -/
abbrev cupHom : (KirbyTangleCat.mk 0) ⟶ ⟨2⟩ :=
  homMk KirbyDiagram.cup

/-- The class of a maximum. -/
abbrev capHom : (KirbyTangleCat.mk 2) ⟶ ⟨0⟩ :=
  homMk KirbyDiagram.cap

/-- The class of a dotted unknot around `n` strands. -/
abbrev ringHom (n : ℕ) : (KirbyTangleCat.mk n) ⟶ ⟨n⟩ :=
  homMk (KirbyDiagram.ring n)

/-- Two diagrams side by side may be drawn with the left one first. -/
theorem beside_left_first {a b c d : ℕ} (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩)
    (g : (KirbyTangleCat.mk c) ⟶ ⟨d⟩) :
    beside f g = beside f (strandsHom c) ≫ beside (strandsHom b) g := by
  rw [← beside_comp, Category.comp_id, Category.id_comp]

/-- Two diagrams side by side may be drawn with the right one first. -/
theorem beside_right_first {a b c d : ℕ} (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩)
    (g : (KirbyTangleCat.mk c) ⟶ ⟨d⟩) :
    beside f g = beside (strandsHom a) g ≫ beside f (strandsHom d) := by
  rw [← beside_comp, Category.comp_id, Category.id_comp]

/-- A stack beside parallel strands is a stack. -/
theorem comp_beside_strands {a b c : ℕ} (n : ℕ) (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩)
    (g : (KirbyTangleCat.mk b) ⟶ ⟨c⟩) :
    beside (f ≫ g) (strandsHom n) = beside f (strandsHom n) ≫ beside g (strandsHom n) := by
  rw [← beside_comp, Category.comp_id]

/-- A stack to the right of parallel strands is a stack. -/
theorem strands_beside_comp {a b c : ℕ} (n : ℕ) (f : (KirbyTangleCat.mk a) ⟶ ⟨b⟩)
    (g : (KirbyTangleCat.mk b) ⟶ ⟨c⟩) :
    beside (strandsHom n) (f ≫ g) = beside (strandsHom n) f ≫ beside (strandsHom n) g := by
  rw [← beside_comp, Category.comp_id]

/-- The dotted unknot around the second and the third of three strands, with a maximum joining
the first two ends above it. -/
abbrev ringedArcHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩ :=
  beside (strandsHom 1) (ringHom 2) ≫ beside capHom (strandsHom 1)

/-- The arc through the dotted unknot beside one more strand. -/
abbrev ringedArcBeside : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩ :=
  beside ringedArcHom (strandsHom 1)

/-- A new minimum on the right of two strands. -/
abbrev cupBeside : (KirbyTangleCat.mk 2) ⟶ ⟨4⟩ :=
  beside (strandsHom 2) cupHom

/-- A bottom arc and a top arc which pass together through one dotted unknot. -/
abbrev identityHom : (KirbyTangleCat.mk 2) ⟶ ⟨2⟩ :=
  cupBeside ≫ ringedArcBeside

/-- One minimum drawn between two empty rows. -/
theorem nestedCup_one : homMk (nestedCup 1) = cupHom := by
  have h : beside (beside (strandsHom 0) cupHom) (strandsHom 0) = cupHom :=
    (beside_id_zero _).trans (eq_of_heq (id_zero_beside cupHom))
  change (𝟙 _ ≫ beside (beside (strandsHom 0) cupHom) (strandsHom 0)) ≫ 𝟙 _ = _
  rw [h, Category.id_comp, Category.comp_id]

/-- One maximum drawn between two empty rows. -/
theorem nestedCap_one : homMk (nestedCap 1) = capHom := by
  have h : beside (beside (strandsHom 0) capHom) (strandsHom 0) = capHom :=
    (beside_id_zero _).trans (eq_of_heq (id_zero_beside capHom))
  change 𝟙 _ ≫ beside (beside (strandsHom 0) capHom) (strandsHom 0) ≫ 𝟙 _ = _
  rw [h, Category.id_comp, Category.comp_id]

/-- Two nested minima as the outer minimum followed by the inner one. -/
theorem nestedCup_two : homMk (nestedCup 2) =
    cupHom ≫ beside (beside (strandsHom 1) cupHom) (strandsHom 1) := by
  change (homMk (nestedCup 1) ≫ beside (beside (strandsHom 1) cupHom) (strandsHom 1)) ≫ 𝟙 _ = _
  rw [nestedCup_one, Category.comp_id]

/-- Two nested maxima as the inner maximum followed by the outer one. -/
theorem nestedCap_two : homMk (nestedCap 2) =
    beside (beside (strandsHom 1) capHom) (strandsHom 1) ≫ capHom := by
  change 𝟙 _ ≫ beside (beside (strandsHom 1) capHom) (strandsHom 1) ≫ homMk (nestedCap 1) = _
  rw [nestedCap_one, Category.id_comp]

/-- A zigzag which begins with a minimum on the left straightens. -/
theorem cup_beside_cap :
    (beside cupHom (strandsHom 1) : (KirbyTangleCat.mk 1) ⟶ ⟨3⟩) ≫
      (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) = strandsHom 1 :=
  homMk_sound TwoDeformation.zigzag_left

/-- A zigzag which begins with a minimum on the right straightens. -/
theorem beside_cup_cap :
    (beside (strandsHom 1) cupHom : (KirbyTangleCat.mk 1) ⟶ ⟨3⟩) ≫
      (beside capHom (strandsHom 1) : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) = strandsHom 1 :=
  homMk_sound TwoDeformation.zigzag_right

/-- A maximum pushed down through the disk around its two ends and a third one. -/
theorem ringHom_three_cap : ringHom 3 ≫ beside capHom (strandsHom 1) =
    beside capHom (strandsHom 1) ≫ ringHom 1 := by
  have h := homMk_sound (TwoDeformation.ring_push_cap 0 1)
  have e : beside (beside (strandsHom 0) capHom) (strandsHom 1) =
      beside capHom (strandsHom 1) := by
    rw [eq_of_heq (id_zero_beside capHom)]
  rw [homMk_comp, homMk_comp] at h
  change ringHom 3 ≫ beside (beside (strandsHom 0) capHom) (strandsHom 1) =
    beside (beside (strandsHom 0) capHom) (strandsHom 1) ≫ ringHom 1 at h
  rwa [e] at h

/-- A dotted unknot slides around two nested maxima. -/
theorem ringHom_two_turn : beside (ringHom 2) (strandsHom 2) ≫ homMk (nestedCap 2) =
    beside (strandsHom 2) (ringHom 2) ≫ homMk (nestedCap 2) :=
  homMk_sound (TwoDeformation.ring_turn 2)

/-- A dotted unknot slides around one maximum. -/
theorem ringHom_one_turn : beside (ringHom 1) (strandsHom 1) ≫ capHom =
    beside (strandsHom 1) (ringHom 1) ≫ capHom := by
  have h := homMk_sound (TwoDeformation.ring_turn 1)
  rw [homMk_comp, homMk_comp, nestedCap_one] at h
  exact h

/-- The component in the middle of the square of the identity diagram. -/
abbrev middleArc : KirbyDiagram.MarkedStrand 2 0 2 0 :=
  (KirbyDiagram.MarkedStrand.ring 1 1 0 0).comp
    ((KirbyDiagram.MarkedStrand.side (KirbyDiagram.cap.comp KirbyDiagram.cup)
      (KirbyDiagram.id 0)).comp (KirbyDiagram.MarkedStrand.ring 1 1 0 0))

/-- The component left over after the slide. -/
abbrev remainingArc : KirbyDiagram.MarkedStrand 3 0 1 0 :=
  (KirbyDiagram.MarkedStrand.ring 1 2 0 0).comp
    (KirbyDiagram.MarkedStrand.side (KirbyDiagram.cap.tensor (KirbyDiagram.id 1))
      (KirbyDiagram.id 0))

/-- The middle component after the slide, from the left, and the maximum above it. -/
abbrev slidLower : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩ :=
  beside (strandsHom 1) (ringHom 3) ≫ beside capHom (strandsHom 2)

/-- The middle component after the slide, from the right, and the minimum below it. -/
abbrev slidUpper : (KirbyTangleCat.mk 2) ⟶ ⟨4⟩ :=
  beside cupHom (strandsHom 2) ≫ beside (strandsHom 1) (ringHom 3)

/-- The zigzag below two nested minima straightens. -/
theorem nestedCup_two_zigzag :
    (beside (homMk (nestedCup 2)) (strandsHom 1) : (KirbyTangleCat.mk 1) ⟶ ⟨5⟩) ≫
      (beside (strandsHom 3) capHom : (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) =
      beside (strandsHom 1) cupHom := by
  have h₁ : (beside (beside (beside (strandsHom 1) cupHom) (strandsHom 1)) (strandsHom 1) :
      (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) = beside (beside (strandsHom 1) cupHom) (strandsHom 2) := by
    rw [eq_of_heq (beside_assoc (beside (strandsHom 1) cupHom) (strandsHom 1) (strandsHom 1)),
      beside_id]
  have h₂ : (beside (beside (strandsHom 1) cupHom) (strandsHom 2) :
      (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
      (beside (strandsHom 3) capHom : (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) =
        (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) ≫
          beside (strandsHom 1) cupHom := by
    refine ((beside_left_first (beside (strandsHom 1) cupHom) capHom).symm.trans
      (beside_right_first (beside (strandsHom 1) cupHom) capHom)).trans ?_
    rw [beside_id_zero]
  rw [nestedCup_two, ← Category.comp_id (strandsHom 1), beside_comp]
  simp only [Category.comp_id]
  calc _ = (beside cupHom (strandsHom 1) : (KirbyTangleCat.mk 1) ⟶ ⟨3⟩) ≫
        ((beside (beside (beside (strandsHom 1) cupHom) (strandsHom 1)) (strandsHom 1) :
            (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
          (beside (strandsHom 3) capHom : (KirbyTangleCat.mk 5) ⟶ ⟨3⟩)) :=
        Category.assoc _ _ _
    _ = (beside cupHom (strandsHom 1) : (KirbyTangleCat.mk 1) ⟶ ⟨3⟩) ≫
        ((beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) ≫
          beside (strandsHom 1) cupHom) := congrArg _ ((congrArg (· ≫ _) h₁).trans h₂)
    _ = _ := by
        rw [← Category.assoc, cup_beside_cap, Category.id_comp]

/-- The zigzag above two nested maxima straightens. -/
theorem nestedCap_two_zigzag :
    (beside (strandsHom 3) cupHom : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
      (beside (homMk (nestedCap 2)) (strandsHom 1) : (KirbyTangleCat.mk 5) ⟶ ⟨1⟩) =
      beside (strandsHom 1) capHom := by
  have h₁ : (beside (beside (beside (strandsHom 1) capHom) (strandsHom 1)) (strandsHom 1) :
      (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) = beside (beside (strandsHom 1) capHom) (strandsHom 2) := by
    rw [eq_of_heq (beside_assoc (beside (strandsHom 1) capHom) (strandsHom 1) (strandsHom 1)),
      beside_id]
  have h₂ : (beside (strandsHom 3) cupHom : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
      (beside (beside (strandsHom 1) capHom) (strandsHom 2) :
        (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) =
        (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) ≫
          beside (strandsHom 1) cupHom := by
    refine ((beside_right_first (beside (strandsHom 1) capHom) cupHom).symm.trans
      (beside_left_first (beside (strandsHom 1) capHom) cupHom)).trans ?_
    rw [beside_id_zero]
  rw [nestedCap_two, ← Category.comp_id (strandsHom 1), beside_comp]
  simp only [Category.comp_id]
  calc _ = ((beside (strandsHom 3) cupHom : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
        (beside (beside (beside (strandsHom 1) capHom) (strandsHom 1)) (strandsHom 1) :
          (KirbyTangleCat.mk 5) ⟶ ⟨3⟩)) ≫
        (beside capHom (strandsHom 1) : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) :=
        (Category.assoc _ _ _).symm
    _ = ((beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) ≫
          beside (strandsHom 1) cupHom) ≫
        (beside capHom (strandsHom 1) : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) :=
        congrArg (· ≫ _) ((congrArg _ h₁).trans h₂)
    _ = _ := by
        rw [Category.assoc, beside_cup_cap, Category.comp_id]

/-- The arc through a dotted unknot, seen as a snake. -/
theorem ringedArcHom_eq_snake :
    (beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
      (beside (strandsHom 1) (beside (ringHom 2) (strandsHom 2) ≫ homMk (nestedCap 2)) :
        (KirbyTangleCat.mk 5) ⟶ ⟨1⟩) = ringedArcHom := by
  have h₁ : (beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
      (beside (strandsHom 1) (beside (strandsHom 2) (ringHom 2)) :
        (KirbyTangleCat.mk 5) ⟶ ⟨5⟩) =
      beside (strandsHom 1) (ringHom 2) ≫
        (beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) := by
    have e : (beside (strandsHom 1) (beside (strandsHom 2) (ringHom 2)) :
        (KirbyTangleCat.mk 5) ⟶ ⟨5⟩) =
        beside (strandsHom 2) (beside (strandsHom 1) (ringHom 2)) := by
      rw [← eq_of_heq (beside_assoc (strandsHom 1) (strandsHom 2) (ringHom 2)),
        ← eq_of_heq (beside_assoc (strandsHom 2) (strandsHom 1) (ringHom 2)), beside_id, beside_id]
    rw [e]
    refine ((beside_left_first cupHom (beside (strandsHom 1) (ringHom 2))).symm.trans
      (beside_right_first cupHom (beside (strandsHom 1) (ringHom 2)))).trans ?_
    rw [eq_of_heq (id_zero_beside (beside (strandsHom 1) (ringHom 2)))]
  have h₂ : (beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
      (beside (strandsHom 1) (homMk (nestedCap 2)) : (KirbyTangleCat.mk 5) ⟶ ⟨1⟩) =
      beside capHom (strandsHom 1) := by
    have e : (beside (strandsHom 1) (beside (beside (strandsHom 1) capHom) (strandsHom 1)) :
        (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) =
        beside (strandsHom 2) (beside capHom (strandsHom 1)) := by
      rw [eq_of_heq (beside_assoc (strandsHom 1) capHom (strandsHom 1)),
        ← eq_of_heq (beside_assoc (strandsHom 1) (strandsHom 1) (beside capHom (strandsHom 1))),
        beside_id]
    rw [nestedCap_two, ← Category.comp_id (strandsHom 1), beside_comp]
    simp only [Category.comp_id]
    calc _ = ((beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
          (beside (strandsHom 1) (beside (beside (strandsHom 1) capHom) (strandsHom 1)) :
            (KirbyTangleCat.mk 5) ⟶ ⟨3⟩)) ≫
          (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) :=
          (Category.assoc _ _ _).symm
      _ = ((beside capHom (strandsHom 1) : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) ≫
            beside cupHom (strandsHom 1)) ≫
          (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) := by
          refine congrArg (· ≫ _) ?_
          rw [e]
          refine ((beside_left_first cupHom (beside capHom (strandsHom 1))).symm.trans
            (beside_right_first cupHom (beside capHom (strandsHom 1)))).trans ?_
          rw [eq_of_heq (id_zero_beside (beside capHom (strandsHom 1)))]
      _ = _ := by
          rw [Category.assoc, cup_beside_cap, Category.comp_id]
  have split := beside_comp (strandsHom 1) (strandsHom 1)
    (beside (strandsHom 2) (ringHom 2)) (homMk (nestedCap 2))
  rw [Category.comp_id] at split
  rw [ringHom_two_turn, split]
  calc _ = ((beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
        (beside (strandsHom 1) (beside (strandsHom 2) (ringHom 2)) :
          (KirbyTangleCat.mk 5) ⟶ ⟨5⟩)) ≫
        (beside (strandsHom 1) (homMk (nestedCap 2)) : (KirbyTangleCat.mk 5) ⟶ ⟨1⟩) :=
        (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ _) h₁
    _ = beside (strandsHom 1) (ringHom 2) ≫
        ((beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
          (beside (strandsHom 1) (homMk (nestedCap 2)) : (KirbyTangleCat.mk 5) ⟶ ⟨1⟩)) :=
        Category.assoc _ _ _
    _ = ringedArcHom := congrArg _ h₂

/-- The square of the identity diagram as a closed component beside a strand. -/
theorem beside_closure_middleArc :
    beside identityHom (strandsHom 1) ≫ ringedArcHom =
      beside (homMk middleArc.closure) (strandsHom 1) ≫
        (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) := by
  have hR : (homMk ((KirbyDiagram.MarkedStrand.ring 1 1 0 0).realize 1) :
      (KirbyTangleCat.mk 3) ⟶ ⟨3⟩) = beside (strandsHom 1) (ringHom 2) := by
    change (𝟙 _ ≫ beside (beside (strandsHom 1) (ringHom 2)) (strandsHom 0)) ≫ 𝟙 _ = _
    rw [beside_id_zero, Category.id_comp, Category.comp_id]
  have hT : (homMk (middleArc.realize 1) : (KirbyTangleCat.mk 3) ⟶ ⟨3⟩) =
      ringedArcHom ≫ ((beside cupHom (strandsHom 1) : (KirbyTangleCat.mk 1) ⟶ ⟨3⟩) ≫
        (beside (strandsHom 1) (ringHom 2) : (KirbyTangleCat.mk 3) ⟶ ⟨3⟩)) := by
    change homMk ((KirbyDiagram.MarkedStrand.ring 1 1 0 0).realize 1) ≫
      beside (beside (capHom ≫ cupHom) (strandsHom 1)) (strandsHom 0) ≫
        homMk ((KirbyDiagram.MarkedStrand.ring 1 1 0 0).realize 1) = _
    have e : beside (capHom ≫ cupHom) (strandsHom 1) =
        beside capHom (strandsHom 1) ≫ beside cupHom (strandsHom 1) := by
      rw [← beside_comp, Category.comp_id]
    rw [beside_id_zero, hR, e]
    simp only [ringedArcHom, Category.assoc]
  let M : (KirbyTangleCat.mk 2) ⟶ ⟨2⟩ :=
    (beside ((beside cupHom (strandsHom 1) : (KirbyTangleCat.mk 1) ⟶ ⟨3⟩) ≫
      (beside (strandsHom 1) (ringHom 2) : (KirbyTangleCat.mk 3) ⟶ ⟨3⟩)) (strandsHom 1) :
        (KirbyTangleCat.mk 2) ⟶ ⟨4⟩) ≫
      (beside (strandsHom 2) capHom : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩)
  have hC : (homMk middleArc.closure : (KirbyTangleCat.mk 2) ⟶ ⟨2⟩) = identityHom ≫ M := by
    change cupBeside ≫ ((beside (homMk (middleArc.realize 1)) (strandsHom 1) :
      (KirbyTangleCat.mk 4) ⟶ ⟨4⟩) ≫
        (beside (strandsHom 2) capHom : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩)) = _
    rw [hT, ← Category.comp_id (strandsHom 1), beside_comp]
    simp only [M, identityHom, Category.comp_id, Category.assoc]
  have hM : beside M (strandsHom 1) ≫
      (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) = ringedArcHom := by
    have e₁ : (beside (beside (beside cupHom (strandsHom 1)) (strandsHom 1)) (strandsHom 1) :
        (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) = beside cupHom (strandsHom 3) := by
      rw [eq_of_heq (beside_assoc (beside cupHom (strandsHom 1)) (strandsHom 1) (strandsHom 1)),
        eq_of_heq (beside_assoc cupHom (strandsHom 1) (beside (strandsHom 1) (strandsHom 1))),
        beside_id, beside_id]
    have e₂ : (beside (beside (beside (strandsHom 1) (ringHom 2)) (strandsHom 1)) (strandsHom 1) :
        (KirbyTangleCat.mk 5) ⟶ ⟨5⟩) =
        beside (strandsHom 1) (beside (ringHom 2) (strandsHom 2)) := by
      rw [eq_of_heq (beside_assoc (beside (strandsHom 1) (ringHom 2)) (strandsHom 1)
          (strandsHom 1)),
        eq_of_heq (beside_assoc (strandsHom 1) (ringHom 2)
          (beside (strandsHom 1) (strandsHom 1))), beside_id]
    have e₃ : (beside (beside (strandsHom 2) capHom) (strandsHom 1) :
        (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) =
        beside (strandsHom 1) (beside (beside (strandsHom 1) capHom) (strandsHom 1)) := by
      rw [← eq_of_heq (beside_assoc (strandsHom 1) (beside (strandsHom 1) capHom) (strandsHom 1)),
        ← eq_of_heq (beside_assoc (strandsHom 1) (strandsHom 1) capHom), beside_id]
    refine Eq.trans ?_ ringedArcHom_eq_snake
    have split := beside_comp (strandsHom 1) (strandsHom 1)
      (beside (ringHom 2) (strandsHom 2)) (homMk (nestedCap 2))
    have split' := beside_comp (strandsHom 1) (strandsHom 1)
      (beside (beside (strandsHom 1) capHom) (strandsHom 1)) capHom
    rw [Category.comp_id] at split split'
    rw [split, nestedCap_two, split']
    simp only [M]
    erw [comp_beside_strands, comp_beside_strands, comp_beside_strands]
    calc _ = (((beside (beside (beside cupHom (strandsHom 1)) (strandsHom 1)) (strandsHom 1) :
            (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
          (beside (beside (beside (strandsHom 1) (ringHom 2)) (strandsHom 1)) (strandsHom 1) :
            (KirbyTangleCat.mk 5) ⟶ ⟨5⟩)) ≫
          (beside (beside (strandsHom 2) capHom) (strandsHom 1) :
            (KirbyTangleCat.mk 5) ⟶ ⟨3⟩)) ≫
          (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) := by
          rfl
      _ = _ := by
          rw [e₁, e₂, e₃]
          simp only [Category.assoc]
  calc _ = beside identityHom (strandsHom 1) ≫ (beside M (strandsHom 1) ≫
        (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩)) := by rw [hM]
    _ = _ := by
        rw [← Category.assoc, ← beside_comp, Category.comp_id, hC]

/-- The slid diagram, simplified. -/
theorem slid_middleArc :
    (homMk middleArc.slid : (KirbyTangleCat.mk 3) ⟶ ⟨3⟩) ≫
        (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) =
      homMk remainingArc.ringedClosure := by
  have hR : (homMk ((KirbyDiagram.MarkedStrand.ring 1 1 0 0).realize 2) :
      (KirbyTangleCat.mk 4) ⟶ ⟨4⟩) = beside (strandsHom 1) (ringHom 3) := by
    change (𝟙 _ ≫ beside (beside (strandsHom 1) (ringHom 3)) (strandsHom 0)) ≫ 𝟙 _ = _
    rw [beside_id_zero, Category.id_comp, Category.comp_id]
  have hT : (homMk (middleArc.realize 2) : (KirbyTangleCat.mk 4) ⟶ ⟨4⟩) =
      slidLower ≫ slidUpper := by
    change homMk ((KirbyDiagram.MarkedStrand.ring 1 1 0 0).realize 2) ≫
      beside (beside (capHom ≫ cupHom) (strandsHom 2)) (strandsHom 0) ≫
        homMk ((KirbyDiagram.MarkedStrand.ring 1 1 0 0).realize 2) = _
    rw [beside_id_zero, hR, comp_beside_strands]
    simp only [slidLower, slidUpper, Category.assoc]
  have hlow : (beside (beside (strandsHom 2) (homMk (nestedCup 2))) (strandsHom 1) :
        (KirbyTangleCat.mk 3) ⟶ ⟨7⟩) ≫
      (beside slidLower (beside (strandsHom 1) capHom) : (KirbyTangleCat.mk 7) ⟶ ⟨3⟩) =
      (beside (strandsHom 3) cupHom : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
        (beside slidLower (strandsHom 1) : (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) := by
    have e₁ : (beside (beside (strandsHom 2) (homMk (nestedCup 2))) (strandsHom 1) :
        (KirbyTangleCat.mk 3) ⟶ ⟨7⟩) =
        beside (strandsHom 2) (beside (homMk (nestedCup 2)) (strandsHom 1) :
          (KirbyTangleCat.mk 1) ⟶ ⟨5⟩) :=
      eq_of_heq (beside_assoc (strandsHom 2) (homMk (nestedCup 2)) (strandsHom 1))
    have e₂ : (beside (strandsHom 4) (beside (strandsHom 1) capHom) :
        (KirbyTangleCat.mk 7) ⟶ ⟨5⟩) =
        beside (strandsHom 2) (beside (strandsHom 3) capHom :
          (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) := by
      rw [← eq_of_heq (beside_assoc (strandsHom 4) (strandsHom 1) capHom),
        ← eq_of_heq (beside_assoc (strandsHom 2) (strandsHom 3) capHom), beside_id, beside_id]
    have e₃ : (beside (strandsHom 2) (beside (strandsHom 1) cupHom) :
        (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) = beside (strandsHom 3) cupHom := by
      rw [← eq_of_heq (beside_assoc (strandsHom 2) (strandsHom 1) cupHom), beside_id]
    rw [beside_right_first slidLower (beside (strandsHom 1) capHom), e₁]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    rw [e₂]
    refine (strands_beside_comp 2 _ _).symm.trans ?_
    rw [nestedCup_two_zigzag]
    exact e₃
  have hhigh : (beside slidUpper (beside (strandsHom 1) cupHom) :
        (KirbyTangleCat.mk 3) ⟶ ⟨7⟩) ≫
      (beside (beside (strandsHom 2) (homMk (nestedCap 2))) (strandsHom 1) :
        (KirbyTangleCat.mk 7) ⟶ ⟨3⟩) ≫
      (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) =
      (beside (strandsHom 1)
        ((beside (strandsHom 1) (ringHom 1) : (KirbyTangleCat.mk 2) ⟶ ⟨2⟩) ≫ capHom) :
          (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) := by
    have e₁ : (beside (beside (strandsHom 2) (homMk (nestedCap 2))) (strandsHom 1) :
        (KirbyTangleCat.mk 7) ⟶ ⟨3⟩) =
        beside (strandsHom 2) (beside (homMk (nestedCap 2)) (strandsHom 1) :
          (KirbyTangleCat.mk 5) ⟶ ⟨1⟩) :=
      eq_of_heq (beside_assoc (strandsHom 2) (homMk (nestedCap 2)) (strandsHom 1))
    have e₂ : (beside (strandsHom 4) (beside (strandsHom 1) cupHom) :
        (KirbyTangleCat.mk 5) ⟶ ⟨7⟩) =
        beside (strandsHom 2) (beside (strandsHom 3) cupHom :
          (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) := by
      rw [← eq_of_heq (beside_assoc (strandsHom 4) (strandsHom 1) cupHom),
        ← eq_of_heq (beside_assoc (strandsHom 2) (strandsHom 3) cupHom), beside_id, beside_id]
    have e₃ : (beside (strandsHom 2) (beside (strandsHom 1) capHom) :
        (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) = beside (strandsHom 1) (beside (strandsHom 2) capHom) := by
      rw [← eq_of_heq (beside_assoc (strandsHom 2) (strandsHom 1) capHom),
        ← eq_of_heq (beside_assoc (strandsHom 1) (strandsHom 2) capHom), beside_id, beside_id]
    have e₄ : (beside slidUpper (strandsHom 1) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) =
        (beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
          (beside (strandsHom 1) (beside (ringHom 3) (strandsHom 1)) :
            (KirbyTangleCat.mk 5) ⟶ ⟨5⟩) := by
      refine (comp_beside_strands 1 _ _).trans ?_
      rw [eq_of_heq (beside_assoc cupHom (strandsHom 2) (strandsHom 1)),
        eq_of_heq (beside_assoc (strandsHom 1) (ringHom 3) (strandsHom 1)), beside_id]
    have e₅ : (beside capHom (strandsHom 2) : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩) ≫ capHom =
        (beside (strandsHom 2) capHom : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩) ≫ capHom := by
      have h := (beside_left_first capHom capHom).symm.trans (beside_right_first capHom capHom)
      rwa [eq_of_heq (id_zero_beside capHom), beside_id_zero] at h
    have e₆ : (beside (ringHom 3) (strandsHom 1) : (KirbyTangleCat.mk 4) ⟶ ⟨4⟩) ≫
        (beside capHom (strandsHom 2) : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩) =
        (beside capHom (strandsHom 2) : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩) ≫
          (beside (ringHom 1) (strandsHom 1) : (KirbyTangleCat.mk 2) ⟶ ⟨2⟩) := by
      have a : (beside (beside capHom (strandsHom 1)) (strandsHom 1) :
          (KirbyTangleCat.mk 4) ⟶ ⟨2⟩) = beside capHom (strandsHom 2) := by
        rw [eq_of_heq (beside_assoc capHom (strandsHom 1) (strandsHom 1)), beside_id]
      rw [← a]
      refine (comp_beside_strands 1 _ _).symm.trans ?_
      rw [ringHom_three_cap]
      exact comp_beside_strands 1 _ _
    have e₇ : (beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
        (beside (strandsHom 1) (beside capHom (strandsHom 2)) :
          (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) = strandsHom 3 := by
      have a : (beside (beside cupHom (strandsHom 1)) (strandsHom 2) :
          (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) = beside cupHom (strandsHom 3) := by
        rw [eq_of_heq (beside_assoc cupHom (strandsHom 1) (strandsHom 2)), beside_id]
      have b : (beside (beside (strandsHom 1) capHom) (strandsHom 2) :
          (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) = beside (strandsHom 1) (beside capHom (strandsHom 2)) :=
        eq_of_heq (beside_assoc (strandsHom 1) capHom (strandsHom 2))
      rw [← a, ← b]
      refine (comp_beside_strands 2 _ _).symm.trans ?_
      rw [cup_beside_cap]
      exact beside_id 1 2
    have e₈ : (beside (strandsHom 3) cupHom : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
        (beside (homMk (nestedCap 2)) (strandsHom 1) : (KirbyTangleCat.mk 5) ⟶ ⟨1⟩) =
        beside (strandsHom 1) capHom := nestedCap_two_zigzag
    rw [beside_left_first slidUpper (beside (strandsHom 1) cupHom), e₁]
    calc _ = (beside slidUpper (strandsHom 1) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
          (((beside (strandsHom 4) (beside (strandsHom 1) cupHom) :
              (KirbyTangleCat.mk 5) ⟶ ⟨7⟩) ≫
            (beside (strandsHom 2) (beside (homMk (nestedCap 2)) (strandsHom 1) :
              (KirbyTangleCat.mk 5) ⟶ ⟨1⟩) : (KirbyTangleCat.mk 7) ⟶ ⟨3⟩)) ≫
            (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩)) := by
          simp only [Category.assoc]
      _ = (beside slidUpper (strandsHom 1) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
          (beside (strandsHom 1)
            ((beside capHom (strandsHom 2) : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩) ≫ capHom) :
            (KirbyTangleCat.mk 5) ⟶ ⟨1⟩) := by
          refine congrArg _ ?_
          rw [e₂, e₅, strands_beside_comp]
          refine congrArg (· ≫ _) ?_
          refine ((strands_beside_comp 2 _ _).symm.trans ?_)
          rw [e₈]
          exact e₃
      _ = ((beside cupHom (strandsHom 3) : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
          (beside (strandsHom 1) (beside capHom (strandsHom 2)) :
            (KirbyTangleCat.mk 5) ⟶ ⟨3⟩)) ≫
          (beside (strandsHom 1) ((beside (ringHom 1) (strandsHom 1) :
              (KirbyTangleCat.mk 2) ⟶ ⟨2⟩) ≫ capHom) :
            (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) := by
          rw [e₄]
          simp only [Category.assoc]
          refine congrArg _ ?_
          refine (strands_beside_comp 1 _ _).symm.trans (Eq.trans ?_ (strands_beside_comp 1 _ _))
          rw [← Category.assoc, e₆, Category.assoc]
      _ = _ := by
          rw [e₇, Category.id_comp, ringHom_one_turn]
  have hclosed : (homMk remainingArc.ringedClosure : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) =
      ((beside (strandsHom 3) cupHom : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
        (beside slidLower (strandsHom 1) : (KirbyTangleCat.mk 5) ⟶ ⟨3⟩)) ≫
        (beside (strandsHom 1)
        ((beside (strandsHom 1) (ringHom 1) : (KirbyTangleCat.mk 2) ⟶ ⟨2⟩) ≫ capHom) :
          (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) := by
    have a : (beside (beside capHom (strandsHom 1)) (strandsHom 1) :
        (KirbyTangleCat.mk 4) ⟶ ⟨2⟩) = beside capHom (strandsHom 2) := by
      rw [eq_of_heq (beside_assoc capHom (strandsHom 1) (strandsHom 1)), beside_id]
    have hS : (homMk (remainingArc.realize 1) : (KirbyTangleCat.mk 4) ⟶ ⟨2⟩) = slidLower := by
      change (((𝟙 _ ≫ beside (beside (strandsHom 1) (ringHom 3)) (strandsHom 0)) ≫ 𝟙 _ :
          (KirbyTangleCat.mk 4) ⟶ ⟨4⟩)) ≫
        (beside (beside (beside capHom (strandsHom 1)) (strandsHom 1)) (strandsHom 0) :
          (KirbyTangleCat.mk 4) ⟶ ⟨2⟩) = _
      rw [beside_id_zero, beside_id_zero, Category.id_comp, Category.comp_id, a]
    change (beside (strandsHom 3) cupHom : (KirbyTangleCat.mk 3) ⟶ ⟨5⟩) ≫
      ((beside (homMk (remainingArc.realize 1)) (ringHom 1) :
          (KirbyTangleCat.mk 5) ⟶ ⟨3⟩) ≫
        (beside (strandsHom 1) capHom : (KirbyTangleCat.mk 3) ⟶ ⟨1⟩)) = _
    have b : (beside (strandsHom 2) (ringHom 1) : (KirbyTangleCat.mk 3) ⟶ ⟨3⟩) =
        beside (strandsHom 1) (beside (strandsHom 1) (ringHom 1)) := by
      rw [← eq_of_heq (beside_assoc (strandsHom 1) (strandsHom 1) (ringHom 1)), beside_id]
    rw [hS, beside_left_first slidLower (ringHom 1), b]
    simp only [Category.assoc]
    refine congrArg _ (congrArg _ ?_)
    exact (strands_beside_comp 1 _ _).symm
  rw [hclosed, ← hlow, ← hhigh]
  change ((beside (beside (strandsHom 2) (homMk (nestedCup 2))) (strandsHom 1) :
      (KirbyTangleCat.mk 3) ⟶ ⟨7⟩) ≫
    ((𝟙 _ ≫ (beside (homMk (middleArc.realize 2)) (beside (strandsHom 1) (capHom ≫ cupHom)) :
        (KirbyTangleCat.mk 7) ⟶ ⟨7⟩)) ≫
      (𝟙 _ ≫ (beside (beside (strandsHom 2) (homMk (nestedCap 2))) (strandsHom 1) :
        (KirbyTangleCat.mk 7) ⟶ ⟨3⟩)))) ≫ _ = _
  rw [hT, strands_beside_comp, beside_comp]
  simp only [Category.id_comp, Category.assoc]

/-- The component left over cancels. -/
theorem realize_remainingArc : homMk (remainingArc.realize 0) = ringedArcHom := by
  change (((𝟙 _ ≫ beside (beside (strandsHom 1) (ringHom 2)) (strandsHom 0)) ≫ 𝟙 _ :
      (KirbyTangleCat.mk 3) ⟶ ⟨3⟩)) ≫
    (beside (beside (beside capHom (strandsHom 1)) (strandsHom 0)) (strandsHom 0) :
      (KirbyTangleCat.mk 3) ⟶ ⟨1⟩) = _
  rw [beside_id_zero, beside_id_zero, beside_id_zero, Category.id_comp, Category.comp_id]

/-- The arc of the identity diagram slides over the component formed above it, which then
cancels. -/
theorem identityHom_beside_ringedArc :
    beside identityHom (strandsHom 1) ≫ ringedArcHom = ringedArcHom := by
  have h : (beside (homMk middleArc.closure) (strandsHom 1) :
      (KirbyTangleCat.mk 3) ⟶ ⟨3⟩) = homMk middleArc.slid :=
    homMk_sound (TwoDeformation.slide middleArc)
  rw [beside_closure_middleArc]
  calc _ = homMk remainingArc.ringedClosure := by
        rw [← slid_middleArc]; exact congrArg (· ≫ _) h
    _ = homMk (remainingArc.realize 0) := homMk_sound (TwoDeformation.cancel_pair remainingArc)
    _ = ringedArcHom := realize_remainingArc

/-- The diagram of the identity of admissible tangles on one pair of ends is idempotent. -/
theorem identityHom_comp_identityHom : identityHom ≫ identityHom = identityHom := by
  have h₁ : identityHom ≫ cupBeside = cupBeside ≫ beside identityHom (strandsHom 2) := by
    have h := (beside_left_first identityHom cupHom).symm.trans
      (beside_right_first identityHom cupHom)
    rw [beside_id_zero] at h
    exact h
  have h₂ : beside identityHom (strandsHom 2) =
      beside (beside identityHom (strandsHom 1)) (strandsHom 1) := by
    have h := eq_of_heq (beside_assoc identityHom (strandsHom 1) (strandsHom 1))
    rw [h, beside_id]
  have h₃ : beside (beside identityHom (strandsHom 1)) (strandsHom 1) ≫ ringedArcBeside =
      ringedArcBeside := by
    refine (beside_comp (beside identityHom (strandsHom 1)) ringedArcHom (strandsHom 1)
      (strandsHom 1)).symm.trans ?_
    rw [identityHom_beside_ringedArc, Category.comp_id]
  calc identityHom ≫ identityHom
      = (identityHom ≫ cupBeside) ≫ ringedArcBeside := (Category.assoc _ _ _).symm
    _ = cupBeside ≫ (beside identityHom (strandsHom 2) ≫ ringedArcBeside) := by
        rw [h₁]; exact Category.assoc _ _ _
    _ = identityHom := by
        rw [h₂]
        exact congrArg (cupBeside ≫ ·) h₃

end Kirby.KirbyTangleCat
