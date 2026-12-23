/-
The dots at bubbles at objects made by caps, with short kernel checks.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.CircleSlide
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelModels.PointBubble

/-!
# The dots at bubbles at objects made by caps

The objects made by caps from the shifts of the point are bounded coherent, are stable under
shifts and twists and have cohomology in one degree.  For dots that caps and crossings carry and
that are not zero at the cap of the point, the dot of every bubble at such an object links its
ends, and a turn back carries it to one that links the ends of their caps.

## Main definitions

* `KhovanovStudies.KernelModels.IsCapModel`
* `KhovanovStudies.KernelModels.IsBubbleDots`

## Main results

* `KhovanovStudies.KernelModels.IsCapModel.isInOneDegree`
* `KhovanovStudies.KernelModels.IsBubbleDots.linksEnds`
* `KhovanovStudies.KernelModels.linksEnds_turnTransform`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram CautisKamnitzer

namespace KhovanovStudies.KernelModels

attribute [local instance] wordOrder

/-- An exchange equation makes the image of one morphism a copy of the other. -/
def arrowIsoOfExchange {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {X Y : C} (f : X ⟶ Y)
    {Z : D} (σ : F.obj Y ≅ Z) {g : F.obj X ⟶ Z} (h : F.map f ≫ σ.hom = g) :
    F.mapArrow.obj (Arrow.mk f) ≅ Arrow.mk g :=
  Arrow.isoMk' (F.map f) g (Iso.refl _) σ ((Category.id_comp _).trans h.symm)

/-- Isomorphic objects have isomorphic values of a natural transformation of endofunctors. -/
def natTransArrowIso {C : Type*} [Category* C] {S : C ⥤ C} (θ : 𝟭 C ⟶ S) {A B : C} (e : A ≅ B) :
    Arrow.mk (θ.app A) ≅ Arrow.mk (θ.app B) :=
  Arrow.isoMk' _ _ e (S.mapIso e) (θ.naturality e.hom)

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The objects made by caps alone from the shifts and twists of the point. -/
inductive IsCapModel :
    ∀ (n : ℕ) (hn : n ≤ N), DerivedCategory (chartDiagram hn 2 w).Modules → Prop
  | point {s t : ℤ} {X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules} :
      Nonempty (X ≅ pointObject w N s t) → IsCapModel 0 (Nat.zero_le N) X
  | cap {n : ℕ} {hn : n ≤ N} {hn₂ : n + 2 ≤ N} {j : Fin (n + 1)}
      {X : DerivedCategory (chartDiagram hn 2 w).Modules}
      {Y : DerivedCategory (chartDiagram hn₂ 2 w).Modules} :
      IsCapModel n hn X → Nonempty (Y ≅ (CautisKamnitzer.capTransform w hn hn₂ j).obj X) →
        IsCapModel (n + 2) hn₂ Y

variable {w}

theorem IsCapModel.isBoundedCoherent {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsCapModel w n hn X) :
    GradedRingDiagram.isBoundedCoherent _ X := by
  induction h with
  | point e =>
    obtain ⟨e⟩ := e
    exact ObjectProperty.prop_of_iso _ e.symm (isBoundedCoherent_shiftTwist_unit w _ _)
  | cap _ e ih =>
    obtain ⟨e⟩ := e
    exact ObjectProperty.prop_of_iso _ e.symm (isBoundedCoherent_capTransform w _ _ _ ih)

/-- **Objects made by caps have cohomology in one degree.** -/
theorem IsCapModel.isInOneDegree {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsCapModel w n hn X) :
    IsInOneDegree X := by
  induction h with
  | point e =>
    obtain ⟨e⟩ := e
    exact (isInOneDegree_pointObject w _ _).of_iso e.symm
  | cap hX e ih =>
    obtain ⟨e⟩ := e
    exact (ih.capTransform _ _ hX.isBoundedCoherent).of_iso e.symm

/-- Shifts and twists keep them. -/
theorem IsCapModel.shiftTwist {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsCapModel w n hn X) (a b : ℤ) :
    IsCapModel w n hn (((chartDiagram hn 2 w).shiftTwist a b).obj X) := by
  induction h with
  | point e =>
    obtain ⟨e⟩ := e
    exact .point ⟨(GradedRingDiagram.shiftTwist _ a b).mapIso e ≪≫
      (shiftTwistAddIso _ rfl rfl).app _⟩
  | cap _ e ih =>
    obtain ⟨e⟩ := e
    exact .cap ih ⟨(GradedRingDiagram.shiftTwist _ a b).mapIso e ≪≫
      ((kernelTransformShiftTwistIso w _ a b).app _).symm⟩

variable (w) in
/-- What is asked of a family of dots on the rows that fit. -/
structure IsBubbleDots (θ : ∀ (n : ℕ) (hn : n < N), ℕ →
    (𝟭 (DerivedCategory (chartDiagram hn.le 2 w).Modules) ⟶ dotTwistShift w hn.le)) : Prop where
  /-- A cap carries the dot at the left end. -/
  cap {n : ℕ} (hn : n < N) (hn₂ : n + 2 < N) (j : Fin (n + 1)) : 1 ≤ j.val →
    ∀ A, GradedRingDiagram.isBoundedCoherent _ A →
      Nonempty ((CautisKamnitzer.capTransform w hn.le hn₂.le j).mapArrow.obj
          (Arrow.mk ((θ n hn 0).app A)) ≅
        Arrow.mk ((θ (n + 2) hn₂ 0).app ((CautisKamnitzer.capTransform w hn.le hn₂.le j).obj A)))
  /-- A crossing carries the dot on its left, or moves that at its right end one to the left.  The
  places are variables, so that their names are those of the user. -/
  crossing {n : ℕ} (hn₂ : n + 2 < N) {i : ℕ} : i < n →
    ∀ (p q : Fin (n + 1)), (p : ℕ) = i → (q : ℕ) = i + 1 →
    ∀ A, GradedRingDiagram.isBoundedCoherent _ A →
      Nonempty ((kernelTransform w (crossingKernel w hn₂.le (crossingType false false false)
          q)).mapArrow.obj (Arrow.mk ((θ (n + 2) hn₂ i).app A)) ≅
        Arrow.mk ((θ (n + 2) hn₂ i).app ((kernelTransform w (crossingKernel w hn₂.le
          (crossingType false false false) q)).obj A))) ∧
      Nonempty ((kernelTransform w (crossingKernel w hn₂.le (crossingType true false true)
          p)).mapArrow.obj (Arrow.mk ((θ (n + 2) hn₂ (i + 1)).app A)) ≅
        Arrow.mk ((θ (n + 2) hn₂ i).app ((kernelTransform w (crossingKernel w hn₂.le
          (crossingType true false true) p)).obj A)))
  /-- The dot is not zero at the cap of the point. -/
  point (hn₂ : 0 + 2 < N) (s t : ℤ) : (θ (0 + 2) hn₂ 0).app
    ((CautisKamnitzer.capTransform w (Nat.zero_le N) hn₂.le 0).obj (pointObject w N s t)) ≠ 0

variable {θ : ∀ (n : ℕ) (hn : n < N), ℕ →
  (𝟭 (DerivedCategory (chartDiagram hn.le 2 w).Modules) ⟶ dotTwistShift w hn.le)}

/-- Linked ends pass along a functor that moves past another.  All functors are variables. -/
theorem linksEnds_move {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    [HasZeroObject A] [HasShift A ℤ] [Preadditive A] [∀ k : ℤ, (shiftFunctor A k).Additive]
    [Pretriangulated A] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ k : ℤ, (shiftFunctor C k).Additive] [Pretriangulated C] {S : A ⥤ A} {S' : C ⥤ C}
    (U₀ : B ⥤ A) (F : A ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] (G : B ⥤ D) (U : D ⥤ C)
    (γ : S ⋙ F ≅ F ⋙ S') (d : G ⋙ U ≅ U₀ ⋙ F) {f : Arrow B} {f' : Arrow D}
    (g : G.mapArrow.obj f ≅ f') {P Q : A} (h : LinksEnds S (U₀.mapArrow.obj f) P Q) {P' Q' : C}
    (p : F.obj P ≅ P') (q : F.obj Q ≅ Q') : LinksEnds S' (U.mapArrow.obj f') P' Q' :=
  (((h.map F γ).of_iso (((Functor.mapArrowFunctor _ _).mapIso d).app f).symm).of_iso
    (U.mapArrow.mapIso g)).of_ends p q

/-- The dot of the circle at a copy of the point links its ends, whatever the name of the place. -/
theorem IsBubbleDots.linksEnds_point (hθ : IsBubbleDots w θ) {s t : ℤ}
    {X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules} (e : X ≅ pointObject w N s t)
    (hn₂ : 0 + 2 < N) (j : Fin (0 + 1)) :
    LinksEnds (dotTwistShift w (Nat.zero_le N))
      ((cupTransform w hn₂.le (Nat.zero_le N) j).mapArrow.obj (Arrow.mk ((θ (0 + 2) hn₂ j).app
        ((CautisKamnitzer.capTransform w (Nat.zero_le N) hn₂.le j).obj X))))
      (((chartDiagram (Nat.zero_le N) 2 w).shiftTwist 1 (-1)).obj X)
      (((chartDiagram (Nat.zero_le N) 2 w).shiftTwist (-1) 1).obj X) := by
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  suffices H : ∀ k : ℕ, k = 0 → LinksEnds (dotTwistShift w (Nat.zero_le N))
      ((cupTransform w hn₂.le (Nat.zero_le N) 0).mapArrow.obj (Arrow.mk ((θ (0 + 2) hn₂ k).app
        ((CautisKamnitzer.capTransform w (Nat.zero_le N) hn₂.le 0).obj X))))
      (((chartDiagram (Nat.zero_le N) 2 w).shiftTwist 1 (-1)).obj X)
      (((chartDiagram (Nat.zero_le N) 2 w).shiftTwist (-1) 1).obj X) from H _ rfl
  rintro k rfl
  have h : LinksEnds (dotTwistShift w (Nat.zero_le N)) _ _ _ :=
    linksEnds_circlePoint w hn₂.le s t (θ := θ (0 + 2) hn₂ 0) (hθ.point hn₂ s t)
  exact (h.of_iso ((cupTransform w hn₂.le (Nat.zero_le N) 0).mapArrow.mapIso
      (natTransArrowIso (θ (0 + 2) hn₂ 0)
        ((CautisKamnitzer.capTransform w (Nat.zero_le N) hn₂.le 0).mapIso e.symm)))).of_ends
    ((shiftTwist _ 1 (-1)).mapIso e.symm) ((shiftTwist _ (-1) 1).mapIso e.symm)

/-- The dot of a circle slides to the next place. -/
theorem IsBubbleDots.nonempty_bubbleDot_slide (hθ : IsBubbleDots w θ) {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules}
    (hX : GradedRingDiagram.isBoundedCoherent _ X)
    (hn₂ : n + 2 < N) {i : ℕ} (hi : i < n) (p q : Fin (n + 1)) (hp : (p : ℕ) = i)
    (hq : (q : ℕ) = i + 1) :
    Nonempty (((cupTransform w hn₂.le hn p).mapArrow.obj (Arrow.mk ((θ (n + 2) hn₂ p).app
          ((CautisKamnitzer.capTransform w hn hn₂.le p).obj X)))) ≅
        ((cupTransform w hn₂.le hn q).mapArrow.obj (Arrow.mk ((θ (n + 2) hn₂ q).app
          ((CautisKamnitzer.capTransform w hn hn₂.le q).obj X))))) := by
  obtain ⟨p, hpn⟩ := p
  obtain ⟨q, hqn⟩ := q
  change p = i at hp
  change q = i + 1 at hq
  subst hp hq
  exact nonempty_bubbleArrow_slide w hn hn₂.le hi (θ (n + 2) hn₂)
    (fun A hA => isBoundedCoherent_dotTwistShift w hn₂.le hA) hX (hθ.crossing hn₂ hi _ _ rfl rfl)

/-- **The dot of every bubble at an object made by caps links its ends.** -/
theorem IsBubbleDots.linksEnds (hθ : IsBubbleDots w θ) {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsCapModel w n hn X)
    (hn₂ : n + 2 < N) : ∀ i : Fin (n + 1), LinksEnds (dotTwistShift w hn)
      ((cupTransform w hn₂.le hn i).mapArrow.obj (Arrow.mk ((θ (n + 2) hn₂ i).app
          ((CautisKamnitzer.capTransform w hn hn₂.le i).obj X))))
      (((chartDiagram hn 2 w).shiftTwist 1 (-1)).obj X)
      (((chartDiagram hn 2 w).shiftTwist (-1) 1).obj X) := by
  suffices H : ∀ j : Fin (n + 1), (j : ℕ) = 0 → LinksEnds (dotTwistShift w hn)
      ((cupTransform w hn₂.le hn j).mapArrow.obj (Arrow.mk ((θ (n + 2) hn₂ j).app
          ((CautisKamnitzer.capTransform w hn hn₂.le j).obj X))))
      (((chartDiagram hn 2 w).shiftTwist 1 (-1)).obj X)
      (((chartDiagram hn 2 w).shiftTwist (-1) 1).obj X) by
    intro j
    obtain ⟨i, hi⟩ := j
    induction i with
    | zero => exact H _ rfl
    | succ i ih =>
      obtain ⟨e⟩ := hθ.nonempty_bubbleDot_slide (hn := hn) h.isBoundedCoherent hn₂
        (show i < n by omega) ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl rfl
      exact (ih (by omega)).of_iso e
  induction h with
  | @point s t X e =>
    obtain ⟨e⟩ := e
    exact fun j _ => hθ.linksEnds_point e hn₂ j
  | @cap m hm hm₂ j X Y hX e ih =>
    intro z hz
    obtain ⟨e⟩ := e
    have hm' : m + 2 < N := by omega
    obtain rfl : hm₂ = hm'.le := rfl
    obtain rfl : z = ⟨0, Nat.succ_pos _⟩ := Fin.ext hz
    obtain ⟨u⟩ := nonempty_capTransform_capTransform w hm hm'.le hn₂.le ⟨0, Nat.succ_pos m⟩ j
      (Nat.zero_le _) X
    obtain ⟨d⟩ := nonempty_kernelTransform_comp_iso w
      (nonempty_cupKernel_capKernel hm hm'.le hn₂.le w ⟨0, Nat.succ_pos _⟩ j (Nat.zero_le _))
    obtain ⟨c⟩ := hθ.cap hm' hn₂ ⟨j.val + 2, by omega⟩ (Nat.succ_pos _)
      ((CautisKamnitzer.capTransform w hm hm'.le ⟨0, Nat.succ_pos m⟩).obj X)
      (isBoundedCoherent_capTransform w hm hm'.le _ hX.isBoundedCoherent)
    exact linksEnds_move (cupTransform w hm'.le hm ⟨0, Nat.succ_pos m⟩)
      (CautisKamnitzer.capTransform w hm hm'.le j)
      (CautisKamnitzer.capTransform w hm'.le hn₂.le ⟨j.val + 2, by omega⟩)
      (cupTransform w hn₂.le hm'.le ⟨0, Nat.succ_pos _⟩)
      ((fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram hm 2 w)
        (chartDiagram hm'.le 2 w)).app (capKernel w hm hm'.le j)) d
      (c ≪≫ natTransArrowIso (θ (m + 2 + 2) hn₂ 0)
        (u ≪≫ (CautisKamnitzer.capTransform w hm'.le hn₂.le ⟨0, Nat.succ_pos _⟩).mapIso e.symm))
      (ih hm' ⟨0, Nat.succ_pos m⟩ rfl)
      ((kernelTransformShiftTwistIso w _ 1 (-1)).app X ≪≫ (shiftTwist _ 1 (-1)).mapIso e.symm)
      ((kernelTransformShiftTwistIso w _ (-1) 1).app X ≪≫ (shiftTwist _ (-1) 1).mapIso e.symm)

section Turn

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1))

/-- **A turn back carries a linking arrow at a bubble to one.** -/
theorem linksEnds_turnTransform {s t : ℤ}
    {f : Arrow (DerivedCategory (chartDiagram hn₂ 2 w).Modules)}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (hX : IsInOneDegree X)
    (hb : isBoundedCoherent _ X)
    (h : LinksEnds ((chartDiagram hn 2 w).derivedTwist (-2) ⋙
          shiftFunctor (DerivedCategory (chartDiagram hn 2 w).Modules) (2 : ℤ))
      ((cupTransform w hn₂ hn i).mapArrow.obj f) (((chartDiagram hn 2 w).shiftTwist 1 (-1)).obj X)
      (((chartDiagram hn 2 w).shiftTwist (-1) 1).obj X)) :
    let A := ((chartDiagram hn₂ 2 w).shiftTwist 1 (-1)).obj
      (((chartDiagram hn₂ 2 w).shiftTwist s (t - 1)).obj
        ((CautisKamnitzer.capTransform w hn hn₂ i).obj X))
    let B := ((chartDiagram hn₂ 2 w).shiftTwist (-1) 1).obj
      (((chartDiagram hn₂ 2 w).shiftTwist s (t - 1)).obj
        ((CautisKamnitzer.capTransform w hn hn₂ i).obj X))
    LinksEnds ((chartDiagram hn₂ 2 w).derivedTwist (-2) ⋙
        shiftFunctor (DerivedCategory (chartDiagram hn₂ 2 w).Modules) (2 : ℤ))
      ((kernelTransform w ((shiftTwist _ s t).obj
        (inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i)))).mapArrow.obj f) A B ∧
      (∀ u : A ⟶ B, u = 0) ∧
      ∀ u : (shiftFunctor (DerivedCategory (chartDiagram hn₂ 2 w).Modules) (1 : ℤ)).obj A ⟶ B,
        u = 0 := by
  intro A B
  let K := (shiftTwist _ s (t - 1)).obj (capKernel w hn hn₂ i)
  obtain ⟨e⟩ := nonempty_turnTransform_iso w hn hn₂ i (s := s) (sub_add_cancel t 1)
  let g : (kernelTransform w K).obj X ≅
      ((chartDiagram hn₂ 2 w).shiftTwist s (t - 1)).obj
        ((CautisKamnitzer.capTransform w hn hn₂ i).obj X) :=
    fourierMukaiShiftTwistAppIso _ _ _ s (t - 1) X
  have hY : IsInOneDegree
      (((chartDiagram hn₂ 2 w).shiftTwist s (t - 1)).obj
        ((CautisKamnitzer.capTransform w hn hn₂ i).obj X)) :=
    (hX.capTransform hn₂ i hb).shiftTwist s (t - 1)
  refine ⟨?_, hY.bubble_ends.1, hY.bubble_ends.2⟩
  exact ((h.map (kernelTransform w K)
      ((fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram hn 2 w)
        (chartDiagram hn₂ 2 w)).app K)).of_iso
      (((Functor.mapArrowFunctor _ _).mapIso e).app f).symm).of_ends
    ((kernelTransformShiftTwistIso w K 1 (-1)).app X ≪≫ (shiftTwist _ 1 (-1)).mapIso g)
    ((kernelTransformShiftTwistIso w K (-1) 1).app X ≪≫ (shiftTwist _ (-1) 1).mapIso g)

end Turn

end KhovanovStudies.KernelModels

end
