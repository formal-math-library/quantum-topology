import Canon.Lemmas.Kirby.Handlebody.ActionFamily
import Canon.Lemmas.Kirby.Handlebody.TwistFamily

/-!
# A knotted arc is a marked strand up to 2-deformation

A marked strand runs upwards, so it is not knotted in itself.  The parallels of a long trefoil
are nevertheless the parallels of a marked strand: a bundle winds once round a parallel of
itself exactly as it winds round one loop with a dotted unknot, by sliding and cancelling.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

open KirbyDiagram

theorem tensorHom_whiskerLeft_heq (P : KirbyTangleCat) {A A' B B' : KirbyTangleCat} (f : A ⟶ A')
    (g : B ⟶ B') : HEq (P ◁ f ⊗ₘ g) (P ◁ (f ⊗ₘ g)) := by
  rw [show (P ◁ f ⊗ₘ g) = (α_ P A B).hom ≫ P ◁ (f ⊗ₘ g) ≫ (α_ P A' B').inv by
    simp only [tensorHom_def]; monoidal, associator_eq, associator_eq, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)

theorem tensorHom_heq_left {A A' V W : KirbyTangleCat} {f : A ⟶ A'} {f' : V ⟶ W}
    (hA : A = V) (hA' : A' = W) (hf : HEq f f') {B B' : KirbyTangleCat} (g : B ⟶ B') :
    HEq (f ⊗ₘ g) (f' ⊗ₘ g) := by
  subst hA hA' hf
  rfl

/-- Three classes side by side with further strands on the left. -/
theorem tensorHom₃_whiskerLeft_heq (P : KirbyTangleCat) {A A' B B' D D' : KirbyTangleCat}
    (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    HEq ((P ◁ f ⊗ₘ g) ⊗ₘ h) (P ◁ ((f ⊗ₘ g) ⊗ₘ h)) :=
  (tensorHom_heq_left (congrArg mk (Nat.add_assoc _ _ _)) (congrArg mk (Nat.add_assoc _ _ _))
    (tensorHom_whiskerLeft_heq P f g) h).trans (tensorHom_whiskerLeft_heq P (f ⊗ₘ g) h)

theorem homMk_strands_comp_strands {a b c d : ℕ} (h : a = b) (f : KirbyDiagram b c) (h' : c = d) :
    HEq (homMk (((strands h).comp f).comp (strands h'))) (homMk f) := by
  subst h h'
  exact heq_of_eq (homMk_sound ((TwoDeformation.comp_id _).trans (.id_comp _)))

/-- A piece between parallel strands, with further strands on the left. -/
theorem homMk_piece_heq (p l r : ℕ) {a b : ℕ} (x : KirbyDiagram a b) :
    HEq (homMk (((KirbyDiagram.id (p + l)).tensor x).tensor (KirbyDiagram.id r)))
      ((KirbyTangleCat.mk p) ◁ homMk
          (((KirbyDiagram.id l).tensor x).tensor (KirbyDiagram.id r))) := by
  have e : homMk (KirbyDiagram.id (p + l)) = (KirbyTangleCat.mk p) ◁ homMk (KirbyDiagram.id l) :=
    (MonoidalCategory.whiskerLeft_id (KirbyTangleCat.mk p) (KirbyTangleCat.mk l)).symm
  change HEq ((homMk (KirbyDiagram.id (p + l)) ⊗ₘ homMk x) ⊗ₘ homMk (KirbyDiagram.id r)) _
  rw [e]
  exact tensorHom₃_whiskerLeft_heq _ _ _ _

/-- A marked strand with further strands on its left. -/
theorem exists_markedStrand_whiskerLeft (p : ℕ) {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    ∃ T' : MarkedStrand (p + l) r (p + l') r', ∀ k : ℕ,
      HEq (homMk (T'.realize k)) ((KirbyTangleCat.mk p) ◁ homMk (T.realize k)) := by
  induction T with
  | side f g =>
    exact ⟨MarkedStrand.side ((KirbyDiagram.id p).tensor f) g, fun k =>
      tensorHom₃_whiskerLeft_heq _ (homMk f) (homMk (KirbyDiagram.id k)) (homMk g)⟩
  | comp S T ihS ihT =>
    obtain ⟨S', hS⟩ := ihS
    obtain ⟨T', hT⟩ := ihT
    refine ⟨S'.comp T', fun k => ?_⟩
    change HEq (homMk (S'.realize k) ≫ homMk (T'.realize k))
      ((KirbyTangleCat.mk p) ◁ (homMk (S.realize k) ≫ homMk (T.realize k)))
    rw [MonoidalCategory.whiskerLeft_comp]
    refine comp_heq_comp ?_ ?_ ?_ (hS k) (hT k) <;>
      exact congrArg mk (by simp only [Nat.add_assoc])
  | passRight l r o =>
    refine ⟨MarkedStrand.passRight (p + l) r o, fun k => (homMk_strands_comp_strands _ _ _).trans
      ((homMk_piece_heq p l r _).trans (whiskerLeft_heq rfl ?_ ?_
        (homMk_strands_comp_strands _ _ _).symm))⟩ <;>
      exact congrArg mk (by omega)
  | passLeft l r o =>
    refine ⟨MarkedStrand.passLeft (p + l) r o, fun k => (homMk_strands_comp_strands _ _ _).trans
      ((homMk_piece_heq p l r _).trans (whiskerLeft_heq rfl ?_ ?_
        (homMk_strands_comp_strands _ _ _).symm))⟩ <;>
      exact congrArg mk (by omega)
  | kink l r b =>
    exact ⟨MarkedStrand.kink (p + l) r b, fun k => homMk_piece_heq p l r _⟩
  | ring l i j r =>
    obtain ⟨T', hT⟩ := exists_markedStrand_cast₄ (Nat.add_assoc p l i) rfl
      (Nat.add_assoc p l i) rfl (MarkedStrand.ring (p + l) i j r)
    refine ⟨T', fun k => (hT k).trans ((homMk_strands_comp_strands _ _ _).trans
      ((homMk_piece_heq p l r _).trans (whiskerLeft_heq rfl ?_ ?_
        (homMk_strands_comp_strands _ _ _).symm)))⟩ <;>
      exact congrArg mk (by omega)

/-- A family with further strands on the left. -/
theorem IsArcFamily.whiskerLeft {L M : KirbyTangleCat} {Φ : ∀ A, L ⊗ A ⟶ M ⊗ A}
    (hΦ : IsArcFamily Φ) (P : KirbyTangleCat) :
    IsArcFamily fun A => (α_ P L A).hom ≫ P ◁ Φ A ≫ (α_ P M A).inv := by
  intro j
  obtain ⟨T, hT⟩ := hΦ j
  obtain ⟨T₁, h₁⟩ := exists_markedStrand_whiskerLeft P.ends T
  obtain ⟨T₂, h₂⟩ := exists_markedStrand_cast (Nat.add_assoc P.ends L.ends j).symm
    (Nat.add_assoc P.ends M.ends j).symm T₁
  refine ⟨T₂, fun k => (h₂ k).trans ((h₁ k).trans ?_)⟩
  simp only [associator_eq, eqToIso.hom, eqToIso.inv]
  refine HEq.trans ?_ ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  exact whiskerLeft_heq rfl (congrArg mk (Nat.add_assoc L.ends j k))
    (congrArg mk (Nat.add_assoc M.ends j k)) (hT k)

/-- The double crossing of a fixed bundle with the parallels of a marked strand is a family. -/
theorem isArcFamily_monodromy (b : Bool) (P : KirbyTangleCat) :
    letI := signedBraiding b
    IsArcFamily fun A => (β_ P A).hom ≫ (β_ A P).hom := by
  refine ((((isArcFamily_whiskerRight (ρ_ P).inv).comp
    (((isArcFamily_bundleTwist (!b)).whiskerLeft P).comp
      (isArcFamily_whiskerRight (ρ_ P).hom))).comp
        (isArcFamily_whiskerRight (bundleTwist (!b) P))).comp
    ((isArcFamily_whiskerRight (λ_ P).inv).comp
      (((isArcFamily_bundleTwist b).shift P).comp (isArcFamily_whiskerRight (λ_ P).hom)))).congr
        fun A => ?_
  have hc (B : KirbyTangleCat) : bundleTwist (!b) B ≫ bundleTwist b B = 𝟙 B := by
    simpa using bundleTwist_comp (!b) B
  rw [signedBraiding_omega b P A]
  have h : (P ◁ bundleTwist (!b) A ≫ bundleTwist (!b) P ▷ A) ≫ bundleTwist b (P ⊗ A) =
      @ActionAlgebra.omega _ _ _ (signedBraiding (!b)) P A := by
    rw [bundleTwist_tensor, ← tensorHom_def', tensorHom_comp_tensorHom_assoc, hc, hc,
      id_tensorHom_id, Category.id_comp]
  rw [← h]
  monoidal

/-- The long trefoil of a bundle: three crossings of the bundle with itself, the right strand
closed. -/
def trefoilTwist (A : KirbyTangleCat) : A ⟶ A :=
  𝟙 A ⊗≫ A ◁ cupAt A ⊗≫ ((β_ A A).hom ≫ (β_ A A).hom ≫ (β_ A A).hom) ▷ A ⊗≫ A ◁ capAt A ⊗≫ 𝟙 A

theorem trefoilTwist_unit : trefoilTwist (𝟙_ KirbyTangleCat) = 𝟙 _ := by
  have hb : (β_ (𝟙_ KirbyTangleCat) (𝟙_ KirbyTangleCat)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  refine Eq.trans ?_ (bundleTwist_unit true)
  rw [bundleTwist_eq_curl]
  simp only [trefoilTwist, Curl.curl, hb, Category.comp_id]

/-- A closed bundle through a factorised coupon. -/
theorem close_factor {A A' P : KirbyTangleCat} (η : 𝟙_ KirbyTangleCat ⟶ A ⊗ A')
    (e : A ⊗ A' ⟶ 𝟙_ KirbyTangleCat) (f : A ⟶ P ⊗ A) (b : A ⊗ A ⟶ A ⊗ A) (a : P ⊗ A ⟶ A) :
    (𝟙 A ⊗≫ A ◁ η ⊗≫ (f ▷ A ⊗≫ P ◁ b ⊗≫ a ▷ A) ▷ A' ⊗≫ A ◁ e ⊗≫ 𝟙 A) =
      f ≫ P ◁ (𝟙 A ⊗≫ A ◁ η ⊗≫ b ▷ A' ⊗≫ A ◁ e ⊗≫ 𝟙 A) ≫ a :=
  calc _ = 𝟙 _ ⊗≫ (A ◁ η ≫ f ▷ (A ⊗ A')) ⊗≫ P ◁ b ▷ A' ⊗≫
        (a ▷ (A ⊗ A') ≫ A ◁ e) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ KirbyTangleCat ≫ (P ⊗ A) ◁ η) ⊗≫ P ◁ b ▷ A' ⊗≫
        ((P ⊗ A) ◁ e ≫ a ▷ 𝟙_ KirbyTangleCat) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange f η, ← whisker_exchange a e]
    _ = _ := by monoidal

attribute [local instance] strandPairing

/-- The double crossing of a bundle with one strand, bent and moved to the right of the pair. -/
theorem bendAt_monodromy_braiding (A : KirbyTangleCat) :
    LoopTurn.bendAt ((β_ A strand).hom ≫ (β_ strand A).hom) ≫ (β_ A (strand ⊗ strand)).hom =
      (λ_ A).inv ≫ cupOne ▷ A ≫ (α_ strand strand A).hom ≫
        strand ◁ ((β_ A strand).inv ≫ (β_ strand A).inv) ≫ (α_ strand strand A).inv ≫
          (β_ (strand ⊗ strand) A).hom ≫ (β_ A (strand ⊗ strand)).hom := by
  have h := BraidedCategory.braiding_naturality_right A cupOne
  rw [braiding_tensorUnit_right, BraidedCategory.braiding_tensor_right_hom] at h
  simp only [Category.assoc] at h
  have h' : (ρ_ A).inv ≫ A ◁ cupOne ≫ (α_ A strand strand).inv ≫ (β_ A strand).hom ▷ strand =
      (λ_ A).inv ≫ cupOne ▷ A ≫ (α_ strand strand A).hom ≫ strand ◁ (β_ A strand).inv ≫
        (α_ strand A strand).inv := by
    rw [← cancel_mono ((α_ strand A strand).hom ≫ strand ◁ (β_ A strand).hom ≫
      (α_ strand strand A).inv), ← cancel_epi (ρ_ A).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [h]
    simp
  simp only [LoopTurn.bendAt, comp_whiskerRight, Category.assoc,
    show η_ strand strand = cupOne from rfl]
  rw [reassoc_of% h', BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  simp

/-- The long trefoil is the winding round one loop with a dotted unknot, curled. -/
theorem trefoilTwist_eq (A : KirbyTangleCat) :
    trefoilTwist A = LoopTurn.bendAt ((β_ A strand).hom ≫ (β_ strand A).hom) ≫
      (β_ A (strand ⊗ strand)).hom ≫ (strand ⊗ strand) ◁ bundleTwist true A ≫ action A := by
  have hD : (β_ A A).hom ≫ (β_ A A).hom =
      LoopTurn.bendAt ((β_ A strand).hom ≫ (β_ strand A).hom) ▷ A ≫
        (α_ A (strand ⊗ strand) A).hom ≫ A ◁ action A := by
    obtain ⟨n⟩ := A
    exact ((isArcFamily_monodromy true ⟨n⟩).familyLoop_eq n).symm
  have hn : A ◁ action A ≫ (β_ A A).hom =
      (α_ A (strand ⊗ strand) A).inv ≫ (β_ A (strand ⊗ strand)).hom ▷ A ≫
        (α_ (strand ⊗ strand) A A).hom ≫ (strand ⊗ strand) ◁ (β_ A A).hom ≫
          (α_ (strand ⊗ strand) A A).inv ≫ action A ▷ A := by
    rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp
  have hk : bundleTwist true A =
      𝟙 A ⊗≫ A ◁ cupAt A ⊗≫ (β_ A A).hom ▷ A ⊗≫ A ◁ capAt A ⊗≫ 𝟙 A :=
    bundleTwist_eq_curl true A
  rw [hk, ← Category.assoc (LoopTurn.bendAt _), ← close_factor, trefoilTwist,
    reassoc_of% hD, hn]
  monoidal

/-- The long trefoils of all bundles are the parallels of a marked strand. -/
theorem isArcFamily_trefoilTwist :
    IsArcFamily fun A => 𝟙_ KirbyTangleCat ◁ trefoilTwist A := by
  refine ((isArcFamily_whiskerRight cupOne).comp
    ((((isArcFamily_monodromy false strand).whiskerLeft strand).comp
      (isArcFamily_monodromy true (strand ⊗ strand))).comp
        (((isArcFamily_whiskerRight (ρ_ (strand ⊗ strand)).inv).comp
          (((isArcFamily_bundleTwist true).whiskerLeft (strand ⊗ strand)).comp
            (isArcFamily_whiskerRight (ρ_ (strand ⊗ strand)).hom))).comp
              isActionFamily_action))).congr fun A => ?_
  rw [trefoilTwist_eq, ← Category.assoc (LoopTurn.bendAt _), bendAt_monodromy_braiding]
  have hf : (@BraidedCategory.braiding _ _ _ (signedBraiding false) strand A).hom ≫
      (@BraidedCategory.braiding _ _ _ (signedBraiding false) A strand).hom =
        (β_ A strand).inv ≫ (β_ strand A).inv := rfl
  rw [hf]
  monoidal

end Kirby.KirbyTangleCat
