/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.ShortSum

/-!
# The vectors of strands at the coupons

In the scalar of a colouring of the faces every half of an arc has a vector at its coupon. It
depends linearly on the vector in the middle of the arc, and morphisms slide along the strand.

## Main definitions

* `FurtherTheory.GraphHQFT.PlexusPresentation.strandVec`: the vector of a strand at its coupon.
* `FurtherTheory.GraphHQFT.PlexusPresentation.middleFace`: the faces in the middle of an arc.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.strandVec_comp`: morphisms slide along strands.
* `FurtherTheory.GraphHQFT.PlexusPresentation.stripWeight_eq_trace`: the weight of the switches.
* `FurtherTheory.GraphHQFT.PlexusPresentation.middleFace_eq`: in the middle of an arc there is one
  face on each side.
* `FurtherTheory.GraphHQFT.PlexusPresentation.exists_strandVec_eq`: linearity.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT
open StateSum (sphericalTrace)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x}

/-! ### The middle of an arc -/

namespace StateSumPresentation

variable {Q : StateSumPresentation P}

theorem mk_far (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    {l l' : P.graph.Leg} (hl : l.tip.1 = l'.tip.1) (hne : l ≠ l') (o : Bool) :
    (Quot.mk _ ((Q.far l, o), if Q.rises l then 0 else 2) : Q.Face) =
      Quot.mk _ ((Q.far l', !o), if Q.rises l' then 0 else 2) := by
  refine mk_eq_mk_of_turn (hK.2.2.1 _ (Q.pole (.inl l.tip.1)).2.1 (Q.pole (.inl l.tip.1)).2.2)
    (far_injective.ne hne) (far_face_middle l) (hl ▸ far_face_middle l') (fun u hu hs => ?_) ?_
  · obtain ⟨j, hj⟩ := TriangulationB.Simplex.exists_face_eq hs
    rcases hu with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · by_cases h : j = 1
      · rw [h, near_face_one] at hj
        exact (Sum.inr_ne_inl (Q.pole_injective hj)).elim
      · exact (not_isLink_pole _ (hj ▸ isLink_near h)).elim
    · by_cases h : j = if Q.rises m then 0 else 2
      · rw [h, far_face_middle] at hj
        have hm : m.tip.1 = l.tip.1 := Sum.inl_injective (Q.pole_injective hj)
        have key : ∀ b b' b'' : Bool, b ≠ b' → b'' = b ∨ b'' = b' := by decide
        have hb : l.tip.2 ≠ l'.tip.2 := fun h => hne (RibbonGraph.eq_of_tip_eq (Prod.ext hl h))
        exact (key _ _ m.tip.2 hb).imp
          (fun h => congrArg Q.far (RibbonGraph.eq_of_tip_eq (Prod.ext hm h)))
          fun h => congrArg Q.far (RibbonGraph.eq_of_tip_eq (Prod.ext (hm.trans hl) h))
      · exact (not_isLink_pole _ (hj ▸ isLink_far h)).elim
  · unfold turn
    cases Q.rises l <;> cases Q.rises l' <;> cases o <;> simp

end StateSumPresentation

namespace PlexusPresentation

variable {Q : PlexusPresentation P} (hQ : ∀ l, Q.number l = 2)

/-- The face on a side of a strip in the middle of the arc. -/
def middleFace (l : P.graph.Leg) (o : Bool) : Q.Face :=
  Quot.mk _ (((entry hQ 1 l).1, o), if (entry hQ 0 l).2 then 0 else 2)

/-- **In the middle of an arc** there is one face on each side. -/
theorem middleFace_eq (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    {l l' : P.graph.Leg} (hl : l.tip.1 = l'.tip.1) (hne : l ≠ l') (o : Bool) :
    middleFace hQ l o = middleFace hQ l' !o :=
  congrArg (faceEquiv hQ)
    (StateSumPresentation.mk_far (Q := toStateSumPresentation hQ) hK hl hne o)

/-! ### Strands -/

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem comp_front {A L R B M N M' U U' : C} (p : L ⟶ M ⊗ N)
    (f : (A ⊗ M) ⊗ N ⊗ B ⟶ U ⊗ (A ⊗ M) ⊗ M' ⊗ B) (q : M ⊗ M' ⟶ R) (b : U ⟶ U') :
    (A ◁ p ▷ B ⊗≫ f ⊗≫ U ◁ A ◁ q ▷ B) ≫ b ▷ (A ⊗ R ⊗ B) =
      A ◁ p ▷ B ⊗≫ (f ≫ b ▷ ((A ⊗ M) ⊗ M' ⊗ B)) ⊗≫ U' ◁ A ◁ q ▷ B := by
  calc
    _ = A ◁ p ▷ B ⊗≫ f ⊗≫ (U ◁ (A ◁ q ▷ B) ≫ b ▷ (A ⊗ R ⊗ B)) := by monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem comp_back {A L R B M N M' U U' : C} (p : L ⟶ M ⊗ N)
    (f : A ⊗ M ⊗ N ⊗ B ⟶ U ⊗ A ⊗ M' ⊗ N ⊗ B) (q : M' ⊗ N ⟶ R) (b : U ⟶ U') :
    (A ◁ p ▷ B ⊗≫ f ⊗≫ U ◁ A ◁ q ▷ B) ≫ b ▷ (A ⊗ R ⊗ B) =
      A ◁ p ▷ B ⊗≫ (f ≫ b ▷ (A ⊗ M' ⊗ N ⊗ B)) ⊗≫ U' ◁ A ◁ q ▷ B := by
  calc
    _ = A ◁ p ▷ B ⊗≫ f ⊗≫ (U ◁ (A ◁ q ▷ B) ≫ b ▷ (A ⊗ R ⊗ B)) := by monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] (c : Q.Face → C)
  (s : Q.Side → ℕ)

/-- **A morphism slides along a strand** behind the faces in front of it. -/
theorem strand_comp {U U' V V' : C} (y : ∀ L R : C, L ⟶ V ⊗ R) {κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A}
    {κ' : ∀ A : C, A ⊗ V' ⟶ U' ⊗ A} {a : V ⟶ V'} {b : U ⟶ U'}
    (h : ∀ A, κ A ≫ b ▷ A = A ◁ a ≫ κ' A) (ts : List (Q.T.Simplex 2 × Bool)) : ∀ A L R B : C,
      strand k c s y κ ts A L R B ≫ b ▷ (A ⊗ R ⊗ B) =
        strand k c s (fun L R => y L R ≫ a ▷ R) κ' ts A L R B := by
  induction ts with
  | nil =>
    intro A L R B
    rw [strand_nil, strand_nil]
    calc
      _ = A ◁ y L R ▷ B ⊗≫ (κ A ≫ b ▷ A) ▷ (R ⊗ B) ⊗≫ 𝟙 (U' ⊗ A ⊗ R ⊗ B) := by monoidal
      _ = _ := by
        rw [h]
        monoidal
  | cons t ts ih =>
    intro A L R B
    obtain ⟨t, m⟩ := t
    cases m
    · rw [strand_false, strand_false, ← ih, comp_back]
    · rw [strand_true, strand_true, ← ih, comp_front]

/-- A strand with a face in front of it depends linearly on the part behind the face. -/
private theorem exists_strand_cons {U V : C} (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) (t : Q.T.Simplex 2)
    (m : Bool) (ts : List (Q.T.Simplex 2 × Bool)) (A L R B : C) :
    let L' := c (Quot.mk _ ((t, true), bif m then 2 else 0))
    let R' := c (Quot.mk _ ((t, false), bif m then 2 else 0))
    ∃ (A' B' : C) (Θ : (A' ⊗ L' ⊗ B' ⟶ U ⊗ A' ⊗ R' ⊗ B') →ₗ[k] (A ⊗ L ⊗ B ⟶ U ⊗ A ⊗ R ⊗ B)),
      ∀ y : ∀ L R : C, L ⟶ V ⊗ R,
        strand k c s y κ ((t, m) :: ts) A L R B = Θ (strand k c s y κ ts A' L' R' B') := by
  cases m <;> dsimp only [cond_true, cond_false]
  · exact ⟨_, _, {
      toFun f := A ◁ vec k L _ (s (t, true)) ▷ B ⊗≫ f ⊗≫ U ◁ A ◁ covec k R _ (s (t, false)) ▷ B
      map_add' := by simp [monoidalComp]
      map_smul' := by simp [monoidalComp] }, fun y => strand_false c s y κ A L R B t ts⟩
  · exact ⟨_, _, {
      toFun f := A ◁ vec k L _ (s (t, true)) ▷ B ⊗≫ f ⊗≫ U ◁ A ◁ covec k R _ (s (t, false)) ▷ B
      map_add' := by simp [monoidalComp]
      map_smul' := by simp [monoidalComp] }, fun y => strand_true c s y κ A L R B t ts⟩

/-- A strand depends linearly on the morphism from which it starts. -/
theorem exists_strand_eq {U V : C} (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) (t : Q.T.Simplex 2) (m : Bool)
    (ts : List (Q.T.Simplex 2 × Bool)) : ∀ A L R B : C,
      ∃ Θ : (c (Quot.mk _ ((t, true), bif m then 2 else 0)) ⟶
          V ⊗ c (Quot.mk _ ((t, false), bif m then 2 else 0))) →ₗ[k]
            (A ⊗ L ⊗ B ⟶ U ⊗ A ⊗ R ⊗ B), ∀ y : ∀ L R : C, L ⟶ V ⊗ R,
        strand k c s y κ (ts ++ [(t, m)]) A L R B = Θ (y _ _) := by
  have key (A L R B : C) : ∃ Θ : (L ⟶ V ⊗ R) →ₗ[k] (A ⊗ L ⊗ B ⟶ U ⊗ A ⊗ R ⊗ B),
      ∀ y : ∀ L R : C, L ⟶ V ⊗ R, strand k c s y κ [] A L R B = Θ (y L R) :=
    ⟨{  toFun y := A ◁ y ▷ B ⊗≫ κ A ▷ (R ⊗ B) ⊗≫ 𝟙 (U ⊗ A ⊗ R ⊗ B)
        map_add' := by simp [monoidalComp]
        map_smul' := by simp [monoidalComp] }, fun _ => rfl⟩
  induction ts with
  | nil =>
    intro A L R B
    obtain ⟨A', B', Ξ, hΞ⟩ := exists_strand_cons (k := k) c s κ t m [] A L R B
    obtain ⟨Θ, hΘ⟩ := key A' _ _ B'
    exact ⟨Ξ.comp Θ, fun y => (hΞ y).trans (congrArg Ξ (hΘ y))⟩
  | cons u ts ih =>
    intro A L R B
    obtain ⟨A', B', Ξ, hΞ⟩ := exists_strand_cons (k := k) c s κ u.1 u.2 (ts ++ [(t, m)]) A L R B
    obtain ⟨Θ, hΘ⟩ := ih A' _ _ B'
    exact ⟨Ξ.comp Θ, fun y => (hΞ y).trans (congrArg Ξ (hΘ y))⟩

/-! ### The vectors at the coupons -/

variable (k) in
/-- The vector of a strand at its coupon. -/
def strandVec {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A)
    (l : P.graph.Leg) : c (Q.beside l true) ⟶ U ⊗ c (Q.beside l false) :=
  let L := c (Q.beside l true)
  let R := c (Q.beside l false)
  𝟙 L ⊗≫ strand k c s y κ (List.ofFn (Q.strip l)) (𝟙_ C) L R (𝟙_ C) ⊗≫ 𝟙 (U ⊗ R)

variable {c s} in
/-- **Morphisms slide along the strands.** -/
theorem strandVec_comp {U U' V V' : C} {y : ∀ L R : C, L ⟶ V ⊗ R} {κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A}
    {κ' : ∀ A : C, A ⊗ V' ⟶ U' ⊗ A} {a : V ⟶ V'} {b : U ⟶ U'}
    (h : ∀ A, κ A ≫ b ▷ A = A ◁ a ≫ κ' A) (l : P.graph.Leg) :
    strandVec k c s y κ l ≫ b ▷ _ = strandVec k c s (fun L R => y L R ≫ a ▷ R) κ' l := by
  have h' := strand_comp (k := k) c s y h (List.ofFn (Q.strip l)) (𝟙_ C) (c (Q.beside l true))
    (c (Q.beside l false)) (𝟙_ C)
  rw [strandVec, strandVec, ← h']
  monoidal

/-- The vector of a strand depends linearly on the one in the middle of the arc. -/
theorem exists_strandVec_eq {U V : C} (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) (l : P.graph.Leg) :
    ∃ Θ : (c (middleFace hQ l true) ⟶ V ⊗ c (middleFace hQ l false)) →ₗ[k]
        (c (Q.beside l true) ⟶ U ⊗ c (Q.beside l false)),
      ∀ y : ∀ L R : C, L ⟶ V ⊗ R, strandVec k c s y κ l = Θ (y _ _) := by
  have h : List.ofFn (Q.strip l) = [entry hQ 0 l] ++ [((entry hQ 1 l).1, !(entry hQ 0 l).2)] := by
    rw [ofFn_strip hQ, ← (vertex_entry hQ l).2.2]
    rfl
  have hi : (bif !(entry hQ 0 l).2 then 2 else 0 : Fin 3) = if (entry hQ 0 l).2 then 0 else 2 := by
    cases (entry hQ 0 l).2 <;> rfl
  have hΘ := exists_strand_eq (k := k) c s κ (entry hQ 1 l).1 (!(entry hQ 0 l).2)
    [entry hQ 0 l] (𝟙_ C) (c (Q.beside l true)) (c (Q.beside l false)) (𝟙_ C)
  rw [hi, ← h] at hΘ
  obtain ⟨Θ, hΘ⟩ := hΘ
  have key (L R : C) : ∃ Ξ : (𝟙_ C ⊗ L ⊗ 𝟙_ C ⟶ U ⊗ 𝟙_ C ⊗ R ⊗ 𝟙_ C) →ₗ[k] (L ⟶ U ⊗ R),
      ∀ f, 𝟙 L ⊗≫ f ⊗≫ 𝟙 (U ⊗ R) = Ξ f :=
    ⟨{  toFun f := 𝟙 L ⊗≫ f ⊗≫ 𝟙 (U ⊗ R)
        map_add' := by simp [monoidalComp]
        map_smul' := by simp [monoidalComp] }, fun _ => rfl⟩
  obtain ⟨Ξ, hΞ⟩ := key (c (Q.beside l true)) (c (Q.beside l false))
  exact ⟨Ξ.comp Θ, fun y => (congrArg (fun f => 𝟙 _ ⊗≫ f ⊗≫ 𝟙 (U ⊗ _)) (hΘ y)).trans (hΞ _)⟩

section Weight

variable {G : Type w'} [Group G] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S)
  {U : P.graph.Leg → γ.GCentre} {V : Fin P.graph.arcs → γ.GCentre} (g : P.graph.Leg → G)
  (ψ : ∀ l, signed (l.tip.2 != false) (V l.tip.1) ⟶
    (S.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) (U l)))

open scoped Classical in
/-- The weight of the switches of a strand is the trace of its vector with the states at the
coupon. -/
theorem stripWeight_eq_trace (m : Fin P.graph.arcs → ℕ) (o : P.graph.Leg → ℕ) (l : P.graph.Leg) :
    stripWeight c hS g ψ s m o l = sphericalTrace k _ (strandVec k c s
      (fun L R => fromMiddle k (Grading.GCentre.forget γ) (V l.tip.1) (m l.tip.1) L R l.tip.2)
      (fun A => if h : γ.component (g l) A then A ◁ (ψ l).f ≫ (hS.enhancedBraiding h _).inv else 0)
        l ≫ covec k _ _ (o l)) := by
  have key {L R U : C} (f : 𝟙_ C ⊗ L ⊗ 𝟙_ C ⟶ U ⊗ 𝟙_ C ⊗ R ⊗ 𝟙_ C) (z : U ⊗ R ⟶ L) :
      𝟙 L ⊗≫ f ⊗≫ z = (𝟙 L ⊗≫ f ⊗≫ 𝟙 (U ⊗ R)) ≫ z := by
    simp [monoidalComp]
  exact congrArg (sphericalTrace k _) (key _ _)

end Weight

end PlexusPresentation

end FurtherTheory.GraphHQFT
