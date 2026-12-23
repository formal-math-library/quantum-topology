/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GCentre.EnhancedBraiding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.NeutralDimension
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.NormalForm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Representatives
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Short
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.StripWeight

/-!
# State sums of plexuses with two triangles in every strip

The state sum of a coloured graph over the `G`-centre, computed with a plexus whose strips consist
of two triangles each, is the one in the normal form.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.strand_pair`: a strand that passes two switches.
* `FurtherTheory.GraphHQFT.isStateSum_stateSum`: the state sum.
* `FurtherTheory.GraphHQFT.StateSumPresentation.isStateSum_stateSum`: the state sum of a
  presentation in normal form.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace PlexusPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : PlexusPresentation P}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] (c : Q.Face → C) (s : Q.Side → ℕ) {U V : C}
  (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) (A L R B : C)

theorem strand_nil : strand k c s y κ [] A L R B =
    A ◁ y L R ▷ B ⊗≫ κ A ▷ (R ⊗ B) ⊗≫ 𝟙 (U ⊗ A ⊗ R ⊗ B) :=
  rfl

theorem strand_true (t : Q.T.Simplex 2) (ts : List (Q.T.Simplex 2 × Bool)) :
    strand k c s y κ ((t, true) :: ts) A L R B =
      A ◁ vec k L (c (Quot.mk _ ((t, true), 0)) ⊗ c (Quot.mk _ ((t, true), 2))) (s (t, true)) ▷ B ⊗≫
        strand k c s y κ ts (A ⊗ c (Quot.mk _ ((t, true), 0))) (c (Quot.mk _ ((t, true), 2)))
          (c (Quot.mk _ ((t, false), 2))) B ⊗≫
        U ◁ A ◁ covec k R (c (Quot.mk _ ((t, true), 0)) ⊗ c (Quot.mk _ ((t, false), 2)))
          (s (t, false)) ▷ B :=
  rfl

theorem strand_false (t : Q.T.Simplex 2) (ts : List (Q.T.Simplex 2 × Bool)) :
    strand k c s y κ ((t, false) :: ts) A L R B =
      A ◁ vec k L (c (Quot.mk _ ((t, true), 0)) ⊗ c (Quot.mk _ ((t, true), 2))) (s (t, true)) ▷ B ⊗≫
        strand k c s y κ ts A (c (Quot.mk _ ((t, true), 0)))
          (c (Quot.mk _ ((t, false), 0))) (c (Quot.mk _ ((t, true), 2)) ⊗ B) ⊗≫
        U ◁ A ◁ covec k R (c (Quot.mk _ ((t, false), 0)) ⊗ c (Quot.mk _ ((t, true), 2)))
          (s (t, false)) ▷ B :=
  rfl

omit A L R B in
/-- **A strand that passes two switches** with different marks. -/
theorem strand_pair (hκ : ∀ A, κ (𝟙_ C ⊗ A) = (λ_ A).hom ▷ V ≫ κ A ≫ U ◁ (λ_ A).inv)
    {t u : Q.T.Simplex 2} {m : Bool} (h : ∀ o, c (Quot.mk _ ((t, o), if m then 2 else 0)) =
      c (Quot.mk _ ((u, o), 1))) {L R : C} (z : U ⊗ R ⟶ L) :
    𝟙 L ⊗≫ strand k c s y κ [(t, m), (u, !m)] (𝟙_ C) L R (𝟙_ C) ⊗≫ z =
      (if m then
        passFront k (passBack k (c (Quot.mk _ ((u, true), 2))) (y (c (Quot.mk _ ((u, true), 0)))
          (c (Quot.mk _ ((u, false), 0)))) (c (Quot.mk _ ((u, true), 1)))
          (c (Quot.mk _ ((u, false), 1))) fun o => s (u, o)) L R (fun o => s (t, o))
          (κ (c (Quot.mk _ ((t, true), 0))))
      else passBack k (c (Quot.mk _ ((t, true), 2))) (passFront k (y (c (Quot.mk _ ((u, true), 2)))
        (c (Quot.mk _ ((u, false), 2)))) (c (Quot.mk _ ((u, true), 1)))
        (c (Quot.mk _ ((u, false), 1))) (fun o => s (u, o)) (κ (c (Quot.mk _ ((u, true), 0))))) L R
          fun o => s (t, o)) ≫ z := by
  rw [← h true, ← h false]
  cases m
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Bool.not_false, strand_false,
      strand_true, strand_nil, hκ, passBack, passFront]
    monoidal
  · rw [if_pos rfl, if_pos rfl, Bool.not_true, strand_true, strand_false, strand_nil, hκ, passBack,
      passFront]
    generalize c (Quot.mk Q.Meets ((t, true), 0)) = A, c (Quot.mk Q.Meets ((t, true), 2)) = L',
      c (Quot.mk Q.Meets ((t, false), 2)) = R', c (Quot.mk Q.Meets ((u, true), 0)) = L'',
      c (Quot.mk Q.Meets ((u, false), 0)) = R'', c (Quot.mk Q.Meets ((u, true), 2)) = B
    generalize vec k L (A ⊗ L') _ = p, vec k L' (L'' ⊗ B) _ = p', covec k R (A ⊗ R') _ = q,
      covec k R' (R'' ⊗ B) _ = q', y L'' R'' = y, κ A = κ
    calc _ = p ⊗≫ A ◁ p' ⊗≫ A ◁ y ▷ B ⊗≫ (κ ▷ (R'' ⊗ B) ≫ (U ⊗ A) ◁ q') ⊗≫ U ◁ q ≫ z := by
          monoidal
      _ = p ⊗≫ A ◁ p' ⊗≫ A ◁ y ▷ B ⊗≫ ((A ⊗ V) ◁ q' ≫ κ ▷ R') ⊗≫ U ◁ q ≫ z := by
        rw [whisker_exchange]
      _ = _ := by monoidal

end PlexusPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {γ : Grading G C} {S : BraidedGCrossed k G γ.GCentre}

open scoped Classical in
/-- A crossing does not change if the face in front is tensored with the unit object. -/
theorem crossing_unit_tensor (hS : IsGCentreConstruction γ S) {g : G} {U V : γ.GCentre}
    (ψ : V ⟶ (S.action.F g⁻¹).obj U) (A : C) :
    (if h : γ.component g (𝟙_ C ⊗ A) then (𝟙_ C ⊗ A) ◁ ψ.f ≫ (hS.enhancedBraiding h U).inv else 0) =
      (λ_ A).hom ▷ V.1 ≫
        (if h : γ.component g A then A ◁ ψ.f ≫ (hS.enhancedBraiding h U).inv else 0) ≫
          U.1 ◁ (λ_ A).inv := by
  have := γ.isClosedUnderIsomorphisms g
  have h : γ.component g (𝟙_ C ⊗ A) ↔ γ.component g A := (γ.component g).prop_iff_of_iso (λ_ A)
  by_cases hA : γ.component g A
  · rw [dif_pos (h.2 hA), dif_pos hA]
    have hn : (hS.enhancedBraiding (h.2 hA) U).inv ≫ U.1 ◁ (λ_ A).hom =
        (λ_ A).hom ▷ ((S.action.F g⁻¹).obj U).1 ≫ (hS.enhancedBraiding hA U).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact hS.enhancedBraiding_naturality_right (h.2 hA) hA (λ_ A).hom U
    rw [← cancel_mono (U.1 ◁ (λ_ A).hom), Category.assoc, hn, ← Category.assoc, whisker_exchange]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  · rw [dif_neg fun h' => hA (h.1 h'), dif_neg hA, Limits.zero_comp, Limits.comp_zero]

variable [IsAdditiveSpherical k C] [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  {φ : FundamentalGroup.Concat X x ≃* G} {P : ColouredXGraph S φ}
  {Q : PlexusPresentation P.toXGraph} (hS : IsGCentreConstruction γ S) (hQ : ∀ l, Q.number l = 2)
  (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)

open PlexusPresentation

include hK in
/-- **The state sum of a plexus** with two triangles in every strip. -/
theorem isStateSum_stateSum (hγ : γ.IsGFusion k) (hF : IsPivotalFunctor (Grading.GCentre.forget γ))
    {n : G → ℕ} {I : ∀ a, Fin (n a) → C} (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))
    (hdim : FurtherTheorems.GraphHQFT.neutralDim k γ ≠ 0) :
    P.IsStateSum Q hS I (P.stateSum (toStateSumPresentation hQ) hS I) where
  isGFusion := hγ
  isPivotalFunctor := hF
  isRepresentativeSimples := hI
  neutralDim_ne_zero := hdim
  eq_sum := by
    have hd : PivotalCategoryB.categoryDim k (I 1) = FurtherTheorems.GraphHQFT.neutralDim k γ := by
      rw [FurtherTheorems.GraphHQFT.neutralDim_eq_sum_sphericalTrace (hI 1),
        PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
      simp only [StateSum.sphericalTrace_id]
    rw [← hd]
    refine congrArg (_ * ·) ?_
    refine finsum_eq_of_bijective (ofNumbers hQ I)
      (bijective_ofNumbers hQ I fun a => (hI a).injective) fun z => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · exact (finprod_comp_equiv (faceEquiv hQ).symm
        (f := fun r => StateSum.sphericalTrace k (I _ (z.colour r).2) (𝟙 _))).symm
    refine Eq.trans ?_ (scalar_eq ..).symm
    let F (s : {s : (toStateSumPresentation hQ).Side → ℕ //
        ∀ t ∉ range (toStateSumPresentation hQ).near ∪ range (toStateSumPresentation hQ).far,
          s (t, false) = s (t, true)}) :
        {s : Q.Side → ℕ // ∀ t ∉ Q.switches, s (t, false) = s (t, true)} :=
      ⟨s.1, fun t ht => s.2 t (range_union_range hQ ▸ ht)⟩
    have hF : Function.Bijective F :=
      ⟨fun s s' h => Subtype.ext (congrArg (fun s => s.1) h), fun s =>
        ⟨⟨s.1, fun t ht => s.2 t (range_union_range hQ ▸ ht)⟩, rfl⟩⟩
    refine finsum_eq_of_bijective F hF fun s => finsum_congr fun m => finsum_congr fun o => ?_
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun l _ => ?_)) rfl
    have h₁ : List.ofFn (Q.strip l) =
        [((entry hQ 0 l).1, (entry hQ 0 l).2), ((entry hQ 1 l).1, !(entry hQ 0 l).2)] := by
      rw [ofFn_strip hQ, ← (vertex_entry hQ l).2.2]
    have key := strand_pair (k := k) (ofNumbers hQ I z).1 s.1
      (fun L R => fromMiddle k (Grading.GCentre.forget γ) (P.colouring.colour
        (Q.track (.inl l.tip.1))) (m l.tip.1) L R l.tip.2)
      (fun A => ColouredXGraph.crossing (Q := toStateSumPresentation hQ) hS l A)
      (crossing_unit_tensor hS _) (fun o => congrArg (ofNumbers hQ I z).1 (mk_entry hQ hK l o))
      (L := (ofNumbers hQ I z).1 (Q.beside l true)) (R := (ofNumbers hQ I z).1 (Q.beside l false))
      (covec k _ _ (o l))
    unfold stripWeight
    rw [h₁]
    exact congrArg (StateSum.sphericalTrace k _) key.symm

namespace StateSumPresentation

theorem toStateSumPresentation_toPlexusPresentation {P : GGraph X x} (Q : StateSumPresentation P)
    (h : ∀ c, Q.back (.inr c) < Q.front (.inr c)) :
    PlexusPresentation.toStateSumPresentation (Q := Q.toPlexusPresentation h) (fun _ => rfl) =
      Q := by
  have h₀ : (fun e => (Q.exists_edge h e).choose.vertex 0) = Q.back :=
    funext fun e => (Q.exists_edge h e).choose_spec.1
  have h₁ : (fun e => (Q.exists_edge h e).choose.vertex 1) = Q.front :=
    funext fun e => (Q.exists_edge h e).choose_spec.2
  obtain ⟨⟩ := Q
  dsimp only at h₀ h₁
  unfold PlexusPresentation.toStateSumPresentation
  congr

/-- **The state sum** of a presentation in normal form. -/
theorem isStateSum_stateSum (Q : StateSumPresentation P.toXGraph)
    (h : ∀ c, Q.back (.inr c) < Q.front (.inr c))
    (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (hγ : γ.IsGFusion k)
    (hF : IsPivotalFunctor (Grading.GCentre.forget γ)) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))
    (hdim : FurtherTheorems.GraphHQFT.neutralDim k γ ≠ 0) :
    P.IsStateSum (Q.toPlexusPresentation h) hS I (P.stateSum Q hS I) := by
  have := GraphHQFT.isStateSum_stateSum (Q := Q.toPlexusPresentation h) hS (fun _ => rfl) hK hγ hF
    hI hdim
  rwa [Q.toStateSumPresentation_toPlexusPresentation h] at this

end StateSumPresentation

end FurtherTheory.GraphHQFT

end
