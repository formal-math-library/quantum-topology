/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.EdgeStates
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.StripEdges
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.UnitStrands
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Graphs coloured by the unit object

A graph whose strands all have the colour of the unit object is invisible for the state sum.

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.stateSum_unit`: the state sum of the plexus is the
  state sum of Turaev and Virelizier of the triangulation.
-/

open Set CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open StateSum (sphericalTrace)

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Switches

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- A strand passes the two switches in a strip. -/
def switchPair (rises : Bool) {W W' : C} (near far : Bool → Fin 3 → C)
    (y : ∀ i, far true i ⟶ W ⊗ far false i) (κ : ∀ A, A ⊗ W ⟶ W' ⊗ A) (s s' : Bool → ℕ) :
    near true 1 ⟶ W' ⊗ near false 1 :=
  if rises then
    passFront k (passBack k (far true 2) (y 0) (far true 1) (far false 1) s')
      (near true 1) (near false 1) s (κ (near true 0))
  else passBack k (near true 2) (passFront k (y 2) (far true 1) (far false 1) s' (κ (far true 0)))
    (near true 1) (near false 1) s

variable {k} {rises : Bool} {W : C} {near far : Bool → Fin 3 → C}
  {y : ∀ i, far true i ⟶ W ⊗ far false i} {κ : ∀ A, A ⊗ W ⟶ W ⊗ A} {s s' : Bool → ℕ}

theorem switchPair_eq_zero (h : (∀ f : near true 1 ⟶ W ⊗ near false 1, f = 0) ∨
    (∀ f : far true 1 ⟶ W ⊗ far false 1, f = 0) ∨
      ∀ f : far true (if rises then 0 else 2) ⟶ W ⊗ far false (if rises then 0 else 2), f = 0) :
    switchPair k rises near far y κ s s' = 0 := by
  obtain h | h | h := h
  · exact h _
  · cases rises
    · change passBack k _ (passFront k (y 2) _ _ s' _) _ _ s = 0
      rw [h (passFront k (y 2) _ _ s' _)]
      simp [passBack]
    · change passFront k (passBack k _ (y 0) _ _ s') _ _ s _ = 0
      rw [h (passBack k _ (y 0) _ _ s')]
      simp [passFront]
  · cases rises
    · change passBack k _ (passFront k (y 2) _ _ s' _) _ _ s = 0
      rw [show y 2 = 0 from h _]
      simp [passBack, passFront]
    · change passFront k (passBack k _ (y 0) _ _ s') _ _ s _ = 0
      rw [show y 0 = 0 from h _]
      simp [passBack, passFront]

/-- At a switch that a strand with the colour of the unit object passes, both states agree. -/
def switchWeight (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    [PivotalCategoryB C] [IsAdditiveSpherical k C] (X : Fin 3 → C) (s : Bool → ℕ) : k :=
  if s true = s false ∧ s true < Module.finrank k (X 1 ⟶ X 0 ⊗ X 2) then
    (sphericalTrace k (X 1) (𝟙 _))⁻¹ else 0

/-- A strand with the colour of the unit object passes the two switches in a strip. -/
theorem switchPair_pad (hC : IsNonDegenerate C) (t : W ≅ 𝟙_ C) {X X' : Fin 3 → C}
    (hX : IsSimpleObject k (X 1)) (hX' : IsSimpleObject k (X' 1))
    (h : X' 1 = X (if rises then 2 else 0)) {y : ∀ i, X' i ⟶ W ⊗ X' i} {a : k}
    (hy : y (if rises then 0 else 2) = a • (pad t _).hom) :
    switchPair k rises (fun _ => X) (fun _ => X') y
      (fun A => A ◁ t.hom ≫ (ρ_ A).hom ≫ (pad t A).hom) s s' =
        (a * switchWeight k X' s' * switchWeight k X s) • (pad t (X 1)).hom := by
  cases rises
  · change passBack k _ (passFront k (y 2) _ _ s' _) _ _ s = _
    rw [show y 2 = a • (pad t _).hom from hy, passFront_eq t hC hX', passBack_eq t hC hX]
    refine congrArg (fun b : k => (a * switchWeight k X' s' * b) • (pad t (X 1)).hom) ?_
    beta_reduce
    rw [show X' 1 = X 0 from h]
    rfl
  · change passFront k (passBack k _ (y 0) _ _ s') _ _ s _ = _
    rw [show y 0 = a • (pad t _).hom from hy, passBack_eq t hC hX', passFront_eq t hC hX]
    refine congrArg (fun b : k => (a * switchWeight k X' s' * b) • (pad t (X 1)).hom) ?_
    beta_reduce
    rw [show X' 1 = X 2 from h]
    rfl

/-- The weight of a coupon with strands with the colour of the unit object. -/
theorem couponWeight_unit {D : Type u'} [Category.{v''} D] [MonoidalCategory D]
    [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal] {m n : ℕ}
    (e : Fin m → Bool) (e' : Fin n → Bool) {X : C} {i : Fin (m + 1) → C} {j : Fin (n + 1) → C}
    (hi : i = fun _ => X) (hj : j = fun _ => X) {b : Bool → k}
    (hb : 0 < m ∨ 0 < n → ∀ σ, vec k X (F.obj (signed σ (𝟙_ D)) ⊗ X) 0 =
      b σ • (pad (mapUnit F (signedUnit σ)) X).hom) :
    couponWeight k F ((tensorUnit fun l => signedUnit (D := D) (e l != false)).hom ≫
        (tensorUnit fun l => signedUnit (D := D) (e' l != true)).inv) i j (fun _ => vec k _ _ 0)
        (fun l => asOutput F (𝟙_ D) (e' l) (vec k _ _ 0)) =
      (∏ l, b (e l != false)) * (∏ l, b (e' l != false)) * sphericalTrace k X (𝟙 X) := by
  subst hi hj
  refine Eq.trans ?_ (couponWeight_pad F (fun l => signedUnit (e l != false))
    (fun l => signedUnit (e' l != true)) X (fun l => b (e l != false)) fun l => b (e' l != false))
  congr 1
  · exact funext fun l => hb (.inl l.pos) _
  · refine funext fun l => ?_
    rw [← asOutput_pad, hb (.inr l.pos)]
    simp [asOutput]

end Switches

namespace StateSumPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : StateSumPresentation P}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {n : G → ℕ} {R : ∀ a, Fin (n a) → C}
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]
  {z : Q.FaceColouring φ n} {s : Q.Side → ℕ} {m : Fin P.graph.arcs → ℕ} {o : P.graph.Leg → ℕ}
  {l : P.graph.Leg} {U : P.graph.Leg → D} {V : Fin P.graph.arcs → D}
  {κ : ∀ (l : P.graph.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A}

theorem strip_eq_switchPair : strip (k := k) R z F U V κ s m o l =
    sphericalTrace k (z.obj R (Q.near l, true) 1)
      (switchPair k (Q.rises l) (fun o i => z.obj R (Q.near l, o) i)
        (fun o i => z.obj R (Q.far l, o) i)
        (fun _ => fromMiddle k F (V l.tip.1) (m l.tip.1) _ _ l.tip.2) (κ l)
        (fun o => s (Q.near l, o)) (fun o => s (Q.far l, o)) ≫
          covec k _ (_ ⊗ z.obj R (Q.near l, false) 1) (o l)) :=
  rfl

variable (hR' : ∀ p q : Σ a, Fin (n a), p ≠ q → ∀ f : R p.1 p.2 ⟶ R q.1 q.2, f = 0)

include hR' in
/-- The colours on both sides of a strip agree. -/
theorem colour_eq_of_strip_ne_zero (h : strip (k := k) R z F (fun _ => 𝟙_ D) (fun _ => 𝟙_ D)
      (fun l A => unitCrossing D F (l.tip.2 != false) A) s m o l ≠ 0) :
    z.colour (Quot.mk _ ((Q.near l, true), 1)) = z.colour (Quot.mk _ ((Q.near l, false), 1)) ∧
      z.colour (Quot.mk _ ((Q.far l, true), 1)) = z.colour (Quot.mk _ ((Q.far l, false), 1)) ∧
      z.colour (Quot.mk _ ((Q.far l, true), if Q.rises l then 0 else 2)) =
        z.colour (Quot.mk _ ((Q.far l, false), if Q.rises l then 0 else 2)) := by
  have key : ∀ {p q : Σ a, Fin (n a)}, p ≠ q →
      ∀ g : R p.1 p.2 ⟶ F.obj (signed (l.tip.2 != false) (𝟙_ D)) ⊗ R q.1 q.2, g = 0 := fun hpq =>
    eq_zero_of_pad (mapUnit F (signedUnit _)) (hR' _ _ hpq)
  by_contra! hne
  refine h (strip_eq_switchPair.trans ?_)
  rw [switchPair_eq_zero, Limits.zero_comp, map_zero]
  by_cases h₁ : z.colour (Quot.mk _ ((Q.near l, true), 1)) =
    z.colour (Quot.mk _ ((Q.near l, false), 1))
  · by_cases h₂ : z.colour (Quot.mk _ ((Q.far l, true), 1)) =
      z.colour (Quot.mk _ ((Q.far l, false), 1))
    exacts [.inr (.inr (key (hne h₁ h₂))), .inr (.inl (key h₂))]
  · exact .inl (key h₁)

section Value

variable (hC : IsNonDegenerate C) (hR : ∀ a i, IsSimpleObject k (R a i))
  {c : Q.T.Simplex 1 → Σ a, Fin (n a)} (hc : ∀ r, Q.IsLabel φ r (c (Q.edge r)).1)
  {a b : Q.T.Simplex 1 → Bool → k}
  (ha : ∀ e n b, fromMiddle k F (𝟙_ D) n (R _ (c e).2) (R _ (c e).2) b =
    if n = 0 then a e b • (pad (mapUnit F (signedUnit (b != false))) _).hom else 0)
  (hb : ∀ e σ n, covec k (R _ (c e).2) (F.obj (signed σ (𝟙_ D)) ⊗ R _ (c e).2) n =
    if n = 0 then (b e σ * sphericalTrace k (R _ (c e).2) (𝟙 _))⁻¹ •
      (pad (mapUnit F (signedUnit σ)) _).inv else 0)

include hC hR ha hb in
theorem strip_unit : strip (k := k) R ⟨fun r => c (Q.edge r), hc⟩ F (fun _ => 𝟙_ D) (fun _ => 𝟙_ D)
    (fun l A => unitCrossing D F (l.tip.2 != false) A) s m o l =
      (if m l.tip.1 = 0 then a ((Q.far l).face (if Q.rises l then 0 else 2)) l.tip.2 else 0) *
        switchWeight k (fun i => R _ (c ((Q.far l).face i)).2) (fun o => s (Q.far l, o)) *
        switchWeight k (fun i => R _ (c ((Q.near l).face i)).2) (fun o => s (Q.near l, o)) *
          if o l = 0 then (b ((Q.near l).face 1) (l.tip.2 != false))⁻¹ else 0 := by
  have h := switchPair_pad (rises := Q.rises l) (s := fun o => s (Q.near l, o))
    (s' := fun o => s (Q.far l, o)) hC (mapUnit F (signedUnit (D := D) (l.tip.2 != false)))
    (X := fun i => R _ (c ((Q.near l).face i)).2) (X' := fun i => R _ (c ((Q.far l).face i)).2)
    (hR _ _) (hR _ _) (congrArg (fun e => R _ (c e).2) (far_face_one l))
    (y := fun _ => fromMiddle k F (𝟙_ D) (m l.tip.1) _ _ l.tip.2)
    (a := if m l.tip.1 = 0 then a ((Q.far l).face (if Q.rises l then 0 else 2)) l.tip.2 else 0)
    (by rw [ha, ite_smul, zero_smul])
  refine strip_eq_switchPair.trans ?_
  refine (congrArg (fun f => sphericalTrace k _ (f ≫ covec k _ _ (o l))) h).trans ?_
  refine (congrArg (fun f => sphericalTrace k _ (_ ≫ f)) (hb _ _ _)).trans ?_
  by_cases ho : o l = 0
  · have hd := sphericalTrace_id_ne_zero (k := k) hC (hR _ (c ((Q.near l).face 1)).2)
    rw [if_pos ho, if_pos ho, Linear.smul_comp, Linear.comp_smul, Iso.hom_inv_id, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ hd]
  · rw [if_neg ho, if_neg ho, Limits.comp_zero, map_zero, mul_zero]

omit [IsAdditiveSpherical k C] [PivotalCategoryB C] [RightRigidCategory C] [MonoidalLinear k C]
  [MonoidalPreadditive C] [Linear k C] [Preadditive C] in
open Classical in
theorem around_eq (i : Fin P.graph.coupons) (top : Bool) :
    FaceColouring.around R ⟨fun r => c (Q.edge r), hc⟩ i top = fun _ =>
      if ∃ l : P.graph.Leg, l.1 = i then R _ (c (Q.pole (.inr i))).2 else 𝟙_ C := by
  have h : ∀ (l : P.graph.Leg) o, l.1 = i →
      FaceColouring.beside R ⟨fun r => c (Q.edge r), hc⟩ l o = R _ (c (Q.pole (.inr i))).2 := by
    rintro l o rfl
    exact congrArg (fun e => R _ (c e).2) (near_face_one l)
  refine funext fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · refine (Fin.cons_zero _ _).trans ?_
    by_cases h₁ : 0 < (P.graph.legs i false).length
    · rw [dif_pos h₁, if_pos ⟨⟨i, false, ⟨0, h₁⟩⟩, rfl⟩]
      exact h _ _ rfl
    · rw [dif_neg h₁]
      by_cases h₂ : 0 < (P.graph.legs i true).length
      · rw [dif_pos h₂, if_pos ⟨⟨i, true, ⟨0, h₂⟩⟩, rfl⟩]
        exact h _ _ rfl
      · rw [dif_neg h₂, if_neg]
        rintro ⟨⟨_, top', j'⟩, rfl⟩
        cases top'
        exacts [h₁ j'.pos, h₂ j'.pos]
  · refine (Fin.cons_succ _ _ _).trans ?_
    rw [if_pos ⟨⟨i, top, j⟩, rfl⟩]
    exact h _ _ rfl

end Value

variable (φ F) in
/-- **A graph coloured by the unit object** is invisible. -/
theorem stateSum_unit (hC : IsNonDegenerate C) (hR : ∀ a i, IsSimpleObject k (R a i))
    (hR' : ∀ p q : Σ a, Fin (n a), p ≠ q → ∀ f : R p.1 p.2 ⟶ R q.1 q.2, f = 0)
    {g : C(P.space.W, X)} (hg : ∀ m, Q.map.1.1 m = g m.1)
    {α : Q.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα : HQFT.HasEdgeHolonomy Q.T g φ α) (oT : Q.T.Orientation 3) (ho : oT.sign = Q.sign)
    (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) :
    Q.stateSum φ R F (fun _ => 𝟙_ D) (fun _ => 𝟙_ D)
        (fun l A => unitCrossing D F (l.tip.2 != false) A)
        (fun c => (tensorUnit fun i => signedUnit (((P.graph.legs c false).get i).2 != false)).hom ≫
          (tensorUnit fun i => signedUnit (((P.graph.legs c true).get i).2 != true)).inv) =
      HQFT.gradedStateSum k n R hR Q.T oT α := by
  have hsimple : ∀ (c : Q.T.Simplex 1 → Σ a, Fin (n a)),
      ∃ a b : Q.T.Simplex 1 → Bool → k,
        (∀ e, a e true * a e false = (sphericalTrace k (R _ (c e).2) (𝟙 _))⁻¹) ∧
        (∀ e n b, fromMiddle k F (𝟙_ D) n (R _ (c e).2) (R _ (c e).2) b =
          if n = 0 then a e b • (pad (mapUnit F (signedUnit (b != false))) _).hom else 0) ∧
        (∀ e σ, b e σ ≠ 0) ∧
        (∀ e σ n, vec k (R _ (c e).2) (F.obj (signed σ (𝟙_ D)) ⊗ R _ (c e).2) n =
          if n = 0 then b e σ • (pad (mapUnit F (signedUnit σ)) _).hom else 0) ∧
        ∀ e σ n, covec k (R _ (c e).2) (F.obj (signed σ (𝟙_ D)) ⊗ R _ (c e).2) n =
          if n = 0 then (b e σ * sphericalTrace k (R _ (c e).2) (𝟙 _))⁻¹ •
            (pad (mapUnit F (signedUnit σ)) _).inv else 0 := fun c => by
    choose a ha ha' using fun e => exists_fromMiddle F hC (hR _ (c e).2)
    choose b hb hb' hb'' using fun e σ =>
      exists_coefficient (mapUnit F (signedUnit (D := D) σ)) hC (hR _ (c e).2)
    exact ⟨a, b, ha, ha', hb, hb', hb''⟩
  refine stateSum_eq_of_graphWeight hR hg hα oT ho hK (fun z s m o hs hw => ?_) fun c hc s hs => ?_
  · have hstrip := fun l => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hw) l (Finset.mem_univ l)
    have hz : ∀ r r', Q.edge r = Q.edge r' → z.colour r = z.colour r' := fun r r' =>
      eq_of_strips hK fun l => colour_eq_of_strip_ne_zero hR' (hstrip l)
    refine ⟨hz, ?_⟩
    obtain ⟨c, hc, rfl⟩ : ∃ (c : Q.T.Simplex 1 → Σ a, Fin (n a))
        (hc : ∀ r, Q.IsLabel φ r (c (Q.edge r)).1), z = ⟨fun r => c (Q.edge r), hc⟩ := by
      choose r hr using fun e : Q.T.Simplex 1 => exists_edge_eq (hK.2.2.1 e.1 e.2.1 e.2.2)
      have h : ∀ r', z.colour r' = z.colour (r (Q.edge r')) := fun r' => hz _ _ (hr _).symm
      refine ⟨fun e => z.colour (r e), fun r' =>
        (congrArg (fun p => Q.IsLabel φ r' p.1) (h r')).mp (z.isLabel r'), ?_⟩
      obtain ⟨z, -⟩ := z
      congr
      exact funext h
    obtain ⟨a, b, -, ha, -, -, hb⟩ := hsimple c
    have h : ∀ l, s (Q.near l, false) = s (Q.near l, true) ∧
        s (Q.far l, false) = s (Q.far l, true) ∧ m l.tip.1 = 0 ∧ o l = 0 := fun l => by
      have h := hstrip l
      rw [strip_unit hC hR hc ha hb, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at h
      obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
      exact ⟨(of_not_not fun hn => h₃ (if_neg hn)).1.symm,
        (of_not_not fun hn => h₂ (if_neg hn)).1.symm, of_not_not fun hn => h₁ (if_neg hn),
        of_not_not fun hn => h₄ (if_neg hn)⟩
    refine ⟨fun t => ?_, funext fun r => ?_, funext fun l => (h l).2.2.2⟩
    · by_cases ht : t ∈ range Q.near ∪ range Q.far
      · obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := ht
        exacts [(h l).1, (h l).2.1]
      · exact hs t ht
    · obtain ⟨l, hl⟩ := Q.exists_tip_eq r true
      have := (h l).2.2.1
      rwa [hl] at this
  · obtain ⟨a, b, hab, ha, hb₀, hb, hb'⟩ := hsimple c
    let d (e : Q.T.Simplex 1) : k := sphericalTrace k (R _ (c e).2) (𝟙 _)
    have hd : ∀ e, d e ≠ 0 := fun e => sphericalTrace_id_ne_zero hC (hR _ _)
    have hstrip : ∀ l : P.graph.Leg, strip (k := k) R ⟨fun r => c (Q.edge r), hc⟩ F (fun _ => 𝟙_ D)
        (fun _ => 𝟙_ D) (fun l A => unitCrossing D F (l.tip.2 != false) A) (fun a => s a.1) 0 0 l =
          a (Q.pole (.inl l.tip.1)) l.tip.2 * (d ((Q.far l).face 1))⁻¹ *
            (d (Q.pole (.inr l.1)))⁻¹ * (b (Q.pole (.inr l.1)) (l.tip.2 != false))⁻¹ := fun l => by
      rw [strip_unit hC hR hc ha hb', ← near_face_one, ← far_face_middle]
      exact congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (if_pos rfl) (if_pos ⟨rfl, hs _⟩))
        (if_pos ⟨rfl, hs _⟩)) (if_pos rfl)
    have hcoupon : ∀ i, couponWeight k F
        ((tensorUnit fun j => signedUnit (((P.graph.legs i false).get j).2 != false)).hom ≫
          (tensorUnit fun j => signedUnit (((P.graph.legs i true).get j).2 != true)).inv)
        (FaceColouring.around R ⟨fun r => c (Q.edge r), hc⟩ i false)
        (FaceColouring.around R ⟨fun r => c (Q.edge r), hc⟩ i true) (fun _ => vec k _ _ 0)
        (fun j => asOutput F (𝟙_ D) ((P.graph.legs i true).get j).2 (vec k _ _ 0)) =
      (∏ top, ∏ j, b (Q.pole (.inr i)) (((P.graph.legs i top).get j).2 != false)) *
        if ∃ l : P.graph.Leg, l.1 = i then d (Q.pole (.inr i)) else 1 := fun i => by
      have h := around_eq (R := R) hc i
      rw [Fintype.prod_bool, mul_comm (∏ _, _) (∏ _, _)]
      split_ifs with hi
      · refine couponWeight_unit _ _ ((h false).trans (funext fun _ => if_pos hi))
          ((h true).trans (funext fun _ => if_pos hi)) fun _ σ => ?_
        rw [hb, if_pos rfl]
      · refine (couponWeight_unit _ _ ((h false).trans (funext fun _ => if_neg hi))
          ((h true).trans (funext fun _ => if_neg hi)) (b := b (Q.pole (.inr i)))
          fun h' => ?_).trans (congrArg _ ?_)
        · exact absurd (h'.elim (fun h => ⟨⟨i, false, ⟨0, h⟩⟩, rfl⟩)
            fun h => ⟨⟨i, true, ⟨0, h⟩⟩, rfl⟩) hi
        · have := StateSum.sphericalTrace_smul_id k (𝟙 (𝟙_ C))
          rw [PivotalCategoryB.leftTrace_unit, PivotalCategoryB.dim_unit, Category.id_comp] at this
          exact (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).1
            (this.trans (one_smul _ _).symm)
    have htip : ∏ l : P.graph.Leg, a (Q.pole (.inl l.tip.1)) l.tip.2 =
        ∏ r, (d (Q.pole (.inl r)))⁻¹ := by
      refine (Fintype.prod_bijective (fun l : P.graph.Leg => l.tip)
        ⟨fun _ _ => RibbonGraph.eq_of_tip_eq, fun p => Q.exists_tip_eq p.1 p.2⟩ _
        (fun p => a (Q.pole (.inl p.1)) p.2) fun _ => rfl).trans ?_
      rw [Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun r _ => (Fintype.prod_bool _).trans (hab _)
    have hleg : ∏ i : Fin P.graph.coupons, ∏ top, ∏ j : Fin (P.graph.legs i top).length,
        b (Q.pole (.inr i)) (((P.graph.legs i top).get j).2 != false) =
          ∏ l : P.graph.Leg, b (Q.pole (.inr l.1)) (l.tip.2 != false) := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun i _ => (Fintype.prod_sigma
        fun y : (Σ top, Fin (P.graph.legs i top).length) =>
          b (Q.pole (.inr i)) (((P.graph.legs i y.1).get y.2).2 != false)).symm
    have h := prod_edge hK d
    refine (congrArg (_ * ·) (congrArg₂ _ (Finset.prod_congr rfl fun l _ => hstrip l)
      (Finset.prod_congr rfl fun i _ => hcoupon i))).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, htip, hleg, ← Finset.prod_filter, Finset.prod_inv_distrib,
      Finset.prod_inv_distrib, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    have key : ∀ {A E f p r b c : k}, f ≠ 0 → p ≠ 0 → r ≠ 0 → b ≠ 0 → A * c = E * f * p * r →
        A * (r⁻¹ * f⁻¹ * p⁻¹ * b⁻¹ * (b * c)) = E := fun hf hp hr hb h => by
      field_simp
      linear_combination h
    exact key (Finset.prod_ne_zero_iff.2 fun _ _ => hd _)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hd _) (Finset.prod_ne_zero_iff.2 fun _ _ => hd _)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hb₀ _ _) h

end StateSumPresentation

end FurtherTheory.GraphHQFT
