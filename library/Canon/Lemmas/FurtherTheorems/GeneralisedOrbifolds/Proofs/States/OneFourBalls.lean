/-
Balls with strands of the pattern `{1, 4}`.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.OneFourOpposite
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Exponents
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.VertexOneFour

/-!
# Balls with strands of the pattern `{1, 4}`

The coupons of one side of the pattern `{1, 4}` have a composite, and the other side has coupons
with this composite, because the objects of `C_A` have duals.  With the strands both sides are equal
too, up to the weights `ψ` of the regions, which are moved to the ends of the lines.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_three`, `exists_two`, `exists_two_opposite`: the coupons
  of a side with a given composite.
* `FurtherTheorems.GeneralisedOrbifolds.isStrandValue_oneFour`, `isStrandValue_oneFour_opposite`: the
  colours of the pattern, from the identity of the coupons in `C_A`.
* `FurtherTheorems.GeneralisedOrbifolds.hasStrandBall_oneFour`: the pattern has balls with strands.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold
open DefectTQFT.MoveBall (triangleColours)

section Coupons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a b e f g q s t v z : C}
  {a' b' e' f' g' q' s' t' v' z' : C}

/-- Maps of the lines pass three coupons. -/
theorem three_map {pa : a ⟶ a'} {pf : f ⟶ f'} {pq : q ⟶ q'} {pg : g ⟶ g'} {ps : s ⟶ s'}
    {pt : t ⟶ t'} {pe : e ⟶ e'} {pz : z ⟶ z'} {pv : v ⟶ v'} {t₁ : a ⊗ f ⟶ g ⊗ s}
    {t₂ : s ⊗ q ⟶ t ⊗ v} {t₃ : g ⊗ t ⟶ e ⊗ z} {t₁' : a' ⊗ f' ⟶ g' ⊗ s'} {t₂' : s' ⊗ q' ⟶ t' ⊗ v'}
    {t₃' : g' ⊗ t' ⟶ e' ⊗ z'} (h₁ : (pa ⊗ₘ pf) ≫ t₁' = t₁ ≫ (pg ⊗ₘ ps))
    (h₂ : (ps ⊗ₘ pq) ≫ t₂' = t₂ ≫ (pt ⊗ₘ pv)) (h₃ : (pg ⊗ₘ pt) ≫ t₃' = t₃ ≫ (pe ⊗ₘ pz)) :
    (pa ⊗ₘ (pf ⊗ₘ pq)) ≫ (α_ a' f' q').inv ≫ t₁' ▷ q' ≫ (α_ _ _ _).hom ≫ g' ◁ t₂' ≫
        (α_ _ _ _).inv ≫ t₃' ▷ v' ≫ (α_ _ _ _).hom =
      ((α_ a f q).inv ≫ t₁ ▷ q ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫ t₃ ▷ v ≫
        (α_ _ _ _).hom) ≫ (pe ⊗ₘ (pz ⊗ₘ pv)) := by
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, h₁,
    ← whiskerRight_comp_tensorHom_assoc, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc, h₂, ← whiskerLeft_comp_tensorHom_assoc,
    associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, h₃,
    ← whiskerRight_comp_tensorHom_assoc, associator_naturality]

/-- Maps of the lines pass a coupon of the last two lines and one of the first two. -/
theorem two_map {pa : a ⟶ a'} {pf : f ⟶ f'} {pq : q ⟶ q'} {pb : b ⟶ b'} {pe : e ⟶ e'}
    {pz : z ⟶ z'} {pv : v ⟶ v'} {u₁ : f ⊗ q ⟶ b ⊗ z} {u₂ : a ⊗ b ⟶ e ⊗ v} {u₁' : f' ⊗ q' ⟶ b' ⊗ z'}
    {u₂' : a' ⊗ b' ⟶ e' ⊗ v'} (h₁ : (pf ⊗ₘ pq) ≫ u₁' = u₁ ≫ (pb ⊗ₘ pz))
    (h₂ : (pa ⊗ₘ pb) ≫ u₂' = u₂ ≫ (pe ⊗ₘ pv)) :
    (pa ⊗ₘ (pf ⊗ₘ pq)) ≫ a' ◁ u₁' ≫ (α_ _ _ _).inv ≫ u₂' ▷ z' ≫ (α_ _ _ _).hom =
      (a ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ z ≫ (α_ _ _ _).hom) ≫ (pe ⊗ₘ (pv ⊗ₘ pz)) := by
  simp only [Category.assoc]
  rw [tensorHom_comp_whiskerLeft_assoc, h₁, ← whiskerLeft_comp_tensorHom_assoc,
    associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, h₂,
    ← whiskerRight_comp_tensorHom_assoc, associator_naturality]

/-- Maps of the lines pass a coupon of the first two lines and one of the last two. -/
theorem two_map_opposite {pa : a ⟶ a'} {pf : f ⟶ f'} {pq : q ⟶ q'} {pb : b ⟶ b'} {pe : e ⟶ e'}
    {pz : z ⟶ z'} {pv : v ⟶ v'} {u₁ : e ⊗ v ⟶ a ⊗ b} {u₂ : b ⊗ z ⟶ f ⊗ q} {u₁' : e' ⊗ v' ⟶ a' ⊗ b'}
    {u₂' : b' ⊗ z' ⟶ f' ⊗ q'} (h₁ : (pe ⊗ₘ pv) ≫ u₁' = u₁ ≫ (pa ⊗ₘ pb))
    (h₂ : (pb ⊗ₘ pz) ≫ u₂' = u₂ ≫ (pf ⊗ₘ pq)) :
    (pe ⊗ₘ (pv ⊗ₘ pz)) ≫ (α_ _ _ _).inv ≫ u₁' ▷ z' ≫ (α_ _ _ _).hom ≫ a' ◁ u₂' =
      ((α_ _ _ _).inv ≫ u₁ ▷ z ≫ (α_ _ _ _).hom ≫ a ◁ u₂) ≫ (pa ⊗ₘ (pf ⊗ₘ pq)) := by
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, h₁,
    ← whiskerRight_comp_tensorHom_assoc, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft, h₂, ← whiskerLeft_comp_tensorHom]

/-- **The identity of the pattern `{1, 4}`** is kept by isomorphisms of the lines. -/
theorem oneFour_map [BraidedCategory C] {pa : a ⟶ a'} {pf : f ⟶ f'} {pq : q ⟶ q'} {pb : b ⟶ b'}
    {pg : g ⟶ g'} {ps : s ⟶ s'} {pt : t ⟶ t'} {pe : e ⟶ e'} {pz : z ⟶ z'} {pv : v ⟶ v'} [IsIso pa]
    [IsIso pf] [IsIso pq] {u₁ : f ⊗ q ⟶ b ⊗ z} {u₂ : a ⊗ b ⟶ e ⊗ v} {t₁ : a ⊗ f ⟶ g ⊗ s}
    {t₂ : s ⊗ q ⟶ t ⊗ v} {t₃ : g ⊗ t ⟶ e ⊗ z} {u₁' : f' ⊗ q' ⟶ b' ⊗ z'} {u₂' : a' ⊗ b' ⟶ e' ⊗ v'}
    {t₁' : a' ⊗ f' ⟶ g' ⊗ s'} {t₂' : s' ⊗ q' ⟶ t' ⊗ v'} {t₃' : g' ⊗ t' ⟶ e' ⊗ z'}
    (h₁ : (pa ⊗ₘ pf) ≫ t₁' = t₁ ≫ (pg ⊗ₘ ps)) (h₂ : (ps ⊗ₘ pq) ≫ t₂' = t₂ ≫ (pt ⊗ₘ pv))
    (h₃ : (pg ⊗ₘ pt) ≫ t₃' = t₃ ≫ (pe ⊗ₘ pz)) (k₁ : (pf ⊗ₘ pq) ≫ u₁' = u₁ ≫ (pb ⊗ₘ pz))
    (k₂ : (pa ⊗ₘ pb) ≫ u₂' = u₂ ≫ (pe ⊗ₘ pv))
    (hrel : (α_ a f q).inv ≫ t₁ ▷ q ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫
        t₃ ▷ v ≫ (α_ _ _ _).hom =
      a ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ z ≫ (α_ _ _ _).hom ≫ e ◁ (β_ z v).inv) :
    (α_ a' f' q').inv ≫ t₁' ▷ q' ≫ (α_ _ _ _).hom ≫ g' ◁ t₂' ≫ (α_ _ _ _).inv ≫
        t₃' ▷ v' ≫ (α_ _ _ _).hom =
      a' ◁ u₁' ≫ (α_ _ _ _).inv ≫ u₂' ▷ z' ≫ (α_ _ _ _).hom ≫ e' ◁ (β_ z' v').inv := by
  have h := two_map k₁ k₂
  simp only [← cancel_epi (pa ⊗ₘ (pf ⊗ₘ pq)), three_map h₁ h₂ h₃, hrel, Category.assoc,
    reassoc_of% h, tensorHom_comp_whiskerLeft, ← whiskerLeft_comp_tensorHom,
    braiding_inv_naturality]

/-- **The identity of the pattern `{1, 4}`** in the opposite sign is kept by isomorphisms of the
lines. -/
theorem oneFour_map_opposite [BraidedCategory C] {pa : a ⟶ a'} {pf : f ⟶ f'} {pq : q ⟶ q'}
    {pb : b ⟶ b'} {pg : g ⟶ g'} {ps : s ⟶ s'} {pt : t ⟶ t'} {pe : e ⟶ e'} {pz : z ⟶ z'}
    {pv : v ⟶ v'} [IsIso pe] [IsIso pz] [IsIso pv] {u₁ : e ⊗ v ⟶ a ⊗ b} {u₂ : b ⊗ z ⟶ f ⊗ q}
    {t₁ : e ⊗ z ⟶ g ⊗ t} {t₂ : t ⊗ v ⟶ s ⊗ q} {t₃ : g ⊗ s ⟶ a ⊗ f} {u₁' : e' ⊗ v' ⟶ a' ⊗ b'}
    {u₂' : b' ⊗ z' ⟶ f' ⊗ q'} {t₁' : e' ⊗ z' ⟶ g' ⊗ t'} {t₂' : t' ⊗ v' ⟶ s' ⊗ q'}
    {t₃' : g' ⊗ s' ⟶ a' ⊗ f'}
    (h₁ : (pe ⊗ₘ pz) ≫ t₁' = t₁ ≫ (pg ⊗ₘ pt)) (h₂ : (pt ⊗ₘ pv) ≫ t₂' = t₂ ≫ (ps ⊗ₘ pq))
    (h₃ : (pg ⊗ₘ ps) ≫ t₃' = t₃ ≫ (pa ⊗ₘ pf)) (k₁ : (pe ⊗ₘ pv) ≫ u₁' = u₁ ≫ (pa ⊗ₘ pb))
    (k₂ : (pb ⊗ₘ pz) ≫ u₂' = u₂ ≫ (pf ⊗ₘ pq))
    (hrel : (α_ e z v).inv ≫ t₁ ▷ v ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫
        t₃ ▷ q ≫ (α_ _ _ _).hom =
      e ◁ (β_ z v).hom ≫ (α_ _ _ _).inv ≫ u₁ ▷ z ≫ (α_ _ _ _).hom ≫ a ◁ u₂) :
    (α_ e' z' v').inv ≫ t₁' ▷ v' ≫ (α_ _ _ _).hom ≫ g' ◁ t₂' ≫ (α_ _ _ _).inv ≫
        t₃' ▷ q' ≫ (α_ _ _ _).hom =
      e' ◁ (β_ z' v').hom ≫ (α_ _ _ _).inv ≫ u₁' ▷ z' ≫ (α_ _ _ _).hom ≫ a' ◁ u₂' := by
  have h := two_map_opposite k₁ k₂
  simp only [← cancel_epi (pe ⊗ₘ (pz ⊗ₘ pv)), three_map h₁ h₂ h₃, hrel, Category.assoc,
    tensorHom_comp_whiskerLeft_assoc, braiding_naturality, ← whiskerLeft_comp_tensorHom_assoc, h]

/-- **Three coupons with a given composite.** -/
theorem exists_three (F : a ⊗ (f ⊗ q) ⟶ e ⊗ (z ⊗ v)) :
    ∃ (g s t : C) (t₁ : a ⊗ f ⟶ g ⊗ s) (t₂ : s ⊗ q ⟶ t ⊗ v) (t₃ : g ⊗ t ⟶ e ⊗ z),
      (α_ a f q).inv ≫ t₁ ▷ q ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫ t₃ ▷ v ≫
        (α_ _ _ _).hom = F := by
  refine ⟨𝟙_ C, a ⊗ f, e ⊗ z, (λ_ _).inv, (α_ a f q).hom ≫ F ≫ (α_ e z v).inv, (λ_ _).hom, ?_⟩
  calc
    _ = 𝟙 _ ⊗≫ F ⊗≫ 𝟙 _ := by monoidal
    _ = F := by monoidal

/-- **A coupon of the last two lines and one of the first two with a given composite.** -/
theorem exists_two (a' : C) [ExactPairing a' a] (F : a ⊗ (f ⊗ q) ⟶ e ⊗ (v ⊗ z)) :
    ∃ (b : C) (u₁ : f ⊗ q ⟶ b ⊗ z) (u₂ : a ⊗ b ⟶ e ⊗ v),
      a ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ z ≫ (α_ _ _ _).hom = F := by
  refine ⟨a' ⊗ (e ⊗ v), (λ_ _).inv ≫ η_ a' a ▷ (f ⊗ q) ≫ (α_ _ _ _).hom ≫
    a' ◁ (F ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv,
    (α_ _ _ _).inv ≫ ε_ a' a ▷ (e ⊗ v) ≫ (λ_ _).hom, ?_⟩
  calc
    _ = 𝟙 _ ⊗≫ a ◁ η_ a' a ▷ (f ⊗ q) ⊗≫ ((a ⊗ a') ◁ F ≫ ε_ a' a ▷ (e ⊗ (v ⊗ z))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (a ◁ η_ a' a ⊗≫ ε_ a' a ▷ a) ▷ (f ⊗ q) ⊗≫ F := by rw [whisker_exchange]; monoidal
    _ = F := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- **A coupon of the first two lines and one of the last two with a given composite.** -/
theorem exists_two_opposite (a' : C) [ExactPairing a a'] (F : e ⊗ (v ⊗ z) ⟶ a ⊗ (f ⊗ q)) :
    ∃ (b : C) (u₁ : e ⊗ v ⟶ a ⊗ b) (u₂ : b ⊗ z ⟶ f ⊗ q),
      (α_ _ _ _).inv ≫ u₁ ▷ z ≫ (α_ _ _ _).hom ≫ a ◁ u₂ = F := by
  refine ⟨a' ⊗ (e ⊗ v), (λ_ _).inv ≫ η_ a a' ▷ (e ⊗ v) ≫ (α_ _ _ _).hom, (α_ _ _ _).hom ≫
    a' ◁ ((α_ _ _ _).hom ≫ F) ≫ (α_ _ _ _).inv ≫ ε_ a a' ▷ (f ⊗ q) ≫ (λ_ _).hom, ?_⟩
  calc
    _ = 𝟙 _ ⊗≫ (η_ a a' ▷ (e ⊗ (v ⊗ z)) ≫ (a ⊗ a') ◁ F) ⊗≫ a ◁ ε_ a a' ▷ (f ⊗ q) ⊗≫ 𝟙 _ := by
      monoidal
    _ = F ⊗≫ (η_ a a' ▷ a ⊗≫ a ◁ ε_ a a') ▷ (f ⊗ q) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = F := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Coupons

section Sides

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {σ : Bool} {P R : Finset (Fin 5)}
  {X : Fin 5 → Fin 4 → C} {g : Fin 5 → Arrow C}

/-- A coupon of a side is a map between the colours of its tetrahedron. -/
theorem IsSide.exists_eq (h : IsSide σ P R X g) {l : Fin 5} (hl : l ∈ R) {Y : Fin 4 → C}
    (hY : X l = Y) :
    ∃ f : Y (cellPort (cellPositive σ P l) false 0) ⊗ Y (cellPort (cellPositive σ P l) false 1) ⟶
      Y (cellPort (cellPositive σ P l) true 0) ⊗ Y (cellPort (cellPositive σ P l) true 1),
      g l = Arrow.mk f := by
  subst hY
  have h := h.ends l hl
  generalize g l = a at h ⊢
  rcases a with ⟨L, R, f⟩
  obtain ⟨rfl, rfl⟩ : L = _ ∧ R = _ := h
  exact ⟨f, rfl⟩

/-- The colours of the side of two tetrahedra. -/
theorem IsSide.exists_two (h : IsSide σ {1, 4} {1, 4} X g) :
    ∃ a b e f q v z, X 1 = ![v, a, e, b] ∧ X 4 = ![q, b, f, z] := by
  refine ⟨X 1 1, X 1 3, X 1 2, X 4 2, X 4 0, X 1 0, X 4 3, ?_, ?_⟩ <;> funext j <;> fin_cases j
  exacts [rfl, rfl, rfl, rfl, rfl, h.matching 4 (by decide) 1 (by decide) (by decide), rfl, rfl]

/-- The colours of the side of three tetrahedra. -/
theorem IsSide.exists_three (h : IsSide σ {1, 4} {1, 4}ᶜ X g) :
    ∃ a e f g q s t v z, X 0 = ![v, s, t, q] ∧ X 2 = ![s, a, g, f] ∧ X 3 = ![t, e, g, z] := by
  refine ⟨X 2 1, X 3 1, X 2 3, X 2 2, X 0 3, X 0 1, X 0 2, X 0 0, X 3 3, ?_, ?_, ?_⟩ <;>
    funext j <;> fin_cases j
  exacts [rfl, rfl, rfl, rfl, h.matching 2 (by decide) 0 (by decide) (by decide), rfl, rfl, rfl,
    h.matching 3 (by decide) 0 (by decide) (by decide), rfl,
    h.matching 3 (by decide) 2 (by decide) (by decide), rfl]

end Sides

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory

/-- The exponents of a vertex: one `ψ` on each of the edges `02` and `13`. -/
def vertexExponent (x y : Fin 4) : ℕ := if (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) then 1 else 0

/-- A vertex with strands is the label of a point with powers. -/
theorem strandPoint_vertexExponent {X Y X' Y' : D.CrossingObject} (f : X ⊗ Y ⟶ X' ⊗ Y') (p : Bool) :
    strandPoint f p (fun x y => vertexExponent x y) = strandVertex (if p then 0 else 1) f := by
  have h := strandLegs_strandPoint f p
    (Pi.single 1 (Pi.single 1 1) + Pi.single 2 (Pi.single 2 1)) 0
  rw [strandPoint_zero, zero_add] at h
  refine (strandPoint_congr f p fun x y hxy => ?_).trans (h.symm.trans ?_)
  · obtain ⟨h01, h02, h03, h12, h13, h23⟩ := legTotal_apply
      (Pi.single 1 (Pi.single 1 1) + Pi.single 2 (Pi.single 2 1))
    fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | skip
    · exact h01.symm
    · exact h02.symm
    · exact h03.symm
    · exact h12.symm
    · exact h13.symm
    · exact h23.symm
  · have one : ∀ Z : C, Iso.hom (1 : Aut Z) = 𝟙 Z := fun _ => rfl
    have key (i : Fin 2) : (X.X ◁ (D.sheetWeight i).hom) ▷ (Y.X ⊗ D.T) ≫ strandLabel i f ≫
        (X'.X ◁ (D.sheetWeight i.rev).hom) ▷ (Y'.X ⊗ D.T) = strandVertex i f := by
      rw [strandLabel, dressed_tau, strandVertex]
      simp only [Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight_assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, Iso.inv_hom_id]
      simp
    cases p
    · simpa [strandLegs, cellPort, strandRegion, bareLabel, one] using key 1
    · simpa [strandLegs, cellPort, strandRegion, bareLabel, one] using key 0

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [IsIdempotentComplete C] in
/-- Matching colours are ten colours of triangles. -/
theorem IsMatching.exists_eq {X : Fin 5 → Fin 4 → C} (h : IsMatching X) :
    ∃ a b e f g q s t v z, X = triangleColours a b e f g q s t v z := by
  refine ⟨X 1 1, X 1 3, X 1 2, X 2 3, X 2 2, X 0 3, X 0 1, X 0 2, X 0 0, X 3 3, ?_⟩
  funext l j
  fin_cases l <;> fin_cases j
  exacts [rfl, rfl, rfl, rfl, h 1 0 (by decide), rfl, rfl, rfl, h 2 0 (by decide),
    h 2 1 (by decide), rfl, rfl, h 3 0 (by decide), h 3 1 (by decide), h 3 2 (by decide), rfl,
    h 4 0 (by decide), h 4 1 (by decide), h 4 2 (by decide), h 4 3 (by decide)]

section Balls

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive

variable (hθ : TensorCat.IsRibbon θ) (hθ' : TensorCat.IsRibbon (orbifoldTwist D))
  {a b e f g q s t v z : D.CrossingObject}

/-- The exponents of the vertices are balanced for the pattern `{1, 4}`. -/
theorem isBalanced_vertexExponent : IsBalanced {1, 4} fun _ => vertexExponent := by
  unfold IsBalanced
  decide

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- The lines with the strands of ten colours. -/
theorem strandLine_triangleColours (a b e f g q s t v z : D.CrossingObject) :
    (fun l j => (strandLine D).obj (triangleColours a b e f g q s t v z l j)) =
      triangleColours (a.X ⊗ D.T) (b.X ⊗ D.T) (e.X ⊗ D.T) (f.X ⊗ D.T) (g.X ⊗ D.T) (q.X ⊗ D.T)
        (s.X ⊗ D.T) (t.X ⊗ D.T) (v.X ⊗ D.T) (z.X ⊗ D.T) := by
  funext l j
  fin_cases l <;> fin_cases j <;> rfl

/-- **The colours of `{1, 4}`** with strands, from the identity of the coupons in `C_A`. -/
theorem isStrandValue_oneFour {u₁ : f ⊗ q ⟶ b ⊗ z} {u₂ : a ⊗ b ⟶ e ⊗ v} {t₁ : a ⊗ f ⟶ g ⊗ s}
    {t₂ : s ⊗ q ⟶ t ⊗ v} {t₃ : g ⊗ t ⟶ e ⊗ z}
    (hrel : (α_ a f q).inv ≫ t₁ ▷ q ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫
        t₃ ▷ v ≫ (α_ _ _ _).hom =
      a ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ z ≫ (α_ _ _ _).hom ≫ e ◁ (β_ z v).inv) :
    IsStrandValue hθ hθ' {1, 4} oneFourBall (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₂, Arrow.mk u₂, Arrow.mk t₁, Arrow.mk t₃, Arrow.mk u₁] := by
  refine ⟨isMatching_triangleColours _ _ _ _ _ _ _ _ _ _,
    hasValue_oneFour hθ' (by rw [one_smul]; exact hrel), fun m₀ => ?_⟩
  obtain ⟨m, hm, hbal⟩ := exists_isBalanced (P := {1, 4}) (by decide) m₀
  obtain ⟨w, hw, hw'⟩ := exists_weights false isBalanced_vertexExponent hbal
  obtain ⟨A, B, E, F, G, Q, S, T, V, Z, rfl⟩ := hw.exists_eq
  refine ⟨m, ![Arrow.mk (strandPoint t₂ false fun x y => m 0 x y),
    Arrow.mk (strandPoint u₂ false fun x y => m 1 x y),
    Arrow.mk (strandPoint t₁ false fun x y => m 2 x y),
    Arrow.mk (strandPoint t₃ true fun x y => m 3 x y),
    Arrow.mk (strandPoint u₁ true fun x y => m 4 x y)], hm, hbal, fun l => ?_, ?_⟩
  · fin_cases l
    exacts [⟨t₂, rfl, rfl⟩, ⟨u₂, rfl, rfl⟩, ⟨t₁, rfl, rfl⟩, ⟨t₃, rfl, rfl⟩, ⟨u₁, rfl, rfl⟩]
  · rw [strandLine_triangleColours]
    refine hasValue_oneFour hθ ?_
    have h₁ := strandWeight_comp_strandPoint (p := false) (hw' 2) t₁
    have h₂ := strandWeight_comp_strandPoint (p := false) (hw' 0) t₂
    have h₃ := strandWeight_comp_strandPoint (p := true) (hw' 3) t₃
    have k₁ := strandWeight_comp_strandPoint (p := true) (hw' 4) u₁
    have k₂ := strandWeight_comp_strandPoint (p := false) (hw' 1) u₂
    rw [strandPoint_vertexExponent] at h₁ h₂ h₃ k₁ k₂
    have h := strandVertex_oneFour (δ := (1 : k)) (by rw [one_smul]; exact hrel)
    rw [one_smul] at h ⊢
    have hiso (Z : D.CrossingObject) (x : Fin 3 → ℤ) : IsIso (strandWeight Z x).hom :=
      Iso.isIso_hom _
    exact oneFour_map (pa := (strandWeight a A).hom) (pf := (strandWeight f F).hom)
      (pq := (strandWeight q Q).hom) (pb := (strandWeight b B).hom) (pg := (strandWeight g G).hom)
      (ps := (strandWeight s S).hom) (pt := (strandWeight t T).hom) (pe := (strandWeight e E).hom)
      (pz := (strandWeight z Z).hom) (pv := (strandWeight v V).hom) h₁ h₂ h₃ k₁ k₂ h

/-- **The colours of `{1, 4}` in the opposite sign** with strands, from the identity of the coupons
in `C_A`. -/
theorem isStrandValue_oneFour_opposite {u₁ : e ⊗ v ⟶ a ⊗ b} {u₂ : b ⊗ z ⟶ f ⊗ q}
    {t₁ : e ⊗ z ⟶ g ⊗ t} {t₂ : t ⊗ v ⟶ s ⊗ q} {t₃ : g ⊗ s ⟶ a ⊗ f}
    (hrel : (α_ e z v).inv ≫ t₁ ▷ v ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫
        t₃ ▷ q ≫ (α_ _ _ _).hom =
      e ◁ (β_ z v).hom ≫ (α_ _ _ _).inv ≫ u₁ ▷ z ≫ (α_ _ _ _).hom ≫ a ◁ u₂) :
    IsStrandValue hθ hθ' {1, 4} oneFourBallMirror (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₂, Arrow.mk u₁, Arrow.mk t₃, Arrow.mk t₁, Arrow.mk u₂] := by
  refine ⟨isMatching_triangleColours _ _ _ _ _ _ _ _ _ _,
    hasValue_oneFour_opposite hθ' (by rw [one_smul]; exact hrel), fun m₀ => ?_⟩
  obtain ⟨m, hm, hbal⟩ := exists_isBalanced (P := {1, 4}) (by decide) m₀
  obtain ⟨w, hw, hw'⟩ := exists_weights true isBalanced_vertexExponent hbal
  obtain ⟨A, B, E, F, G, Q, S, T, V, Z, rfl⟩ := hw.exists_eq
  refine ⟨m, ![Arrow.mk (strandPoint t₂ true fun x y => m 0 x y),
    Arrow.mk (strandPoint u₁ true fun x y => m 1 x y),
    Arrow.mk (strandPoint t₃ true fun x y => m 2 x y),
    Arrow.mk (strandPoint t₁ false fun x y => m 3 x y),
    Arrow.mk (strandPoint u₂ false fun x y => m 4 x y)], hm, hbal, fun l => ?_, ?_⟩
  · fin_cases l
    exacts [⟨t₂, rfl, rfl⟩, ⟨u₁, rfl, rfl⟩, ⟨t₃, rfl, rfl⟩, ⟨t₁, rfl, rfl⟩, ⟨u₂, rfl, rfl⟩]
  · rw [strandLine_triangleColours]
    refine hasValue_oneFour_opposite hθ ?_
    have h₁ := strandWeight_comp_strandPoint (p := false) (hw' 3) t₁
    have h₂ := strandWeight_comp_strandPoint (p := true) (hw' 0) t₂
    have h₃ := strandWeight_comp_strandPoint (p := true) (hw' 2) t₃
    have k₁ := strandWeight_comp_strandPoint (p := true) (hw' 1) u₁
    have k₂ := strandWeight_comp_strandPoint (p := false) (hw' 4) u₂
    rw [strandPoint_vertexExponent] at h₁ h₂ h₃ k₁ k₂
    have h := strandVertex_oneFour_opposite (δ := (1 : k)) (by rw [one_smul]; exact hrel)
    rw [one_smul] at h ⊢
    have hiso (Z : D.CrossingObject) (x : Fin 3 → ℤ) : IsIso (strandWeight Z x).hom :=
      Iso.isIso_hom _
    exact oneFour_map_opposite (pa := (strandWeight a A).hom) (pf := (strandWeight f F).hom)
      (pq := (strandWeight q Q).hom) (pb := (strandWeight b B).hom) (pg := (strandWeight g G).hom)
      (ps := (strandWeight s S).hom) (pt := (strandWeight t T).hom) (pe := (strandWeight e E).hom)
      (pz := (strandWeight z Z).hom) (pv := (strandWeight v V).hom) h₁ h₂ h₃ k₁ k₂ h

variable (D) in
/-- **The pattern `{1, 4}` has balls with strands.** -/
theorem hasStrandBall_oneFour (σ : Bool) : HasStrandBall D hθ hθ' σ {1, 4} := by
  cases σ
  · refine ⟨oneFourBall, ?_⟩
    rintro R (rfl | rfl) X g₀ h
    · obtain ⟨a, b, e, f, q, v, z, h1, h4⟩ := h.exists_two
      obtain ⟨u₂ : a ⊗ b ⟶ e ⊗ v, k1⟩ := h.exists_eq (l := 1) (by decide) h1
      obtain ⟨u₁ : f ⊗ q ⟶ b ⊗ z, k4⟩ := h.exists_eq (l := 4) (by decide) h4
      obtain ⟨g, s, t, t₁, t₂, t₃, hF⟩ := exists_three
        (a ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ z ≫ (α_ _ _ _).hom ≫ e ◁ (β_ z v).inv)
      refine ⟨_, _, fun l hl => ?_, isStrandValue_oneFour hθ hθ' hF⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h1.symm, k1.symm⟩, ⟨h4.symm, k4.symm⟩]
    · obtain ⟨a, e, f, g, q, s, t, v, z, h0, h2, h3⟩ := h.exists_three
      obtain ⟨t₂ : s ⊗ q ⟶ t ⊗ v, k0⟩ := h.exists_eq (l := 0) (by decide) h0
      obtain ⟨t₁ : a ⊗ f ⟶ g ⊗ s, k2⟩ := h.exists_eq (l := 2) (by decide) h2
      obtain ⟨t₃ : g ⊗ t ⟶ e ⊗ z, k3⟩ := h.exists_eq (l := 3) (by decide) h3
      let : ExactPairing aᘁ a := BraidedCategory.exactPairing_swap a aᘁ
      obtain ⟨b, u₁, u₂, hF⟩ := exists_two (a := a) (aᘁ)
        (((α_ a f q).inv ≫ t₁ ▷ q ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫
          t₃ ▷ v ≫ (α_ _ _ _).hom) ≫ e ◁ (β_ z v).hom)
      refine ⟨_, _, fun l hl => ?_, isStrandValue_oneFour hθ hθ' (u₁ := u₁) (u₂ := u₂) (t₁ := t₁)
        (t₂ := t₂) (t₃ := t₃) (by rw [reassoc_of% hF]; simp)⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h0.symm, k0.symm⟩, ⟨h2.symm, k2.symm⟩, ⟨h3.symm, k3.symm⟩]
  · refine ⟨oneFourBallMirror, ?_⟩
    rintro R (rfl | rfl) X g₀ h
    · obtain ⟨a, b, e, f, q, v, z, h1, h4⟩ := h.exists_two
      obtain ⟨u₁ : e ⊗ v ⟶ a ⊗ b, k1⟩ := h.exists_eq (l := 1) (by decide) h1
      obtain ⟨u₂ : b ⊗ z ⟶ f ⊗ q, k4⟩ := h.exists_eq (l := 4) (by decide) h4
      obtain ⟨g, t, s, t₁, t₂, t₃, hF⟩ := exists_three
        (e ◁ (β_ z v).hom ≫ (α_ _ _ _).inv ≫ u₁ ▷ z ≫ (α_ _ _ _).hom ≫ a ◁ u₂)
      refine ⟨_, _, fun l hl => ?_, isStrandValue_oneFour_opposite hθ hθ' hF⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h1.symm, k1.symm⟩, ⟨h4.symm, k4.symm⟩]
    · obtain ⟨a, e, f, g, q, s, t, v, z, h0, h2, h3⟩ := h.exists_three
      obtain ⟨t₂ : t ⊗ v ⟶ s ⊗ q, k0⟩ := h.exists_eq (l := 0) (by decide) h0
      obtain ⟨t₃ : g ⊗ s ⟶ a ⊗ f, k2⟩ := h.exists_eq (l := 2) (by decide) h2
      obtain ⟨t₁ : e ⊗ z ⟶ g ⊗ t, k3⟩ := h.exists_eq (l := 3) (by decide) h3
      obtain ⟨b, u₁, u₂, hF⟩ := exists_two_opposite (a := a) (aᘁ)
        (e ◁ (β_ z v).inv ≫ (α_ e z v).inv ≫ t₁ ▷ v ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫
          (α_ _ _ _).inv ≫ t₃ ▷ q ≫ (α_ _ _ _).hom)
      refine ⟨_, _, fun l hl => ?_, isStrandValue_oneFour_opposite hθ hθ' (u₁ := u₁) (u₂ := u₂)
        (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (by rw [hF]; simp)⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h0.symm, k0.symm⟩, ⟨h2.symm, k2.symm⟩, ⟨h3.symm, k3.symm⟩]

end Balls

end FurtherTheorems.GeneralisedOrbifolds

end
