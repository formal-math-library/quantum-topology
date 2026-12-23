/-
1-morphisms of the centre that permute copies of an identity according to a grading.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Linear
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CentralSum

/-!
# 1-morphisms of the centre twisted by a grading

Let the objects of a linear monoidal 2-category be covered by objects `R g` with
`R g ⊗ R h ≃ R (g h)`, and let `φ` be a multiplicative map to the automorphisms of a 1-morphism of
the centre which takes one value on all objects that have nonzero 1-morphisms to one another.  The
cells of the 1-morphism at `R g`, multiplied with `φ g`, make it another 1-morphism of the centre.

So a homomorphism from the grades to a finite group `Q` gives a direct sum of copies of an identity
whose summands are permuted by the cells.

## Main results

* `FurtherProofs.EmergentFermions.exists_twistedCells`
* `FurtherProofs.EmergentFermions.exists_permuting_hom`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}

/-- Cells multiplied with automorphisms of the centre are pasted to the cell multiplied with their
composite. -/
theorem cellsPaste_twistCell {a a' : D} {h : TwoHalfBraiding MD a} {h' : TwoHalfBraiding MD a'}
    (s : TwoHalfBraiding.Hom h h') (α β : s.hom ≅ s.hom)
    (hβ : CellCompatible s.cell s.cell β.hom) (x y : D) :
    CellsPaste h.monoidality h'.monoidality (twistCell s.cell α x) (twistCell s.cell β y)
      (twistCell s.cell (α ≪≫ β) (MD.tensorObj x y)) := by
  have hx : Related (twistCell s.cell α) s.cell x (α.hom ≫ β.hom) (𝟙 _ ≫ β.hom) :=
    (related_twistCell α x).comp (hβ x)
  rw [Category.id_comp] at hx
  have h₁ := (MD.assocNat_legsComm (α.hom ≫ β.hom) (𝟙 (𝟙 x)) (𝟙 (𝟙 y))).pasteNat <|
    (legsComm_cellAtTensor_of_related (related_twistCell (γ := s.cell) (α ≪≫ β)
      (MD.tensorObj x y))).pasteNat (MD.assocNat_legsComm (𝟙 (𝟙 x)) (𝟙 (𝟙 y)) (𝟙 s.hom))
  have h₂ := LegsComm.pasteNat (MD.tensorNat_legs hx (LegsComm.idNat (𝟙 (𝟙 y)))) <|
    (MD.assocNat_legsComm (𝟙 (𝟙 x)) β.hom (𝟙 (𝟙 y))).pasteNat <|
      MD.tensorNat_legs (LegsComm.idNat (𝟙 (𝟙 x))) (related_twistCell (γ := s.cell) β y)
  exact SquareComm.of_legs (MD.tensorHomIso (Iso.refl (𝟙 x)) (MD.tensorHomIso (Iso.refl (𝟙 y))
    (Iso.refl s.hom))) h₁ h₂ (s.monoidal x y)

variable {k : Type w₀} [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- **A 1-morphism of the centre, twisted by a grading.**  Its cells at the objects of a family that
covers are multiplied with automorphisms that depend on the grade multiplicatively. -/
theorem exists_twistedCells (hD : MD.IsLinear k) {Γ : Type*} [Mul Γ] {R : Γ → D}
    (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b))
    (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
    {X X' : HalfBraided MD} (s : TwoHalfBraiding.Hom X.braiding X'.braiding)
    {φ : Γ → (s.hom ≅ s.hom)} (hφ : ∀ g, CellCompatible s.cell s.cell (φ g).hom)
    (hmul : ∀ a b, φ (a * b) = φ a ≪≫ φ b)
    (hne : ∀ {a b : Γ} (x : R a ⟶ R b), ¬ IsZero x → φ a = φ b) :
    ∃ γ : CellOver MD.toTensorAssociator X.braiding.app X'.braiding.app s.hom,
      CellNatural X.braiding.squares X'.braiding.squares γ ∧
        CellMonoidal X.braiding.monoidality X'.braiding.monoidality γ ∧
          ∀ g, γ (R g) = twistCell s.cell (φ g) (R g) := by
  refine exists_cells_of_cover k hD hR p hp (fun g => twistCell s.cell (φ g) (R g))
    (fun {a b} x => ?_) fun a b r hr => ?_
  · by_cases hx : IsZero x
    · exact (isZero_tensorHom_comp hD hx _ _).eq_of_src _ _
    · rw [hne x hx]
      exact cellNatural_twistCell s.natural (φ b) x
  · rw [hr.unique (cellsPaste_twistCell s (φ a) (φ b) (hφ b) (R a) (R b)), ← hmul]
    exact cellNatural_twistCell s.natural (φ (a * b)) (p a b)

/-- **Copies of an identity that are permuted by a grading.**  A homomorphism `q` from the grades to
a finite group `Q` gives a 1-morphism of the centre which is a direct sum of copies of the identity,
indexed by `Q`; its cells at the objects of grade `g` carry the summand `i` to `i q(g)`. -/
theorem exists_permuting_hom {Γ : Type} {R : Γ → D} [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]
    (hD : MD.IsLinear k) [Monoid Γ]
    (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b))
    (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
    {Q : Type} [Group Q] [Fintype Q] (q : Γ →* Q)
    (hq : ∀ {g h : Γ} (x : R g ⟶ R h), ¬ IsZero x → q g = q h) (X : HalfBraided MD) :
    ∃ (s : X ⟶ X) (ι : Q → (𝟙 X.obj ⟶ TwoHalfBraiding.Hom.hom s))
      (π : Q → (TwoHalfBraiding.Hom.hom s ⟶ 𝟙 X.obj)),
      (∀ i, ι i ≫ π i = 𝟙 _) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ i, π i ≫ ι i = 𝟙 _ ∧
        ∀ g i, rightMap₂ (ι i) (R g) ▷ X.braiding.app (R g) ≫
            (TwoHalfBraiding.Hom.cell s (R g)).hom =
          (idCell X.braiding.app (R g)).hom ≫
            X.braiding.app (R g) ◁ leftMap₂ (R g) (ι (i * q g)) := by
  obtain ⟨S, ι, π, h₁, h₂, h₃⟩ := exists_centralSum hD fun _ : Q => X.idHom
  have h₁ (j) : (ι j).1 ≫ (π j).1 = 𝟙 _ := congrArg Subtype.val (h₁ j)
  -- the permutation of the summands by an element of `Q`
  let P (g : Q) : S.hom ⟶ S.hom := ∑ j, (π j).1 ≫ (ι (j * g)).1
  have hι (j g : Q) : (ι j).1 ≫ P g = (ι (j * g)).1 := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single j, reassoc_of% h₁ j]
    · exact fun l _ hl => by rw [reassoc_of% h₂ j l hl.symm, zero_comp]
    · exact fun hj => (hj (Finset.mem_univ j)).elim
  have hP (g g' : Q) : P g ≫ P g' = P (g * g') := by
    rw [Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, hι, mul_assoc]
  have hP' : P 1 = 𝟙 _ := by simpa only [P, mul_one] using h₃
  let φ (g : Γ) : S.hom ≅ S.hom :=
    ⟨P (q g), P (q g)⁻¹, by rw [hP, mul_inv_cancel, hP'], by rw [hP, inv_mul_cancel, hP']⟩
  obtain ⟨γ, hn, hm, hγ⟩ := exists_twistedCells hD hR p hp S (φ := φ)
    (fun g => (compatibleSubmodule hD (X := X) (Y := X) S S).sum_mem fun j _ =>
      (π j ≫ ι (j * q g)).2)
    (fun a b => Iso.ext ((congrArg P (q.map_mul a b)).trans (hP _ _).symm))
    (fun x hx => Iso.ext (congrArg P (hq x hx)))
  refine ⟨⟨S.hom, γ, hn, hm⟩, fun j => (ι j).1, fun j => (π j).1, h₁, h₂, h₃, fun g j => ?_⟩
  have h : rightMap₂ (ι j).1 (R g) ▷ X.braiding.app (R g) ≫ (γ (R g)).hom =
      rightMap₂ (ι (j * q g)).1 (R g) ▷ X.braiding.app (R g) ≫ (S.cell (R g)).hom := by
    rw [hγ, ← hι, rightMap₂_comp, comp_whiskerRight, Category.assoc]
    rfl
  exact h.trans ((ι (j * q g)).2 (R g))

end FurtherProofs.EmergentFermions

end
