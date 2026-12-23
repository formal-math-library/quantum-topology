/-
The even and the odd part of a 1-morphism between objects with involutive cells.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveCommute
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.NegativeCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.UnitConjugation

/-!
# Even and odd parts

Let `κ` and `l` be involutive cells over an involution of the unit, at `y` and at `z`. Every
1-morphism `x : y ⟶ z` commutes with them up to one automorphism of `x`, which is an involution. So
`x` is the sum of a 1-morphism that commutes with `κ` and `l` and one that commutes with `κ` and
`-l`.

## Main definition

* `FurtherProofs.EmergentFermions.CommuteUpTo`: cells commute with a 1-morphism up to one of its
  automorphisms.

## Main result

* `FurtherProofs.EmergentFermions.exists_parity_parts`: the even and the odd part.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Families

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a : D}
  {h : BraidFamily S a} (n : FamilySquares S h) {s : a ⟶ a} {y z : D} {κ : CellAt h h s y}
  {l : CellAt h h s z}

/-- The square at a 1-morphism followed by an automorphism of this 1-morphism. -/
def twistSquare {g : y ⟶ z} (τ : g ≅ g) :
    S.tensorHom (𝟙 a) g ≫ h z ≅ h y ≫ S.tensorHom g (𝟙 a) :=
  n g ≪≫ whiskerLeftIso (h y) (S.tensorHomIso τ (Iso.refl (𝟙 a)))

/-- The cells at the two ends of `g` commute with `g` up to the automorphism `τ` of `g`. -/
def CommuteUpTo {g : y ⟶ z} (τ : g ≅ g) (κ : CellAt h h s y) (l : CellAt h h s z) : Prop :=
  SquareComm (pasteNat (S.tensorInterchange s g).symm (twistSquare n τ))
    (pasteNat (n g) (S.tensorInterchange g s)) κ.hom l.hom

variable {n}

/-- The square at a 1-morphism and the twisted one. -/
theorem legsComm_twistSquare {g : y ⟶ z} (ρ : g ≅ g) :
    LegsComm (n g) (twistSquare n ρ) (𝟙 _) (rightMap₂ ρ.hom a) := by
  simp only [LegsComm, twistSquare, id_whiskerRight, Category.id_comp, Iso.trans_hom,
    whiskerLeftIso_hom]
  rfl

/-- Twisted squares and composites of automorphisms. -/
theorem legsComm_twistSquare_trans {g : y ⟶ z} (τ ρ : g ≅ g) :
    LegsComm (twistSquare n τ) (twistSquare n (τ ≪≫ ρ)) (𝟙 _) (rightMap₂ ρ.hom a) := by
  simp only [LegsComm, twistSquare, id_whiskerRight, Category.id_comp, Iso.trans_hom,
    whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp]
  exact congrArg (fun t => _ ≫ _ ◁ t) (rightMap₂_comp τ.hom ρ.hom a)

/-- The interchange with `s` is natural in the 1-morphism on the left. -/
theorem legsComm_tensorInterchange {a' : D} {s : a ⟶ a'} {g g' : y ⟶ z} (η : g ⟶ g') :
    LegsComm (S.tensorInterchange g s) (S.tensorInterchange g' s) (rightMap₂ η a)
      (rightMap₂ η a') := by
  rw [tensorInterchange_eq, tensorInterchange_eq]
  exact S.tensorNat_legs (LegsComm.idNat η) (LegsComm.refl (idNat s).symm)

/-- The interchange with `s` is natural in the 1-morphism on the right. -/
theorem legsComm_tensorInterchange_symm {a' : D} {s : a ⟶ a'} {g g' : y ⟶ z} (η : g ⟶ g') :
    LegsComm (S.tensorInterchange s g).symm (S.tensorInterchange s g').symm (leftMap₂ a η)
      (leftMap₂ a' η) := by
  rw [tensorInterchange_symm_eq, tensorInterchange_symm_eq]
  exact S.tensorNat_legs (LegsComm.refl (idNat s).symm) (LegsComm.idNat η)

/-- The cells commute with twisted squares up to the same automorphism. -/
theorem CommuteUpTo.twist {g : y ⟶ z} {τ : g ≅ g} (H : CommuteUpTo n τ κ l) (ρ : g ≅ g) :
    SquareComm (pasteNat (S.tensorInterchange s g).symm (twistSquare n (τ ≪≫ ρ)))
      (pasteNat (twistSquare n ρ) (S.tensorInterchange g s)) κ.hom l.hom :=
  SquareComm.of_legsComm_iso (Iso.refl _) (S.tensorHomIso ρ (Iso.refl (𝟙 a)))
    ((LegsComm.refl _).pasteNat (legsComm_twistSquare_trans τ ρ))
    ((legsComm_twistSquare ρ).pasteNat (legsComm_tensorInterchange ρ.hom)) H

/-- The automorphism up to which involutive cells commute is an involution. -/
theorem CommuteUpTo.trans_self {g : y ⟶ z} {τ : g ≅ g} {μ : s ≫ s ≅ 𝟙 a}
    (hh : Bicategory.IsEquivalence (h y)) (H : CommuteUpTo n τ κ l) (hκ : IsInvolutive μ κ)
    (hl : IsInvolutive μ l) : rightMap₂ (S := S) (τ ≪≫ τ).hom a = 𝟙 _ := by
  have h₁ := (squareComm_compCellAt H (H.twist τ)).comp
    ((tensorInterchange_squareComm' g μ.hom).whiskerLeft (n g))
  have h₂ := ((tensorInterchange_squareComm g μ.hom).whiskerRight (n g)).comp
    (cellNatural_idCell n g)
  rw [IsInvolutive] at hκ hl
  rw [hκ, hl] at h₂
  have hs : Bicategory.IsEquivalence (s ≫ s) := ⟨𝟙 a, ⟨μ.symm ≪≫ (ρ_ _).symm⟩, ⟨λ_ _ ≪≫ μ⟩⟩
  let ψ := compCellAt κ κ ≪≫ whiskerLeftIso (h y) ((tensorLeftBy S y).map₂Iso μ)
  have h₃ : (pasteNat (S.tensorInterchange (s ≫ s) g).symm (twistSquare n (τ ≪≫ τ))).hom ≫
      ψ.hom ▷ _ = (pasteNat (S.tensorInterchange (s ≫ s) g).symm (n g)).hom ≫ ψ.hom ▷ _ :=
    h₁.symm.trans h₂
  have h₄ := (cancel_mono _).1 h₃
  simp only [pasteNat, Iso.trans_hom, cancel_epi] at h₄
  have h₅ := (SymBicatGeneral.isEquivalence_tensorHom S hs (.id y)).whiskerLeft_injective
    ((cancel_mono _).1 h₄)
  refine hh.whiskerLeft_injective ((cancel_epi (n g).hom).1 (h₅.trans ?_))
  simp

/-- If cells commute with `g` up to `τ` then they commute with the retracts of `g` on which `τ` is
the identity. -/
theorem CommuteUpTo.cellsCommute {g g₁ : y ⟶ z} {τ : g ≅ g} (H : CommuteUpTo n τ κ l)
    (hn : ∀ {g g' : y ⟶ z} (η : g ⟶ g'), LegsComm (n g) (n g') (leftMap₂ a η) (rightMap₂ η a))
    {ι : g₁ ⟶ g} {π : g ⟶ g₁} (hι : ι ≫ π = 𝟙 g₁) (hπ : τ.hom ≫ π = π) :
    CellsCommute n n g₁ κ l := by
  have hτ : LegsComm (twistSquare n τ) (n g₁) (leftMap₂ a π) (rightMap₂ π a) := by
    refine (hn π).trans ?_
    simp only [twistSquare, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, ← whiskerLeft_comp]
    refine congrArg (fun t => _ ≫ _ ◁ t) (Eq.trans ?_ (rightMap₂_comp τ.hom π a))
    rw [hπ]
  refine SquareComm.of_legsComm_section (j := leftMap₂ a ι) ?_
    ((legsComm_tensorInterchange_symm π).pasteNat hτ)
    ((hn π).pasteNat (legsComm_tensorInterchange π)) H
  rw [← leftMap₂_comp, hι, leftMap₂_id]

/-- If tensoring with `a` is an equivalence on 1-morphisms then cells over an equivalence commute
with every 1-morphism up to an automorphism. -/
theorem exists_commuteUpTo {g : y ⟶ z} (hs : Bicategory.IsEquivalence s)
    (hh : Bicategory.IsEquivalence (h y))
    (hI : ((tensorRightBy S a).mapFunctor y z).IsEquivalence) (κ : CellAt h h s y)
    (l : CellAt h h s z) : ∃ τ : g ≅ g, CommuteUpTo n τ κ l := by
  obtain ⟨f', ⟨η⟩, ⟨θ⟩⟩ := (SymBicatGeneral.isEquivalence_tensorHom S hs (.id y)).comp hh
  let E := (Bicategory.Equivalence.mkOfAdjointifyCounit η θ).precompEquivalence (S.tensorObj z a)
  let A := pasteNat (S.tensorInterchange s g).symm (n g)
  let t : S.tensorHom g (𝟙 a) ≅ S.tensorHom g (𝟙 a) := E.functor.preimageIso
    (A.symm ≪≫ whiskerLeftIso _ l ≪≫ pasteNat (n g) (S.tensorInterchange g s) ≪≫
      (whiskerRightIso κ _).symm)
  let τ : g ≅ g := ((tensorRightBy S a).mapFunctor y z).preimageIso t
  have hτ : rightMap₂ τ.hom a = t.hom := ((tensorRightBy S a).mapFunctor y z).map_preimage _
  have ht : (S.tensorHom s (𝟙 y) ≫ h y) ◁ t.hom = A.inv ≫ S.tensorHom (𝟙 a) g ◁ l.hom ≫
      (pasteNat (n g) (S.tensorInterchange g s)).hom ≫ κ.inv ▷ _ := E.functor.map_preimage _
  refine ⟨τ, ?_⟩
  have h₁ := (LegsComm.refl (S.tensorInterchange s g).symm).pasteNat
    (legsComm_twistSquare (n := n) τ)
  unfold LegsComm at h₁
  rw [hτ, ht, id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc] at h₁
  rw [CommuteUpTo, SquareComm, h₁]
  simp

end Families

/-- The part of an object that is fixed by an involution. -/
theorem exists_fixed_part {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] [IsIdempotentComplete C] (h2 : (2 : k) ≠ 0) {x : C} {t : x ⟶ x}
    (ht : t ≫ t = 𝟙 x) : ∃ (x₁ : C) (ι : x₁ ⟶ x) (π : x ⟶ x₁), ι ≫ π = 𝟙 x₁ ∧ t ≫ π = π ∧
      π ≫ ι = (2⁻¹ : k) • (𝟙 x + t) := by
  have h₁ : t ≫ ((2⁻¹ : k) • (𝟙 x + t)) = (2⁻¹ : k) • (𝟙 x + t) := by
    rw [Linear.comp_smul, Preadditive.comp_add, Category.comp_id, ht, add_comm]
  have h₂ : ((2⁻¹ : k) • (𝟙 x + t)) ≫ ((2⁻¹ : k) • (𝟙 x + t)) = (2⁻¹ : k) • (𝟙 x + t) := by
    rw [Linear.smul_comp, Preadditive.add_comp, h₁, Category.id_comp, ← two_smul k, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  obtain ⟨x₁, ι, π, h₃, h₄⟩ := IsIdempotentComplete.idempotents_split x _ h₂
  refine ⟨x₁, ι, π, h₃, ?_, h₄⟩
  have h₅ : π = ((2⁻¹ : k) • (𝟙 x + t)) ≫ π := by
    rw [← h₄, Category.assoc, h₃, Category.comp_id]
  rw [h₅, ← Category.assoc, h₁]

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- The negative of a cell commutes up to the negative automorphism. -/
theorem CommuteUpTo.neg {a : D} {h : BraidFamily MD.toTensorAssociator a}
    {n : FamilySquares MD.toTensorAssociator h} {s : a ⟶ a} {y z : D} {κ : CellAt h h s y}
    {l : CellAt h h s z} {g : y ⟶ z} {τ : g ≅ g} (hD : MD.IsLinear k) (H : CommuteUpTo n τ κ l) :
    CommuteUpTo n (-τ) κ (negCell l) := by
  have := hD.toLocallyLinear
  have h₁ : (MD.tensorHomIso (-τ) (Iso.refl (𝟙 a))).hom =
      (-1 : k) • (MD.tensorHomIso τ (Iso.refl (𝟙 a))).hom := by
    have h₂ := hD.map₂_smul_left (-1) τ.hom (𝟙 (𝟙 a))
    rwa [neg_one_smul k τ.hom] at h₂
  have h₂ : (negCell l).hom = (-1 : k) • l.hom := (neg_one_smul k _).symm
  unfold CommuteUpTo SquareComm at *
  simp only [pasteNat, twistSquare, Iso.trans_hom, whiskerLeftIso_hom, h₁, h₂,
    LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul] at H ⊢
  rw [H]

variable {U : CentreUnit MD} {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit}
  {μ : s ≫ s ≅ 𝟙 MD.tensorUnit.unit} {y z : D} {κ : CellAt U.braiding.app U.braiding.app s y}
  {l : CellAt U.braiding.app U.braiding.app s z}

/-- **The even and the odd part** of a 1-morphism between two objects with involutive cells. -/
theorem exists_parity_parts (hD : MD.IsLinear k) (h2 : (2 : k) ≠ 0) [IsIdempotentComplete (y ⟶ z)]
    (hκ : IsInvolutive μ κ) (hl : IsInvolutive μ l) (x : y ⟶ z) :
    ∃ (x₁ x₂ : y ⟶ z) (ι₁ : x₁ ⟶ x) (π₁ : x ⟶ x₁) (ι₂ : x₂ ⟶ x) (π₂ : x ⟶ x₂),
      π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 x ∧
      CellsCommute U.braiding.squares U.braiding.squares x₁ κ l ∧
      CellsCommute U.braiding.squares U.braiding.squares x₂ κ (negCell l) ∧
      (Limits.IsZero x₂ → CellsCommute U.braiding.squares U.braiding.squares x κ l) := by
  have hs : Bicategory.IsEquivalence s := ⟨s, ⟨μ.symm⟩, ⟨μ⟩⟩
  have hU : Bicategory.IsEquivalence (U.braiding.app y) := by
    obtain ⟨E, hE⟩ := U.braiding.isEquivalence y
    exact (show Bicategory.IsEquivalence (U.braiding.braid.app y) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  have hI : ((tensorRightBy MD.toTensorAssociator MD.tensorUnit.unit).mapFunctor y
      z).IsEquivalence :=
    have : ((Pseudofunctor.id D).mapFunctor y z).IsEquivalence :=
      inferInstanceAs (𝟭 (y ⟶ z)).IsEquivalence
    FurtherTheory.isEquivalence_mapFunctor_of_equivalence MD.tensorUnit.rightUnitor y z
  have hn {g g' : y ⟶ z} (η : g ⟶ g') : LegsComm (U.braiding.squares g) (U.braiding.squares g')
      (leftMap₂ _ η) (rightMap₂ η _) := U.braiding.braid.naturality_naturality η
  obtain ⟨τ, hτ⟩ := exists_commuteUpTo (n := U.braiding.squares) (g := x) hs hU hI κ l
  have hττ : τ.hom ≫ τ.hom = 𝟙 x := injective_rightMap₂_unit
    ((hτ.trans_self hU hκ hl).trans (rightMap₂_id x _).symm)
  obtain ⟨x₁, ι₁, π₁, h₁, h₁', h₁''⟩ := exists_fixed_part h2 hττ
  obtain ⟨x₂, ι₂, π₂, h₂, h₂', h₂''⟩ := exists_fixed_part (t := -τ.hom) h2 (by simpa using hττ)
  refine ⟨x₁, x₂, ι₁, π₁, ι₂, π₂, ?_, hτ.cellsCommute hn h₁ h₁', (hτ.neg hD).cellsCommute hn h₂ h₂',
    fun hx => hτ.cellsCommute hn (Category.comp_id (𝟙 x)) ?_⟩
  · rw [h₁'', h₂'', ← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul k, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  · rw [hx.eq_of_src ι₂ 0, Limits.comp_zero, eq_comm, smul_eq_zero] at h₂''
    rw [Category.comp_id]
    exact (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans
      (h₂''.resolve_left (inv_ne_zero h2)))).symm

end FurtherProofs.EmergentFermions
end
