/-
Equivalences descend to equivalences.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Existence
import Canon.Lemmas.Bicategory.QuasiInverse

/-!
# Descended equivalences

The bottom of a linear square over a square of monads is an equivalence when the top is.

* `HigherFusion.Reduction.IsMonadSquare.pasteNat_cancel`: squares of monads cancel on the left.
* `HigherFusion.Reduction.Codescent.isEquivalence_of_linear`: descended equivalences.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' c c' : B}

/-- A modification law under a square holds on the top of the square. -/
theorem SquareComm.whiskerLeft_of_pasteNat {u₀ : a ⟶ a'} {u : b ⟶ b'} {v : c ⟶ c'} {z : a ⟶ b}
    {z' : a' ⟶ b'} (n₀ : u₀ ≫ z' ≅ z ≫ u) {x y : b ⟶ c} {x' y' : b' ⟶ c'}
    {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : SquareComm (pasteNat n₀ n₁) (pasteNat n₀ n₂) (z ◁ σ) (z' ◁ σ')) :
    z ◁ (u ◁ σ' ≫ n₂.hom) = z ◁ (n₁.hom ≫ σ ▷ v) := by
  unfold SquareComm at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  rw [← cancel_epi ((α_ u₀ z' x').inv ≫ n₀.hom ▷ x' ≫ (α_ z u x').hom),
    ← cancel_mono (α_ z y v).inv]
  calc _ = 𝟙 _ ⊗≫ (n₀.hom ▷ x' ≫ (z ≫ u) ◁ σ') ⊗≫ z ◁ n₂.hom ⊗≫ 𝟙 _ := by bicategory
    _ = u₀ ◁ z' ◁ σ' ≫ (α_ u₀ z' y').inv ≫ n₀.hom ▷ y' ≫ (α_ z u y').hom ≫ z ◁ n₂.hom ≫
        (α_ z y v).inv := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- A modification law cancels a square whose top is fully faithful on the left. -/
theorem SquareComm.cancel_left {u₀ : a ⟶ a'} {u : b ⟶ b'} {v : c ⟶ c'} {z : a ⟶ b} {z' : a' ⟶ b'}
    (hz : ∀ {f g : b ⟶ c'} {i j : f ⟶ g}, z ◁ i = z ◁ j → i = j)
    (n₀ : u₀ ≫ z' ≅ z ≫ u) {x y : b ⟶ c} {x' y' : b' ⟶ c'} {n₁ : u ≫ x' ≅ x ≫ v}
    {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : SquareComm (pasteNat n₀ n₁) (pasteNat n₀ n₂) (z ◁ σ) (z' ◁ σ')) :
    SquareComm n₁ n₂ σ σ' :=
  hz (h.whiskerLeft_of_pasteNat n₀)

/-- Commuting 2-morphisms of legs under a square hold on the top of the square. -/
theorem LegsComm.whiskerLeft_of_pasteNat {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a' ⟶ b'} {y₂ : b' ⟶ c'}
    {u₀ u₀' : a ⟶ a'} {u₁ u₁' : b ⟶ b'} {u₂ u₂' : c ⟶ c'} {n₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁}
    {m₁ : u₀' ≫ y₁ ≅ x₁ ≫ u₁'} {n₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {m₂ : u₁' ≫ y₂ ≅ x₂ ≫ u₂'}
    {s : u₀ ⟶ u₀'} {t : u₁ ⟶ u₁'} {r : u₂ ⟶ u₂'} (h₁ : LegsComm n₁ m₁ s t)
    (h : LegsComm (pasteNat n₁ n₂) (pasteNat m₁ m₂) s r) :
    x₁ ◁ (t ▷ y₂ ≫ m₂.hom) = x₁ ◁ (n₂.hom ≫ x₂ ◁ r) := by
  unfold LegsComm at h₁ h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  rw [← cancel_epi ((α_ u₀ y₁ y₂).inv ≫ n₁.hom ▷ y₂ ≫ (α_ x₁ u₁ y₂).hom),
    ← cancel_mono (α_ x₁ x₂ u₂').inv]
  calc _ = 𝟙 _ ⊗≫ (n₁.hom ≫ x₁ ◁ t) ▷ y₂ ⊗≫ x₁ ◁ m₂.hom ⊗≫ 𝟙 _ := by bicategory
    _ = s ▷ (y₁ ≫ y₂) ≫ (α_ _ _ _).inv ≫ m₁.hom ▷ y₂ ≫ (α_ _ _ _).hom ≫ x₁ ◁ m₂.hom ≫
        (α_ _ _ _).inv := by rw [← h₁]; bicategory
    _ = _ := by rw [h]; bicategory

/-- Commuting 2-morphisms of legs cancel a square on the left. -/
theorem LegsComm.cancel_left_pasteNat {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a' ⟶ b'} {y₂ : b' ⟶ c'}
    (hx : ∀ {f g : b ⟶ c'} {i j : f ⟶ g}, x₁ ◁ i = x₁ ◁ j → i = j)
    {u₀ u₀' : a ⟶ a'} {u₁ u₁' : b ⟶ b'} {u₂ u₂' : c ⟶ c'} {n₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁}
    {m₁ : u₀' ≫ y₁ ≅ x₁ ≫ u₁'} {n₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {m₂ : u₁' ≫ y₂ ≅ x₂ ≫ u₂'}
    {s : u₀ ⟶ u₀'} {t : u₁ ⟶ u₁'} {r : u₂ ⟶ u₂'} (h₁ : LegsComm n₁ m₁ s t)
    (h : LegsComm (pasteNat n₁ n₂) (pasteNat m₁ m₂) s r) : LegsComm n₂ m₂ t r :=
  hx (h₁.whiskerLeft_of_pasteNat h)

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] {a c a' c' : D} {p : a ⟶ a} {μ : p ≫ p ⟶ p}
  {η : 𝟙 a ⟶ p} {l : a ⟶ c} {p' : a' ⟶ a'} {μ' : p' ≫ p' ⟶ p'} {η' : 𝟙 a' ⟶ p'}
  {l' : a' ⟶ c'}

/-- The identity square of a monad. -/
theorem isMonadSquare_id : IsMonadSquare μ η μ η (idNat p) := by
  constructor
  · simp [LegsComm, idNat, unitors_equal]
  · simp only [LegsComm, idNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory

/-- A square isomorphic to a square of monads is one. -/
theorem IsMonadSquare.of_squareComm {u u₂ : a ⟶ a'} {π : p ≫ u ≅ u ≫ p'}
    {π₂ : p ≫ u₂ ≅ u₂ ≫ p'} (e : u ≅ u₂) (he : SquareComm π π₂ e.hom e.hom)
    (h : IsMonadSquare μ η μ' η' π) : IsMonadSquare μ η μ' η' π₂ := by
  refine ⟨h.one.congr_ends e e ?_ he, h.mul.congr_ends e e (he.sqVPaste he) he⟩
  simp only [SquareComm, idNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- **Squares of monads cancel on the left.** -/
theorem IsMonadSquare.pasteNat_cancel {a'' : D} {p'' : a'' ⟶ a''} {μ'' : p'' ≫ p'' ⟶ p''}
    {η'' : 𝟙 a'' ⟶ p''} {u : a ⟶ a'} {u' : a' ⟶ a''}
    (hu : ∀ {f g : a' ⟶ a''} {i j : f ⟶ g}, u ◁ i = u ◁ j → i = j)
    {π : p ≫ u ≅ u ≫ p'} {π' : p' ≫ u' ≅ u' ≫ p''} (h : IsMonadSquare μ η μ' η' π)
    (hh : IsMonadSquare μ η μ'' η'' (pasteNat π π')) : IsMonadSquare μ' η' μ'' η'' π' := by
  refine ⟨LegsComm.cancel_left_pasteNat hu h.one ?_, LegsComm.cancel_left_pasteNat hu h.mul ?_⟩
  · have hid : pasteNat (idNat u).symm (idNat u').symm = (idNat (u ≫ u')).symm := by
      ext
      simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
        whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory
    rw [hid]
    exact hh.one
  · rw [pasteNat_sqVPaste]
    exact hh.mul

namespace Codescent

/-- The bottom of a linear square over an adjoint equivalence is an equivalence. -/
theorem isEquivalence_of_linear_equivalence (S : Codescent μ η l) (S' : Codescent μ' η' l')
    [IsIdempotentComplete (c' ⟶ c)] (e : Bicategory.Equivalence a a')
    {π : p ≫ e.hom ≅ e.hom ≫ p'} (hπ : IsMonadSquare μ η μ' η' π) {v : c ⟶ c'}
    {σ : l ≫ v ≅ e.hom ≫ l'} (hσ : IsLinearSquare S.act S'.act π σ) : IsEquivalence v := by
  let F := e.precompEquivalence a
  have hfaith : ∀ {d : D} {f g : a' ⟶ d} {x y : f ⟶ g}, e.hom ◁ x = e.hom ◁ y → x = y :=
    fun {d} _ _ _ _ h => (e.precompEquivalence d).functor.map_injective h
  let z : e.hom ≫ (p' ≫ e.inv) ≅ e.hom ≫ (e.inv ≫ p) :=
    (α_ e.hom p' e.inv).symm ≪≫ (whiskerRightIso π e.inv).symm ≪≫ α_ p e.hom e.inv ≪≫
      conjSquare (idNat p) e.unit e.unit ≪≫ α_ e.hom e.inv p
  let π' : p' ≫ e.inv ≅ e.inv ≫ p := F.fullyFaithfulFunctor.preimageIso z
  have hπ' : e.hom ◁ π'.hom = z.hom := F.fullyFaithfulFunctor.map_preimage z.hom
  have hη : SquareComm (idNat p) (Bicategory.pasteNat π π') e.unit.hom e.unit.hom := by
    have : Bicategory.pasteNat π π' = conjSquare (idNat p) e.unit e.unit := by
      ext
      simp [Bicategory.pasteNat, hπ', z]
    rw [this]
    exact conjSquare_squareComm _ _ _
  have hε : SquareComm (Bicategory.pasteNat π' π) (idNat p') e.counit.hom e.counit.hom := by
    have htri : e.hom ◁ e.counit.hom =
        (α_ e.hom e.inv e.hom).inv ≫ e.unit.inv ▷ e.hom ≫ (λ_ e.hom).hom ≫ (ρ_ e.hom).inv := by
      rw [← e.left_triangle_hom]
      simp [leftZigzag, bicategoricalComp]
    refine SquareComm.cancel_left hfaith π ?_
    rw [htri]
    exact (SquareComm.associator_inv π π' π).comp
      (((SquareComm.inv e.unit e.unit hη).whiskerRight π).comp
        ((SquareComm.leftUnitor_hom π).comp
          (SquareComm.inv (ρ_ e.hom) (ρ_ e.hom) (SquareComm.rightUnitor_hom π))))
  have hm : IsMonadSquare μ' η' μ η π' :=
    IsMonadSquare.pasteNat_cancel hfaith hπ (isMonadSquare_id.of_squareComm e.unit hη)
  obtain ⟨v', σ', hσ'⟩ := S'.exists_linear S π' hm
  obtain ⟨f, -⟩ := S.exists_iso (linear_id S.act) (hσ.pasteNat hσ') e.unit hη
  obtain ⟨g, -⟩ := S'.exists_iso (hσ'.pasteNat hσ) (linear_id S'.act) e.counit hε
  exact ⟨v', ⟨f⟩, ⟨g⟩⟩

/-- **The bottom of a linear square over an equivalence is an equivalence.** -/
theorem isEquivalence_of_linear (S : Codescent μ η l) (S' : Codescent μ' η' l')
    [IsIdempotentComplete (c' ⟶ c)] {u : a ⟶ a'} (hu : IsEquivalence u)
    {π : p ≫ u ≅ u ≫ p'} (hπ : IsMonadSquare μ η μ' η' π) {v : c ⟶ c'}
    {σ : l ≫ v ≅ u ≫ l'} (hσ : IsLinearSquare S.act S'.act π σ) : IsEquivalence v := by
  obtain ⟨u', ⟨i⟩, ⟨j⟩⟩ := hu
  exact S.isEquivalence_of_linear_equivalence S'
    (Bicategory.Equivalence.mkOfAdjointifyCounit i j) hπ hσ

end Codescent

end HigherFusion.Reduction
