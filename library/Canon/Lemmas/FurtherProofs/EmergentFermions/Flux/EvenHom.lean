/-
Marked simple objects receive 1-morphisms from the images of the centre that respect the marks.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.CoverImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.MeetingCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveCommute
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutivePaste
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveSign
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkCommutes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.ParityParts
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided

/-!
# Even 1-morphisms from images of the centre

Let `s` be an involution of the unit of a fusion 2-category, and let its simple objects `R g` form a
group under the tensor product and have marks, the involutive cells over `s`. A central homomorphism
marks its images. Let these cover, and let some 1-morphism between two of them not commute with the
marks. Then it has a nonzero odd part, and tensor products with 1-morphisms to the `R g` show that
every marked `R g` receives a nonzero 1-morphism from an image that commutes with the marks.

* `FurtherProofs.EmergentFermions.not_isZero_tensorHom`: tensor products of nonzero 1-morphisms to
  simple objects.
* `FurtherProofs.EmergentFermions.exists_even_hom`: the 1-morphism from an image.
-/

universe w₀ w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open FurtherNotions.UnitUnique (isEquivalence_lApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}

section Tensor

variable {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {Z : Type u₁}
  [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}
  {m : ∀ b, CellAt U.braiding.app U.braiding.app s (K.obj b)}

/-- Tensor products of 1-morphisms from images of the centre that commute with the marks. -/
theorem exists_comp_tensorHom (hm : ∀ b, IsMarkOf (K.halfBraiding b).squares (m b)) {b b' : Z}
    {x x' y : D} {l : CellAt U.braiding.app U.braiding.app s x}
    {l' : CellAt U.braiding.app U.braiding.app s x'} {κ : CellAt U.braiding.app U.braiding.app s y}
    {ε : CellAt U.braiding.app U.braiding.app s (MD.tensorObj x x')}
    (hε : CellsPaste U.braiding.monoidality U.braiding.monoidality l l' ε) {w : K.obj b ⟶ x}
    {w' : K.obj b' ⟶ x'} {e : MD.tensorObj x x' ⟶ y}
    (hw : CellsCommute U.braiding.squares U.braiding.squares w (m b) l)
    (hw' : CellsCommute U.braiding.squares U.braiding.squares w' (m b') l')
    (he : CellsCommute U.braiding.squares U.braiding.squares e ε κ) :
    CellsCommute U.braiding.squares U.braiding.squares
      (K.χ.inv.app (b, b') ≫ MD.tensorHom w w' ≫ e) (m (MZ.tensorObj b b')) κ := by
  obtain ⟨r, hr⟩ := exists_cellsPaste U.braiding.monoidality U.braiding.monoidality (m b) (m b')
  have h := ((hm b).tensor (hm b') hr).cellsCommute (hm _) (K.tensorLift_natural b b')
  exact CellsCommute.comp (X := unitBraided U) (X' := unitBraided U)
    (CellsCommute.inv (X := unitBraided U) (X' := unitBraided U)
      (e := Bicategory.Equivalence.appEquivalence K.χ (b, b')) h)
    (CellsCommute.comp (X := unitBraided U) (X' := unitBraided U)
      (CellsCommute.tensor (X := unitBraided U) (X' := unitBraided U) hw hw' hr hε) he)

end Tensor

variable {k : Type w₀} [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

section Nonzero

variable (k) [LocallyLinear k D] {x y z : D}
include k

/-- One of two parts of a 1-morphism has a nonzero composite if the whole has. -/
theorem not_isZero_comp_part {θ : x ⟶ y} {v v₁ v₂ : y ⟶ z} {ι₁ : v₁ ⟶ v} {π₁ : v ⟶ v₁}
    {ι₂ : v₂ ⟶ v} {π₂ : v ⟶ v₂} (h : π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 v) (hv : ¬ IsZero (θ ≫ v)) :
    ¬ IsZero (θ ≫ v₁) ∨ ¬ IsZero (θ ≫ v₂) := by
  by_contra! H
  refine hv ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← Bicategory.whiskerLeft_id, ← h, LocallyLinear.whiskerLeft_add (k := k),
    Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, H.1.eq_of_tgt (θ ◁ π₁) 0,
    H.2.eq_of_tgt (θ ◁ π₂) 0, zero_comp, zero_comp, add_zero]

/-- A nonzero 1-morphism has a nonzero composite with one of the 1-morphisms back of a cover. -/
theorem exists_not_isZero_comp_back {ι : Type*} {R : ι → D} {c : ObjectCover R y}
    (hc : ∑ i, c.part i = 𝟙 (𝟙 y)) {θ : x ⟶ y} (hθ : ¬ IsZero θ) :
    ∃ i, ¬ IsZero (θ ≫ c.back i) := by
  by_contra! H
  exact hθ ((IsZero.iff_id_eq_zero _).2 (c.hom_ext_back (k := k) hc fun i => (H i).eq_of_src _ _))

/-- One of the 1-morphisms of a cover of a nonzero object is nonzero. -/
theorem exists_not_isZero_point {ι : Type*} {R : ι → D} {c : ObjectCover R y}
    (hc : ∑ i, c.part i = 𝟙 (𝟙 y)) (hy : ¬ IsZero (𝟙 y)) : ∃ i, ¬ IsZero (c.point i) := by
  by_contra! H
  refine hy ((IsZero.iff_id_eq_zero _).2 (hc.symm.trans (Finset.sum_eq_zero fun i _ => ?_)))
  exact (congrArg (· ≫ c.ret i) ((isZero_comp_right k (c.back i) (H i)).eq_of_tgt _ 0)).trans
    zero_comp

/-- A 1-morphism is zero if its composite with an equivalence is. -/
theorem isZero_of_comp_isEquivalence {f : x ⟶ y} {e : y ⟶ z} (he : Bicategory.IsEquivalence e)
    (h : IsZero (f ≫ e)) : IsZero f := by
  obtain ⟨e', ⟨η⟩, -⟩ := he
  exact (isZero_comp_left k h e').of_iso
    ((ρ_ f).symm ≪≫ whiskerLeftIso f η ≪≫ (α_ f e e').symm)

/-- A 1-morphism is zero if its composite after an equivalence is. -/
theorem isZero_of_isEquivalence_comp {e : x ⟶ y} {f : y ⟶ z} (he : Bicategory.IsEquivalence e)
    (h : IsZero (e ≫ f)) : IsZero f := by
  obtain ⟨e', -, ⟨ε⟩⟩ := he
  exact (isZero_comp_right k e' h).of_iso
    ((λ_ f).symm ≪≫ whiskerRightIso ε.symm f ≪≫ α_ e' e f)

end Nonzero

/-- **Tensor products of nonzero 1-morphisms to simple objects are nonzero** if the tensor product
of the objects is. -/
theorem not_isZero_tensorHom [IsAlgClosed k] (hD : IsFusionTwoCategory k MD) {x x' z z' : D}
    [Simple (𝟙 x)] [Simple (𝟙 x')] (hx : ¬ IsZero (𝟙 (MD.tensorObj x x'))) {w : z ⟶ x} {u : z' ⟶ x'}
    (hw : ¬ IsZero w) (hu : ¬ IsZero u) : ¬ IsZero (MD.tensorHom w u) := fun h => by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨w', ⟨r⟩⟩ := exists_retract_id_comp hD.isFiniteSemisimpleTwoCategory hw
  obtain ⟨u', ⟨r'⟩⟩ := exists_retract_id_comp hD.isFiniteSemisimpleTwoCategory hu
  have h₁ : IsZero (MD.tensorHom (w' ≫ w) (u' ≫ u)) :=
    (isZero_comp_right k (MD.tensorHom w' u') h).of_iso (tensorator MD.tensor w' w u' u).symm
  have h₂ : MD.tensorHom₂ r.i r'.i ≫ MD.tensorHom₂ r.r r'.r = 𝟙 (MD.tensorHom (𝟙 x) (𝟙 x')) :=
    (MD.tensor.map₂_comp _ _).symm.trans
      ((congrArg MD.tensor.map₂ (Prod.ext r.retract r'.retract)).trans (MD.tensor.map₂_id _))
  refine hx (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) (MD.tensorIdIso x x').symm)
  rw [← h₂, h₁.eq_of_tgt (MD.tensorHom₂ r.i r'.i) 0, zero_comp]

variable [CharZero k] {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
  {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}

/-- A 1-morphism has a part that commutes with the marks, for a suitable mark of its target, and
stays nonzero after a given 1-morphism. -/
theorem exists_even_part (hD : IsFusionTwoCategory k MD) {x y z : D}
    {κ : CellAt U.braiding.app U.braiding.app s y} {l : CellAt U.braiding.app U.braiding.app s z}
    (hκ : IsInvolutive μ κ) (hl : IsInvolutive μ l) {θ : x ⟶ y} {v : y ⟶ z}
    (hv : ¬ IsZero (θ ≫ v)) :
    ∃ (v' : y ⟶ z) (l' : CellAt U.braiding.app U.braiding.app s z), IsInvolutive μ l' ∧
      ¬ IsZero (θ ≫ v') ∧ CellsCommute U.braiding.squares U.braiding.squares v' κ l' := by
  have := hD.isLinear.toLocallyLinear
  have : IsIdempotentComplete (y ⟶ z) :=
    have := (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple y z).1
    inferInstance
  obtain ⟨v₁, v₂, ι₁, π₁, ι₂, π₂, h, h₁, h₂, -⟩ :=
    exists_parity_parts hD.isLinear (two_ne_zero (α := k)) hκ hl v
  rcases not_isZero_comp_part k h hv with h' | h'
  · exact ⟨v₁, l, hl, h', h₁⟩
  · exact ⟨v₂, negCell l, hl.neg (k := k), h', h₂⟩

variable [IsAlgClosed k] {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}
  {m : ∀ b, CellAt U.braiding.app U.braiding.app s (K.obj b)}

/-- **Every marked object of a group of simple objects receives a nonzero 1-morphism from an image
of the centre that commutes with the marks**, if the images cover and not all 1-morphisms between
them commute with the marks. -/
theorem exists_even_hom (hD : IsFusionTwoCategory k MD)
    (hK : ∀ z : D, ∃ c : ObjectCover K.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (hm : ∀ b, IsMarkOf (K.halfBraiding b).squares (m b)) (hm' : ∀ b, IsInvolutive μ (m b))
    (hodd : ∃ (b b' : Z) (x : K.obj b ⟶ K.obj b'),
      ¬ CellsCommute U.braiding.squares U.braiding.squares x (m b) (m b'))
    {Γ : Type*} [Group Γ] {R : Γ → D}
    (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z)) (hs : ∀ g, Simple (𝟙 (R g)))
    {p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)} (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
    (hmark : ∀ g, ∃ κ : CellAt U.braiding.app U.braiding.app s (R g), IsInvolutive μ κ) (g : Γ)
    {κ : CellAt U.braiding.app U.braiding.app s (R g)} (hκ : IsInvolutive μ κ) :
    ∃ (b : Z) (x : K.obj b ⟶ R g), ¬ IsZero x ∧
      CellsCommute U.braiding.squares U.braiding.squares x (m b) κ := by
  have := hD.isLinear.toLocallyLinear
  have hM := hD.isFiniteSemisimpleTwoCategory
  obtain ⟨b₁, b₂, θ₀, hθ₀⟩ := hodd
  have : IsIdempotentComplete (K.obj b₁ ⟶ K.obj b₂) :=
    have := (hM.isFiniteSemisimple (K.obj b₁) (K.obj b₂)).1
    inferInstance
  obtain ⟨-, θ, -, -, -, -, -, -, hθ, hθ'⟩ :=
    exists_parity_parts hD.isLinear (two_ne_zero (α := k)) (hm' b₁) (hm' b₂) θ₀
  obtain ⟨c, hc⟩ := hR (K.obj b₂)
  obtain ⟨i, hi⟩ := exists_not_isZero_comp_back k hc fun h : IsZero θ => hθ₀ (hθ' h)
  obtain ⟨l₀, hl₀⟩ := hmark (c.obj i)
  obtain ⟨v, l, hl, hv, hvl⟩ := exists_even_part hD (hm' b₂) hl₀ hi
  obtain ⟨c', hc'⟩ := hK (R ((c.obj i)⁻¹ * g))
  obtain ⟨j, hj⟩ := exists_not_isZero_point k hc' (hs _).not_isZero
  obtain ⟨n₀, hn₀⟩ := hmark ((c.obj i)⁻¹ * g)
  obtain ⟨u, n, hn, hu, hun⟩ := exists_even_part (θ := 𝟙 _) hD (hm' (c'.obj j)) hn₀
    fun h => hj (h.of_iso (λ_ _).symm)
  obtain ⟨e, he⟩ : ∃ e : MD.tensorObj (R (c.obj i)) (R ((c.obj i)⁻¹ * g)) ⟶ R g,
      Bicategory.IsEquivalence e := by
    have h := hp (c.obj i) ((c.obj i)⁻¹ * g)
    generalize p (c.obj i) ((c.obj i)⁻¹ * g) = q at h
    revert q
    rw [mul_inv_cancel_left]
    exact fun q hq => ⟨q, hq⟩
  obtain ⟨κ₀, hκ₀, heκ⟩ := exists_isInvolutive_of_isEquivalence he hκ
  obtain ⟨ε, hε⟩ := exists_cellsPaste U.braiding.monoidality U.braiding.monoidality l n
  have : Simple (𝟙 (MD.tensorObj (R (c.obj i)) (R ((c.obj i)⁻¹ * g)))) :=
    Reduction.simple_id_of_equivalent ⟨e, he⟩
  have key {b : Z} {w : K.obj b ⟶ R (c.obj i)} {l' : CellAt U.braiding.app U.braiding.app s _}
      {ε' : CellAt U.braiding.app U.braiding.app s _} (hw : ¬ IsZero w)
      (hwl : CellsCommute U.braiding.squares U.braiding.squares w (m b) l')
      (hε' : CellsPaste U.braiding.monoidality U.braiding.monoidality l' n ε') (h : κ₀ = ε') :
      ∃ (b : Z) (x : K.obj b ⟶ R g), ¬ IsZero x ∧
        CellsCommute U.braiding.squares U.braiding.squares x (m b) κ := by
    subst h
    let E := Bicategory.Equivalence.appEquivalence K.χ (b, c'.obj j)
    exact ⟨_, _, fun h0 => not_isZero_tensorHom hD (Simple.not_isZero _) hw
      (fun h => hu (isZero_comp_right k _ h)) (isZero_of_comp_isEquivalence k he
        (isZero_of_isEquivalence_comp k (e := K.χ.inv.app (b, c'.obj j))
          ⟨E.hom, ⟨E.counit.symm⟩, ⟨E.unit.symm⟩⟩ h0)), exists_comp_tensorHom hm hε' hwl hun heκ⟩
  have : Simple (𝟙 (MD.tensorObj MD.tensorUnit.unit (MD.tensorObj (R (c.obj i))
      (R ((c.obj i)⁻¹ * g))))) :=
    Reduction.simple_id_of_equivalent ⟨_, isEquivalence_lApp _ _⟩
  rcases eq_or_eq_neg_of_isInvolutive hD.isLinear
      (SemisimpleAbelian.exists_smul_id_of_division k
        (fun _ => (eq_or_ne _ 0).imp_right (hM.isFiniteSemisimple _ _).isIso_of_ne_zero)
        ((hM.isFiniteSemisimple _ _).2.1 _ _)) (hl.paste hn hε) hκ₀ with h | h
  · exact key (fun h' => hv (isZero_comp_right k θ h')) hvl hε h
  · exact key hv (CellsCommute.comp (X := unitBraided U) (X' := unitBraided U) hθ
      (hvl.neg (k := k))) (hε.neg_left hD.isLinear) h

end FurtherProofs.EmergentFermions

end
