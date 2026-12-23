import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Straightening.Homotopy

/-!
# Equivalences over a base of coCartesian fibrations

Between coCartesian fibrations over any simplicial set, a natural equivalence over the base is a
homotopy over a constant homotopy with coCartesian components.  So natural equivalence over the
base is symmetric and transitive, naturally equivalent maps send the same edges to coCartesian
edges, and an equivalence over the base, like each of its inverses, preserves coCartesian edges.

## Main results

* `InfinityCat.CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy`
* `InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm`,
  `InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans`
* `InfinityCat.CatTransfer.exists_inverse_preserving`: an equivalence over the base and an
  inverse of it preserve coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet (yonedaEquiv yonedaEquiv_comp)

namespace InfinityCat.CatTransfer

open Straightening (IsVerticalHomotopy)

variable {X Y S C : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {F G H : C ⟶ Y}

/-- The components of a vertical homotopy are invertible. -/
theorem isInvertibleTransformation_of_isVerticalHomotopy [InnerFibration q] {b : C ⟶ S}
    {h : C ⊗ Δ[1] ⟶ Y} (hh : IsVerticalHomotopy q b h) : IsInvertibleTransformation h := by
  intro k
  obtain ⟨I⟩ := (hh.component k).invStruct_of_degenerate (s := b.app _ k) (by
    rw [← yonedaEquiv_comp, Category.assoc, hh.comp_eq]
    exact component_fst_comp b k)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- For a coCartesian fibration, natural equivalence over the base is the existence of a vertical
homotopy. -/
theorem areNaturallyEquivalentOver_iff_isVerticalHomotopy (hq : IsCoCartesianFibration q) :
    AreNaturallyEquivalentOver q F G ↔
      ∃ h, IsVerticalHomotopy q (F ≫ q) h ∧ ι₀ ≫ h = F ∧ ι₁ ≫ h = G := by
  have := hq.1
  constructor
  · intro hFG
    obtain ⟨h, h₀, h₁, hhq, hh⟩ := hFG.exists_invertibleTransformation
    exact ⟨h, ⟨hhq, fun k => Straightening.isCoCartesianEdge_of_vertical_invertible hq
      (Edge.mk' (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) (hh k)
      (app_component_eq hhq k)⟩, h₀, h₁⟩
  · rintro ⟨h, hh, h₀, h₁⟩
    exact areNaturallyEquivalentOver_of_transformation h h₀ h₁ hh.comp_eq
      (isInvertibleTransformation_of_isVerticalHomotopy hh)

/-- Naturally equivalent maps lie over the same map to the base. -/
theorem comp_eq_of_areNaturallyEquivalentOver (hFG : AreNaturallyEquivalentOver q F G) :
    G ≫ q = F ≫ q := by
  obtain ⟨-, h, -, h₁, hh, -⟩ := hFG
  rw [← h₁, Category.assoc, hh, ι₁_fst_assoc]

/-- Natural equivalence over the base of an inner fibration is reflexive. -/
theorem areNaturallyEquivalentOver_rfl [InnerFibration q] (F : C ⟶ Y) :
    AreNaturallyEquivalentOver q F F :=
  areNaturallyEquivalentOver_of_transformation (fst C Δ[1] ≫ F) (by rw [ι₀_fst_assoc])
    (by rw [ι₁_fst_assoc])
    (Category.assoc _ _ _) fun k =>
      isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ k)) (component_fst_comp F k).symm
        (isInvertibleEdge_id (F.app _ k))

/-- A constant homotopy is vertical. -/
theorem isVerticalHomotopy_const (hq : IsCoCartesianFibration q) (F : C ⟶ Y) :
    IsVerticalHomotopy q (F ≫ q) (fst C Δ[1] ≫ F) where
  comp_eq := Category.assoc _ _ _
  component k := by
    rw [component_fst_comp]
    exact Straightening.isCoCartesianEdge_degenerateEdge hq _

/-- Two vertical homotopies with the same end give a natural equivalence of their beginnings. -/
theorem areNaturallyEquivalentOver_of_common_end (hq : IsCoCartesianFibration q) {b : C ⟶ S}
    {h h' : C ⊗ Δ[1] ⟶ Y} (hh : IsVerticalHomotopy q b h) (hh' : IsVerticalHomotopy q b h')
    (he : ι₁ ≫ h = ι₁ ≫ h') : AreNaturallyEquivalentOver q (ι₀ ≫ h) (ι₀ ≫ h') := by
  let R : (((⊥ : C.Subcomplex) : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y :=
    { app := fun Δ => ↾fun z => z.1.1.2.elim
      naturality := fun Δ Δ' f => by ext z; exact z.1.1.2.elim }
  obtain ⟨G, -, -, h₀, h₁, -, hG⟩ := Straightening.exists_square hq ⊥ hh hh' he R
    ⟨by ext Δ z; exact z.1.1.2.elim, fun z => z.1.2.elim⟩ (by ext Δ z; exact z.1.2.elim)
    (by ext Δ z; exact z.1.2.elim) (by ext Δ z; exact z.1.2.elim)
  refine (areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨ι₀ ≫ G, by rwa [hh.ι₀_comp], ?_, ?_⟩
  · rw [← h₀, ι₀_comp_assoc]
  · rw [← h₁, ι₀_comp_assoc]

/-- Natural equivalence over the base of a coCartesian fibration is symmetric. -/
theorem areNaturallyEquivalentOver_symm (hq : IsCoCartesianFibration q)
    (hFG : AreNaturallyEquivalentOver q F G) : AreNaturallyEquivalentOver q G F := by
  have hb := comp_eq_of_areNaturallyEquivalentOver hFG
  obtain ⟨h, hh, h₀, h₁⟩ := (areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 hFG
  have := areNaturallyEquivalentOver_of_common_end hq (isVerticalHomotopy_const hq G) (hb ▸ hh)
    (by rw [ι₁_fst_assoc, h₁])
  rwa [ι₀_fst_assoc, h₀] at this

/-- Natural equivalence over the base of a coCartesian fibration is transitive. -/
theorem areNaturallyEquivalentOver_trans (hq : IsCoCartesianFibration q)
    (hFG : AreNaturallyEquivalentOver q F G) (hGH : AreNaturallyEquivalentOver q G H) :
    AreNaturallyEquivalentOver q F H := by
  have hb := comp_eq_of_areNaturallyEquivalentOver hFG
  have hb' := comp_eq_of_areNaturallyEquivalentOver hGH
  obtain ⟨h, hh, h₀, h₁⟩ := (areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 hFG
  obtain ⟨h', hh', h₀', h₁'⟩ := (areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1
    (areNaturallyEquivalentOver_symm hq hGH)
  rw [hb'.trans hb] at hh'
  have := areNaturallyEquivalentOver_of_common_end hq hh hh' (h₁.trans h₁'.symm)
  rwa [h₀, h₀'] at this

/-- Naturally equivalent maps stay so after precomposition. -/
theorem areNaturallyEquivalentOver_comp_left {B : SSet.{u}} (φ : B ⟶ C)
    (hFG : AreNaturallyEquivalentOver q F G) :
    AreNaturallyEquivalentOver q (φ ≫ F) (φ ≫ G) := by
  have := hFG.innerFibration
  obtain ⟨h, h₀, h₁, hhq, hh⟩ := hFG.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (φ ▷ Δ[1] ≫ h)
    (by rw [ι₀_comp_assoc, h₀]) (by rw [ι₁_comp_assoc, h₁])
    (by rw [Category.assoc, hhq, whiskerRight_fst_assoc, Category.assoc]) fun k => ?_
  refine isInvertibleEdge_of_edge_eq ?_ (hh (φ.app _ k))
  refine congrArg yonedaEquiv ?_
  rw [lift_whiskerRight_assoc, const_comp]

/-- Naturally equivalent maps stay so after composition with a map over the base. -/
theorem areNaturallyEquivalentOver_comp_right {Z : SSet.{u}} {r : Z ⟶ S} [InnerFibration r]
    (φ : Y ⟶ Z) (hφ : φ ≫ r = q) (hFG : AreNaturallyEquivalentOver q F G) :
    AreNaturallyEquivalentOver r (F ≫ φ) (G ≫ φ) := by
  obtain ⟨h, h₀, h₁, hhq, hh⟩ := hFG.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (h ≫ φ) (by rw [reassoc_of% h₀])
    (by rw [reassoc_of% h₁]) (by rw [Category.assoc, hφ, hhq, Category.assoc, hφ]) fun k => ?_
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map φ) (yonedaEquiv_comp _ _).symm
    ((hh k).map φ)

/-- An inner fibration is equivalent over its base to itself by the identity. -/
theorem isEquivalenceOver_refl (q : Y ⟶ S) [InnerFibration q] : IsEquivalenceOver q q (𝟙 Y) :=
  ⟨Category.id_comp q, 𝟙 Y, Category.id_comp q,
    by simpa using areNaturallyEquivalentOver_rfl (q := q) (𝟙 Y),
    by simpa using areNaturallyEquivalentOver_rfl (q := q) (𝟙 Y)⟩

/-- Naturally equivalent maps send the same edges to coCartesian edges. -/
theorem isCoCartesianEdge_app_iff (hq : IsCoCartesianFibration q)
    (hFG : AreNaturallyEquivalentOver q F G) (a : C _⦋1⦌) :
    IsCoCartesianEdge q (F.app _ a) ↔ IsCoCartesianEdge q (G.app _ a) := by
  obtain ⟨h, hh, rfl, rfl⟩ := (areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 hFG
  exact Straightening.isCoCartesianEdge_iff_of_verticalHomotopy hq h _ hh.comp_eq hh.component a

/-- A map over the base with a left inverse up to natural equivalence over it reflects
coCartesian edges. -/
theorem isCoCartesianEdge_of_app (hq : IsCoCartesianFibration q) {e : X ⟶ Y} (he : e ≫ q = p)
    {g : Y ⟶ X} (hg : g ≫ p = q) (hge : AreNaturallyEquivalentOver q (g ≫ e) (𝟙 Y))
    {v : Y _⦋1⦌} (hv : IsCoCartesianEdge p (g.app _ v)) : IsCoCartesianEdge q v := by
  intro n σ₀ τ w hd
  obtain ⟨σ, hσ, hσp⟩ := hv n (σ₀ ≫ g) τ (by rw [Category.assoc, hg, w])
    (congrArg (g.app _) hd)
  obtain ⟨h, hh, h₀, h₁⟩ := (areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 hge
  have hσeq : (σ ≫ e) ≫ q = τ := by rw [Category.assoc, he, hσp]
  obtain ⟨G, hG, hGi, hG₀⟩ := IsVerticalHomotopy.extend_zero hq Λ[n + 2, 0].ι (σ ≫ e)
    (σ₀ ▷ Δ[1] ≫ h) (by
      have := hh.whiskerRight σ₀
      rwa [show σ₀ ≫ (g ≫ e) ≫ q = Λ[n + 2, 0].ι ≫ (σ ≫ e) ≫ q from by
        rw [hσeq, ← w, Category.assoc, he, hg]] at this)
    (by rw [ι₀_comp_assoc, h₀, ← Category.assoc, ← Category.assoc, hσ])
  refine ⟨ι₁ ≫ G, ?_, by rw [hG.ι₁_comp, hσeq]⟩
  rw [← ι₁_comp_assoc, hGi, ι₁_comp_assoc, h₁, Category.comp_id]

/-- **An equivalence over the base between coCartesian fibrations has an inverse over it, and
both preserve coCartesian edges.** -/
theorem exists_inverse_preserving (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    {e : X ⟶ Y} (h : IsEquivalenceOver p q e) :
    e ≫ q = p ∧ (∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (e.app _ a)) ∧
      ∃ g : Y ⟶ X, g ≫ p = q ∧ (∀ a, IsCoCartesianEdge q a → IsCoCartesianEdge p (g.app _ a)) ∧
        AreNaturallyEquivalentOver p (𝟙 X) (e ≫ g) ∧
        AreNaturallyEquivalentOver q (g ≫ e) (𝟙 Y) := by
  obtain ⟨he, g, hg, hX, hY⟩ := h
  refine ⟨he, fun a ha => isCoCartesianEdge_of_app hq he hg hY
    ((isCoCartesianEdge_app_iff hp hX a).1 ha), g, hg, fun a ha => ?_, hX, hY⟩
  exact isCoCartesianEdge_of_app hp hg he (areNaturallyEquivalentOver_symm hp hX)
    ((isCoCartesianEdge_app_iff hq hY a).2 ha)

end InfinityCat.CatTransfer
