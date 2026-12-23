import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.AdjunctionRetract
import Mathlib.CategoryTheory.Retract

/-!
# Retracts of compact objects

An object that is a retract, in the homotopy category, of a `κ`-compact object is `κ`-compact:
composing with the two halves of the retraction makes the arrows out of it a retract up to
homotopy, over their targets, of those out of the compact object.

See more: Lurie, *Higher topos theory*, Corollary 5.3.4.15 and Remark 5.3.4.16.

## Main results

* `InfinityCat.exists_comma_retract`: the retract of comma objects.
* `InfinityCat.isCardinalCompact_of_retract`: retracts of compact objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MapEdge

variable {D : SSet.{u}} [Quasicategory D] {x b : D _⦋0⦌}

/-- A retraction gives classes of constant homotopies that compose to the identity. -/
theorem exists_constCls_retract
    (r : Retract (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) x)
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) b)) :
    ∃ (i : Edge x b) (p : Edge b x), ∀ T : SSet.{u}, constCls T i ≫ constCls T p = 𝟙 _ := by
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq r.i
  obtain ⟨p, hp⟩ := TwoCells.exists_homMk_eq r.r
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i p (Edge.id x)).2 (by
    rw [hi, hp, r.retract]
    exact (Truncated.HomotopyCategory.homMk_id _).symm)
  exact ⟨i, p, fun T => (constCls_comp s).trans (constCls_id T x)⟩

/-- The arrows out of a retract are a retract up to homotopy, over their targets, of the arrows
out of the object. -/
theorem exists_comma_retract {i : Edge x b} {p : Edge b x}
    (hip : ∀ T : SSet.{u}, constCls T i ≫ constCls T p = 𝟙 _) :
    ∃ (Φ : comma (SSet.const (X := Δ[0]) x) (𝟙 D) ⟶ comma (SSet.const (X := Δ[0]) b) (𝟙 D))
      (Ψ : comma (SSet.const (X := Δ[0]) b) (𝟙 D) ⟶ comma (SSet.const (X := Δ[0]) x) (𝟙 D))
      (H : comma (SSet.const (X := Δ[0]) x) (𝟙 D) ⊗ Δ[1] ⟶
        comma (SSet.const (X := Δ[0]) x) (𝟙 D)),
      Φ ≫ comma.toProd _ _ = comma.toProd _ _ ∧ Ψ ≫ comma.toProd _ _ = comma.toProd _ _ ∧
        ι₀ ≫ H = Φ ≫ Ψ ∧ ι₁ ≫ H = 𝟙 _ ∧
          H ≫ comma.toProd _ _ = fst _ _ ≫ comma.toProd _ _ := by
  let A := comma (SSet.const (X := Δ[0]) x) (𝟙 D)
  let M := comma (SSet.const (X := Δ[0]) b) (𝟙 D)
  let πA : A ⟶ D := comma.toProd _ _ ≫ snd _ _
  let πM : M ⟶ D := comma.toProd _ _ ≫ snd _ _
  let τA : A ⊗ Δ[1] ⟶ D := commaCylinder (𝟙 A)
  let τM : M ⊗ Δ[1] ⟶ D := commaCylinder (𝟙 M)
  have τA₀ : ι₀ ≫ τA = SSet.const x := by simp [τA, ι₀_commaCylinder, A]
  have τA₁ : ι₁ ≫ τA = πA := by simp [τA, πA, ι₁_commaCylinder, A]
  have τM₀ : ι₀ ≫ τM = SSet.const b := by simp [τM, ι₀_commaCylinder, M]
  have τM₁ : ι₁ ≫ τM = πM := by simp [τM, πM, ι₁_commaCylinder, M]
  obtain ⟨h, h₀, h₁, hh⟩ := exists_cls_eq (constCls A p ≫ cls τA τA₀ τA₁)
  obtain ⟨k, k₀, k₁, hk⟩ := exists_cls_eq (constCls M i ≫ cls τM τM₀ τM₁)
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_commaCylinder_eq (p := SSet.const (X := Δ[0]) b) (q := 𝟙 D)
    (comma.toProd (SSet.const (X := Δ[0]) x) (𝟙 D)) h
    (by rw [h₀]; simp only [comp_const]) (by rw [h₁]; simp only [πA, Category.comp_id])
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_commaCylinder_eq (p := SSet.const (X := Δ[0]) x) (q := 𝟙 D)
    (comma.toProd (SSet.const (X := Δ[0]) b) (𝟙 D)) k
    (by rw [k₀]; simp only [comp_const]) (by rw [k₁]; simp only [πM, Category.comp_id])
  have hΦπ : Φ ≫ πM = πA := by simp only [πA, πM, reassoc_of% hΦ]
  have hΦτ : (Φ ▷ Δ[1]) ≫ τM = h := by rw [← commaCylinder_comp, Category.comp_id, hΦc]
  have ec : commaCylinder (Φ ≫ Ψ) = (Φ ▷ Δ[1]) ≫ k := by rw [commaCylinder_comp, hΨc]
  have hcls : cls (commaCylinder (Φ ≫ Ψ))
        (by rw [ec, ι₀_comp_assoc, k₀, comp_const] : _ = SSet.const x)
        (by rw [ec, ι₁_comp_assoc, k₁, hΦπ] : _ = πA) = cls (commaCylinder (𝟙 A)) τA₀ τA₁ := by
    refine Eq.trans ?_ (Category.id_comp (cls τA τA₀ τA₁))
    rw [← hip A, Category.assoc, ← hh]
    obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 (cls_comp_precomp Φ hk.symm)
    exact ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ,
      s₂.trans (by rw [constEdge, constEdge, whiskerRight_snd_assoc]),
      s₀.trans hΦτ, s₁.trans ec.symm⟩).symm
  obtain ⟨H, H₀, H₁, Hπ⟩ := MapEdge.exists_commaHomotopy (Φ ≫ Ψ) (𝟙 A)
    (by rw [Category.assoc, hΨ, hΦ, Category.id_comp]) hcls
  exact ⟨Φ, Ψ, H, hΦ, hΨ, H₀, H₁, by rw [Hπ, Category.assoc, hΨ, hΦ]⟩

/-- A retract in the homotopy category of a `κ`-compact object is `κ`-compact. -/
theorem isCardinalCompact_of_retract
    (r : Retract (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) x)
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) b))
    {κ : Cardinal.{w}} (hb : SSet.IsCardinalCompact.{w} κ b) : SSet.IsCardinalCompact.{w} κ x := by
  obtain ⟨i, p, hip⟩ := exists_constCls_retract r
  obtain ⟨Φ, Ψ, H, hΦ, hΨ, H₀, H₁, hH⟩ := exists_comma_retract hip
  intro K hK q c hfil hcol
  obtain ⟨rA, hA⟩ := exists_isPullback_comma_precomp
    (SSet.const (X := Δ[0]) x) (𝟙 D) (coconeHomotopy c) (Category.comp_id _)
  obtain ⟨rM, hM⟩ := exists_isPullback_comma_precomp
    (SSet.const (X := Δ[0]) b) (𝟙 D) (coconeHomotopy c) (Category.comp_id _)
  exact isWeakEquivalence_fst_of_retract_over hA hM _ Φ hΦ Ψ hΨ H H₀ H₁ hH (hb K hK q c hfil hcol)

end InfinityCat
