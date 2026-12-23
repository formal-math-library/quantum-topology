import Canon.Lemmas.InfinityCat.UnderObjectsCorrespondence

/-!
# Final objects under a vertex in a pullback

Let `P` be the pullback of a left fibration `L ⟶ S` and a map `A ⟶ S` with a final vertex over
every vertex of `S`.  Under every vertex of `P`, each object under its image lifts to one that is
final over the objects under the image.

## Main results

* `InfinityCat.underObjects.exists_isFinalOver_of_isPullback`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.underObjects

variable {S L A P : SSet.{u}} {l : L ⟶ S} {q : A ⟶ S} {p₁ : P ⟶ L} {p₂ : P ⟶ A}

/-- Composition with a left fibration is a trivial fibration of objects under a vertex and under
a vertex equal to its image. -/
theorem trivialFibrations_postcompTo (hl : leftFibrations l) {e : L _⦋0⦌} {c : S _⦋0⦌}
    (he : l.app _ e = c) : trivialFibrations (postcompTo l he) := by
  subst he
  exact trivialFibrations_postcomp hl e

/-- An arrow from a vertex lifts to one that ends at a vertex final over the base. -/
theorem exists_lift_isFinalOver (hq : ∀ d, ∃ a, q.app _ a = d ∧ IsFinalOver q a) {e : A _⦋0⦌}
    {c : S _⦋0⦌} (he : q.app _ e = c) (y : (underObjects (𝟙 S) c) _⦋0⦌) :
    ∃ w, (postcompTo q he).app _ w = y ∧ IsFinalOver q ((base (𝟙 A) e).app _ w) := by
  obtain ⟨a, ha, hfin⟩ := hq ((base (𝟙 S) c).app _ y)
  let ŷ : (Δ[0] : SSet.{u}) ⟶ underObjects (𝟙 S) c := SSet.const y
  let em : ∀ X : SSet.{u}, ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X := fun X ↦
    { app := fun n ↦ ↾fun z ↦ z.1.2.elim
      naturality := fun n m g ↦ by ext z; exact z.1.2.elim }
  obtain ⟨F, -, hF₀, hF₁, hFq⟩ := IsFinalOver.exists_cylinder_lift (π := q)
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (em A) (g₀ := SSet.const e) (g₁ := SSet.const a)
    (by ext n z; exact z.2.elim) (by ext n z; exact z.2.elim) (homotopy ŷ)
    (by ext n z; exact z.1.2.elim) (by rw [const_comp, he, (homotopy_ends ŷ).1])
    (by rw [(homotopy_ends ŷ).2, Category.comp_id, const_comp, ha, const_comp])
    fun k d _ => by
      refine Eq.mpr (congrArg (IsFinalOver q) ?_) hfin
      change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, A.map_id]
      rfl
  let ŵ := mk (SSet.const a) F hF₀ (hF₁.trans (Category.comp_id _).symm)
  refine ⟨SSet.yonedaEquiv ŵ, ?_, ?_⟩
  · have h : ŵ ≫ postcompTo q he = ŷ := by
      refine hom_ext ?_ ?_
      · rw [comp_postcompTo_base, mk_base, const_comp, ha, const_comp]
      · rw [homotopy_comp_postcompTo, homotopy_mk, hFq]
    rw [← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, mk_base, SSet.yonedaEquiv_const]
    exact hfin

/-- **Final objects under a vertex of a pullback.** -/
theorem exists_isFinalOver_of_isPullback (sq : IsPullback p₁ p₂ l q) (hl : leftFibrations l)
    (hq : ∀ d, ∃ a, q.app _ a = d ∧ IsFinalOver q a) {z : P _⦋0⦌} {c : S _⦋0⦌}
    (hc : (p₂ ≫ q).app _ z = c) (y : (underObjects (𝟙 S) c) _⦋0⦌) :
    ∃ w, (postcompTo (p₂ ≫ q) hc).app _ w = y ∧ IsFinalOver (postcompTo (p₂ ≫ q) hc) w := by
  have hL : l.app _ (p₁.app _ z) = c :=
    (congrArg (fun φ : P ⟶ S => φ.app (op ⦋0⦌) z) sq.w).trans hc
  have hA : q.app _ (p₂.app _ z) = c := hc
  obtain ⟨wA, hwA, hfin⟩ := exists_lift_isFinalOver hq hA y
  have htriv := trivialFibrations_postcompTo hl hL
  have lift₁ : ∀ {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (f : X ⟶ underObjects (𝟙 L) (p₁.app _ z))
      (g : Y ⟶ underObjects (𝟙 S) c), f ≫ postcompTo l hL = i ≫ g →
      ∃ h, i ≫ h = f ∧ h ≫ postcompTo l hL = g := fun i _ f g w => by
    have := htriv i (inferInstanceAs (Mono i))
    have sqh : CommSq f i (postcompTo l hL) g := ⟨w⟩
    exact ⟨sqh.lift, sqh.fac_left, sqh.fac_right⟩
  have pair : ∀ {T : SSet.{u}} (a₁ : T ⟶ underObjects (𝟙 L) (p₁.app _ z))
      (a₂ : T ⟶ underObjects (𝟙 A) (p₂.app _ z)),
      a₁ ≫ postcompTo l hL = a₂ ≫ postcompTo q hA →
      ∃ a : T ⟶ underObjects (𝟙 P) z, a ≫ postcompTo p₁ rfl = a₁ ∧ a ≫ postcompTo p₂ rfl = a₂ ∧
        a ≫ postcompTo (p₂ ≫ q) hc = a₂ ≫ postcompTo q hA := fun {T} a₁ a₂ w => by
    have hb : (a₁ ≫ base _ _) ≫ l = (a₂ ≫ base _ _) ≫ q := by
      rw [← comp_postcompTo_base hL, w, comp_postcompTo_base]
    have hh : homotopy a₁ ≫ l = homotopy a₂ ≫ q := by
      rw [← homotopy_comp_postcompTo hL, w, homotopy_comp_postcompTo]
    let a := mk (c := z) (sq.lift _ _ hb) (sq.lift _ _ hh)
      (sq.hom_ext
        (by rw [Category.assoc, sq.lift_fst, (homotopy_ends a₁).1, const_comp])
        (by rw [Category.assoc, sq.lift_snd, (homotopy_ends a₂).1, const_comp]))
      (sq.hom_ext
        (by rw [Category.assoc, sq.lift_fst, (homotopy_ends a₁).2, Category.comp_id,
          Category.comp_id, sq.lift_fst])
        (by rw [Category.assoc, sq.lift_snd, (homotopy_ends a₂).2, Category.comp_id,
          Category.comp_id, sq.lift_snd]))
    refine ⟨a, hom_ext ?_ ?_, hom_ext ?_ ?_, hom_ext ?_ ?_⟩
    · rw [comp_postcompTo_base, mk_base, sq.lift_fst]
    · rw [homotopy_comp_postcompTo, homotopy_mk, sq.lift_fst]
    · rw [comp_postcompTo_base, mk_base, sq.lift_snd]
    · rw [homotopy_comp_postcompTo, homotopy_mk, sq.lift_snd]
    · rw [comp_postcompTo_base, mk_base, comp_postcompTo_base, ← Category.assoc, sq.lift_snd]
    · rw [homotopy_comp_postcompTo, homotopy_mk, homotopy_comp_postcompTo, ← Category.assoc,
        sq.lift_snd]
  obtain ⟨ŵL, -, hŵL⟩ := lift₁ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    { app := fun n ↦ ↾fun x ↦ x.2.elim
      naturality := fun n m g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.2.elim }
    (SSet.const y)
    (by
      refine NatTrans.ext (funext fun n => ?_)
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      exact x.2.elim)
  obtain ⟨ŵ, -, hŵA, hŵ⟩ := pair ŵL (SSet.const wA) (by rw [hŵL, const_comp, hwA])
  rw [const_comp, hwA] at hŵ
  refine ⟨SSet.yonedaEquiv ŵ, ?_, fun n σ τ hστ hσ => ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hŵ, SSet.yonedaEquiv_const]
  have hσ₁ : (σ ≫ postcompTo p₁ rfl) ≫ postcompTo l hL = ∂Δ[n + 1].ι ≫ τ := by
    rw [← hστ, Category.assoc, postcompTo_comp]
    congr 1
    exact hom_ext (by simp [postcompTo, mk_base, sq.w]) (by simp [postcompTo, homotopy_mk, sq.w])
  have hσ₂ : (σ ≫ postcompTo p₂ rfl) ≫ postcompTo q hA = ∂Δ[n + 1].ι ≫ τ := by
    rw [← hστ, Category.assoc, postcompTo_comp]
  obtain ⟨l₁, hl₁, hl₁τ⟩ := lift₁ _ _ _ hσ₁
  obtain ⟨l₂, hl₂, hl₂τ⟩ := isFinalOver_postcompTo hA hfin n _ τ hσ₂ (by
    refine (congrArg ((postcompTo p₂ (rfl : p₂.app _ z = _)).app _) hσ).trans ?_
    rw [← SSet.yonedaEquiv_comp, hŵA, SSet.yonedaEquiv_const])
  obtain ⟨a, ha₁, ha₂, ha⟩ := pair l₁ l₂ (hl₁τ.trans hl₂τ.symm)
  have hi₁ : (∂Δ[n + 1].ι ≫ a) ≫ postcompTo p₁ rfl = σ ≫ postcompTo p₁ rfl := by
    rw [Category.assoc, ha₁, hl₁]
  have hi₂ : (∂Δ[n + 1].ι ≫ a) ≫ postcompTo p₂ rfl = σ ≫ postcompTo p₂ rfl := by
    rw [Category.assoc, ha₂, hl₂]
  refine ⟨a, hom_ext (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_), ha.trans hl₂τ⟩
  · rw [← comp_postcompTo_base (q := p₁) rfl, ← comp_postcompTo_base (q := p₁) rfl, hi₁]
  · rw [← comp_postcompTo_base (q := p₂) rfl, ← comp_postcompTo_base (q := p₂) rfl, hi₂]
  · rw [← homotopy_comp_postcompTo (q := p₁) rfl, ← homotopy_comp_postcompTo (q := p₁) rfl, hi₁]
  · rw [← homotopy_comp_postcompTo (q := p₂) rfl, ← homotopy_comp_postcompTo (q := p₂) rfl, hi₂]

end InfinityCat.underObjects
