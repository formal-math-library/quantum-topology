import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Homotopy fibre products of pullback squares

A levelwise homotopy fibre product of strict pullback squares of simplicial sets is a strict
pullback square.

## Main results

* `HigherCat.hoPullback.isPullback_map`: the statement.
* `HigherCat.hoPullback.exists_lift_of_isPullback`: two maps to homotopy fibre products with one
  image have a common lift, with a given second component.
-/

universe u

open CategoryTheory Simplicial Limits

namespace HigherCat

variable {X X₁ X₂ X₀ Y Y₁ Y₂ Y₀ Z Z₁ Z₂ Z₀ K : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
  {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} {f₀ : X₀ ⟶ Z₀} {g₀ : Y₀ ⟶ Z₀}
  {pX : X ⟶ X₁} {qX : X ⟶ X₂} {aX : X₁ ⟶ X₀} {bX : X₂ ⟶ X₀}
  {pY : Y ⟶ Y₁} {qY : Y ⟶ Y₂} {aY : Y₁ ⟶ Y₀} {bY : Y₂ ⟶ Y₀}
  {pZ : Z ⟶ Z₁} {qZ : Z ⟶ Z₂} {aZ : Z₁ ⟶ Z₀} {bZ : Z₂ ⟶ Z₀}
  (hpf : f ≫ pZ = pX ≫ f₁) (hpg : g ≫ pZ = pY ≫ g₁) (hqf : f ≫ qZ = qX ≫ f₂)
  (hqg : g ≫ qZ = qY ≫ g₂) (haf : f₁ ≫ aZ = aX ≫ f₀) (hag : g₁ ≫ aZ = aY ≫ g₀)
  (hbf : f₂ ≫ bZ = bX ≫ f₀) (hbg : g₂ ≫ bZ = bY ≫ g₀)
  (hX : IsPullback pX qX aX bX) (hZ : IsPullback pZ qZ aZ bZ)

include haf hag hbf hbg hX hZ in
/-- Two maps to homotopy fibre products with one image, and a common lift of their second
components, have a common lift. -/
theorem hoPullback.exists_lift_of_isPullback (r₁ : K ⟶ hoPullback f₁ g₁) (r₂ : K ⟶ hoPullback f₂ g₂)
    (h : r₁ ≫ hoPullback.map aX aY aZ haf hag = r₂ ≫ hoPullback.map bX bY bZ hbf hbg)
    (y : K ⟶ Y) (h₁ : y ≫ pY = r₁ ≫ hoPullback.snd f₁ g₁)
    (h₂ : y ≫ qY = r₂ ≫ hoPullback.snd f₂ g₂) :
    ∃ r : K ⟶ hoPullback f g, r ≫ hoPullback.map pX pY pZ hpf hpg = r₁ ∧
      r ≫ hoPullback.map qX qY qZ hqf hqg = r₂ ∧ r ≫ hoPullback.snd f g = y := by
  have w : (r₁ ≫ hoPullback.fst f₁ g₁) ≫ aX = (r₂ ≫ hoPullback.fst f₂ g₂) ≫ bX := by
    simpa using congrArg (· ≫ hoPullback.fst f₀ g₀) h
  have w' : (r₁ ≫ hoPullback.path f₁ g₁) ≫ (ihom Δ[1]).map aZ =
      (r₂ ≫ hoPullback.path f₂ g₂) ≫ (ihom Δ[1]).map bZ := by
    simpa using congrArg (· ≫ hoPullback.path f₀ g₀) h
  have hP := hZ.map (ihom (Δ[1] : SSet.{u}))
  refine ⟨hoPullback.mk (hX.lift _ _ w) y (hP.lift _ _ w') ?_ ?_, ?_, ?_, hoPullback.mk_snd ..⟩
  · refine hZ.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hpf, hX.lift_fst_assoc, ← pathSpace.map_ev,
        hP.lift_fst_assoc, Category.assoc, Category.assoc, hoPullback.condition₀]
    · rw [Category.assoc, Category.assoc, hqf, hX.lift_snd_assoc, ← pathSpace.map_ev,
        hP.lift_snd_assoc, Category.assoc, Category.assoc, hoPullback.condition₀]
  · refine hZ.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hpg, reassoc_of% h₁, ← pathSpace.map_ev,
        hP.lift_fst_assoc, Category.assoc, hoPullback.condition₁]
    · rw [Category.assoc, Category.assoc, hqg, reassoc_of% h₂, ← pathSpace.map_ev,
        hP.lift_snd_assoc, Category.assoc, hoPullback.condition₁]
  · exact hoPullback.hom_ext (by simp) (by simp [h₁]) (by simp)
  · exact hoPullback.hom_ext (by simp) (by simp [h₂]) (by simp)

include hX hZ in
/-- **Homotopy fibre products preserve pullback squares.** -/
theorem hoPullback.isPullback_map (hY : IsPullback pY qY aY bY) :
    IsPullback (hoPullback.map pX pY pZ hpf hpg) (hoPullback.map qX qY qZ hqf hqg)
      (hoPullback.map aX aY aZ haf hag) (hoPullback.map bX bY bZ hbf hbg) := by
  have hP := hZ.map (ihom (Δ[1] : SSet.{u}))
  have hw : hoPullback.map pX pY pZ hpf hpg ≫ hoPullback.map aX aY aZ haf hag =
      hoPullback.map qX qY qZ hqf hqg ≫ hoPullback.map bX bY bZ hbf hbg :=
    hoPullback.hom_ext (by simp [hX.w]) (by simp [hY.w])
      (by simp [← Functor.map_comp, hZ.w])
  have key : ∀ {L : SSet.{u}} (r₁ : L ⟶ hoPullback f₁ g₁) (r₂ : L ⟶ hoPullback f₂ g₂),
      r₁ ≫ hoPullback.map aX aY aZ haf hag = r₂ ≫ hoPullback.map bX bY bZ hbf hbg →
      ∃! r : L ⟶ hoPullback f g, r ≫ hoPullback.map pX pY pZ hpf hpg = r₁ ∧
        r ≫ hoPullback.map qX qY qZ hqf hqg = r₂ := by
    intro L r₁ r₂ h
    have w : (r₁ ≫ hoPullback.snd f₁ g₁) ≫ aY = (r₂ ≫ hoPullback.snd f₂ g₂) ≫ bY := by
      simpa using congrArg (· ≫ hoPullback.snd f₀ g₀) h
    obtain ⟨r, e₁, e₂, -⟩ := hoPullback.exists_lift_of_isPullback hpf hpg hqf hqg haf hag hbf hbg
      hX hZ r₁ r₂ h (hY.lift _ _ w) (hY.lift_fst _ _ w) (hY.lift_snd _ _ w)
    refine ⟨r, ⟨e₁, e₂⟩, fun r' e' ↦ hoPullback.hom_ext ?_ ?_ ?_⟩
    · refine hX.hom_ext ?_ ?_
      · simpa using congrArg (· ≫ hoPullback.fst f₁ g₁) (e'.1.trans e₁.symm)
      · simpa using congrArg (· ≫ hoPullback.fst f₂ g₂) (e'.2.trans e₂.symm)
    · refine hY.hom_ext ?_ ?_
      · simpa using congrArg (· ≫ hoPullback.snd f₁ g₁) (e'.1.trans e₁.symm)
      · simpa using congrArg (· ≫ hoPullback.snd f₂ g₂) (e'.2.trans e₂.symm)
    · refine hP.hom_ext ?_ ?_
      · simpa using congrArg (· ≫ hoPullback.path f₁ g₁) (e'.1.trans e₁.symm)
      · simpa using congrArg (· ≫ hoPullback.path f₂ g₂) (e'.2.trans e₂.symm)
  exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (key s.fst s.snd s.condition).choose)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.1.1)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.1.2)
    (fun s m e₁ e₂ ↦ (key s.fst s.snd s.condition).choose_spec.2 m ⟨e₁, e₂⟩)⟩⟩

end HigherCat
