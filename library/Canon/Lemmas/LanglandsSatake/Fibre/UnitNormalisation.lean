import Canon.Lemmas.LanglandsSatake.Fibre.FormalAssociativity

/-!
# The pairing with the unit on the left is the product with its lift

By the decomposition the class of an element `x` on a bottom window `(b, c)` of the unit on the
left is the product of the lift of the unit with the class of one `y`, and associativity for two
units makes the assignments compose along the windows.  So it is enough that one step of the upper
level keeps `y`, and then `y = x`.

## Main results

* `LanglandsSatake.PairClasses.isLeftNormalised_of_step`: normalisation from the steps.
* `LanglandsSatake.PairClasses.isLeftProduct_of_moves`: a step from two maps that agree on them.
-/

noncomputable section

universe u w v v'

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake.PairClasses

variable {k : Type u} [CommRing k] {C : Type v'} [Category.{v} C] [MonoidalCategory C]
  {F : C ⥤ ModuleCat.{u} k} (S : PairClasses.{u, w} F)

/-- The class of `x` on the window `(b, c)` of the unit on the left is the product of the lift of
the unit and the class of `y`. -/
def IsLeftProduct (A : C) (b c : ℕ) (x y : F.obj A) : Prop :=
  S.pair (𝟙_ C) A 0 b c (S.bottom (𝟙_ C ⊗ A) c ((F.map (λ_ A).inv).hom x)) =
    S.box (𝟙_ C) A 0 b c (S.lift (𝟙_ C) b c S.unit) (S.bottom A b y)

/-- There is one such `y` for each `x`, and one `x` for each `y`. -/
theorem exists_isLeftProduct (A : C) : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    (∀ x, ∃ y, S.IsLeftProduct A b c x y) ∧
      (∀ x y y', S.IsLeftProduct A b c x y → S.IsLeftProduct A b c x y' → y = y') ∧
      ∀ x x' y, S.IsLeftProduct A b c x y → S.IsLeftProduct A b c x' y → x = x' := by
  obtain ⟨n, h⟩ := S.decomposition (𝟙_ C) A
  refine ⟨n, fun b c hb hc => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h b c hb hc
  have key : ∀ y, S.box (𝟙_ C) A 0 b c (S.lift (𝟙_ C) b c S.unit) (S.bottom A b y) =
      S.tensorClasses (𝟙_ C) A b c (S.unitTmulEquiv _ y) := fun y => by
    simp [unitTmulEquiv_apply]
  refine ⟨fun x => ?_, fun x y y' hy hy' => ?_, fun x x' y hx hx' => ?_⟩
  · have hmem : (S.pair (𝟙_ C) A 0 b c ∘ₗ S.bottom (𝟙_ C ⊗ A) c)
        ((F.map (λ_ A).inv).hom x) ∈ LinearMap.range (S.tensorClasses (𝟙_ C) A b c) :=
      h3.symm ▸ LinearMap.mem_range_self _ _
    obtain ⟨t, ht⟩ := hmem
    obtain ⟨y, rfl⟩ := (S.unitTmulEquiv _).surjective t
    exact ⟨y, ht.symm.trans (key y).symm⟩
  · exact (S.unitTmulEquiv _).injective
      (h2 ((key y).symm.trans ((hy.symm.trans hy').trans (key y'))))
  · exact (F.mapIso (λ_ A).symm).toLinearEquiv.injective (h1 (hx.trans hx'.symm))

/-- **The products compose along the windows**, by associativity for two units. -/
theorem isLeftProduct_comp (A : C) : ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
    ∀ x y y' z, S.IsLeftProduct A c e x y → S.IsLeftProduct A b c y y' →
      S.IsLeftProduct A b e x z → z = y' := by
  obtain ⟨n₁, h₁⟩ := S.pair_assoc (𝟙_ C) (𝟙_ C) A
  obtain ⟨n₂, h₂⟩ := S.pair_lift (𝟙_ C) (𝟙_ C)
  obtain ⟨n₃, h₃⟩ := S.triple_injective (𝟙_ C) (𝟙_ C) A
  obtain ⟨n₄, h₄⟩ := S.lift_spec (𝟙_ C)
  obtain ⟨n₅, h₅⟩ := S.pair_natural (ρ_ (𝟙_ C)).inv (𝟙 A)
  obtain ⟨n₆, h₆⟩ := S.pair_natural (𝟙 (𝟙_ C)) (λ_ A).inv
  obtain ⟨n₇, h₇⟩ := S.lift_natural (ρ_ (𝟙_ C)).inv
  obtain ⟨n₈, h₈⟩ := S.lift_natural (𝟙 (𝟙_ C))
  obtain ⟨m₁, g₁⟩ := S.bottom_natural (𝟙 A)
  obtain ⟨m₂, g₂⟩ := S.bottom_natural (λ_ A).inv
  obtain ⟨m₃, g₃⟩ := S.bottom_natural ((ρ_ (𝟙_ C)).inv ⊗ₘ 𝟙 A)
  obtain ⟨m₄, g₄⟩ := S.bottom_natural (𝟙 (𝟙_ C) ⊗ₘ (λ_ A).inv)
  obtain ⟨m₅, g₅⟩ := S.bottom_natural (α_ (𝟙_ C) (𝟙_ C) A).hom
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈ + m₁ + m₂ + m₃ + m₄ + m₅,
    fun b c e hb hc he x y y' z hxy hyy hxz => ?_⟩
  let w := (F.map ((ρ_ (𝟙_ C)).inv ⊗ₘ 𝟙 A)).hom ((F.map (λ_ A).inv).hom x)
  have hα : (F.map (α_ (𝟙_ C) (𝟙_ C) A).hom).hom w =
      (F.map (𝟙 (𝟙_ C) ⊗ₘ (λ_ A).inv)).hom ((F.map (λ_ A).inv).hom x) := by
    change ((F.map _ ≫ F.map _) ≫ F.map _).hom x = (F.map _ ≫ F.map _).hom x
    simp only [← F.map_comp]
    refine congrArg (fun g => (ModuleCat.Hom.hom (F.map g)) x) ?_
    simp only [tensorHom_id, id_tensorHom]
    monoidal
  have hl : (S.pairL (𝟙_ C) (𝟙_ C) A 0 b c e
        (S.pair (𝟙_ C ⊗ 𝟙_ C) A 0 b e (S.bottom _ e w))) =
      S.tripleClasses (𝟙_ C) (𝟙_ C) A b c e (S.unit ⊗ₜ (S.unit ⊗ₜ z)) := by
    rw [← g₃ e (by omega), h₅ b e (by omega) (by omega), show _ = _ from hxz, S.map₂_box,
      h₇ b e (by omega) (by omega), g₁ b (by omega), S.pairL_box,
      h₂ b c e (by omega) (by omega) (by omega) S.unit S.unit _
        ((h₄ c e (by omega) (by omega) S.unit).trans (by simp)), ← S.box_assoc, F.map_id]
    simp
  have hr : (S.pairR (𝟙_ C) (𝟙_ C) A 0 b c e (S.pair (𝟙_ C) (𝟙_ C ⊗ A) 0 c e
        (S.map (α_ (𝟙_ C) (𝟙_ C) A).hom 0 e (S.bottom _ e w)))) =
      S.tripleClasses (𝟙_ C) (𝟙_ C) A b c e (S.unit ⊗ₜ (S.unit ⊗ₜ y')) := by
    rw [g₅ e (by omega), hα, ← g₄ e (by omega), h₆ c e (by omega) (by omega),
      show _ = _ from hxy, S.map₂_box, h₈ c e (by omega) (by omega), g₂ c (by omega),
      S.pairR_box, show _ = _ from hyy, F.map_id]
    simp
  have h := h₃ b c e (by omega) (by omega) (by omega)
    (hl.symm.trans ((h₁ b c e (by omega) (by omega) (by omega) _).trans hr))
  exact (S.unitTmulEquiv _).injective ((S.unitTmulEquiv _).injective (by
    simpa [unitTmulEquiv_apply] using h))

/-- **Normalisation from the steps**: if raising the upper level by one keeps the products with
the unit on the left, these are the classes themselves. -/
theorem isLeftNormalised_of_step
    (hstep : ∀ A : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∀ x y, S.IsLeftProduct A b c x y → S.IsLeftProduct A b (c + 1) x y) :
    S.IsLeftNormalised := by
  intro A
  obtain ⟨n₁, h₁⟩ := hstep A
  obtain ⟨n₂, h₂⟩ := S.isLeftProduct_comp A
  obtain ⟨n₃, h₃⟩ := S.exists_isLeftProduct A
  obtain ⟨m, hm⟩ : ∃ m, m = n₁ + n₂ + n₃ := ⟨_, rfl⟩
  refine ⟨m + m, fun c e hc he x => ?_⟩
  obtain ⟨y, hy⟩ := (h₃ c e (by omega) (by omega)).1 x
  obtain ⟨y', hy'⟩ := (h₃ m c (by omega) (by omega)).1 y
  have up : ∀ d, c ≤ d → ∀ x y, S.IsLeftProduct A m c x y → S.IsLeftProduct A m d x y := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ d hd ih => exact fun x y h => h₁ m d (by omega) (by omega) x y (ih x y h)
  obtain ⟨z, hz⟩ := (h₃ m c (by omega) (by omega)).1 x
  obtain rfl := h₂ m c e (by omega) (by omega) (by omega) x y y' z hy hy'
    (up e (by omega) x z hz)
  obtain rfl := (h₃ m c (by omega) (by omega)).2.2 x y _ hz hy'
  exact hy

/-- A step keeps the products when two maps out of the classes at the two windows agree on the
classes of the unit on the left and on the products, and the lower one separates the products. -/
theorem isLeftProduct_of_moves {A : C} {b c : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (L : S.cl₂ (𝟙_ C) A 0 b (c + 1) →ₗ[k] M) (R : S.cl₂ (𝟙_ C) A 0 b c →ₗ[k] M)
    (hpair : ∀ x, L (S.pair (𝟙_ C) A 0 b (c + 1)
        (S.bottom (𝟙_ C ⊗ A) (c + 1) ((F.map (λ_ A).inv).hom x))) =
      R (S.pair (𝟙_ C) A 0 b c (S.bottom (𝟙_ C ⊗ A) c ((F.map (λ_ A).inv).hom x))))
    (hbox : ∀ y, L (S.box (𝟙_ C) A 0 b (c + 1) (S.lift (𝟙_ C) b (c + 1) S.unit) (S.bottom A b y)) =
      R (S.box (𝟙_ C) A 0 b c (S.lift (𝟙_ C) b c S.unit) (S.bottom A b y)))
    (hinj : Function.Injective fun y =>
      L (S.box (𝟙_ C) A 0 b (c + 1) (S.lift (𝟙_ C) b (c + 1) S.unit) (S.bottom A b y)))
    (hex : ∀ x, ∃ y, S.IsLeftProduct A b (c + 1) x y) (x y : F.obj A)
    (h : S.IsLeftProduct A b c x y) : S.IsLeftProduct A b (c + 1) x y := by
  obtain ⟨y', hy'⟩ := hex x
  obtain rfl : y' = y := hinj <| (congrArg L hy').symm.trans
    ((hpair x).trans ((congrArg R h).trans (hbox y).symm))
  exact hy'

end LanglandsSatake.PairClasses

end
