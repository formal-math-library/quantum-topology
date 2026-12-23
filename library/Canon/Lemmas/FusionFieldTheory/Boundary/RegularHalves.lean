/-
The halves of squares of the regular boundary with trivial zigzag.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.InducedExchange
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularFunctional
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularSquares
import Canon.Lemmas.FusionFieldTheory.Boundary.SnakeCentral

/-!
# The halves of squares of the regular boundary

Squares `β`, `ε` of the regular boundary of `Vec_G^ω` with trivial zigzag are, around the closed
regular boundary, a half into it whose value is a line of some degree `a` and a half out of it
supported at the line of degree `a z` for a central `z`, where it is one-dimensional.

* `FusionFieldTheory.Boundary.exists_halves_of_regular_snake_eq_id`: the two halves.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module TensorCat TensorCat.FinBimodCat TensorCat.VecG
open scoped Bicategory MonoidalLeftAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ v₂ v₃ u₂ u₃

/-- **The halves.** Squares of the regular boundary with trivial zigzag are a half whose value is
a line of degree `a` and a half supported at the line of degree `a z`, with `z` central. -/
theorem exists_halves_of_regular_snake_eq_id {k : Type} [Field k] {G : Type} [Group G] [Finite G]
    {ω : groupCohomology.mulCocycles₃ G kˣ} {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (R : Dualizable.TCReading k B) {E : FinTensorCat.{0, 0, 1} k}
    (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
    {Q : FinBimodCat k (vect k) (vect k)} (cQ : Composite (vectRegular E) P.evaluation Q)
    {c : FinBimodCat k (vect k) E} {U : Type u₂} [Category.{v₂} U] {V : Type u₃}
    [Category.{v₃} V] {u : U} {v : V} (adj : R.one c ⊣ R.one P.evaluation)
    (F : SnakeFrame U V (R.one c) (𝟙 (R.pt (vect k))))
    (i : F.pairing.obj (v, u) ≅ R.one (vectRegular E))
    (κ : F.pairing.obj (v, u) ≫ R.one P.evaluation ≅ F.closing.obj (u, v))
    (hκ : ∀ (φ : u ⟶ u) (ψ : v ⟶ v), F.pairing.map (Prod.mkHom ψ φ) ▷ R.one P.evaluation ≫
      κ.hom = κ.hom ≫ F.closing.map (Prod.mkHom φ ψ))
    (Φu : VecG k ω → (u ⟶ u)) (Φv : VecG k ω → (v ⟶ v))
    (hiff : ∀ A A', Φu A = Φu A' ↔ Nonempty (A ≅ A')) (hsurj : Function.Surjective Φu)
    (hu : Φu (𝟙_ (VecG k ω)) = 𝟙 u) (hv : Φv (𝟙_ (VecG k ω)) = 𝟙 v)
    (hmul : ∀ A A', Φu A ≫ Φu A' = Φu (A' ⊗ A))
    (hpair : ∀ a b : VecG k ω, ∃ h : vectRegular E ⟶ vectRegular E,
      F.pairing.map (Prod.mkHom (Φv b) (Φu a)) ≫ i.hom = i.hom ≫ R.two h ∧
        Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅
          P.functor.obj (a, MonoidalOpposite.mop b)))
    (β : R.one c ⟶ F.pairing.obj (v, u)) (ε : F.closing.obj (u, v) ⟶ 𝟙 (R.pt (vect k)))
    (hsnake : F.snake β ε = 𝟙 u) :
    ∃ a z, z ∈ Subgroup.center G ∧ ∃ (t : FinBimodCat.regular (vect k) ⟶ Q)
      (L : Q ⟶ FinBimodCat.regular (vect k)),
      adj.unit ≫ (β ≫ i.hom) ▷ R.one P.evaluation =
          (R.unit _).inv ≫ R.two t ≫ (R.comp cQ).inv ∧
      ε = (κ.symm ≪≫ Bicategory.whiskerRightIso i _).hom ≫ (R.comp cQ).hom ≫ R.two L ≫
          (R.unit _).hom ∧
      Nonempty (t.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)) ≅
        (unitTensor cQ).obj (single k ω a)) ∧
      (∀ g : G, finrank k ((show FGModuleCat.{0} k from
        L.toFunctor.obj ((unitTensor cQ).obj (single k ω g)))) = 1 ↔ g = a * z) ∧
      ∀ g : G, g ≠ a * z → finrank k ((show FGModuleCat.{0} k from
        L.toFunctor.obj ((unitTensor cQ).obj (single k ω g)))) = 0 := by
  classical
  obtain ⟨Ψ, L₀, hpure, hact, -, hval, hL, hg⟩ := exists_regularFunctional ω P cQ
  obtain ⟨β₁, hβ₁, hswap, t, ⟨et⟩, ht⟩ :=
    exists_coevaluationSquare R P adj cQ Ψ hact F.pairing i Φu Φv hu hv hpair
  let ic : F.closing.obj (u, v) ≅ R.one (vectRegular E) ≫ R.one P.evaluation :=
    κ.symm ≪≫ Bicategory.whiskerRightIso i _
  have hclose : ∀ a b : VecG k ω, ∃ h : vectRegular E ⟶ vectRegular E,
      F.closing.map (Prod.mkHom (Φu a) (Φv b)) ≫ ic.hom =
          ic.hom ≫ R.two h ▷ R.one P.evaluation ∧
        Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅
          P.functor.obj (a, MonoidalOpposite.mop b)) := fun a b => by
    obtain ⟨h, hh, hf⟩ := hpair a b
    refine ⟨h, ?_, hf⟩
    rw [← cancel_epi κ.hom, ← reassoc_of% hκ]
    simp [ic, ← Bicategory.comp_whiskerRight, hh]
  obtain ⟨ε₁, hε₁, hYs, hεswap⟩ :=
    exists_evaluationSquare R P cQ F.closing ic Φu Φv hu hv hclose L₀ hL
  obtain ⟨A, rfl⟩ := hβ₁ β
  obtain ⟨Y, rfl⟩ := hYs ε
  obtain ⟨a, y, z, hz, ⟨ea⟩, ⟨ey⟩, heq⟩ := exists_central_of_snake_eq_id F Φu hiff hsurj hu hmul
    β₁ ε₁ (fun g => ⟨Φv (single k ω g), hswap _, hεswap _ (hg _)⟩) A Y hsnake
  obtain ⟨fA, hA, hA'⟩ := hpair A (𝟙_ (VecG k ω))
  obtain ⟨fY, hY, hY'⟩ := hclose Y (𝟙_ (VecG k ω))
  rw [hv] at hA hY
  obtain ⟨HA, hHA⟩ := Dualizable.exists_isInduced cQ cQ fA (𝟙 P.evaluation)
  obtain ⟨HY, hHY⟩ := Dualizable.exists_isInduced cQ cQ fY (𝟙 P.evaluation)
  have nA := R.comp_natural hHA
  have nY := R.comp_natural hHY
  rw [R.two_id, Bicategory.whiskerLeft_id, Category.comp_id] at nA nY
  have hΨ : ∀ x : VecG k ω, Nonempty ((unitTensor cQ).obj x ≅ Ψ.functor.obj x) := fun x =>
    ⟨(hpure x).some.symm⟩
  have hsupp : ∀ g : G, finrank k ((show FGModuleCat.{0} k from
      (HY ≫ L₀).toFunctor.obj ((unitTensor cQ).obj (single k ω g)))) =
        if g = a * z then 1 else 0 := fun g => by
    obtain ⟨jY⟩ := hact hHY Y _ hY' (single k ω g)
    obtain ⟨l⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) y g
    obtain ⟨jL⟩ := hval ((Y ⊗ single k ω g) ⊗ 𝟙_ (VecG k ω))
    let jline : (Y ⊗ single k ω g) ⊗ 𝟙_ (VecG k ω) ≅ single k ω (y * g) :=
      ρ_ _ ≪≫ whiskerRightIso ey _ ≪≫ l
    refine ((fgModuleCat_nonempty_iso_iff_finrank_eq _
      ((degreeOne k ω).obj (single k ω (y * g)))).1 ⟨L₀.toFunctor.mapIso
      (HY.toFunctor.mapIso (hΨ _).some ≪≫ jY) ≪≫ jL ≪≫
        (degreeOne k ω).mapIso jline⟩).trans ?_
    rw [finrank_degreeOne_single]
    by_cases h : g = a * z
    · rw [if_pos h, if_pos (by rw [h, heq])]
    · rw [if_neg h, if_neg fun h' : y * g = 1 => h (mul_left_cancel (h'.trans heq.symm))]
  refine ⟨a, z, hz, t ≫ HA, HY ≫ L₀, ?_, ?_, ?_, fun g => ?_, fun g hne => ?_⟩
  · calc
      _ = (adj.unit ≫ (β₁ ≫ i.hom) ▷ R.one P.evaluation) ≫ R.two fA ▷ R.one P.evaluation := by
        rw [Category.assoc β₁, hA]
        simp [Bicategory.comp_whiskerRight]
      _ = _ := by
        rw [ht, R.two_comp]
        simp only [Category.assoc]
        refine congrArg ((R.unit _).inv ≫ ·) (congrArg (R.two t ≫ ·) ?_)
        rw [← cancel_mono (R.comp cQ).hom]
        simp [nA]
  · rw [hε₁, reassoc_of% hY, reassoc_of% nY, R.two_comp]
    simp [ic]
  · obtain ⟨jA⟩ := hact hHA A _ hA' (𝟙_ (VecG k ω))
    exact ⟨HA.toFunctor.mapIso et ≪≫ jA ≪≫
      Ψ.functor.mapIso (ρ_ _ ≪≫ ρ_ _ ≪≫ ea) ≪≫ (hΨ _).some.symm⟩
  · rw [hsupp]
    split <;> simp [*]
  · rw [hsupp, if_neg hne]

end FusionFieldTheory.Boundary
