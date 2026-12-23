import Canon.FurtherTheory.StolzTeichner.FieldTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.CutFamily

/-!
# Field theories that vanish outside a part of the target

A field theory over a manifold can be replaced by zero on all collars and bordisms with a point
outside a closed and open part of the manifold.

## Main definitions

* `FurtherTheory.FieldTheory.onPart Φ P`: the field theory that agrees with `Φ` on the part `P` and
  is zero elsewhere.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open ModuleSheaf Bordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]
  {g : C^∞⟮I, X; K, Z⟯} {T : Twist.{u} K Z}

/-- The field theory that agrees with `Φ` on the closed and open part `P` of the target and is zero
elsewhere. -/
def FieldTheory.onPart (Φ : FieldTheory T I X g) (P : Clopens X) : FieldTheory T I X g where
  obj A := (Φ.obj A).cut ((refl A).within P)
  map φ := (Φ.map φ).cut φ.mem_within
  isPullback_map φ := (Φ.isPullback_map φ).cut _
  map_id φ h U x := Subtype.ext (Φ.map_id φ h U x.1)
  map_comp φ ψ χ h U x := Subtype.ext (Φ.map_comp φ ψ χ h U x.1)
  map_flip φ h U x := Subtype.ext (Φ.map_flip φ h U x.1)
  act {S A₀ A₁} B := ((Φ.act B).precomp (Hom.id _) ((Φ.obj A₀).cutIn _)).postcomp
    ((Φ.obj A₁).cutOut B.within_le_target)
  one_act A U x := Subtype.ext <|
    (congrArg (indicator ((refl A).within P) U • ·) (Φ.one_act A U x.1)).trans x.2
  glue_act {S A₀ A₁ A₂ B₁ B₂ B} k U x₂ x₁ e := Subtype.ext <| by
    change indicator (B.within P) U • (Φ.act B).app U (((T.pullback g).glue k).app U x₂ x₁) e.1 =
      indicator (B₂.within P) U • (Φ.act B₂).app U x₂
        (indicator (B₁.within P) U • (Φ.act B₁).app U x₁ e.1)
    rw [(Φ.act B₂).app_smul_right_even U _ _ _ (parity_indicator _ U), smul_smul, indicator_mul,
      ← within_glue k, Φ.glue_act k]
  map_act {S' S f A₀' A₁' A₀ A₁ B' B} φ φ₀ φ₁ h₀ h₁ U x e := Subtype.ext <| by
    change (Φ.map φ₁).app U (indicator (B.within P) U • (Φ.act B).app U x e.1) =
      indicator (B'.within P) _ • (Φ.act B').app _ (((T.pullback g).map φ).app U x)
        ((Φ.map φ₀).app U e.1)
    rw [(Φ.map φ₁).app_smul, pullback_indicator f φ.mem_within, Φ.map_act φ φ₀ φ₁ h₀ h₁]
  union {S A C D} w := (Φ.union w).cut _ _ _
  isTensor_union {S A C D} w := by
    rw [within_union w]
    exact (Φ.isTensor_union w).cut _ _
  union_comm {S A C D} w w' h h' U x y p q hx hy := Subtype.ext <| by
    have e := Φ.union_comm w w' h h' U x.1 y.1 p q (congrArg Subtype.val hx)
      (congrArg Subtype.val hy)
    exact (congrArg (indicator ((refl D).within P) U • ·) e).trans (smul_comm _ _ _)
  union_assoc {S A₁ A₂ A₃ A₁₂ A₂₃ A} w₁₂ w w₂₃ w' h h' h'' U x y z := Subtype.ext <| by
    have h₁ : (refl A).within P ≤ (refl A₁₂).within P := within_union w ▸ inf_le_left
    have h₂ : (refl A).within P ≤ (refl A₂₃).within P := within_union w' ▸ inf_le_right
    change indicator ((refl A).within P) U • (Φ.union w).app U
        (indicator ((refl A₁₂).within P) U • (Φ.union w₁₂).app U x.1 y.1) z.1 =
      indicator ((refl A).within P) U • (Φ.union w').app U x.1
        (indicator ((refl A₂₃).within P) U • (Φ.union w₂₃).app U y.1 z.1)
    rw [(Φ.union w).app_smul_left, indicator_smul_of_le h₁,
      (Φ.union w').app_smul_right_even U _ _ _ (parity_indicator _ U), indicator_smul_of_le h₂,
      Φ.union_assoc w₁₂ w w₂₃ w' h h' h'']
  map_union {S' S f A' C' D' A C D} w' w φ ψ χ h h' U x y := Subtype.ext <| by
    change (Φ.map χ).app U (indicator ((refl D).within P) U • (Φ.union w).app U x.1 y.1) =
      indicator ((refl D').within P) _ • (Φ.union w').app _ ((Φ.map φ).app U x.1)
        ((Φ.map ψ).app U y.1)
    rw [(Φ.map χ).app_smul, pullback_indicator f χ.mem_within, Φ.map_union w' w φ ψ χ h h']
  act_union {S A₀ A₁ C₀ C₁ D₀ D₁ B C D} w w₀ w₁ h₁ h₂ h₃ h₄ U x x' e e' p q hx he :=
      Subtype.ext <| by
    change indicator (D.within P) U • (Φ.act D).app U (((T.pullback g).union w).app U x x')
        (indicator ((refl D₀).within P) U • (Φ.union w₀).app U e.1 e'.1) =
      (-1 : ℤ) ^ (p * q) • indicator ((refl D₁).within P) U • (Φ.union w₁).app U
        (indicator (B.within P) U • (Φ.act B).app U x e.1)
        (indicator (C.within P) U • (Φ.act C).app U x' e'.1)
    rw [(Φ.act D).app_smul_right_even U _ _ _ (parity_indicator _ U),
      indicator_smul_of_le D.within_le_source, (Φ.union w₁).app_smul_left,
      (Φ.union w₁).app_smul_right_even U _ _ _ (parity_indicator _ U),
      Φ.act_union w w₀ w₁ h₁ h₂ h₃ h₄ U x x' e.1 e'.1 p q hx (congrArg Subtype.val he),
      smul_smul, smul_smul, indicator_mul, indicator_mul, inf_assoc,
      ← within_union w, inf_eq_right.2 D.within_le_target, smul_comm]
  unit A h := ⟨Φ.unit A h, by
    change indicator ((refl A).within P) ⊤ • Φ.unit A h = _
    rw [indicator_of_le (within_refl_eq_top h).ge, one_smul]⟩
  isFreeOn_unit A h := (Φ.isFreeOn_unit A h).cut (within_refl_eq_top h)
  map_unit φ h' h := Subtype.ext (Φ.map_unit φ h' h)
  unit_union {S A C D} w h φ h' U x := Subtype.ext <| by
    change (Φ.map φ).app U (indicator ((refl D).within P) U •
      (Φ.union w).app U ((Φ.obj A).restrict le_top (Φ.unit A h)) x.1) = x.1
    rw [(Φ.map φ).app_smul, pullback_indicator _ φ.mem_within, Φ.unit_union w h φ h']
    exact x.2

end FurtherTheory

end
