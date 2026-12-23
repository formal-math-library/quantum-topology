import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorPoints

/-!
# The product of two torsors of the multiplicative group

If the line of `E₃` is the tensor product of the lines of `E₁` and `E₂`, all on one base, then
there is a map of the fibre product of `E₁` and `E₂` to `E₃` over the base that is equivariant in
each factor.  On values it is the product.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_productMap`: the map.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace AlgebraicGeometry

open Scheme.Modules (IsGenerator tmul)

/-- An isomorphism carries generators to generators. -/
theorem Scheme.Modules.IsGenerator.app_iso {X : Scheme.{u}} {M N : X.Modules} (χ : M ≅ N)
    {U : X.Opens} {s : Γ(M, U)} (hs : IsGenerator M s) :
    IsGenerator N (χ.hom.app U s) := fun V hV => by
  have hres : N.res hV (χ.hom.app U s) = χ.hom.app V (M.res hV s) :=
    (ConcreteCategory.congr_hom (χ.hom.mapPresheaf.naturality (homOfLE hV).op) s).symm
  have key : (fun r : Γ(X, V) => r • N.res hV (χ.hom.app U s)) =
      χ.hom.app V ∘ fun r : Γ(X, V) => r • M.res hV s := funext fun r => by
    rw [hres]
    exact (χ.hom.app_smul r _).symm
  have : IsIso (χ.hom.app V) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 (Iso.isIso_hom χ) V
  change Function.Bijective fun r : Γ(X, V) => r • N.res hV (χ.hom.app U s)
  rw [key]
  exact (ConcreteCategory.bijective_of_isIso (χ.hom.app V)).comp (hs V hV)

namespace SchemeTorsor

section

variable {R : Type u} [CommRing R] {x y x' y' c : R}

/-- A factor that changes the first of two values changes their product. -/
theorem mul_mul_eq_of_left (hx : x' * c = x) (hy : y' = y) : x' * y' * c = x * y := by
  rw [mul_right_comm, hx, hy]

/-- A factor that changes the second of two values changes their product. -/
theorem mul_mul_eq_of_right (hx : x' = x) (hy : y' * c = y) : x' * y' * c = x * y := by
  rw [mul_assoc, hy, hx]

end

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
  {E₁ E₂ E₃ : SchemeTorsor (multiplicativeGroup k) Y}

/-- The value of a section at a point does not depend on how the point is written. -/
theorem lineValue_eq_of_eq {E : SchemeTorsor (multiplicativeGroup k) Y}
    {Z : Over (Spec (CommRingCat.of k))} {a b : Z ⟶ E.tot} (h : a = b) {V : Y.left.Opens}
    {O : Z.left.Opens} (ha : O ≤ (a ≫ E.proj).left ⁻¹ᵁ V) (hb : O ≤ (b ≫ E.proj).left ⁻¹ᵁ V)
    (s : Γ(E.characterLine, V)) : lineValue a ha s = lineValue b hb s := by
  subst h
  rfl

/-- **The product map of torsors**, from the product of their lines. -/
theorem exists_productMap
    (χ : Scheme.Modules.tensorObj E₁.characterLine E₂.characterLine ≅ E₃.characterLine) :
    ∃ m : Limits.pullback E₁.proj E₂.proj ⟶ E₃.tot,
      m ≫ E₃.proj = Limits.pullback.fst E₁.proj E₂.proj ≫ E₁.proj ∧
      (∀ (Z : Over (Spec (CommRingCat.of k))) (a b : Z ⟶ Limits.pullback E₁.proj E₂.proj)
          (g : Z ⟶ multiplicativeGroup k),
          lift (a ≫ Limits.pullback.fst _ _) g ≫ E₁.act = b ≫ Limits.pullback.fst _ _ →
          a ≫ Limits.pullback.snd _ _ = b ≫ Limits.pullback.snd _ _ →
          lift (a ≫ m) g ≫ E₃.act = b ≫ m) ∧
      ∀ (Z : Over (Spec (CommRingCat.of k))) (a b : Z ⟶ Limits.pullback E₁.proj E₂.proj)
          (g : Z ⟶ multiplicativeGroup k),
          a ≫ Limits.pullback.fst _ _ = b ≫ Limits.pullback.fst _ _ →
          lift (a ≫ Limits.pullback.snd _ _) g ≫ E₂.act = b ≫ Limits.pullback.snd _ _ →
          lift (a ≫ m) g ≫ E₃.act = b ≫ m := by
  obtain ⟨U₁, s₁, -, hy₁, hs₁⟩ := E₁.exists_generators
  obtain ⟨U₂, s₂, -, hy₂, hs₂⟩ := E₂.exists_generators
  let U : Y.left → Y.left.Opens := fun y => U₁ y ⊓ U₂ y
  have hU : IsOpenCover U :=
    top_le_iff.1 fun y _ => Opens.mem_iSup.2 ⟨y, hy₁ y, hy₂ y⟩
  let t₁ : ∀ y, Γ(E₁.characterLine, U y) := fun y => E₁.characterLine.res inf_le_left (s₁ y)
  let t₂ : ∀ y, Γ(E₂.characterLine, U y) := fun y => E₂.characterLine.res inf_le_right (s₂ y)
  have ht₁ : ∀ y, IsGenerator E₁.characterLine (t₁ y) := fun y => (hs₁ y).res inf_le_left
  have ht₂ : ∀ y, IsGenerator E₂.characterLine (t₂ y) := fun y => (hs₂ y).res inf_le_right
  let t₃ : ∀ y, Γ(E₃.characterLine, U y) := fun y => χ.hom.app (U y) (tmul (t₁ y) (t₂ y))
  have ht₃ : ∀ y, IsGenerator E₃.characterLine (t₃ y) := fun y =>
    ((ht₁ y).tmul (ht₂ y)).app_iso χ
  let W := Limits.pullback E₁.proj E₂.proj
  let p₁ : W ⟶ E₁.tot := Limits.pullback.fst _ _
  let p₂ : W ⟶ E₂.tot := Limits.pullback.snd _ _
  have hp : p₁ ≫ E₁.proj = p₂ ≫ E₂.proj := Limits.pullback.condition
  let b : W ⟶ Y := p₁ ≫ E₁.proj
  have hb₂ : ∀ V : Y.left.Opens, b.left ⁻¹ᵁ V ≤ (p₂ ≫ E₂.proj).left ⁻¹ᵁ V := fun V => by rw [← hp]
  let v : ∀ y, Γ(W.left, b.left ⁻¹ᵁ U y) := fun y =>
    lineValue p₁ le_rfl (t₁ y) * lineValue p₂ (hb₂ _) (t₂ y)
  have hv : ∀ y, IsUnit (v y) := fun y =>
    (E₁.isUnit_lineValue (ht₁ y) _ _).mul (E₂.isUnit_lineValue (ht₂ y) _ _)
  have hres₃ : ∀ {V : Y.left.Opens} (y) (h : V ≤ U y), E₃.characterLine.res h (t₃ y) =
      χ.hom.app V (tmul (E₁.characterLine.res h (t₁ y)) (E₂.characterLine.res h (t₂ y))) :=
    fun {V} y h => (ConcreteCategory.congr_hom (χ.hom.mapPresheaf.naturality (homOfLE h).op)
      _).symm.trans (congrArg (χ.hom.app V) (Scheme.Modules.res_tmul h _ _))
  have hcompat : ∀ (i j) (V : Y.left.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (r : Γ(Y.left, V)),
      E₃.characterLine.res hj (t₃ j) = r • E₃.characterLine.res hi (t₃ i) →
        W.left.presheaf.map (homOfLE (b.left.preimage_mono hj)).op (v j) =
          b.left.appLE V _ le_rfl r *
            W.left.presheaf.map (homOfLE (b.left.preimage_mono hi)).op (v i) := by
    intro i j V hi hj r hr
    obtain ⟨r₁, hr₁⟩ := (ht₁ i V hi).2 (E₁.characterLine.res hj (t₁ j))
    obtain ⟨r₂, hr₂⟩ := (ht₂ i V hi).2 (E₂.characterLine.res hj (t₂ j))
    dsimp only at hr₁ hr₂
    have hr' : r = r₁ * r₂ := by
      refine ((ht₃ i) V hi).1 (hr.symm.trans ?_)
      change E₃.characterLine.res hj (t₃ j) = (r₁ * r₂) • E₃.characterLine.res hi (t₃ i)
      rw [hres₃, hres₃, ← hr₁, ← hr₂, Scheme.Modules.smul_tmul_left,
        Scheme.Modules.tmul_smul_right, smul_smul]
      exact χ.hom.app_smul _ _
    have e₁ : lineValue p₁ (W := b.left ⁻¹ᵁ V) le_rfl (E₁.characterLine.res hj (t₁ j)) =
        b.left.appLE V _ le_rfl r₁ *
          lineValue p₁ (W := b.left ⁻¹ᵁ V) le_rfl (E₁.characterLine.res hi (t₁ i)) := by
      rw [← hr₁, lineValue_smul]
    have e₂ : lineValue p₂ (W := b.left ⁻¹ᵁ V) (hb₂ V) (E₂.characterLine.res hj (t₂ j)) =
        b.left.appLE V _ le_rfl r₂ *
          lineValue p₂ (W := b.left ⁻¹ᵁ V) (hb₂ V) (E₂.characterLine.res hi (t₂ i)) := by
      rw [← hr₂, lineValue_smul]
      simp only [← hp]
      rfl
    have hm₁ : ∀ (y) (h : V ≤ U y), W.left.presheaf.map (homOfLE (b.left.preimage_mono h)).op
        (lineValue p₁ le_rfl (t₁ y)) =
          lineValue p₁ (W := b.left ⁻¹ᵁ V) le_rfl (E₁.characterLine.res h (t₁ y)) := fun y h =>
      (map_lineValue p₁ le_rfl (b.left.preimage_mono h) (t₁ y)).trans
        (lineValue_map p₁ le_rfl h (t₁ y)).symm
    have hm₂ : ∀ (y) (h : V ≤ U y), W.left.presheaf.map (homOfLE (b.left.preimage_mono h)).op
        (lineValue p₂ (hb₂ _) (t₂ y)) =
          lineValue p₂ (W := b.left ⁻¹ᵁ V) (hb₂ V) (E₂.characterLine.res h (t₂ y)) := fun y h =>
      (map_lineValue p₂ (hb₂ _) (b.left.preimage_mono h) (t₂ y)).trans
        (lineValue_map p₂ (hb₂ V) h (t₂ y)).symm
    simp only [v, map_mul]
    rw [hm₁ j hj, hm₁ i hi, hm₂ j hj, hm₂ i hi, e₁, e₂, hr', map_mul]
    ring
  obtain ⟨m, ⟨hmb, hmv⟩, -⟩ := existsUnique_point hU ht₃ b v hv hcompat
  -- values at every point of the fibre product
  have hval : ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ W) (y) (O : Z.left.Opens)
      (h : O ≤ ((a ≫ m) ≫ E₃.proj).left ⁻¹ᵁ U y) (h₁ : O ≤ ((a ≫ p₁) ≫ E₁.proj).left ⁻¹ᵁ U y)
      (h₂ : O ≤ ((a ≫ p₂) ≫ E₂.proj).left ⁻¹ᵁ U y),
      lineValue (a ≫ m) h (t₃ y) = lineValue (a ≫ p₁) h₁ (t₁ y) *
        lineValue (a ≫ p₂) h₂ (t₂ y) := by
    intro Z a y O h h₁ h₂
    have hle : O ≤ a.left ⁻¹ᵁ b.left ⁻¹ᵁ U y := h₁
    rw [lineValue_comp a m (W := b.left ⁻¹ᵁ U y) (by rw [hmb]) hle,
      lineValue_comp a p₁ (W := b.left ⁻¹ᵁ U y) le_rfl hle,
      lineValue_comp a p₂ (W := b.left ⁻¹ᵁ U y) (hb₂ _) hle, hmv, ← map_mul]
  -- equivariance from the values
  have key : ∀ (Z : Over (Spec (CommRingCat.of k))) (a a' : Z ⟶ W)
      (g : Z ⟶ multiplicativeGroup k), (a ≫ p₁) ≫ E₁.proj = (a' ≫ p₁) ≫ E₁.proj →
      (∀ (y) (O : Z.left.Opens) (h₁ : O ≤ ((a ≫ p₁) ≫ E₁.proj).left ⁻¹ᵁ U y)
        (h₁' : O ≤ ((a' ≫ p₁) ≫ E₁.proj).left ⁻¹ᵁ U y)
        (h₂ : O ≤ ((a ≫ p₂) ≫ E₂.proj).left ⁻¹ᵁ U y)
        (h₂' : O ≤ ((a' ≫ p₂) ≫ E₂.proj).left ⁻¹ᵁ U y),
        lineValue (a' ≫ p₁) h₁' (t₁ y) * lineValue (a' ≫ p₂) h₂' (t₂ y) *
            Z.left.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (MultiplicativePoint.coordinate g) =
          lineValue (a ≫ p₁) h₁ (t₁ y) * lineValue (a ≫ p₂) h₂ (t₂ y)) →
      lift (a ≫ m) g ≫ E₃.act = a' ≫ m := by
    intro Z a a' g hbase hvals
    have hbm : ∀ c : Z ⟶ W, (c ≫ m) ≫ E₃.proj = (c ≫ p₁) ≫ E₁.proj := fun c => by
      rw [Category.assoc, hmb]
      exact (Category.assoc _ _ _).symm
    have hproj : (lift (a ≫ m) g ≫ E₃.act) ≫ E₃.proj = (a' ≫ m) ≫ E₃.proj := by
      rw [Category.assoc, E₃.act_proj, lift_fst_assoc, hbm, hbm, hbase]
    refine point_ext hU ht₃ hproj fun y h h' => ?_
    let O := ((lift (a ≫ m) g ≫ E₃.act) ≫ E₃.proj).left ⁻¹ᵁ U y
    have h₁' : O ≤ ((a' ≫ p₁) ≫ E₁.proj).left ⁻¹ᵁ U y := by rw [← hbm]; exact h'
    have h₁ : O ≤ ((a ≫ p₁) ≫ E₁.proj).left ⁻¹ᵁ U y := by rw [hbase]; exact h₁'
    have h₂ : O ≤ ((a ≫ p₂) ≫ E₂.proj).left ⁻¹ᵁ U y := by
      rwa [Category.assoc, ← hp, ← Category.assoc]
    have h₂' : O ≤ ((a' ≫ p₂) ≫ E₂.proj).left ⁻¹ᵁ U y := by
      rwa [Category.assoc, ← hp, ← Category.assoc]
    have ha : O ≤ ((a ≫ m) ≫ E₃.proj).left ⁻¹ᵁ U y := by rw [hbm]; exact h₁
    refine ((MultiplicativePoint.isUnit_coordinate g).map
      (Z.left.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom).mul_right_cancel ?_
    rw [lineValue_act (a ≫ m) g ha h, hval a y O ha h₁ h₂, hval a' y O h' h₁' h₂']
    exact (hvals y O h₁ h₁' h₂ h₂').symm
  refine ⟨m, hmb, fun Z a a' g h₁ h₂ => key Z a a' g ?_ fun y O k₁ k₁' k₂ k₂' => ?_,
    fun Z a a' g h₁ h₂ => key Z a a' g ?_ fun y O k₁ k₁' k₂ k₂' => ?_⟩
  · simp only [← h₁, p₁, Category.assoc, E₁.act_proj, lift_fst_assoc]
  · exact mul_mul_eq_of_left ((congrArg (· * _) (lineValue_congr h₁.symm k₁' (t₁ y))).trans
      (lineValue_act (a ≫ p₁) g k₁ _ (t₁ y)))
        (lineValue_eq_of_eq h₂.symm k₂' k₂ (t₂ y))
  · simp only [p₁, h₁]
  · exact mul_mul_eq_of_right
      (lineValue_eq_of_eq h₁.symm k₁' k₁ (t₁ y))
      ((congrArg (· * _) (lineValue_congr h₂.symm k₂' (t₂ y))).trans
        (lineValue_act (a ≫ p₂) g k₂ _ (t₂ y)))

end SchemeTorsor

end AlgebraicGeometry

end
