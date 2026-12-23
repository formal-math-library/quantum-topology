import Canon.Lemmas.InfinityCat.RelativeLocalization.CylinderMap

/-!
# Extension relative to a simplicial subset of the target

Let `i : X ⟶ Y` be a monomorphism, surjective on vertices, and `B` a simplicial subset of `Y`
such that both `i` and its restriction to `B` have the lifting property of localizations.  Then a
map out of `X ⊗ Δ[n]` that inverts the class extends to `Y ⊗ Δ[n]` with given values on
`B ⊗ Δ[n]` and on `Y ⊗ ∂Δ[n]`: the inclusion of `X ∪ B` has the lifting property, by
cancellation.

## Main results

* `InfinityCat.RelativeLocalization.exists_extension_rel`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open LocalizationExistence

variable {X Y : SSet.{u}} (i : X ⟶ Y) (B : Y.Subcomplex)

/-- The restriction of a map to the part over a simplicial subset. -/
noncomputable abbrev overMap : (B.preimage i : SSet.{u}) ⟶ (B : SSet.{u}) :=
  restrictMap i (A := B.preimage i) (A' := B) le_rfl

/-- The corestriction to the union of the range and a simplicial subset. -/
noncomputable abbrev toUnion :
    X ⟶ ((Subcomplex.range i ⊔ B : Y.Subcomplex) : SSet.{u}) :=
  Subcomplex.lift i (by rintro m _ ⟨x, rfl⟩; exact Or.inl ⟨x, rfl⟩)

variable {i B} [Mono i] {S : X _⦋1⦌ → Prop} {S' : (B.preimage i : SSet.{u}) _⦋1⦌ → Prop}

/-- The inclusion into the union has the lifting property. -/
theorem liftsInverting_toUnion (hB : LiftsInverting S' (overMap i B))
    (hS : ∀ e, S' e → S e.1) : LiftsInverting S (toUnion i B) := by
  refine liftsInverting_of_uncurried fun E _ n U V hUV hV => ?_
  let D : Y.Subcomplex := Subcomplex.range i ⊔ B
  let j : (B : SSet.{u}) ⟶ (D : SSet.{u}) := Subcomplex.homOfLE le_sup_right
  obtain ⟨Z, hZU, hZV⟩ := hB.exists_extension ∂Δ[n] ((j ▷ _) ≫ U)
    (((B.preimage i).ι ▷ _) ≫ V) (by
      ext m ⟨x, d⟩
      exact congrArg (fun φ => φ.app m (x.1, d)) hUV) fun k e he => hV k e.1 (hS e he)
  let φ : X ⟶ (Subcomplex.range i : SSet.{u}) := Subcomplex.toRange i
  have : IsIso φ := by
    have : Mono φ := mono_of_mono_fac (Subcomplex.toRange_ι i)
    exact isIso_of_mono_of_epi φ
  have hinv : ∀ (m : SimplexCategoryᵒᵖ) (y : (Subcomplex.range i : SSet.{u}).obj m),
      i.app m ((inv φ).app m y) = y.1 := fun m y => congrArg (fun ψ => ψ.app m y)
    ((IsIso.inv_comp_eq φ).2 (Subcomplex.toRange_ι i).symm :
      inv φ ≫ i = (Subcomplex.range i).ι)
  have hinv' : ∀ (m : SimplexCategoryᵒᵖ) (x : X.obj m) (h : i.app m x ∈ (Subcomplex.range i).obj m),
      (inv φ).app m ⟨i.app m x, h⟩ = x := fun m x h =>
    injective_of_mono (i.app m) (hinv m _)
  let P₁ : ((D : SSet.{u}) ⊗ Δ[n]).Subcomplex :=
    Subcomplex.preimage (Subcomplex.range i) (fst _ _ ≫ D.ι)
  let P₂ : ((D : SSet.{u}) ⊗ Δ[n]).Subcomplex := Subcomplex.preimage B (fst _ _ ≫ D.ι)
  obtain ⟨W, hW₁, hW₂⟩ := exists_glue P₁ P₂ ⊤ (fun m x _ => x.1.2)
    (lift (Subcomplex.lift (P₁.ι ≫ fst _ _ ≫ D.ι) (by rintro m _ ⟨x, rfl⟩; exact x.2) ≫ inv φ)
      (P₁.ι ≫ snd _ _) ≫ V)
    (lift (Subcomplex.lift (P₂.ι ≫ fst _ _ ≫ D.ι) (by rintro m _ ⟨x, rfl⟩; exact x.2))
      (P₂.ι ≫ snd _ _) ≫ Z) fun m x h₁ h₂ => by
      let z : X.obj m := (inv φ).app m ⟨x.1.1, h₁⟩
      have hz : i.app m z = x.1.1 := hinv m ⟨x.1.1, h₁⟩
      have hzB : i.app m z ∈ B.obj m := hz.symm ▸ h₂
      refine Eq.trans (congrArg (fun φ => φ.app m (⟨z, hzB⟩, x.2)) hZV).symm ?_
      exact congrArg (fun y => Z.app m (y, x.2)) (Subtype.ext hz)
  refine ⟨(Subcomplex.topIso _).inv ≫ W, ?_, ?_⟩
  · ext m ⟨y, d⟩
    rcases y.2 with h | h
    · refine (hW₁ m (y, d.1) trivial h).trans ?_
      refine (congrArg (fun ψ => ψ.app m ((inv φ).app m ⟨y.1, h⟩, d)) hUV).symm.trans ?_
      exact congrArg (fun y => U.app m (y, d)) (Subtype.ext (hinv m ⟨y.1, h⟩))
    · exact (hW₂ m (y, d.1) trivial h).trans
        (congrArg (fun φ => φ.app m (⟨y.1, h⟩, d)) hZU)
  · ext m ⟨x, d⟩
    refine (hW₁ m ((toUnion i B).app m x, d) trivial ⟨x, rfl⟩).trans ?_
    exact congrArg (fun z => V.app m (z, d)) (hinv' m x ⟨x, rfl⟩)

/-- **Extension relative to a simplicial subset.** -/
theorem exists_extension_rel (hi : LiftsInverting S i) (hB : LiftsInverting S' (overMap i B))
    (hS : ∀ e, S' e → S e.1) (hiv : Function.Surjective (i.app (op ⦋0⦌)))
    {E : SSet.{u}} [Quasicategory E] {n : ℕ} (U : Y ⊗ (∂Δ[n] : SSet.{u}) ⟶ E)
    (Z : (B : SSet.{u}) ⊗ Δ[n] ⟶ E) (V : X ⊗ Δ[n] ⟶ E)
    (hUV : (i ▷ _) ≫ U = (X ◁ ∂Δ[n].ι) ≫ V)
    (hUZ : (B.ι ▷ _) ≫ U = ((B : SSet.{u}) ◁ ∂Δ[n].ι) ≫ Z)
    (hZV : (overMap i B ▷ _) ≫ Z = ((B.preimage i).ι ▷ _) ≫ V)
    (hV : ∀ k, InvertsEdges S (lift (𝟙 X) (SSet.const k) ≫ V)) :
    ∃ W : Y ⊗ Δ[n] ⟶ E, (Y ◁ ∂Δ[n].ι) ≫ W = U ∧ (i ▷ _) ≫ W = V ∧ (B.ι ▷ _) ≫ W = Z := by
  let D : Y.Subcomplex := Subcomplex.range i ⊔ B
  have hD : LiftsInverting (fun e => ∃ c, S c ∧ (toUnion i B).app _ c = e) D.ι := by
    refine (liftsInverting_toUnion hB hS).cancel_left (h := D.ι) hi
      (fun E _ G hG c hc => hG _ ⟨c, hc, rfl⟩) (fun y => ?_) fun y => ?_
    · obtain ⟨x, hx⟩ := hiv y.1
      exact ⟨x, Subtype.ext hx⟩
    · obtain ⟨x, hx⟩ := hiv y
      exact ⟨(toUnion i B).app _ x, hx⟩
  let φ : X ⟶ (Subcomplex.range i : SSet.{u}) := Subcomplex.toRange i
  have : IsIso φ := by
    have : Mono φ := mono_of_mono_fac (Subcomplex.toRange_ι i)
    exact isIso_of_mono_of_epi φ
  have hinv : ∀ (m : SimplexCategoryᵒᵖ) (y : (Subcomplex.range i : SSet.{u}).obj m),
      i.app m ((inv φ).app m y) = y.1 := fun m y => congrArg (fun ψ => ψ.app m y)
    ((IsIso.inv_comp_eq φ).2 (Subcomplex.toRange_ι i).symm :
      inv φ ≫ i = (Subcomplex.range i).ι)
  have hinv' : ∀ (m : SimplexCategoryᵒᵖ) (x : X.obj m) (h : i.app m x ∈ (Subcomplex.range i).obj m),
      (inv φ).app m ⟨i.app m x, h⟩ = x := fun m x h =>
    injective_of_mono (i.app m) (hinv m _)
  let P₁ : ((D : SSet.{u}) ⊗ Δ[n]).Subcomplex :=
    Subcomplex.preimage (Subcomplex.range i) (fst _ _ ≫ D.ι)
  let P₂ : ((D : SSet.{u}) ⊗ Δ[n]).Subcomplex := Subcomplex.preimage B (fst _ _ ≫ D.ι)
  obtain ⟨V', hV'₁, hV'₂⟩ := exists_glue P₁ P₂ ⊤ (fun m x _ => x.1.2)
    (lift (Subcomplex.lift (P₁.ι ≫ fst _ _ ≫ D.ι) (by rintro m _ ⟨x, rfl⟩; exact x.2) ≫ inv φ)
      (P₁.ι ≫ snd _ _) ≫ V)
    (lift (Subcomplex.lift (P₂.ι ≫ fst _ _ ≫ D.ι) (by rintro m _ ⟨x, rfl⟩; exact x.2))
      (P₂.ι ≫ snd _ _) ≫ Z) fun m x h₁ h₂ => by
      let z : X.obj m := (inv φ).app m ⟨x.1.1, h₁⟩
      have hz : i.app m z = x.1.1 := hinv m ⟨x.1.1, h₁⟩
      have hzB : i.app m z ∈ B.obj m := hz.symm ▸ h₂
      refine Eq.trans (congrArg (fun φ => φ.app m (⟨z, hzB⟩, x.2)) hZV).symm ?_
      exact congrArg (fun y => Z.app m (y, x.2)) (Subtype.ext hz)
  let V₀ : (D : SSet.{u}) ⊗ Δ[n] ⟶ E := (Subcomplex.topIso _).inv ≫ V'
  have hVi : ∀ (m : SimplexCategoryᵒᵖ) (x : X.obj m) (d : (Δ[n] : SSet.{u}).obj m),
      V₀.app m ((toUnion i B).app m x, d) = V.app m (x, d) := fun m x d =>
    (hV'₁ m ((toUnion i B).app m x, d) trivial ⟨x, rfl⟩).trans
      (congrArg (fun z => V.app m (z, d)) (hinv' m x ⟨x, rfl⟩))
  obtain ⟨W, hWU, hWV⟩ := hD.exists_extension ∂Δ[n] U V₀ (by
    ext m ⟨y, d⟩
    rcases y.2 with h | h
    · let x : X.obj m := (inv φ).app m ⟨y.1, h⟩
      have hx : i.app m x = y.1 := hinv m ⟨y.1, h⟩
      refine Eq.trans ?_ (congrArg (fun y => V₀.app m (y, d.1))
        (show (toUnion i B).app m x = y from Subtype.ext hx))
      refine Eq.trans ?_ (hVi m x d.1).symm
      refine Eq.trans ?_ (congrArg (fun φ => φ.app m (x, d)) hUV)
      exact congrArg (fun y => U.app m (y, d)) hx.symm
    · exact (congrArg (fun φ => φ.app m (⟨y.1, h⟩, d)) hUZ).trans
        (hV'₂ m (y, d.1) trivial h).symm) fun k e he => by
    obtain ⟨c, hc, rfl⟩ := he
    have hk := hV k c hc
    rw [show (lift (𝟙 X) (SSet.const k) ≫ V).app _ c =
      (lift (𝟙 (D : SSet.{u})) (SSet.const k) ≫ V₀).app _ ((toUnion i B).app _ c) from
        (hVi _ c _).symm] at hk
    exact hk
  refine ⟨W, hWU, ?_, ?_⟩
  · ext m ⟨x, d⟩
    exact (congrArg (fun φ => φ.app m ((toUnion i B).app m x, d)) hWV).trans (hVi m x d)
  · ext m ⟨y, d⟩
    exact (congrArg (fun φ => φ.app m (⟨y.1, Or.inr y.2⟩, d)) hWV).trans
      (hV'₂ m (⟨y.1, Or.inr y.2⟩, d) trivial y.2)

end InfinityCat.RelativeLocalization
