import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.ModuleCategory.TransportArrows
import Canon.Lemmas.InfinityCat.Straightening.Homotopy
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Two cylinders with a common start

The two cylinders over an infinity-category that have the same start lie in an infinity-category
that they cover.

## Main results

* `InfinityCat.exists_desc_of_cover`: maps on two parts glue.
* `InfinityCat.exists_commonStart`: the two cylinders.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

/-- Maps on two parts that cover a simplicial set glue. -/
theorem exists_desc_of_cover {L₁ L₂ L Y : SSet.{u}} {k₁ : L₁ ⟶ L} {k₂ : L₂ ⟶ L} [Mono k₁] [Mono k₂]
    (hk : ∀ d x, x ∈ Set.range (k₁.app d) ∨ x ∈ Set.range (k₂.app d)) {f₁ : L₁ ⟶ Y} {f₂ : L₂ ⟶ Y}
    (h : ∀ d x₁ x₂, k₁.app d x₁ = k₂.app d x₂ → f₁.app d x₁ = f₂.app d x₂) :
    ∃ f : L ⟶ Y, k₁ ≫ f = f₁ ∧ k₂ ≫ f = f₂ := by
  have hi {L' : SSet.{u}} (k : L' ⟶ L) [Mono k] (f : L' ⟶ Y) {d} (x) :
      (inv (Subcomplex.toRange k) ≫ f).app d ⟨k.app d x, x, rfl⟩ = f.app d x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange k) f) d) x
  obtain ⟨F, hF₁, hF₂⟩ := exists_glue (Subcomplex.range k₁) (Subcomplex.range k₂) ⊤
    (fun d x _ => hk d x) (inv (Subcomplex.toRange k₁) ≫ f₁) (inv (Subcomplex.toRange k₂) ≫ f₂) (by
      rintro d _ ⟨x₁, rfl⟩ ⟨x₂, hx⟩
      refine (hi k₁ f₁ x₁).trans ((h d x₁ x₂ hx.symm).trans ((hi k₂ f₂ x₂).symm.trans ?_))
      exact congrArg _ (Subtype.ext hx))
  refine ⟨Subcomplex.lift (𝟙 L) le_top ≫ F, ?_, ?_⟩
  · ext d x
    exact (hF₁ d _ trivial ⟨x, rfl⟩).trans (hi k₁ f₁ x)
  · ext d x
    exact (hF₂ d _ trivial ⟨x, rfl⟩).trans (hi k₂ f₂ x)

/-- Two cylinders with the same start, and nothing else in common, cover an infinity-category. -/
theorem exists_commonStart (K : SSet.{u}) [Quasicategory K] :
    ∃ (W : SSet.{u}) (l₁ l₂ : K ⊗ Δ[1] ⟶ W) (r : W ⟶ K), Quasicategory W ∧ Mono l₁ ∧ Mono l₂ ∧
      l₁ ≫ r = fst _ _ ∧ l₂ ≫ r = fst _ _ ∧ ι₀ ≫ l₁ = ι₀ ≫ l₂ ∧
      (∀ d x, x ∈ Set.range (l₁.app d) ∨ x ∈ Set.range (l₂.app d)) ∧
      ∀ d x y, l₁.app d x = l₂.app d y → ∃ k, x = ι₀.app d k ∧ y = ι₀.app d k := by
  let X : SSet.{u} := (K ⊗ Δ[1]) ⊗ Δ[1]
  have := quasicategory_cylinder K
  have : Quasicategory X := quasicategory_cylinder (K ⊗ Δ[1])
  let o : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let W := fullSubcomplex X {v | v.1.2 = o ∨ v.2 = o}
  have h₀ (Z : SSet.{u}) (z : Z _⦋0⦌) : ((ι₀ : Z ⟶ Z ⊗ Δ[1]).app _ z).2 = o :=
    SSet.stdSimplex.ext _ _ fun i => ι₀_app_snd_apply z i
  let l₁ : K ⊗ Δ[1] ⟶ W := Subcomplex.lift ι₀ (range_le_fullSubcomplex _ fun y => Or.inr (h₀ _ y))
  let l₂ : K ⊗ Δ[1] ⟶ W := Subcomplex.lift (ι₀ ▷ Δ[1])
    (range_le_fullSubcomplex _ fun y => Or.inl (h₀ K y.1))
  have hl₁ : l₁ ≫ W.ι = ι₀ := Subcomplex.lift_ι _ _
  have hl₂ : l₂ ≫ W.ι = ι₀ ▷ Δ[1] := Subcomplex.lift_ι _ _
  refine ⟨W, l₁, l₂, W.ι ≫ fst _ _ ≫ fst _ _, quasicategory_fullSubcomplex _, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact mono_of_mono_fac (show l₁ ≫ W.ι ≫ fst _ _ = 𝟙 _ by rw [reassoc_of% hl₁, ι₀_fst])
  · exact mono_of_mono_fac (show l₂ ≫ W.ι ≫ fst _ _ ▷ Δ[1] = 𝟙 _ by
      rw [reassoc_of% hl₂, ← comp_whiskerRight, ι₀_fst, id_whiskerRight])
  · rw [reassoc_of% hl₁, ι₀_fst_assoc]
  · rw [reassoc_of% hl₂, whiskerRight_fst_assoc, ι₀_fst, Category.comp_id]
  · rw [← cancel_mono W.ι, Category.assoc, Category.assoc, hl₁, hl₂, ι₀_comp]
  · rintro d ⟨⟨⟨k, s⟩, t⟩, hx⟩
    have e (s : (Δ[1] : SSet.{u}).obj d) (h : (Δ[1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ d.unop (Fin.last _)).op s = o) :
        (stdSimplex.objEquiv s).toOrderHom (Fin.last _) = 0 :=
      congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) h
    rcases hx (SimplexCategory.const ⦋0⦌ d.unop (Fin.last _)) with h | h
    · exact Or.inr ⟨(k, t), Subtype.ext (Prod.ext (Prod.ext rfl
        (Straightening.eq_ι₀_snd k (e s h)).symm) rfl)⟩
    · exact Or.inl ⟨(k, s), Subtype.ext (Prod.ext rfl
        (Straightening.eq_ι₀_snd (k, s) (e t h)).symm)⟩
  · rintro d x ⟨k, t⟩ h
    have h' : (ι₀ : K ⊗ Δ[1] ⟶ X).app d x = ((ι₀ : K ⟶ K ⊗ Δ[1]).app d k, t) :=
      congrArg Subtype.val h
    refine ⟨k, congrArg Prod.fst h', Prod.ext rfl ?_⟩
    exact (congrArg Prod.snd h').symm

end InfinityCat
