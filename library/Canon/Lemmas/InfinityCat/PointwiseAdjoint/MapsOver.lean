import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Composition with a map over the base on spaces of maps over it

A map `f` over `T` from `q : X ⟶ T` to `q' : X' ⟶ T` gives maps of the spaces of maps over `T`,
which depend on `f` only up to homotopies over constant paths of `T`.  So a map that has an
inverse up to such homotopies gives weak equivalences.  Maps from a point are the fibre.

## Main results

* `InfinityCat.mapOver.postcomp`
* `InfinityCat.mapOver.isWeakEquivalence_postcomp`
* `InfinityCat.mapOver.pointIso`, natural in the target.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.mapOver

variable {S T X X' X'' : SSet.{u}} (p : S ⟶ T) {q : X ⟶ T} {q' : X' ⟶ T} {q'' : X'' ⟶ T}

/-- Composition with a map over the base. -/
def postcomp (f : X ⟶ X') (hf : f ≫ q' = q) : mapOver p q ⟶ mapOver p q' where
  app n := ↾fun h ↦ ⟨h.1 ≫ f, by rw [Category.assoc, hf, h.2]⟩
  naturality n m φ := ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext (Category.assoc _ _ _)

/-- Composition with a map over the base, on evaluations. -/
theorem whiskerLeft_postcomp_ev (f : X ⟶ X') (hf : f ≫ q' = q) :
    (S ◁ postcomp p f hf) ≫ ev p q' = ev p q ≫ f :=
  rfl

/-- Compositions compose. -/
theorem postcomp_comp (f : X ⟶ X') (hf : f ≫ q' = q) (g : X' ⟶ X'') (hg : g ≫ q'' = q') :
    postcomp p f hf ≫ postcomp p g hg = postcomp p (f ≫ g) (by rw [Category.assoc, hg, hf]) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Category.assoc _ _ _)

/-- Composition with the identity. -/
theorem postcomp_id (f : X ⟶ X) (hf : f ≫ q = q) (h : f = 𝟙 X) : postcomp p f hf = 𝟙 _ := by
  subst h
  exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Category.comp_id _)

/-- A homotopy over constant paths of the base gives a homotopy of the compositions. -/
theorem exists_homotopy_postcomp (f g : X ⟶ X') (hf : f ≫ q' = q) (hg : g ≫ q' = q)
    (H : X ⊗ Δ[1] ⟶ X') (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (hH : H ≫ q' = fst _ _ ≫ q) :
    Nonempty (SSet.Homotopy (postcomp p f hf) (postcomp p g hg)) := by
  let M := mapOver p q
  let Φ : S ⊗ (M ⊗ Δ[1]) ⟶ X' :=
    lift ((S ◁ fst M Δ[1]) ≫ ev p q) (snd S _ ≫ snd M Δ[1]) ≫ H
  have hΦ : Φ ≫ q' = fst S _ ≫ p := by
    simp only [Φ, M, Category.assoc, hH, lift_fst_assoc, ev_comp, whiskerLeft_fst_assoc]
  refine ⟨InfinityCat.homotopyMk (curry p q' Φ hΦ) ?_ ?_⟩
  · apply hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curry_ev,
      whiskerLeft_postcomp_ev, ← h₀]
    simp only [Φ, ← Category.assoc]
    exact congrArg (· ≫ H) rfl
  · apply hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curry_ev,
      whiskerLeft_postcomp_ev, ← h₁]
    simp only [Φ, ← Category.assoc]
    exact congrArg (· ≫ H) rfl

/-- A map with an inverse up to homotopies over constant paths of the base gives weak equivalences
of spaces of maps. -/
theorem isWeakEquivalence_postcomp (f : X ⟶ X') (hf : f ≫ q' = q) (g : X' ⟶ X) (hg : g ≫ q = q')
    (Φ : X ⊗ Δ[1] ⟶ X) (hΦ₀ : ι₀ ≫ Φ = f ≫ g) (hΦ₁ : ι₁ ≫ Φ = 𝟙 X)
    (hΦ : Φ ≫ q = fst _ _ ≫ q) (Ψ : X' ⊗ Δ[1] ⟶ X') (hΨ₀ : ι₀ ≫ Ψ = 𝟙 X')
    (hΨ₁ : ι₁ ≫ Ψ = g ≫ f) (hΨ : Ψ ≫ q' = fst _ _ ≫ q') :
    HigherCat.IsWeakEquivalence (postcomp p f hf) := by
  obtain ⟨H⟩ := exists_homotopy_postcomp p (f ≫ g) (𝟙 X) (by rw [Category.assoc, hg, hf])
    (Category.id_comp _) Φ hΦ₀ hΦ₁ hΦ
  obtain ⟨H'⟩ := exists_homotopy_postcomp p (𝟙 X') (g ≫ f) (Category.id_comp _)
    (by rw [Category.assoc, hf, hg]) Ψ hΨ₀ hΨ₁ hΨ
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (postcomp p g hg) ?_ ?_
  · rw [postcomp_comp, HigherCat.HomotopyClass.mk_eq_of_homotopy H, postcomp_id p (𝟙 X) _ rfl]
  · rw [postcomp_comp, ← HigherCat.HomotopyClass.mk_eq_of_homotopy H', postcomp_id p (𝟙 X') _ rfl]

variable (q) in
/-- Maps over the base out of a vertex are the fibre. -/
def pointIso (t : T _⦋0⦌) :
    mapOver (SSet.const t : Δ[0] ⟶ T) q ≅ pullback q (SSet.const t : Δ[0] ⟶ T) where
  hom := pullback.lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ev _ q)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, ev_comp, lift_fst_assoc])
  inv := curry _ q (snd _ _ ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const])
  hom_inv_id := by
    apply hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curry_ev,
      whiskerLeft_snd_assoc, pullback.lift_fst, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← Category.assoc]
    refine (congrArg (· ≫ ev _ q) ?_).trans (Category.id_comp _)
    refine CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp
  inv_hom_id := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.id_comp, Category.assoc, pullback.lift_fst]
    set c := curry (SSet.const t : Δ[0] ⟶ T) q
      (snd Δ[0] _ ≫ pullback.fst q (SSet.const t : Δ[0] ⟶ T)) _ with hc
    have h : lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ Δ[0] ◁ c =
        c ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) :=
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [← reassoc_of% h, hc, whiskerLeft_curry_ev, lift_snd_assoc, Category.id_comp]

/-- The identification with the fibre is natural in the target. -/
theorem pointIso_hom_naturality (t : T _⦋0⦌) (f : X ⟶ X') (hf : f ≫ q' = q) :
    postcomp (SSet.const t : Δ[0] ⟶ T) f hf ≫ (pointIso q' t).hom =
      (pointIso q t).hom ≫ pullback.map q (SSet.const t : Δ[0] ⟶ T) q' (SSet.const t) f (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [pointIso, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  rw [← whiskerLeft_postcomp_ev (SSet.const t : Δ[0] ⟶ T) f hf, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ev _ q') ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

end InfinityCat.mapOver
