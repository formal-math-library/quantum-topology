import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Homotopy fibres of homotopic maps

A homotopy between two maps of Kan complexes, with a path between two points of the target,
identifies the components of the homotopy fibre of the first map over the first point with those of
the second over the second: both are those of the homotopy fibre of the homotopy, a map into the
path space, over the path.  The identification is natural, and at a point of the source where the
homotopy stands still it adds the path.

## Main definitions

* `HigherCat.hoPullback.homotopyEquiv`: the bijection of components.

## Main results

* `HigherCat.hoPullback.homotopyEquiv_map`: **naturality.**
* `HigherCat.hoPullback.homotopyEquiv_still`: **where the homotopy stands still.**
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace HigherCat

variable {S S' Z Z' : SSet.{u}}

section Equiv

variable [SSet.KanComplex S] [SSet.KanComplex Z]
  (H : S ⟶ pathSpace Z) (γ : Δ[1] ⟶ Z) {f₀ f₁ : S ⟶ Z} {g₀ g₁ : Δ[0] ⟶ Z}
  (hf₀ : H ≫ pathSpace.ev Z 0 = f₀) (hf₁ : H ≫ pathSpace.ev Z 1 = f₁)
  (hg₀ : pathSpace.ofHom γ ≫ pathSpace.ev Z 0 = g₀)
  (hg₁ : pathSpace.ofHom γ ≫ pathSpace.ev Z 1 = g₁)

/-- The homotopy fibre of a homotopy over a path maps to those at its ends by weak equivalences. -/
theorem bijective_mapπ₀_hoPullback_ev {i : Fin 2} {f : S ⟶ Z} {g : Δ[0] ⟶ Z}
    (hf : H ≫ pathSpace.ev Z i = 𝟙 S ≫ f) (hg : pathSpace.ofHom γ ≫ pathSpace.ev Z i = 𝟙 _ ≫ g) :
    Function.Bijective (SSet.mapπ₀ (hoPullback.map (𝟙 S) (𝟙 _) (pathSpace.ev Z i) hf hg)) :=
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_pathSpace Z
  (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev Z i) hf hg).bijective_mapπ₀

/-- **The components of the homotopy fibres of homotopic maps**, over the ends of a path. -/
def hoPullback.homotopyEquiv : SSet.π₀ (hoPullback f₀ g₀) ≃ SSet.π₀ (hoPullback f₁ g₁) :=
  (Equiv.ofBijective _ (bijective_mapπ₀_hoPullback_ev H γ
      (hf₀.trans (Category.id_comp _).symm) (hg₀.trans (Category.id_comp _).symm))).symm.trans
    (Equiv.ofBijective _ (bijective_mapπ₀_hoPullback_ev H γ
      (hf₁.trans (Category.id_comp _).symm) (hg₁.trans (Category.id_comp _).symm)))

/-- The two ends of a component of the fibre of the homotopy correspond. -/
theorem hoPullback.homotopyEquiv_apply (u : SSet.π₀ (hoPullback H (pathSpace.ofHom γ))) :
    hoPullback.homotopyEquiv H γ hf₀ hf₁ hg₀ hg₁
        (SSet.mapπ₀ (hoPullback.map (f' := f₀) (g' := g₀) (𝟙 S) (𝟙 _) (pathSpace.ev Z 0)
          (hf₀.trans (Category.id_comp _).symm) (hg₀.trans (Category.id_comp _).symm)) u) =
      SSet.mapπ₀ (hoPullback.map (f' := f₁) (g' := g₁) (𝟙 S) (𝟙 _) (pathSpace.ev Z 1)
        (hf₁.trans (Category.id_comp _).symm) (hg₁.trans (Category.id_comp _).symm)) u := by
  rw [hoPullback.homotopyEquiv, Equiv.trans_apply]
  exact congrArg _ (Equiv.symm_apply_apply
    (Equiv.ofBijective _ (bijective_mapπ₀_hoPullback_ev H γ _ _)) u)

/-- The identification keeps the components in the source. -/
theorem hoPullback.homotopyEquiv_fst (u : SSet.π₀ (hoPullback f₀ g₀)) :
    SSet.mapπ₀ (hoPullback.fst f₁ g₁) (hoPullback.homotopyEquiv H γ hf₀ hf₁ hg₀ hg₁ u) =
      SSet.mapπ₀ (hoPullback.fst f₀ g₀) u := by
  obtain ⟨u, rfl⟩ := (bijective_mapπ₀_hoPullback_ev H γ
    (hf₀.trans (Category.id_comp _).symm) (hg₀.trans (Category.id_comp _).symm)).2 u
  rw [hoPullback.homotopyEquiv_apply, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply,
    hoPullback.map_fst, hoPullback.map_fst]

/-- **Naturality** of the identification in the homotopy and the path. -/
theorem hoPullback.homotopyEquiv_map [SSet.KanComplex S'] [SSet.KanComplex Z']
    (H' : S' ⟶ pathSpace Z') (γ' : Δ[1] ⟶ Z') {f₀' f₁' : S' ⟶ Z'} {g₀' g₁' : Δ[0] ⟶ Z'}
    (hf₀' : H' ≫ pathSpace.ev Z' 0 = f₀') (hf₁' : H' ≫ pathSpace.ev Z' 1 = f₁')
    (hg₀' : pathSpace.ofHom γ' ≫ pathSpace.ev Z' 0 = g₀')
    (hg₁' : pathSpace.ofHom γ' ≫ pathSpace.ev Z' 1 = g₁')
    (α : S ⟶ S') (c : Z ⟶ Z') (hH : H ≫ (ihom Δ[1]).map c = α ≫ H') (hγ : γ ≫ c = γ')
    (k₀ : f₀ ≫ c = α ≫ f₀') (l₀ : g₀ ≫ c = 𝟙 _ ≫ g₀')
    (k₁ : f₁ ≫ c = α ≫ f₁') (l₁ : g₁ ≫ c = 𝟙 _ ≫ g₁') (u : SSet.π₀ (hoPullback f₀ g₀)) :
    hoPullback.homotopyEquiv H' γ' hf₀' hf₁' hg₀' hg₁'
        (SSet.mapπ₀ (hoPullback.map α (𝟙 _) c k₀ l₀) u) =
      SSet.mapπ₀ (hoPullback.map α (𝟙 _) c k₁ l₁)
        (hoPullback.homotopyEquiv H γ hf₀ hf₁ hg₀ hg₁ u) := by
  obtain ⟨u, rfl⟩ := (bijective_mapπ₀_hoPullback_ev H γ
    (hf₀.trans (Category.id_comp _).symm) (hg₀.trans (Category.id_comp _).symm)).2 u
  have hp : pathSpace.ofHom γ ≫ (ihom Δ[1]).map c = 𝟙 _ ≫ pathSpace.ofHom γ' := by
    rw [Category.id_comp, ← hγ, pathSpace.ofHom, pathSpace.ofHom,
      ← MonoidalClosed.curry_natural_right, Category.assoc]
  let m : hoPullback H (pathSpace.ofHom γ) ⟶ hoPullback H' (pathSpace.ofHom γ') :=
    hoPullback.map α (𝟙 _) ((ihom Δ[1]).map c) hH hp
  have key : ∀ (i : Fin 2) {f : S ⟶ Z} {g : Δ[0] ⟶ Z} {f' : S' ⟶ Z'} {g' : Δ[0] ⟶ Z'}
      (hf : H ≫ pathSpace.ev Z i = 𝟙 S ≫ f) (hg : pathSpace.ofHom γ ≫ pathSpace.ev Z i = 𝟙 _ ≫ g)
      (hf' : H' ≫ pathSpace.ev Z' i = 𝟙 S' ≫ f')
      (hg' : pathSpace.ofHom γ' ≫ pathSpace.ev Z' i = 𝟙 _ ≫ g')
      (k : f ≫ c = α ≫ f') (l : g ≫ c = 𝟙 _ ≫ g'),
      hoPullback.map (𝟙 S) (𝟙 _) (pathSpace.ev Z i) hf hg ≫ hoPullback.map α (𝟙 _) c k l =
        m ≫ hoPullback.map (𝟙 S') (𝟙 _) (pathSpace.ev Z' i) hf' hg' := by
    intro i f g f' g' hf hg hf' hg' k l
    refine hoPullback.hom_ext (by simp [m]) (by simp [m]) ?_
    simp only [m, Category.assoc, hoPullback.map_path, hoPullback.map_path_assoc,
      ← Functor.map_comp, pathSpace.map_ev]
  rw [hoPullback.homotopyEquiv_apply, ← SSet.mapπ₀_comp_apply,
    key 0 _ _ (hf₀'.trans (Category.id_comp _).symm) (hg₀'.trans (Category.id_comp _).symm),
    SSet.mapπ₀_comp_apply, hoPullback.homotopyEquiv_apply, ← SSet.mapπ₀_comp_apply,
    ← SSet.mapπ₀_comp_apply,
    key 1 _ _ (hf₁'.trans (Category.id_comp _).symm) (hg₁'.trans (Category.id_comp _).symm)]

/-- **Where the homotopy stands still.** A point of the source over the start of the path, where
the homotopy is constant, goes to that point with the path. -/
theorem hoPullback.homotopyEquiv_still (s : Δ[0] ⟶ S)
    (hs : s ≫ H = s ≫ f₀ ≫ pathSpace.const Z) (h₀ : s ≫ f₀ = 𝟙 _ ≫ g₀)
    (h₀' : s ≫ f₁ = pathSpace.ofHom γ ≫ pathSpace.ev Z 0)
    (h₁' : 𝟙 _ ≫ g₁ = pathSpace.ofHom γ ≫ pathSpace.ev Z 1) :
    hoPullback.homotopyEquiv H γ hf₀ hf₁ hg₀ hg₁
        (SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift h₀))) =
      SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.mk s (𝟙 _) (pathSpace.ofHom γ) h₀' h₁')) := by
  let sq : Δ[1] ⟶ pathSpace Z := MonoidalClosed.curry (intervalMin ≫ γ)
  have hev : ∀ i, pathSpace.ofHom sq ≫ (ihom Δ[1]).map (pathSpace.ev Z i) =
      pathSpace.ofHom (sq ≫ pathSpace.ev Z i) := fun i ↦ by
    rw [pathSpace.ofHom, pathSpace.ofHom, ← MonoidalClosed.curry_natural_right, Category.assoc]
  have ev₀ : pathSpace.ofHom sq ≫ (ihom Δ[1]).map (pathSpace.ev Z 0) =
      (s ≫ f₀) ≫ pathSpace.const Z := by
    rw [hev, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_zero_id_intervalMin, h₀, Category.id_comp, ← hg₀,
      pathSpace.ofHom_ev]
    refine MonoidalClosed.uncurry_injective ?_
    rw [pathSpace.ofHom, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      pathSpace.const, MonoidalClosed.uncurry_curry, whiskerLeft_snd, ← Category.assoc,
      ← Category.assoc, SSet.comp_const, SSet.comp_const]
  have ev₁ : pathSpace.ofHom sq ≫ (ihom Δ[1]).map (pathSpace.ev Z 1) = pathSpace.ofHom γ := by
    rw [hev, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_one_id_intervalMin]
  let w : Δ[0] ⟶ hoPullback H (pathSpace.ofHom γ) := hoPullback.mk s (𝟙 _) (pathSpace.ofHom sq)
    (by
      rw [pathSpace.ofHom_ev, pathSpace.vertex_zero_comp_curry_intervalMin, hs, ← Category.assoc,
        h₀, Category.id_comp, ← hg₀, pathSpace.ofHom_ev])
    (by
      rw [pathSpace.ofHom_ev, pathSpace.vertex_one_comp_curry_intervalMin, Category.id_comp])
  have e₀ : hoPullback.lift h₀ = w ≫ hoPullback.map (f' := f₀) (g' := g₀) (𝟙 S) (𝟙 _)
      (pathSpace.ev Z 0) (hf₀.trans (Category.id_comp _).symm)
        (hg₀.trans (Category.id_comp _).symm) :=
    hoPullback.hom_ext (by simp [w]) (by simp [w])
      (by rw [hoPullback.lift_path, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
        ev₀, Category.assoc])
  have e₁ : hoPullback.mk s (𝟙 _) (pathSpace.ofHom γ) h₀' h₁' = w ≫ hoPullback.map (f' := f₁)
      (g' := g₁) (𝟙 S) (𝟙 _) (pathSpace.ev Z 1) (hf₁.trans (Category.id_comp _).symm)
        (hg₁.trans (Category.id_comp _).symm) :=
    hoPullback.hom_ext (by simp [w]) (by simp [w])
      (by rw [hoPullback.mk_path, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
        ev₁])
  rw [e₀, e₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk,
    hoPullback.homotopyEquiv_apply]

end Equiv

end HigherCat

end
