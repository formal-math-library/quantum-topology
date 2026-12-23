import Canon.Lemmas.InfinityCat.DiscreteRightFibration

/-!
# Cofinal maps and isomorphisms

Cofinality of a map of simplicial sets is not changed by composing the map with an
isomorphism of its source or of its target.

## Main results

* `InfinityCat.IsHomotopyEquivalence.comp_iso`, `InfinityCat.IsHomotopyEquivalence.iso_comp`:
  homotopy equivalences composed with isomorphisms.
* `InfinityCat.IsRightFibration.comp_iso`: a right fibration followed by an isomorphism.
* `InfinityCat.isCofinal_iso_comp_iff`, `InfinityCat.isCofinal_comp_iso_iff`: cofinal maps
  composed with isomorphisms.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {S S' T T' X : SSet.{u}}

/-- A homotopy equivalence followed by an isomorphism is a homotopy equivalence. -/
lemma IsHomotopyEquivalence.comp_iso {A B B' : SSet.{u}} {f : A ⟶ B}
    (hf : IsHomotopyEquivalence f) (e : B ≅ B') : IsHomotopyEquivalence (f ≫ e.hom) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  refine ⟨e.inv ≫ g, ⟨homotopyMk H₁.h ?_ H₁.h₁⟩,
    ⟨homotopyMk ((e.inv ▷ Δ[1]) ≫ H₂.h ≫ e.hom) ?_ ?_⟩⟩
  · rw [H₁.h₀, Category.assoc, e.hom_inv_id_assoc]
  · rw [ι₀_comp_assoc, H₂.h₀_assoc, Category.assoc, Category.assoc]
  · rw [ι₁_comp_assoc, H₂.h₁_assoc, Category.id_comp, e.inv_hom_id]

/-- An isomorphism followed by a homotopy equivalence is a homotopy equivalence. -/
lemma IsHomotopyEquivalence.iso_comp {A A' B : SSet.{u}} {f : A ⟶ B}
    (hf : IsHomotopyEquivalence f) (e : A' ≅ A) : IsHomotopyEquivalence (e.hom ≫ f) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  refine ⟨g ≫ e.inv, ⟨homotopyMk ((e.hom ▷ Δ[1]) ≫ H₁.h ≫ e.inv) ?_ ?_⟩,
    ⟨homotopyMk H₂.h ?_ H₂.h₁⟩⟩
  · rw [ι₀_comp_assoc, H₁.h₀_assoc, Category.assoc, Category.assoc]
  · rw [ι₁_comp_assoc, H₁.h₁_assoc, Category.id_comp, e.hom_inv_id]
  · rw [H₂.h₀, Category.assoc, e.inv_hom_id_assoc]

/-- A right fibration followed by an isomorphism is a right fibration. -/
lemma IsRightFibration.comp_iso {q : X ⟶ T} (hq : IsRightFibration q) (e : T ≅ T') :
    IsRightFibration (q ≫ e.hom) := by
  intro n i hi σ₀ τ h
  obtain ⟨σ, h₁, h₂⟩ := hq n i hi σ₀ (τ ≫ e.inv) (by
    rw [← Category.assoc, ← h, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id])
  exact ⟨σ, h₁, by rw [← Category.assoc, h₂, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

namespace mapOver

/-- The maps over `T` from `p` to `q` are the maps over `T'` from `p ≫ e` to `q ≫ e`, for an
isomorphism `e : T ≅ T'`. -/
noncomputable def postcompIso (p : S ⟶ T) (q : X ⟶ T) (e : T ≅ T') {p' : S ⟶ T'}
    (hp : p ≫ e.hom = p') : mapOver p q ≅ mapOver p' (q ≫ e.hom) where
  hom :=
    { app := fun n => ↾fun h => ⟨h.1, by rw [← Category.assoc, h.2, Category.assoc, hp]⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun n => ↾fun h => ⟨h.1, (cancel_mono e.hom).1
        ((Category.assoc _ _ _).trans (h.2.trans
          ((congrArg (fst S _ ≫ ·) hp.symm).trans (Category.assoc _ _ _).symm)))⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Composition with an isomorphism `i : S ≅ T` over `B`, as an isomorphism
`Map_B(T, X) ≅ Map_B(S, X)`. -/
noncomputable def precompIso {B : SSet.{u}} (i : S ≅ T) {p : S ⟶ B} {π : T ⟶ B}
    (hi : i.hom ≫ π = p) (q : X ⟶ B) : mapOver π q ≅ mapOver p q where
  hom := precomp i.hom hi q
  inv := precomp i.inv (by rw [← hi, i.inv_hom_id_assoc]) q
  hom_inv_id := by
    apply hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precomp_ev,
      whisker_exchange_assoc, whiskerLeft_precomp_ev, ← comp_whiskerRight_assoc, i.inv_hom_id,
      id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  inv_hom_id := by
    apply hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precomp_ev,
      whisker_exchange_assoc, whiskerLeft_precomp_ev, ← comp_whiskerRight_assoc, i.hom_inv_id,
      id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end mapOver

/-- A map is cofinal exactly when its composite with an isomorphism of the source is. -/
theorem isCofinal_iso_comp_iff (a : S' ≅ S) (p : S ⟶ T) :
    IsCofinal (a.hom ≫ p) ↔ IsCofinal p := by
  constructor
  · intro h X q hq
    have e : mapOver.restrict p q =
        mapOver.restrict (a.hom ≫ p) q ≫ (mapOver.precompIso a rfl q).inv := by
      rw [← mapOver.restrict_comp_precomp a.hom p q, Category.assoc]
      exact ((congrArg (mapOver.restrict p q ≫ ·) (mapOver.precompIso a rfl q).hom_inv_id).trans
        (Category.comp_id _)).symm
    rw [e]
    exact (h X q hq).comp_iso (mapOver.precompIso a rfl q).symm
  · intro h X q hq
    rw [← mapOver.restrict_comp_precomp a.hom p q]
    exact (h X q hq).comp_iso (mapOver.precompIso a rfl q)

/-- A cofinal map followed by an isomorphism is cofinal. -/
theorem IsCofinal.comp_iso {p : S ⟶ T} (hp : IsCofinal p) (b : T ≅ T') :
    IsCofinal (p ≫ b.hom) := by
  intro X q' hq'
  obtain ⟨q, rfl⟩ : ∃ q : X ⟶ T, q' = q ≫ b.hom :=
    ⟨q' ≫ b.inv, by rw [Category.assoc, b.inv_hom_id, Category.comp_id]⟩
  have hq : IsRightFibration q := by
    have h := hq'.comp_iso b.symm
    rwa [Category.assoc, Iso.symm_hom, b.hom_inv_id, Category.comp_id] at h
  have e : mapOver.restrict (p ≫ b.hom) (q ≫ b.hom) =
      (mapOver.precompIso b (Category.comp_id b.hom) (q ≫ b.hom)).hom ≫
        (mapOver.postcompIso (𝟙 T) q b (Category.id_comp b.hom)).inv ≫
          mapOver.restrict p q ≫ (mapOver.postcompIso p q b rfl).hom := by
    rw [← mapOver.restrict_comp_precomp p b.hom (q ≫ b.hom)]
    rfl
  rw [e]
  exact (((hp X q hq).comp_iso (mapOver.postcompIso p q b rfl)).iso_comp
    (mapOver.postcompIso (𝟙 T) q b (Category.id_comp b.hom)).symm).iso_comp
    (mapOver.precompIso b (Category.comp_id b.hom) (q ≫ b.hom))

/-- A map is cofinal exactly when its composite with an isomorphism of the target is. -/
theorem isCofinal_comp_iso_iff (p : S ⟶ T) (b : T ≅ T') :
    IsCofinal (p ≫ b.hom) ↔ IsCofinal p := by
  refine ⟨fun h => ?_, fun h => h.comp_iso b⟩
  have h' := h.comp_iso b.symm
  rwa [Category.assoc, Iso.symm_hom, b.hom_inv_id, Category.comp_id] at h'

end InfinityCat
