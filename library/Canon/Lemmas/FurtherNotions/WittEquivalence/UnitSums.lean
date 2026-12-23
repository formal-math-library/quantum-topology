import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.TensorCat.FullOfUnit

/-!
# Images of direct sums of copies of the unit

Let `E` be a monoidal category in which every object is a finite direct sum of copies of the unit,
as in the category of finite-dimensional vector spaces.  The image of an additive monoidal functor
from `E` is the class of finite direct sums of copies of the unit of the target.  These objects are
transparent, and they are all the transparent objects exactly when the Müger centre is trivial.

## Main results

* `TensorCat.essImage_iff_unit_sum`: the image of `E`.
* `TensorCat.full_of_unit_sum`: a linear monoidal functor between fusion categories from `E` is
  full.
* `TensorCat.essImage_eq_mugerCenter_iff`: the image is the Müger centre exactly when this is
  trivial.
* `TensorCat.isFusion_of_fullyFaithful`: a multifusion category with a fully faithful functor from a
  fusion category is fusion.
-/

universe w v v₁ u u₁

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

variable {E : Type u} [Category.{v} E] [Preadditive E] [MonoidalCategory E] {B : Type u₁}
  [Category.{v₁} B] [Preadditive B] [MonoidalCategory B]

/-- The image under a monoidal functor of a direct sum of copies of the unit. -/
def mapUnitBicone (e : E ⥤ B) [e.Monoidal] [e.Additive] {n : ℕ} (b : Bicone fun _ : Fin n => 𝟙_ E) :
    Bicone fun _ : Fin n => 𝟙_ B where
  pt := e.obj b.pt
  π t := e.map (b.π t) ≫ η e
  ι t := ε e ≫ e.map (b.ι t)
  ι_π s t := by
    by_cases h : s = t
    · subst h
      rw [Category.assoc, ← e.map_comp_assoc, bicone_ι_π_self]
      simp
    · rw [Category.assoc, ← e.map_comp_assoc, bicone_ι_π_ne b h]
      simp [h]

/-- The image of a direct sum is one. -/
theorem nonempty_isBilimit_mapUnitBicone (e : E ⥤ B) [e.Monoidal] [e.Additive] {n : ℕ}
    {b : Bicone fun _ : Fin n => 𝟙_ E} (hb : b.IsBilimit) :
    Nonempty (mapUnitBicone e b).IsBilimit :=
  ⟨isBilimitOfTotal _ (by
    change ∑ t, (e.map (b.π t) ≫ η e) ≫ ε e ≫ e.map (b.ι t) = 𝟙 (e.obj b.pt)
    simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, ← e.map_comp, ← e.map_sum]
    rw [IsBilimit.total hb, e.map_id])⟩

/-- If every object of `E` is a finite direct sum of copies of the unit, then so is every object in
the image of an additive monoidal functor from `E`, and all of these are in the image. -/
theorem essImage_iff_unit_sum [HasFiniteBiproducts E]
    (hE : ∀ X : E, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ E),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) (e : E ⥤ B) [e.Monoidal] [e.Additive] (Y : B) :
    e.essImage Y ↔ ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ B),
      Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt) := by
  constructor
  · rintro ⟨X, ⟨i⟩⟩
    obtain ⟨n, b, ⟨hb⟩, ⟨j⟩⟩ := hE X
    exact ⟨n, mapUnitBicone e b, nonempty_isBilimit_mapUnitBicone e hb, ⟨i.symm ≪≫ e.mapIso j⟩⟩
  · rintro ⟨n, b, ⟨hb⟩, ⟨j⟩⟩
    obtain ⟨hc⟩ := nonempty_isBilimit_mapUnitBicone e
      (biproduct.isBilimit fun _ : Fin n => 𝟙_ E)
    exact ⟨_, ⟨hc.isLimit.conePointUniqueUpToIso hb.isLimit ≪≫ j.symm⟩⟩

/-- A finite direct sum of copies of the unit is transparent. -/
theorem mugerCenter_of_unit_sum [MonoidalPreadditive B] [BraidedCategory B] {Y : B}
    (hY : ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ B),
      Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt)) : mugerCenter B Y := by
  obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := hY
  exact fun Z _ => Centralize.of_iso_left i.symm
    (Centralize.of_isBilimit hb fun _ => centralize_unit_left Z)

/-- The image of `E` is the Müger centre exactly when the Müger centre is trivial. -/
theorem essImage_eq_mugerCenter_iff [HasFiniteBiproducts E]
    (hE : ∀ X : E, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ E),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) [MonoidalPreadditive B] [BraidedCategory B]
    (e : E ⥤ B) [e.Monoidal] [e.Additive] :
    e.essImage = mugerCenter B ↔ HasTrivialMugerCenter B := by
  constructor
  · intro h X hX
    rw [← h] at hX
    exact (essImage_iff_unit_sum hE e X).mp hX
  · intro h
    ext X
    rw [essImage_iff_unit_sum hE e X]
    exact ⟨mugerCenter_of_unit_sum, h X⟩

/-- A linear monoidal functor between fusion categories is full if every object of the source is a
finite direct sum of copies of the unit. -/
theorem full_of_unit_sum (k : Type w) [Field k] [Linear k E] [Linear k B] [IsFusion k E]
    [IsFusion k B] (hE : ∀ X : E, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ E),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) (e : E ⥤ B) [e.Monoidal] [e.Additive]
    [e.Linear k] : e.Full := by
  let _ : RigidCategory E := IsMultitensor.rigidCategory k E
  refine full_of_full_unit e (fun X => ⟨(Xᘁ : E), ⟨inferInstance⟩⟩) fun Z g => ?_
  obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := hE Z
  have hc (t : Fin n) : ∃ c : k, e.map (c • 𝟙 (𝟙_ E)) = g ≫ e.map (i.hom ≫ b.π t) := by
    obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := B)).2
      (ε e ≫ g ≫ e.map (i.hom ≫ b.π t) ≫ η e)
    refine ⟨c, ?_⟩
    have hc' : c • 𝟙 (𝟙_ B) = ε e ≫ g ≫ e.map (i.hom ≫ b.π t) ≫ η e := by
      rw [← hc, Algebra.algebraMap_eq_smul_one]
      rfl
    calc e.map (c • 𝟙 (𝟙_ E)) = η e ≫ (c • 𝟙 (𝟙_ B)) ≫ ε e := by
          simp [e.map_smul, Linear.smul_comp, Linear.comp_smul]
      _ = _ := by
          rw [hc']
          simp
  choose c hc using hc
  refine ⟨∑ t, (c t • 𝟙 (𝟙_ E)) ≫ b.ι t ≫ i.inv, ?_⟩
  simp only [e.map_sum, e.map_comp (c _ • 𝟙 (𝟙_ E)), hc, Category.assoc, ← e.map_comp,
    ← Preadditive.comp_sum, ← e.map_sum]
  simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp]
  rw [IsBilimit.total hb, Category.id_comp, i.hom_inv_id, e.map_id, Category.comp_id]

/-- A multifusion category with a fully faithful linear monoidal functor from a fusion category is
fusion: the endomorphisms of the two units agree. -/
theorem isFusion_of_fullyFaithful (k : Type w) [Field k] [Linear k E] [Linear k B] [IsFusion k E]
    (hB : IsMultifusion k B) (e : E ⥤ B) [e.Monoidal] [e.Additive] [e.Linear k] [e.Full]
    [e.Faithful] : IsFusion k B where
  toIsMultifusion := hB
  unit_end := by
    let g := (Functor.FullyFaithful.ofFullyFaithful e).homEquiv.trans
      (Iso.homCongr (Functor.Monoidal.εIso e).symm (Functor.Monoidal.εIso e).symm)
    have hg (r : k) : algebraMap k (End (𝟙_ B)) r = g (algebraMap k (End (𝟙_ E)) r) := by
      change r • 𝟙 (𝟙_ B) = ε e ≫ e.map (r • 𝟙 (𝟙_ E)) ≫ η e
      simp [Functor.map_smul]
    exact (funext hg : ⇑(algebraMap k (End (𝟙_ B))) = _) ▸ g.bijective.comp IsTensor.unit_end

end TensorCat
