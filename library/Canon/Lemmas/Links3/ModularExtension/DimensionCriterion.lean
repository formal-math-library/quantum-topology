import Canon.Lemmas.ModularExtension.Minimal.SlightlyDegenerateDimension

/-!
# The dimension criterion for minimal extensions

Let `ι : C ⥤ M` be a linear braided full embedding of a braided fusion category `C` in a braided
fusion category `M` with trivial Müger centre.  The image of `C` centralizes the image of the Müger
centre `Z₂(C)`, and it is the whole centralizer exactly when `dim M = dim C * dim Z₂(C)`.

* `Published3.isMinimalExtension_iff_globalDim_eq`: the criterion.
-/

universe v₁ v₂ u₁ u₂

namespace Published3

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M]

/-- **The dimension criterion.**  A linear braided full embedding of a braided fusion category `C`
in a braided fusion category with trivial Müger centre is a minimal extension exactly when the
dimension of the larger category is that of `C` times that of the Müger centre of `C`. -/
theorem isMinimalExtension_iff_globalDim_eq (ι : C ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
    [ι.Full] [ι.Faithful] (hM : HasTrivialMugerCenter M) :
    IsMinimalExtension ι ↔
      globalDim ℂ M = globalDim ℂ C * globalDim ℂ (mugerCenter C).FullSubcategory := by
  classical
  have hfin : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian ℂ M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have : Limits.HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts ℂ C
  let _ := IsLocallyFinite.toAbelian ℂ C
  let _ := IsLocallyFinite.toAbelian ℂ M
  have := isFusion_mugerCenter ℂ (C := C)
  have : Limits.HasFiniteBiproducts (mugerCenter C).FullSubcategory :=
    IsLocallyFinite.hasFiniteBiproducts ℂ _
  let _ := IsLocallyFinite.toAbelian ℂ (mugerCenter C).FullSubcategory
  have hmap : (mugerCenter C).map ι = ((mugerCenter C).ι ⋙ ι).essImage := by
    ext Y
    constructor
    · rintro ⟨X, hX, ⟨e⟩⟩
      exact ⟨⟨X, hX⟩, ⟨e⟩⟩
    · rintro ⟨X, ⟨e⟩⟩
      exact ⟨X.obj, X.property, ⟨e⟩⟩
  have hD : IsThickMonoidal ι.essImage := isThickMonoidal_essImage ι
  have hZ : IsThickMonoidal ((mugerCenter C).map ι) := by
    rw [hmap]
    exact isThickMonoidal_essImage _
  have hle : ι.essImage ≤ centralizer ((mugerCenter C).map ι) := by
    rintro _ ⟨X, ⟨x⟩⟩ _ ⟨Y, hY, ⟨y⟩⟩
    exact ((Centralize.map ι (((mugerCenter_iff C).1 hY X).symm)).of_iso_left x).of_iso_right y
  let K : Finset (SimpleClass M) := Finset.univ.filter fun a => ι.essImage a.out
  let L : Finset (SimpleClass M) :=
    Finset.univ.filter fun a => centralizer ((mugerCenter C).map ι) a.out
  have hLL : globalDim ℂ (mugerCenter C).FullSubcategory * ∑ a ∈ L, squaredNorm ℂ a.out =
      globalDim ℂ M := by
    rw [globalDim_eq_sum_essImage ((mugerCenter C).ι ⋙ ι)]
    simp only [← hmap]
    exact sum_squaredNorm_mul_sum_centralizer ℂ hM ((mugerCenter C).map ι)
  have hunit : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  obtain ⟨e⟩ : Nonempty ((SimpleClass.mk (𝟙_ M)).out ≅ 𝟙_ M) := SimpleClass.nonempty_out_mk_iso _
  have hZ0 : globalDim ℂ (mugerCenter C).FullSubcategory ≠ 0 := by
    rw [globalDim_eq_sum_essImage ((mugerCenter C).ι ⋙ ι)]
    exact sum_squaredNorm_ne_zero ℂ _ ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ((mugerCenter C).ι ⋙ ι).essImage.prop_of_iso e.symm
        ⟨𝟙_ _, ⟨(Functor.Monoidal.εIso ((mugerCenter C).ι ⋙ ι)).symm⟩⟩⟩⟩
  have hsub : K ⊆ L := fun a ha =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hle _ (Finset.mem_filter.1 ha).2⟩
  have hiff : IsMinimalExtension ι ↔ centralizer ((mugerCenter C).map ι) = ι.essImage :=
    ⟨fun h => h.centralizer_map_mugerCenter, fun h => ⟨‹_›, hM, ‹_›, ‹_›, ‹_›, ‹_›, h⟩⟩
  rw [hiff, ← hLL, mul_comm (globalDim ℂ C), globalDim_eq_sum_essImage ι]
  refine ⟨fun h => by simp only [L, h], fun h => le_antisymm (fun V hV => ?_) hle⟩
  have h1 : ∑ a ∈ L, squaredNorm ℂ a.out = ∑ a ∈ K, squaredNorm ℂ a.out := mul_left_cancel₀ hZ0 h
  rw [← Finset.sum_sdiff hsub] at h1
  obtain ⟨Dec⟩ := nonempty_decomposition_out ℂ V
  refine IsThickMonoidal.prop_of_decomposition _ Dec fun j => ?_
  by_contra hj
  have hjL : centralizer ((mugerCenter C).map ι) (Dec.idx j).out :=
    centralizer_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩ hV
  exact sum_squaredNorm_ne_zero ℂ _ ⟨Dec.idx j, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2
    ⟨Finset.mem_univ _, hjL⟩, fun h' => hj (Finset.mem_filter.1 h').2⟩⟩ (add_eq_right.1 h1)

end Published3
