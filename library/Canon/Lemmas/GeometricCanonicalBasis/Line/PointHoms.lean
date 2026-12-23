import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Canon.Lemmas.GeometricCanonicalBasis.PointFree

/-!
# Morphisms to the constant sheaf on a geometric point

The endomorphisms of the constant sheaf on the spectrum of a field are the scalars, and every
nonzero lisse sheaf on a geometric point has a nonzero morphism to the constant sheaf.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- The endomorphisms of the constant sheaf on the spectrum of a field are the scalars. -/
theorem exists_smul_id_eq (φ : SheafOfModules.unit (coefficientSheaf ℓ (Spec (.of k))) ⟶
    SheafOfModules.unit _) : ∃ a : PadicAlgCl ℓ, a • 𝟙 _ = φ := by
  let T := Scheme.ProEt.mk (𝟙 (Spec (CommRingCat.of k)))
  have hT : IsTerminal T := IsTerminal.ofUniqueHom
    (fun V ↦ MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial) fun V m ↦
      MorphismProperty.Over.Hom.ext ((Category.comp_id _).symm.trans (MorphismProperty.Over.w m))
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  let s : ULift.{u + 1} (adicFunctions ℓ T.left) := unitHomEquivTerminal hT _ φ
  let x₀ : T.left := (default : Spec (CommRingCat.of k))
  refine ⟨s.down.1 x₀, (unitHomEquivTerminal hT _).injective
    (ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_)))⟩
  exact (mul_one (s.down.1 x₀)).trans (congrArg s.down.1 (Subsingleton.elim _ x))

variable {X : Scheme.{u}} {V : AdicSheaf ℓ X} {I : Type (u + 1)}

/-- The projections and inclusions of a free sheaf of finite rank. -/
theorem exists_sum_comp_eq_id [Fintype I] (v : V ≅ SheafOfModules.free I) :
    ∃ (π : I → (V ⟶ SheafOfModules.unit _)) (ι : I → (SheafOfModules.unit _ ⟶ V)),
      ∑ i, π i ≫ ι i = 𝟙 V ∧ ∀ i, ι i ≫ π i = 𝟙 _ := by
  classical
  let δ (j : I) : SheafOfModules.free I ⟶ SheafOfModules.unit (coefficientSheaf ℓ X) :=
    Sigma.desc fun i ↦ if i = j then 𝟙 _ else 0
  have hδ (i j : I) : SheafOfModules.ιFree i ≫ δ j = if i = j then 𝟙 _ else 0 := Sigma.ι_desc _ _
  have h : ∑ j, δ j ≫ SheafOfModules.ιFree j = 𝟙 (SheafOfModules.free I : AdicSheaf ℓ X) := by
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ fun i ↦ ?_
    change SheafOfModules.ιFree i ≫ _ = SheafOfModules.ιFree i ≫ _
    simp [Preadditive.comp_sum, ← Category.assoc, hδ, ite_comp]
  refine ⟨fun i ↦ v.hom ≫ δ i, fun i ↦ SheafOfModules.ιFree i ≫ v.inv, ?_, fun i ↦ ?_⟩
  · calc ∑ i, (v.hom ≫ δ i) ≫ SheafOfModules.ιFree i ≫ v.inv
        = v.hom ≫ (∑ i, δ i ≫ SheafOfModules.ιFree i) ≫ v.inv := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = 𝟙 V := by rw [h, Category.id_comp, v.hom_inv_id]
  · rw [Category.assoc, v.inv_hom_id_assoc, hδ, if_pos rfl]

/-- Let `G` be a linear functor from the sheaves on a scheme to those on a point that preserves the
constant sheaf. Then it is full on the morphisms from free sheaves of finite rank to the constant
sheaf. -/
theorem exists_map_eq_of_iso_free {G : AdicSheaf ℓ X ⥤ AdicSheaf ℓ (Spec (.of k))}
    [G.Additive] [G.Linear (PadicAlgCl ℓ)]
    (e : G.obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _) [Finite I]
    (v : V ≅ SheafOfModules.free I) (μ : G.obj V ⟶ G.obj (SheafOfModules.unit _)) :
    ∃ μ₀, G.map μ₀ = μ := by
  have := Fintype.ofFinite I
  obtain ⟨π, ι, h, -⟩ := exists_sum_comp_eq_id v
  choose a ha using fun i : I ↦ exists_smul_id_eq (e.inv ≫ (G.map (ι i) ≫ μ) ≫ e.hom)
  have h' (i : I) : G.map (ι i) ≫ μ = a i • 𝟙 _ := by
    rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, ← ha]
    simp
  refine ⟨∑ i, a i • π i, ?_⟩
  calc G.map (∑ i, a i • π i) = ∑ i, G.map (π i) ≫ G.map (ι i) ≫ μ := by
        simp [h', G.map_sum, Functor.map_smul]
    _ = G.map (∑ i, π i ≫ ι i) ≫ μ := by
        simp only [G.map_sum, Preadditive.sum_comp, G.map_comp, Category.assoc]
    _ = μ := by rw [h, G.map_id, Category.id_comp]

/-- A nonzero lisse sheaf on a geometric point has a nonzero morphism to the constant sheaf. -/
theorem exists_ne_zero_of_isLisse [IsAlgClosed k] {F : AdicSheaf ℓ (Spec (.of k))} (hF : F.IsLisse)
    (h : ¬ IsZero F) : ∃ φ : F ⟶ SheafOfModules.unit _, φ ≠ 0 := by
  obtain ⟨I, hI, ⟨v⟩⟩ := exists_iso_free_of_isLisse hF
  have := Fintype.ofFinite I
  obtain ⟨π, ι, h', -⟩ := exists_sum_comp_eq_id v
  by_contra! hπ
  refine h ((IsZero.iff_id_eq_zero _).2 (h'.symm.trans (Finset.sum_eq_zero fun i _ ↦ ?_)))
  rw [hπ (π i), zero_comp]

end ComparisonTheorems.GeometricCanonicalBasis
