import Canon.DefectTQFT.FusionStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.UnitGrading
import Canon.Lemmas.TensorCat.GFusion.NonDegenerate
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# Representatives of the simple objects, sorted by degrees

Systems of representatives of simple objects to which the state sum of a graded fusion category
applies.

* `FurtherTheory.fusionStateSum_eq`: for such a system the state sum is the weighted sum
  `DefectTQFT.relativeStateSum` over the colourings with colours of the given degrees.
* `FurtherTheory.isGradedColours_of_existsUnique`: of a finite semisimple spherical category, all in
  the one degree of a trivial group.
* `FurtherTheory.isGradedColours_of_isGFusion`: of a fusion graded category, in every degree.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT

universe u v u₁ v' w'

noncomputable section

namespace FurtherTheory

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

section Colours

variable {J : Type w'} {S : J → {X : C // IsSimpleObject k X}} {G : Type v'} [Group G]
  {I : G → Finset J} [IsAdditiveSpherical k C] {V U₀ U₁ : Type} [LinearOrder V] [Fintype V]
  [LinearOrder U₀] [LinearOrder U₁] [Fintype U₁]

/-- In the domain the state sum is the weighted sum over the colourings by the colours of the
given degrees, the colours of degree one giving the weight of the vertices. -/
theorem fusionStateSum_eq (h : IsGradedColours k S I) (K : PreAbstractSimplicialComplex V)
    (ℓ : K.OrdEdge → G) (P : Set (Fin 4 → V)) (K₀ : PreAbstractSimplicialComplex U₀)
    (ℓ₀ : K₀.OrdEdge → G) (ι₀ : U₀ → V) (K₁ : PreAbstractSimplicialComplex U₁)
    (ℓ₁ : K₁.OrdEdge → G) (ι₁ : U₁ → V) :
    fusionStateSum k S I K ℓ P K₀ ℓ₀ ι₀ K₁ ℓ₁ ι₁ =
      relativeStateSum k S (I 1) K (fun e => I (ℓ e)) P K₀ (fun e => I (ℓ₀ e)) ι₀ K₁
        (fun e => I (ℓ₁ e)) ι₁ :=
  funext fun _ => funext fun _ => if_pos h

end Colours

/-- A finite system of representatives of the simple objects of a semisimple spherical category
has one degree, that of a trivial group. -/
theorem isGradedColours_of_existsUnique (G : Type v') [Group G] [Subsingleton G] {J : Type w'}
    [Fintype J] {S : J → {X : C // IsSimpleObject k X}} (hC : IsSemisimpleSpherical k C)
    (hS : ∀ X : C, IsSimpleObject k X → ∃! j, Nonempty (X ≅ (S j : C))) :
    IsGradedColours k S fun _ : G => Finset.univ :=
  ⟨hC, hS, unitGrading C G, fun _ _ => iff_of_true (Finset.mem_univ _) trivial⟩

/-- Without a grading the state sum is the weighted sum over all colourings. -/
theorem fusionStateSum_of_subsingleton [IsAdditiveSpherical k C] {G : Type v'} [Group G]
    [Subsingleton G] {J : Type w'} [Fintype J] {S : J → {X : C // IsSimpleObject k X}}
    (hC : IsSemisimpleSpherical k C)
    (hS : ∀ X : C, IsSimpleObject k X → ∃! j, Nonempty (X ≅ (S j : C)))
    {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [Fintype U₀] [LinearOrder U₁]
    [Fintype U₁] (K : PreAbstractSimplicialComplex V) (ℓ : K.OrdEdge → G) (P : Set (Fin 4 → V))
    (K₀ : PreAbstractSimplicialComplex U₀) (ℓ₀ : K₀.OrdEdge → G) (ι₀ : U₀ → V)
    (K₁ : PreAbstractSimplicialComplex U₁) (ℓ₁ : K₁.OrdEdge → G) (ι₁ : U₁ → V) :
    fusionStateSum k S (fun _ : G => Finset.univ) K ℓ P K₀ ℓ₀ ι₀ K₁ ℓ₁ ι₁ =
      relativeStateSum k S Finset.univ K (fun _ => Finset.univ) P K₀ (fun _ => Finset.univ) ι₀ K₁
        (fun _ => Finset.univ) ι₁ :=
  fusionStateSum_eq (isGradedColours_of_existsUnique G hC hS) ..

variable {G : Type v'} [Group G] {γ : Grading G C} {n : G → ℕ} {S : ∀ a, Fin (n a) → C}

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The representatives of all degrees of a fusion graded category split it. -/
theorem isSplittingFamily_sigma (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) :
    IsSplittingFamily k fun j : Σ a, Fin (n a) => S j.1 j.2 := by
  have h := Grading.isRepresentativeSet_of_forall hS
  refine isSplittingFamily_iff.2 ⟨fun j => h.end_scalar j.1 j.2, h.eq_zero, fun X => ?_⟩
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_decomposition X
  refine ⟨m, fun l => ⟨s l, e.hom ≫ b.π l, b.ι l ≫ e.inv⟩, ?_⟩
  calc ∑ l, (e.hom ≫ b.π l) ≫ b.ι l ≫ e.inv = e.hom ≫ (∑ l, b.π l ≫ b.ι l) ≫ e.inv := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by rw [IsBilimit.total hb]; simp

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Over a trivial group the representatives of degree one are those of all simple objects. -/
theorem existsUnique_iso_neutral [Subsingleton G]
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) {X : C} (hX : IsSimpleObject k X) :
    ∃! i, Nonempty (X ≅ S 1 i) := by
  obtain ⟨⟨a, i⟩, hi, hu⟩ := (isSplittingFamily_sigma hS).existsUnique_iso hX
  obtain rfl := Subsingleton.elim a 1
  exact ⟨i, hi, fun j hj => eq_of_heq (Sigma.mk.inj_iff.1 (hu ⟨1, j⟩ hj)).2⟩

variable [IsAdditiveSpherical k C]

/-- A spherical fusion graded category is semisimple spherical. -/
theorem isSemisimpleSpherical_of_isGFusion (hγ : γ.IsGFusion k) : IsSemisimpleSpherical k C := by
  obtain ⟨n, S, hS⟩ := hγ.exists_representativeSet
  have h := isSplittingFamily_sigma hS.isRepresentativeSimples
  refine ⟨inferInstance, hγ.isNonDegenerate,
    Set.range fun j : Σ a, Fin (n a) => S j.1 j.2, h.of_complete ?_ ?_ ?_⟩
  · rintro ⟨_, j, rfl⟩
    exact h.isSimpleObject j
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hij
    exact Subtype.ext (congrArg (fun j : Σ a, Fin (n a) => S j.1 j.2) (h.2.1 i j hij))
  · intro X hX
    obtain ⟨j, hj⟩ := h.exists_iso hX
    exact ⟨⟨_, j, rfl⟩, hj⟩

/-- The representatives of all degrees of a spherical fusion graded category, sorted by their
degrees. -/
theorem isGradedColours_of_isGFusion (hγ : γ.IsGFusion k)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) :
    IsGradedColours k (fun j : Σ a, Fin (n a) =>
        (⟨S j.1 j.2, (hS j.1).end_scalar j.2⟩ : {X : C // IsSimpleObject k X}))
      fun a => (Finset.univ : Finset (Fin (n a))).map ⟨Sigma.mk a, sigma_mk_injective⟩ := by
  refine ⟨isSemisimpleSpherical_of_isGFusion hγ,
    fun X hX => (isSplittingFamily_sigma hS).existsUnique_iso hX, γ, fun g j => ⟨fun h => ?_,
      fun h => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h
    exact (hS g).mem i
  · obtain ⟨a, i⟩ := j
    obtain rfl : a = g := by
      by_contra hne
      exact (isSplittingFamily_sigma hS).id_ne_zero ⟨a, i⟩
        (γ.eq_zero_of_ne hne ((hS a).mem i) h _)
    exact Finset.mem_map_of_mem _ (Finset.mem_univ i)

end FurtherTheory

end
