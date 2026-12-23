import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.SymmetricMonoidal
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraAdjunction

/-!
# The algebra objects of connective complexes among those of all complexes

The members of the tuples of a commutative algebra object are equivalent to its underlying
object, so they are connective when it is.  The algebra objects of connective complexes are
therefore the full part of those of all complexes with connective underlying complex.

## Main results

* `LanglandsSpectral.connective_tuples_of_forget`: the tuples of a connective algebra object.
* `LanglandsSpectral.isFullInclusion_connectiveAlgebrasMap`: the full inclusion.
* `LanglandsSpectral.exists_lift_connectiveAlgebras`: maps with connective values factor through.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [Field k] [CharZero k]

/-- The tuples all of whose members have homology in degrees at least zero alone. -/
abbrev connectiveTuples : Set ((Vect k : SSet.{u + 1}) _⦋0⦌) :=
  {x | ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf x.1).obj a).toDGModule.HomologyVanishes i}

/-- The inclusion of connective complexes, between symmetric monoidal infinity-categories. -/
theorem isSymmetricMonoidalFunctor_connectiveVect_ι :
    IsSymmetricMonoidalFunctor
      (⟨connectiveVect k, connectiveVectProj k, isSymmetricMonoidal_connectiveVectProj k⟩ :
        SymmetricMonoidalInfinityCategory.{u + 1})
      ⟨Vect k, vectProj k, let : Algebra ℚ k := DivisionRing.toRatAlgebra
        isSymmetricMonoidal_modProj (groundSemifree k)⟩
      (connectiveVect k).ι :=
  isSymMonFunctor_connectiveVect_ι k

/-- The algebra objects of connective complexes as algebra objects of complexes. -/
abbrev connectiveAlgebrasMap :
    (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
      commutativeAlgebras (vectProj k) :=
  algebrasMap (isSymmetricMonoidalFunctor_connectiveVect_ι k)

/-- **The tuples of an algebra object with connective underlying complex are connective.** -/
theorem connective_tuples_of_forget {t : NFin.{u + 1} ⟶ (Vect k : SSet.{u + 1})}
    (ht : IsOperadMap (𝟙 _) (vectProj k) t)
    (h₁ : t.app _ (NFin.pt.{u + 1} 1) ∈ connectiveTuples k) (b : NFin.{u + 1} _⦋0⦌) :
    t.app _ b ∈ connectiveTuples k := by
  let R := groundSemifree k
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective b
  have hp : IsCoCartesianFibration (vectProj k) :=
    (isSymmetricMonoidal_modProj R).isCoCartesianFibration
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have htp : ∀ {d} z, (vectProj k).app d (t.app d z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app ht.1 _) z
  obtain ⟨x, hx⟩ : ∃ x : (fibre (vectProj k) (NFin.pt.{u + 1} n) : SSet.{u + 1}) _⦋0⦌,
      x.1 = t.app _ (NFin.pt n) :=
    ⟨⟨t.app _ (NFin.pt n), (vertex_mem_fibre_iff _ _ _).2 (htp _)⟩, rfl⟩
  let x₁ : (fibre (vectProj k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨t.app _ (NFin.pt 1), (vertex_mem_fibre_iff _ _ _).2 (htp _)⟩
  show t.app _ (NFin.pt n) ∈ connectiveTuples k
  rw [← hx]
  intro a l hl
  revert a
  rw [tupleOf_fibre_pt x]
  intro i
  obtain ⟨τ, hτ, hτ₀, hτ₁⟩ := isAssociatedFunctor_memberMap R n i
  obtain ⟨j⟩ := hp.nonempty_iso_of_isCoCartesianEdge
    (e := t.app _ (NFin.rho.{u + 1} n i).edge) (x := x₁) (y := (memberMap R n i).app _ x)
    (ht.2 _ ⟨NFin.isInertEdge_rho n i, isCoCartesianEdge_id _⟩).2 (hτ.2 x)
    (by
      rw [htp, ← SSet.yonedaEquiv_comp, Category.assoc, hτ.1, lift_snd_assoc, Category.id_comp,
        Equiv.apply_symm_apply])
    (by
      rw [δ_one_component, hτ₀, ← δ_naturality_apply t, (NFin.rho n i).src_eq, ← hx]
      rfl)
    (by rw [← δ_naturality_apply t, (NFin.rho n i).tgt_eq])
    (by rw [δ_zero_component, hτ₁]; rfl)
  have h : ∀ a, ∀ i : ℤ, i < 0 →
      ((tupleOf ((moduleCategoryIncl R).app _ x₁)).obj a).toDGModule.HomologyVanishes i := h₁
  rw [tupleOf_moduleCategoryIncl R] at h
  obtain ⟨g, g', hgg⟩ := exists_maps_of_retract (Retract.ofIso j.symm)
  exact (h (⟨0, Nat.one_pos⟩ : Fin 1) l hl).of_maps g g' hgg

/-- **The algebra objects of connective complexes are a full part of those of all complexes.** -/
theorem isFullInclusion_connectiveAlgebrasMap : IsFullInclusion (connectiveAlgebrasMap k) := by
  have hi : IsFullInclusion (connectiveVect k).ι := isFullInclusion_infinityCat_fullSubcomplex _
  have hi' := hi.ihom (K := NFin.{u + 1})
  have := hi'.mono
  have hJ : connectiveAlgebrasMap k ≫ (operadAlgebras (𝟙 NFin.{u + 1}) (vectProj k)).ι =
      (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι ≫
        (ihom NFin.{u + 1}).map (connectiveVect k).ι := by
    dsimp only [connectiveAlgebrasMap, algebrasMap, sectionsPostcomposition]
    exact Subcomplex.lift_ι _ _
  refine ⟨mono_of_mono_fac hJ, fun {S} h hh => ?_⟩
  obtain ⟨h₀, hh₀⟩ := hi'.exists_lift (h ≫ (operadAlgebras (𝟙 _) (vectProj k)).ι) fun v => by
    obtain ⟨w, hw⟩ := hh v
    exact ⟨(operadAlgebras (𝟙 _) (connectiveVectProj k)).ι.app _ w,
      (ConcreteCategory.congr_hom (NatTrans.congr_app hJ _) w).symm.trans
        (congrArg ((operadAlgebras (𝟙 _) (vectProj k)).ι.app _) hw)⟩
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (π := connectiveVectProj k) (m := 𝟙 NFin.{u + 1})
    (P := IsOperadMap (𝟙 _) (connectiveVectProj k)) (MonoidalClosed.uncurry h₀) (by
      rw [connectiveVectProj, ← Category.assoc, ← MonoidalClosed.uncurry_natural_right, hh₀]
      exact uncurry_sections_comp
        (h ≫ Subcomplex.homOfLE (inf_le_left : operadAlgebras (𝟙 _) (vectProj k) ≤
          sections (vectProj k) (𝟙 _)))) fun v => by
      have hP : IsOperadMap (𝟙 _) (vectProj k)
          ((lift (𝟙 _) (SSet.const v) ≫ MonoidalClosed.uncurry h₀) ≫ (connectiveVect k).ι) := by
        rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, hh₀]
        refine (congrArg (IsOperadMap (𝟙 _) (vectProj k)) ?_).mpr
          (sectionsWith_vertex (π := vectProj k) (m := 𝟙 NFin.{u + 1})
            (P := IsOperadMap (𝟙 _) (vectProj k)) (h.app _ v)).2
        exact lift_const_uncurry_ι (π := vectProj k) (m := 𝟙 NFin.{u + 1})
          (P := IsOperadMap (𝟙 _) (vectProj k)) h v
      refine ⟨hP.1, fun e he => ⟨(hP.2 e he).1, ?_⟩⟩
      exact isCoCartesianEdge_fullSubcomplex_ι_comp (vectProj k) _ _ (hP.2 e he).2
  refine ⟨g, (cancel_mono (operadAlgebras (𝟙 _) (vectProj k)).ι).1 ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hJ).trans (Eq.trans ?_ hh₀))
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ (ihom NFin.{u + 1}).map (connectiveVect k).ι)
    (MonoidalClosed.uncurry_injective hg)

/-- **A map to the algebra objects of complexes with connective underlying complexes factors
through those of connective complexes.** -/
theorem exists_lift_connectiveAlgebras {S : SSet.{u + 1}}
    (f : S ⟶ (commutativeAlgebras (vectProj k) : SSet.{u + 1}))
    (hf : ∀ v, ((commutativeAlgebraForget (vectProj k)).app _ (f.app _ v)).1 ∈ connectiveTuples k) :
    ∃ g : S ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}),
      g ≫ connectiveAlgebrasMap k = f := by
  refine (isFullInclusion_connectiveAlgebrasMap k).exists_lift f fun v => ?_
  let t := (homVertexEquiv NFin.{u + 1} (Vect k : SSet.{u + 1})).symm (f.app _ v).1
  have ht : IsOperadMap (𝟙 _) (vectProj k) t := (sectionsWith_vertex (f.app _ v)).2
  have hT : ∀ b, t.app _ b ∈ connectiveTuples k := connective_tuples_of_forget k ht (by
    refine Eq.mp (congrArg (· ∈ connectiveTuples k) ?_) (hf v)
    exact (congrArg _ (Equiv.apply_symm_apply _ (f.app _ v).1).symm).trans
      (evalVertex_homVertexEquiv t (NFin.pt 1)))
  let t₀ : NFin.{u + 1} ⟶ (connectiveVect k : SSet.{u + 1}) :=
    Subcomplex.lift t (range_le_fullSubcomplex _ hT)
  have ht₀ : t₀ ≫ (connectiveVect k).ι = t := Subcomplex.lift_ι _ _
  have hO : IsOperadMap (𝟙 _) (connectiveVectProj k) t₀ :=
    ⟨ht.1, fun e he => ⟨(ht.2 e he).1,
      isCoCartesianEdge_fullSubcomplex_ι_comp (vectProj k) _ _ (ht.2 e he).2⟩⟩
  refine ⟨sectionVertex t₀ (hO.1) hO, Subtype.ext ((homVertexEquiv _ _).symm.injective ?_)⟩
  exact (homVertexEquiv_symm_sectionsPostcomposition _ _ _).trans
    ((congrArg (· ≫ (connectiveVect k).ι) (homVertexEquiv_symm_sectionVertex _ _ _)).trans ht₀)

end LanglandsSpectral

end
