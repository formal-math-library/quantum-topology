import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.ToInvSpace
import Canon.Lemmas.HigherCat.TriangleWitness
import Canon.Lemmas.StableMappingClass.PositiveBoundary.ComponentUnion

/-!
# Completeness of a simplicial space from a model of its levels

Let `V` be a simplicial space whose levels need not be Kan complexes, such as the levelwise nerves
of a simplicial category, and `η : V ⟶ X` a map to a simplicial space with Kan complexes as levels
that is a weak homotopy equivalence in every level.  If a union of components of `V_1` contains
every arrow of `V` that is a side of two triangles whose long sides lie in it, a first side of the
one and a second side of the other, and the identity arrows are a weak homotopy equivalence onto
this union, then it consists of the invertible arrows and `X` is complete.

## Main results

* `HigherCat.isWeakEquivalence_toInvSpace_of_isComponentUnion`
-/

universe u

open CategoryTheory Simplicial Opposite StableMappingClass.PositiveBoundary

namespace HigherCat

variable {V X : SimplicialObject SSet.{u}}

/-- **Completeness from a model of the levels.** -/
theorem isWeakEquivalence_toInvSpace_of_isComponentUnion {η : V ⟶ X}
    (hη : ∀ m : ℕ, IsWeakEquivalence (η.app (op ⦋m⦌))) (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    {A : (V _⦋1⦌).Subcomplex} (hA : IsComponentUnion A)
    (h : ∀ t t' : (V _⦋2⦌) _⦋0⦌, (V.δ 1).app _ t ∈ A.obj _ → (V.δ 1).app _ t' ∈ A.obj _ →
      SSet.π₀.mk ((V.δ 2).app _ t) = SSet.π₀.mk ((V.δ 0).app _ t') → (V.δ 2).app _ t ∈ A.obj _)
    (s : V _⦋0⦌ ⟶ (A : SSet)) (hs : s ≫ A.ι = V.σ 0) (hw : IsWeakEquivalence s) :
    IsWeakEquivalence (toInvSpace X) := by
  have hB : IsComponentUnion (invSpace X) := by
    rintro L v σ hσ i
    obtain ⟨j, hj⟩ := SimplexCategory.exists_eq_const_of_zero v.unop
    obtain rfl : v = (SimplexCategory.const ⦋0⦌ L.unop j).op := Quiver.Hom.unop_inj hj
    exact (isInvertible_congr_of_π₀_mk_eq hX (π₀_mk_vertex_eq σ j i)).1
      (isInvertible_of_mem_invSpace hσ)
  have hA' : ∀ w : (V _⦋0⦌) _⦋0⦌, (V.σ 0).app _ w ∈ A.obj _ := fun w => by
    rw [← hs]
    exact (s.app _ w).2
  have hπ : ∀ m, Function.Bijective (SSet.mapπ₀ (η.app (op ⦋m⦌))) := fun m =>
    (hη m).bijective_mapπ₀
  have nat : ∀ {k l : SimplexCategoryᵒᵖ} (f : k ⟶ l) (t : (V.obj k) _⦋0⦌),
      SSet.mapπ₀ (η.app l) (SSet.π₀.mk ((V.map f).app _ t)) =
        SSet.mapπ₀ (X.map f) (SSet.mapπ₀ (η.app k) (SSet.π₀.mk t)) := fun f t => by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality f) (op ⦋0⦌)) t)
  have hend : ∀ (f : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌) (v : (V _⦋1⦌) _⦋0⦌),
      SSet.π₀.mk ((X.σ 0).app _ ((X.map f).app _ ((η.app (op ⦋1⦌)).app _ v))) =
        SSet.mapπ₀ (η.app (op ⦋1⦌)) (SSet.π₀.mk ((V.σ 0).app _ ((V.map f).app _ v))) :=
    fun f v => by
      rw [SimplicialObject.σ, SimplicialObject.σ, nat, nat, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
        SSet.mapπ₀_mk]
  have hv : ∀ v : (V _⦋1⦌) _⦋0⦌, v ∈ A.obj _ ↔ IsInvertible X ((η.app (op ⦋1⦌)).app _ v) := by
    intro v
    constructor
    · intro hv
      let a : (A : SSet) _⦋0⦌ := ⟨v, hv⟩
      obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk a)
      obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
      refine (isInvertible_congr_of_π₀_mk_eq hX ?_).1
        (isInvertible_degenerate X ((η.app (op ⦋0⦌)).app _ w))
      have h₁ := congrArg (SSet.mapπ₀ A.ι) hc
      rw [← SSet.mapπ₀_comp_apply, hs, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁
      have h₂ := congrArg (SSet.mapπ₀ (η.app (op ⦋1⦌))) h₁
      rw [SimplicialObject.σ, nat, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₂
      exact h₂
    · intro hv
      obtain ⟨⟨t, ht, ht'⟩, u, hu, hu'⟩ := hv.exists_triangles
      obtain ⟨c, hc⟩ := (hπ 2).2 (SSet.π₀.mk t)
      obtain ⟨t₁, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨c, hc'⟩ := (hπ 2).2 (SSet.π₀.mk u)
      obtain ⟨u₁, rfl⟩ := SSet.π₀.mk_surjective c
      have side : ∀ (i : Fin 3) {t₁ : (V _⦋2⦌) _⦋0⦌} {t : (X _⦋2⦌) _⦋0⦌} {a : (V _⦋1⦌) _⦋0⦌},
          SSet.mapπ₀ (η.app (op ⦋2⦌)) (SSet.π₀.mk t₁) = SSet.π₀.mk t →
          SSet.π₀.mk ((X.δ i).app _ t) = SSet.mapπ₀ (η.app (op ⦋1⦌)) (SSet.π₀.mk a) →
            SSet.π₀.mk ((V.δ i).app _ t₁) = SSet.π₀.mk a := fun i _ _ _ h₁ h₂ => (hπ 1).1 <| by
        rw [SimplicialObject.δ, nat, h₁, SSet.mapπ₀_mk]
        exact h₂
      have e₂ := side 2 hc (ht.trans (SSet.mapπ₀_mk _ _).symm)
      have e₀ := side 0 hc' (hu.trans (SSet.mapπ₀_mk _ _).symm)
      have e₁ := side 1 hc (ht'.trans (hend _ v))
      have e₁' := side 1 hc' (hu'.trans (hend _ v))
      exact (hA.mem_iff_of_π₀_eq e₂).1 (h t₁ u₁ ((hA.mem_iff_of_π₀_eq e₁).2 (hA' _))
        ((hA.mem_iff_of_π₀_eq e₁').2 (hA' _)) (e₂.trans e₀.symm))
  have hmem : ∀ L (σ : (V _⦋1⦌).obj L), σ ∈ A.obj L ↔
      (η.app (op ⦋1⦌)).app L σ ∈ (invSpace X).obj L := by
    intro L σ
    let v : L ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ L.unop 0).op
    refine (hA.map_mem_iff v σ).symm.trans (Iff.trans ?_ (hB.map_mem_iff v _))
    refine (hv _).trans ?_
    rw [← NatTrans.naturality_apply]
    refine ⟨fun h i => ?_, isInvertible_of_mem_invSpace⟩
    rwa [show SimplexCategory.const ⦋0⦌ _ i = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  let f : (A : SSet) ⟶ (invSpace X : SSet.{u}) := SSet.Subcomplex.lift (A.ι ≫ η.app (op ⦋1⦌))
    (by rintro L _ ⟨σ, rfl⟩; exact (hmem L _).1 σ.2)
  have hfι : f ≫ (invSpace X).ι = A.ι ≫ η.app (op ⦋1⦌) := SSet.Subcomplex.lift_ι _ _
  have hf : IsWeakEquivalence f := hB.isWeakEquivalence_lift (hη 1) f hfι hmem
  refine (hη 0).of_comp_left ?_
  have e : η.app (op ⦋0⦌) ≫ toInvSpace X = s ≫ f := by
    rw [← cancel_mono (invSpace X).ι, Category.assoc, Category.assoc, toInvSpace_ι, hfι,
      reassoc_of% hs]
    exact (η.naturality _).symm
  exact e ▸ hw.comp hf

end HigherCat
