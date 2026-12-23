import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# The closed subscheme cut out by global functions

A map to a scheme factors through the closed subscheme cut out by a set of global functions
exactly when it pulls them back to zero, and a global function vanishes when it pulls back to
zero along every map from an affine scheme.

## Main results

* `LanglandsSpectral.appTop_subschemeι_eq_zero`: the functions vanish on the subscheme.
* `LanglandsSpectral.exists_lift_subscheme`: the universal property.
* `LanglandsSpectral.eq_zero_of_forall_spec`: vanishing is seen on affine schemes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace LanglandsSpectral

variable {X Z : Scheme.{u}}

/-- A global function that vanishes on every member of a covering family of opens is zero. -/
theorem eq_zero_of_cover {ι : Type u} (U : ι → Z.Opens) (hU : ∀ z : Z, ∃ i, z ∈ U i)
    {a : Γ(Z, ⊤)} (h : ∀ i, Z.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op a = 0) : a = 0 :=
  Z.sheaf.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top)
    (fun z _ => Opens.mem_iSup.2 (hU z)) a 0 fun i => (h i).trans (map_zero _).symm

/-- **A global function that pulls back to zero along every map from an affine scheme is zero.** -/
theorem eq_zero_of_forall_spec {a : Γ(Z, ⊤)}
    (h : ∀ U : Z.Opens, ∀ hU : IsAffineOpen U, hU.fromSpec.appTop a = 0) : a = 0 := by
  refine eq_zero_of_cover (fun U : Z.affineOpens => (U : Z.Opens)) (fun z => ?_) fun U => ?_
  · obtain ⟨_, ⟨U, hU, rfl⟩, hz, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    exact ⟨⟨U, hU⟩, hz⟩
  · obtain ⟨U, hU⟩ := U
    have h' := h U hU
    rw [Scheme.Hom.appTop, hU.fromSpec_app_of_le ⊤ le_top] at h'
    have : IsIso ((Spec Γ(Z, U)).presheaf.map
        (homOfLE (le_top : hU.fromSpec ⁻¹ᵁ (⊤ : Z.Opens) ≤ ⊤)).op) :=
      inferInstanceAs (IsIso ((Spec Γ(Z, U)).presheaf.map (𝟙 _)))
    refine (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso Γ(Z, U)).inv ≫
      (Spec Γ(Z, U)).presheaf.map (homOfLE (le_top : hU.fromSpec ⁻¹ᵁ (⊤ : Z.Opens) ≤ ⊤)).op)).1
        (h'.trans (map_zero _).symm)

variable (S : Set Γ(X, ⊤))

/-- The functions vanish on the subscheme they cut out. -/
theorem appTop_subschemeι_eq_zero {a : Γ(X, ⊤)} (ha : a ∈ S) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span S)).subschemeι.appTop a = 0 := by
  set I := Scheme.IdealSheafData.ofIdealTop (Ideal.span S)
  refine eq_zero_of_cover (fun U : X.affineOpens => I.subschemeι ⁻¹ᵁ U.1) (fun z => ?_) fun U => ?_
  · obtain ⟨_, ⟨U, hU, rfl⟩, hz, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (I.subschemeι z)) isOpen_univ
    exact ⟨⟨U, hU⟩, hz⟩
  · have h : X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op a ∈ I.ideal U :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ha)
    rw [← I.ker_subschemeι] at h
    refine Eq.trans ?_ (Scheme.Hom.ideal_ker_le _ U h)
    exact (ConcreteCategory.congr_hom (I.subschemeι.naturality (homOfLE le_top).op) a).symm

/-- The ideal sheaf of functions that a map pulls back to zero is in its kernel. -/
theorem ofIdealTop_le_ker (z : Z ⟶ X) (h : ∀ a ∈ S, z.appTop a = 0) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span S) ≤ z.ker := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.2 fun U => ?_
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  refine RingHom.mem_ker.2 ?_
  exact (ConcreteCategory.congr_hom (z.naturality (homOfLE le_top).op) a).trans
    ((congrArg (Z.presheaf.map ((Opens.map z.base).map (homOfLE le_top)).op).hom (h a ha)).trans
      (map_zero _))

/-- **A map that pulls the functions back to zero factors through the subscheme.** -/
theorem exists_lift_subscheme (z : Z ⟶ X) (h : ∀ a ∈ S, z.appTop a = 0) :
    ∃ w, w ≫ (Scheme.IdealSheafData.ofIdealTop (Ideal.span S)).subschemeι = z :=
  ⟨IsClosedImmersion.lift _ z ((Scheme.IdealSheafData.ker_subschemeι _).le.trans
    (ofIdealTop_le_ker S z h)), IsClosedImmersion.lift_fac _ _ _⟩

omit S in
/-- A map to an affine scheme factors through a closed subscheme when it pulls the functions
vanishing there back to zero. -/
theorem exists_lift_of_isAffine [IsAffine X] {W : Scheme.{u}} (i : W ⟶ X) [IsClosedImmersion i]
    (z : Z ⟶ X) (h : ∀ a, i.appTop a = 0 → z.appTop a = 0) : ∃ w, w ≫ i = z := by
  refine ⟨IsClosedImmersion.lift i z ?_, IsClosedImmersion.lift_fac _ _ _⟩
  rw [Scheme.ker_of_isAffine, ← Ideal.span_eq (RingHom.ker i.appTop.hom)]
  exact ofIdealTop_le_ker _ z fun a ha => h a (RingHom.mem_ker.1 ha)

end LanglandsSpectral
