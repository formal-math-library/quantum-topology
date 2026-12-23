import Canon.Lemmas.GeometricCanonicalBasis.LocalBasis

/-!
# Gluing of sections and local bases

Sections of sheaves of modules on the members of a covering sieve can be glued. Hence a finite
family of sections is a local basis if it is one on a covering sieve.
-/

universe v

open CategoryTheory Opposite

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type (v + 1)} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v + 1}}

section Restrict

variable (M : SheafOfModules.{v + 1} R)

/-- The restriction of sections of a sheaf of modules, as a map of abelian groups. -/
noncomputable def restrictHom {U V : C} (f : U ⟶ V) : M.val.obj (op V) →+ M.val.obj (op U) :=
  (M.val.restrictₛₗ f.op).toAddMonoidHom

/-- Restriction along the identity changes nothing. -/
@[simp]
theorem restrictHom_id {U : C} (s : M.val.obj (op U)) : restrictHom M (𝟙 U) s = s :=
  congrArg (fun f : M.val.presheaf.obj _ ⟶ _ ↦ f s) (M.val.presheaf.map_id _)

/-- Restriction along a composition is restriction in two steps. -/
@[simp]
theorem restrictHom_restrictHom {U V W : C} (g : W ⟶ U) (f : U ⟶ V) (s : M.val.obj (op V)) :
    restrictHom M g (restrictHom M f s) = restrictHom M (g ≫ f) s :=
  (M.val.map_comp_apply f.op g.op s).symm

/-- Restriction of a multiple of a section. -/
theorem restrictHom_smul {U V : C} (f : U ⟶ V) (a : R.obj.obj (op V)) (s : M.val.obj (op V)) :
    restrictHom M f (a • s) = R.obj.map f.op a • restrictHom M f s :=
  M.val.map_smul _ _ _

/-- Restriction of a linear combination of sections. -/
theorem restrictHom_sum_smul {I : Type*} [Fintype I] {U W : C} (g : W ⟶ U)
    (a : I → R.obj.obj (op U)) (e : I → M.val.obj (op U)) :
    restrictHom M g (∑ i, a i • e i) = ∑ i, R.obj.map g.op (a i) • restrictHom M g (e i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ restrictHom_smul M _ _ _

/-- Compatible sections on the members of a covering sieve come from one section. -/
theorem exists_restrictHom_eq {U : C} {S : Sieve U} (hS : S ∈ J U)
    (s : ∀ ⦃W : C⦄ (g : W ⟶ U), S g → M.val.obj (op W))
    (hs : ∀ ⦃W Z : C⦄ (g : W ⟶ U) (hg : S g) (h : Z ⟶ W),
      restrictHom M h (s g hg) = s (h ≫ g) (S.downward_closed hg h)) :
    ∃ t, ∀ ⦃W : C⦄ (g : W ⟶ U) (hg : S g), restrictHom M g t = s g hg := by
  have h := (isSheaf_iff_isSheaf_of_type J _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat)).1 M.isSheaf) S hS
  obtain ⟨t, ht, -⟩ := h (fun W g hg ↦ s g hg) <| by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    refine (hs f₁ h₁ g₁).trans (Eq.trans ?_ (hs f₂ h₂ g₂).symm)
    congr 1
  exact ⟨t, fun W g hg ↦ ht g hg⟩

/-- A section is determined by its restrictions to the members of a covering sieve. -/
theorem eq_of_restrictHom_eq {U : C} {S : Sieve U} (hS : S ∈ J U) {s t : M.val.obj (op U)}
    (h : ∀ ⦃W : C⦄ (g : W ⟶ U), S g → restrictHom M g s = restrictHom M g t) : s = t :=
  M.isSheaf.isSeparated U S hS s t fun _ g hg ↦ h g hg

end Restrict

section Basis

variable {M : SheafOfModules.{v + 1} R} {I : Type*} [Fintype I]

/-- Sections are a local basis if and only if over each object above theirs every section is a
unique linear combination of their restrictions. -/
theorem isLocalBasis_iff {V : C} {e : I → M.val.obj (op V)} : IsLocalBasis e ↔
    ∀ ⦃U : C⦄ (f : U ⟶ V), Function.Bijective fun a : I → R.obj.obj (op U) ↦
      ∑ i, a i • restrictHom M f (e i) :=
  .rfl

/-- A family of sections is a local basis if it is one on a covering sieve. -/
theorem IsLocalBasis.of_mem {V : C} {e : I → M.val.obj (op V)} {S : Sieve V} (hS : S ∈ J V)
    (h : ∀ ⦃W⦄ (f : W ⟶ V), S f → IsLocalBasis fun i ↦ restrictHom M f (e i)) : IsLocalBasis e := by
  refine isLocalBasis_iff.2 fun U f ↦ ?_
  have h (W : C) (g : W ⟶ U) (hg : S.pullback f g) :
      Function.Bijective fun a : I → R.obj.obj (op W) ↦ ∑ i, a i • restrictHom M (g ≫ f) (e i) := by
    simpa using isLocalBasis_iff.1 (h (g ≫ f) hg) (𝟙 W)
  have hT := J.pullback_stable f hS
  refine ⟨fun a b hab ↦ funext fun i ↦ eq_of_restrictHom_eq (SheafOfModules.unit R) hT
    fun W g hg ↦ ?_, fun s ↦ ?_⟩
  · refine congrFun ((h W g hg).1 (?_ : ∑ i, R.obj.map g.op (a i) • _ =
      ∑ i, R.obj.map g.op (b i) • _)) i
    simpa [restrictHom_smul] using congrArg (restrictHom M g) hab
  · choose a ha using fun W g hg ↦ (h W g hg).2 (restrictHom M g s)
    have hc (W Z : C) (g : W ⟶ U) (hg : S.pullback f g) (k : Z ⟶ W) :
        (fun i ↦ R.obj.map k.op (a W g hg i)) =
          a Z (k ≫ g) ((S.pullback f).downward_closed hg k) := by
      refine (h Z (k ≫ g) ((S.pullback f).downward_closed hg k)).1 ?_
      refine Eq.trans ?_ (ha _ _ _).symm
      simpa [restrictHom_smul] using congrArg (restrictHom M k) (ha W g hg)
    choose b hb using fun i ↦ exists_restrictHom_eq (SheafOfModules.unit R) hT
      (fun W g hg ↦ a W g hg i) fun W Z g hg k ↦ congrFun (hc W Z g hg k) i
    refine ⟨b, eq_of_restrictHom_eq M hT fun W g hg ↦ ?_⟩
    refine Eq.trans ?_ (ha W g hg)
    refine (restrictHom_sum_smul M g b _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [restrictHom_restrictHom]
    exact congrArg (· • _) (hb i g hg)

end Basis

end ComparisonTheorems.GeometricCanonicalBasis
