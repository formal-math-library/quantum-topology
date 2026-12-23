import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Cartan
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafExact

/-!
# Exactness on a basis of the pro-étale site

A short sequence of sheaves of `ℚ̄_ℓ`-modules is exact if it is exact on the sections over the
affine objects over which all étale covers split.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry StatementNotions

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u + 1}} [HasSheafify J AddCommGrpCat.{u + 1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- A short sequence of sheaves of modules is exact if the sequence of abelian sheaves is. -/
theorem shortExact_of_toSheaf {S : ShortComplex (SheafOfModules.{u + 1} R)}
    (h : (S.map (SheafOfModules.toSheaf R)).ShortExact) : S.ShortExact := by
  have h₁ : PreservesFiniteLimits (SheafOfModules.toSheaf R) ∧
      PreservesFiniteColimits (SheafOfModules.toSheaf R) :=
    ((SheafOfModules.toSheaf R).exact_tfae.out 0 3).1 fun S hS ↦ shortExact_toSheaf hS
  have := h₁.1
  have := h₁.2
  have := h.mono_f
  have := h.epi_g
  exact { exact := (S.exact_map_iff_of_faithful (SheafOfModules.toSheaf R)).1 h.exact
          mono_f := (SheafOfModules.toSheaf R).mono_of_mono_map (f := S.f) h.mono_f
          epi_g := (SheafOfModules.toSheaf R).epi_of_epi_map (f := S.g) h.epi_g }

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- A sieve on the pro-étale site is covering if it contains all morphisms from affine objects over
which all étale covers split. -/
theorem mem_topology_of_forall_hasEtaleSections {U : X.ProEt} {S : Sieve U}
    (h : ∀ (V : X.ProEt) (i : V ⟶ U), IsAffine V.left → HasEtaleSections Γ(V.left, ⊤) → S i) :
    S ∈ Scheme.ProEt.topology X U := by
  refine mem_topology_of_forall_affine fun V i hV ↦ ?_
  obtain ⟨W, hW, q, hq, hW'⟩ := exists_affine_hasEtaleSections hV
  refine (Scheme.ProEt.topology X).superset_covering ?_ hq
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact h W (q ≫ i) hW hW'

/-- A short sequence of sheaves of `ℚ̄_ℓ`-modules is exact if the sections over the affine objects
over which all étale covers split form short exact sequences. -/
theorem shortExact_of_forall_hasEtaleSections {S : ShortComplex (AdicSheaf ℓ X)}
    (h₁ : ∀ U : X.ProEt, IsAffine U.left → HasEtaleSections Γ(U.left, ⊤) →
      Function.Injective (S.f.val.app (op U)))
    (h₂ : ∀ U : X.ProEt, IsAffine U.left → HasEtaleSections Γ(U.left, ⊤) →
      Function.Exact (S.f.val.app (op U)) (S.g.val.app (op U)))
    (h₃ : ∀ U : X.ProEt, IsAffine U.left → HasEtaleSections Γ(U.left, ⊤) →
      Function.Surjective (S.g.val.app (op U))) : S.ShortExact := by
  let F := SheafOfModules.toSheaf (coefficientSheaf ℓ X)
  have hf : Mono (F.map S.f) := by
    have : Sheaf.IsLocallyInjective (F.map S.f) :=
      ⟨fun s t hst ↦ mem_topology_of_forall_hasEtaleSections fun V i hV hV' ↦ h₁ V hV hV' ?_⟩
    · exact Sheaf.mono_of_isLocallyInjective _
    · have h (s) := NatTrans.naturality_apply (F.map S.f).hom i.op s
      exact (h s).trans ((congrArg _ hst).trans (h t).symm)
  have hg : Epi (F.map S.g) := (Sheaf.isLocallySurjective_iff_epi' _ _).1
    ⟨fun s ↦ mem_topology_of_forall_hasEtaleSections fun V i hV hV' ↦
      h₃ V hV hV' ((F.obj S.X₃).obj.map i.op s)⟩
  refine shortExact_of_toSheaf
    { exact := exact_of_forall_imageSieve_mem fun U y hy ↦
        mem_topology_of_forall_hasEtaleSections fun V i hV hV' ↦ ?_
      mono_f := hf
      epi_g := hg }
  refine (h₂ V hV hV' _).1 ?_
  exact (NatTrans.naturality_apply (F.map S.g).hom i.op y).trans
    ((congrArg _ hy).trans (map_zero ((F.obj S.X₃).obj.map i.op).hom))

end ComparisonTheorems.GeometricCanonicalBasis
