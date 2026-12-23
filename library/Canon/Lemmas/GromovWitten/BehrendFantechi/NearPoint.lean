/-
Perfect obstruction theories near a point of a scheme.
-/
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Canon.Lemmas.GromovWitten.BehrendFantechi.LocalForm

/-!
# Perfect obstruction theories near a point

Let `Z` be a closed subscheme of a smooth affine scheme `V`, and let `E₁ → E₀` be a perfect
obstruction theory of `Z`.  Near every point of `Z` it is that of a section `s` of a trivial bundle
`O` over `V`: where a function `g` is not zero, `Z` consists of the zeros of `s`, and the derivative
`ds : O^∨ → Ω_V` on `Z` is quasi-isomorphic to `E₁ → E₀` over the cotangent complex.

## Main results

* `GromovWitten.IsObstructionTheory.exists_conormalMap_of_isPrime`: the local form near a point.
-/

open LinearMap Algebra.Extension

noncomputable section

/-- Nakayama's lemma near a prime `q`. -/
theorem Submodule.exists_smul_le_of_prime {A N : Type*} [CommRing A] [AddCommGroup N] [Module A N]
    [Module.Finite A N] (L : Submodule A N) (q : Ideal A) [q.IsPrime] {I : Ideal A} (hI : I ≤ q)
    (h : ∀ x : N, ∃ a ∉ q, a • x ∈ L ⊔ I • ⊤) : ∃ g ∉ q, ∀ x : N, g • x ∈ L := by
  have : ⟨q, ‹_›⟩ ∉ Module.support A ((N ⧸ L) ⧸ (I • ⊤ : Submodule A (N ⧸ L))) := by
    rw [Module.notMem_support_iff']
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, ha, hx⟩ := h x
    obtain ⟨l, hl, y, hy, hly⟩ := Submodule.mem_sup.1 hx
    refine ⟨a, ha, (Submodule.Quotient.mk_eq_zero _).2 ?_⟩
    have := Submodule.mem_map_of_mem (f := L.mkQ) hy
    rwa [Submodule.map_smul'', Submodule.map_top, L.range_mkQ, ← zero_add (L.mkQ y),
      ← (Submodule.Quotient.mk_eq_zero L).2 hl, ← L.mkQ_apply, ← map_add, hly] at this
  rw [Module.support_quotient] at this
  obtain ⟨g, hg, hgq⟩ := SetLike.not_le_iff_exists.1 fun h =>
    this ⟨Module.mem_support_iff_of_finite.2 h, hI⟩
  refine ⟨g, hgq, fun x => ?_⟩
  have := Module.mem_annihilator.1 hg (Submodule.Quotient.mk x)
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this

/-- A vector bundle is trivial near every point. -/
theorem Module.exists_bijective_localizedModule_map {S : Type*} [CommRing S] (E : Type*)
    [AddCommGroup E] [Module S E] [Module.Finite S E] [Module.Projective S E] (p : Ideal S)
    [p.IsPrime] :
    ∃ (m : ℕ) (φ : (Fin m → S) →ₗ[S] E) (r : S), r ∉ p ∧ ∀ t, r ∣ t →
      Function.Bijective (LocalizedModule.map (.powers t) φ) := by
  have : Module.FinitePresentation S E := finitePresentation_of_projective S E
  have : Free (Localization.AtPrime p) (LocalizedModule.AtPrime p E) := free_of_flat_of_isLocalRing
  let b := Module.finBasis (Localization.AtPrime p) (LocalizedModule.AtPrime p E)
  let f := LinearMap.pi fun i => Algebra.linearMap S (Localization.AtPrime p) ∘ₗ
    LinearMap.proj (R := S) (φ := fun _ : Fin (finrank (Localization.AtPrime p)
      (LocalizedModule.AtPrime p E)) => S) i
  let g := LocalizedModule.mkLinearMap p.primeCompl E
  obtain ⟨φ, s, hφ, -⟩ := exists_localizedMap_surjective_of_surjective p.primeCompl f g
    (b.equivFun.restrictScalars S).symm.surjective
  obtain ⟨r, hr, h⟩ := exists_bijective_map_powers p.primeCompl f g φ (hφ ▸
    ((End.isUnit_iff _).1 (IsLocalizedModule.map_units g s)).comp
      (b.equivFun.restrictScalars S).symm.bijective)
  exact ⟨_, φ, r, hr, h⟩

namespace GromovWitten

variable {R S F₁ F₀ E₁ E₀ : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup F₁]
  [Module S F₁] [AddCommGroup F₀] [Module S F₀] [AddCommGroup E₁] [Module S E₁] [AddCommGroup E₀]
  [Module S E₀]

/-- A quasi-isomorphism restricts to a localisation. -/
theorem IsTwoTermQuasiIso.localized {d' : F₁ →ₗ[S] F₀} {d : E₁ →ₗ[S] E₀} {β₁ : F₁ →ₗ[S] E₁}
    {β₀ : F₀ →ₗ[S] E₀} (hβ : IsTwoTermQuasiIso d' d β₁ β₀) (M : Submonoid S) :
    IsTwoTermQuasiIso (LocalizedModule.map M d') (LocalizedModule.map M d)
      (LocalizedModule.map M β₁) (LocalizedModule.map M β₀) := by
  let j₁ := LocalizedModule.mkLinearMap M F₁
  let j₀ := LocalizedModule.mkLinearMap M E₀
  let j := (LocalizedModule.mkLinearMap M E₁).prodMap (LocalizedModule.mkLinearMap M F₀)
  have h₁ : IsLocalizedModule.map M j₁ j (β₁.prod d') =
      ((LocalizedModule.map M β₁).prod (LocalizedModule.map M d')).restrictScalars S :=
    IsLocalizedModule.linearMap_ext M j₁ j <| LinearMap.ext fun x =>
      (IsLocalizedModule.map_apply M j₁ j _ x).trans
        (Prod.ext (LocalizedModule.map_mk M β₁ x 1) (LocalizedModule.map_mk M d' x 1)).symm
  have h₀ : IsLocalizedModule.map M j j₀ (d.coprod (-β₀)) =
      ((LocalizedModule.map M d).coprod (-LocalizedModule.map M β₀)).restrictScalars S :=
    IsLocalizedModule.linearMap_ext M j j₀ <| LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, coprod_apply, map_add, neg_apply,
        map_neg]
      exact (congrArg₂ (· + -·) (LocalizedModule.map_mk M d x.1 1)
        (LocalizedModule.map_mk M β₀ x.2 1)).symm
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (fun f : _ →ₗ[S] _ => Function.Injective f) h₁).mp
      (IsLocalizedModule.map_injective M j₁ j _ hβ.injective)
  · have := IsLocalizedModule.map_exact M j₁ j j₀ _ _ hβ.exact
    rwa [h₁, h₀] at this
  · have := IsLocalizedModule.map_surjective M j j₀ _ hβ.surjective
    rwa [h₀] at this

variable {P : Algebra.Extension R S} [Module.Finite S P.CotangentSpace]
  [Module.Projective S P.CotangentSpace] [Module.Finite S E₁] [Module.Projective S E₁]
  [Module.Projective S E₀] {d : E₁ →ₗ[S] E₀} {φ₁ : E₁ →ₗ[S] P.Cotangent}
  {φ₀ : E₀ →ₗ[S] P.CotangentSpace}

/-- **The local form of perfect obstruction theories near a point.**  Let `Z = Spec S` be closed in
a smooth affine scheme `V = Spec P`, and let `E₁ → E₀` be a perfect obstruction theory of `Z`.  For
every point `p` of `Z` there are a function `g` on `V` with `g p ≠ 0` and a section `s` of a trivial
bundle `O` over `V` that vanishes on `Z`, so that where `g ≠ 0` the scheme `Z` consists of the zeros
of `s`, and the derivative `ds : O^∨ → Ω_V` is quasi-isomorphic to `E₁ → E₀` over the cotangent
complex. -/
theorem IsObstructionTheory.exists_conormalMap_of_isPrime (hP : P.ker.FG)
    (E : IsObstructionTheory P d φ₁ φ₀) (p : Ideal S) [p.IsPrime] :
    ∃ (f : S) (g : P.Ring) (m : ℕ) (s : Fin m → P.ker) (β₁ : (Fin m → S) →ₗ[S] E₁)
      (β₀ : P.CotangentSpace →ₗ[S] E₀) (h : P.CotangentSpace →ₗ[S] P.Cotangent),
      f ∉ p ∧ algebraMap P.Ring S g = f ∧
      (∀ x ∈ P.ker, g * x ∈ Ideal.span (Set.range fun i => (s i : P.Ring))) ∧
      IsTwoTermQuasiIso (F₀ := LocalizedModule.Away f P.CotangentSpace)
        (LocalizedModule.map (.powers f) (P.cotangentComplex ∘ₗ conormalMap s))
        (LocalizedModule.map (.powers f) d) (LocalizedModule.map (.powers f) β₁)
        (LocalizedModule.map (.powers f) β₀) ∧
      φ₁ ∘ₗ β₁ + h ∘ₗ P.cotangentComplex ∘ₗ conormalMap s = conormalMap s ∧
      φ₀ ∘ₗ β₀ + P.cotangentComplex ∘ₗ h = .id := by
  obtain ⟨F, ψ, β₁, β₀, h, _, _, hψ, hβ, h₁, h₀⟩ := E.exists_surjective
  obtain ⟨m, φ, r, hr, hφ⟩ := Module.exists_bijective_localizedModule_map F p
  obtain ⟨s, hs⟩ := exists_conormalMap_eq (ψ ∘ₗ φ)
  have := (Submodule.fg_top _).2 hP
  have : Module.Finite P.Ring P.ker := ⟨this⟩
  obtain ⟨g, hg, hgs⟩ := Submodule.exists_smul_le_of_prime (Submodule.span P.Ring (Set.range s))
    (p.comap (algebraMap P.Ring S)) (I := P.ker)
    (fun x hx => Ideal.mem_comap.2 (RingHom.mem_ker.1 hx ▸ p.zero_mem)) fun x => by
      obtain ⟨y, hy⟩ := hψ (Cotangent.mk x)
      obtain ⟨z, hz⟩ := (hφ r dvd_rfl).2 (.mk y 1)
      induction z with | _ c t
      rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hz
      obtain ⟨u, hu⟩ := hz
      obtain ⟨n, hn⟩ := (u * t).2
      refine ⟨P.σ (u * t : _), ?_, mem_span_sup (c := u • c) ?_⟩
      · rw [Ideal.mem_comap, P.algebraMap_σ, ← hn]
        exact fun h => hr (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)
      · rw [one_smul] at hu
        rw [hs, LinearMap.comp_apply, Submonoid.smul_def, map_smul, ← Submonoid.smul_def, hu]
        rw [smul_smul, Submonoid.smul_def, map_smul, hy, map_smul, ← algebraMap_smul S (P.σ _),
          P.algebraMap_σ]
  refine ⟨r * algebraMap P.Ring S g, P.σ r * g, m, s, β₁ ∘ₗ φ, β₀, h,
    fun hf => (Ideal.IsPrime.mem_or_mem ‹_› hf).elim hr hg, by rw [map_mul, P.algebraMap_σ],
    fun x hx => ?_, ?_, ?_, h₀⟩
  · have := Submodule.mem_map_of_mem (f := P.ker.subtype) (hgs ⟨x, hx⟩)
    rw [Submodule.map_span, ← Set.range_comp] at this
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ this
  · have := (hβ.localized (.powers (r * algebraMap P.Ring S g))).comp (hφ _ (dvd_mul_right _ _))
    convert this using 1
    · rw [hs]
      exact LinearMap.ext fun z => by induction z; simp
    · exact LinearMap.ext fun z => by induction z; simp
  · rw [hs]
    exact congrArg (· ∘ₗ φ) h₁

end GromovWitten
