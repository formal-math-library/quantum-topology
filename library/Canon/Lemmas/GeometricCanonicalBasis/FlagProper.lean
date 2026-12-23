import Canon.Lemmas.GeometricCanonicalBasis.IntegralFlag
import Canon.Lemmas.GeometricCanonicalBasis.FlagFamily
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# The variety of representations with a stable flag is proper over the space of representations

We use the valuative criterion: a flag of subspaces over the fraction field of a valuation ring
extends uniquely to a flag of direct summands over the ring, and it stays stable.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Membership in a step of a flag with an adapted basis can be tested after an injective
homomorphism of rings. -/
theorem mem_flagStep_of_injective {R S J κ : Type*} [CommRing R] [CommRing S] [Fintype J]
    [Finite κ] {φ : R →+* S} (hφ : Function.Injective φ) {ρ : J → ℕ} (b : Module.Basis J R (κ → R))
    {r : ℕ} {v : κ → R} (h : φ ∘ v ∈ flagStep ρ (fun j => φ ∘ b j) r) : v ∈ flagStep ρ b r := by
  obtain ⟨b', hb'⟩ := exists_basis_comp φ b
  rw [show (fun j => φ ∘ b j) = b' from (funext hb').symm] at h
  have hv : φ ∘ v = ∑ j, φ (b.repr v j) • b' j := by
    ext a
    have := congrArg φ (congrFun (b.sum_repr v) a).symm
    simpa [hb'] using this
  rw [← b.sum_repr v]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : ρ j < r
  · rw [hφ ((eq_zero_of_mem_flagStep b' hv h hj).trans (map_zero φ).symm), zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (mem_flagStep _ _ (not_lt.1 hj))

/-- Flags with adapted bases are equal if they agree after an injective homomorphism of rings. -/
theorem flagStep_eq_of_injective {J κ R S : Type*} [CommRing R] [CommRing S] [Fintype J] [Finite κ]
    {φ : R →+* S} (hφ : Function.Injective φ) {ρ : J → ℕ} (b b' : Module.Basis J R (κ → R))
    (h : ∀ r, flagStep ρ (fun j => φ ∘ b j) r = flagStep ρ (fun j => φ ∘ b' j) r) (r : ℕ) :
    flagStep ρ b r = flagStep ρ b' r := by
  have hle {c c' : Module.Basis J R (κ → R)}
      (hc : flagStep ρ (fun j => φ ∘ c j) r = flagStep ρ (fun j => φ ∘ c' j) r) :
      flagStep ρ c r ≤ flagStep ρ c' r := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine mem_flagStep_of_injective hφ c' ?_
    rw [← hc]
    exact mem_flagStep _ _ hj
  exact le_antisymm (hle (h r)) (hle (h r).symm)

variable {m n : ℕ} {μ : Fin m → ℕ} {T : Scheme.{u}}

/-- On a scheme where a point has no neighbourhood but the whole scheme, a partial flag has an
adapted basis of global vectors. -/
theorem BundleFlag.exists_basis_global (V : BundleFlag n μ T) {t : T}
    (ht : ∀ U : T.Opens, t ∈ U → U = ⊤) :
    ∃ b : Module.Basis (Σ r : Fin m, Fin (μ r)) Γ(T, ⊤) (Fin n → Γ(T, ⊤)),
      ∀ (s : T) (r : Fin (m + 1)), V.sub s r =
        flagStep level (fun j => T.presheaf.germ ⊤ s trivial ∘ b j) r := by
  obtain ⟨U, hU, b, hb⟩ := V.exists_basis t
  obtain rfl := ht U hU
  exact ⟨b, fun s r => hb s trivial r⟩

/-- The stalks of a pulled back flag, when the flag has an adapted basis of global vectors. -/
theorem BundleFlag.sub_pullback_eq {T' : Scheme.{u}} {V : BundleFlag n μ T}
    {b : (Σ r : Fin m, Fin (μ r)) → Fin n → Γ(T, ⊤)}
    (hb : ∀ (s : T) (r : Fin (m + 1)), V.sub s r =
      flagStep level (fun j => T.presheaf.germ ⊤ s trivial ∘ b j) r) (f : T' ⟶ T) (t : T')
    (r : Fin (m + 1)) : (V.pullback f).sub t r =
      flagStep level (fun j => ((T'.presheaf.germ ⊤ t trivial).hom.comp f.appTop.hom) ∘ b j) r := by
  change Submodule.span _ ((f.stalkMap t ∘ ·) '' (V.sub (f t) r : Set (Fin n → _))) = _
  rw [hb]
  refine (flagStep_comp (f.stalkMap t).hom level _ r).trans ?_
  congr 1
  ext j a
  exact Scheme.Hom.germ_stalkMap_apply f ⊤ t trivial (b j a)

section Valuative

variable {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

omit [IsDomain R] [ValuationRing R] in
/-- The global functions on the spectrum of a valuation ring inject into the stalks of the spectrum
of its fraction field. -/
theorem injective_germ_comp_appTop (t : Spec (.of K)) : Function.Injective
    (((Spec (.of K)).presheaf.germ ⊤ t trivial).hom.comp
      (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop.hom) := by
  have : IsDomain (CommRingCat.of K) := inferInstanceAs (IsDomain K)
  refine (germ_injective_of_isIntegral _ (U := ⊤) t trivial).comp fun x y hxy => ?_
  have h (z : Γ(Spec (.of R), ⊤)) := congrArg (fun f => f.hom z)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K)))
  have hxy' : algebraMap R K ((Scheme.ΓSpecIso (.of R)).hom x) =
      algebraMap R K ((Scheme.ΓSpecIso (.of R)).hom y) :=
    (h x).symm.trans ((congrArg (Scheme.ΓSpecIso (.of K)).hom hxy).trans (h y))
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1
    (FaithfulSMul.algebraMap_injective R K hxy')

/-- A flag over a valuation ring is determined by its restriction to the fraction field. -/
theorem BundleFlag.ext_of_pullback_specMap {V V' : BundleFlag n μ (Spec (.of R))}
    (h : V.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      V'.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))) : V = V' := by
  have hloc (U : (Spec (.of R)).Opens) (hU : IsLocalRing.closedPoint R ∈ U) : U = ⊤ :=
    (IsLocalRing.closedPoint_mem_iff U).1 hU
  obtain ⟨b, hb⟩ := V.exists_basis_global hloc
  obtain ⟨b', hb'⟩ := V'.exists_basis_global hloc
  obtain ⟨t⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hstep := flagStep_eq_of_injective (injective_germ_comp_appTop t) b b'
    (flagStep_eq_of_fin fun r => (sub_pullback_eq hb _ t r).symm.trans
      ((congrArg (fun W : BundleFlag n μ _ => W.sub t r) h).trans (sub_pullback_eq hb' _ t r)))
  ext s r : 3
  rw [hb, hb']
  refine (flagStep_comp ((Spec (.of R)).presheaf.germ ⊤ s trivial).hom level b r).symm.trans ?_
  rw [hstep]
  exact flagStep_comp ((Spec (.of R)).presheaf.germ ⊤ s trivial).hom level b' r

/-- A flag over the fraction field of a valuation ring extends to the ring. -/
theorem BundleFlag.exists_pullback_specMap_eq (V : BundleFlag n μ (Spec (.of K))) :
    ∃ V' : BundleFlag n μ (Spec (.of R)),
      V'.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))) = V := by
  have hloc (t : Spec (.of K)) (U : (Spec (.of K)).Opens) (hU : t ∈ U) : U = ⊤ := by
    refine top_unique fun s _ => ?_
    have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    rwa [Subsingleton.elim s t]
  obtain ⟨t⟩ : Nonempty (Spec (.of K)) := inferInstance
  obtain ⟨c, hc⟩ := V.exists_basis_global (hloc t)
  obtain ⟨c', hc'⟩ := exists_basis_comp (Scheme.ΓSpecIso (.of K)).hom.hom c
  obtain ⟨b, hb⟩ := exists_integral_basis (R := R) level c'
  obtain ⟨b', hb'⟩ := exists_basis_comp (Scheme.ΓSpecIso (.of R)).inv.hom b
  let V' : BundleFlag n μ (Spec (.of R)) :=
    ⟨fun s r => flagStep level (fun j => (Spec (.of R)).presheaf.germ ⊤ s trivial ∘ b' j) r,
      fun s => ⟨⊤, trivial, b', fun _ _ _ => rfl⟩⟩
  refine ⟨V', ?_⟩
  ext s r : 3
  rw [sub_pullback_eq (V := V') (fun _ _ => rfl), hc]
  let ψ : K →+* (Spec (.of K)).presheaf.stalk s :=
    ((Spec (.of K)).presheaf.germ ⊤ s trivial).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  have h1 : (fun j => ((Spec (.of K)).presheaf.germ ⊤ s trivial).hom.comp
      (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop.hom ∘ b' j) =
      fun j => ψ ∘ (algebraMap R K ∘ b j) := by
    funext j a
    simp only [hb', Function.comp_apply]
    exact congrArg ((Spec (.of K)).presheaf.germ ⊤ s trivial) (congrArg (fun f => f.hom (b j a))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R K)))).symm
  have h2 : (fun j => (Spec (.of K)).presheaf.germ ⊤ s trivial ∘ c j) = fun j => ψ ∘ c' j := by
    funext j a
    simp only [hc', Function.comp_apply]
    exact congrArg ((Spec (.of K)).presheaf.germ ⊤ s trivial)
      (congrArg (fun f => f.hom (c j a)) (Scheme.ΓSpecIso (.of K)).hom_inv_id).symm
  rw [h1, h2]
  exact (flagStep_comp ψ level _ r).symm.trans ((congrArg (fun W : Submodule K (Fin n → K) =>
    Submodule.span _ ((ψ ∘ ·) '' (W : Set (Fin n → K)))) (hb r)).trans (flagStep_comp ψ level _ r))

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {ν : Fin m → I → ℕ}

/-- A flag over a valuation ring is stable under a family of representations as soon as it is so
over the fraction field. -/
theorem isStableFlag_of_specMap {x : Spec (.of R) ⟶ repSpace out inn k d}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) (Spec (.of R))}
    (h : IsStableFlag (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ x)
      fun i => (V i).pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :
    IsStableFlag x V := by
  have hloc (U : (Spec (.of R)).Opens) (hU : IsLocalRing.closedPoint R ∈ U) : U = ⊤ :=
    (IsLocalRing.closedPoint_mem_iff U).1 hU
  choose b hb using fun i => (V i).exists_basis_global hloc
  obtain ⟨t⟩ : Nonempty (Spec (.of K)) := inferInstance
  have key (a : Ω) (q : Σ r, Fin (ν r (out a))) :
      (pointMatrix x a).mulVec (b (out a) q) ∈ flagStep level (b (inn a)) (level q) := by
    refine mem_flagStep_of_injective (injective_germ_comp_appTop (R := R) (K := K) t) _ ?_
    have hq := h t q.1.castSucc a _ (by
      rw [BundleFlag.sub_pullback_eq (hb _)]
      exact mem_flagStep level _ (le_refl (level q)))
    rw [BundleFlag.sub_pullback_eq (hb _), pointMatrix_comp] at hq
    have e := funext (RingHom.map_mulVec (((Spec (.of K)).presheaf.germ ⊤ t trivial).hom.comp
      (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop.hom) (pointMatrix x a) (b (out a) q))
    exact (congrArg (· ∈ flagStep level _ (level q)) e).mpr hq
  intro s r a v hv
  rw [hb] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨q, hq, rfl⟩ := hv
    rw [← flagStep_comp]
    exact Submodule.subset_span ⟨_, flagStep_antitone _ _ hq (key a q),
      funext (RingHom.map_mulVec ((Spec (.of R)).presheaf.germ ⊤ s trivial).hom (pointMatrix x a)
        (b (out a) q))⟩
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [Matrix.mulVec_add]; exact add_mem hv hw
  | smul c v _ hv => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hv

end Valuative

section Proper

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ}
  {ν : Fin m → I → ℕ}

/-- The variety of representations with a stable flag is covered by open charts that are affine
spaces over the field. -/
theorem exists_chartMap : ∃ φ : (∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)) →
    (𝔸(ChartIndex out inn ν; Spec (.of k)) ⟶ flagScheme out inn k d ν),
      (∀ σ, IsOpenImmersion (φ σ) ∧
        φ σ ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)) =
          (𝔸(ChartIndex out inn ν; Spec (.of k)) ↘ Spec (.of k))) ∧
      ∀ x : flagScheme out inn k d ν, ∃ σ, x ∈ Set.range (φ σ) := by
  obtain ⟨ξ, hξ, cover⟩ := exists_isOpenChart (out := out) (inn := inn) (k := k) (d := d) (ν := ν)
  let E := flagFamilyRepresentableBy out inn k d ν
  refine ⟨fun σ => E.homEquiv.symm (ξ σ), fun σ => ⟨(hξ σ).1.isOpenImmersion E, ?_⟩, fun x => ?_⟩
  · rw [← Category.assoc, comp_flagMap, Equiv.apply_symm_apply, (hξ σ).2.2]
  · obtain ⟨σ, U, hx, b, hb⟩ := cover _ (E.homEquiv (𝟙 _)) x
    refine ⟨σ, b ⟨x, hx⟩, ?_⟩
    have : b ≫ E.homEquiv.symm (ξ σ) = U.ι := E.homEquiv.injective (by
      rw [E.homEquiv_comp, Equiv.apply_symm_apply, hb, ← E.homEquiv_comp, Category.comp_id])
    exact congrArg (fun f : U.toScheme ⟶ _ => f ⟨x, hx⟩) this

variable (out inn k d ν) in
/-- **The projection from the variety of representations with a stable flag is proper.** -/
theorem isProper_flagMap [Finite Ω] : IsProper (flagMap out inn k d ν) := by
  obtain ⟨φ, hφ, cover⟩ := exists_chartMap (out := out) (inn := inn) (k := k) (d := d) (ν := ν)
  have := fun σ => (hφ σ).1
  have : Finite (ChartIndex out inn ν) := by
    unfold ChartIndex
    infer_instance
  let 𝒰 : (flagScheme out inn k d ν).OpenCover := .mkOfCovers _ _ φ cover
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite (∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)))
  have : ∀ i, CompactSpace (𝒰.X i) := fun i =>
    inferInstanceAs (CompactSpace 𝔸(ChartIndex out inn ν; Spec (.of k)))
  have : LocallyOfFiniteType
      (flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))) := by
    have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
    refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) 𝒰 fun σ => ?_
    change LocallyOfFiniteType (φ σ ≫ _)
    rw [(hφ σ).2]
    infer_instance
  have := locallyOfFiniteType_of_comp (flagMap out inn k d ν) (repSpace out inn k d ↘ Spec (.of k))
  have : IsLocallyNoetherian (flagScheme out inn k d ν) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)))
  have : CompactSpace (flagScheme out inn k d ν) := 𝒰.compactSpace
  let E := flagFamilyRepresentableBy out inn k d ν
  refine IsProper.of_valuativeCriterion _ fun S => ?_
  let f : Spec (.of S.K) ⟶ Spec (.of S.R) := Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))
  have hflag (g : Spec (.of S.R) ⟶ flagScheme out inn k d ν) (i : I) :
      (E.homEquiv (f ≫ g)).1.2 i = ((E.homEquiv g).1.2 i).pullback f :=
    congrArg (fun q => q.1.2 i) (E.homEquiv_comp f g)
  choose V hV using fun i =>
    BundleFlag.exists_pullback_specMap_eq (R := S.R) ((E.homEquiv S.i₁).1.2 i)
  have hstable : IsStableFlag S.i₂ V := by
    refine isStableFlag_of_specMap (K := S.K) ?_
    rw [← S.commSq.w, comp_flagMap, funext hV]
    exact (E.homEquiv S.i₁).2
  obtain ⟨g, hright, hg⟩ := exists_hom_flagScheme hstable
  have hleft : f ≫ g = S.i₁ := by
    refine E.homEquiv.injective (Subtype.ext (Prod.ext ?_ (funext fun i => ?_)))
    · rw [← comp_flagMap, ← comp_flagMap, Category.assoc, hright, S.commSq.w]
    · rw [hflag, hg, hV]
  refine ⟨⟨⟨g, hleft, hright⟩⟩, fun l => CommSq.LiftStruct.ext ?_⟩
  refine E.homEquiv.injective (Subtype.ext (Prod.ext ?_ (funext fun i => ?_)))
  · rw [← comp_flagMap, ← comp_flagMap, l.fac_right]
    exact hright.symm
  · refine BundleFlag.ext_of_pullback_specMap (K := S.K) ?_
    exact (hflag l.l i).symm.trans ((congrArg (fun g => (E.homEquiv g).1.2 i)
      (l.fac_left.trans hleft.symm)).trans (hflag g i))

end Proper

end ComparisonTheorems.GeometricCanonicalBasis
