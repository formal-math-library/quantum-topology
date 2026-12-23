import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.FurtherNotions.StableMap.Rank
import Canon.Lemmas.StatementNotions.GromovWitten.StableFamily

/-!
# Stable maps of degree zero

## Main results

* `FurtherNotions.StableMap.degree_eq_zero_iff`: a stable map has degree zero if and only if it is
  constant.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace StatementNotions.GromovWitten GromovWitten

namespace FurtherNotions.StableMap

variable {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left}

/-- A constant map to the line has degree zero. -/
theorem finrank_constant {η : (projectiveLine ℂ).left} (hη : IsGenericPoint η Set.univ)
    {y : Spec (CommRingCat.of ℂ) ⟶ (projectiveLine ℂ).left}
    (hy : y ≫ (projectiveLine ℂ).hom = 𝟙 _) (f : C ⟶ Spec (CommRingCat.of ℂ)) [QuasiCompact f]
    [QuasiSeparated f] : (f ≫ y).finrank η = 0 := by
  have := isIntegral_projectiveLine ℂ hη
  have : IsProper (y ≫ (projectiveLine ℂ).hom) := hy ▸ inferInstance
  have : IsProper y := .of_comp y (projectiveLine ℂ).hom
  have hr : IsClosed (Set.range y) := y.isClosedMap.isClosed_range
  refine finrank_eq_zero _ fun hmem => not_isClosed_genericPoint ℂ hη ?_
  have hmem' : η ∈ Set.range y := closure_minimal (by rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩) hr hmem
  rw [Set.range_unique] at hmem'
  rwa [hmem', ← Set.range_unique]

/-- Every non-empty open of the line contains a rational point. -/
theorem exists_chartPoint_mem {η : (projectiveLine ℂ).left} (hη : IsGenericPoint η Set.univ)
    {U : (projectiveLine ℂ).left.Opens} (hU : η ∈ U) :
    ∃ c, projectiveLine.chartPoint ℂ 0 c default ∈ U := by
  obtain ⟨v, hv⟩ : η ∈ (projectiveLine.chart ℂ 0).opensRange := by
    rw [projectiveLine.opensRange_chart]
    exact mem_standardChart ℂ hη 0
  have hvU : v ∈ projectiveLine.chart ℂ 0 ⁻¹ᵁ U := by
    change projectiveLine.chart ℂ 0 v ∈ U
    rwa [hv]
  obtain ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, hvp, hle⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hvU
      (projectiveLine.chart ℂ 0 ⁻¹ᵁ U).isOpen
  obtain ⟨c, hc⟩ : ∃ c : ℂ, MvPolynomial.eval (fun _ : Fin 1 => c) p ≠ 0 := by
    by_contra! h
    have : p = 0 := MvPolynomial.funext fun x => by
      rw [show x = fun _ => x 0 from funext fun i => congrArg x (Subsingleton.elim i 0), h,
        map_zero]
    exact hvp (this ▸ zero_mem _)
  refine ⟨c, hle fun hp => hc ?_⟩
  exact (projectiveLine.asIdeal_map_default ℂ _).le hp

/-- A map to the line that misses a rational point is constant, if the source is a connected reduced
proper scheme. -/
theorem eq_constant_of_notMem_range [IsReduced C] [ConnectedSpace C]
    [IsProper (φ ≫ (projectiveLine ℂ).hom)]
    {a : Spec (CommRingCat.of ℂ) ⟶ (projectiveLine ℂ).left}
    (ha : a ≫ (projectiveLine ℂ).hom = 𝟙 _) (h : a default ∉ Set.range φ) :
    ∃ y : Spec (CommRingCat.of ℂ) ⟶ (projectiveLine ℂ).left,
      y ≫ (projectiveLine ℂ).hom = 𝟙 _ ∧ φ = (φ ≫ (projectiveLine ℂ).hom) ≫ y := by
  let f := φ ≫ (projectiveLine ℂ).hom
  obtain ⟨j, _, hj, hr⟩ := projectiveLine.exists_affineLine_compl_point ℂ a ha
  have hsub : Set.range φ ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact (hr _).2 fun hx => h (hx ▸ ⟨x, rfl⟩)
  let l := IsOpenImmersion.lift j φ hsub
  have hl : l ≫ j = φ := IsOpenImmersion.lift_fac j φ hsub
  let P := CommRingCat.of (MvPolynomial (Fin 1) ℂ)
  let ψ : P ⟶ Γ(C, ⊤) := (Scheme.ΓSpecIso P).inv ≫ l.appTop
  let b : CommRingCat.of ℂ ⟶ Γ(C, ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop
  have hb (z : ℂ) : b z = ψ (MvPolynomial.C z) := by
    have hf : f = l ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 1) ℂ))) := by
      rw [← hj, ← Category.assoc, hl]
    have : b = CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)) ≫ ψ := by
      change _ = CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)) ≫
        (Scheme.ΓSpecIso P).inv ≫ l.appTop
      rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, ← hf]
    exact congr($this z)
  obtain ⟨c, hc⟩ := Scheme.Modules.exists_baseToSections_eq f (ψ (MvPolynomial.X 0))
  have hbc : b c = ψ (MvPolynomial.X 0) :=
    (ConcreteCategory.congr_hom (C.presheaf.map_id _) _).symm.trans hc
  let e : P ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (MvPolynomial.eval fun _ : Fin 1 => c)
  have hψ : ψ = e ≫ b := by
    refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun z => ?_) fun i => ?_)
    · exact (hb z).symm.trans (congrArg b (MvPolynomial.eval_C z).symm)
    · rw [Subsingleton.elim i 0]
      exact hbc.symm.trans (congrArg b (MvPolynomial.eval_X (f := fun _ : Fin 1 => c) 0).symm)
  have hle : l = f ≫ Spec.map e := by
    refine ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso P).inv).1 ?_)
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
    exact hψ
  refine ⟨Spec.map e ≫ j, ?_, ?_⟩
  · rw [Category.assoc, hj, ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => MvPolynomial.eval_C z))
  · rw [← Category.assoc, ← hle, hl]

/-- The generic point of the line is in the image of a map from a curve only if the degree is
positive. -/
theorem notMem_range_of_finrank_eq_zero [IsProper φ] [NoetherianSpace C]
    (hdim : topologicalKrullDim C ≤ 1) {η : (projectiveLine ℂ).left}
    (hη : IsGenericPoint η Set.univ) (hd : φ.finrank η = 0) : η ∉ Set.range φ := by
  rintro ⟨x, hx⟩
  obtain ⟨h, -, hηV, -, ⟨hfree, hfin⟩, hrank⟩ := exists_free_chart φ hdim hη
  have := isIntegral_projectiveLine ℂ hη
  let V := (projectiveLine ℂ).left.basicOpen h
  have : Nonempty V := ⟨⟨η, hηV⟩⟩
  let := (φ.app V).hom.toAlgebra
  have : Subsingleton Γ(C, φ ⁻¹ᵁ V) :=
    (Module.finrank_eq_zero_iff_of_free Γ((projectiveLine ℂ).left, V) _).1 (hrank.trans hd)
  have hxV : x ∈ φ ⁻¹ᵁ V := by
    change φ x ∈ V
    rwa [hx]
  exact not_subsingleton _ ((C.presheaf.germ (φ ⁻¹ᵁ V) x hxV).hom.codomain_trivial)

/-- **A stable map has degree zero if and only if it is constant.** -/
theorem degree_eq_zero_iff {g d : ℕ} (h : IsStableMap φ g d) :
    d = 0 ↔ ∃ y : Spec (CommRingCat.of ℂ) ⟶ (projectiveLine ℂ).left,
      y ≫ (projectiveLine ℂ).hom = 𝟙 _ ∧ φ = (φ ≫ (projectiveLine ℂ).hom) ≫ y := by
  have := h.isProper
  have := h.isReduced
  have := h.connectedSpace
  have : IsProper φ := .of_comp φ (projectiveLine ℂ).hom
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  refine ⟨fun hd => ?_, fun ⟨y, hy, hφ⟩ => ?_⟩
  · have := LocallyOfFiniteType.isLocallyNoetherian (φ ≫ (projectiveLine ℂ).hom)
    have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (φ ≫ (projectiveLine ℂ).hom)
    have : IsNoetherian C := {}
    obtain ⟨c, hc⟩ := exists_chartPoint_mem hη (U := ⟨_, φ.isClosedMap.isClosed_range.isOpen_compl⟩)
      (notMem_range_of_finrank_eq_zero h.topologicalKrullDim_le hη ((h.degree η hη).trans hd))
    exact eq_constant_of_notMem_range (projectiveLine.chartPoint_hom ℂ 0 c) hc
  · rw [← h.degree η hη, hφ]
    exact finrank_constant hη hy _

end FurtherNotions.StableMap
