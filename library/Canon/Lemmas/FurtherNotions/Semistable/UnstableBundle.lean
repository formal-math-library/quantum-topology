/-
A bundle of the general linear group of degree two that is not semistable.
-/
import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenGluing
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CharacterFrame
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Transition
import Canon.Lemmas.ClassicalLanglands.Semistable.TorusReduction
import Canon.Lemmas.ClassicalLanglands.Semistable.TwoChartReduction
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.DivisorSurjective
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.SatakeTorus.TorusDivisorOrder
import Canon.Lemmas.FurtherNotions.Semistable.NegativeReduction
import Canon.Lemmas.FurtherNotions.SemistableBundles.CurveExtension

/-!
# Bundles with a reduction to a torus

On a curve there are bundles with a reduction to a torus in which the lines of the characters have
given degrees. So there is a bundle of `GL₂` whose adjoint bundle has a line of degree one, the line
of the positive root.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_reduction_degree`.
* `FurtherNotions.SemistableBundles.exists_rootReduction`.
* `FurtherNotions.SemistableBundles.exists_positiveLine`.
* `FurtherNotions.SemistableBundles.exists_positiveReduction`.
* `FurtherNotions.SemistableBundles.exists_negativeReduction`.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open TopologicalSpace HopfAlgebra LanglandsSpectral
open scoped TensorProduct MonObj

universe u

namespace AlgebraicGeometry.SchemeTorsor

open CurveBridge SplitTorus BeilinsonDrinfeldGrassmannian AlgebraicSet

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  [Flat (scheme k M).hom] [LocallyOfFinitePresentation (scheme k M).hom]
  {C : Over (Spec (CommRingCat.of k))} {K : Type u} [Field K] [IsAlgClosed K]
  (f : C.left ⟶ Spec (CommRingCat.of K)) [IsSmoothProjectiveCurve f]
  [AlgebraicGeometry.IsIntegral C.left] [IsLocallyNoetherian C.left]

/-- **A torsor with a reduction to a torus with given degrees.** The base is a curve over an
algebraically closed field, which need not be the one over which the group is defined. -/
theorem exists_reduction_degree (incl : scheme k M ⟶ G) [IsMonHom incl] (y : closedPoints C.left)
    (l : M →+ ℤ) :
    ∃ (F : SchemeTorsor (scheme k M) C) (E : SchemeTorsor G C) (q : F.tot ⟶ E.tot),
      q ≫ E.proj = F.proj ∧
      F.act ≫ q = lift (fst F.tot _ ≫ q) (snd F.tot _ ≫ incl) ≫ E.act ∧
      ∀ χ : M, Scheme.Modules.IsLocallyFreeOfRank 1 (F.associatedBundle (FDComod.character k χ)) ∧
        (Scheme.Modules.det (F.associatedBundle (FDComod.character k χ)) 1).HasLineDegree f
          (l χ) := by
  have := isDiscreteValuationRing_stalk f y.2
  obtain ⟨z, V, hyV, hz, hunit⟩ := exists_uniformiser_nhds (x := (y : C.left)) y.2
  have hord : Scheme.ord (z : C.left.functionField) (y : C.left) = 1 := by
    rw [LanglandsStatement.ord_eq_pointOrder, hz]
    rfl
  have hne : genericPoint C.left ≠ (y : C.left) := fun h ↦ by
    rw [← h, ord_genericPoint] at hord
    exact zero_ne_one hord
  let V₀ : C.left.Opens := ⟨{(y : C.left)}ᶜ, y.2.isOpen_compl⟩
  have hV₀ : ∀ x, x ≠ (y : C.left) → x ∈ V₀ := fun _ hx ↦ hx
  have : Nonempty V₀ := ⟨⟨_, hV₀ _ hne⟩⟩
  have : Nonempty V := ⟨⟨_, hyV⟩⟩
  let D : C.left.Opens := V₀ ⊓ V
  have : Nonempty D := ⟨⟨_, hV₀ _ hne, genericPoint_mem V⟩⟩
  obtain ⟨g, hg⟩ := hunit D inf_le_right fun h ↦ h.1 rfl
  let u : (Γ((openOver D).left, ⊤))ˣ := Units.map D.topIso.inv.hom.toMonoidHom g
  let τ : openOver D ⟶ scheme k M := (charactersEquiv M _).symm
    ((zpowersHom (Γ((openOver D).left, ⊤))ˣ u).comp (AddMonoidHom.toMultiplicative (-l)))
  have hD : IsPullback (openRes (inf_le_left : D ≤ V₀)) (openRes (inf_le_right : D ≤ V))
      (openι V₀) (openι V) := by
    have h := isPullback_openLE (Y := C) (inf_le_left : D ≤ V₀) (inf_le_right : D ≤ V) le_rfl
    have e : ∀ {U : C.left.Opens} (h : D ≤ U), openRes h = openLE h := fun h ↦
      openι_cancel ((openRes_openι h).trans (openLE_comp_inclusion h).symm)
    rw [e, e]
    exact h
  have hV : IsOpenPair (openι V₀) (openι V) :=
    ⟨inferInstanceAs (IsOpenImmersion V₀.ι), inferInstanceAs (IsOpenImmersion V.ι), fun x ↦
      (em (x = (y : C.left))).symm.imp (fun h ↦ ⟨⟨x, hV₀ x h⟩, rfl⟩)
        fun (h : x = (y : C.left)) ↦ ⟨⟨x, show x ∈ V from h.symm ▸ hyV⟩, rfl⟩⟩
  obtain ⟨F, σ₀, σ₁, hσ₀, hσ₁, hτ⟩ := exists_transition (G := scheme k M) hD hV τ
  obtain ⟨E, e₀, e₁, he₀, he₁, hγ⟩ := exists_transition hD hV (τ ≫ incl)
  obtain ⟨q, ⟨hqa, hq₀, hq₁⟩, -⟩ := F.existsUnique_desc_sections hD hV hσ₀ hσ₁ hτ
    (E.action.comap incl) e₀ e₁ (by rw [GrpObj.RightAction.lift_comap]; exact hγ)
  rw [GrpObj.RightAction.lift_comap] at hqa
  have hq : q ≫ E.proj = F.proj := F.hom_ext_sections hD hV hσ₀ hσ₁ hτ
    (by rw [reassoc_of% hqa, E.act_proj, lift_fst_assoc, Category.assoc])
    F.act_proj (by rw [reassoc_of% hq₀, he₀, hσ₀]) (by rw [reassoc_of% hq₁, he₁, hσ₁])
  refine ⟨F, E, q, hq, hqa, fun χ ↦ ?_⟩
  obtain ⟨f₀, f₁, hf₀, hf₁, hf⟩ := exists_characterFrames F σ₀ σ₁ hσ₀ hσ₁ τ hτ χ
  -- the transition in the field of functions
  have hz0 := z.ne_zero
  have hu : C.left.germToFunctionField D (charFun D τ (Multiplicative.ofAdd χ)) =
      (z : C.left.functionField) ^ (-l χ) := by
    let ψ : (Γ((openOver D).left, ⊤))ˣ →* C.left.functionFieldˣ :=
      Units.map ((C.left.germToFunctionField D).hom.toMonoidHom.comp
        D.topIso.hom.hom.toMonoidHom)
    have h1 : C.left.germToFunctionField D (charFun D τ (Multiplicative.ofAdd χ)) =
        (ψ (u ^ (-l χ)) : C.left.functionField) :=
      congrArg (fun m : Multiplicative M →* _ ↦ (ψ (m (Multiplicative.ofAdd χ)) :
        C.left.functionField)) ((charactersEquiv M _).apply_symm_apply _)
    have h2 : (ψ u : C.left.functionField) = z :=
      (congrArg (C.left.germToFunctionField D)
        (ConcreteCategory.congr_hom D.topIso.inv_hom_id (g : Γ(C.left, D)))).trans hg
    rw [h1, map_zpow, Units.val_zpow_eq_zpow_val, h2]
  have hc : ((z : C.left.functionField) ^ (-l χ))⁻¹ ≠ 0 := inv_ne_zero (zpow_ne_zero _ hz0)
  have hfib : toFibre _ V₀ f₀ = ((z : C.left.functionField) ^ (-l χ))⁻¹ • toFibre _ V f₁ := by
    rw [eq_inv_smul_iff₀ (zpow_ne_zero _ hz0), ← hu,
      ← toFibre_res (inf_le_left : D ≤ V₀) f₀, ← toFibre_smul,
      ← toFibre_res (inf_le_right : D ≤ V) f₁, hf]
  obtain ⟨hL, hd⟩ := hasLineDegree_det_one f y hyV hV₀ hf₀ hf₁ hc hfib
  refine ⟨hL, ?_⟩
  -- the order of `z ^ n` at the point is `n`
  have hord' : Scheme.ord ((z : C.left.functionField) ^ (-l χ))⁻¹ (y : C.left) = l χ := by
    let := functionFieldAlgebra f
    have := isCurveField f
    rw [ord_toPlace f, ← zpow_neg, neg_neg, CurveField.ord_zpow]
    rw [ord_toPlace f] at hord
    rw [hord, mul_one]
  rw [hord'] at hd
  exact hd

end AlgebraicGeometry.SchemeTorsor

namespace FurtherNotions.SemistableBundles

open GLTwoBorelTorus

variable {k : Type} [Field k] [IsAlgClosed k]

instance : Algebra.FiniteType k (HopfPoint.GLTwo k) :=
  have : Algebra.FinitePresentation (MvPolynomial (Fin 2 × Fin 2) k) (HopfPoint.GLTwo k) :=
    IsLocalization.Away.finitePresentation (HopfPoint.GLTwo.det k)
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin 2 × Fin 2) k))
    inferInstance

/-- The general linear group of degree two. -/
abbrev glGroup : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (G k))).asOver (Spec (CommRingCat.of k))

instance : Flat (glGroup (k := k)).hom := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap k (G k))))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

instance : LocallyOfFinitePresentation (glGroup (k := k)).hom := by
  change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap k (G k))))
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

/-- The root of the upper entry. -/
abbrev root : ℤ × ℤ := (1, -1)

omit [IsAlgClosed k] in
/-- The upper tangent vector has the weight of the root. -/
theorem coact_unitTangent [CharZero k] :
    ((adjointComodule k (G k)).restrict (diagTorus k).toCoalgHom).coact
        (unitTangent (k := k) 0 1) =
      unitTangent (k := k) 0 1 ⊗ₜ[k] AddMonoidAlgebra.single root (1 : k) := by
  refine FDComod.mem_weightSpace.1 ((mem_weightSpace_adjointComodule_iff (φ := diagTorus k)
    (α := root) (ξ := unitTangent 0 1)).2 fun l ↦ ext_entry fun i j ↦ ?_)
  have ht : ∀ a b, entry a b (torusLie (diagTorus k) l) = if a = b then l (e a) else 0 := by
    intro a b
    rw [entry, toForm_torusLie, show diagTorus k _ = diagEntry k a b from diagAlgHom_x k a b,
      diagEntry]
    split_ifs <;> simp [characterForm_single]
  have hl : l root = l (e 0) - l (e 1) := by rw [← map_sub]; rfl
  rw [entry_lie, show entry i j (l root • unitTangent 0 1) = l root * entry i j (unitTangent 0 1)
    from by simp [entry]]
  fin_cases i <;> fin_cases j <;> simp [ht, entry_unitTangent, hl]

/-- On every curve there is a bundle of `GL₂` with a reduction to the diagonal torus in which the
line of the positive root has degree one. -/
theorem exists_rootReduction (Y : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve Y.hom] :
    ∃ (F : SchemeTorsor (SplitTorus.scheme k (ℤ × ℤ)) Y) (E : SchemeTorsor glGroup Y)
      (q : F.tot ⟶ E.tot), q ≫ E.proj = F.proj ∧
      F.act ≫ q = lift (fst F.tot _ ≫ q)
        (snd F.tot _ ≫ algHomEquivSpec (diagTorus k : G k →ₐ[k] _)) ≫ E.act ∧
      Scheme.Modules.IsLocallyFreeOfRank 1 (F.associatedBundle (FDComod.character k root)) ∧
      (Scheme.Modules.det (F.associatedBundle (FDComod.character k root)) 1).HasLineDegree
        Y.hom 1 := by
  have : IsMonHom (algHomEquivSpec (diagTorus k : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) :=
    BorelTorus.isMonHom_algHomEquivSpec (diagTorus k)
  have := CurveBridge.isIntegral Y.hom
  have := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := Y.left))
  obtain ⟨F, E, q, hq, hqa, hdeg⟩ := SchemeTorsor.exists_reduction_degree Y.hom
    (algHomEquivSpec (diagTorus k : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)))
    ⟨y, hy⟩ (AddMonoidHom.fst ℤ ℤ)
  exact ⟨F, E, q, hq, hqa, hdeg root⟩

/-- **On every curve there is a bundle of `GL₂` whose adjoint bundle contains a line of degree
one.** -/
theorem exists_positiveLine [CharZero k] (Y : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve Y.hom] :
    ∃ (E : SchemeTorsor glGroup Y) (L : Y.left.Modules) (i : L ⟶ E.adjointBundle), Mono i ∧
      Scheme.Modules.IsLocallyFreeOfRank 1 L ∧ (Scheme.Modules.det L 1).HasLineDegree Y.hom 1 := by
  obtain ⟨F, E, q, hq, heq, hL, hd⟩ := exists_rootReduction Y
  obtain ⟨i, hi⟩ := SchemeTorsor.exists_mono_characterLine (diagTorus k) q hq heq
    (unitTangent_ne_zero 0 1) coact_unitTangent
  exact ⟨E, _, i, hi, hL, hd⟩

omit [IsAlgClosed k] in
/-- The projection of a curve times a point. -/
theorem snd_point (C : Over (Spec (CommRingCat.of k))) :
    (snd C ((Spec (.of k)).asOver (Spec (.of k)))).left =
      (C ⊗ (Spec (.of k)).asOver (Spec (.of k))).hom := by
  have h : ((Spec (.of k)).asOver (Spec (.of k))).hom = 𝟙 (Spec (.of k)) :=
    Spec.map_id (CommRingCat.of k)
  exact (Category.comp_id _).symm.trans ((congrArg _ h.symm).trans (Over.w (snd C _)))

/-- **On every curve there is a bundle of `GL₂` with a reduction of positive degree** to a parabolic
subgroup. -/
theorem exists_positiveReduction [CharZero k] (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom] :
    ∃ (E : SchemeTorsor glGroup (C ⊗ (Spec (.of k)).asOver (Spec (.of k)))) (H' : Type)
      (_ : CommRing H') (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H') (π : G k →ₐc[k] H')
      (R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) _) (_ : TorsorMapAlong π R E),
      IsParabolic π ∧ ∃ d > 0, (Scheme.Modules.det R.adjointBundle
        (Module.finrank k (PointDerivation k H'))).HasLineDegree
          (snd C ((Spec (.of k)).asOver (Spec (.of k)))).left d := by
  have hf := snd_point C
  have : IsSmoothProjectiveCurve (C ⊗ (Spec (.of k)).asOver (Spec (.of k))).hom :=
    hf ▸ (inferInstance :
      IsSmoothProjectiveCurve (snd C ((Spec (.of k)).asOver (Spec (.of k)))).left)
  obtain ⟨E, L, i, hi, hL, hd⟩ := exists_positiveLine (C ⊗ (Spec (.of k)).asOver (Spec (.of k)))
  have hE := mt (Semistable.forall_parabolic_nonpos_iff (LanglandsSatake.isReductive_glTwo k) E).1
    fun h ↦ absurd (h L i 1 hi hL 1 (hf ▸ hd)) (by norm_num)
  push Not at hE
  obtain ⟨H', _, _, _, π, R, q, hπ, hq, hqa, d, hd, hpos⟩ := hE
  exact ⟨E, H', _, _, ‹_›, π, R, ⟨q, hq, hqa⟩, hπ, d, hpos, hd⟩

/-- **The trivial bundle of `GL₂` has a reduction of negative degree** to a parabolic subgroup. -/
theorem exists_negativeReduction [CharZero k] (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom] :
    ∃ (H' : Type) (_ : CommRing H') (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H')
      (π : G k →ₐc[k] H') (R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) _)
      (_ : TorsorMapAlong π R (SchemeTorsor.trivial glGroup
        (C ⊗ (Spec (.of k)).asOver (Spec (.of k))))),
      IsParabolic π ∧ ∃ d < 0, (Scheme.Modules.det R.adjointBundle
        (Module.finrank k (PointDerivation k H'))).HasLineDegree
          (snd C ((Spec (.of k)).asOver (Spec (.of k)))).left d := by
  have h : ⁅unitTangent (k := k) 0 1, unitTangent 1 0⁆ ≠ 0 := fun h ↦ by
    have h0 : entry 0 0 (0 : PointDerivation k (G k)) = 0 := by simp [entry]
    rw [← h, entry_lie] at h0
    simp [entry_unitTangent] at h0
  obtain ⟨H', _, _, _, π, R, q, hπ, hq, hqa, hd⟩ := Semistable.exists_parabolic_neg_of_section
    (X := C) (K := k) (LanglandsSatake.isReductive_glTwo k) h (P := SchemeTorsor.trivial glGroup _)
    (σ := lift (𝟙 _) (toUnit _ ≫ η)) (lift_fst _ _)
  exact ⟨H', _, _, ‹_›, π, R, ⟨q, hq, hqa⟩, hπ, hd⟩

end FurtherNotions.SemistableBundles

end
