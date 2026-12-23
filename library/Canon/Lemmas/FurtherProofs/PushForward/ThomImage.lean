/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ThomInjective
import Canon.Lemmas.KTheory.FHT.ThomRank
import Canon.Lemmas.KTheory.Sections.Exact
import Canon.Lemmas.FurtherProofs.PushForward.ThomProduct

/-!
# Images under Thom homomorphisms of twisted classes

The twisted classes over `Y × V` are classes of functions on `V` with values in the sections over
`Y`.  In these terms the Thom homomorphism of twisted classes is exterior multiplication by the Thom
class, so it is bijective when that multiplication is.

## Main results

* `KTheory.CompactOperatorBundle.isThomImage_iff`: the comparison.
* `KTheory.CompactOperatorBundle.existsUnique_isThomImage`: each class has one preimage.
* `KTheory.CompactOperatorBundle.existsUnique_isThomImage_pi`: the Thom isomorphism for the
  twistings of a power of a simply connected compact group.
-/

noncomputable section

open Filter Topology
open scoped Matrix OnePoint ZeroAtInfty

/-- Clifford multiplication embeds the representation in the matrices. -/
theorem KTheory.SpinorModule.isClosedEmbedding_clifford {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] {q : V → ℝ}
    (S : SpinorModule G V q) : IsClosedEmbedding S.clifford := by
  let i : Fin (2 ^ S.m) := ⟨0, Nat.two_pow_pos _⟩
  let F : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ → ℝ := fun M => ((M * M) i i).re
  have hF : Continuous F := Complex.continuous_re.comp
    ((continuous_id.matrix_mul continuous_id).matrix_elem i i)
  have hq : ∀ v, F (S.clifford v) = q v := fun v => by simp [F, S.clifford_mul_self]
  have hi : Function.Injective S.clifford := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h
    have h0 := hq v
    rw [hv] at h0
    simp [F] at h0
    exact (S.form_pos v h).ne h0
  have ht : Tendsto S.clifford (cocompact V) (cocompact _) :=
    (tendsto_comap_iff (g := F).2 ((S.tendsto_form.congr fun v => (hq v).symm).mono_right
      atTop_le_cocompact)).mono_right (comap_cocompact_le hF)
  have : LocallyCompactSpace (Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin (2 ^ S.m) → Fin (2 ^ S.m) → ℂ))
  exact .of_continuous_injective_isClosedMap S.continuous_clifford hi
    (isProperMap_iff_tendsto_cocompact.2 ⟨S.continuous_clifford, ht⟩).isClosedMap

namespace KTheory.CompactOperatorBundle

variable {G X Y H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X)

section Slices

variable {V : Type*} [TopologicalSpace V] [T2Space V] [MulAction G V] [ContinuousSMul G V]

variable (V) in
/-- The slices of the sections over `Y × V`. -/
def productSlices :
    (τ.pullback (compFst (V := V) f)).Sections →ₙₐ[ℂ] C₀(V, (τ.pullback f).Sections) :=
  ((τ.pullback f).curry V).comp ((τ.isBundleMap_sliceFrame f).pullback isProperMap_id)

variable (V) in
/-- The sections over `Y × V` in the algebra of products. -/
def sectionsTarget : Unitization ℂ (τ.pullback (compFst (V := V) f)).Sections →ₐ[ℂ]
    (τ.scalarPairing f (V := V)).productAlgebra :=
  (τ.scalarPairing f (V := V)).targetMap

/-- The sections over `Y × V` in the algebra of products become the functions of their slices. -/
theorem thomValues_sectionsTarget (r : Unitization ℂ (τ.pullback (compFst (V := V) f)).Sections) :
    τ.thomValues f V (τ.sectionsTarget f V r) =
      AlgAction.onePointHom V (AlgAction.unitMap (τ.productSlices f V) r) := by
  refine DFunLike.congr_fun (Unitization.algHom_ext'' (R := ℂ)
    (φ := (τ.thomValues f V).comp (τ.sectionsTarget f V))
    (ψ := (AlgAction.onePointHom V).comp (AlgAction.unitMap (τ.productSlices f V))) fun t => ?_) r
  let s : (τ.pullback (compFst (V := V) f)).sectionAlgebra := t
  have hs : ((τ.scalarPairing f (V := V)).targetMap (s : Unitization ℂ _)).1 =
      (τ.scalarPairing f).ofTarget s :=
    DFunLike.congr_fun (Unitization.lift.symm_apply_apply (τ.scalarPairing f (V := V)).ofTarget) s
  have ht : AlgAction.onePointHom V
      (AlgAction.unitMap (τ.productSlices f V) (t : Unitization ℂ _)) = τ.sliceValues f V s := by
    simp [AlgAction.onePointHom, AlgAction.unitMap, Unitization.lift_apply]
    rfl
  refine τ.functionValues_injective f V (funext fun z => ?_)
  exact (τ.scalarAndValues_thomValues f V _ z).trans ((congrArg (τ.ambientValue f V z) hs).trans
    ((τ.ambientValue_ofTarget f V s z).trans
      (congrArg (fun F : C(OnePoint V, _) => scalarAndValues (τ.pullback f) (F z)) ht.symm)))

variable [IsTopologicalGroup G] [CompactSpace G] [LocallyCompactSpace V]

omit [T2Space V] in
/-- Taking slices commutes with the actions. -/
theorem isEquivariant_productSlices : (τ.pullback (compFst (V := V) f)).sectionsAction.IsEquivariant
    ((τ.pullback f).sectionsAction.zeroAtInftySpace V) (τ.productSlices f V) :=
  isEquivariant_curry.comp ((τ.isBundleMap_sliceFrame f).isEquivariant_pullback isProperMap_id)

/-- **Twisted classes over `Y × V` are classes of functions on `V`** with values in the sections
over `Y`. -/
theorem k0Map_productSlices_bijective [T2Space Y] : Function.Bijective
    (AlgAction.k0Map (τ.productSlices f V) (τ.isEquivariant_productSlices f)) := by
  let e := (IsBundleMap.k0EquivOfHomeomorph (e := Homeomorph.refl (Y × V))
    (τ.isBundleMap_sliceFrame f)).trans ((τ.pullback f).k0EquivProd V)
  exact (funext fun z => AlgAction.k0Map_k0Map _ _ z : ⇑e = _) ▸ e.bijective

/-- The functions of the slices of a twisted class. -/
theorem sectionsHom_k0Map_productSlices (z : (τ.pullback (compFst (V := V) f)).sectionsAction.k0) :
    (τ.pullback f).sectionsAction.sectionsHom V
        (AlgAction.k0Map (τ.productSlices f V) (τ.isEquivariant_productSlices f) z) =
      equivariantK0.map (τ.thomValues f V) (τ.thomValues_action f V)
        (equivariantK0.map (τ.scalarPairing f (V := V)).targetMap
          (τ.scalarPairing f (V := V)).targetMap_action
          ((τ.pullback (compFst (V := V) f)).twistedKEquiv z)) :=
  k0_map_square _ (τ.isEquivariant_productSlices f).unitMap _
    ((τ.pullback f).sectionsAction.onePointHom_equivariant V) (τ.sectionsTarget f V)
    (τ.scalarPairing f (V := V)).targetMap_action _ (τ.thomValues_action f V)
    (fun r => (τ.thomValues_sectionsTarget f r).symm) _

end Slices

/-- The identification with the normed algebra on the twisted classes. -/
theorem map_toNormed_twistedKEquiv [IsTopologicalGroup G] [CompactSpace G]
    (σ : CompactOperatorBundle G Y H P) (y : σ.sectionsAction.k0) :
    equivariantK0.map σ.toNormed σ.toNormed_action (σ.twistedKEquiv y) =
      σ.sectionsAction.k0ToL1 y := by
  let φ : Unitization ℂ σ.Sections →ₐ[ℂ] WithLp 1 (Unitization ℂ σ.Sections) := σ.toNormed
  have h : φ = AlgAction.toL1Hom σ.Sections := AlgHom.ext fun a => WithLp.ofLp_injective 1
    ((σ.ofLp_toNormed a).trans (Unitization.inl_fst_add_inr_snd_eq a))
  exact k0_map_congr h σ.toNormed_action σ.sectionsAction.toL1Hom_equivariant _

section Thom

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [LocallyCompactSpace V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)
  [IsTopologicalGroup G] [CompactSpace G]

variable {τ f S} in
/-- The slices of an image under the Thom homomorphism. -/
theorem IsThomImage.k0Map_productSlices {y : (τ.pullback f).twistedK}
    {z : (τ.pullback (compFst (V := V) f)).twistedK} (h : τ.IsThomImage f S y z) :
    AlgAction.k0Map (τ.productSlices f V) (τ.isEquivariant_productSlices f)
        ((τ.pullback (compFst (V := V) f)).twistedKEquiv.symm z) =
      S.thomHom (τ.pullback f).sectionsAction ((τ.pullback f).twistedKEquiv.symm y) := by
  refine (τ.pullback f).sectionsAction.sectionsHom_injective V ?_
  refine (τ.sectionsHom_k0Map_productSlices f _).trans ((congrArg _ h.map_eq_cross).trans
    ((τ.map_thomValues_cross f S _).trans (Eq.trans ?_
      ((τ.pullback f).sectionsAction.sectionsHom_thomHom S.map_infty_scalarThomClass _).symm)))
  exact congrArg₂ (fun b r => exteriorMul V _ _ b r) S.map_thomClass
    (map_toNormed_twistedKEquiv (τ.pullback f) _)

/-- **Images under the Thom homomorphism** are exterior products with the Thom class. -/
theorem isThomImage_iff [T2Space Y] {y : (τ.pullback f).twistedK}
    {z : (τ.pullback (compFst (V := V) f)).twistedK} : τ.IsThomImage f S y z ↔
      S.thomHom (τ.pullback f).sectionsAction ((τ.pullback f).twistedKEquiv.symm y) =
        AlgAction.k0Map (τ.productSlices f V) (τ.isEquivariant_productSlices f)
          ((τ.pullback (compFst (V := V) f)).twistedKEquiv.symm z) := by
  refine ⟨fun hy => hy.k0Map_productSlices.symm, fun hy => ?_⟩
  obtain ⟨w, hw, -⟩ := (τ.scalarPairing f (V := V)).existsUnique_isProduct IsHomeomorph.id y.2
    S.augmentation_thomClass_eq_zero
  let w' : (τ.pullback (compFst (V := V) f)).twistedK :=
    ⟨w, hw.augmentation_product⟩
  have hwz : w' = z := (τ.pullback (compFst (V := V) f)).twistedKEquiv.symm.injective
    ((τ.k0Map_productSlices_bijective f).1
      ((IsThomImage.k0Map_productSlices (z := w') hw).trans hy))
  exact hwz ▸ hw

/-- **The Thom isomorphism for twisted classes.**  Each class over `Y × V` is the image of exactly
one class over `Y`, when exterior multiplication by the Thom class is bijective for the sections
over `Y`. -/
theorem existsUnique_isThomImage [T2Space Y]
    (h : Function.Bijective (S.thomHom (τ.pullback f).sectionsAction))
    (z : (τ.pullback (compFst (V := V) f)).twistedK) :
    ∃! y : (τ.pullback f).twistedK, τ.IsThomImage f S y z :=
  (existsUnique_congr fun _ => τ.isThomImage_iff f S).2
    ((h.comp (τ.pullback f).twistedKEquiv.symm.bijective).existsUnique _)

end Thom

section Power

open LieAlgebra LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {T : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {K : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace K] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {b : LieAlgebra.Basis ι T} {θ : L →ₛₗ[starRingEnd ℂ] L}

/-- **The Thom isomorphism for the twistings of a power of a simply connected compact group.** -/
theorem existsUnique_isThomImage_pi (hF : IsCompactFrame (matrixSubmonoid K) φ b θ) {k : ℕ}
    {X Y H P V : Type*} [TopologicalSpace X] [MulAction (Fin k → K) X]
    [ContinuousSMul (Fin k → K) X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] [TopologicalSpace P] [MulAction (Fin k → K) P] [TopologicalSpace Y] [T2Space Y]
    [MulAction (Fin k → K) Y] [ContinuousSMul (Fin k → K) Y] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [MulAction (Fin k → K) V] [ContinuousSMul (Fin k → K) V] {q : V → ℝ}
    (τ : CompactOperatorBundle (Fin k → K) X H P) (f : EquivariantMap (Fin k → K) Y X)
    (S : SpinorModule (Fin k → K) V q) (z : (τ.pullback (compFst (V := V) f)).twistedK) :
    ∃! y : (τ.pullback f).twistedK, τ.IsThomImage f S y z :=
  have hS := S.isClosedEmbedding_clifford
  have := hS.isEmbedding.t2Space
  have := hS.isInducing.topologicalAddGroup S.clifford
  have := hS.isInducing.continuousSMul continuous_id fun {c v} => map_smul S.clifford c v
  have := S.finiteDimensional
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
  τ.existsUnique_isThomImage f S (S.thomHom_bijective hF _) z

end Power

end KTheory.CompactOperatorBundle

end
