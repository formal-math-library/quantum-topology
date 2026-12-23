/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SpinorSum
import Canon.Lemmas.KTheory.ThomClass.ConnectedStabilisers
import Canon.Lemmas.KTheory.ThomClass.NormUnits

/-!
# Thom classes and their exterior squares

For every compact group a class with compact supports on a representation `V` is the Thom class of a
module of spinors exactly when its exterior square is the Thom class of a module of spinors of
`V × V`.  So a class on an equivariant vector bundle is a Thom class exactly when this holds on the
fibre over each point, for the stabiliser of the point.

## Main results

* `KTheory.SpinorModule.exists_thomClass_eq`: the Thom classes of one representation.
* `KTheory.exists_spinorModule_of_isProduct`: factors of a Thom class.
* `KTheory.exists_eq_thomClass_iff_isProduct`: Thom classes of representations.
* `KTheory.EquivariantVectorBundle.isThomClass_iff`: Thom classes of vector bundles.
-/

noncomputable section

open Matrix Topology

namespace KTheory

open CompactOperatorBundle

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V]

omit [IsTopologicalGroup K] [CompactSpace K] in
/-- **The Thom classes of isomorphic spinors** are equal, up to a character. -/
theorem SpinorModule.thomClass_eq_twistClass {q : V → ℝ} (S S' : SpinorModule K V q) {ν : K →* ℂ}
    (hν : Continuous ν) {U : Matrix (Fin (2 ^ S'.m)) (Fin (2 ^ S.m)) ℂ} (h₁ : Uᴴ * U = 1)
    (h₂ : U * Uᴴ = 1) (hc : ∀ v, S'.clifford v * U = U * S.clifford v)
    (hE : (S'.evenProj - S'.oddProj) * U = U * (S.evenProj - S.oddProj))
    (hr : ∀ k, S'.rep k * U = U * ν k • S.rep k) : S'.thomClass = twistClass hν S.thomClass := by
  refine (scalarPull_id (v := id) isProperMap_id (fun _ _ => rfl) (fun _ => rfl) _).symm.trans
    (S'.scalarPull_thomClass_eq_twistClass S continuous_id isProperMap_id (fun _ _ => rfl)
      (fun _ => rfl) hν h₂ h₁ hr ?_ hc)
  rw [S'.evenProj_eq.1, S.evenProj_eq.1, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, hE]
  simp

omit [IsTopologicalGroup K] [CompactSpace K] in
/-- **The Thom classes of two modules of spinors** of one representation with one form differ by a
character of the group and a sign. -/
theorem SpinorModule.exists_thomClass_eq {q : V → ℝ} (S S' : SpinorModule K V q) :
    ∃ (χ : K →* ℂ) (hχ : Continuous χ), S'.thomClass = repAct (charClass χ hχ) S.thomClass ∨
      S'.thomClass = -repAct (charClass χ hχ) S.thomClass := by
  obtain ⟨U, σ, χ, h₁, h₂, hχ, hc, hE, hr⟩ := FurtherNotions.exists_unitary_of_spinorModules S S'
  let ν : K →* ℂ := Circle.coeHom.comp χ
  have hν : Continuous ν := continuous_subtype_val.comp hχ
  have hr' (k : K) : S'.rep k * U = U * ν k • S.rep k := (hr k).trans (Matrix.mul_smul _ _ _).symm
  refine ⟨ν, hν, ?_⟩
  rw [repAct_charClass]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine .inl (S.thomClass_eq_twistClass S' hν h₁ h₂ hc ?_ hr')
    simpa using hE
  · refine .inr ((scalarPull_id (v := id) isProperMap_id (fun _ _ => rfl)
      (fun _ => rfl) _).symm.trans (S'.scalarPull_thomClass_eq_neg S continuous_id isProperMap_id
        (fun _ _ => rfl) (fun _ => rfl) hν h₂ h₁ hr' ?_ hc))
    rw [S'.evenProj_eq.1, S.evenProj_eq.2, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_sub, hE]
    simp [sub_eq_add_neg]

omit [IsTopologicalGroup K] [CompactSpace K] [ContinuousSMul K V] in
/-- A representation with spinors is a locally compact space. -/
theorem SpinorModule.locallyCompactSpace {q : V → ℝ} (S : SpinorModule K V q) :
    LocallyCompactSpace V :=
  have : LocallyCompactSpace (Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin _ → Fin _ → ℂ))
  S.isClosedEmbedding_clifford.locallyCompactSpace

/-- **Factors of a free generator**: if the exterior product of two classes on a representation with
spinors is a free generator, then so are the classes. -/
theorem IsFreeGenerator.of_isProduct {q : V → ℝ} (S : SpinorModule K V q) {u w : ScalarK K V}
    {t : ScalarK K (V × V)} (ht : IsFreeGenerator t)
    (h : (trivialPairing K V V).IsProduct u w t) : IsFreeGenerator u := by
  have := S.isClosedEmbedding_clifford.isEmbedding.t2Space
  have := S.locallyCompactSpace
  have hS := S.isFreeGenerator_thomClass_of_compact
  have hp := S.isProduct_thomClass S
  obtain ⟨a, rfl, -⟩ := hS.2 u h.augmentation_left
  obtain ⟨b, rfl, -⟩ := hS.2 w h.augmentation_right
  obtain ⟨c, hc, -⟩ := ht.2 (S.prod S).thomClass hp.augmentation_product
  have h₁ := h.unique (hp.repAct_repAct a b)
  refine hS.repAct_unit (r' := repAct b c) ((ht.2 t ht.1).unique ?_ (repAct_repOne t))
  rw [← repAct_repAct, ← repAct_repAct, hc, repAct_repAct, ← h₁]

omit [IsTopologicalGroup K] [CompactSpace K] [ContinuousSMul K V] in
/-- Orthonormal coordinates of `V`, if `V × V` has spinors for the form `q v + q w`. -/
theorem SpinorModule.exists_coordinates_fst {q : V → ℝ}
    (T : SpinorModule K (V × V) fun v => q v.1 + q v.2) {n : ℕ} (hn : Module.finrank ℝ V = n) :
    ∃ e : V ≃L[ℝ] (Fin n → ℝ), ∀ v, e v ⬝ᵥ e v = q v := by
  have := T.finiteDimensional
  have : FiniteDimensional ℝ V := .of_injective (LinearMap.inl ℝ V V) LinearMap.inl_injective
  let c : V →ₗ[ℝ] Matrix (Fin (2 ^ T.m)) (Fin (2 ^ T.m)) ℂ := T.clifford ∘ₗ LinearMap.inl ℝ V V
  have hc : IsEmbedding c :=
    T.isClosedEmbedding_clifford.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have : T2Space V := hc.t2Space
  have : IsTopologicalAddGroup V := hc.isInducing.eq_induced ▸ topologicalAddGroup_induced c
  have : ContinuousSMul ℝ V := hc.isInducing.continuousSMul continuous_id (map_smul c _ _)
  have hq₀ : q 0 = 0 := by
    have h₁ := T.norm_rowCoord_sq 0
    rw [map_zero, norm_zero] at h₁
    simp only [Prod.fst_zero, Prod.snd_zero] at h₁
    linarith
  obtain ⟨e, he⟩ := Spinors.exists_coordinates (T.rowCoord ∘ₗ LinearMap.inl ℝ V V)
    (T.injective_rowCoord.comp LinearMap.inl_injective) hn
  refine ⟨e.toContinuousLinearEquiv, fun v => (he v).trans ((T.norm_rowCoord_sq (v, 0)).trans ?_)⟩
  show q v + q 0 = q v
  rw [hq₀, add_zero]

/-- **Factors of a Thom class**: if the exterior product of two classes on a representation `V` is
the Thom class of a module of spinors of `V × V`, then `V` has spinors, and the classes are the Thom
class times classes of representations whose characters have a product of absolute value one. -/
theorem exists_spinorModule_of_isProduct {q : V → ℝ} {u w : ScalarK K V}
    (T : SpinorModule K (V × V) fun v => q v.1 + q v.2)
    (h : (trivialPairing K V V).IsProduct u w T.thomClass) :
    ∃ (S : SpinorModule K V q) (r r' : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))),
      u = repAct r S.thomClass ∧ w = repAct r' S.thomClass ∧
      ∀ g, ‖equivariantK0.character g r * equivariantK0.character g r'‖ = 1 := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ V = n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := T.exists_coordinates_fst hn
  have he' : (fun v => e v ⬝ᵥ e v) = q := funext he
  have hi : IsInducing e := e.toHomeomorph.isInducing
  have : T2Space V := e.toHomeomorph.isEmbedding.t2Space
  have : IsTopologicalAddGroup V := hi.eq_induced ▸ topologicalAddGroup_induced e
  have : ContinuousSMul ℝ V := hi.continuousSMul continuous_id (map_smul e _ _)
  -- the action
  have hK (k : K) : ∃ f : V →ₗ[ℝ] V, ∀ v, f v = k • v := by
    obtain ⟨f, hf⟩ := T.exists_linearMap_smul k
    exact ⟨LinearMap.fst ℝ V V ∘ₗ f ∘ₗ LinearMap.inl ℝ V V, fun v => congrArg Prod.fst (hf (v, 0))⟩
  have hqK (k : K) (v : V) : q (k • v) = q v := by
    obtain ⟨f, hf⟩ := hK k
    have h₁ := T.form_smul k (v, 0)
    have h₂ : k • (0 : V) = 0 := by rw [← hf, map_zero]
    simpa [h₂] using h₁
  -- the class without the group
  let B := (⊥ : Subgroup K)
  have hB : Continuous B.subtype := continuous_subtype_val
  have hu : IsFreeGenerator (scalarRestrict B u) := by
    have hT (t : B) (v : V) : t • v = v := by rw [Subsingleton.elim t 1, one_smul]
    have h₁ := isProduct_scalarPull hB isProperMap_id (fun _ _ => rfl) isProperMap_id
      (fun _ _ => rfl) h
    have h₂ := T.restrictMap_thomClass B.subtype hB fun _ _ => rfl
    have h₃ : (trivialPairing B V V).IsProduct (scalarRestrict B u) (scalarRestrict B w)
      (T.comap B.subtype hB fun _ _ => rfl).thomClass := h₂ ▸ h₁
    have ht := (T.comap B.subtype hB fun _ _ => rfl).isFreeGenerator_thomClass_of_compact
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · let e' : V ≃L[ℝ] WithTrivialAction B V := ContinuousLinearEquiv.refl ℝ V
      exact ht.of_isProduct ((standardSpinors B e).transport (.id _) e' hT) h₃
    · have h₄ : scalarRestrict B u = 0 := congrArg Subtype.val (eq_zero_of_odd
        (odd_two_mul_add_one m) (e.toHomeomorph.trans
          (EuclideanSpace.equiv _ ℝ).symm.toHomeomorph) hT ⟨_, h₃.augmentation_left⟩)
      rw [h₄] at h₃
      exact (ht.ne_zero (h₃.unique (Pairing.isProduct_zero_left _ IsHomeomorph.id
        h₃.augmentation_right))).elim
  obtain ⟨S⟩ : Nonempty (SpinorModule K V q) := he' ▸ nonempty_spinorModule_of_isFreeGenerator hK
    e (fun k v => by rw [he, he, hqK]) h.augmentation_left hu
  have hS := S.isFreeGenerator_thomClass_of_compact
  have := S.locallyCompactSpace
  obtain ⟨r, rfl, -⟩ := hS.2 u h.augmentation_left
  obtain ⟨r', rfl, -⟩ := hS.2 w h.augmentation_right
  refine ⟨S, r, r', rfl, rfl, fun g => ?_⟩
  have hP := (S.prod S).isFreeGenerator_thomClass_of_compact
  have h₁ := h.unique ((S.isProduct_thomClass S).repAct_repAct r r')
  obtain ⟨χ, hχ, h₂⟩ := (S.prod S).exists_thomClass_eq T
  have h₃ : repAct r r' = charClass χ hχ ∨ repAct r r' = -charClass χ hχ := by
    refine h₂.imp (fun h₂ => (hP.2 _ h.augmentation_product).unique h₁.symm h₂.symm)
      fun h₂ => (hP.2 _ h.augmentation_product).unique h₁.symm ?_
    rw [map_neg, AddMonoidHom.neg_apply]
    exact h₂.symm
  rw [← character_repAct]
  rcases h₃ with h₃ | h₃
  · rw [h₃, character_charClass, norm_apply_eq_one_of_continuous hχ]
  · rw [h₃, map_neg, character_charClass, norm_neg, norm_apply_eq_one_of_continuous hχ]

/-- A class of representations whose characters have absolute value one, times a Thom class, is the
Thom class of other spinors. -/
theorem SpinorModule.exists_repAct_eq_thomClass {q : V → ℝ} (S : SpinorModule K V q)
    {r : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} (h : ∀ g, ‖equivariantK0.character g r‖ = 1) :
    ∃ S' : SpinorModule K V q, repAct r S.thomClass = S'.thomClass := by
  obtain ⟨χ, hχ, rfl | rfl⟩ := exists_eq_charClass_of_norm_character_eq_one h
  · exact ⟨S.twist hχ, (S.thomClass_twist hχ).symm⟩
  · exact ⟨(S.twist hχ).opposite, by
      rw [thomClass_opposite, S.thomClass_twist, map_neg, AddMonoidHom.neg_apply]⟩

/-- **Thom classes of representations and their squares**: for every compact group a class on a
representation is the Thom class of spinors exactly when its exterior square is. -/
theorem exists_eq_thomClass_iff_isProduct {q : V → ℝ} {u : ScalarK K V} :
    (∃ S : SpinorModule K V q, u = S.thomClass) ↔
      ∃ T : SpinorModule K (V × V) fun v => q v.1 + q v.2,
        (trivialPairing K V V).IsProduct u u T.thomClass := by
  constructor
  · rintro ⟨S, rfl⟩
    have := S.isClosedEmbedding_clifford.isEmbedding.t2Space
    have := S.locallyCompactSpace
    exact ⟨S.prod S, S.isProduct_thomClass S⟩
  · rintro ⟨T, hT⟩
    obtain ⟨S, r, r', rfl, hr', h⟩ := exists_spinorModule_of_isProduct T hT
    have hS := S.isFreeGenerator_thomClass_of_compact
    obtain rfl : r = r' := (hS.2 _ hT.augmentation_left).unique rfl hr'.symm
    refine S.exists_repAct_eq_thomClass fun g => ?_
    have h₁ := h g
    rw [norm_mul] at h₁
    nlinarith [norm_nonneg (equivariantK0.character g r)]

/-- **Thom classes of vector bundles.**  For every compact group a class on an equivariant vector
bundle is a Thom class exactly when its restriction to the fibre over each point freely generates
the `K`-group of the fibre with compact supports over the representation ring of the stabiliser, and
the exterior square of the restriction is the Thom class of a module of spinors. -/
theorem EquivariantVectorBundle.isThomClass_iff {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] {E : EquivariantVectorBundle G X} {u : E.totalK} :
    E.IsThomClass u ↔ ∀ x v,
      v = ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1 →
      IsFreeGenerator v ∧ ∃ (q : E.Fibre x → ℝ)
        (T : SpinorModule (MulAction.stabilizer G x) (E.Fibre x × E.Fibre x)
          fun w => q w.1 + q w.2), (trivialPairing _ _ _).IsProduct v v T.thomClass := by
  constructor
  · rintro hu x _ rfl
    obtain ⟨q, S, hS⟩ := hu x
    exact ⟨hu.isFreeGenerator x, q,
      exists_eq_thomClass_iff_isProduct.1 ⟨S, congrArg Subtype.val hS⟩⟩
  · intro h x
    obtain ⟨-, q, hT⟩ := h x _ rfl
    obtain ⟨S, hS⟩ := exists_eq_thomClass_iff_isProduct.2 hT
    exact ⟨q, S, Subtype.ext hS⟩

end KTheory
