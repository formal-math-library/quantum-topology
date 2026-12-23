import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Perfect
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Perfect
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectCriterion

/-!
# Differentials of amplitude `[0, 1]` at the points over fields

A semifree algebra with finitely many generators in each degree has perfect differentials of Tor
amplitude `[0, 1]` if their base changes along all maps to fields have no homology above degree one.
At a maximal ideal of `H₀` this splits the linear complex above degree one.

## Main results

* `DerivedGeometry.FreeGenerators.isExactAfterTensor_of_residue_vanishing`;
* `DerivedGeometry.FreeGenerators.isPerfectOfTorAmplitude_iff_field_fibres`.
-/

universe u

open CategoryTheory CommDGAlgCat TensorProduct

namespace DerivedGeometry.FreeGenerators

open DGModule DG SemifreeModule Amplitude

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- The differential of a generator in the base change to `H₀` is that in the linear complex. -/
theorem classDifferential_differentialsModule
    (hA : ∀ e : ℤ, e < 0 → ∀ a ∈ A.obj.deg e, a = 0) (i : G.Index) :
    G.differentialsModule.classDifferential hA i = G.linearD (Finsupp.single i 1) := by
  rw [linearD_single, one_smul]
  exact Finsupp.ext fun j => G.classZero_partialD (A.obj.d (G.gen i)) j

omit [Algebra ℚ k] in
/-- A coefficient on a generator, as a tensor. -/
theorem coefficientsEquiv_symm_single (N : Type u) [AddCommGroup N] [Module A.zeroHomology N]
    (i : G.Index) (y : N) : (coefficientsEquiv G N).symm (Finsupp.single i y) =
      y ⊗ₜ[A.zeroHomology] Finsupp.single i 1 := by
  classical
  refine (coefficientsEquiv G N).symm_apply_eq.2 (Finsupp.ext fun j => ?_)
  by_cases hj : i = j
  · subst hj
    simp [coefficientsEquiv]
  · simp [coefficientsEquiv, Finsupp.single_eq_of_ne (Ne.symm hj)]

/-- The linear complex is exact above degree one after every tensor product if the base changes of
the differentials to the residue fields of `H₀` have no homology there. -/
theorem isExactAfterTensor_of_residue_vanishing
    (hA : ∀ e : ℤ, e < 0 → ∀ a ∈ A.obj.deg e, a = 0) (hG : ∀ d, {i | G.degree i = d}.Finite)
    (h : ∀ m : Ideal A.zeroHomology, m.IsMaximal → ∀ q : ℤ, 1 < q →
      (G.differentialsModule.baseChange (residueMap hA m).hom).toDGModule.HomologyVanishes q) :
    IsExactAfterTensor G := by
  refine isExactAfterTensor G fun N _ _ d hd z hz hdz => ?_
  let D := G.linearD ∘ₗ (G.linearPiece (d + 1)).subtype
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : G.LinearModule →ₗ[A.zeroHomology] G.LinearModule ⧸ LinearMap.range D,
      ∀ i, G.degree i = d → (LinearMap.range D).mkQ (Finsupp.single i 1) =
        Ψ (G.linearD (Finsupp.single i 1)) := by
    obtain ⟨Ψ, hΨ⟩ := exists_factor_classD hA (F := G.differentialsModule) (q := d)
      ((hG d).subset fun i (hi : (G.degree i : ℤ) = d) => Int.natCast_inj.1 hi)
      (fun m hm => h m hm d (by omega)) (LinearMap.range D).mkQ fun i hi => by
        refine (congrArg (LinearMap.range D).mkQ
          (G.classDifferential_differentialsModule hA i)).trans
            ((Submodule.Quotient.mk_eq_zero _).2 ⟨⟨Finsupp.single i 1, G.mem_linearPiece.2
              fun j hj => Finsupp.single_eq_of_ne fun e => hj ?_⟩, rfl⟩)
        subst e
        exact Int.natCast_inj.1 (hi.trans (Nat.cast_succ d).symm)
    exact ⟨Ψ, fun i hi => (hΨ i (congrArg _ hi)).trans
      (congrArg Ψ (G.classDifferential_differentialsModule hA i))⟩
  let t := (coefficientsEquiv G N).symm z
  have ht : G.linearD.lTensor N t = 0 := (coefficientsEquiv G N).injective <| by
    rw [coefficientsEquiv_lTensor, LinearEquiv.apply_symm_apply, hdz, map_zero]
  have hq : (LinearMap.range D).mkQ.lTensor N t = 0 := by
    rw [← map_zero (Ψ.lTensor N), ← ht, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    simp only [t]
    rw [← z.sum_single, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coefficientsEquiv_symm_single, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hΨ i (by_contra fun e =>
      Finsupp.mem_support_iff.1 hi (hz i e)), LinearMap.comp_apply]
  obtain ⟨s, hs⟩ := (lTensor_exact N D.exact_map_mkQ_range (Submodule.mkQ_surjective _) t).1 hq
  refine ⟨coefficientsEquiv G N ((G.linearPiece (d + 1)).subtype.lTensor N s),
    fun i hi => coefficientsEquiv_subtype_apply G N (d + 1) s i hi, ?_⟩
  rw [← coefficientsEquiv_lTensor, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  exact (congrArg _ hs).trans ((coefficientsEquiv G N).apply_symm_apply z)

/-- **Perfect differentials of amplitude `[0, 1]` are recognised over fields**, by any resolution,
when each degree has finitely many generators. -/
theorem isPerfectOfTorAmplitude_iff_field_fibres (hG : ∀ d, {i | G.degree i = d}.Finite)
    {Q : SemifreeModule A.obj} (hQ : IsSemifreeResolution Q (differentials A)) :
    (differentials A).IsPerfectOfTorAmplitude 0 1 ↔
      ∀ (K : Type u) [CommRing K] [Algebra k K], IsField K → ∀ (x : A ⟶ ofAlgebra k K) (n : ℤ),
        1 < n → (Q.baseChange x.hom).toDGModule.HomologyVanishes n := by
  refine ⟨fun ⟨P, hP, _, hamp⟩ K _ _ _ x n hn => G.hasTorAmplitude_of_resolution hP hamp hQ
    (ofAlgebra k K) x (fun n hn => by simp [degreeZeroDeg, hn]) n fun h => by
      have := h.2
      omega, fun h => ?_⟩
  have hA : ∀ e : ℤ, e < 0 → ∀ a ∈ A.obj.deg e, a = 0 := fun e he a ha => G.eq_zero_of_neg he ha
  have hres (m : Ideal A.zeroHomology) (hm : m.IsMaximal) (q : ℤ) (hq : 1 < q) :
      (G.differentialsModule.baseChange (residueMap hA m).hom).toDGModule.HomologyVanishes q := by
    obtain ⟨p, hp, g, hg, l, hl, e⟩ := G.exists_retraction_of_resolution hQ
    exact homologyVanishes_baseChange_of_retraction _ hp hg hl e
      (h _ ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm) _ q hq)
  refine ⟨G.differentialsModule, G.isSemifreeResolution_differentialsModule,
    isRetractOfFinite_of_residue_vanishing hA (a := 0) (fun q => ?_) (fun i => Int.natCast_nonneg _)
      hres, G.hasTorAmplitude_differentialsModule_of_exact
        (G.isExactAfterTensor_of_residue_vanishing hA hG hres)⟩
  exact (hG q.toNat).subset fun i (hi : (G.degree i : ℤ) = q) => by
    show G.degree i = q.toNat
    omega

end DerivedGeometry.FreeGenerators
