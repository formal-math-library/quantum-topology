import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.FusionFieldTheory.Closed.FamilyBordism
import Canon.Lemmas.FusionFieldTheory.Closed.TangentContinuity

/-!
# Structures on families of bordisms given by linear maps

## Main results

* `FurtherNotions.continuous_mk_of_family`: tangent vectors vary continuously if their values under the
  differentials of a family of immersions do.
* `FurtherNotions.exists_strSimplex_of_linearMaps_family`: continuous injective linear maps from the
  tangent spaces of a manifold to the fibres are a structure on a family of bordisms given by a
  family of immersions of the manifold.
-/

open Bundle Module Set Function Topology HigherBord FusionFieldTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {r n l : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {IM : ModelWithCorners ℝ B H} [IsManifold IM ∞ M]
  {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

omit [TopologicalSpace X] [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] in
/-- Tangent vectors at continuously varying points vary continuously if their values under the
differentials of a smooth family of immersions do. -/
theorem continuous_mk_of_family {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : F → M → V}
    (hJ : ContMDiff (𝓘(ℝ, F).prod IM) 𝓘(ℝ, V) ∞ (fun q : F × M => J q.1 q.2))
    (hd : ∀ t x, Injective (mfderiv IM 𝓘(ℝ, V) (J t) x)) {Z : Type*} [TopologicalSpace Z]
    {q : Z → F × M} (hq : Continuous q) {v : ∀ z, TangentSpace IM (q z).2}
    (hv : Continuous fun z => mfderiv IM 𝓘(ℝ, V) (J (q z).1) (q z).2 (v z)) :
    Continuous fun z => (⟨(q z).2, v z⟩ : TangentBundle IM M) := by
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  let L (q : F × M) : TangentSpace (𝓘(ℝ, F).prod IM) q →ₗ[ℝ] F × V :=
    LinearMap.prodMap LinearMap.id (mfderiv IM 𝓘(ℝ, V) (J q.1) q.2).toLinearMap
  have he := (contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, F)) (M := F) (I' := IM) (M' := M)
    (n := 0)).continuous
  have he₁ := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp (continuous_fst.comp he)
  have hL : Continuous fun ξ : TangentBundle (𝓘(ℝ, F).prod IM) (F × M) => L ξ.1 ξ.2 :=
    (continuous_snd.comp he₁).prodMk ((continuous_mfderiv_family (hJ.of_le (by simp))).comp
      ((continuous_fst.comp he₁).prodMk (continuous_snd.comp he)))
  have h := continuous_mk_of_comp_injective (L := L)
    (fun q => injective_id.prodMap (hd q.1 q.2)) hL hq (v := fun z => ((0 : F), v z))
    (continuous_const.prodMk hv)
  exact continuous_snd.comp (he.comp h)

/-- Let a family of bordisms consist of the points in the boxes of a family `J` of immersions of the
manifold `M`.  Injective linear maps `A` from the tangent spaces of `M` to the fibres, depending
continuously on time and the tangent vector, are a structure on it. -/
theorem exists_strSimplex_of_linearMaps_family (hB : finrank ℝ B = n) {K : Fin n → ℕ}
    {J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod IM) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin l → ℝ) × M => J q.1 q.2))
    (hd : ∀ t x, Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (hemb : IsEmbedding (familyPoint J)) (τ : PBordSimplex r n n K l)
    (hτM : τ.M = familyPoint J '' {q | (familyPoint J q).2 ∈ boxFamily τ.I})
    (hτv : ∀ q, (familyPoint J q).2 ∈ boxFamily τ.I →
      verticalSpace τ.M (familyPoint J q) = LinearMap.range
        (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J q.1) q.2).toLinearMap)
    {g : (Fin l → ℝ) × M → X} {A : ∀ q : (Fin l → ℝ) × M, B →ₗ[ℝ] E (g q)}
    (hA : Continuous fun w : (Fin l → ℝ) × TangentBundle IM M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g (w.1, w.2.1)) (A (w.1, w.2.1) w.2.2))
    (hinj : ∀ q, Injective (A q)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n K l, σ.toPBordSimplex = τ ∧
      ∀ z, z ∈ σ.graphInf ↔ ∃ (q : (Fin l → ℝ) × M) (v : TangentSpace IM q.2),
        (familyPoint J q).2 ∈ boxFamily τ.I ∧ z = (((familyPoint J q).toInf,
            extendZeroProd r n (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J q.1) q.2 v)),
          ⟨g q, A q v⟩) := by
  -- the points of the bordism
  let S : Set ((Fin l → ℝ) × M) := {q | (familyPoint J q).2 ∈ boxFamily τ.I}
  let Φ : S ≃ₜ τ.M := (hemb.homeomorphImage S).trans (Homeomorph.setCongr hτM.symm)
  have hΦ (y : τ.M) : familyPoint J (Φ.symm y).1 = y := congrArg Subtype.val (Φ.apply_symm_apply y)
  -- the vertical vectors
  let D (q : (Fin l → ℝ) × M) : TangentSpace IM q.2 →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J q.1) q.2).toLinearMap
  have hD (y : τ.M) : LinearMap.range (D (Φ.symm y).1) = verticalSpace τ.M y := by
    rw [← hΦ y]
    exact (hτv _ (Φ.symm y).2).symm
  let e (y : τ.M) : TangentSpace IM (Φ.symm y).1.2 ≃ₗ[ℝ] verticalSpace τ.M y :=
    (LinearEquiv.ofInjective (D (Φ.symm y).1) (hd _ _)).trans (LinearEquiv.ofEq _ _ (hD y))
  have he (y : τ.M) (v) : (e y v : (Fin r → ℝ) × (Fin n → ℝ)) = D (Φ.symm y).1 v := rfl
  have hfin (x : X) : FiniteDimensional ℝ (E x) ∧ finrank ℝ (E x) = n := by
    have c := ((trivializationAt (EuclideanSpace ℝ (Fin n)) E x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ _ _))
    exact ⟨c.symm.finiteDimensional, c.finrank_eq.trans finrank_euclideanSpace_fin⟩
  let A' (q : (Fin l → ℝ) × M) : TangentSpace IM q.2 ≃ₗ[ℝ] E (g q) :=
    have := (hfin (g q)).1
    LinearEquiv.ofInjectiveOfFinrankEq (A q) (hinj q) (hB.trans (hfin (g q)).2.symm)
  let triv (y : τ.M) : verticalSpace τ.M y ≃ₗ[ℝ] E (g (Φ.symm y).1) := (e y).symm.trans (A' _)
  have hc : Continuous fun p : verticalBundle τ.M => TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
      (g (Φ.symm ⟨p.1.1, p.2.1⟩).1) (triv ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩) := by
    have hq : Continuous fun p : verticalBundle τ.M => (Φ.symm ⟨p.1.1, p.2.1⟩).1 :=
      continuous_subtype_val.comp (Φ.symm.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
    refine hA.comp ((continuous_fst.comp hq).prodMk (continuous_mk_of_family hJ hd hq
      (v := fun p => (e ⟨p.1.1, p.2.1⟩).symm ⟨p.1.2, p.2.2⟩)
      ((continuous_snd.comp continuous_subtype_val).congr fun p => ?_)))
    exact (congrArg Subtype.val ((e ⟨p.1.1, p.2.1⟩).apply_symm_apply ⟨p.1.2, p.2.2⟩)).symm
  have h₀ : Continuous fun y : τ.M => (⟨(y, 0), y.2, zero_mem _⟩ : verticalBundle τ.M) :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hbase : Continuous fun y : τ.M => g (Φ.symm y).1 :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp (hc.comp h₀)
  refine ⟨StrSimplex.ofContinuous τ (fun y => g (Φ.symm y).1) hbase triv hc, rfl,
    fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨⟨y, w⟩, hy, hw⟩, rfl⟩
    have hw' : D _ ((e ⟨y, hy⟩).symm ⟨w, hw⟩) = w :=
      congrArg Subtype.val ((e ⟨y, hy⟩).apply_symm_apply ⟨w, hw⟩)
    refine ⟨(Φ.symm ⟨y, hy⟩).1, (e ⟨y, hy⟩).symm ⟨w, hw⟩, (Φ.symm ⟨y, hy⟩).2,
      Prod.ext (Prod.ext ?_ ?_) rfl⟩
    · exact congrArg Total.toInf (hΦ ⟨y, hy⟩).symm
    · exact congrArg (extendZeroProd r n) hw'.symm
  · rintro ⟨q, v, hq, rfl⟩
    obtain ⟨y, hy⟩ := Φ.symm.surjective ⟨q, hq⟩
    obtain rfl : (Φ.symm y).1 = q := congrArg Subtype.val hy
    refine ⟨⟨(y, e y v), y.2, (e y v).2⟩, Prod.ext (Prod.ext ?_ rfl) ?_⟩
    · exact congrArg Total.toInf (hΦ y).symm
    · exact congrArg (fun v => (⟨_, A' _ v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))
        ((e y).symm_apply_apply v)

end FurtherNotions
