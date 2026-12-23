import Canon.Lemmas.Manifold.ShearGeneric
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.MoveSimplex
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.StructureExtension
import Canon.Lemmas.FurtherNotions.FilledBordism.SliceManifold
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts

/-!
# The structure of a bordism in terms of its manifold

The points of a bordism without parameters form a smooth manifold. A structure on the bordism with
values in a vector bundle is a family of linear maps from the tangent spaces of this manifold to the
fibres, and a map from another manifold carries it back.

## Main results

* `FurtherNotions.exists_linearMaps_of_strSimplex`: the family of linear maps.
* `FurtherNotions.exists_linearMaps_comp`: the family carried back.
-/

open Bundle Module Set Function Topology HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {n r : ℕ} {k : Fin n → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- Over a tangent vector the graph of a structured bordism has one point, the value of the
structure. -/
theorem mem_graphInf_iff_exists_eq_total
    {σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k 0} {y v : (Fin r → ℝ) × (Fin n → ℝ)}
    {e : TotalSpace (EuclideanSpace ℝ (Fin n)) E} :
    ((Total.toInf (y.1, y.2, ExtSimplex.vertex 0), extendZeroProd r n v), e) ∈ σ.graphInf ↔
      ∃ h : ((y.1, y.2, ExtSimplex.vertex 0), v) ∈ verticalBundle σ.M, σ.total ⟨_, h⟩ = e := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk_inj.1 hq
    obtain ⟨h₃, h₄⟩ := Prod.mk_inj.1 h₁
    have h₅ : q.1 = ((y.1, y.2, ExtSimplex.vertex 0), v) :=
      Prod.ext (Total.toInf_injective h₃) (extendZeroProd_injective r n h₄)
    exact ⟨h₅ ▸ q.2, (σ.total_congr h₅.symm).trans h₂⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨_, h⟩, rfl⟩

/-- **The structure of a bordism, carried back** by a map to its manifold that is given on a part
`C` of another one. -/
theorem exists_linearMaps_comp (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k 0) [Nonempty X]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {C : Set M} {f : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ f)
    (hfC : ∀ x ∈ C, f x ∈ bordismPoints σ.toPBordSimplex)
    (hdf : ∀ x ∈ C, ∀ v, differential f x v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) (f x)) :
    ∃ (g : M → X) (A : ∀ x, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g x)),
      ContinuousOn (fun v : TangentBundle (𝓡 n) M =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g v.1) (A v.1 v.2)) (TotalSpace.proj ⁻¹' C) ∧
      ∀ x ∈ C, ∀ v, ((Total.toInf ((f x).1, (f x).2, ExtSimplex.vertex 0),
        extendZeroProd r n (differential f x v)), ⟨g x, A x v⟩) ∈ σ.graphInf := by
  have hmem : ∀ x ∈ C, ∀ v, (((f x).1, (f x).2, ExtSimplex.vertex 0), differential f x v) ∈
      verticalBundle σ.M := fun x hx v => ⟨hfC x hx, by
    rw [σ.toPBordSimplex.verticalSpace_eq_tangentSpace (eq_setOf_bordismPoints _) (hfC x hx)]
    exact hdf x hx v⟩
  have hA : ∀ x, ∃ (y : X) (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E y), ∀ (hx : x ∈ C) v,
      (⟨y, A v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = σ.total ⟨_, hmem x hx v⟩ := by
    intro x
    by_cases hx : x ∈ C
    · exact ⟨_, (σ.triv ⟨_, hfC x hx⟩).toLinearMap.comp
        ((differential f x).toLinearMap.codRestrict _ fun v => (hmem x hx v).2), fun _ _ => rfl⟩
    · exact ⟨Classical.arbitrary X, 0, fun h => (hx h).elim⟩
  choose g A hA using hA
  refine ⟨g, A, continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx v =>
    mem_graphInf_iff_exists_eq_total.2 ⟨hmem x hx v, (hA x hx v).symm⟩⟩
  have h₁ : Continuous fun v : TangentBundle (𝓡 n) M => f v.1 :=
    hf.continuous.comp (FiberBundle.continuous_proj _ _)
  have h₂ : Continuous fun v : TangentBundle (𝓡 n) M => differential f v.1 v.2 :=
    Manifold.continuous_mfderiv_apply_of_contMDiff (hf.of_le (by simp))
  have h₃ : Continuous fun v : (TotalSpace.proj : TangentBundle (𝓡 n) M → M) ⁻¹' C =>
      (⟨_, hmem v.1.1 v.2 v.1.2⟩ : verticalBundle σ.M) :=
    (((h₁.fst.prodMk (h₁.snd.prodMk continuous_const)).prodMk h₂).comp
      continuous_subtype_val).subtype_mk _
  exact (σ.continuous_total.comp h₃).congr fun v => (hA _ v.2 _).symm

/-- **The structure of a bordism in terms of its manifold.**  The points of a bordism without
parameters form a smooth manifold, and the structure is given by linear maps from its tangent spaces
to the fibres. -/
theorem exists_linearMaps_of_strSimplex (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k 0) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (bordismPoints σ.toPBordSimplex))
      (_ : IsManifold (𝓡 n) ∞ (bordismPoints σ.toPBordSimplex))
      (g : bordismPoints σ.toPBordSimplex → X)
      (A : ∀ x, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g x)),
      ContMDiff (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
        (Subtype.val : bordismPoints σ.toPBordSimplex → (Fin r → ℝ) × (Fin n → ℝ)) ∧
      (∀ x : bordismPoints σ.toPBordSimplex, Injective (differential Subtype.val x)) ∧
      (∀ (x : bordismPoints σ.toPBordSimplex) v,
        v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) x ↔
          ∃ w, differential Subtype.val x w = v) ∧
      Continuous (fun v : TangentBundle (𝓡 n) (bordismPoints σ.toPBordSimplex) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g v.1) (A v.1 v.2)) ∧
      (∀ x, Injective (A x)) ∧ σ.graphInf = partGraph univ Subtype.val g A := by
  obtain ⟨_, hM, hs, hi, ht, -⟩ := exists_chartedSpace_of_isSubmanifold (d := n)
    (IsEmbedding.subtypeVal (p := (· ∈ bordismPoints σ.toPBordSimplex)))
      (by rw [Subtype.range_coe]; exact σ.isSubmanifold_base)
  rw [Subtype.range_coe] at ht
  obtain ⟨g, A, hA, hAσ⟩ : ∃ (g : bordismPoints σ.toPBordSimplex → X)
      (A : ∀ x, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g x)),
      ContinuousOn (fun v : TangentBundle (𝓡 n) (bordismPoints σ.toPBordSimplex) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g v.1) (A v.1 v.2)) (TotalSpace.proj ⁻¹' univ) ∧
      ∀ x ∈ univ, ∀ v, ((Total.toInf (x.1.1, x.1.2, ExtSimplex.vertex 0),
        extendZeroProd r n (differential Subtype.val x v)), ⟨g x, A x v⟩) ∈ σ.graphInf := by
    rcases isEmpty_or_nonempty X with hX | hX
    · have h : ∀ x : bordismPoints σ.toPBordSimplex, False := fun x => hX.false (σ.base ⟨_, x.2⟩)
      exact ⟨fun x => (h x).elim, fun x => (h x).elim, fun v _ => (h v.1).elim, fun x => (h x).elim⟩
    · exact exists_linearMaps_comp σ hs (fun x _ => x.2) fun x _ v => (ht x _).2 ⟨v, rfl⟩
  refine ⟨_, hM, g, A, hs, hi, ht, continuousOn_univ.1 hA, fun x => ?_, Set.ext fun z => ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h, hv'⟩ := mem_graphInf_iff_exists_eq_total.1 (hAσ x trivial v)
    have h₁ : (⟨_, h.2⟩ : verticalSpace σ.M _) = 0 :=
      (σ.triv ⟨_, h.1⟩).map_eq_zero_iff.1 (eq_zero_of_mk_eq hv'.symm hv)
    exact (injective_iff_map_eq_zero _).1 (hi x) v (congrArg Subtype.val h₁)
  · rintro ⟨⟨⟨⟨a, b, s⟩, u⟩, hx, hu⟩, rfl⟩
    have hs : s = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero s
    subst hs
    have hu' := hu
    rw [σ.toPBordSimplex.verticalSpace_eq_tangentSpace (eq_setOf_bordismPoints _) hx] at hu'
    obtain ⟨v, hv⟩ := (ht ⟨(a, b), hx⟩ u).1 hu'
    obtain ⟨h, h'⟩ := mem_graphInf_iff_exists_eq_total.1 (hAσ ⟨(a, b), hx⟩ trivial v)
    refine ⟨⟨(a, b), hx⟩, trivial, v, Prod.ext
      (congrArg (fun w => (_, extendZeroProd r n w)) hv.symm) (Eq.trans ?_ h')⟩
    exact σ.total_congr (congrArg (Prod.mk _) hv.symm)
  · rintro ⟨x, -, v, rfl⟩
    exact hAσ x trivial v

end FurtherNotions
