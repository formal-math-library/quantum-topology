/-
The classes in local homology of the chains which represent an orientation.
-/
import Canon.Lemmas.SharedLemmasB.UnderlyingManifold
import Canon.Lemmas.Manifold.LocalSimplexFaces
import Canon.Lemmas.Manifold.OrientationAlong

/-!
# Classes of the chains which represent an orientation

Let `o` be an orientation of the tangent spaces of a manifold.  The chains which represent `o` at a
point `x` have one class in the local homology at `x`, and these classes come from an orientation of
the manifold in local homology.

## Main results

* `Published3.exists_orientation_eq_relChainClass`: the orientation in local homology.
* `Published3.relChainClass_eq_of_isLocalCycleAt`: the chains at a point have one class.
-/

open AlgebraicTopology Module Manifold

namespace Published3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {n : ℕ}

/-- The class of the affine simplices with positive frames is that of a chain which represents the
orientation. -/
theorem exists_isLocalCycleAt_of_hasSimplexClass {o : Manifold.Orientation I M} {x : M}
    {κ : homologyAlong ℤ ({x} : Set M) (finrank ℝ E)}
    (h : HasSimplexClass (continuousOn_extChartAt_symm_interior (I := I) x) x (o.toFun x) κ) :
    ∃ z : singularChain M (finrank ℝ E), IsLocalCycleAt o z x ∧ relChainClass {x}ᶜ _ z = κ := by
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω, hκ⟩ := h
  refine ⟨Finsupp.single (affineSimplexOn (continuousOn_extChartAt_symm_interior x) a ha) 1,
    ⟨a, w, t₀, affineSimplexOn (continuousOn_extChartAt_symm_interior x) a ha, 0, 0, 1,
      fun i k hk => ?_, .inl ⟨hω, rfl⟩, ht₀, ?_, fun t => ⟨interior_subset (ha t), ?_⟩,
      Submodule.zero_mem _, by rw [map_zero, sub_self, sub_zero]⟩, hκ⟩
  · obtain rfl : k = i.succ := Fin.ext hk
    exact hw i
  · have h := (extChartAt I x).right_inv (interior_subset (ha t₀))
    rw [h₀] at h
    exact h.symm
  · exact DFunLike.congr_fun (SingularSimplex.toMap_ofMap _) t

/-- A manifold whose tangent spaces are oriented has an orientation in local homology whose classes
are those of the chains which represent the given orientation. -/
theorem exists_orientation_eq_relChainClass [T2Space M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (hn : finrank ℝ E = n) (h0 : n ≠ 0) (o : Manifold.Orientation I M) :
    ∃ μ : TopManifold.Orientation n M, ∀ x : ↥(TopManifold.manifoldInterior n M),
      ∃ z : singularChain M n, IsLocalCycleAt o z x ∧
        relChainClass {(x : M)}ᶜ n z = (homologyAlong.map ℤ Subtype.val continuous_subtype_val
          Subtype.val_injective x n).hom (μ.toFun x).val := by
  subst hn
  exact ⟨SharedLemmasB.UnderlyingManifold.topOrientation h0 o, fun x =>
    exists_isLocalCycleAt_of_hasSimplexClass
      (SharedLemmasB.UnderlyingManifold.hasSimplexClass_topOrientation h0 o x)⟩

/-- A chain which represents an orientation at a point is a cycle modulo the complement of the
point. -/
theorem singularChainBoundary_mem_of_isLocalCycleAt (hn : finrank ℝ E = n)
    {o : Manifold.Orientation I M} {z : singularChain M n} {x : M} (h : IsLocalCycleAt o z x) :
    singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) := by
  obtain ⟨a, b, t₀, τ, w, u, c, hb, -, ht₀, hp, hτ, hu, hw⟩ := h
  exact singularChainBoundary_mem_compl_of_local hn b hb ht₀ hp hτ hu hw

/-- The chains which represent an orientation at an interior point have one class. -/
theorem relChainClass_eq_of_isLocalCycleAt (hn : finrank ℝ E = n) {o : Manifold.Orientation I M}
    {z z' : singularChain M n} {x : M} (hx : I.IsInteriorPoint x) (h : IsLocalCycleAt o z x)
    (h' : IsLocalCycleAt o z' x) : relChainClass {x}ᶜ n z = relChainClass {x}ᶜ n z' :=
  relChainClass_eq_of_homologousRel (singularChainBoundary_mem_of_isLocalCycleAt hn h)
    (h.homologousRel hn hx h')

/-- The chains which represent the opposite orientation have the opposite class. -/
theorem relChainClass_eq_neg_of_isLocalCycleAt (hn : finrank ℝ E = n)
    {o o' : Manifold.Orientation I M} {z z' : singularChain M n} {x : M} (hx : I.IsInteriorPoint x)
    (ho : o'.toFun x = -o.toFun x) (h : IsLocalCycleAt o z x) (h' : IsLocalCycleAt o' z' x) :
    relChainClass {x}ᶜ n z' = -relChainClass {x}ᶜ n z := by
  rw [relChainClass_eq_of_isLocalCycleAt hn hx h' (h.neg_of_toFun_eq_neg ho), ← neg_one_zsmul z,
    relChainClass_zsmul (singularChainBoundary_mem_of_isLocalCycleAt hn h), neg_one_zsmul]

/-- The class of a chain which represents an orientation differs from its negative. -/
theorem relChainClass_ne_neg_of_isLocalCycleAt [T2Space M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (hn : finrank ℝ E = n) (h0 : n ≠ 0) {o : Manifold.Orientation I M}
    {z : singularChain M n} {x : M} (h : IsLocalCycleAt o z x) :
    relChainClass {x}ᶜ n z ≠ -relChainClass {x}ᶜ n z := by
  obtain ⟨μ, hμ⟩ := exists_orientation_eq_relChainClass hn h0 o
  subst hn
  have hM := SharedLemmasB.UnderlyingManifold.isOpen_manifoldInterior (X := M) I
  have hx : x ∈ TopManifold.manifoldInterior (finrank ℝ E) M :=
    SharedLemmasB.UnderlyingManifold.mem_manifoldInterior I x
  obtain ⟨z', hz', e⟩ := hμ ⟨x, hx⟩
  rw [relChainClass_eq_of_isLocalCycleAt rfl BoundarylessManifold.isInteriorPoint h hz', e]
  exact (neg_ne_self_of_span_eq_top (I := I) BoundarylessManifold.isInteriorPoint
    ((TopManifold.span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ Subtype.val
      hM.isOpenEmbedding_subtypeVal ⟨x, hx⟩ _) _).2 (μ.toFun ⟨x, hx⟩).span_eq_top)).symm

variable (I) in
include I in
omit [IsManifold I 1 M] in
/-- Orientations in local homology with the same classes are equal. -/
theorem orientation_ext [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hn : finrank ℝ E = n) {μ ν : TopManifold.Orientation n M}
    (h : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom
        (μ.toFun x).val = (homologyAlong.map ℤ Subtype.val continuous_subtype_val
          Subtype.val_injective x n).hom (ν.toFun x).val) : μ = ν := by
  subst hn
  have h' : μ.toFun = ν.toFun := funext fun x => by
    have hM := SharedLemmasB.UnderlyingManifold.isOpen_manifoldInterior (X := M) I
    have h := (homologyAlong.bijective_map ℤ Subtype.val hM.isOpenEmbedding_subtypeVal x _).1 (h x)
    revert h
    cases μ.toFun x
    cases ν.toFun x
    rintro rfl
    rfl
  cases μ
  cases ν
  cases h'
  rfl

end Published3
