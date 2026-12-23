/-
A first class dual to an annulus between two boundary components.
-/
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.BoundaryForm

/-!
# The class dual to an annulus

Let a loop on a boundary torus of an oriented three-manifold be homologous to a loop on another part
of the boundary.  Then the manifold has a first class that vanishes on this loop, not on the torus,
and on all boundary components other than the two: it is dual to an annulus between the loops.

## Main results

* `UniversalPairing.exists_class_of_loops`: the class.
-/

open Set Topology Module AlgebraicTopology AlgebraicTopology.End

namespace UniversalPairing

/-- A loop that meets a clopen set lies in it. -/
theorem forall_mem_of_isClopen {V : Type*} [TopologicalSpace V] {D : Set V} (hD : IsClopen D)
    {x : V} (δ : Path x x) : (∀ t, δ t ∈ D) ∨ ∀ t, δ t ∉ D := by
  by_cases h : ∃ t, δ t ∈ D
  · obtain ⟨t, ht⟩ := h
    exact .inl fun s => (isPreconnected_range δ.continuous).subset_isClopen hD ⟨_, ⟨t, rfl⟩, ht⟩
      ⟨s, rfl⟩
  · exact .inr fun t ht => h ⟨t, ht⟩

/-- **The part of a first class on a clopen set.** -/
theorem exists_restrict_isClopen {V : Type} [TopologicalSpace V] {D : Set V} (hD : IsClopen D) :
    ∃ e : singularCohomologyB ℚ V ℚ 1 →ₗ[ℚ] singularCohomologyB ℚ V ℚ 1,
      (∀ (φ : singularCochain V ℚ 1) (hφ : φ ∈ singularCocyclesB ℚ V ℚ 1), e (cocycleClass hφ) =
        cocycleClass (scaleCochain_mem_singularCocycles (isLocallyConstant_indicator hD) hφ)) ∧
      (∀ {x : V} (δ : Path x x), (∀ t, δ t ∈ D) → ∀ a,
        singularCohomologyB.evalLoop ℚ ℚ δ (e a) = singularCohomologyB.evalLoop ℚ ℚ δ a) ∧
      ∀ {x : V} (δ : Path x x), (∀ t, δ t ∉ D) → ∀ a,
        singularCohomologyB.evalLoop ℚ ℚ δ (e a) = 0 := by
  obtain ⟨e, he⟩ := exists_linearMap_scaleCochain (isLocallyConstant_indicator hD) 1
  refine ⟨e, he, fun {x} δ hδ a => ?_, fun {x} δ hδ a => ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq a
    rw [he]
    show scaleCochain _ φ _ = φ _
    rw [scaleCochain, SingularSimplex.toMap_ofPath, indicator_of_mem (hδ _), one_mul]
  · obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq a
    rw [he]
    show scaleCochain _ φ _ = 0
    rw [scaleCochain, SingularSimplex.toMap_ofPath, indicator_of_notMem (hδ _), zero_mul]

variable {V M : Type} [TopologicalSpace V] [TopologicalSpace M] {β : C(ℝ × V, M)}
  [T2Space M] {O : singularChain M (2 + 1) → M → Prop}

/-- **The class dual to an annulus.**  Let `c`, `d` be loops on a part `T` of the surface at
infinity which span its classes, `x₀` a class that vanishes on `c` and not on `d`, and let every
class of the manifold have the same value on `c` and on a loop of another part `S`.  Then a class of
the manifold vanishes on `c` and not on `d`, and on all loops off `S` and `T`. -/
theorem exists_class_of_loops (hβ : IsOpenEmbedding β) (hO : IsOrientation O)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ)
    [FiniteDimensional ℚ (restrictionClasses β 1)] {S T : Set V} (hS : IsClopen S)
    (hT : IsClopen T) (hST : Disjoint S T) {y y' : V} {c d : Path y y} {c' : Path y' y'}
    (hc : ∀ t, c t ∈ T) (hd : ∀ t, d t ∈ T) (hc' : ∀ t, c' t ∈ S)
    (hspan : ∀ a : singularCohomologyB ℚ V ℚ 1, singularCohomologyB.evalLoop ℚ ℚ c a = 0 →
      singularCohomologyB.evalLoop ℚ ℚ d a = 0 → ∀ (z : V) (δ : Path z z), (∀ t, δ t ∈ T) →
        singularCohomologyB.evalLoop ℚ ℚ δ a = 0)
    {x₀ : singularCohomologyB ℚ V ℚ 1} (hxc : singularCohomologyB.evalLoop ℚ ℚ c x₀ = 0)
    (hxd : singularCohomologyB.evalLoop ℚ ℚ d x₀ = 1)
    (heq : ∀ a ∈ restrictionClasses β 1, singularCohomologyB.evalLoop ℚ ℚ c a =
      singularCohomologyB.evalLoop ℚ ℚ c' a) :
    ∃ a ∈ restrictionClasses β 1, singularCohomologyB.evalLoop ℚ ℚ c a = 0 ∧
      singularCohomologyB.evalLoop ℚ ℚ d a = 1 ∧ ∀ (z : V) (δ : Path z z),
        (∀ t, δ t ∉ S ∪ T) → singularCohomologyB.evalLoop ℚ ℚ δ a = 0 := by
  obtain ⟨ζ, hζ, hext⟩ := exists_cycle_of_end hβ hO hclosed hcpt
  obtain ⟨B, hB, hskew, hself⟩ := exists_bilinForm_of_cycle hζ
  obtain ⟨eS, heS, hSin, hSout⟩ := exists_restrict_isClopen hS
  obtain ⟨eT, heT, hTin, hTout⟩ := exists_restrict_isClopen hT
  have hTS : ∀ {z : V} (δ : Path z z), (∀ t, δ t ∈ T) → ∀ t, δ t ∉ S := fun δ h t ht =>
    disjoint_left.1 hST ht (h t)
  set x := eT x₀
  have hx : eT x = x := by
    rw [← sub_eq_zero]
    refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℚ V ℚ _ fun z δ => ?_
    rw [map_sub, sub_eq_zero]
    rcases forall_mem_of_isClopen hT δ with h | h
    · rw [hTin δ h]
    · rw [hTout δ h, hTout δ h]
  have hxx : B x x = 0 := self_eq_neg.1 (hskew x x)
  obtain ⟨u, hu⟩ := exists_add_mem_of_forall hskew (L := restrictionClasses β 1) (e := eS) (x := x)
    (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := exists_cocycleClass_eq a
      refine hext hb fun ψ hψ => ?_
      rw [← hB ?_ hb]
      · exact ha _ ⟨cocycleClass hψ, rfl⟩
      · rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
          LinearMap.mem_ker.1 hψ, map_zero])
    (hself (isLocallyConstant_indicator hS) eS heS) fun a ha ha' => by
      have h1 : singularCohomologyB.evalLoop ℚ ℚ c a = 0 := by
        rw [heq a ha, ← hSin c' hc', ← heq _ ha', hSout c (hTS c hc)]
      have h2 : eT a = singularCohomologyB.evalLoop ℚ ℚ d a • x := by
        rw [← sub_eq_zero]
        refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℚ V ℚ _ fun z δ => ?_
        rcases forall_mem_of_isClopen hT δ with h | h
        · refine hspan _ ?_ ?_ z δ h
          · rw [map_sub, map_smul, hTin c hc, hTin c hc, h1, hxc, smul_zero, sub_zero]
          · rw [map_sub, map_smul, hTin d hd, hTin d hd, hxd, smul_eq_mul, mul_one, sub_self]
        · rw [map_sub, map_smul, hTout δ h, hTout δ h, smul_zero, sub_zero]
      rw [← hx, ← hself (isLocallyConstant_indicator hT) eT heT, h2, map_smul,
        LinearMap.smul_apply, hxx, smul_zero]
  refine ⟨_, hu, ?_, ?_, fun z δ h => ?_⟩
  · rw [map_add, hTin c hc, hxc, hSout c (hTS c hc), add_zero]
  · rw [map_add, hTin d hd, hxd, hSout d (hTS d hd), add_zero]
  · rw [map_add, hTout δ fun t ht => h t (.inr ht), hSout δ fun t ht => h t (.inl ht), add_zero]

end UniversalPairing
