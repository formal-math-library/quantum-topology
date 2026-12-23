/-
Singular chains become small under repeated barycentric subdivision.
-/
import Canon.Lemmas.Links2.Subdivision.Singular

/-!
# Small singular chains

The chains of small simplices are preserved by the boundary, by barycentric subdivision and by the
operator `T`.  If the interiors of the family cover the space, every singular chain becomes small
after finitely many subdivisions.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite Simplicial Finsupp

namespace Published2

namespace LinearChain

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {n m : ℕ}

/-- In the standard simplex, barycentres are those of the lemmas on tuples. -/
theorem barycentre_eq_bary (w : Fin (m + 1) → stdSimplex ℝ (Fin (n + 1))) :
    barycentre (convex_stdSimplex ℝ (Fin (n + 1))) w = SingularSubdivision.bary m w := by
  refine Subtype.ext (funext fun l => ?_)
  refine Eq.trans ?_ (SingularSubdivision.bary_apply w l).symm
  change (∑ i, ((m : ℝ) + 1)⁻¹ • (w i : Fin (n + 1) → ℝ)) l = _
  rw [Finset.sum_apply]
  rfl

end LinearChain

namespace SingularChain

open LinearChain

variable (R : Type v) [CommRing R] {X : Type w} [TopologicalSpace X] {ι : Type*} {U : ι → Set X}
  {n m : ℕ}

/-- A singular simplex in a member of the family is a small chain. -/
theorem single_mem_smallChains (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (a : R) {i : ι}
    (h : Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) ⊆ U i) :
    (single s a : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) ∈ smallChains R U n :=
  Finsupp.single_mem_supported R a ⟨U i, ⟨i, rfl⟩, h⟩

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E}

/-- The singular chain of a linear chain is small if the map is small on each of its simplices. -/
theorem pushforward_mem_smallChains (hY : Convex ℝ Y) (f : C(Y, X)) (c : LinearChain Y n)
    (h : ∀ w ∈ c.support, ∃ i, Set.range (f.comp (simplex hY w)) ⊆ U i) :
    pushforward R hY f n c ∈ smallChains R U n := by
  rw [← c.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  have h1 : (single w (c w) : LinearChain Y n) = c w • single w 1 := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, pushforward_single]
  obtain ⟨i, hi⟩ := h w hw
  refine zsmul_mem (single_mem_smallChains R _ _ (i := i) ?_) _
  rwa [Equiv.apply_symm_apply]

/-- A linear map preserves smallness if it carries each small simplex to a small chain. -/
theorem map_mem_smallChains
    (f : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n →ₗ[R]
      ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X m)
    (h : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), (∃ i, Set.range σ ⊆ U i) →
      f (pushforward R (convex_stdSimplex ℝ _) σ n (identity n)) ∈ smallChains R U m)
    {c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n} (hc : c ∈ smallChains R U n) :
    f c ∈ smallChains R U m := by
  rw [smallChains, Finsupp.supported_eq_span_single] at hc
  refine Submodule.span_induction (p := fun c _ => f c ∈ smallChains R U m) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨s, hs, rfl⟩
    have h1 := h _ (Set.exists_range_iff.1 hs)
    rwa [pushforward_identity] at h1
  · rw [map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- A singular simplex in a member of the family carries every linear chain to a small chain. -/
theorem pushforward_mem_smallChains_of_range (hY : Convex ℝ Y) {f : C(Y, X)}
    (hf : ∃ i, Set.range f ⊆ U i) (c : LinearChain Y n) :
    pushforward R hY f n c ∈ smallChains R U n :=
  pushforward_mem_smallChains R hY f c fun w _ =>
    hf.imp fun _ hi => (Set.range_comp_subset_range (simplex hY w) f).trans hi

/-- The boundary of a small chain is small. -/
theorem d_mem_smallChains {c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X (n + 1)}
    (hc : c ∈ smallChains R U (n + 1)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom c ∈
      smallChains R U n := by
  refine map_mem_smallChains R _ (fun σ hσ => ?_) hc
  rw [d_pushforward]
  exact pushforward_mem_smallChains_of_range R _ hσ _

/-- The subdivision of a small chain is small. -/
theorem subdivision_mem_smallChains
    {c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n} (hc : c ∈ smallChains R U n) :
    subdivision R X n c ∈ smallChains R U n := by
  refine map_mem_smallChains R _ (fun σ hσ => ?_) hc
  rw [subdivision_pushforward]
  exact pushforward_mem_smallChains_of_range R _ hσ _

/-- The operator `T` carries small chains to small chains. -/
theorem subdivisionHomotopy_mem_smallChains
    {c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n} (hc : c ∈ smallChains R U n) :
    subdivisionHomotopy R X n c ∈ smallChains R U (n + 1) := by
  refine map_mem_smallChains R _ (fun σ hσ => ?_) hc
  rw [subdivisionHomotopy_pushforward]
  exact pushforward_mem_smallChains_of_range R _ hσ _

/-- Repeated subdivision of the singular chain of a linear chain. -/
theorem subdivision_iterate_pushforward (hY : Convex ℝ Y) (f : C(Y, X)) (c : LinearChain Y n)
    (k : ℕ) :
    (subdivision R X n)^[k] (pushforward R hY f n c) =
      pushforward R hY f n ((LinearChain.subdivision hY n)^[k] c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, subdivision_pushforward, ih, Function.iterate_succ_apply]

/-- If the interiors of the family cover the space, a singular simplex becomes small under repeated
subdivision. -/
theorem exists_subdivision_iterate_identity_mem (hU : ⋃ i, interior (U i) = Set.univ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ k, ∀ j ≥ k, (subdivision R X n)^[j] (pushforward R (convex_stdSimplex ℝ _) σ n (identity n)) ∈
      smallChains R U n := by
  have hU' : ⋃ V ∈ Set.range U, interior V = Set.univ := by rwa [Set.biUnion_range]
  refine ⟨SingularSubdivision.depth (Set.range U) σ, fun j hj => ?_⟩
  rw [subdivision_iterate_pushforward, LinearChain.subdivision_eq_sd]
  refine pushforward_mem_smallChains R _ σ _ fun w hw => ?_
  have h1 : (fun (k : ℕ) (v : Fin (k + 1) → stdSimplex ℝ (Fin (n + 1))) =>
      barycentre (convex_stdSimplex ℝ (Fin (n + 1))) v) = SingularSubdivision.bary :=
    funext fun k => funext fun v => barycentre_eq_bary v
  rw [h1] at hw
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := SingularSubdivision.fine_of_depth_le hU' σ hj n w
    (SingularSubdivision.chainMeshLE_sd_iterate_vertices n j w hw)
  exact ⟨i, by rwa [simplex_eq_affine]⟩

/-- The singular simplices span the singular chains. -/
theorem span_pushforward_identity :
    Submodule.span R (Set.range fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
      (pushforward R (convex_stdSimplex ℝ _) σ n (identity n))) = ⊤ := by
  have h := hom_ext R (X := X) (n := n) (f := Submodule.mkQ (Submodule.span R (Set.range
    fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
      pushforward R (convex_stdSimplex ℝ _) σ n (identity n))))
    (g := 0) fun σ => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨σ, rfl⟩)
  rw [← Submodule.ker_mkQ (Submodule.span R _), h, LinearMap.ker_zero]

/-- If the interiors of the family cover the space, every singular chain becomes small under
repeated subdivision. -/
theorem exists_subdivision_iterate_mem_smallChains (hU : ⋃ i, interior (U i) = Set.univ)
    (c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :
    ∃ k, ∀ j ≥ k, (subdivision R X n)^[j] c ∈ smallChains R U n := by
  have hc := (span_pushforward_identity R (X := X) (n := n)).ge (Submodule.mem_top (x := c))
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    exact exists_subdivision_iterate_identity_mem R hU σ
  | zero => exact ⟨0, fun j _ => by rw [iterate_map_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨max k l, fun j hj => ?_⟩
    rw [iterate_map_add]
    exact add_mem (hk j (le_of_max_le_left hj)) (hl j (le_of_max_le_right hj))
  | smul a x _ hx =>
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, fun j hj => ?_⟩
    have h := Submodule.smul_mem _ a (hk j hj)
    rwa [← Module.End.pow_apply, ← map_smul, Module.End.pow_apply] at h

end SingularChain

end Published2
