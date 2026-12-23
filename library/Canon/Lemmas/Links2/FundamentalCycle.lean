/-
Fundamental cycles and orientations of a topological manifold.
-/
import Canon.Bordism.IntersectionFormModTorsion
import Canon.Lemmas.Links2.FundamentalChain
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# Fundamental cycles and orientations

An integral singular cycle of a space generates the local homology at every point exactly when its
classes at the points are those of an orientation.  A discrete space has an orientation with
positive sign at each point.

## Main results

* `Published2.FundamentalChain.isFundamentalCycle_iff`: this equivalence.
* `Published2.FundamentalChain.exists_positive`: the orientation of a discrete space.
-/

open AlgebraicTopology Set

universe u

namespace Published2.FundamentalChain

variable {n : ℕ} {M : Type} [TopologicalSpace M] {z : singularChain M n}

/-- The classes of a fundamental cycle at the points are generators. -/
theorem span_relChainClass_eq_top (hz : TopManifold.IsFundamentalCycle z) (x : M) :
    Submodule.span ℤ {relChainClass ({x}ᶜ : Set M) n z} = ⊤ := by
  have hb : singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) := by
    rw [hz.1]
    exact Submodule.zero_mem _
  rw [eq_top_iff]
  rintro κ -
  obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq ({x}ᶜ : Set M) n κ
  obtain ⟨m, w, u, hu, hw⟩ := hz.2 x c hc
  refine Submodule.mem_span_singleton.2 ⟨m, ?_⟩
  rw [← relChainClass_eq_of_homologousRel (S := {x}ᶜ) (z := m • z) (z' := c)
    (by rw [map_smul]; exact Submodule.smul_mem _ _ hb) ⟨w, u, hu, hw⟩]
  exact (int_smul_eq_zsmul _ m _).trans (relChainClass_zsmul hb m).symm

/-- An integral singular cycle is a **fundamental cycle** exactly when its classes at the points are
those of an orientation. -/
theorem isFundamentalCycle_iff :
    TopManifold.IsFundamentalCycle z ↔ singularChainBoundary M n z = 0 ∧
      ∃ μ : TopManifold.ROrientation ℤ n M, ∀ x, relChainClass {x}ᶜ n z = (μ.toFun x).val := by
  refine ⟨fun hz => ⟨hz.1, ?_⟩, fun ⟨hb, μ, hμ⟩ => ⟨hb, fun x c hc => ?_⟩⟩
  · obtain ⟨μ, hμ⟩ := TopManifold.ROrientation.exists_of_isLocallyConsistent (R := ℤ) (n := n) _
      (span_relChainClass_eq_top hz) fun x => ⟨univ, isOpen_univ, mem_univ x,
        relChainClass univᶜ n z, fun y _ => restrict_relChainClass _ (by
          rw [hz.1]
          exact Submodule.zero_mem _)⟩
    exact ⟨μ, fun x => (hμ x).symm⟩
  · have hb' : singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) := by
      rw [hb]
      exact Submodule.zero_mem _
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1
      ((μ.toFun x).span_eq_top ▸ Submodule.mem_top (x := relChainClass ({x}ᶜ : Set M) n c))
    rw [← hμ x] at hm
    obtain ⟨w, u, hu, hw⟩ := homologousRel_of_relChainClass_eq (z := m • z) (z' := c)
      (by rw [map_smul]; exact Submodule.smul_mem _ _ hb') hc
      ((relChainClass_zsmul hb' m).trans ((int_smul_eq_zsmul _ m _).symm.trans hm))
    exact ⟨m, w, u, hu, hw⟩

/-- The map of the constant singular simplex at `x` is constant. -/
private theorem toMap_const {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap (SingularSimplex.const x n) s = x := by
  first
  | rfl
  | (rw [SingularSimplex.const, SingularSimplex.toMap_ofMap]
     rfl)

section Discrete

variable {D : Type u} [TopologicalSpace D] [DiscreteTopology D]

/-- The class of the point `p` generates the homology relative to the other points. -/
theorem span_relChainClass_const (p : D) :
    Submodule.span ℤ {relChainClass ({p}ᶜ : Set D) 0 (Finsupp.single (SingularSimplex.const p 0) 1)} =
      ⊤ := by
  classical
  rw [eq_top_iff]
  rintro κ -
  obtain ⟨c, -, rfl⟩ := exists_relChainClass_eq ({p}ᶜ : Set D) 0 κ
  refine Submodule.mem_span_singleton.2 ⟨c (SingularSimplex.const p 0), ?_⟩
  have hu : c.erase (SingularSimplex.const p 0) ∈ singularChainsIn D {p}ᶜ 0 := by
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    obtain ⟨q, rfl⟩ : ∃ q, σ = SingularSimplex.const q 0 := by
      refine ⟨SingularSimplex.toMap σ t, ?_⟩
      have hm : SingularSimplex.toMap σ =
          SingularSimplex.toMap (SingularSimplex.const (SingularSimplex.toMap σ t) 0) := by
        ext s
        have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
        obtain rfl : s = t := by
          first
          | exact Subsingleton.elim _ _
          | exact Subtype.ext (funext fun i => (Fintype.sum_subsingleton s.1 i).symm.trans
              (s.2.2.trans (t.2.2.symm.trans (Fintype.sum_subsingleton t.1 i))))
        exact (toMap_const _ _ _).symm
      first
      | exact SingularSimplex.toMap_injective hm
      | exact SingularSimplex.ext hm
      | exact (TopCat.toSSetObjEquiv _ _).injective hm
    rw [toMap_const]
    rintro rfl
    simp at hσ
  have h := relChainClass_add (S := ({p}ᶜ : Set D)) (n := 0)
    (z := c (SingularSimplex.const p 0) • Finsupp.single (SingularSimplex.const p 0) 1)
    (z' := c.erase (SingularSimplex.const p 0)) (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_add_erase,
    relChainClass_eq_zero_of_mem hu, add_zero] at h
  rw [h]
  exact (int_smul_eq_zsmul _ _ _).trans ((relChainClass_zsmul (Submodule.zero_mem _) _).symm.trans
    (by rw [Finsupp.smul_single, smul_eq_mul, mul_one]))

variable (D) in
/-- A discrete space has an orientation with positive sign at each point. -/
theorem exists_positive : ∃ μ : TopManifold.ROrientation ℤ 0 D, ∀ p : D,
    relChainClass {p}ᶜ 0 (Finsupp.single (SingularSimplex.const p 0) 1) = (μ.toFun p).val := by
  obtain ⟨μ, hμ⟩ := TopManifold.ROrientation.exists_of_isLocallyConsistent (R := ℤ) (n := 0)
    (fun p : D => relChainClass ({p}ᶜ : Set D) 0 (Finsupp.single (SingularSimplex.const p 0) 1))
    span_relChainClass_const fun p => ⟨{p}, isOpen_discrete _, rfl,
      relChainClass ({p}ᶜ : Set D) 0 (Finsupp.single (SingularSimplex.const p 0) 1), fun q hq => by
        obtain rfl : q = p := hq
        exact restrict_relChainClass _ (Submodule.zero_mem _)⟩
  exact ⟨μ, fun p => (hμ p).symm⟩

end Discrete

end Published2.FundamentalChain
