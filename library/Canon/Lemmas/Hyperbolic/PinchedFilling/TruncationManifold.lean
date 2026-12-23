/-
The truncation of a cusped hyperbolic 3-manifold at a system of horoballs is a 3-manifold with
boundary, and solid tori can be attached to it along its slope geodesics.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.CoreManifold
import Canon.Lemmas.Hyperbolic.PinchedFilling.HoroballFilling
import Canon.Lemmas.Hyperbolic.SlopeGeodesic
import Canon.Lemmas.Manifold3.DehnFillingBoundary

/-!
# The truncation at a system of horoballs

Let `B` be a basis of the cusps of a complete hyperbolic structure `S` on `X` and let the `g i`
be coordinates of a system of horoball neighbourhoods of the cusps.

* `CuspBasis.IsHoroballSystem.isTopologicalManifold_truncation`: the truncation of `X` at any
  set `J` of cusps is a topological 3-manifold with boundary.
* `CuspBasis.IsHoroballSystem.preimage_horosphere_subset_boundary`: the horospherical tori of
  the cusps in `J` lie in its boundary.
* `CuspBasis.IsHoroballSystem.exists_isSlopeGeodesic`: every class `m ^ p * l ^ q` with
  `(p, q) ≠ 0` of a cusp in `J` has closed geodesics on the horospherical torus, and these are
  curves in the truncation.
* `CuspBasis.IsHoroballSystem.exists_isDehnFillingGluing`,
  `CuspBasis.IsHoroballSystem.exists_isDehnFilling`: for coprime slopes, solid tori can be
  attached to the truncation along closed geodesics of these slopes, so that some space is a Dehn
  filling of the truncation along them.
-/

open Metric Set Topology

noncomputable section

universe u

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {B : S.CuspBasis k} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}

namespace CuspBasis.IsHoroballSystem

/-- Cusp charts of all the cusps of a horoball system: pairwise disjoint, each parametrising the
projection of its closed horoball level by level. -/
theorem exists_charts_forall (hg : B.IsHoroballSystem g) :
    ∃ chart : Fin k → S.CuspChart,
      Pairwise (Function.onFun Disjoint fun i => range (chart i).E) ∧
      ∀ (i : Fin k) (I : Set ℝ), (chart i).E '' {q | (q.2.2 : ℝ) ∈ I} =
        S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I}) := by
  have hab := hg.1
  choose a b hli hm hl using hab
  obtain ⟨C, hdisj, hlevel, -⟩ := hg.exists_cuspChart_family hli hm hl ∅ (fun _ => (1, 0))
    (fun i hi => absurd hi (notMem_empty i)) (fun i _ => absurd i.2 (notMem_empty _))
    (fun i => absurd i.2 (notMem_empty _))
  exact ⟨C, hdisj, hlevel⟩

/-- The truncation of a complete hyperbolic 3-manifold at a set of cusps of a system of horoball
neighbourhoods is a topological 3-manifold with boundary. -/
theorem isTopologicalManifold_truncation (hg : B.IsHoroballSystem g) (J : Set (Fin k)) :
    TopManifold.IsTopologicalManifold 3 (S.truncationAt hg J) := by
  obtain ⟨chart, h, hE⟩ := hg.exists_charts_forall
  rw [S.truncation_eq_core h hE J]
  exact (FillingData.ofCharts chart h J).isTopologicalManifold_core

/-- The horospherical tori of the cusps at which the manifold is truncated lie in the boundary
of the truncation. -/
theorem preimage_horosphere_subset_boundary (hg : B.IsHoroballSystem g) {J : Set (Fin k)}
    {i : Fin k} (hi : i ∈ J) :
    (Subtype.val ⁻¹' (S.proj '' horosphere (g i)) : Set (S.truncationAt hg J)) ⊆
      TopManifold.boundary 3 (S.truncationAt hg J) := by
  obtain ⟨chart, h, hE⟩ := hg.exists_charts_forall
  have key := (FillingData.ofCharts chart h J).preimage_image_subset_boundary_core ⟨i, hi⟩
  rw [S.proj_image_horosphere hE i, S.truncation_eq_core h hE J]
  exact key

/-- Closed geodesics of the horospherical tori exist in every nontrivial class: for each cusp
`i` in `J` and each pair `d i ≠ 0` there is a closed geodesic of the class
`m ^ (d i).1 * l ^ (d i).2` on the `i`-th horospherical torus, and it is a curve in the
truncation. -/
theorem exists_isSlopeGeodesic (hg : B.IsHoroballSystem g) (J : Set (Fin k))
    (d : Fin k → ℤ × ℤ) (hd : ∀ i ∈ J, d i ≠ 0) :
    ∃ c : J → Circle → S.truncationAt hg J, ∀ i : J, S.IsSlopeGeodesic (g i)
      (B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2) fun u => (c i u : X) := by
  have hstab : ∀ i, ∀ γ ∈ S.Γ, (γ '' closedHoroball (g i) ∩ closedHoroball (g i)).Nonempty →
      γ ∈ Subgroup.closure {(B.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (B.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} :=
    fun i γ hγ hne => (hg.2.1 i i γ hγ hne).2
  have hex : ∀ i : J, ∃ c : Circle → X, S.IsSlopeGeodesic (g i)
      (B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2) c ∧ ∀ u, c u ∈ S.truncationAt hg J := by
    intro i
    obtain ⟨a, b, hli, hm, hl⟩ := hg.1 i
    have hγ : ∀ P, ((B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2 : S.Γ) :
        UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • P) =
        g i • UpperHalfSpace.shift ((d i).1 * a + (d i).2 * b) P := fun P => by
      have h := zpow_mul_zpow_apply_smul hm hl (d i).1 (d i).2 P
      simpa using h
    have hw : ((d i).1 : ℂ) * a + (d i).2 * b ≠ 0 := by
      intro h0
      have h1 : (((d i).1 : ℝ)) • a + (((d i).2 : ℝ)) • b = 0 := by
        rw [Complex.real_smul, Complex.real_smul]
        push_cast
        exact h0
      obtain ⟨hp, hq⟩ := LinearIndependent.pair_iff.1 hli _ _ h1
      exact hd i i.2 (Prod.ext (by exact_mod_cast hp) (by exact_mod_cast hq))
    obtain ⟨c, hc, -⟩ := SlopeGeodesic.existsUnique
      (B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2 : S.Γ).2 hγ 0
    refine ⟨c, ⟨0, _, hw, hγ, hc⟩, fun u => Or.inl fun hu => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hu
    revert hj
    by_cases hij : (i : Fin k) = j
    · subst hij
      exact SlopeGeodesic.apply_notMem hm hl (hstab i) hc u
    · exact SlopeGeodesic.apply_notMem_of_disjoint
        (fun γ hγΓ hne => hij (hg.2.1 i j γ hγΓ hne).1) hc u
  choose c hc hmem using hex
  exact ⟨fun i u => ⟨c i u, hmem i u⟩, hc⟩

/-- Solid tori can be attached to the truncation along closed geodesics of coprime slopes: the
model of the filling is a space obtained from the truncation at the cusps in `J` by attaching a
solid torus along the horospherical torus of each of these cusps, its meridian glued onto the
given closed geodesic. -/
theorem exists_isDehnFillingGluing (hg : B.IsHoroballSystem g) (J : Set (Fin k))
    (d : Fin k → ℤ × ℤ) (hd : ∀ i ∈ J, IsCoprime (d i).1 (d i).2)
    (c : J → Circle → S.truncationAt hg J)
    (hc : ∀ i : J, S.IsSlopeGeodesic (g i)
      (B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2) fun u => (c i u : X)) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (j : S.truncationAt hg J → M)
      (G : J → closedBall (0 : ℂ) 1 × Circle → M),
      Manifold3.IsDehnFillingGluing j G
        (fun i : J => Subtype.val ⁻¹' (S.proj '' horosphere (g i))) c := by
  obtain ⟨a, b, hli, hex⟩ := hg.exists_charts
  obtain ⟨chart, h, hw, hE, hcu, hcpt⟩ := hex J d hd c hc
  obtain ⟨j, G, hG⟩ := (FillingData.ofCharts chart h J).exists_isDehnFillingGluing
    (S.truncation_eq_core h hE J) (fun i : J => Subtype.val ⁻¹' (S.proj '' horosphere (g i)))
    (fun i => by rw [S.proj_image_horosphere hE i]; rfl) c hcu
  exact ⟨_, inferInstance, j, G, hG⟩

/-- Dehn fillings of the truncation along slope geodesics exist: for coprime slopes, some space
is obtained from the truncation at the cusps in `J` by Dehn filling along the horospherical tori
of these cusps with the given closed geodesics as slopes. -/
theorem exists_isDehnFilling (hg : B.IsHoroballSystem g) (J : Set (Fin k))
    (d : Fin k → ℤ × ℤ) (hd : ∀ i ∈ J, IsCoprime (d i).1 (d i).2)
    (c : J → Circle → S.truncationAt hg J)
    (hc : ∀ i : J, S.IsSlopeGeodesic (g i)
      (B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2) fun u => (c i u : X)) :
    ∃ (M : Type u) (_ : TopologicalSpace M),
      Manifold3.IsDehnFilling (S.truncationAt hg J)
        (fun i : J => Subtype.val ⁻¹' (S.proj '' horosphere (g i))) c M := by
  obtain ⟨M, _, j, G, hG⟩ := hg.exists_isDehnFillingGluing J d hd c hc
  exact ⟨M, inferInstance, hG.isDehnFilling_of_subset_boundary
    (hg.isTopologicalManifold_truncation J) fun i => hg.preimage_horosphere_subset_boundary i.2⟩

/-- For every set `J` of cusps and coprime pairs `d i`, there are closed geodesics of the slopes
`d i` on the horospherical tori of the cusps in `J` and a space obtained from the truncation by
Dehn filling along them. -/
theorem exists_isSlopeGeodesic_and_isDehnFilling (hg : B.IsHoroballSystem g) (J : Set (Fin k))
    (d : Fin k → ℤ × ℤ) (hd : ∀ i ∈ J, IsCoprime (d i).1 (d i).2) :
    ∃ (c : J → Circle → S.truncationAt hg J) (M : Type u) (_ : TopologicalSpace M),
      (∀ i : J, S.IsSlopeGeodesic (g i)
        (B.meridian i ^ (d i).1 * B.longitude i ^ (d i).2) fun u => (c i u : X)) ∧
      Manifold3.IsDehnFilling (S.truncationAt hg J)
        (fun i : J => Subtype.val ⁻¹' (S.proj '' horosphere (g i))) c M := by
  have hd0 : ∀ i ∈ J, d i ≠ 0 := fun i hi h0 => by
    have h := hd i hi
    rw [h0] at h
    exact not_isCoprime_zero_zero h
  obtain ⟨c, hc⟩ := hg.exists_isSlopeGeodesic J d hd0
  obtain ⟨M, hM, hfill⟩ := hg.exists_isDehnFilling J d hd c hc
  exact ⟨c, M, hM, hc, hfill⟩

end CuspBasis.IsHoroballSystem

end CompleteStructure

end Hyperbolic
