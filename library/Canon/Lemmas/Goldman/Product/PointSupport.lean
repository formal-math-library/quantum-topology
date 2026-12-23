/-
Localisation of a two-cocycle of a surface at finitely many points.
-/
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.Manifold.LocalCycle
import Canon.Lemmas.SingularCohomology.SmallCocycle
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Localisation at finitely many points

A two-cocycle of an oriented surface that vanishes on the triangles avoiding `C` and on those
avoiding `D`, where `C` and `D` are closed and meet in finitely many points, has on a chain that
represents the orientation at the points of `C` and has its boundary off `C` the sum of its values
on small local cycles around these points, the edges of the local cycles avoiding `C` or `D`.

* `Goldman.linearCombination_eq_sum_of_isVanishingOn`: cocycles that vanish off a finite set.
* `Goldman.linearCombination_eq_sum_local`: the localisation.
-/

open Set CategoryTheory Simplicial AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {k : Type} [CommRing k]

/-- **A cocycle supported at finitely many points.**  On a chain that represents the orientation
at the points it takes the sum of its values on local cycles there, carried by small
neighbourhoods. -/
theorem linearCombination_eq_sum_of_isVanishingOn {o : Manifold.Orientation (𝓡 2) S}
    {z : singularChain S 2} (F : Finset S) (hz : ∀ f ∈ F, Manifold.IsLocalCycleAt o z f)
    (hzF : singularChainBoundary S 2 z ∈ singularChainsIn S (↑F : Set S)ᶜ 1)
    {φ : singularCochain S k 2} (hdφ : singularCoboundary k S k 2 φ = 0)
    (hφ : IsVanishingOn φ (↑F : Set S)ᶜ) (v : S → k)
    (hloc : ∀ f ∈ F, ∀ W ∈ 𝓝 f, ∃ Q : singularChain S 2, Manifold.IsLocalCycleAt o Q f ∧
      Q ∈ singularChainsIn S W 2 ∧ Finsupp.linearCombination ℤ φ Q = v f) :
    Finsupp.linearCombination ℤ φ z = ∑ f ∈ F, v f := by
  classical
  obtain ⟨O, hO, hdisj⟩ := F.finite_toSet.t2_separation
  let 𝒰 : Set (Set S) := insert (↑F : Set S)ᶜ (O '' ↑F)
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = univ := by
    refine eq_univ_of_forall fun y => mem_iUnion₂.2 ?_
    by_cases hy : y ∈ F
    · exact ⟨O y, mem_insert_of_mem _ ⟨y, hy, rfl⟩, by rw [(hO y).2.interior_eq]; exact (hO y).1⟩
    · exact ⟨_, mem_insert _ _,
        by rw [F.finite_toSet.isClosed.isOpen_compl.interior_eq]; exact hy⟩
  let piece : S → singularCochain S k 2 := fun f σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ O f then φ σ else 0
  -- a piece on a small simplex
  have hpiece : ∀ f ∈ F, ∀ g ∈ F, g ≠ f → ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ O g) →
      piece f σ = 0 := fun f hf g hg hne σ hσ => if_neg fun h =>
    Set.disjoint_left.1 (hdisj hg hf hne) (hσ (stdSimplex.vertex 0)) (h (stdSimplex.vertex 0))
  have hoff : ∀ f (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌),
      (∀ t, SingularSimplex.toMap σ t ∈ (↑F : Set S)ᶜ) → piece f σ = 0 := fun f σ hσ => by
    simp only [piece, hφ σ hσ, ite_self]
  have hface : ∀ (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋3⦌) (V : Set S) (i : Fin 4),
      (∀ t, SingularSimplex.toMap σ t ∈ V) →
        ∀ t, SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of S)).δ i σ) t ∈ V :=
    fun σ V i h t => by
      obtain ⟨t', ht'⟩ := toMap_δ_mem_range σ i t
      rw [← ht']
      exact h t'
  have hcoc : ∀ f ∈ F, IsVanishingOnSmall 𝒰 (singularCoboundary k S k 2 (piece f)) := by
    rintro f hf σ ⟨V, hV, hσ⟩
    have hσ' : ∀ t, SingularSimplex.toMap σ t ∈ V := fun t => hσ ⟨t, rfl⟩
    show ∑ i : Fin 4, ((-1) ^ (i : ℕ) : ℤ) •
      piece f ((TopCat.toSSet.obj (TopCat.of S)).δ i σ) = 0
    rcases hV with rfl | ⟨g, hg, rfl⟩
    · exact Finset.sum_eq_zero fun i _ => by rw [hoff f _ (hface σ _ i hσ'), smul_zero]
    · by_cases hgf : g = f
      · subst hgf
        have h : ∀ i, piece g ((TopCat.toSSet.obj (TopCat.of S)).δ i σ) =
            φ ((TopCat.toSSet.obj (TopCat.of S)).δ i σ) := fun i => if_pos (hface σ _ i hσ')
        simp only [h]
        exact congrFun hdφ σ
      · exact Finset.sum_eq_zero fun i _ => by
          rw [hpiece f hf g hg hgf _ (hface σ _ i hσ'), smul_zero]
  have hext : ∀ f ∈ F, ∃ φ' : singularCochain S k 2, singularCoboundary k S k 2 φ' = 0 ∧
      (∀ σ, (∃ V ∈ 𝒰, ∀ t, SingularSimplex.toMap σ t ∈ V) → φ' σ = piece f σ) ∧
      IsVanishingOn φ' ({f}ᶜ : Set S) := fun f hf => by
    obtain ⟨φ', h1, h2, h3⟩ := exists_cocycle_eq_on_small h𝒰 (hcoc f hf)
    refine ⟨φ', h1, h2, h3 _ ?_⟩
    rintro σ hσ ⟨V, hV, hσV⟩
    rcases hV with rfl | ⟨g, hg, rfl⟩
    · exact hoff f σ hσV
    · by_cases hgf : g = f
      · subst hgf
        refine hoff g σ fun t ht => ?_
        by_cases he : SingularSimplex.toMap σ t = g
        · exact hσ t he
        · exact Set.disjoint_left.1 (hdisj hg ht (Ne.symm he)) (hσV t) (hO _).1
      · exact hpiece f hf g hg hgf σ hσV
  choose! φ' hdφ' heq hvan using hext
  -- subdivide the chain
  obtain ⟨z', -, hz', r, hr, w, hw⟩ := exists_small_boundary_eq_sub_sub h𝒰 hzF
  have hsub : ∀ ψ : singularCochain S k 2, singularCoboundary k S k 2 ψ = 0 →
      IsVanishingOn ψ (↑F : Set S)ᶜ →
        Finsupp.linearCombination ℤ ψ z = Finsupp.linearCombination ℤ ψ z' := fun ψ hψ hF =>
    (HomologousRel.linearCombination_eq hF hψ ⟨w, r, hr, hw⟩).symm
  have hsum : Finsupp.linearCombination ℤ φ z' =
      ∑ f ∈ F, Finsupp.linearCombination ℤ (φ' f) z' := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [← Finset.smul_sum]
    congr 1
    have hs := hz' σ hσ
    rw [Finset.sum_congr rfl fun f hf => heq f hf σ hs]
    obtain ⟨V, hV, hσV⟩ := hs
    rcases hV with rfl | ⟨g, hg, rfl⟩
    · rw [hφ σ hσV, Finset.sum_eq_zero fun f _ => hoff f σ hσV]
    · rw [Finset.sum_eq_single g (fun f hf hne => hpiece f hf g hg hne.symm σ hσV)
        fun h => absurd hg h]
      exact (if_pos hσV).symm
  rw [hsub φ hdφ hφ, hsum]
  refine Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨Q, hQ, hQW, hQv⟩ := hloc f hf (O f) ((hO f).2.mem_nhds (hO f).1)
  rw [← hsub _ (hdφ' f hf) ((hvan f hf).mono (compl_subset_compl.2
      (singleton_subset_iff.2 (Finset.mem_coe.2 hf)))), ← hQv,
    HomologousRel.linearCombination_eq (hvan f hf) (hdφ' f hf)
      (Manifold.IsLocalCycleAt.homologousRel finrank_euclideanSpace_fin
        BoundarylessManifold.isInteriorPoint (hz f hf) hQ)]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσO := (mem_singularChainsIn_iff Q).1 hQW σ hσ
  rw [heq f hf σ ⟨O f, mem_insert_of_mem _ ⟨f, hf, rfl⟩, hσO⟩]
  congr 1
  exact if_pos hσO

/-- **Localisation.**  A two-cocycle that vanishes on the triangles avoiding `C` and on those
avoiding `D` has on a chain that represents the orientation along `C` the sum of its values on
small local cycles at the points of `C ∩ D` whose edges avoid `C` or `D`. -/
theorem linearCombination_eq_sum_local {o : Manifold.Orientation (𝓡 2) S}
    {z : singularChain S 2} {C D : Set S} (hz : ∀ y ∈ C, Manifold.IsLocalCycleAt o z y)
    (hzC : singularChainBoundary S 2 z ∈ singularChainsIn S Cᶜ 1) {Φ : singularCochain S k 2}
    (hdΦ : singularCoboundary k S k 2 Φ = 0) (hC : IsClosed C) (hD : IsClosed D)
    (hΦC : IsVanishingOn Φ Cᶜ) (hΦD : IsVanishingOn Φ Dᶜ) (F : Finset S)
    (hFC : ↑F ⊆ C) (hF : C ∩ D ⊆ ↑F) (v : S → k)
    (hloc : ∀ f ∈ F, ∀ W ∈ 𝓝 f, ∃ Q : singularChain S 2, Manifold.IsLocalCycleAt o Q f ∧
      Q ∈ singularChainsIn S W 2 ∧
      (∀ e ∈ (singularChainBoundary S 2 Q).support,
        (∀ t, SingularSimplex.toMap e t ∈ Cᶜ) ∨ ∀ t, SingularSimplex.toMap e t ∈ Dᶜ) ∧
      Finsupp.linearCombination ℤ Φ Q = v f) :
    Finsupp.linearCombination ℤ Φ z = ∑ f ∈ F, v f := by
  obtain ⟨ζ, hζC, hζD, hφ⟩ := exists_isVanishingOn_sub_coboundary_union (R := k) hC.isOpen_compl
    hD.isOpen_compl Φ hΦC hΦD (by rw [hdΦ]; exact isVanishingOn_zero _ _)
  have hval : ∀ c : singularChain S 2, Finsupp.linearCombination ℤ ζ (singularChainBoundary S 2 c)
      = 0 → Finsupp.linearCombination ℤ (Φ - singularCoboundary k S k 1 ζ) c =
        Finsupp.linearCombination ℤ Φ c := fun c hc => by
    have h : Finsupp.linearCombination ℤ (Φ - singularCoboundary k S k 1 ζ) c =
        Finsupp.linearCombination ℤ Φ c -
          Finsupp.linearCombination ℤ (singularCoboundary k S k 1 ζ) c := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, mul_sub]
    rw [h, linearCombination_singularCoboundary_eq, hc, sub_zero]
  rw [← hval z (hζC.linearCombination_eq_zero hzC)]
  refine linearCombination_eq_sum_of_isVanishingOn F (fun f hf => hz f (hFC hf))
    (singularChainsIn_mono (compl_subset_compl.2 hFC) 1 hzC)
    (by rw [map_sub, hdΦ, singularCoboundary_singularCoboundary, sub_zero])
    (hφ.mono fun y hy => ?_) v fun f hf W hW => ?_
  · by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not] at h
    exact hy (hF h)
  · obtain ⟨Q, hQ, hQW, hQe, hQv⟩ := hloc f hf W hW
    refine ⟨Q, hQ, hQW, (hval Q ?_).trans hQv⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun e he => ?_
    rcases hQe e he with h | h
    · rw [hζC e h, smul_zero]
    · rw [hζD e h, smul_zero]

end Goldman

end
