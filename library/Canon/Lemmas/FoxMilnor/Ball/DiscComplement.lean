import Canon.Lemmas.FoxMilnor.Ball.FlatBox
import Canon.Lemmas.FoxMilnor.Ball.PuncturedBox
import Canon.Lemmas.SingularHomology.AnnulusComplement
import Canon.Lemmas.SingularHomology.BoundaryArcManifold
import Canon.Lemmas.TopManifold.SliceDiscBasic

/-!
# The complement of a slice disc in a homology ball is a homology circle

Let `X` be a Hausdorff `4`-manifold with boundary which is acyclic over `ℤ`, such as an integral
homology ball, and let `D` be a slice disc in `X`.  This file proves that the complement of `D` is
path-connected, that its first integral homology is infinite cyclic and its higher homology
vanishes, and that the first homology is carried by every tube of a flat chart of `D`: for a
chart `Φ` with values in `ℝ⁴` which carries `D` to the coordinate plane, and an open set `T`
containing the image of a point of `D`, the classes of `Φ⁻¹ (T ∖ plane)` generate `H_1(X ∖ D; ℤ)`.

The proof uses no duality.  The disc minus a small open disc about an interior point is a closed
annulus `A` which reaches the boundary of `X`, and `X ∖ A` is acyclic
(`SingularHomology.isAcyclic_compl_image_annulus`, from the arcs of
`SingularHomology.isAcyclic_compl_range_arc_of_mem_boundary`).  A flat chart gives an open box
`B`, a product of two discs, with `B ∩ D` the removed open disc
(`FoxMilnor.exists_box_of_flat_chart`); thus `X ∖ A = (X ∖ D) ∪ B` with `B` contractible, and the
Mayer–Vietoris sequence shows that the inclusion of the punctured box `B ∖ D` into `X ∖ D` is
bijective on homology.  The punctured box is a product of a disc with a punctured disc
(`FoxMilnor.punctured_product_homology`).

## Main results

* `FoxMilnor.exists_box_bijective_incl_compl`: the punctured box of a flat chart and its
  inclusion into the complement of the disc.
* `FoxMilnor.surjective_homology_one_tube_of_isSliceDisc`: the tube of a flat chart carries the
  first homology of the complement.
* `FoxMilnor.isPathConnected_compl_of_isSliceDisc`,
  `FoxMilnor.nonempty_homology_one_compl_addEquiv_of_isSliceDisc`,
  `FoxMilnor.subsingleton_homology_compl_of_isSliceDisc`: the complement of a slice disc is an
  integral homology circle.
-/

universe w v t

open CategoryTheory Limits AlgebraicTopology SingularHomology TopManifold Metric Set

namespace SingularHomology

variable {X : Type w} [TopologicalSpace X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max w t} R)

/-- A set which contains a path-connected set whose inclusion is bijective on homology in degree
zero, with coefficients in a non-zero module, is path-connected. -/
theorem isPathConnected_of_bijective_incl_zero [Nontrivial M] {W W' : Set X} (h : W ⊆ W')
    (hW : IsPathConnected W) (hb : Function.Bijective (subspaceHomologyIncl M h 0)) :
    IsPathConnected W' := by
  have hM : ¬ IsZero M := by
    rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
    infer_instance
  have := isPathConnected_iff_pathConnectedSpace.1 hW
  have : Nonempty ↥W' := (hW.nonempty.mono h).to_subtype
  have h₁ : Function.Injective ((TopCat.of ↥W).singularHomology₀ε M).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hmono : Mono ((TopCat.of ↥W').singularHomology₀ε M) := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    obtain ⟨a', rfl⟩ := hb.2 a
    obtain ⟨b', rfl⟩ := hb.2 b
    rw [singularHomology₀ε_subspaceHomologyIncl, singularHomology₀ε_subspaceHomologyIncl] at hab
    rw [h₁ hab]
  exact isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_of_mono_singularHomology₀ε (TopCat.of ↥W') hM)

end SingularHomology

namespace FoxMilnor

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- **The punctured box of a flat chart of a slice disc.**  Let `D` be a slice disc in an acyclic
Hausdorff `4`-manifold with boundary `X`, let `Φ` be a chart with values in `ℝ⁴` which carries `D`
to the coordinate plane, and let `T` be an open subset of the target of `Φ` which contains the
image of a point of `D`.  Then the tube `Φ⁻¹ (T ∖ plane)` contains a set `W`, disjoint from `D`,
whose inclusion into the complement of `D` is bijective on integral homology in all degrees, and
which has the homology of a circle: it is path-connected, its first homology is infinite cyclic
and its higher homology vanishes. -/
theorem exists_box_bijective_incl_compl
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (Set.univ : Set X)) {D K : Set X} (hD : IsSliceDisc D K)
    (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)))
    (hΦ : Φ '' (Φ.source ∩ D) = Φ.target ∩ coordPlane 4 2) {x : X} (hx : x ∈ Φ.source)
    (hxD : x ∈ D) {T : Set (EuclideanSpace ℝ (Fin 4))} (hT : IsOpen T) (hxT : Φ x ∈ T)
    (hTΦ : T ⊆ Φ.target) :
    ∃ (W : Set X) (hW : W ⊆ Dᶜ), W ⊆ Φ.symm '' (T \ coordPlane 4 2) ∧
      (∀ k, Function.Bijective (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hW k)) ∧
      IsPathConnected W ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of ↥W) ≃+ ℤ) ∧
      ∀ k : ℕ, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥W)) := by
  have hDK := hD.boundary_eq_inter_boundary
  obtain ⟨hprop, h, hK⟩ := hD
  let h' : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X) :=
    ⟨fun z => ((h z : D) : X), continuous_subtype_val.comp h.continuous⟩
  have hinj : Function.Injective h' := Subtype.val_injective.comp h.injective
  have hrange : ∀ y, y ∈ D ↔ ∃ z, h' z = y := fun y =>
    ⟨fun hy => ⟨h.symm ⟨y, hy⟩, by simp [h']⟩, fun ⟨z, hz⟩ => hz ▸ (h z).2⟩
  have hbd : ∀ z, h' z ∈ boundary 4 X ↔ ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    intro z
    constructor
    · intro hz
      have hzK : h' z ∈ K := by
        rw [hDK]
        exact ⟨(h z).2, hz⟩
      rw [← hK] at hzK
      obtain ⟨p, hp, hpz⟩ := hzK
      rw [← hinj hpz]
      exact hp
    · intro hz
      have hzK : h' z ∈ K := by
        rw [← hK]
        exact ⟨z, hz, rfl⟩
      rw [hDK] at hzK
      exact hzK.2
  let q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := h.symm ⟨x, hxD⟩
  have hqx : h' q = x := by simp [h', q]
  have hq1 : ‖(q : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.2) fun hq => ?_
    exact notMem_boundary_of_mem_source Φ hx (hqx ▸ (hbd q).2 hq)
  obtain ⟨ε, r, B, hε, hqε, hr, hBopen, hBD, hBT, ⟨θ⟩, ⟨θ'⟩⟩ :=
    exists_box_of_flat_chart h Φ hΦ q hq1 (by rw [show ((h q : D) : X) = x from hqx]; exact hx) hT
      (by rw [show ((h q : D) : X) = x from hqx]; exact hxT) hTΦ
  have hM : ∀ y : X, ∃ Ψ : OpenPartialHomeomorph X (EuclideanHalfSpace 4), y ∈ Ψ.source :=
    fun y => ⟨chartAt _ y, mem_chart_source _ y⟩
  have hA := isAcyclic_compl_image_annulus (ModuleCat.of ℤ ℤ) hX
    (fun g hg h0 h1 =>
      isAcyclic_compl_range_arc_of_mem_boundary (ModuleCat.of ℤ ℤ) hX hM g hg h0 h1)
    h' hinj hbd q hε hqε
  have sq : IsCoverSquare (B \ D) Dᶜ B
      (h' '' {z | ε ≤ ‖(z : EuclideanSpace ℝ (Fin 2)) - q‖})ᶜ := by
    refine ⟨hprop.2.1.isOpen_compl, hBopen, ?_, ?_⟩
    · ext y
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    · ext y
      simp only [mem_union, mem_compl_iff]
      constructor
      · rintro (hy | hy) ⟨z, hz, rfl⟩
        · exact hy (h z).2
        · have hyBD : h' z ∈ B ∩ D := ⟨hy, (h z).2⟩
          rw [hBD] at hyBD
          obtain ⟨z', hz', hzz'⟩ := hyBD
          rw [hinj hzz'] at hz'
          exact (not_le.2 (show ‖(z : EuclideanSpace ℝ (Fin 2)) - q‖ < ε from hz')) hz
      · intro hy
        by_cases hyD : y ∈ D
        · obtain ⟨z, rfl⟩ := (hrange y).1 hyD
          have hz : ‖(z : EuclideanSpace ℝ (Fin 2)) - q‖ < ε := by
            by_contra hz
            exact hy ⟨z, not_lt.1 hz, rfl⟩
          have : h' z ∈ B ∩ D := by
            rw [hBD]
            exact ⟨z, hz, rfl⟩
          exact Or.inr this.1
        · exact Or.inl hyD
  have hcb : ContractibleSpace ↥(ball (q : EuclideanSpace ℝ (Fin 2)) ε) :=
    (convex_ball _ _).contractibleSpace ⟨q, mem_ball_self hε⟩
  have hcb' : ContractibleSpace ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
  have hBc : ContractibleSpace ↥B := θ.symm.contractibleSpace
  have hBacyc : IsAcyclic (ModuleCat.of ℤ ℤ) B := isAcyclic_of_contractibleSpace _ B
  obtain ⟨hpc, ⟨e₁⟩, hk⟩ :=
    punctured_product_homology ↥(ball (q : EuclideanSpace ℝ (Fin 2)) ε) hr
  refine ⟨B \ D, sq.subset_left, hBT, ?_, ?_, ?_, ?_⟩
  · exact sq.bijective_incl_subset_left (ModuleCat.of ℤ ℤ)
      (fun k => bijective_incl_of_isAcyclic _ sq.right_subset hBacyc hA k)
  · have : PathConnectedSpace ↥(B \ D) := θ'.surjective.pathConnectedSpace θ'.continuous
    exact isPathConnected_iff_pathConnectedSpace.2 this
  · exact ⟨((singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) 1 θ').symm.toAddEquiv).trans
      e₁⟩
  · intro k hk2
    have := hk k hk2
    exact (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) k
      θ').symm.toEquiv.subsingleton

/-- **The tube of a flat chart carries the first homology of the complement of a slice disc.**
Let `D` be a slice disc in an acyclic Hausdorff `4`-manifold with boundary `X`, let `Φ` be a chart
with values in `ℝ⁴` which carries `D` to the coordinate plane, and let `T` be an open subset of
the target of `Φ` which contains the image of a point of `D`.  Then the inclusion of the tube
`Φ⁻¹ (T ∖ plane)` into the complement of `D` is surjective on first integral homology. -/
theorem surjective_homology_one_tube_of_isSliceDisc
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (Set.univ : Set X)) {D K : Set X} (hD : IsSliceDisc D K)
    (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)))
    (hΦ : Φ '' (Φ.source ∩ D) = Φ.target ∩ coordPlane 4 2) {x : X} (hx : x ∈ Φ.source)
    (hxD : x ∈ D) {T : Set (EuclideanSpace ℝ (Fin 4))} (hT : IsOpen T) (hxT : Φ x ∈ T)
    (hTΦ : T ⊆ Φ.target) (hsub : Φ.symm '' (T \ coordPlane 4 2) ⊆ Dᶜ) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (subspaceInclusion hsub)).hom := by
  obtain ⟨W, hW, hWT, hb, -⟩ := exists_box_bijective_incl_compl hX hD Φ hΦ hx hxD hT hxT hTΦ
  intro y
  obtain ⟨w, rfl⟩ := (hb 1).2 y
  exact ⟨subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hWT 1 w,
    subspaceHomologyIncl_incl (ModuleCat.of ℤ ℤ) hWT hsub 1 w⟩

/-- The complement of a slice disc in an acyclic Hausdorff `4`-manifold with boundary contains a
set with the homology of a circle whose inclusion is bijective on integral homology in all
degrees: the punctured box of a flat chart at an interior point of the disc. -/
theorem exists_bijective_incl_compl_of_isSliceDisc
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (Set.univ : Set X)) {D K : Set X} (hD : IsSliceDisc D K) :
    ∃ (W : Set X) (hW : W ⊆ Dᶜ),
      (∀ k, Function.Bijective (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hW k)) ∧
      IsPathConnected W ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of ↥W) ≃+ ℤ) ∧
      ∀ k : ℕ, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥W)) := by
  obtain ⟨x, hxD, hxK⟩ := Set.exists_of_ssubset hD.ssubset
  obtain ⟨Φ, hx, hΦ⟩ := (hD.notMem_boundary_iff_hasFlatChartAt hxD).1 hxK
  obtain ⟨W, hW, -, h⟩ := exists_box_bijective_incl_compl hX hD Φ hΦ hx hxD Φ.open_target
    (Φ.map_source hx) subset_rfl
  exact ⟨W, hW, h⟩

/-- **The complement of a slice disc** in an acyclic Hausdorff `4`-manifold with boundary **is
path-connected.** -/
theorem isPathConnected_compl_of_isSliceDisc
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (Set.univ : Set X)) {D K : Set X} (hD : IsSliceDisc D K) :
    IsPathConnected Dᶜ := by
  obtain ⟨W, hW, hb, hpc, -⟩ := exists_bijective_incl_compl_of_isSliceDisc hX hD
  exact isPathConnected_of_bijective_incl_zero (ModuleCat.of ℤ ℤ) hW hpc (hb 0)

/-- **The first integral homology of the complement of a slice disc** in an acyclic Hausdorff
`4`-manifold with boundary **is infinite cyclic.** -/
theorem nonempty_homology_one_compl_addEquiv_of_isSliceDisc
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (Set.univ : Set X)) {D K : Set X} (hD : IsSliceDisc D K) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥Dᶜ) ≃+ ℤ) := by
  obtain ⟨W, hW, hb, -, ⟨e⟩, -⟩ := exists_bijective_incl_compl_of_isSliceDisc hX hD
  exact ⟨((LinearEquiv.ofBijective (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) hW 1)
    (hb 1)).symm.toAddEquiv).trans e⟩

/-- **The integral homology of the complement of a slice disc** in an acyclic Hausdorff
`4`-manifold with boundary **vanishes in degrees at least two.** -/
theorem subsingleton_homology_compl_of_isSliceDisc
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (Set.univ : Set X)) {D K : Set X} (hD : IsSliceDisc D K)
    (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥Dᶜ)) := by
  obtain ⟨W, hW, hb, -, -, h⟩ := exists_bijective_incl_compl_of_isSliceDisc hX hD
  have := h k hk
  exact (hb k).2.subsingleton

end FoxMilnor
