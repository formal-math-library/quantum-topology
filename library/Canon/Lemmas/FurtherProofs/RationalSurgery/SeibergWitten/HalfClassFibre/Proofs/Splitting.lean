/-
Two handlebodies of a closed three-manifold and the rank of the classes of their common surface.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.FloerAnalysis.Diag.HandlebodyCircleMaps
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.NodeFunction
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.WindingHomUniverse
import Canon.Lemmas.FurtherProofs.RationalSurgery.SeibergWitten.HalfClassFibre.Rank
import Canon.Lemmas.SeibergWitten.HalfClassFibre.HandlebodyLift
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Topology.BruschlinskyPairing
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# A splitting on which spinors lift

A closed connected oriented three-manifold is the union of two handlebodies along a middle
level of a Morse function.  Maps to `ℝ × ℂ` without zeros lift to spinors on both.  The classes
of maps of the common surface to the circle, modulo those extending over either side, form a
finitely generated group of rank at most the first Betti number: the surface has rank `2 g`,
`g` independent classes extend over each side, and a class extending over both sides extends over
the manifold.

Turaev, *A combinatorial formulation for the Seiberg–Witten invariants of 3-manifolds*.

## Main results

* `SeibergWitten.finite_and_finrank_bruschlinsky_le`: maps to the circle of a space with finitely
  generated first homology.
* `SeibergWitten.inf_range_pullback_le`: classes extending over both sides.
* `SeibergWitten.exists_liftingSplitting`: the splitting.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology Bruschlinsky PoleDegree Module AlgebraicTopology
open FloerAnalysis FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.SeibergWitten

open _root_.SeibergWitten

/-- The classes of maps to the circle of a path connected space with finitely generated first
homology are finitely generated, of rank at most that of the homology. -/
theorem finite_and_finrank_bruschlinsky_le {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [h : Module.Finite ℤ (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))] :
    Module.Finite ℤ (H1 X) ∧ finrank ℤ (H1 X) ≤ finrank ℤ (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let G := Additive (Abelianization (FundamentalGroup X x))
  let e : G ≃ₗ[ℤ] _ := (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv x).toIntLinearEquiv
  have : Module.Finite ℤ G := (Module.Finite.equiv_iff e).2 h
  rw [← e.finrank_eq]
  have hT : finrank ℤ (Submodule.torsion ℤ G) = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.2 Submodule.torsion_isTorsion
  have hG : finrank ℤ (G ⧸ Submodule.torsion ℤ G) = finrank ℤ G := by
    have := (Submodule.torsion ℤ G).finrank_quotient_add_finrank
    omega
  let bas := Module.finBasis ℤ (G ⧸ Submodule.torsion ℤ G)
  choose lift hlift using fun i => (Submodule.torsion ℤ G).mkQ_surjective (bas i)
  -- the values on lifts of a basis
  let Φ : H1 X →ₗ[ℤ] Fin (finrank ℤ (G ⧸ Submodule.torsion ℤ G)) → ℤ :=
    ({ toFun := fun a i => loopPairing x a (lift i)
       map_zero' := funext fun i => by simp
       map_add' := fun a a' => funext fun i => by simp } : H1 X →+ _).toIntLinearMap
  have hΦ : Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun a ha =>
      eq_zero_of_loopPairing_eq_zero x a fun z => ?_
    let L : G →ₗ[ℤ] ℤ := (loopPairing x a).toIntLinearMap
    have hL : Submodule.torsion ℤ G ≤ LinearMap.ker L := fun t ht => by
      obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).1 ht
      have h0 : (n : ℤ) • L t = 0 := by
        rw [← map_smul]
        exact (congrArg L hn).trans (map_zero L)
      exact LinearMap.mem_ker.2 ((smul_eq_zero.1 h0).resolve_left (nonZeroDivisors.coe_ne_zero n))
    have h0 : (Submodule.torsion ℤ G).liftQ L hL = 0 := bas.ext fun i => by
      rw [← hlift i]
      exact congrFun ha i
    exact LinearMap.congr_fun h0 ((Submodule.torsion ℤ G).mkQ z)
  refine ⟨Module.Finite.of_injective Φ hΦ, ?_⟩
  refine (LinearMap.finrank_le_finrank_of_injective hΦ).trans_eq ?_
  rw [finrank_fin_fun, hG]

/-- Classes of the intersection of two closed pieces which extend over either piece extend over
the space. -/
theorem inf_range_pullback_le {X : Type*} [TopologicalSpace X] [NormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hU : A ∪ B = univ) :
    LinearMap.range (pullback (ContinuousMap.inclusion (inter_subset_left (t := B) (s := A)))) ⊓
        LinearMap.range
          (pullback (ContinuousMap.inclusion (inter_subset_right (t := B) (s := A)))) ≤
      LinearMap.range (pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∩ B), X))) := by
  classical
  rintro _ ⟨⟨c₁, rfl⟩, c₂, h⟩
  obtain ⟨a₁, rfl⟩ := cls_surjective c₁
  obtain ⟨a₂, rfl⟩ := cls_surjective c₂
  rw [pullback_cls, pullback_cls, cls_eq_cls_iff] at h
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := ContinuousMap.exists_restrict_eq (hA.inter hB) f
  let g : X → Circle := fun p => if hp : p ∈ A then a₁ ⟨p, hp⟩ * Circle.exp (f' p) else
    if hp' : p ∈ B then a₂ ⟨p, hp'⟩ else 1
  have hg₁ : ∀ p (hp : p ∈ A), g p = a₁ ⟨p, hp⟩ * Circle.exp (f' p) := fun p hp => dif_pos hp
  have hg₂ : ∀ p (hp : p ∈ B), g p = a₂ ⟨p, hp⟩ := fun p hp => by
    by_cases h1 : p ∈ A
    · have e : f' p = f ⟨p, h1, hp⟩ := DFunLike.congr_fun hf' ⟨p, h1, hp⟩
      rw [hg₁ p h1, e, ← hf ⟨p, h1, hp⟩]
      exact mul_div_cancel (a₁ ⟨p, h1⟩) (a₂ ⟨p, hp⟩)
    · simp only [g, dif_neg h1, dif_pos hp]
  have hgc : Continuous g := by
    rw [← continuousOn_univ, ← hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · rw [continuousOn_iff_continuous_domRestrict,
        show A.domRestrict g = fun p : A => a₁ p * Circle.exp (f' p) from
          funext fun p => hg₁ p p.2]
      fun_prop
    · rw [continuousOn_iff_continuous_domRestrict,
        show B.domRestrict g = fun p : B => a₂ p from funext fun p => hg₂ p p.2]
      fun_prop
  refine ⟨cls ⟨g, hgc⟩, ?_⟩
  rw [pullback_cls, pullback_cls, cls_eq_cls_iff]
  refine ⟨f, fun p => ?_⟩
  show g p / a₁ ⟨p, p.2.1⟩ = Circle.exp (f p)
  rw [hg₁ p p.2.1, mul_div_cancel_left]
  exact congrArg _ (DFunLike.congr_fun hf' p)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The rank of the transition classes of a Heegaard splitting. -/
theorem finite_transition_classes {g : ℕ} {A B : Set M}
    (hsp : Manifold3.IsHeegaardSplitting g A B) :
    Module.Finite ℤ (H1 ↥(A ∩ B) ⧸
      (LinearMap.range (pullback (ContinuousMap.inclusion (inter_subset_left (t := B) (s := A)))) ⊔
      LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_right (t := B) (s := A)))))) ∧
    finrank ℤ (H1 ↥(A ∩ B) ⧸
      (LinearMap.range (pullback (ContinuousMap.inclusion (inter_subset_left (t := B) (s := A)))) ⊔
      LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_right (t := B) (s := A)))))) ≤
      finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := Manifold.finite_homology_one_of_compact (𝓡 3) (M := M)
  obtain ⟨hfinM, hrkM⟩ := finite_and_finrank_bruschlinsky_le (X := M)
  set R : H1 M →ₗ[ℤ] H1 ↥(A ∩ B) := pullback ⟨Subtype.val, continuous_subtype_val⟩
  have hinter := inf_range_pullback_le hsp.isClosed_fst hsp.isClosed_snd hsp.union_eq_univ
  obtain ⟨hfin, -, hrk⟩ := hsp.isOfType_inter.finrank_H1
  obtain ⟨e₁, he₁⟩ := hsp.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := hsp.exists_homeomorph_snd
  obtain ⟨u₁, γ₁, h₁⟩ := Diag.exists_restricted_circleMaps (inter_subset_left (t := B) (s := A))
    e₁ fun x => (and_iff_right x.2).trans (he₁ x)
  obtain ⟨u₂, γ₂, h₂⟩ := Diag.exists_restricted_circleMaps (inter_subset_right (t := B) (s := A))
    e₂ fun x => (and_iff_left x.2).trans (he₂ x)
  have hval : ∀ {C : Set M} (hC : A ∩ B ⊆ C) (u : Fin g → C(↥C, Circle))
      (γ : Fin g → C(Circle, ↥(A ∩ B))),
      (∀ i k, Circle.degree (((u i).comp ⟨inclusion hC, continuous_inclusion hC⟩).comp (γ k)) =
        if i = k then 1 else 0) → ∀ i,
      (LinearMap.pi fun k => Bruschlinsky.degree (γ k))
        (cls ((u i).comp (ContinuousMap.inclusion hC))) = Pi.single i 1 := fun hC u γ h i =>
    funext fun k => ((Bruschlinsky.degree_cls _ _).trans (h i k)).trans
      (by simp [Pi.single_apply, eq_comm])
  exact finite_quotient_sup_and_finrank_le (hrk rfl).le
    (fun i => ⟨cls (u₁ i), pullback_cls _ _⟩) (fun i => ⟨cls (u₂ i), pullback_cls _ _⟩)
    (hval inter_subset_left u₁ γ₁ h₁) (hval inter_subset_right u₂ γ₂ h₂)
    (((Submodule.finrank_mono hinter).trans R.finrank_range_le).trans hrkM)

/-- A closed connected oriented three-manifold has a Heegaard splitting. -/
theorem exists_heegaardSplitting_of_orientation (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (g : ℕ) (H₁ H₂ : Set M), Manifold3.IsHeegaardSplitting g H₁ H₂ := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F⟩ := Canon.exists_heegaardFlow N
  obtain ⟨m⟩ := F.nonempty_middleSurface
  exact ⟨_, _, _, (Bridge.isHeegaardSplitting_iff_other.2 (m.isHeegaardSplitting 0)).image
    Φ.toHomeomorph⟩

/-- **A Heegaard splitting on which spinors lift**, with a bound on the rank of the transition
classes. -/
theorem exists_liftingSplitting (o : Manifold.Orientation (𝓡 3) M) :
    ∃ H₁ H₂ : Set M, (∃ g, Manifold3.IsHeegaardSplitting g H₁ H₂) ∧
      IsClosed H₁ ∧ IsClosed H₂ ∧ H₁ ∪ H₂ = univ ∧
      (∀ n : M → ℝ × ℂ, Continuous n → (∀ q, n q ≠ 0) → ∀ H ∈ ({H₁, H₂} : Set (Set M)),
        ∃ s : M → ℂ × ℂ, ContinuousOn s H ∧ ∀ q ∈ H, IsSpinor (n q) (s q) ∧ s q ≠ 0) ∧
      Module.Finite ℤ (H1 ↥(H₁ ∩ H₂) ⧸
        (LinearMap.range
          (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
        ⊔ LinearMap.range
          (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁)))))) ∧
      finrank ℤ (H1 ↥(H₁ ∩ H₂) ⧸
        (LinearMap.range
          (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
        ⊔ LinearMap.range
          (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁)))))) ≤
        finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := by
  obtain ⟨g, H₁, H₂, hsp⟩ := exists_heegaardSplitting_of_orientation o
  refine ⟨H₁, H₂, ⟨g, hsp⟩, hsp.isClosed_fst, hsp.isClosed_snd, hsp.union_eq_univ,
    fun n hn h0 H hH => ?_, finite_transition_classes hsp⟩
  obtain ⟨e₁, -⟩ := hsp.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := hsp.exists_homeomorph_snd
  rcases hH with rfl | rfl
  exacts [exists_lift_of_homeomorph_handlebody e₁ hn h0,
    exists_lift_of_homeomorph_handlebody e₂ hn h0]

end FurtherProofs.RationalSurgery.SeibergWitten
