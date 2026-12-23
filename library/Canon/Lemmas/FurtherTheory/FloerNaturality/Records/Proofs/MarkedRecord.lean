/-
The records of one embedded diagram over the complex structures of its surface.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Chains
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation

/-!
# Records over marked surfaces

A diagram with analytic data can be read with every complex structure on its surface for which no
sphere passes through a generator: the circles, the basepoint, the marked points, the open set and
the area form remain.  The records that arise agree up to the complex structure.

## Main definitions

* `FurtherTheory.FloerNaturality.crossingTuples`: the tuples over the generators.
* `FurtherTheory.FloerNaturality.record`: the diagram with another complex structure.

## Main results

* `FurtherTheory.FloerNaturality.agreeUpToStructure_record`: any two of them agree.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- The identity of the surface between two of its complex structures. -/
abbrev MarkedSurface.between {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (X Y : MarkedSurface S) : X.Carrier ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y.Carrier :=
  X.map.symm.trans Y.map

section Record

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The tuples of points whose divisors are the generators of the diagram. -/
def crossingTuples : Set (Fin (D.genus + 1 - 1) → D.Surface) :=
  {c | SymmetricProductSpace.mk c ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)}

/-- The points of a generator are distinct. -/
theorem injective_of_mem_crossingTuples {c : Fin (D.genus + 1 - 1) → D.Surface}
    (hc : c ∈ crossingTuples D) : Injective c := by
  obtain ⟨hA, -, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨⟨p, hp, hpc⟩, -⟩ := hc
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff c p).1 hpc.symm
  refine (Injective.of_comp_iff' c τ.bijective).1 fun i j hij => ?_
  by_contra hne
  exact disjoint_left.1 (hA.disjoint hne) (hp i) (hij ▸ hp j)

/-- There are finitely many of these tuples. -/
theorem finite_crossingTuples : (crossingTuples D).Finite := by
  have := AnalyticBridge.finite_generator D
  choose p hp using fun x : D.Generator => SymmetricProductSpace.mk_surjective x.1
  refine (finite_range fun q : D.Generator × Equiv.Perm (Fin (D.genus + 1 - 1)) =>
    p q.1 ∘ q.2).subset fun c hc => ?_
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (p ⟨_, hc⟩) c).1 (hp ⟨_, hc⟩)
  exact ⟨(⟨_, hc⟩, τ), hτ.symm⟩

variable (hd : 0 < D.genus + 1 - 1) (X : MarkedSurface D.Surface)

/-- The pointed diagram with another complex structure. -/
abbrev recordDiagram : PointedDiagram :=
  (AnalyticBridge.pointed D hd).pushforward X.map X.isOrientationPreservingOn

/-- The data of the diagram with another complex structure. -/
def recordData : AnalyticData (recordDiagram D hd X) :=
  ((AnalyticBridge.pointed D hd).exists_pushforward_data X.map X.isOrientationPreservingOn
    (AnalyticBridge.data D hd)).choose

/-- The generators on a marked surface are the images of the tuples of the diagram. -/
theorem mem_torus_inter_torus_iff {x : SymmetricProductSpace X.Carrier (D.genus + 1 - 1)} :
    x ∈ torus (range ∘ fun i => X.map ∘ D.lower i) ∩ torus (range ∘ fun i => X.map ∘ D.upper i) ↔
      ∃ c ∈ crossingTuples D, SymmetricProductSpace.mk (X.map ∘ c) = x := by
  have key : ∀ (c : Fin (D.genus + 1 - 1) → D.Surface)
      (a : Fin (D.genus + 1 - 1) → Circle → D.Surface),
      SymmetricProductSpace.mk (X.map ∘ c) ∈ torus (range ∘ fun i => X.map ∘ a i) ↔
        SymmetricProductSpace.mk c ∈ torus (range ∘ a) := fun c a => by
    constructor
    · rintro ⟨p, hp, hpc⟩
      obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ p).1 hpc.symm
      refine ⟨c ∘ τ, fun i => ?_, ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, rfl⟩).symm⟩
      obtain ⟨s, hs⟩ := hp i
      exact ⟨s, X.map.injective (hs.trans (congrFun hτ i))⟩
    · rintro ⟨p, hp, hpc⟩
      obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff c p).1 hpc.symm
      refine ⟨(X.map ∘ c) ∘ τ, fun i => ?_,
        ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, rfl⟩).symm⟩
      obtain ⟨s, hs⟩ := hp i
      exact ⟨s, congrArg X.map hs⟩
  obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective x
  obtain ⟨c, rfl⟩ : ∃ c, q = X.map ∘ c :=
    ⟨X.map.symm ∘ q, funext fun i => (X.map.apply_symm_apply (q i)).symm⟩
  rw [mem_inter_iff, key, key]
  refine ⟨fun h => ⟨c, h, rfl⟩, ?_⟩
  rintro ⟨c', hc', h⟩
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
  have : c = c' ∘ τ := funext fun i => X.map.injective (congrFun hτ i)
  rwa [this, ← (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, rfl⟩]

/-- The diagram with another complex structure, for which no sphere passes through a generator. -/
@[reducible]
def record (hX : X.IsSphereFree (crossingTuples D)) : AnalyticDiagram o where
  genus := D.genus
  lowerBody := D.lowerBody
  upperBody := D.upperBody
  Surface := X.Carrier
  inclusion := D.inclusion ∘ X.map.symm
  lower i := X.map ∘ D.lower i
  upper i := X.map ∘ D.upper i
  basepoint := X.map D.basepoint
  isDiagram := FloerTheory.GradingDefect.isComplexHeegaardDiagram_of_range_eq (e := X.map.symm) rfl
    (BP.det_mfderiv_symm_pos X.map fun x => X.isOrientationPreservingOn x (mem_univ x))
    (recordDiagram D hd X).lower_isSmoothEmbedding (recordDiagram D hd X).upper_isSmoothEmbedding
    (congrArg range (funext fun i => congrArg range (funext fun s => X.map.symm_apply_apply _)))
    (congrArg range (funext fun i => congrArg range (funext fun s => X.map.symm_apply_apply _)))
    (X.map.symm_apply_apply _)
  sphere_eq_const u v hu hv huv h0 := by
    obtain ⟨c, hc, h⟩ := (mem_torus_inter_torus_iff D X).1 h0
    exact hX c hc u v hu hv huv h.symm
  marked := (recordData D hd X).marked
  nearDiagonal := (recordData D hd X).nearDiagonal
  metric := (recordData D hd X).metric
  exists_isNearlySymmetric := (recordData D hd X).exists_isNearlySymmetric
  meetsEveryRegion := (recordData D hd X).meetsEveryRegion
  basepoint_mem_marked := (recordData D hd X).w_mem 0
  disjoint_closure := (recordData D hd X).disjoint_closure

/-- As pointed diagram the record is the image of the diagram. -/
theorem pointed_record (hX : X.IsSphereFree (crossingTuples D)) :
    AnalyticBridge.pointed (record D hd X hX) hd = recordDiagram D hd X := rfl

/-- The analytic data of this pointed diagram. -/
theorem data_record (hX : X.IsSphereFree (crossingTuples D)) :
    AnalyticBridge.data (record D hd X hX) hd = recordData D hd X := rfl

end Record

section Agree

variable {N : BasedThreeManifold} (D : AnalyticDiagram N.orientation) (hd : 0 < D.genus + 1 - 1)

/-- **The records agree up to the complex structure.** -/
theorem agreeUpToStructure_record {X Y : MarkedSurface D.Surface}
    (hX : X.IsSphereFree (crossingTuples D)) (hY : Y.IsSphereFree (crossingTuples D)) :
    AgreeUpToStructure (record D hd X hX) (record D hd Y hY) (X.between Y).toHomeomorph
      (SymmetricProductSpace.map (X.between Y)) := by
  obtain ⟨hmX, hVX, hgX⟩ := ((AnalyticBridge.pointed D hd).exists_pushforward_data X.map
    X.isOrientationPreservingOn (AnalyticBridge.data D hd)).choose_spec
  obtain ⟨hmY, hVY, hgY⟩ := ((AnalyticBridge.pointed D hd).exists_pushforward_data Y.map
    Y.isOrientationPreservingOn (AnalyticBridge.data D hd)).choose_spec
  have hc : ∀ c : Circle → D.Surface, (D.inclusion ∘ Y.map.symm) ∘ (Y.map ∘ c) =
      (D.inclusion ∘ X.map.symm) ∘ (X.map ∘ c) := fun c => funext fun s =>
    congrArg D.inclusion ((Y.map.symm_apply_apply _).trans (X.map.symm_apply_apply _).symm)
  have hmap : SymmetricProductSpace.map (X.between Y) ∘ SymmetricProductSpace.map X.map =
      (SymmetricProductSpace.map Y.map :
        SymmetricProductSpace D.Surface (D.genus + 1 - 1) → _) := funext fun x =>
    (SymmetricProductSpace.map_map _ _ x).trans (SymmetricProductSpace.map_congr fun p _ =>
      congrArg Y.map (X.map.symm_apply_apply p))
  refine ⟨⟨rfl, image_id _, image_id _, funext fun x => ?_, ?_, ?_, ?_⟩, fun x => ?_, ?_, ?_,
    fun p v w => ?_⟩
  · exact congrArg D.inclusion (Y.map.symm_apply_apply _)
  · exact congrArg range (funext fun i => (image_id _).trans (congrArg range (hc _).symm))
  · exact congrArg range (funext fun i => (image_id _).trans (congrArg range (hc _).symm))
  · exact congrArg Y.map (X.map.symm_apply_apply _)
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (SymmetricProductSpace.map_mk _ _).symm⟩
  · refine (congrArg (image _) hmX).trans (Eq.trans ?_ hmY.symm)
    rw [← image_comp]
    exact image_congr fun p _ => congrArg Y.map (X.map.symm_apply_apply p)
  · refine (congrArg (preimage _) hVY).trans (Eq.trans ?_ hVX.symm)
    rw [← hmap, image_comp]
    refine preimage_image_eq _ (LeftInverse.injective (g := SymmetricProductSpace.map (Y.between X))
      fun x => (SymmetricProductSpace.map_map _ _ x).trans ((SymmetricProductSpace.map_congr
        fun p _ => ?_).trans (SymmetricProductSpace.map_id' x)))
    exact (congrArg X.map (Y.map.symm_apply_apply _)).trans (X.map.apply_symm_apply p)
  · obtain ⟨x, rfl⟩ := X.map.surjective p
    have hxy : (X.between Y) (X.map x) = Y.map x := congrArg Y.map (X.map.symm_apply_apply x)
    have hcomp : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.between Y) (X.map x)
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x v)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map x v := fun v => by
      have h := mfderiv_comp x ((X.between Y).mdifferentiable (by simp) (X.map x))
        (X.map.mdifferentiable (by simp) x)
      rw [show ⇑(X.between Y) ∘ ⇑X.map = Y.map from
        funext fun q => congrArg Y.map (X.map.symm_apply_apply q)] at h
      exact (DFunLike.congr_fun h v).symm
    obtain ⟨v, rfl⟩ : ∃ v' : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x v') = v :=
      ModuliTransport.mfderiv_surjective X.map x v
    obtain ⟨w, rfl⟩ : ∃ w' : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x w') = w :=
      ModuliTransport.mfderiv_surjective X.map x w
    have h1 := hgX x v w
    have h2 := hgY x v w
    rw [← hcomp, ← hcomp, ← hxy] at h2
    exact h2.trans h1.symm

end Agree

end FurtherTheory.FloerNaturality
