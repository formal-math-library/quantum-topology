/-
The data of a long neck with marked points in the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Triangle.TorusTripleCurves
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkCutoffs

/-!
# Data with marked points in the torus

The open set of the data of a long neck grows by the tuples with a point near a marked one of the
torus, where the structures are the complex structure.

## Main definitions and results

* `FurtherProofs.NeckTriangles.markedTuples`: the tuples with a point near a marked one.
* `FurtherProofs.NeckTriangles.closure_markedTuples_subset`: their closure.
* `FurtherProofs.NeckTriangles.isNearlySymmetricPathFor_neckBasePath`: the split path of a long
  neck is nearly symmetric.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-! ### Points near marked ones -/

/-- A point near one of a disc about a marked point is in a larger disc. -/
theorem centredProj_add_mem_markDiscs {k : ℕ} {q : Fin k → ℂ} {a b : ℝ} {e : AngleTorus}
    (he : e ∈ markDiscs q a) {w : ℂ} (hw : ‖w‖ ≤ b) :
    PairBlend.centredProj (PairBlend.centredLift e + w) ∈ markDiscs q (a + b) := by
  obtain ⟨z, hz, rfl⟩ := he
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  refine ⟨z + w, mem_iUnion.2 ⟨i, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hi ⊢
    calc ‖z + w - q i‖ = ‖(z - q i) + w‖ := by ring_nf
      _ ≤ a + b := (norm_add_le _ _).trans (add_le_add hi hw)
  · refine (TorusTriple.proj_add_eq' (a' := PairBlend.centredLift (AngleTorus.proj z) +
      (Real.pi + Real.pi * Complex.I)) (PairBlend.centredProj_centredLift _).symm w).trans ?_
    rw [PairBlend.centredProj]
    congr 1
    ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {k : ℕ} {q : Fin k → ℂ} {a : ℝ} {n : ℕ}

/-- The tuples of the model with a point near a marked one of the torus. -/
def markedTuples (c : BoundaryCoordinates X 1) {k : ℕ} (q : Fin k → ℂ) (a : ℝ) (n : ℕ) :
    Set (SymmetricProductSpace (ModelSurface c) n) :=
  {y | ∃ e ∈ AngleTorus.proj '' ⋃ i, ball (q i) a, newMap c e ∈ points y}

omit [RiemannSurface X] [Nonempty X] in
/-- They form an open set. -/
theorem isOpen_markedTuples (h : markDiscs q a ⊆ (newMap c).source) :
    IsOpen (markedTuples c q a n) := by
  have hW : IsOpen (newMap c '' (AngleTorus.proj '' ⋃ i, ball (q i) a)) :=
    (newMap c).isOpen_image_of_subset_source
      (isOpenMap_proj _ (isOpen_iUnion fun _ => isOpen_ball))
      ((image_mono (iUnion_mono fun _ => ball_subset_closedBall)).trans h)
  have heq : markedTuples c q a n = SymmetricProductSpace.mk ''
      ⋃ k : Fin n, (fun p => p k) ⁻¹' (newMap c '' (AngleTorus.proj '' ⋃ i, ball (q i) a)) := by
    ext y
    obtain ⟨p, rfl⟩ := mk_surjective y
    constructor
    · rintro ⟨e, he, hey⟩
      obtain ⟨k, hk⟩ := mem_points_mk.1 hey
      exact ⟨p, mem_iUnion.2 ⟨k, e, he, hk.symm⟩, rfl⟩
    · rintro ⟨p', hp', hpp⟩
      obtain ⟨k, e, he, hk⟩ := mem_iUnion.1 hp'
      exact ⟨e, he, hpp ▸ mem_points_mk.2 ⟨k, hk.symm⟩⟩
  rw [heq]
  exact isOpenMap_mk _ (isOpen_iUnion fun k => hW.preimage (continuous_apply k))

omit [Nonempty X] in
/-- The tuples in the closure have a point in a closed disc about a marked one. -/
theorem closure_markedTuples_subset (h : markDiscs q a ⊆ (newMap c).source) :
    closure (markedTuples c q a n) ⊆
      {y | ∃ e ∈ markDiscs q a, newMap c e ∈ points y} := by
  have hC : IsClosed (newMap c '' markDiscs q a) :=
    ((isCompact_markDiscs q a).image_of_continuousOn ((newMap c).continuousOn.mono h)).isClosed
  have ho := isOpen_setOf_forall_mem (d := n) hC.isOpen_compl
  refine closure_minimal (fun y ⟨e, he, hey⟩ =>
    ⟨e, image_mono (iUnion_mono fun _ => ball_subset_closedBall) he, hey⟩) ?_
  convert ho.isClosed_compl using 1
  ext y
  simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_not, mem_image]
  constructor
  · rintro ⟨e, he, hey⟩
    exact ⟨_, hey, e, he, rfl⟩
  · rintro ⟨_, hey, e, he, rfl⟩
    exact ⟨e, he, hey⟩

/-! ### Nearly symmetric paths -/

variable {d : ℕ} {V : Set (SymmetricProductSpace X d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}

/-- A nearly symmetric path that is `i` on a further set is nearly symmetric for the union. -/
theorem isNearlySymmetricPathFor_union {J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    {U : Set (SymmetricProductSpace X d)}
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v : Fin d → ℂ, J s x v = Complex.I • v) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (V ∪ U) g J :=
  ⟨hJ.1, fun s hs x hx => hx.elim (hJ.2.1 s hs x) (hU s hs x),
    fun s hs p hp => hJ.2.2 s hs p fun h => hp (Or.inl h)⟩

omit [Nonempty X] in
/-- **Data with marked points in the torus**: the marked points of the torus are off the curves and
the tuples with a point near one of them join the open set. -/
theorem isNearlySymmetricData_union {A B : Fin n → Set (ModelSurface c)} {M : Set (ModelSurface c)}
    {W : Set (SymmetricProductSpace (ModelSurface c) n)}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : IsNearlySymmetric.Data SymmetricProductSpace.mk A B M W g') (ha : 0 < a)
    (hs : markDiscs q a ⊆ (newMap c).source)
    (hoff : Disjoint (newMap c '' markDiscs q a) (⋃ k, A k ∪ B k)) :
    IsNearlySymmetric.Data SymmetricProductSpace.mk A B
        (M ∪ newMap c '' range fun i => AngleTorus.proj (q i)) (W ∪ markedTuples c q a n) g' ∧
      Disjoint (closure (markedTuples c q a n)) (torus A ∪ torus B) := by
  have hT : Disjoint (closure (markedTuples c q a n)) (torus A ∪ torus B) := by
    refine disjoint_left.2 fun y hy hyT => ?_
    obtain ⟨e, he, hey⟩ := closure_markedTuples_subset hs hy
    have hmem : newMap c e ∈ ⋃ k, A k ∪ B k := by
      rcases hyT with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> obtain ⟨k, hk⟩ := mem_points_mk.1 hey
      · exact mem_iUnion.2 ⟨k, Or.inl (hk ▸ hp k)⟩
      · exact mem_iUnion.2 ⟨k, Or.inr (hk ▸ hp k)⟩
    exact disjoint_left.1 hoff ⟨e, he, rfl⟩ hmem
  have hq : ∀ i, AngleTorus.proj (q i) ∈ markDiscs q a := fun i =>
    ⟨q i, mem_iUnion.2 ⟨i, mem_closedBall_self ha.le⟩, rfl⟩
  obtain ⟨hM, hMoff, hW, hdiag, hdiv, hWT, hg⟩ := h
  refine ⟨⟨hM.union ((finite_range _).image _), disjoint_union_left.2 ⟨hMoff, ?_⟩,
    hW.union (isOpen_markedTuples hs), hdiag.trans subset_union_left, ?_,
    disjoint_union_left.2 ⟨hWT, hT.mono_left subset_closure⟩, hg⟩, hT⟩
  · exact hoff.mono_left (image_mono (range_subset_iff.2 hq))
  · rintro _ ⟨p, ⟨k, hk | ⟨_, ⟨i, rfl⟩, hi⟩⟩, rfl⟩
    · exact Or.inl (hdiv ⟨p, ⟨k, hk⟩, rfl⟩)
    · exact Or.inr ⟨_, ⟨q i, mem_iUnion.2 ⟨i, mem_ball_self ha⟩, rfl⟩, mem_points_mk.2 ⟨k, hi.symm⟩⟩

variable (hc : (c.coord 0).target = ball 0 4)
  (hVc : ∀ x : SymmetricProductSpace X d, (∃ a ∈ points x, a ∈ (c.coord 0).source) → x ∈ V)
include hc hVc

omit [RiemannSurface X] [Nonempty X] in
/-- A tuple with a point off the core has one in the disc. -/
theorem mem_of_notMem_wideCore {x : SymmetricProductSpace X d}
    (hx : ∃ a ∈ points x, a ∉ wideCore c) : x ∈ V := by
  obtain ⟨a, ha, haK⟩ := hx
  obtain ⟨w, hw, rfl⟩ := not_not.1 haK
  exact hVc x ⟨_, ha, (c.coord 0).map_target (hc ▸ ball_subset_ball (by norm_num) hw)⟩

variable (hV : SymmetricProductSpace.mk '' {p : Fin d → X | ¬ Function.Injective p} ⊆ V)
include hV

/-- **The split path of a long neck is nearly symmetric**, for a metric that is that of the surface
on the core. -/
theorem isNearlySymmetricPathFor_neckBasePath [CompactSpace X] (hg : IsInvariantI g)
    {χ : AngleTorus → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg' : IsInvariantI g')
    (hgf : ∀ x ∈ wideCore c, ∀ v w : ℂ, g'.inner (oldMap c x) (planeDeriv (oldMap c) x v)
      (planeDeriv (oldMap c) x w) = g.inner x v w)
    {J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c V) g'
      (neckBasePath c χ J) := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  obtain ⟨hχs, hχz⟩ := contMDiff_torusFunction hc hχ hχ0
  refine isNearlySymmetricPathFor_splitPath (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hf hf' (isCompact_wideCore hc) (wideCore_subset c)
    (isCompact_torusCore c hc) (torusCore_subset_band c hc) hV
    (fun x hx => mem_of_notMem_wideCore hc hVc hx) hg hJ hχs (fun z => ?_) hχz hg' hgf
  rw [torusFunction]
  split_ifs
  exacts [hχI _, ⟨le_rfl, zero_le_one⟩]

end FurtherProofs.NeckTriangles

end
