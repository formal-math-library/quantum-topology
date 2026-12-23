/-
Weighted meridians of the axes of slabs act as a scalar.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.UnionIsotopy
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.System
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Sliding.Meridian

/-!
# Meridians of the axes of slabs

An invariant of the thin part off the axes of the slabs sees the weighted meridians of the axes
as a scalar when every graph can be moved into the chart of the core, where a loop round a slab
counts with the dimension of its colour. The moves stay off a neighbourhood of each point of an
axis, so a small meridian follows them; it then grows inside the slab to the loop.

## Main definitions

* `LatticeConjectures.Skein.slabShell`: the middle heights of a slab off its axis.

## Main results

* `LatticeConjectures.Skein.exists_cubeRing`: the small circle in a cube.
* `LatticeConjectures.Skein.IsCellSystem.isMeridianScalar`: the weighted meridians act as a
  scalar.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Filter RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph TensorCat
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The middle heights of a slab off its axis. -/
def slabShell : Set (ℝ × ℝ × ℝ) :=
  {q ∈ slabDom | |q.2.2| < 1 / 2 ∧ planarNorm q ≠ 0}

/-- The contraction of space is injective. -/
theorem injective_shrinkCube {ε : ℝ} (hε : ε ≠ 0) : Function.Injective (shrinkCube ε) :=
  fun x y h => by
    simp only [shrinkCube, Prod.mk.injEq] at h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa using mul_left_cancel₀ hε (add_left_cancel h.1)
    · simpa using mul_left_cancel₀ hε (add_left_cancel h.2.1)
    · simpa using mul_left_cancel₀ hε (add_left_cancel h.2.2)

/-- The derivative of the contraction of space. -/
theorem hasFDerivAt_shrinkCube (ε : ℝ) (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (shrinkCube ε) (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) x := by
  have e : shrinkCube ε = fun y : ℝ × ℝ × ℝ => ε • y + ((1 - ε) / 2) • (1, 1, 1) := by
    funext y
    simp only [shrinkCube, Prod.smul_mk, smul_eq_mul, mul_one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  rw [e]
  exact ((hasFDerivAt_id x).const_smul ε).add_const _

/-- The contraction of space keeps its orientation. -/
theorem det3_shrinkCube_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (shrinkCube ε) x (1, 0, 0)) (fderiv ℝ (shrinkCube ε) x (0, 1, 0))
      (fderiv ℝ (shrinkCube ε) x (0, 0, 1)) := by
  rw [(hasFDerivAt_shrinkCube ε x).fderiv]
  simp only [det3, smul_apply, ContinuousLinearMap.id_apply, Prod.smul_mk, smul_eq_mul, mul_one,
    mul_zero, sub_zero, zero_mul, sub_self, add_zero]
  positivity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **The small circle in a cube** is a graph: its points lie in the cube, off the vertical
middle line and near the centre. -/
theorem exists_cubeRing {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (c : C) :
    ∃ K : InManifold C o, K.figure =
        Figure.image I (β ∘ shrinkCube ε) (Diagram.roundAnnulus c true).figure ∧
      ∀ x ∈ K.support, ∃ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
        x = β y ∧ ¬(y.1 = 1 / 2 ∧ y.2.1 = 1 / 2) ∧ dist y (1 / 2, 1 / 2, 1 / 2) ≤ ε := by
  set D : Diagram (Boundary.empty : Boundary C) Boundary.empty := Diagram.roundAnnulus c true
  have hstrand : ∀ p ∈ D.support, shrinkCube ε p ∈ openCube ∧
      ¬((shrinkCube ε p).1 = 1 / 2 ∧ (shrinkCube ε p).2.1 = 1 / 2) ∧
        dist (shrinkCube ε p) (1 / 2, 1 / 2, 1 / 2) ≤ ε := by
    rw [Diagram.roundAnnulus_support]
    rintro _ ⟨s, rfl⟩
    obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6⟩ := roundStrand_mem_openCube s
    have key : ∀ t : ℝ, 0 < t → t < 1 → 1 / 2 + ε * (t - 1 / 2) ∈ Ioo (0 : ℝ) 1 ∧
        |1 / 2 + ε * (t - 1 / 2) - 1 / 2| ≤ ε := fun t ht ht' =>
      ⟨⟨by nlinarith [hε.1, hε.2], by nlinarith [hε.1, hε.2]⟩,
        abs_le.2 ⟨by nlinarith [hε.1, hε.2], by nlinarith [hε.1, hε.2]⟩⟩
    refine ⟨⟨⟨(key _ h1 h2).1, (key _ h3 h4).1⟩, (key _ h5 h6).1⟩, fun h => ?_, ?_⟩
    · simp only [shrinkCube, roundStrand, add_sub_cancel_left, add_eq_left, mul_eq_zero,
        hε.1.ne', false_or, one_div, inv_eq_zero, OfNat.ofNat_ne_zero] at h
      have := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
      rw [h.1, h.2] at this
      norm_num at this
    · simp only [Prod.dist_eq, Real.dist_eq]
      exact max_le (key _ h1 h2).2 (max_le (key _ h3 h4).2 (key _ h5 h6).2)
  have hψ : IsSpaceChart o β openCube :=
    ⟨(isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo |>.preimage
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)),
      hβ.1.contMDiffOn, hβ.2.2.mono (openCube_subset_interior_cube.trans interior_subset),
      fun p _ => hβ.2.1 p⟩
  have hS : (D.shape.move (shrinkCube ε)).IsLoose := D.isLoose_shape.move (contDiff_shrinkCube ε)
    (injective_shrinkCube hε.1.ne') (det3_shrinkCube_pos hε.1)
  obtain ⟨K, hK⟩ := exists_looseGraph hψ hS (by
    rw [shapePoints_move, shapePoints_shape]
    exact image_subset_iff.2 fun p hp => (hstrand p hp).1)
  refine ⟨K, ?_, fun x hx => ?_⟩
  · rw [hK, shapeFigure_move (shrinkCube ε) (fun r => (D.strand_contDiff r).differentiable
      (by simp)) fun r s _ => (contDiff_shrinkCube ε).differentiable (by simp) _,
      Figure.image_map (hβ.1.mdifferentiable (by simp))
        ((contDiff_shrinkCube ε).differentiable (by simp)), shapeFigure_shape]
  · rw [support_of_figure_eq hK, shapePoints_move, shapePoints_shape, image_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨h1, h2, h3⟩ := hstrand p hp
    exact ⟨_, interior_subset (openCube_subset_interior_cube h1), rfl, h2, h3⟩

variable [T2Space M] [CompleteSpace E] [BraidedCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {X : Type*} [AddCommGroup X] [Module k X] {g : InManifold C o → X}
  {D : Type*} [Finite D] [DecidableEq D] {V' E' F' P ι : Type*}
  {Γ : CombinatorialMapB D V' E' F'} {G : ThickGraph Γ}
  {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → M}
  {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M}

/-- **The weighted meridians of the axes act as a scalar.** The graphs `loop p i` are the loops
round the slab `p` coloured by `i`; `hreach` moves every graph into the core, `hloop` is the value
of a loop beside a graph of the core and `hring` moves a small circle about an axis to a loop
inside the slab, off the axis. -/
theorem IsCellSystem.isMeridianScalar [Fintype (SimpleClass C)]
    (hs : IsCellSystem o G tube Ω chart slab ball)
    (hg : IsRegionInvariant k θ (thinPart chart Ω slab \ slabAxes slab) g)
    (hreach : ∀ T : InManifold C o, T.support ⊆ thinPart chart Ω slab \ slabAxes slab →
      ∃ T₀, T₀.support ⊆ chart '' G.core ∧
        IsLooseIsotopic (thinPart chart Ω slab \ slabAxes slab) T T₀)
    (loop : P → SimpleClass C → Set (InManifold C o))
    (hloop : ∀ T₀ : InManifold C o, T₀.support ⊆ chart '' G.core → ∀ p i, ∀ L ∈ loop p i,
      g (unionGraph T₀ L) = ribbonScalarDim k θ i.out • g T₀)
    (hring : ∀ (p : P) (β : ℝ × ℝ × ℝ → M), IsOrientedCube o β →
      β (1 / 2, 1 / 2, 1 / 2) ∈ slab p '' {q ∈ slabDom | |q.2.2| < 1 / 2} →
      (∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
        β y ∈ slabAxes slab ↔ y.1 = 1 / 2 ∧ y.2.1 = 1 / 2) →
      ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (i : SimpleClass C) (K : InManifold C o),
        K.figure = Figure.image I (β ∘ shrinkCube ε) (Diagram.roundAnnulus i.out true).figure →
        ∃ L ∈ loop p i, IsLooseIsotopic (slab p '' slabShell) K L) :
    IsMeridianScalar k θ (thinPart chart Ω slab) (slabAxes slab) g := by
  intro β hβ hβW haxis T hT hd
  set c : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2) with hc
  have hcmem : c ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    simp only [hc, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
    norm_num
  have hy : β c ∈ slabAxes slab := (haxis c hcmem).2 ⟨rfl, rfl⟩
  obtain ⟨p, q, ⟨hq, hq0⟩, hqy⟩ := mem_iUnion.1 hy
  have hmid : |q.2.2| < 1 / 2 := by
    rcases hβW (mem_image_of_mem β hcmem) with h | h
    · exact absurd h (disjoint_left.1 (hs.slab_inner p)
        ⟨q, ⟨hq, (show planarNorm q = 0 from hq0).le.trans zero_le_one⟩, hqy⟩)
    · obtain ⟨p', q', ⟨hq', hw⟩, he⟩ := mem_iUnion.1 h
      obtain rfl : p' = p := by
        by_contra hne
        exact disjoint_left.1 (hs.slab_family.disjoint hne) (mem_image_of_mem _ hq')
          (he ▸ hqy ▸ mem_image_of_mem _ hq)
      obtain rfl := (hs.slab_family.isSpaceChart p').injOn hq' hq (he.trans hqy.symm)
      exact hw
  have hmem : β c ∈ slab p '' {q ∈ slabDom | |q.2.2| < 1 / 2} := ⟨q, ⟨hq, hmid⟩, hqy⟩
  obtain ⟨ε₁, hε₁, hring⟩ := hring p β hβ hmem haxis
  obtain ⟨T₀, hT₀, hiso⟩ := hreach T hT
  obtain ⟨N, hN, hNeq⟩ := hg.exists_nhds_map_unionGraph hiso (y := β c) fun h => h.2 hy
  have hopen : IsOpen {q ∈ slabDom | |q.2.2| < 1 / 2} :=
    isOpen_slabDom.inter (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const)
  have hslab := ((hs.slab_family.isSpaceChart p).mono hopen (sep_subset _ _)).inverse.1.mem_nhds
    hmem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hβ.1.continuous.continuousAt.preimage_mem_nhds (inter_mem hN hslab))
  refine ⟨min ε₁ (min (δ / 2) 1), lt_min hε₁ (lt_min (half_pos hδ) one_pos),
    fun ε hε T' hT' => ?_⟩
  have hsub : slab p '' slabShell ⊆ thinPart chart Ω slab \ slabAxes slab := by
    rintro _ ⟨z, ⟨hz, hzw, hz0⟩, rfl⟩
    refine ⟨Or.inr (mem_iUnion.2 ⟨p, z, ⟨hz, hzw⟩, rfl⟩), fun h => ?_⟩
    obtain ⟨p', z', ⟨hz', hz'0⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : p' = p := by
      by_contra hne
      exact disjoint_left.1 (hs.slab_family.disjoint hne) (mem_image_of_mem _ hz')
        (he ▸ mem_image_of_mem _ hz)
    obtain rfl := (hs.slab_family.isSpaceChart p').injOn hz' hz he
    exact hz0 hz'0
  have hcore : Disjoint (slab p '' slabShell) T₀.support :=
    ((hs.slab_disjoint_core p).mono_left (image_mono fun z hz => hz.1)).mono_right hT₀
  have hterm : ∀ i, g (T' i) = ribbonScalarDim k θ i.out • g T := fun i => by
    obtain ⟨K, hK, hKmem⟩ := exists_cubeRing hβ
      ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ i.out
    have hKN : ∀ x ∈ K.support, x ∈ N ∧ x ∈ slab p '' slabShell ∧ x ∈ β '' Icc 0 1 := fun x hx => by
      obtain ⟨y, hy', rfl, hne, hdist⟩ := hKmem x hx
      obtain ⟨hyN, z, ⟨hz, hzw⟩, hzy⟩ := hball (show y ∈ Metric.ball c δ from
        hdist.trans_lt ((hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
          (half_lt_self hδ)))
      refine ⟨hyN, ⟨z, ⟨hz, hzw, fun h0 => hne ((haxis y hy').1 ?_)⟩, hzy⟩,
        mem_image_of_mem β hy'⟩
      exact hzy ▸ mem_iUnion.2 ⟨p, z, ⟨hz, h0⟩, rfl⟩
    have hKU : K.support ⊆ thinPart chart Ω slab \ slabAxes slab := fun x hx =>
      hsub (hKN x hx).2.1
    have hTK : Disjoint T.support K.support :=
      hd.mono_right fun x hx => (hKN x hx).2.2
    have hTi : T' i = unionGraph T K :=
      InManifold.ext_figure (by rw [hT' i, figure_unionGraph hTK, hK])
    obtain ⟨L, hL, hKL⟩ := hring ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ i K hK
    rw [hTi, hNeq K (fun x hx => (hKN x hx).1) hKU,
      hg.map_unionGraph_right hKL hsub (hiso.support_subset_iff.1 hT) hcore
        (fun x hx => (hKN x hx).2.1), hloop T₀ hT₀ p i L hL, hg.map_isotopic hiso]
  simp only [hterm, smul_smul, Finset.sum_smul, sq]

end LatticeConjectures.Skein
