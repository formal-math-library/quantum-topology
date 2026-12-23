/-
Extension of invariants across the axes of slabs.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.Axes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Events

/-!
# Extension across the axes of slabs

The axis of a slab is the axis of a tube round it, the image of all space in the slab. So an
invariant of the thin part off the axes that is unchanged by passages extends to the thin part.

## Main definitions

* `LatticeConjectures.Skein.slabSquash`: space squashed into a box round the axis of the slab.

## Main results

* `LatticeConjectures.Skein.IsCellSystem.exists_extension_thinPart`: the extension.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open LatticeConjectures.Removal (IsPassage exists_isRegionInvariant_extension)
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- Space squashed into the box of half width `1` round the axis of the slab. -/
def slabSquash (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 : ℝ) • squashSpace 1 x - (1, 1, 1)

/-- The squash into the slab is smooth. -/
theorem contDiff_slabSquash : ContDiff ℝ ∞ slabSquash :=
  ((contDiff_squash 1).const_smul (2 : ℝ)).sub contDiff_const

/-- The squash into the slab is injective. -/
theorem injective_slabSquash : Function.Injective slabSquash := fun x y h => by
  have h' := strictMono_squashCoord (right_mem_Icc.2 (zero_le_one' ℝ))
  simp only [slabSquash, squashSpace, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk,
    Prod.mk.injEq] at h
  exact Prod.ext (h'.injective (by linarith [h.1])) (Prod.ext (h'.injective (by linarith [h.2.1]))
    (h'.injective (by linarith [h.2.2])))

/-- The squash into the slab keeps the orientation. -/
theorem det3_slabSquash_pos (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ slabSquash x (1, 0, 0)) (fderiv ℝ slabSquash x (0, 1, 0))
      (fderiv ℝ slabSquash x (0, 0, 1)) := by
  have h := (fderiv_squashSpace (right_mem_Icc.2 (zero_le_one' ℝ)) x).1
  have e : fderiv ℝ slabSquash x = (2 : ℝ) • fderiv ℝ (squashSpace 1) x := by
    unfold slabSquash
    rw [fderiv_sub_const, fderiv_fun_const_smul ((contDiff_squash 1).differentiable (by simp) x)]
  rw [e]
  simp only [_root_.smul_apply]
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
  nlinarith

/-- The squash into the slab lands in the slab. -/
theorem slabSquash_mem (x : ℝ × ℝ × ℝ) : slabSquash x ∈ slabDom := by
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6⟩ :=
    squashSpace_mem_openCube (right_mem_Icc.2 (zero_le_one' ℝ)) (x := x) (.inr rfl)
  simp only [slabSquash, squashSpace, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · simp only [squashSpace] at h1 h2 h3 h4
    rw [planarNorm, Real.sqrt_lt' (by norm_num)]
    nlinarith
  · simp only [squashSpace] at h5 h6
    linarith
  · simp only [squashSpace] at h5 h6
    linarith

/-- The squash carries the vertical axis onto the axis of the slab. -/
theorem range_slabSquash_axis :
    range (fun z : ℝ => slabSquash (0, 0, z)) = slabDom ∩ {q | planarNorm q = 0} := by
  have hmid : squashCoord 1 0 = 1 / 2 := by simp [squashCoord]
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨slabSquash_mem _, (planarNorm_eq_zero_iff _).2 ?_⟩
    simp only [slabSquash, squashSpace, hmid, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
    norm_num
  · rintro ⟨hq, h0⟩
    obtain ⟨hx, hy⟩ := (planarNorm_eq_zero_iff q).1 h0
    obtain ⟨h1, h2⟩ : -1 < q.2.2 ∧ q.2.2 < 1 := hq.2
    refine ⟨Real.tan (Real.pi * q.2.2 / 2), ?_⟩
    simp only [slabSquash, squashSpace, hmid, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
    refine Prod.ext (by simp [hx]) (Prod.ext (by simp [hy]) ?_)
    have hpi := Real.pi_pos
    simp only [squashCoord, Real.arctan_tan (x := Real.pi * q.2.2 / 2) (by nlinarith)
      (by nlinarith)]
    field_simp
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {X : Type*} [AddCommGroup X] [Module k X]
  {D : Type*} [Finite D] [DecidableEq D] {V' E' F' P ι : Type*}
  {Γ : CombinatorialMapB D V' E' F'} {G : ThickGraph Γ}
  {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → M}
  {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M} {g : InManifold C o → X}

/-- **Extension across the axes of the slabs.** -/
theorem IsCellSystem.exists_extension_thinPart [Finite P]
    (hs : IsCellSystem o G tube Ω chart slab ball)
    (hg : IsRegionInvariant k θ (thinPart chart Ω slab \ slabAxes slab) g)
    (hpass : ∀ T T', IsPassage (thinPart chart Ω slab) (slabAxes slab) T T' → g T = g T') :
    ∃ F : InManifold C o → X, IsRegionInvariant k θ (thinPart chart Ω slab) F ∧
      ∀ T, T.support ⊆ thinPart chart Ω slab \ slabAxes slab → F T = g T := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  have hchart : ∀ p, IsSpaceChart o (slab p) slabDom := hs.slab_family.isSpaceChart
  refine exists_isRegionInvariant_extension (σ := fun j x => slab (e.symm j) (slabSquash x))
    hs.isOpen_thinPart hs.isOpen_thinPart_diff_slabAxes (fun j => ?_) (fun i j hij => ?_) ?_
    hg hpass
  · exact ⟨isOpen_univ, (hchart _).contMDiffOn.comp contDiff_slabSquash.contMDiff.contMDiffOn
      fun x _ => slabSquash_mem x,
      fun x _ y _ h =>
        injective_slabSquash ((hchart _).injOn (slabSquash_mem x) (slabSquash_mem y) h),
      fun x _ => ((hchart _).preservesAt _ (slabSquash_mem x)).comp
        (preservesAt_space_of_det3_pos (det3_slabSquash_pos x))
        ((hchart _).mdifferentiableAt (slabSquash_mem x))
        (contDiff_slabSquash.differentiable (by simp) x).mdifferentiableAt⟩
  · refine (hs.slab_family.disjoint (e.symm.injective.ne hij)).mono ?_ ?_ <;>
      exact range_subset_iff.2 fun x => mem_image_of_mem _ (slabSquash_mem x)
  · simp only [slabAxes]
    rw [← e.symm.surjective.iUnion_comp fun p => slab p '' (slabDom ∩ {q | planarNorm q = 0})]
    refine iUnion_congr fun j => ?_
    rw [← range_slabSquash_axis, ← range_comp, Function.comp_def]

end LatticeConjectures.Skein
