/-
Surfaces with one marked point below upright boxes in a cylinder.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Extended
import Canon.Lemmas.FurtherTheory.GraphHQFT.SeamGraph

/-!
# Surfaces with one marked point

A surface with one marked point, framed like the upright boxes over this point in the cylinder over
the surface.  The map of the surface extends over the marked point, and the colours are lines.

## Main definitions

* `FurtherTheory.GraphHQFT.pinned`: a surface with one marked point.
* `FurtherTheory.GraphHQFT.pin`: the one that is framed like the boxes.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)
open Manifold.ProdOverHalfSpace (toProd)

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}

variable (i) in
/-- The direction in which the boxes over the square `i` are framed. -/
def framing : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun z => i (1 / 2, z)) 0 1

theorem half_mem_box : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- A smooth map of space is smooth along the framing. -/
theorem hasMFDerivAt_rise {W : HQFT.Cobordism.{0} 2} {f : ℝ × ℝ × ℝ → W.W} {s t : ℝ}
    {D : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (s, t, 0) D) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => f (s, t, z)) 0
      (D.comp ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (.id ℝ ℝ)))) :=
  HasMFDerivAt.comp (g := f) (f := fun z : ℝ => (s, t, z)) 0 h
    ((hasFDerivAt_const s (0 : ℝ)).prodMk ((hasFDerivAt_const t (0 : ℝ)).prodMk
      (hasFDerivAt_id (0 : ℝ)))).hasMFDerivAt

/-- The lines of a box along the framing are smooth and regular. -/
theorem IsThick.exists_hasMFDerivAt
    (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)), D 1 ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun z => upright M i (1 / 2, t, z)) 0 D := by
  obtain ⟨U, hU, hb, hs, -, h⟩ := hi
  have hm : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ interior (within univ) :=
    mem_interior_within ⟨fun _ => ht.1.le, fun _ => ht.2.le⟩ fun e _ => by
      cases e
      exacts [ht.1.ne', ht.2.ne]
  have hn : U ∩ within univ ∈ nhds ((1 / 2, t, 0) : ℝ × ℝ × ℝ) :=
    Filter.inter_mem (hU.mem_nhds (hb ⟨by norm_num, Ioo_subset_Icc_self ht, by norm_num⟩))
      (mem_interior_iff_mem_nhds.1 hm)
  refine ⟨_, fun h₀ => ?_, hasMFDerivAt_rise (W := M.cylinderCobordism.toCobordism)
    ((hs.contMDiffAt hn).mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hinj := (h _ (mem_of_mem_nhds hn)).1
  rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hm)] at hinj
  exact one_ne_zero (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hinj (h₀.trans (map_zero _).symm)))

variable (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))

include hi in
theorem mdifferentiableAt_line : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun z : ℝ => i (1 / 2, z)) 0 := by
  obtain ⟨D, -, hD⟩ := hi.exists_hasMFDerivAt (t := 1 / 2) (by norm_num)
  have h := (Manifold.ProdOverHalfSpace.hasMFDerivAt_toProd (m := 2)
    (P := unitInterval × M.M) (upright M i (1 / 2, 1 / 2, 0))).mdifferentiableAt
  exact MDifferentiableAt.comp (f := fun z : ℝ => upright M i (1 / 2, 1 / 2, z)) 0
    (mdifferentiableAt_snd.comp _ h) hD.mdifferentiableAt

include hi in
theorem velocity_slice (t : Icc (0 : ℝ) 1) :
    velocity (W := M.cylinderCobordism.toCobordism) (fun z => M.slice t (i (1 / 2, z))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (M.slice t) (i (1 / 2, 0)) (framing i) :=
  congrArg (· 1) (mfderiv_comp (0 : ℝ) ((M.contMDiff_slice t _).mdifferentiableAt (by simp))
    (mdifferentiableAt_line hi))

include hi in
theorem framing_ne_zero : framing i ≠ 0 := fun h₀ => by
  obtain ⟨D, hD₀, hD⟩ := hi.exists_hasMFDerivAt (t := 1 / 2) (by norm_num)
  refine hD₀ ?_
  let t : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one (1 / 2)
  exact (congrArg (· 1) hD.mfderiv).symm.trans ((velocity_slice hi t).trans
    ((congrArg _ h₀).trans (map_zero (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (M.slice t) (i (1 / 2, 0))))))

theorem third_half (z : ℝ) : third i (1 / 2, z) = i (1 / 2, z) :=
  congrArg (fun s => i (s, z)) (show (1 / 3 + 1 / 3 * (1 / 2) : ℝ) = 1 / 2 by norm_num)

variable (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)

include h in
theorem notMem_basepoints : i (1 / 2, 0) ∉ M.basepoints := fun h' =>
  h false (.inl ⟨_, h', congrArg (fun t => M.slice t _) (projIcc_left _).symm⟩)

variable {X : Type*} [TopologicalSpace X] {x : X} {G A : Type} [CommGroup G] [CommGroup A]
  (φ : FundamentalGroup.Concat X x ≃* G) (a : A) (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x)

/-- The surface with the map `f` and one marked point of the direction `v` and the sign `s`,
coloured by a line. -/
def pinned {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (s : Bool) :
    ColouredSurface (lines (1 : A →* G)) φ where
  toPointedClosedManifold := M.toPointedClosedManifold
  marks := {i (1 / 2, 0)}
  finite_marks := finite_singleton _
  disjoint_marks := disjoint_singleton_left.2 (notMem_basepoints h)
  direction _ := rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) v hv
  sign _ := s
  mapClass := .mk ⟨f.comp ⟨Subtype.val, continuous_subtype_val⟩, fun _ hm => hf _ hm⟩
  colour _ := ⟨a⟩
  colour_mem _ _ hμ := (MarkedSurface.elem_eq_one φ ⟨_, rfl⟩ f (fun _ => rfl) hμ).symm
  iso _ _ _ _ _ _ := PointedSkel.scalarIso rfl 1
  iso_refl _ _ _ := by
    ext
    exact PointedSkel.hom_ext (lines_unitIso_inv_val _ _).symm
  iso_trans := by
    intros
    ext
    exact PointedSkel.hom_ext (show (1 : ℚ) = 1 * (1 * 1) by norm_num)

/-- The surface with one marked point of sign `+`, framed like the upright boxes over it. -/
def pin : ColouredSurface (lines (1 : A →* G)) φ :=
  pinned h φ a f hf (framing_ne_zero hi) true

/-- The direction of the marked point is that of the framing. -/
theorem sameRay_framing (t : Icc (0 : ℝ) 1) {c : ℝ → M.cylinderCobordism.W}
    (hc : ∀ z, c z = M.slice t (i (1 / 2, z))) :
    SameRay ℝ (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (M.slice t) (i (1 / 2, 0))
      (rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (framing i)
        (framing_ne_zero hi)).someVector)
      (velocity (W := M.cylinderCobordism.toCobordism) c) := by
  obtain rfl : c = _ := funext hc
  rw [velocity_slice hi t]
  refine SameRay.map (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (M.slice t) (i (1 / 2, 0))).toLinearMap ?_
  exact (ray_eq_iff _ _).1 (Module.Ray.someVector_ray _)

/-- The points of a vertical arc. -/
theorem slice_mem_column {t : Icc (0 : ℝ) 1} {m : M.M} :
    (M.slice t m : M.cylinderCobordism.W) ∈
      (column (isThick_third hi) (third_notMem h)).support ↔ m ∈ ({i (1 / 2, 0)} : Set M.M) := by
  refine ⟨fun hm => by_contra fun h' => slice_notMem_support hi h h' t hm, ?_⟩
  rintro rfl
  exact .inr (mem_iUnion.2 ⟨(0 : Fin 1), (1 / 2, t, 0), ⟨rfl, t.2, rfl⟩,
    upright_eq (w := M.slice t (i (1 / 2, 0))) rfl
      (show (1 / 3 + 1 / 3 * (1 / 2) : ℝ) = 1 / 2 by norm_num) rfl⟩)

/-- The points of a vertical arc with a coupon on the boundary. -/
theorem slice_mem_seam {t : Icc (0 : ℝ) 1} (ht : t = ⊥ ∨ t = ⊤) {m : M.M} :
    (M.slice t m : M.cylinderCobordism.W) ∈ (seam hi h).support ↔
      m ∈ ({i (1 / 2, 0)} : Set M.M) := by
  refine ⟨?_, fun hm => mem_support_seam hi h hm⟩
  rintro (hw | hw)
  · obtain ⟨c, ⟨s, t', z⟩, ⟨-, ht', -⟩, hp⟩ := mem_iUnion.1 hw
    have h₀ : (projIcc 0 1 zero_le_one (5 / 12 + 1 / 6 * t') : Icc (0 : ℝ) 1) = t :=
      congrArg (fun w => (pair (M := M) w).1) hp
    have h₁ : (5 / 12 + 1 / 6 * t' : ℝ) = t := by
      rw [← h₀, projIcc_of_mem _ ⟨by linarith [ht'.1], by linarith [ht'.2]⟩]
    rcases ht with rfl | rfl
    · exact absurd h₁ (ne_of_gt (show (0 : ℝ) < _ by linarith [ht'.1]))
    · exact absurd h₁ (ne_of_lt (show _ < (1 : ℝ) by linarith [ht'.2]))
  · obtain ⟨r, ⟨s, t', z⟩, ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩, hp⟩ := mem_iUnion.1 hw
    exact (congrArg (fun w => (pair (M := M) w).2) hp).symm.trans (third_half 0)

end FurtherTheory.GraphHQFT
