/-
Holomorphic discs of the disjoint union with the torus and of a long neck model.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelRegular
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.CrossRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckClasses

/-!
# Holomorphic discs of a long neck

The split path of the disjoint union is the product of the path with `i`.  So an old holomorphic
disc with the crossing added is carried by `Θ` to a holomorphic disc of the model; conversely a
holomorphic disc of the model with values in the image of `Θ` comes from one, as its point in the
torus stays in the neighbourhood of the cross, whose complement of the cross is connected and not
compact, and so is constant.

## Main results

* `FloerAnalysis.Stab.exists_crossingCoord_sum`: the coordinate at the crossing.
* `FloerAnalysis.Stab.IsNeckModel.isHolomorphicDisk_neckImage`: old discs give discs.
* `FloerAnalysis.Stab.IsNeckModel.exists_eq_neckImage`: confined discs come from old ones.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

/-! ### The cross -/

/-- The cross lies in its neighbourhoods. -/
theorem torusCircles_subset_crossNbhd {η : ℝ} (hη : 0 < η) :
    range torusLower ⊆ crossNbhd η ∧ range torusUpper ⊆ crossNbhd η := by
  constructor
  · rintro _ ⟨t, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, Circle.exp a = t := ⟨_, Circle.exp_arg t⟩
    exact ⟨⟨a, 0⟩, Or.inr (by simpa using hη), Prod.ext ha Circle.exp_zero⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, Circle.exp a = t := ⟨_, Circle.exp_arg t⟩
    exact ⟨⟨0, a⟩, Or.inl (by simpa using hη), Prod.ext Circle.exp_zero ha⟩

/-- A point of the circle other than the unit has its angle in `(0, 2π)`. -/
theorem exists_angle_Ioo {u : Circle} (hu : u ≠ 1) :
    ∃ a ∈ Ioo (0 : ℝ) (2 * Real.pi), Circle.exp a = u := by
  have hπ := Real.pi_pos
  have h0 : ((u : ℂ)).arg ≠ 0 := fun h => hu (by rw [← Circle.exp_arg u, h, Circle.exp_zero])
  rcases h0.lt_or_gt with h | h
  · refine ⟨(u : ℂ).arg + 2 * Real.pi,
      ⟨by linarith [Complex.neg_pi_lt_arg (u : ℂ)], by linarith⟩, ?_⟩
    rw [Circle.exp_add_two_pi, Circle.exp_arg]
  · exact ⟨_, ⟨h, by linarith [Complex.arg_le_pi (u : ℂ)]⟩, Circle.exp_arg u⟩

/-- An angle in `(0, 2π)` is not that of the unit. -/
theorem exp_ne_one_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (2 * Real.pi)) : Circle.exp a ≠ 1 := by
  rw [Ne, Circle.exp_eq_one]
  rintro ⟨m, rfl⟩
  have hπ := Real.pi_pos
  have h0 : (0 : ℝ) < m := by nlinarith [ha.1]
  have h1 : (m : ℝ) < 1 := by nlinarith [ha.2]
  have h0' : (0 : ℤ) < m := by exact_mod_cast h0
  have h1' : m < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- The part of the fundamental square within one of its boundary. -/
def crossFrame : Set ℂ :=
  ((Ioo 0 1 ×ℂ Ioo 0 (2 * Real.pi) ∪ Ioo 0 (2 * Real.pi) ×ℂ Ioo 0 1) ∪
    Ioo (2 * Real.pi - 1) (2 * Real.pi) ×ℂ Ioo 0 (2 * Real.pi)) ∪
      Ioo 0 (2 * Real.pi) ×ℂ Ioo (2 * Real.pi - 1) (2 * Real.pi)

/-- The neighbourhood of the cross without the cross is the image of the frame. -/
theorem crossNbhd_sdiff :
    crossNbhd 1 \ (range torusLower ∪ range torusUpper) = AngleTorus.proj '' crossFrame := by
  have hπ := Real.pi_gt_three
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    have hu : p.1 ≠ 1 := fun h => hn (Or.inr ⟨p.2, Prod.ext h.symm rfl⟩)
    have hv : p.2 ≠ 1 := fun h => hn (Or.inl ⟨p.1, Prod.ext rfl h.symm⟩)
    obtain ⟨a, ha, hau⟩ := exists_angle_Ioo hu
    obtain ⟨b, hb, hbv⟩ := exists_angle_Ioo hv
    have hw : AngleTorus.proj ⟨a, b⟩ = p := Prod.ext hau hbv
    refine ⟨⟨a, b⟩, ?_, hw⟩
    rw [← hw, proj_mem_crossNbhd_iff] at hp
    have key : ∀ x ∈ Ioo (0 : ℝ) (2 * Real.pi), ∀ j : ℤ, |x - 2 * Real.pi * j| < 1 →
        x < 1 ∨ 2 * Real.pi - 1 < x := by
      intro x hx j hj
      rw [abs_lt] at hj
      rcases le_or_gt j 0 with h | h
      · have : (j : ℝ) ≤ 0 := by exact_mod_cast h
        exact Or.inl (by nlinarith)
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h
        exact Or.inr (by nlinarith)
    simp only [crossFrame, mem_union, Complex.mem_reProdIm, mem_Ioo]
    rcases hp with ⟨j, hj⟩ | ⟨j, hj⟩
    · rcases key a ha j hj with h | h
      · exact Or.inl (Or.inl (Or.inl ⟨⟨ha.1, h⟩, hb⟩))
      · exact Or.inl (Or.inr ⟨⟨h, ha.2⟩, hb⟩)
    · rcases key b hb j hj with h | h
      · exact Or.inl (Or.inl (Or.inr ⟨ha, hb.1, h⟩))
      · exact Or.inr ⟨ha, h, hb.2⟩
  · rintro ⟨w, hw, rfl⟩
    simp only [crossFrame, mem_union, Complex.mem_reProdIm, mem_Ioo] at hw
    have hsq : w.re ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ w.im ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
      simp only [mem_Ioo]
      obtain ((⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨⟨h1, h2⟩, h3, h4⟩) |
        ⟨⟨h1, h2⟩, h3, h4⟩ := hw <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    refine ⟨proj_mem_crossNbhd_iff.2 ?_, ?_⟩
    · obtain ((⟨⟨h1, h2⟩, -⟩ | ⟨-, h1, h2⟩) | ⟨⟨h1, h2⟩, -⟩) | ⟨-, h1, h2⟩ := hw
      exacts [Or.inl ⟨0, by rw [abs_lt]; push_cast; constructor <;> linarith⟩,
        Or.inr ⟨0, by rw [abs_lt]; push_cast; constructor <;> linarith⟩,
        Or.inl ⟨1, by rw [abs_lt]; push_cast; constructor <;> linarith⟩,
        Or.inr ⟨1, by rw [abs_lt]; push_cast; constructor <;> linarith⟩]
    · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · exact exp_ne_one_of_mem_Ioo hsq.2 (congrArg Prod.snd ht).symm
      · exact exp_ne_one_of_mem_Ioo hsq.1 (congrArg Prod.fst ht).symm

/-- It is connected. -/
theorem isPreconnected_crossNbhd_sdiff :
    IsPreconnected (crossNbhd 1 \ (range torusLower ∪ range torusUpper)) := by
  have hπ := Real.pi_gt_three
  rw [crossNbhd_sdiff]
  refine IsPreconnected.image ?_ _ AngleTorus.continuous_proj.continuousOn
  have hconv : ∀ I K : Set ℝ, Convex ℝ I → Convex ℝ K → IsPreconnected (I ×ℂ K) := fun I K hI hK =>
    ((hI.linear_preimage Complex.reLm).inter (hK.linear_preimage Complex.imLm)).isPreconnected
  have hI : ∀ a b : ℝ, Convex ℝ (Ioo a b) := convex_Ioo
  refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_
    (IsPreconnected.union' ?_ (hconv _ _ (hI _ _) (hI _ _)) (hconv _ _ (hI _ _) (hI _ _)))
    (hconv _ _ (hI _ _) (hI _ _))) (hconv _ _ (hI _ _) (hI _ _))
  · refine ⟨⟨1 / 2, 2 * Real.pi - 1 / 2⟩, Or.inl (Or.inl ?_), ?_⟩ <;>
      simp only [Complex.mem_reProdIm, mem_Ioo] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine ⟨⟨2 * Real.pi - 1 / 2, 1 / 2⟩, Or.inr ?_, ?_⟩ <;>
      simp only [Complex.mem_reProdIm, mem_Ioo] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine ⟨⟨1 / 2, 1 / 2⟩, ?_, ?_⟩ <;>
      simp only [Complex.mem_reProdIm, mem_Ioo] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- It lies in no compact part of the neighbourhood: its closure has a point outside. -/
theorem not_subset_compact_crossNbhd {C : Set AngleTorus} (hC : C ⊆ crossNbhd 1)
    (hCc : IsCompact C) : ¬ crossNbhd 1 \ (range torusLower ∪ range torusUpper) ⊆ C := by
  intro hsub
  rw [crossNbhd_sdiff] at hsub
  have hπ := Real.pi_gt_three
  have hcl : (⟨1, Real.pi⟩ : ℂ) ∈ closure crossFrame := by
    refine closure_mono (subset_union_left.trans
      (subset_union_left.trans subset_union_left)) ?_
    rw [Complex.closure_reProdIm, closure_Ioo (zero_ne_one' ℝ), closure_Ioo Real.two_pi_pos.ne,
      Complex.mem_reProdIm, mem_Icc, mem_Icc]
    exact ⟨⟨zero_le_one, le_rfl⟩, by positivity, by linarith⟩
  have hmem := hC ((hCc.isClosed.closure_subset_iff.2 hsub)
    (image_closure_subset_closure_image AngleTorus.continuous_proj (mem_image_of_mem _ hcl)))
  rw [proj_mem_crossNbhd_iff] at hmem
  rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rw [abs_lt] at hj
  · rcases lt_trichotomy j 0 with h | rfl | h
    · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      nlinarith
    · simp at hj
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h
      nlinarith
  · rcases le_or_gt j 0 with h | h
    · have : (j : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h
      nlinarith

/-! ### The disjoint union -/

section Sum

variable (X : Type*) [TopologicalSpace X] [Nonempty X]

variable [ChartedSpace ℂ X] [RiemannSurface X]

omit [RiemannSurface X] in
/-- The piece of the surface is holomorphic both ways. -/
theorem contMDiffOn_sumOld :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (sumOld X) (sumOld X).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (sumOld X).symm (sumOld X).target := by
  refine ⟨(ContMDiff.inl (I := 𝓘(ℂ)) (M := X) (M' := AngleTorus)).contMDiffOn, ?_⟩
  refine ((ContMDiff.sumElim (I := 𝓘(ℂ)) (M := X) (M' := AngleTorus) contMDiff_id
    (contMDiff_const (c := Classical.arbitrary X))).contMDiffOn).congr fun z hz => ?_
  obtain ⟨x, rfl⟩ : z ∈ range Sum.inl := by
    rwa [sumOld, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hz
  exact (sumOld X).left_inv (mem_sumOld_source x)

variable {X} {d : ℕ} {J : ℝ → ∀ x : SymmetricProductSpace X d,
  TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The split path of the disjoint union is split along parts of the torus. -/
theorem isSplit_sumPath {W : Set (X ⊕ AngleTorus)} (hW : W ⊆ range Sum.inr) :
    Stab.IsSplit (sumOld X) W (fun s _ x => Scaling.scaleToI 1 (Scaling.modelMap (J s x)))
      (sumPath J) := fun s _ q hq v τ =>
  splitPath_apply (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X)
    (contMDiffOn_sumOld X).1 (contMDiffOn_sumOld X).2 (χ := fun _ => (1 : ℝ)) (J := J) s
    (x := q.1) (e := q.2) ((mem_splitChart_source _ _ _).2 ⟨hq.1, hW hq.2⟩) v τ

omit [Nonempty X] [RiemannSurface X] in
/-- A coordinate at the crossing of the torus in the disjoint union, inside the neighbourhood of
the cross, in which the circles are the axes. -/
theorem exists_crossingCoord_sum :
    ∃ φ, IsCrossingCoord φ (Sum.inr '' crossNbhd 1 : Set (X ⊕ AngleTorus))
      (Sum.inr '' range torusLower) (Sum.inr '' range torusUpper)
      (Sum.inr (AngleTorus.mk 1 1)) := by
  set e : OpenPartialHomeomorph AngleTorus (X ⊕ AngleTorus) :=
    (IsOpenEmbedding.inr (X := X) (Y := AngleTorus)).toOpenPartialHomeomorph Sum.inr with he
  set y₀ := AngleTorus.mk (1 : Circle) 1 with hy₀
  have hes : ∀ y : AngleTorus, y ∈ e.source := fun y => by
    rw [he, IsOpenEmbedding.toOpenPartialHomeomorph_source]; exact mem_univ y
  have hsymm : ∀ y : AngleTorus, e.symm (Sum.inr y) = y := fun y => e.left_inv (hes y)
  have hWo : IsOpen (Sum.inr '' crossNbhd 1 : Set (X ⊕ AngleTorus)) :=
    IsOpenEmbedding.inr.isOpenMap _ (isOpen_crossNbhd 1)
  have hinr : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (e.symm : X ⊕ AngleTorus → AngleTorus) e.target := by
    refine ((ContMDiff.sumElim (I := 𝓘(ℂ)) (M := X) (M' := AngleTorus)
      (contMDiff_const (c := y₀)) contMDiff_id).contMDiffOn).congr fun z hz => ?_
    obtain ⟨y, rfl⟩ : z ∈ range Sum.inr := by
      rwa [he, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hz
    exact hsymm y
  refine ⟨(e.symm.trans (chartAt ℂ y₀)).restrOpen _ hWo,
    { mem_source := ?_
      apply_self := ?_
      source_subset := fun p hp => hp.2
      contMDiffOn := ?_
      contMDiffOn_symm := ?_
      mem_left_iff := ?_
      mem_right_iff := ?_ }⟩
  · refine ⟨⟨e.map_source (hes y₀), ?_⟩,
      mem_image_of_mem _ ((torusCircles_subset_crossNbhd one_pos).1 ⟨1, rfl⟩)⟩
    show e.symm (Sum.inr y₀) ∈ (chartAt ℂ y₀).source
    rw [hsymm]
    exact mem_chart_source ℂ y₀
  · show chartAt ℂ y₀ (e.symm (Sum.inr y₀)) = 0
    rw [hsymm, hy₀, AngleTorus.chartAt_mk_apply]
    simp
  · exact (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := y₀)).comp
      (hinr.mono fun p hp => hp.1.1) fun p hp => hp.1.2
  · exact (ContMDiff.inr (I := 𝓘(ℂ)) (M := X) (M' := AngleTorus)).comp_contMDiffOn
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := y₀)).mono fun z hz => hz.1.1)
  all_goals
    rintro p ⟨-, ⟨y, -, rfl⟩⟩
    obtain ⟨u, v, rfl⟩ : ∃ u v, AngleTorus.mk u v = y := ⟨y.1, y.2, rfl⟩
  · show _ ↔ (chartAt ℂ y₀ (e.symm (Sum.inr (AngleTorus.mk u v)))).im = 0
    rw [hsymm, hy₀, AngleTorus.chartAt_mk_apply]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add, arg_div_one_eq_zero_iff,
      Sum.inr_injective.mem_set_image]
    exact ⟨fun ⟨t, ht⟩ => (congrArg Prod.snd ht).symm, fun h => ⟨u, h ▸ rfl⟩⟩
  · show _ ↔ (chartAt ℂ y₀ (e.symm (Sum.inr (AngleTorus.mk u v)))).re = 0
    rw [hsymm, hy₀, AngleTorus.chartAt_mk_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, sub_self, arg_div_one_eq_zero_iff,
      Sum.inr_injective.mem_set_image]
    exact ⟨fun ⟨t, ht⟩ => (congrArg Prod.fst ht).symm, fun h => ⟨v, h ▸ rfl⟩⟩

end Sum

/-- The path of the data on the tuples with a point in the torus. -/
theorem scaleToI_one_of_isPath {D : PointedDiagram} {A : AnalyticData D}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace D.Surface D.d) :
    Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x := by
  obtain ⟨J₀, ⟨-, -, -, hVd, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => hJ.1.1 s hs x v)
    (isUnit_scaling hVd hg hJ hs (t := 1) ⟨zero_le_one, le_rfl⟩ x).1

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J}
  {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)

include hM

/-- A map between pieces that intertwines the paths carries holomorphic discs to holomorphic
discs, and back. -/
theorem IsNeckModel.isHolomorphicDisk_iff
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))}
    (hw : ∀ z, w z ∈ Θ.source)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : ∀ z, u z = Θ (w z)) :
    IsHolomorphicDisk 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J' u ↔
      IsHolomorphicDisk 𝓘(ℝ, Fin (D.d + 1) → ℂ) (sumPath J) w := by
  have hmem : ∀ z, diskExtension w z ∈ Θ.source := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact hw _
  have hext : diskExtension u = fun z => Θ (diskExtension w z) := by
    funext z
    simp only [diskExtension]
    split_ifs <;> exact hu _
  have hd : Θ.MDifferentiable 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) :=
    ⟨hM.contMDiffOn.mdifferentiableOn (by simp), hM.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ (diskExtension u) (ball 0 1) ↔
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ (diskExtension w) (ball 0 1) := by
    rw [hext]
    refine ⟨fun h => ?_, fun h => hM.contMDiffOn.comp h fun z _ => hmem z⟩
    exact (hM.contMDiffOn_symm.comp h fun z _ => Θ.map_source (hmem z)).congr fun z _ =>
      (Θ.left_inv (hmem z)).symm
  have hder : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ (diskExtension w) (ball 0 1) →
      ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) (diskExtension u) z v =
        mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ (diskExtension w z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) (diskExtension w) z v) := fun z hz h v => by
    rw [hext]
    exact DFunLike.congr_fun (mfderiv_comp z (hd.mdifferentiableAt (hmem z))
      (((h z hz).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))) v
  have hJ' : ∀ z ∈ ball (0 : ℂ) 1, ∀ {e e' : Fin (D.d + 1) → ℂ}, e = e' →
      J' (stripCoordinate z) (diskExtension u z) e =
        J' (stripCoordinate z) (Θ (diskExtension w z)) e' := fun z _ e e' he =>
    congrArg₂ (fun (p : SymmetricProductSpace (ModelSurface c) (D.d + 1))
      (v : Fin (D.d + 1) → ℂ) => J' (stripCoordinate z) p v) (congrFun hext z) he
  refine ⟨fun h => ⟨hsm.1 h.1, fun z hz => ?_⟩, fun h => ⟨hsm.2 h.1, fun z hz => ?_⟩⟩
  · have hi := hM.intertwines _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ (hmem z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) (diskExtension w) z (1 : ℂ))
    refine (hd.mfderiv_injective (hmem z)) ((hder z hz (hsm.1 h.1) _).symm.trans ?_)
    exact (h.2 z hz).trans ((hJ' z hz (hder z hz (hsm.1 h.1) _)).trans hi.symm)
  · have hi := hM.intertwines _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ (hmem z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) (diskExtension w) z (1 : ℂ))
    exact (hder z hz h.1 _).trans ((congrArg _ (h.2 z hz)).trans
      (hi.trans (hJ' z hz (hder z hz h.1 _)).symm))

/-- **An old holomorphic disc gives one of the model.** -/
theorem IsNeckModel.isHolomorphicDisk_neckImage
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J v) :
    IsHolomorphicDisk 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J' (neckImage Θ v) := by
  refine (hM.isHolomorphicDisk_iff (w := crossDisc v) (fun z => ?_) fun z => ?_).2 ?_
  · rw [crossDisc_apply]; exact hv z
  · rw [crossDisc_apply]; exact neckImage_apply hv z
  exact isHolomorphicDisk_glueDisk (contMDiffOn_sumOld _).1 (contMDiffOn_sumOld _).2
    (isSplit_sumPath (W := range Sum.inr) Subset.rfl) ⟨_, rfl⟩
    (fun s hs x _ => scaleToI_one_of_isPath S.good.1 hs x) (fun _ _ _ => mem_sumOld_source _) hol

/-- **A confined disc comes from an old one.** -/
theorem IsNeckModel.exists_eq_neckImage {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : IsWhitneyDisk (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J' u)
    (hmem : ∀ z, u z ∈ Θ.target)
    (hgx : sumTuple x.1 (AngleTorus.mk 1 1) ∈ Θ.source)
    (hgy : sumTuple y.1 (AngleTorus.mk 1 1) ∈ Θ.source) :
    ∃ v, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J v ∧
      (∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source) ∧ neckImage Θ v = u := by
  let w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1)) :=
    ⟨fun z => Θ.symm (u z), Θ.continuousOn_symm.comp_continuous u.continuous hmem⟩
  have hw : ∀ z, w z ∈ Θ.source := fun z => Θ.map_target (hmem z)
  have huw : ∀ z, u z = Θ (w z) := fun z => (Θ.right_inv (hmem z)).symm
  have hcorner : ∀ {z : closedBall (0 : ℂ) 1} {g : D.Generator},
      sumTuple g.1 (AngleTorus.mk 1 1) ∈ Θ.source → u z = (modelGenerator hc hdis g).1 →
      w z = sumTuple g.1 (AngleTorus.mk 1 1) := fun {z g} hg h => by
    show Θ.symm (u z) = _
    rw [h, ← hM.map_generator g]
    exact Θ.left_inv hg
  have htor : ∀ {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus},
      sumCurves D γ δ = Fin.cons (Sum.inr '' range δ)
        fun i => sumOld D.Surface '' (range ∘ γ) i := rfl
  have hW : IsWhitneyDisk
      (torus (Fin.cons (Sum.inr '' range torusLower)
        fun i => sumOld D.Surface '' (range ∘ D.lower) i))
      (torus (Fin.cons (Sum.inr '' range torusUpper)
        fun i => sumOld D.Surface '' (range ∘ D.upper) i))
      (gluePoint (sumOld D.Surface) (x.1, Sum.inr (AngleTorus.mk 1 1)))
      (gluePoint (sumOld D.Surface) (y.1, Sum.inr (AngleTorus.mk 1 1))) w := by
    refine ⟨fun z hz => hcorner hgx (hu.1 z hz), fun z hz => hcorner hgy (hu.2.1 z hz),
      fun z hz hre => ?_, fun z hz hre => ?_⟩ <;> rw [← htor]
    · exact (hM.lower_iff _ (hw z)).1 (huw z ▸ hu.2.2.1 z hz hre)
    · exact (hM.upper_iff _ (hw z)).1 (huw z ▸ hu.2.2.2 z hz hre)
  have hcirc := torusCircles_subset_crossNbhd (η := 1) one_pos
  obtain ⟨v, -, hglue, hvW, hvol⟩ := exists_eq_glueDisk (W := Sum.inr '' crossNbhd 1)
    (c := Sum.inr (AngleTorus.mk 1 1)) (J := J) (a := range ∘ D.lower) (b := range ∘ D.upper)
    (contMDiffOn_sumOld _).1 (contMDiffOn_sumOld _).2 (isSplit_sumPath (image_subset_range _ _))
    (fun s hs x _ => scaleToI_one_of_isPath S.good.1 hs x)
    ((disjoint_sumOld _).mono_right (image_subset_range _ _))
    (IsOpenEmbedding.inr.isOpenMap _ (isOpen_crossNbhd 1))
    (image_mono hcirc.1) (image_mono hcirc.2) ⟨_, ⟨1, rfl⟩, rfl⟩
    (fun _ _ _ => mem_sumOld_source _) (fun _ _ _ => mem_sumOld_source _)
    (by
      rw [← image_union]
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨e, -, rfl⟩ := interior_subset hp
      refine (interior_torusCircles ▸ interior_maximal (s := range torusLower ∪ range torusUpper)
        (fun q hq => ?_) (isOpen_interior.preimage continuous_inr) hp : e ∈ (∅ : Set AngleTorus))
      exact Sum.inr_injective.mem_set_image.1 (interior_subset hq))
    (by
      rw [← image_union, ← image_sdiff Sum.inr_injective]
      exact isPreconnected_crossNbhd_sdiff.image _ continuous_inr.continuousOn)
    (fun C hC hCc hsub => by
      refine not_subset_compact_crossNbhd (C := Sum.inr ⁻¹' C) (fun e he => ?_)
        (IsClosedEmbedding.inr.isCompact_preimage hCc) fun e he => ?_
      · exact Sum.inr_injective.mem_set_image.1 (hC he)
      · exact hsub ⟨mem_image_of_mem _ he.1, by
          rw [← image_union, Sum.inr_injective.mem_set_image]; exact he.2⟩)
    x.2.1 y.2.1 hW ((hM.isHolomorphicDisk_iff hw huw).1 hol) (fun z p hp => by
      obtain ⟨s, e, he, hse⟩ := hM.source_subset _ (hw z)
      rw [hse, sumTuple, points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at hp
      rcases hp with rfl | ⟨a, -, rfl⟩
      exacts [Or.inr (mem_image_of_mem _ he), Or.inl ((sumOld _).map_source (mem_sumOld_source a))])
  have hv : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source := fun z => by
    rw [← crossDisc_apply, show crossDisc v = w from hglue]
    exact hw z
  refine ⟨v, hvW, hvol, hv, ContinuousMap.ext fun z => ?_⟩
  rw [neckImage_apply hv, ← crossDisc_apply, show crossDisc v = w from hglue]
  exact (huw z).symm

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
