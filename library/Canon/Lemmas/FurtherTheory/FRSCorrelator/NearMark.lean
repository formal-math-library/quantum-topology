/-
Framings of graphs in connecting manifolds.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.FusionFieldTheory.Closed.TangentContinuity

/-!
# Framings in the connecting manifold

Near a boundary insertion with positive germ the ribbon of a graph in the connecting manifold is
framed towards the side `t > 0`, as its marked point on the double is.  The networks of the
construction have vertical framing, so they fit only one way up.  The file does not use the
cobordisms of the construction, so that it can be read next to wrong variants of their definition.

## Main results

* `FurtherTheory.FRSCorrelator.framing_of_isFRS`: the framing of a network.
* `FurtherTheory.FRSCorrelator.exists_framing_pos`: the framing of a graph near the double.
-/

open CategoryTheory MonoidalCategory MonObj Set DGGPR BordismB RibbonGraphB Manifold Filter
open DefectTQFT DefectTQFT.FRS
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

/-- The framings of a ribbon graph are known up to multiples of the velocity. -/
theorem add_velocity_mem_figure {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph W)
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ T.figure.1) :
    (⟨z.1, z.2.1, z.2.2.1 + z.2.1, z.2.2.2⟩ : Σ x : W.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈ T.figure.1 := by
  obtain ⟨h, w, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hc, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
  refine (T.mem_figure_fst_iff _).2 ⟨h, _,
    ⟨r, s, hs, a, ha, b, hb, c + a * outward (T.diagram.graph.dir r), rfl⟩, hc, ?_⟩
  rw [add_smul, ← add_assoc]
  exact congrArg (fun v => (⟨_, _, v, _⟩ : Σ x : W.carrier,
    TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) (map_add (mfderiv _ _ _ _) _ _)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

omit [RightRigidCategory C] in
/-- The height of a velocity is the velocity of the height. -/
theorem mfderiv_snd_apply {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {f : Y → X.carrier × ℝ} {y : Y}
    (hf : MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f y)
    (v : TangentSpace (𝓡∂ (2 + 1)) y) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun z => (f z).2) y v : ℝ) =
      (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f y v : EuclideanSpace ℝ (Fin 2) × ℝ).2 :=
  DFunLike.congr_fun ((hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (f y)).comp y
    hf.hasMFDerivAt).mfderiv v

omit [RightRigidCategory C] in
/-- A ribbon of the slice has horizontal velocities. -/
theorem curveVelocity_snd_of_slice {f : ℝ → X.carrier × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, (f s).2 = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (curveVelocity f s).2 = 0 := by
  have h1 := ((hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (f s)).comp_hasMFDerivWithinAt s
    ((hf s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
  have h2 := (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) (Icc 0 1)
    s).congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin h0) (h0 s hs)
  have hu := ((uniqueDiffOn_Icc (zero_lt_one' ℝ)) s hs).uniqueMDiffWithinAt
  exact DFunLike.congr_fun (hu.eq h1 h2) (1 : ℝ)

/-- **Framings of planar networks**: without bulk insertions and with positive germs only the
ribbons inside the region run in the slice, with vertical framing. -/
theorem framing_of_isFRS [IsEmpty X.Bulk] {N : Network X} (hN : N.IsFRS D)
    (hpos : ∀ b, IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b))
    {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hin : (N.strand r s).2 ^ 2 < D.height (N.strand r s).1) :
    (N.strand r s).2 = 0 ∧ (curveVelocity (N.strand r) s).2 = 0 ∧ N.framing r s = (0, 1) := by
  have hp : N.IsPlanar r := fun p => isEmptyElim p
  have hflat := (hN.2.1.1 r hp).1
  refine ⟨hflat s hs, curveVelocity_snd_of_slice (N.strand_contMDiffOn r) hflat hs, ?_⟩
  have hatt : ∀ e c top, (r, e) ∈ N.graph.legs c top → N.framing r (level e) = (0, 1) :=
    fun e c top hm => by
      obtain ⟨xs, -, -, hF⟩ := N.legs_attached c top
      obtain ⟨i, hi, hg⟩ := List.getElem_of_mem hm
      have := hF.get hi (hF.length_eq ▸ hi)
      simp only [List.get_eq_getElem, hg] at this
      exact this.2.2
  have hend : ∀ e, ¬ N.graph.IsFree (r, e) → N.framing r (level e) = (0, 1) := fun e hfree => by
    simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hfree
    obtain ⟨c, top, hm⟩ := hfree
    exact hatt e c top hm
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · refine hend false fun hfree => ?_
    obtain ⟨-, ⟨p, -⟩ | ⟨b, hb⟩⟩ := (hN.1.2.2.2.2.2 r false).1 hfree
    · exact isEmptyElim p
    · rw [(hN.2.1.2.2.1 b r hb).1,
        (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)] at hin
      exact absurd hin (by norm_num)
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · exact hend true fun hfree => absurd ((hN.1.2.2.2.2.2 r true).1 hfree).1 (by simp)
  · exact hN.2.1.2.1 r hp (fun b _ => hpos b) s ⟨h0, h1⟩

/-- **The framing near a boundary field**: in a connecting manifold some ribbon has a framing that
points to the side `t > 0` if there is a boundary insertion with positive germ. -/
theorem exists_framing_pos (he : D.IsConnectingManifold W e)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) W) (b : X.Bdry)
    (hb : IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) :
    ∃ z ∈ T.figure.1, 0 < (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1 :
      EuclideanSpace ℝ (Fin 2) × ℝ).2 := by
  obtain ⟨m, hm, -, -, -, -, hpos, -⟩ := D.marks_bdry b
  obtain ⟨ε, hε, -, hfig, -⟩ := T.exists_isStraightBelow_outCollar
  let J : ℝ → D.surface.surface.carrier → ℝ := fun s y =>
    (e (W.outCollar (halfLineMk (s ^ 2), y))).2
  have hsq : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ fun s : ℝ => halfLineMk (s ^ 2) := fun s => by
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine ((by fun_prop : ContDiff ℝ ∞ fun s : ℝ => s ^ 2).contMDiff s).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    exact halfLineCoord_mk_of_nonneg (sq_nonneg t)
  have hJ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) 1 fun q : ℝ × D.surface.surface.carrier =>
      J q.1 q.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
        fun q : ℝ × D.surface.surface.carrier => W.outCollar (halfLineMk (q.1 ^ 2), q.2) :=
      W.isLocalDiffeomorph_outCollar.contMDiff.comp ((hsq.comp contMDiff_fst).prodMk contMDiff_snd)
    exact (contMDiff_snd.comp (he.contMDiff.comp h1)).of_le (by simp)
  let φ : ℝ → ℝ := fun s => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (J s) m.pt m.vec
  have hc : Continuous φ :=
    (FusionFieldTheory.continuous_mfderiv_family hJ).comp
      (continuous_id.prodMk (continuous_const (y := (⟨m.pt, m.vec⟩ : TangentBundle (𝓡 2) _))))
  have h0 : 0 < φ 0 := by
    have hJ0 : J 0 = fun y => (D.incl y).2 := funext fun y =>
      (congrArg (fun t => (e (W.outCollar (halfLineMk t, y))).2) (zero_pow two_ne_zero)).trans
        (congrArg Prod.snd (he.outEnd y))
    show 0 < rateAlong (J 0) m.pt m.vec
    rw [hJ0]
    exact hpos hb
  obtain ⟨s, ⟨hs, hsε⟩, hs0⟩ := (((hc.tendsto 0).eventually (lt_mem_nhds h0)).and
    (((continuous_pow 2).tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simpa using hε)))
    |>.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
  have hs0' : (0 : ℝ) < s := hs0
  let Ψ := DGGPR.collarLine W.outCollar true
  have hz : (⟨Ψ (-s ^ 2, m.pt),
      (1 * outward m.positive) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, m.pt)) (-s ^ 2) 1,
      (1 : ℝ) • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (-s ^ 2, y)) m.pt m.vec +
        (0 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, m.pt)) (-s ^ 2) 1, m.colour⟩ :
      Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈
      ribbonsOver Ψ D.surface.marks {v | -outward true * v ∈ Ioo 0 ε} :=
    mem_ribbonsOver_iff.2 ⟨m, hm, -s ^ 2, by simpa [outward] using ⟨pow_pos hs0' 2, hsε⟩,
      1, one_pos, 1, one_pos, 0, rfl⟩
  refine ⟨_, (hfig.superset hz).1, ?_⟩
  have hΨ : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ fun y => Ψ (-s ^ 2, y) :=
    W.isLocalDiffeomorph_outCollar.contMDiff.comp
      (f := fun y => (halfLineMk (-outward true * -s ^ 2), y)) (contMDiff_const.prodMk contMDiff_id)
  have hJs : J s = fun y => (e (Ψ (-s ^ 2, y))).2 := funext fun y =>
    congrArg (fun t => (e (W.outCollar (halfLineMk t, y))).2) (by simp [outward])
  have h2 := (hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (e (Ψ (-s ^ 2, m.pt)))).comp m.pt
    (((he.contMDiff.mdifferentiable (by simp)) _).hasMFDerivAt.comp m.pt
      ((hΨ.mdifferentiable (by simp)) _).hasMFDerivAt)
  have h3 : φ s = (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (Ψ (-s ^ 2, m.pt))
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (-s ^ 2, y)) m.pt m.vec) :
        EuclideanSpace ℝ (Fin 2) × ℝ).2 := by
    show (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (J s) m.pt m.vec : ℝ) = _
    rw [hJs]
    exact DFunLike.congr_fun h2.mfderiv m.vec
  rw [one_smul, zero_smul, add_zero]
  exact h3 ▸ hs

/-- If the manifold is read upside down, some ribbon has a framing that points to the side
`t < 0`. -/
theorem exists_framing_neg (he : D.IsConnectingManifold W fun z => ((e z).1, -(e z).2))
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) W) (b : X.Bdry)
    (hb : IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) :
    ∃ z ∈ T.figure.1, (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1 :
      EuclideanSpace ℝ (Fin 2) × ℝ).2 < 0 := by
  obtain ⟨z, hz, hz0⟩ := exists_framing_pos he T b hb
  refine ⟨z, hz, ?_⟩
  have he1 : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e :=
    ((contMDiff_fst.comp he.contMDiff).prodMk (contMDiff_snd.comp he.contMDiff).neg).congr
      fun z => Prod.ext rfl (neg_neg _).symm
  have h1 := mfderiv_snd_apply ((he.contMDiff.mdifferentiable (by simp)) z.1) z.2.2.1
  have h2 := mfderiv_snd_apply ((he1.mdifferentiable (by simp)) z.1) z.2.2.1
  have h3 : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun z => -(e z).2) z.1 =
      -mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun z => (e z).2) z.1 := mfderiv_neg
  have h4 : (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun z => -(e z).2) z.1 z.2.2.1 : ℝ) =
      -(mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun z => (e z).2) z.1 z.2.2.1 : ℝ) :=
    DFunLike.congr_fun h3 _
  rw [← h2]
  exact neg_pos.1 (h4 ▸ h1 ▸ hz0)

end FurtherTheory.FRSCorrelator

end
