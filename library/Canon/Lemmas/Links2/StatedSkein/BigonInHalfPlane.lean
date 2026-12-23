/-
The arc of the bigon in the half-plane, with its ends moved to other heights.
-/
import Canon.Lemmas.Links2.StatedSkein.OrderedEmbedding
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.QuantumTrace.BadArc.CornerInverse
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle
import Canon.Lemmas.Skein.BigonTriangleArcs
import Canon.Lemmas.Skein.DiagramClass.ReturnArch
import Canon.Lemmas.Skein.TurnBackArcValue
import Canon.Lemmas.Skein.VerticalArcEnds

/-!
# The arc of the bigon in the half-plane

The bigon `[0, 1] × ℝ` embeds in the half-plane around the origin
(`Skein.CornerStrip.bigonCorner`): both its edges go into the boundary line, the left edge to the
half-line `x₁ < 0` and the right edge to the half-line `x₁ > 0`.  The arc of the bigon becomes an
arc which returns to the boundary line.  Its class is a multiple of the class of the empty tangle,
and the multiple depends on the end that is the higher one.

## Main statements

* `Skein.StatedTangle.IsVerticalArc.image_shear`: the image of a vertical arc under a shear.
* `Skein.Bigon.isMarkedEmbedding_bigonCorner`: the embedding.
* `Skein.Bigon.separatesEdges_bigonCorner`: the edges of the bigon are told apart by the first
  coordinate.
* `Skein.Bigon.mk_image_arcs_of_left_above`, `Skein.Bigon.mk_image_arcs_of_right_above`: the class
  of the image of the arc, when its left end, or its right end, is the higher one.
* `Skein.StatedSkein.eq_of_smul_mk_emptyHalfPlaneTangle`: over the field with nine elements the
  class of the empty tangle of the half-plane has different multiples.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section VerticalArc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S} {P' : Set S'}
  {j : S → S'} {g : S → ℝ} {L : Type*}

/-- **The image of a vertical arc under a shear is a vertical arc.** -/
theorem StatedTangle.IsVerticalArc.image_shear (h : IsMarkedEmbedding o o' P P' j)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {T : StatedTangle I (I.boundary S) L}
    {U : StatedTangle I' (I'.boundary S') L} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : L}
    (hT : T.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : U.1.1 = shearMap j g '' T.1.1)
    (h₂ : ∀ l, U.1.2 l = shearMap j g '' T.1.2 l) :
    U.IsVerticalArc (shearMap j g p₁) (shearMap j g p₂) ε₁ ε₂ := by
  obtain ⟨a, ha, hT1, hvert, hmono, hinj, rfl, rfl⟩ := hT
  obtain ⟨n, m, c', a', σ', hU, hB, -⟩ := U.2
  have hB' : U.1.1 =
      shearMap j g '' bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) :=
    h₁.trans (congrArg (fun A => shearMap j g '' A) (congrArg Prod.fst hT1))
  have hp := h.isTangleParam_shear hg ha fun p hp q hq hpb hqb hpq hh => by
    have hp' : shearMap j g p ∈ bandSystemSet c' a' := hB ▸ hB' ▸ mem_image_of_mem _ hp
    have hq' : shearMap j g q ∈ bandSystemSet c' a' := hB ▸ hB' ▸ mem_image_of_mem _ hq
    exact shearMap_injective h.injective g (hU.2.2.2 _ hp' _ hq'
      (TangleStack.mem_boundary_prod_real_iff.2 (h.boundary _ hpb))
      (TangleStack.mem_boundary_prod_real_iff.2 (h.boundary _ hqb)) hpq hh)
  have hc : (fun i : Fin 0 => shearMap j g ∘ (i.elim0 : ℝ × ℝ → S × ℝ)) =
      fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S' × ℝ) := funext fun i => i.elim0
  rw [hc] at hp
  refine ⟨shearMap j g ∘ a, hp, Prod.ext ?_ (funext fun l => ?_), fun t ht s hs =>
    congrArg j (hvert t ht s hs), fun t ht s hs s' hs' hss' => ?_,
    fun t ht t' ht' e => hinj ht ht' (h.injective e), rfl, rfl⟩
  · rw [hB', ← hc]
    exact (TangleStack.bandSystemSet_comp _ _ _).symm
  · rw [h₂, congrArg Prod.snd hT1]
    exact (TangleStack.bandEnds_comp (shearMap j g) (fun _ : Fin 1 => a)
      (fun _ b => bif b then ε₂ else ε₁) l).symm
  · show (a (t, s)).2 + g (a (t, s)).1 < (a (t, s')).2 + g (a (t, s')).1
    rw [hvert t ht s hs, hvert t ht s' hs']
    exact add_lt_add_left (hmono t ht hs hs' hss') _

end VerticalArc

namespace Bigon

open CornerStrip

/-- The embedding of the bigon around the origin of the half-plane sends boundary points to
boundary points. -/
theorem isMarkedEmbedding_bigonCorner :
    IsMarkedEmbedding orientation halfPlaneOrientation ∅ ∅ bigonCorner where
  contMDiff := contMDiff_bigonCorner
  injective := bigonCorner_injective
  preserves := preserves_bigonCorner
  boundary b hb := (Surface.HalfSpace.mem_boundary_iff _).2
    ((bigonCorner_val_zero_eq_zero_iff b).2 ((mem_boundary_strip_iff b).1 hb))
  mapsTo _ h := absurd h (notMem_empty _)
  component _ h := absurd h (notMem_empty _)

/-- A function of the first coordinate has one value on every edge of the bigon. -/
theorem isEdgewiseConst_comp_fst (f : ℝ → ℝ) :
    IsEdgewiseConst ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) fun b : Icc (0 : ℝ) 1 × ℝ => f b.1 :=
  fun x hx y hy hxy => by
    rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy] at hxy
    exact congrArg f (hxy.subset rfl)

/-- An injective function of the first coordinate has different values on the two edges of the
bigon. -/
theorem separatesEdges_bigonCorner {f : ℝ → ℝ} (hf : Function.Injective f) :
    SeparatesEdges ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) bigonCorner
      fun b : Icc (0 : ℝ) 1 × ℝ => f b.1 :=
  fun x hx y hy _ hxy => by
    rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy, hf hxy]

variable (R : Type*) [CommRing R] (r : Rˣ) {g : Icc (0 : ℝ) 1 × ℝ → ℝ} {s t : ℤˣ}
  {U : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}

/-- **The arc of the bigon in the half-plane, with its left end above its right end**: the value
is that of a trivial arc whose higher end has the state of the left end. -/
theorem mk_image_arcs_of_left_above (hg : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g)
    (h₁ : U.1.1 = shearMap bigonCorner g '' (arcs.tangle 1 ![s] ![t]).1.1)
    (h₂ : ∀ l, U.1.2 l = shearMap bigonCorner g '' (arcs.tangle 1 ![s] ![t]).1.2 l)
    (hlt : ∀ p ∈ (arcs.tangle 1 ![s] ![t]).1.1, ∀ q ∈ (arcs.tangle 1 ![s] ![t]).1.1,
      (p.1.1 : ℝ) = 1 → (q.1.1 : ℝ) = 0 → p.2 + g p.1 < q.2 + g q.1) :
    StatedSkein.mk halfPlaneOrientation R r U =
      arcCoeff r s t • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  obtain ⟨p₁, p₂, hp, h3, h4, -, -⟩ := exists_isVerticalArc_arcs_tangle s t
  refine StatedSkein.mk_eq_arcCoeff_smul_of_isVerticalArc R r
    (StatedTangle.IsVerticalArc.image_shear isMarkedEmbedding_bigonCorner hg hp h₁ h₂)
    (hlt p₂ (StatedTangle.IsVerticalArc.right_mem hp) p₁ (StatedTangle.IsVerticalArc.left_mem hp)
      h4 h3) ?_
  show (bigonCorner p₁.1).val 1 < (bigonCorner p₂.1).val 1
  rw [bigonCorner_val_one, bigonCorner_val_one, h3, h4]
  have e1 := quarter_lt_radius p₁.1.2
  have e2 := quarter_lt_radius p₂.1.2
  linarith

/-- **The arc of the bigon in the half-plane, with its right end above its left end**: the value
is that of a reflected trivial arc whose higher end has the state of the right end. -/
theorem mk_image_arcs_of_right_above (hg : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g)
    (h₁ : U.1.1 = shearMap bigonCorner g '' (arcs.tangle 1 ![s] ![t]).1.1)
    (h₂ : ∀ l, U.1.2 l = shearMap bigonCorner g '' (arcs.tangle 1 ![s] ![t]).1.2 l)
    (hlt : ∀ p ∈ (arcs.tangle 1 ![s] ![t]).1.1, ∀ q ∈ (arcs.tangle 1 ![s] ![t]).1.1,
      (p.1.1 : ℝ) = 0 → (q.1.1 : ℝ) = 1 → p.2 + g p.1 < q.2 + g q.1) :
    StatedSkein.mk halfPlaneOrientation R r U =
      (-((r ^ 6 : Rˣ) : R) * arcCoeff r t s) •
        StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  obtain ⟨p₁, p₂, hp, h3, h4, -, -⟩ := exists_isVerticalArc_arcs_tangle s t
  refine StatedSkein.mk_eq_neg_mul_arcCoeff_smul_of_isVerticalArc R r
    (StatedTangle.IsVerticalArc.image_shear isMarkedEmbedding_bigonCorner hg hp h₁ h₂).symm
    (hlt p₁ (StatedTangle.IsVerticalArc.left_mem hp) p₂ (StatedTangle.IsVerticalArc.right_mem hp)
      h3 h4) ?_
  show (bigonCorner p₁.1).val 1 < (bigonCorner p₂.1).val 1
  rw [bigonCorner_val_one, bigonCorner_val_one, h3, h4]
  have e1 := quarter_lt_radius p₁.1.2
  have e2 := quarter_lt_radius p₂.1.2
  linarith

end Bigon

/-- Over the field with nine elements `𝔽₃[i]`, with `r = i`, the multiples of the class of the empty
tangle of the half-plane are different. -/
theorem StatedSkein.eq_of_smul_mk_emptyHalfPlaneTangle {a b : F9}
    (h : a • mk halfPlaneOrientation F9 F9.i (emptyHalfPlaneTangle ℤˣ) =
      b • mk halfPlaneOrientation F9 F9.i (emptyHalfPlaneTangle ℤˣ)) : a = b := by
  set F := endWeightFunctional halfPlaneOrientation isPreconnected_boundary_halfPlane F9.i
    F9.three_eq_zero F9.i_sq with hF
  have h1 := congrArg F (mk_returnTangle_pos_neg F9 F9.i)
  rw [map_smul, smul_eq_mul, hF, endWeightFunctional_mk, ← returnArch_one_zero,
    endWeight_returnArch, (Units.isUnit (F9.i⁻¹)).mul_right_inj, ← hF] at h1
  have h2 : F (mk halfPlaneOrientation F9 F9.i (emptyHalfPlaneTangle ℤˣ)) = 1 := by
    have h3 := F9.three_eq_zero
    norm_num at h1
    linear_combination -h1 - h3
  have h4 := congrArg F h
  rwa [map_smul, map_smul, h2, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h4

end Skein
