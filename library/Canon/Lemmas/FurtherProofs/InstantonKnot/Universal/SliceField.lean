/-
The horizontal vectors of the slices of a product are a field of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointTransfer

/-!
# The field of the slices

On a part `J × N` of a cylinder the horizontal tangent vectors on the slices give connections at all
points, which depend smoothly on the point.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.sliceField`: the field of connections.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] [CompactSpace N] {n : ℕ}
  {T : MetricFrame I M (n + 1)} {S : MetricFrame I' N n} [S.HasGreen] {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M} {J : Set ℝ}
  (h : G.cylinder.IsIdentification F.toMetricBundle j) (hJ : IsOpen J) (hj : J ×ˢ univ ⊆ j.source)

section

omit [T2Space N] [CompactSpace N]
include h hJ hj

/-- The vertical parts on the slices depend smoothly on the point. -/
private theorem isSmoothFamilyAt_gaugePart {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B b : P → M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hU : IsOpen U)
    (hB : F.forms.IsSmoothFamily U B) (hb : F.forms.IsSmoothFamily U b)
    (hb0 : ∀ p ∈ U, ∀ x i, (b p x i).re = 0)
    (hB' : ∀ p ∈ U, ∀ t ∈ J, sliceForm j t (B p) ∈ G.irreducibles) {p : P} (hp : p ∈ U) {x : M}
    (hx : x ∈ j '' (J ×ˢ univ)) : F.IsSmoothFamilyAt (fun q x => G.gaugePart
      (sliceForm j (j.symm x).1 (B q)) (sliceForm j (j.symm x).1 (b q)) (j.symm x).2) p x := by
  obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := hx
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 hJ t ht
  have hs {a : P → M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (ha : F.forms.IsSmoothFamily U a) :
      G.forms.IsSmoothFamily (Metric.ball t r ×ˢ U) fun q => sliceForm j q.1 (a q.2) :=
    (h.isSliced Metric.isOpen_ball (convex_ball t r) ((prod_mono_left hrJ).trans hj)
      univ).isSmoothFamily hU ha
  have hO : IsOpen (Metric.ball t r ×ˢ U) := Metric.isOpen_ball.prod hU
  have h1 : G.IsSmoothFamily (Metric.ball t r ×ˢ U) fun q : ℝ × P =>
      G.gaugePart (sliceForm j q.1 (B q.2)) (sliceForm j q.1 (b q.2)) :=
    isSmoothFamily_green hO (hs hB) (fun q hq => (hB' q.2 hq.2 q.1 (hrJ hq.1)).2)
      (isSmoothFamily_covDivergence hO (hs hB) (hs hb)) fun q hq y =>
        re_covDivergence (((hs hb).isSmooth hq).isDiffAt y) fun _ _ => hb0 q.2 hq.2 _ _
  let f (q : P) (z : ℝ × N) : ℍ[ℝ] :=
    G.gaugePart (sliceForm j z.1 (B q)) (sliceForm j z.1 (b q)) z.2
  have h2 : G.cylinder.IsSmoothFamilyAt f p (t, y) := by
    have h3 := (h1 (S.index y)).contMDiffAt (x := ((t, p), y))
      ((hO.prod (S.isOpen_source _)).mem_nhds ⟨⟨Metric.mem_ball_self hr, hp⟩, S.mem_source_index y⟩)
    have h4 : ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod I')) (𝓘(ℝ, ℝ × P).prod I') ∞
        fun z : P × ℝ × N => ((z.2.1, z.1), z.2.2) :=
      (contMDiff_snd.fst.prodMk_space contMDiff_fst).prodMk contMDiff_snd.snd
    exact ContMDiffAt.comp (g := fun z : (ℝ × P) × N => G.read (S.index y) (G.gaugePart
      (sliceForm j z.1.1 (B z.1.2)) (sliceForm j z.1.1 (b z.1.2))) z.2) (p, (t, y)) h3 (h4 _)
  have hy := hj ⟨ht, mem_univ y⟩
  refine h.symm.isSmoothFamilyAt (f := f) (j.map_source hy) ?_
  rwa [j.left_inv hy]

end

/-- The connections whose slices at the times in `J` are irreducible. -/
def irreducibleSlices (F : QuaternionBundle T) (G : QuaternionBundle S)
    (j : OpenPartialHomeomorph (ℝ × N) M) (J : Set ℝ) :
    Set (M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) :=
  {A | F.IsConnection A ∧ ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles}

open Classical in
/-- **The horizontal vectors of the slices** are a field of connections. -/
def sliceField : F.ConnectionField (F.irreducibleSlices G j J) (j '' (J ×ˢ univ)) :=
  have hx {x : M} (hx : x ∈ j '' (J ×ˢ univ)) :
      (j.symm x).1 ∈ J ∧ (∀ y, ((j.symm x).1, y) ∈ j.source) ∧
        j ((j.symm x).1, (j.symm x).2) = x := by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [j.left_inv (hj hz)]
    exact ⟨hz.1, fun y => hj ⟨hz.1, mem_univ y⟩, rfl⟩
  let θ (x : M) : F.PointConnection {A | A ∈ F.irreducibleSlices G j J ∧ x ∈ j '' (J ×ˢ univ)} x :=
    if h' : x ∈ j '' (J ×ˢ univ) then
      ((G.horizontalConnection (j.symm x).2).comapSlice h (hx h').2.1 (hx h').2.2).mono
        fun _ hA => hA.1.2 _ (hx hA.2).1
    else .average (ι := Empty) (fun _ => 0) (fun i => i.elim) fun ⟨_, hA⟩ => (h' hA.2).elim
  have hO : IsOpen (j '' (J ×ˢ univ)) := j.isOpen_image_of_subset_source (hJ.prod isOpen_univ) hj
  have hθ {A b : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hA : A ∈ F.irreducibleSlices G j J)
      (hb : F.IsConnection b) {x : M} (h' : x ∈ j '' (J ×ˢ univ)) : (θ x).form A b =
        G.gaugePart (sliceForm j (j.symm x).1 A) (sliceForm j (j.symm x).1 b) (j.symm x).2 := by
    have h1 : θ x = _ := dif_pos h'
    rw [h1]
    refine (congrFun (gaugeMap_apply (hA.2 _ (hx h').1) _) _).trans ?_
    rw [smoothPart_apply (isConnection_slice h (hx h').2.1 hb)]
  { toFun := θ
    isConnection hA := hA.1
    isSmoothAt {A b x} hA hb h' := by
      have h1 := isSmoothFamilyAt_gaugePart h hJ hj (P := ℝ) (U := univ) (B := fun _ => A)
        (b := fun _ => b) isOpen_univ hA.1.1.isSmoothFamily hb.1.isSmoothFamily
        (fun _ _ => hb.2) (fun _ _ => hA.2) (mem_univ 0) h'
      exact h1.isSmoothAt.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds h')
        fun y hy => hθ hA hb hy)
    isSmoothFamilyAt {P _ _ _ U B} hU hB hB' p hp x h' v := by
      have hb {p : P} (hp : p ∈ U) : F.IsConnection (variation B p v) :=
        isConnection_fderiv hU hB (fun _ hp => (hB' hp).1.2) hp v
      exact (isSmoothFamilyAt_gaugePart h hJ hj hU hB (hB.fderiv hU v) (fun p hp => (hb hp).2)
        (fun _ hp => (hB' hp).2) hp h').congr_of_eventuallyEq (Filter.eventually_of_mem
          ((hU.prod hO).mem_nhds ⟨hp, h'⟩) fun z hz => hθ (hB' hz.1) (hb hz.1) hz.2) }

private theorem comapSlice_agrees {x : M} {z z' : ℝ × N} (e : z = z')
    (ht : ∀ y, (z.1, y) ∈ j.source) (hx : j (z.1, z.2) = x) (ht' : ∀ y, (z'.1, y) ∈ j.source)
    (hx' : j (z'.1, z'.2) = x) : ((G.horizontalConnection z.2).comapSlice h ht hx).Agrees
      ((G.horizontalConnection z'.2).comapSlice h ht' hx') := by
  subst e
  exact ⟨rfl, rfl, rfl⟩

/-- The connections of the field at a point of a slice. -/
theorem sliceField_agrees {t : ℝ} {y : N} {x : M} (ht : t ∈ J) (hx : j (t, y) = x) :
    ((sliceField h hJ hj).toFun x).Agrees
      ((G.horizontalConnection y).comapSlice h (fun y => hj ⟨ht, mem_univ y⟩) hx) := by
  have h1 : j.symm x = (t, y) := by rw [← hx, j.left_inv (hj ⟨ht, mem_univ y⟩)]
  have h2 : (sliceField h hJ hj).toFun x = _ := dif_pos ⟨(t, y), ⟨ht, mem_univ y⟩, hx⟩
  rw [h2]
  exact PointConnection.Agrees.trans (PointConnection.mono_agrees _ _)
    (comapSlice_agrees h h1 _ _ _ hx)

/-- The connections of the field see the slices only. -/
theorem seesOnly_sliceField : (sliceField h hJ hj).SeesOnly (j '' (J ×ˢ univ)) := by
  rintro _ ⟨⟨t, y⟩, hz, rfl⟩
  rw [(sliceField_agrees h hJ hj hz.1 rfl).support_eq]
  exact range_subset_iff.2 fun y => ⟨(t, y), ⟨hz.1, mem_univ y⟩, rfl⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
