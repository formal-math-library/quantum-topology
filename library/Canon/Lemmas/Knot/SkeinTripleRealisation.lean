/-
Every crossing of a diagram of an oriented link is the crossing of a skein triple in a ball.
-/
import Canon.Knot.SkeinTriple
import Canon.Lemmas.Skein.Kauffman.Realisation
import Canon.Lemmas.Knot.SmoothingOrientation
import Canon.Lemmas.Diagram.MarkedFaceRegion
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.SkeinTriple.Pictures
import Canon.Lemmas.Knot.SkeinTriple.Reflection
import Canon.Lemmas.Knot.TurnChart

/-!
# Every crossing of a diagram is the crossing of a skein triple in a ball

Let `D` be a plane diagram of the oriented link `L` of `ℝ³`, with a code `P` placed on it, and
let `c` be a crossing of `P`.  Then there is a skein triple `(K₊, K₋, K₀)` in a ball of `ℝ³`
(`Knot.IsSkeinTriple`) such that `L` is isotopic to one of `K₊`, `K₋`, the other one has the
plane diagram `D` with the crossing `c` changed, and `K₀` has a code with fewer crossings
than `P`.

## Main results

* `Knot.exists_standard_cores`: the crossing in standard position, with the changed crossing and
  the two smoothings.
* `Knot.exists_isSkeinTriple_of_isMarking`: the skein triple of a crossing of a diagram.
-/

open scoped Manifold ContDiff Topology

open Set Diagram LinkPoly LinkPoly.KauffmanDescent Skein Skein.KauffmanSphere

noncomputable section

namespace Knot

/-- Refilling the box of a chart: if the set `S` is the picture `T₀` in the standard ball of the
chart `A`, and the picture `T` is `T₀` outside the box, then `S` with the box refilled by `T` is
the picture `T` in the standard ball. -/
theorem refill_inter_image {W : Type*} {A : EuclideanSpace ℝ (Fin 3) → W}
    (hA : InjOn A standardBall) {S : Set W} {T₀ T : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : S ∩ A '' standardBall = A '' (T₀ ∩ standardBall))
    (hT : ∀ p, p ∉ crossBox → (p ∈ T ↔ p ∈ T₀)) :
    ((S \ A '' crossBox) ∪ A '' (T ∩ crossBox)) ∩ A '' standardBall =
      A '' (T ∩ standardBall) := by
  ext q
  constructor
  · rintro ⟨⟨hq, hn⟩ | ⟨p, ⟨hp, hpb⟩, rfl⟩, hqB⟩
    · have hmem : q ∈ S ∩ A '' standardBall := ⟨hq, hqB⟩
      rw [hS] at hmem
      obtain ⟨p, ⟨hp, hpB⟩, rfl⟩ := hmem
      have hpn : p ∉ crossBox := fun h => hn (mem_image_of_mem A h)
      exact ⟨p, ⟨(hT p hpn).2 hp, hpB⟩, rfl⟩
    · exact ⟨p, ⟨hp, crossBox_subset_standardBall hpb⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hpB⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem A hpB⟩
    by_cases hpb : p ∈ crossBox
    · exact Or.inr ⟨p, ⟨hp, hpb⟩, rfl⟩
    · left
      have hmem : A p ∈ S ∩ A '' standardBall := by
        rw [hS]
        exact ⟨p, ⟨(hT p hpb).1 hp, hpB⟩, rfl⟩
      refine ⟨hmem.1, ?_⟩
      rintro ⟨p', hp', hpe⟩
      exact hpb (hA (crossBox_subset_standardBall hp') hpB hpe ▸ hp')

/-- **A crossing of a diagram in standard position.**  Let `D` be a plane diagram of the link
`L` of `ℝ³` with the code `P` placed on it, let `c` be a crossing of `P`, and let `D'` be the
plane diagram with the curves of `D` and the crossing under `c` changed.  Then `L` is isotopic to
a link `K` which is the standard crossing in the standard ball of a chart
`boxChart q₀ ε η`, its upper strand being run through with a positive speed; there is a link `Km`
with the plane diagram `D'` which has the vertical projection of `K`, is equal to `K` outside the
box of the chart and has the opposite height inside; and there are links `K0`, `K1` which are `K`
with the box refilled by the two smoothings.  The code `P` is placed on a projection of `K`, the
crossing `c` being the crossing of the chart, and the column over the shadow of the box contains
nothing else of `K`. -/
theorem exists_standard_cores {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P : PD} {o : P.Orientation} {D D' : PlaneDiagram n} {comp : P.Dart → Fin n}
    {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) (hD : D.IsDiagramOf L)
    (c : P.Crossing) (hc' : ∀ i t, D' i t = D i t)
    (hov' : ∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ D (comp (c, 0)) (par (c, 0)))) :
    ∃ (K Km : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (n₀ n₁ : ℕ)
      (K0 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
      (K1 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
      (D₁ : PlaneDiagram n) (q₀ : EuclideanSpace ℝ (Fin 3)) (ε η : ℝ) (i₁ i₂ : Fin n)
      (a₁ c₁ a₂ c₂ : ℝ),
      0 < ε ∧ 0 < η ∧ 0 < c₁ ∧ c₂ ≠ 0 ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, K i₁ (a₁ + c₁ * t) = boxChart q₀ ε η !₂[t, 0, hill t]) ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, K i₂ (a₂ + c₂ * t) = boxChart q₀ ε η !₂[0, t, -hill t]) ∧
      K.carrier ∩ boxChart q₀ ε η '' standardBall =
        boxChart q₀ ε η '' (crossArcs ∩ standardBall) ∧
      L.IsotopicB K ∧
      (∀ i s, vertProj (Km i s) = vertProj (K i s)) ∧
      (∀ i s, K i s ∉ boxChart q₀ ε η '' crossBox → Km i s = K i s) ∧
      (∀ i s, K i s ∈ boxChart q₀ ε η '' crossBox → Km i s 2 - q₀ 2 = -(K i s 2 - q₀ 2)) ∧
      D'.IsDiagramOf Km ∧
      K0.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (zeroArcs ∩ crossBox) ∧
      K1.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (inftyArcs ∩ crossBox) ∧
      D₁.IsProjectionOf K ∧ P.IsMarking o D₁ comp par ∧
      D₁ (comp (c, 0)) (par (c, 0)) = vertProj q₀ ∧
      K.carrier ∩ {q | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε} =
        boxChart q₀ ε η '' (crossArcs ∩ crossBox) := by
  -- a band family with cores over `D`
  obtain ⟨K', hLK', hK'⟩ := hD
  obtain ⟨G, hGl⟩ : ∃ G : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n, G.toLink = K' :=
    ⟨Knot.FramedLink.blackboard K' (EuclideanSpace.single 2 1)
      (fun i t c => hK'.vertical_ne_smul_deriv i t c), rfl⟩
  obtain ⟨w₀, hw₀, hband⟩ := G.exists_pos_isBandFamily
  have hbG : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (G.bandOfWidth w₀) :=
    hband w₀ hw₀ le_rfl
  have hcoreG : coreLink (G.bandOfWidth w₀) hbG = K' := by
    refine Link.ext fun i θ => ?_
    rw [coreLink_apply, Knot.FramedLink.bandOfWidth_zero_right, ← hGl]
    congr 1
    field_simp
  have hDcore : D.IsDiagramOf (coreLink (G.bandOfWidth w₀) hbG) := by
    rw [hcoreG]
    exact hK'.isDiagramOf
  -- the two branches through the crossing, the upper one first
  obtain ⟨hx01, hne01⟩ := hm.2.1 c
  obtain ⟨i₁, i₂, θ₁, θ₂, hx, hne, hov, hxc⟩ : ∃ (i₁ i₂ : Fin n) (θ₁ θ₂ : ℝ),
      D i₁ θ₁ = D i₂ θ₂ ∧ ¬ SameParam i₁ i₂ θ₁ θ₂ ∧ D.IsOver i₁ θ₁ ∧
      D i₁ θ₁ = D (comp (c, 0)) (par (c, 0)) := by
    by_cases h : D.IsOver (comp (c, 0)) (par (c, 0))
    · exact ⟨_, _, _, _, hx01, hne01, h, rfl⟩
    · refine ⟨_, _, _, _, hx01.symm, fun h' => hne01 ?_, ?_, hx01.symm⟩
      · obtain ⟨h1, k, hk⟩ := h'
        exact ⟨h1.symm, -k, by push_cast; linarith⟩
      · exact by_contra fun h' => h ((D.isOver_xor' _ _ _ _ hx01 hne01).2 h')
  -- the crossing is straightened by an isotopy of the plane
  obtain ⟨ψ, D₁, x₀, ρ, v₁, v₂, σ, r₀, hψs, hψ0, hD₁, hov₁, hx₀, hρ, hv₁, hv₂, hσ, hr₀, hr₁, hr₂,
    hw₁, hw₂, hsep⟩ := D.exists_straighten_crossing hx hne
  have hDD : D.NumberedIsotopic D₁ := ⟨fun _ => id, fun _ => isCircleReparam_id,
    ⟨inferInstance, inferInstance, ψ, hψs, hψ0, funext fun p => (hD₁ p.1 p.2).symm⟩,
    fun i t => hov₁ i t⟩
  -- a framed link over the straightened diagram with plateaus at the crossing
  obtain ⟨F, z₀, η₀, hη₀, hF, -, hp₁, hp₂⟩ := exists_plateau_framedLink hbG
    (L := G.bandLink w₀ hbG) rfl hDcore hDD hne ((hov₁ _ _).2 hov) hρ hv₁ hv₂ hσ hw₁ hw₂
  -- nothing else over the smaller square
  have hsep' : ∀ i θ, |D₁ i θ 0 - x₀ 0| ≤ r₀ / 2 → |D₁ i θ 1 - x₀ 1| ≤ r₀ / 2 →
      ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ ρ / 2 ∧ ((i = i₁ ∧ θ = θ₁ + ϑ + k * (2 * Real.pi)) ∨
        (i = i₂ ∧ θ = θ₂ + ϑ + k * (2 * Real.pi))) := by
    intro i θ h0 h1
    obtain ⟨ϑ, k, hϑ, hcase⟩ := hsep i θ (h0.trans (by linarith)) (h1.trans (by linarith))
    refine ⟨ϑ, k, ?_, hcase⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hper : D₁ i (θ₁ + ϑ + k * (2 * Real.pi)) = D₁ i (θ₁ + ϑ) :=
        (D₁.periodic' i).int_mul k (θ₁ + ϑ)
      rw [hper, hw₁ ϑ hϑ] at h0
      have h0' : |v₁ * ϑ| ≤ r₀ / 2 := by simpa using h0
      rw [abs_mul, abs_of_pos hv₁] at h0'
      by_contra hcon
      push Not at hcon
      nlinarith
    · have hper : D₁ i (θ₂ + ϑ + k * (2 * Real.pi)) = D₁ i (θ₂ + ϑ) :=
        (D₁.periodic' i).int_mul k (θ₂ + ϑ)
      rw [hper, hw₂ ϑ hϑ] at h1
      have h1' : |σ * v₂ * ϑ| ≤ r₀ / 2 := by simpa using h1
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hv₂] at h1'
      by_contra hcon
      push Not at hcon
      nlinarith
  -- the thin bands of this framed link, moved to the standard crossing
  obtain ⟨w, b₁, hb₁, L₁, hw, hL₁, -, hs, hside, hball, hst₁, hst₂⟩ :=
    exists_isStandardCrossing_of_plateau_cores F hF (x₀ := x₀) (z₀ := z₀) (ρ := ρ / 2)
      (r₀ := r₀ / 2) hη₀ hv₁ hv₂ hσ (by positivity) (by nlinarith) (by nlinarith) hp₁ hp₂ hsep'
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ
  -- the bands of the three other links
  obtain ⟨bm, hbm, hsetm, hmo, hmu, hprojm, houtm, hinm, -⟩ := exists_bands_of_crossingChange hs
  obtain ⟨n0, b0, hb0, hset0, hcar0, -⟩ := exists_bands_of_smoothing hs hside
    (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n1, b1, hb1, hset1, hcar1, -⟩ := exists_bands_of_smoothing hs hside
    (T := inftySmoothing) (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  have hA : Function.Injective (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η₀) :=
    boxChart_injective hs.pos_fst.ne' hs.pos_snd.ne'
  -- the code on the straightened diagram
  have hm₁ : P.IsMarking o D₁ comp par := by
    rw [PlaneDiagram.ext (D' := D.mapDiffeo (ψ 1)) hD₁ hov₁]
    exact hm.mapDiffeo ψ hψs hψ0
  have hc₁ : D₁ (comp (c, 0)) (par (c, 0)) =
      vertProj (!₂[x₀ 0, x₀ 1, z₀] : EuclideanSpace ℝ (Fin 3)) := by
    rw [hD₁, ← hxc, hx₀]
    ext k
    fin_cases k <;> simp [vertProj]
  refine ⟨coreLink b₁ hb₁, coreLink bm hbm, n0, n1, coreLink b0 hb0, coreLink b1 hb1, D₁,
    !₂[x₀ 0, x₀ 1, z₀], 4 * w, η₀, i₁, i₂, θ₁, 4 * w / v₁, θ₂, σ * (4 * w / v₂),
    hs.pos_fst, hs.pos_snd, by positivity, mul_ne_zero hσ0 (by positivity), hst₁, hst₂, ?_,
    hs.proj.isDiagramOf_iff_isotopic.1 (hDD.isDiagramOf ⟨K', hLK', hK'⟩),
    fun i s => hprojm i _, fun i s => houtm i _, fun i s => hinm i _, ?_, hcar0, hcar1, hs.proj,
    hm₁, hc₁, hs.carrier_inter_column⟩
  · -- the cores in the standard ball
    ext x
    rw [mem_inter_iff, mem_carrier_coreLink]
    exact core_mem_image_standardBall_iff hb₁ hs.cross_over hs.cross_under hball x
  · -- the diagram with the crossing changed
    obtain ⟨D₁', hfun, hovD, -⟩ := hm₁.exists_crossingChange c
    have hproj' : D₁'.IsProjectionOf (coreLink bm hbm) := by
      refine ⟨fun i t => ?_, fun i j s t hst hne' => ?_⟩
      · rw [hfun, hs.proj.1]
        exact (hprojm i _).symm
      · rw [hfun, hfun] at hst
        rw [hovD, hc₁, hs.lt_crossingChange_iff hbm houtm hinm hst hne',
          hs.proj.2 i j s t hst hne']
    have hiso : D'.NumberedIsotopic D₁' := by
      refine ⟨fun _ => id, fun _ => isCircleReparam_id,
        ⟨inferInstance, inferInstance, ψ, hψs, hψ0, funext fun p => ?_⟩, fun i t => ?_⟩
      · show ψ 1 (D' p.1 (id p.2)) = D₁' p.1 p.2
        rw [hfun, hD₁, hc', id]
      · show D₁'.IsOver i t ↔ D'.IsOver i t
        rw [hovD, hov', hov₁, hD₁, hD₁]
        exact iff_congr Iff.rfl ((ψ 1).injective.ne_iff)
    exact hiso.symm.isDiagramOf hproj'.isDiagramOf

/-! ### The changed crossing, pointwise -/

/-- A point with the vertical projection of a point of the chart and the opposite height over
the centre of the chart is the image of the mirror point. -/
theorem eq_boxChart_mirrorMap {q₀ : EuclideanSpace ℝ (Fin 3)} {ε η : ℝ}
    {q p : EuclideanSpace ℝ (Fin 3)} (hv : vertProj q = vertProj (boxChart q₀ ε η p))
    (hz : q 2 - q₀ 2 = -(boxChart q₀ ε η p 2 - q₀ 2)) :
    q = boxChart q₀ ε η (mirrorMap p) := by
  refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
  · rw [hv, vertProj_boxChart, vertProj_boxChart]
    simp [mirrorMap_apply]
  · rw [boxChart_apply_two] at hz ⊢
    simp only [mirrorMap_apply, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val]
    linarith

section Changed

variable {n : ℕ} {K Km : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {q₀ : EuclideanSpace ℝ (Fin 3)} {ε η : ℝ}

/-- The link with the crossing changed, at a point of the standard crossing: it passes through
the mirror point. -/
theorem changed_apply (hε : 0 < ε) (hη : 0 < η)
    (hproj : ∀ i s, vertProj (Km i s) = vertProj (K i s))
    (hout : ∀ i s, K i s ∉ boxChart q₀ ε η '' crossBox → Km i s = K i s)
    (hin : ∀ i s, K i s ∈ boxChart q₀ ε η '' crossBox → Km i s 2 - q₀ 2 = -(K i s 2 - q₀ 2))
    {i : Fin n} {s : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossArcs)
    (h : K i s = boxChart q₀ ε η p) : Km i s = boxChart q₀ ε η (mirrorMap p) := by
  by_cases hb : p ∈ crossBox
  · have hmem : K i s ∈ boxChart q₀ ε η '' crossBox := ⟨p, hb, h.symm⟩
    exact eq_boxChart_mirrorMap (by rw [hproj, h]) (by rw [hin i s hmem, h])
  · have hmem : K i s ∉ boxChart q₀ ε η '' crossBox := by
      rintro ⟨p', hp', hpe⟩
      rw [h] at hpe
      exact hb (boxChart_injective hε.ne' hη.ne' hpe ▸ hp')
    rw [hout i s hmem, h, mirrorMap_eq_self_of_notMem_crossBox hp hb]

/-- A point of the link in the standard ball of the chart is the image of a point of the
standard crossing. -/
theorem exists_eq_boxChart_of_mem
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    {i : Fin n} {s : ℝ} (h : K i s ∈ boxChart q₀ ε η '' standardBall) :
    ∃ p, p ∈ crossArcs ∧ p ∈ standardBall ∧ K i s = boxChart q₀ ε η p := by
  have hmem : K i s ∈ K.carrier ∩ boxChart q₀ ε η '' standardBall :=
    ⟨Link.apply_mem_carrier K i s, h⟩
  rw [hK] at hmem
  obtain ⟨p, ⟨hp, hpB⟩, hpe⟩ := hmem
  exact ⟨p, hp, hpB, hpe.symm⟩

/-- Where the link with the crossing changed leaves the standard ball of the chart, it is the
link itself. -/
theorem changed_eq_of_notMem (hε : 0 < ε) (hη : 0 < η)
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    (hproj : ∀ i s, vertProj (Km i s) = vertProj (K i s))
    (hout : ∀ i s, K i s ∉ boxChart q₀ ε η '' crossBox → Km i s = K i s)
    (hin : ∀ i s, K i s ∈ boxChart q₀ ε η '' crossBox → Km i s 2 - q₀ 2 = -(K i s 2 - q₀ 2))
    {i : Fin n} {s : ℝ} (h : Km i s ∉ boxChart q₀ ε η '' standardBall) :
    K i s ∉ boxChart q₀ ε η '' crossBox ∧ Km i s = K i s := by
  have hn : K i s ∉ boxChart q₀ ε η '' crossBox := by
    intro hmem
    obtain ⟨p, hp, hpB, hpe⟩ := exists_eq_boxChart_of_mem hK
      (image_mono crossBox_subset_standardBall hmem)
    exact h ⟨mirrorMap p, mirrorMap_mem_standardBall hpB,
      (changed_apply hε hη hproj hout hin hp hpe).symm⟩
  exact ⟨hn, hout i s hn⟩

/-- The link with the crossing changed is, in the standard ball of the chart, the crossing with
the other strand on top. -/
theorem changed_carrier_inter (hε : 0 < ε) (hη : 0 < η)
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    (hproj : ∀ i s, vertProj (Km i s) = vertProj (K i s))
    (hout : ∀ i s, K i s ∉ boxChart q₀ ε η '' crossBox → Km i s = K i s)
    (hin : ∀ i s, K i s ∈ boxChart q₀ ε η '' crossBox → Km i s 2 - q₀ 2 = -(K i s 2 - q₀ 2)) :
    Km.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (oppositeArcs ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨hx, hxB⟩
    obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hx
    have hKB : K i s ∈ boxChart q₀ ε η '' standardBall := by
      by_cases hb : K i s ∈ boxChart q₀ ε η '' crossBox
      · exact image_mono crossBox_subset_standardBall hb
      · rw [← hout i s hb]
        exact hxB
    obtain ⟨p, hp, hpB, hpe⟩ := exists_eq_boxChart_of_mem hK hKB
    exact ⟨mirrorMap p, ⟨mirrorMap_mem_oppositeArcs hp, mirrorMap_mem_standardBall hpB⟩,
      (changed_apply hε hη hproj hout hin hp hpe).symm⟩
  · rintro ⟨p', ⟨hp', hpB'⟩, rfl⟩
    have hmem : boxChart q₀ ε η (mirrorMap p') ∈ K.carrier ∩ boxChart q₀ ε η '' standardBall := by
      rw [hK]
      exact ⟨_, ⟨mirrorMap_mem_crossingArcs hp', mirrorMap_mem_standardBall hpB'⟩, rfl⟩
    obtain ⟨i, s, his⟩ := Link.mem_carrier.1 hmem.1
    have h := changed_apply hε hη hproj hout hin (mirrorMap_mem_crossingArcs hp') his
    rw [mirrorMap_mirrorMap] at h
    exact ⟨h ▸ Link.apply_mem_carrier Km i s, mem_image_of_mem _ hpB'⟩

/-- Outside the standard ball of the chart the link with the crossing changed is the link. -/
theorem changed_carrier_diff (hε : 0 < ε) (hη : 0 < η)
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    (hproj : ∀ i s, vertProj (Km i s) = vertProj (K i s))
    (hout : ∀ i s, K i s ∉ boxChart q₀ ε η '' crossBox → Km i s = K i s)
    (hin : ∀ i s, K i s ∈ boxChart q₀ ε η '' crossBox → Km i s 2 - q₀ 2 = -(K i s 2 - q₀ 2)) :
    Km.carrier \ boxChart q₀ ε η '' standardBall =
      K.carrier \ boxChart q₀ ε η '' standardBall := by
  ext x
  constructor
  · rintro ⟨hx, hxB⟩
    obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hx
    have h := (changed_eq_of_notMem hε hη hK hproj hout hin hxB).2
    rw [h] at hxB ⊢
    exact ⟨Link.apply_mem_carrier K i s, hxB⟩
  · rintro ⟨hx, hxB⟩
    obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hx
    have hn : K i s ∉ boxChart q₀ ε η '' crossBox := fun h =>
      hxB (image_mono crossBox_subset_standardBall h)
    rw [← hout i s hn] at hxB ⊢
    exact ⟨Link.apply_mem_carrier Km i s, hxB⟩

/-- Outside the box of the chart the link with the crossing changed has the velocity of the
link. -/
theorem changed_deriv_eq (hε : 0 < ε) (hη : 0 < η)
    (hout : ∀ i s, K i s ∉ boxChart q₀ ε η '' crossBox → Km i s = K i s)
    {i : Fin n} {s : ℝ} (h : K i s ∉ boxChart q₀ ε η '' crossBox) :
    deriv (Km i) s = deriv (K i) s := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hopen : IsOpen {s' : ℝ | K i s' ∉ boxChart q₀ ε η '' crossBox} :=
    (isClosed_image_crossBox hε hη).isOpen_compl.preimage (K.contDiff i).continuous
  filter_upwards [hopen.mem_nhds h] with s' hs'
  exact hout i s' hs'

end Changed

/-! ### The two skein triples of a crossing in standard position -/

section Assembly

variable {n m : ℕ} {K Km : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {K0 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {q₀ : EuclideanSpace ℝ (Fin 3)} {ε η : ℝ} {i₁ i₂ : Fin n} {a₁ c₁ a₂ c₂ : ℝ}

/-- **The skein triple of a positive crossing in standard position.**  Let the link `K` be the
standard crossing in the standard ball of the chart `boxChart q₀ ε η`, both strands being run
through with positive speeds; let `Km` be the link with the crossing changed, and let `K0` be
`K` with the box refilled by the `0`-smoothing.  Then `(K, Km, K0)`, with `K0` suitably
directed, is a skein triple, and `K0` has the direction of `K` at every common point off the
column over the inner square. -/
theorem exists_isSkeinTriple_of_standard_pos (hε : 0 < ε) (hη : 0 < η) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (h₁ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₁ (a₁ + c₁ * t) = boxChart q₀ ε η !₂[t, 0, hill t])
    (h₂ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₂ (a₂ + c₂ * t) = boxChart q₀ ε η !₂[0, t, -hill t])
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    (hproj : ∀ i s, vertProj (Km i s) = vertProj (K i s))
    (hout : ∀ i s, K i s ∉ boxChart q₀ ε η '' crossBox → Km i s = K i s)
    (hin : ∀ i s, K i s ∈ boxChart q₀ ε η '' crossBox → Km i s 2 - q₀ 2 = -(K i s 2 - q₀ 2))
    (hK0 : K0.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (zeroArcs ∩ crossBox)) :
    ∃ δ : Fin m → Bool,
      IsSkeinTriple (Manifold.Orientation.euclidean 3) K Km (K0.reorient δ) ∧
      ∀ (x : Fin n × ℝ) (y : Fin m × ℝ), K0.reorient δ y.1 y.2 = K x.1 x.2 →
        vertProj (K x.1 x.2) ∉ innerSquare q₀ ε → Diagram.Tan K (K0.reorient δ) 1 x y := by
  obtain ⟨δ, hδ⟩ := Link.exists_reorient_of_smoothing hε hη h₁ h₂ hK
    (Or.inl ⟨rfl, mul_pos hc₁ hc₂⟩) hK0
  have hA : Function.Injective (boxChart q₀ ε η) := boxChart_injective hε.ne' hη.ne'
  refine ⟨δ, ?_, fun x y hxy hx => by
    obtain ⟨r, hr, hd⟩ := hδ y.1 y.2 x.1 x.2 hxy (Or.inr hx)
    exact ⟨r, hr, by rw [one_mul]; exact hd⟩⟩
  refine ⟨boxChart q₀ ε η, isOrientedBall_boxChart q₀ hε hη,
    ⟨i₁, i₂, a₁, a₂, c₁, c₂, hc₁, hc₂, fun t ht => ⟨h₁ t ht, ?_⟩, fun t ht => ⟨h₂ t ht, ?_⟩⟩,
    hK, fun k s hks => hout k s fun h => hks (image_mono crossBox_subset_standardBall h),
    ?_, ?_, ?_⟩
  · exact changed_apply hε hη hproj hout hin
      (Or.inl ⟨by simp [overArc], by simp [overArc]⟩) (h₁ t ht)
  · exact changed_apply hε hη hproj hout hin
      (Or.inr ⟨by simp [underArc], by simp [underArc]⟩) (h₂ t ht)
  · rw [Link.carrier_reorient, hK0]
    exact refill_inter_image hA.injOn hK fun p hp =>
      mem_arcs_iff_mem_crossArcs_of_notMem_crossBox (Or.inl rfl) hp
  · rw [Link.carrier_reorient, hK0, refill_diff_image_standardBall]
  · intro k u i s hks hn
    obtain ⟨r, hr, hd⟩ := hδ k u i s hks <| Or.inl fun h =>
      hn (image_mono crossBox_subset_standardBall h)
    refine ⟨r, hr, ?_⟩
    rw [mfderiv_apply_one_eq_deriv, mfderiv_apply_one_eq_deriv]
    exact hd

/-- **The skein triple of a negative crossing in standard position.**  Let the link `K` be the
standard crossing in the standard ball of the chart `boxChart q₀ ε η`, its upper strand being
run through with a positive speed and its lower strand with a negative speed; let `Km` be the
link with the crossing changed, and let `K1` be `K` with the box refilled by the `∞`-smoothing.
Then `(Km, K, K1)`, with `K1` suitably directed, is a skein triple, in the chart turned by a
half-turn about the first axis. -/
theorem exists_isSkeinTriple_of_standard_neg (hε : 0 < ε) (hη : 0 < η) (hc₁ : 0 < c₁)
    (hc₂ : c₂ < 0)
    (h₁ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₁ (a₁ + c₁ * t) = boxChart q₀ ε η !₂[t, 0, hill t])
    (h₂ : ∀ t ∈ Icc (-3 : ℝ) 3, K i₂ (a₂ + c₂ * t) = boxChart q₀ ε η !₂[0, t, -hill t])
    (hK : K.carrier ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossArcs ∩ standardBall))
    (hproj : ∀ i s, vertProj (Km i s) = vertProj (K i s))
    (hout : ∀ i s, K i s ∉ boxChart q₀ ε η '' crossBox → Km i s = K i s)
    (hin : ∀ i s, K i s ∈ boxChart q₀ ε η '' crossBox → Km i s 2 - q₀ 2 = -(K i s 2 - q₀ 2))
    (hK1 : K0.carrier = (K.carrier \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (inftyArcs ∩ crossBox)) :
    ∃ δ : Fin m → Bool,
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Km K (K0.reorient δ) := by
  obtain ⟨δ, hδ⟩ := Link.exists_reorient_of_smoothing hε hη h₁ h₂ hK
    (Or.inr ⟨rfl, mul_neg_of_pos_of_neg hc₁ hc₂⟩) hK1
  have hA : Function.Injective (boxChart q₀ ε η) := boxChart_injective hε.ne' hη.ne'
  have hneg : ∀ t ∈ Icc (-3 : ℝ) 3, -t ∈ Icc (-3 : ℝ) 3 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have he : ∀ t : ℝ, a₂ + -c₂ * t = a₂ + c₂ * -t := fun t => by ring
  refine ⟨δ, turnChart q₀ ε η, isOrientedBall_turnChart q₀ hε hη,
    ⟨i₁, i₂, a₁, a₂, c₁, -c₂, hc₁, neg_pos.2 hc₂, fun t ht => ⟨?_, ?_⟩,
      fun t ht => ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [turnChart_overArc]
    exact changed_apply hε hη hproj hout hin
      (Or.inl ⟨by simp [overArc], by simp [overArc]⟩) (h₁ t ht)
  · rw [turnChart_mirrorMap_overArc]
    exact h₁ t ht
  · rw [turnChart_underArc, he]
    exact changed_apply hε hη hproj hout hin
      (Or.inr ⟨by simp [underArc], by simp [underArc]⟩) (h₂ (-t) (hneg t ht))
  · rw [turnChart_mirrorMap_underArc, he]
    exact h₂ (-t) (hneg t ht)
  · rw [turnChart_image_standardBall, turnChart_image_crossingArcs]
    exact changed_carrier_inter hε hη hK hproj hout hin
  · intro k s hks
    rw [turnChart_image_standardBall] at hks
    exact (changed_eq_of_notMem hε hη hK hproj hout hin hks).2.symm
  · rw [turnChart_image_standardBall, turnChart_image_smoothingArcs, Link.carrier_reorient, hK1]
    exact refill_inter_image hA.injOn hK fun p hp =>
      mem_arcs_iff_mem_crossArcs_of_notMem_crossBox (Or.inr rfl) hp
  · rw [turnChart_image_standardBall, Link.carrier_reorient, hK1,
      refill_diff_image_standardBall, changed_carrier_diff hε hη hK hproj hout hin]
  · intro k u i s hks hn
    rw [turnChart_image_standardBall] at hn
    obtain ⟨hnb, heq⟩ := changed_eq_of_notMem hε hη hK hproj hout hin hn
    obtain ⟨r, hr, hd⟩ := hδ k u i s (hks.trans heq) (Or.inl hnb)
    refine ⟨r, hr, ?_⟩
    rw [mfderiv_apply_one_eq_deriv, mfderiv_apply_one_eq_deriv,
      changed_deriv_eq hε hη hout hnb]
    exact hd

end Assembly

/-! ### The skein triple of a crossing of a diagram -/

/-- **Every crossing of a diagram of an oriented link is the crossing of a skein triple in a
ball.**  Let `D` be a plane diagram of the link `L` of `ℝ³` with the code `P` placed on it, let
`c` be a crossing of `P`, and let `D'` be the plane diagram with the curves of `D` and the
crossing under `c` changed.  Then there is a skein triple `(Kp, Km, K0)` in a ball of `ℝ³` such
that `L` is isotopic to `Kp` and `D'` is a plane diagram of `Km`, or `L` is isotopic to `Km` and
`D'` is a plane diagram of `Kp`; and `K0` has a plane diagram with a code of fewer crossings
than `P`. -/
theorem exists_isSkeinTriple_of_isMarking {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P : PD} {o : P.Orientation} {D D' : PlaneDiagram n} {comp : P.Dart → Fin n}
    {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) (hD : D.IsDiagramOf L)
    (c : P.Crossing) (hc' : ∀ i t, D' i t = D i t)
    (hov' : ∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ D (comp (c, 0)) (par (c, 0)))) :
    ∃ (m : ℕ) (Kp Km : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (K0 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp Km K0 ∧
      ((L.IsotopicB Kp ∧ D'.IsDiagramOf Km) ∨ (L.IsotopicB Km ∧ D'.IsDiagramOf Kp)) ∧
      ∃ (P0 : PD) (o0 : P0.Orientation) (D0 : PlaneDiagram m) (comp0 : P0.Dart → Fin m)
        (par0 : P0.Dart → ℝ), P0.IsMarking o0 D0 comp0 par0 ∧ D0.IsDiagramOf K0 ∧
          P0.numCrossings < P.numCrossings := by
  obtain ⟨K, Km, n₀, n₁, K0, K1, D₁, q₀, ε, η, i₁, i₂, a₁, c₁, a₂, c₂, hε, hη, hc₁, hc₂, h₁, h₂,
    hK, hLK, hproj, hout, hin, hD', hK0, hK1, hD₁, hm₁, hx, hcol⟩ :=
    exists_standard_cores hm hD c hc' hov'
  obtain ⟨β, D0, D1, o0, o1, hD0, ⟨comp0, par0, hm0⟩, hD1, ⟨comp1, par1, hm1⟩⟩ :=
    exists_presents_resolve_of_column hD₁ hm₁ c hε hη hx hcol hK0 hK1
  have hlt : ∀ β' : Bool, (P.resolve c β').numCrossings < P.numCrossings := fun β' => by
    have := P.numCrossings_resolve_add_one c β'
    omega
  rcases lt_or_gt_of_ne hc₂ with hneg | hpos
  · obtain ⟨δ, hT⟩ := exists_isSkeinTriple_of_standard_neg hε hη hc₁ hneg h₁ h₂ hK hproj hout hin
      hK1
    obtain ⟨o1', ho1'⟩ := hm1.exists_orientation_reorient δ
    exact ⟨n₁, Km, K, K1.reorient δ, hT, Or.inr ⟨hLK, hD'⟩, _, o1', D1.reorient δ, comp1, _,
      hm1.reorient δ ho1', (hD1.reorient δ).isDiagramOf, hlt _⟩
  · obtain ⟨δ, hT, -⟩ := exists_isSkeinTriple_of_standard_pos hε hη hc₁ hpos h₁ h₂ hK hproj hout
      hin hK0
    obtain ⟨o0', ho0'⟩ := hm0.exists_orientation_reorient δ
    exact ⟨n₀, K, Km, K0.reorient δ, hT, Or.inl ⟨hLK, hD'⟩, _, o0', D0.reorient δ, comp0, _,
      hm0.reorient δ ho0', (hD0.reorient δ).isDiagramOf, hlt _⟩

end Knot
