/-
The exponents in all and the changes of labels along the boundary.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.GleamIndependence
import Canon.Lemmas.FurtherTheory.RegionGleam.ParitySides

/-!
# Exponents and changes of labels

On a triangulated cut-open surface one line field is read with angles at the corners: the signed
turnings plus differences of angles cancel modulo `4 π` across interior sides and are, on a side
of the boundary, `2 π` or `0` as the chosen points have different labels or not.  So the exponents
in all are half the number of changes of label up to an integer.

## Main definitions and results

* `FurtherTheory.RegionGleam.TriangleCharts.angledTurn`: the turning of a side with the angles.
* `FurtherTheory.RegionGleam.TriangleCharts.IsSwappedSide`: a change of label.
* `FurtherTheory.RegionGleam.TriangleCharts.eventually_sum_exponents`: the total.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open Complex (segTurn)
open scoped Real

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {P : (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {c : (Fin k → ℝ) → ℝ}
  {v w y y' : Fin k → ℝ} {s : ℝ} {e : (Fin k → ℝ) → E} {p : (Fin k → ℝ) → unitInterval → E}

namespace TriangleCharts

variable (TC : TriangleCharts ω X C f (fun _ : Bool => P) S (fun _ => c))

open scoped Classical in
/-- The angle of the pair at a corner in the chart of a triangle, with the chosen points `e` and
the paths `p`; it is not read at exceptional points. -/
def cornerAngle (s : ℝ) (e : (Fin k → ℝ) → E) (p : (Fin k → ℝ) → unitInterval → E)
    (t : Finset (Fin k → ℝ)) (z : Fin k → ℝ) : ℝ :=
  if z ∈ S then 0
  else if z ∈ (C.boundary 2).space then labelAngle (TC.chart t) (TC.fst true t) (z, s) (e z)
  else vertexAngle (TC.chart t) (p z)

/-- The signed turning of the side `v w` of the triangle `v w y` with the angles at its ends. -/
def angledTurn (s : ℝ) (e : (Fin k → ℝ) → E) (p : (Fin k → ℝ) → unitInterval → E)
    (v w y : Fin k → ℝ) : ℝ :=
  Real.sign (paramDet (TC.chart {v, w, y}) f v w y) *
    (TC.sideTurning s {v, w, y} true v w + TC.cornerAngle s e p {v, w, y} w -
      TC.cornerAngle s e p {v, w, y} v)

/-- A side of one triangle along which the chosen points change their labels. -/
def IsSwappedSide (s : ℝ) (e : (Fin k → ℝ) → E) (d : Finset (Fin k → ℝ)) : Prop :=
  ∃ v w y, d = {v, w} ∧ v ≠ w ∧ (TC.triangles.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, y}} ∧
    ¬(TC.chart {v, w, y} (TC.fst true {v, w, y} (v, s)) = e v ↔
      TC.chart {v, w, y} (TC.fst true {v, w, y} (w, s)) = e w)

/-- The turning with angles does not depend on the direction of the side. -/
theorem angledTurn_comm (hs : TC.IsSmoothAt s v w y) :
    TC.angledTurn s e p w v y = TC.angledTurn s e p v w y := by
  classical
  have h : ({w, v, y} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have r : paramDet (TC.chart {v, w, y}) f w v y = -paramDet (TC.chart {v, w, y}) f v w y :=
    Complex.triangleDet_swap _ _ _
  have key : TC.sideTurning s {v, w, y} true w v = -TC.sideTurning s {v, w, y} true v w := by
    by_cases hS : v ∈ S ∨ w ∈ S
    · simp [sideTurning, hS, Or.comm.1 hS]
    · push Not at hS
      simp only [sideTurning, hS.1, hS.2, or_self, if_false]
      exact (hs.1 hS.1 hS.2 true).1
  simp only [angledTurn, h, r, Real.sign_neg, key]
  ring

/-- Round a triangle with an exceptional corner only the rim turns. -/
theorem angledTurn_exceptional (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) (h2 : w ≠ y)
    (h3 : y ≠ v) (hy : y ∈ S) :
    TC.angledTurn s e p v w y + TC.angledTurn s e p w y v + TC.angledTurn s e p y v w =
      Real.sign (paramDet (TC.chart {v, w, y}) f v w y) *
        segTurn (TC.product true {v, w, y} s) v w := by
  classical
  obtain ⟨hf, -⟩ := TC.spec ht
  have hnS : v ∉ S ∧ w ∉ S :=
    ⟨fun hv => h3 ((TC.apart _ hf y (by simp) hy v (by simp)).1 hv).symm,
      fun hw => h2 ((TC.apart _ hf y (by simp) hy w (by simp)).1 hw)⟩
  have e1 : ({w, y, v} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have e2 : ({y, v, w} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have r1 : paramDet (TC.chart {v, w, y}) f w y v = paramDet (TC.chart {v, w, y}) f v w y :=
    Complex.triangleDet_rotate _ _ _
  have r2 : paramDet (TC.chart {v, w, y}) f y v w = paramDet (TC.chart {v, w, y}) f v w y :=
    (Complex.triangleDet_rotate _ _ _).symm
  simp only [angledTurn, e1, e2, r1, r2, sideTurning, hy, hnS.1, hnS.2, or_true, true_or, or_self,
    if_true, if_false]
  ring

/-- Round a triangle without exceptional corners the turnings with angles cancel. -/
theorem angledTurn_regular (hs : TC.IsSmoothAt s v w y) (hv : v ∉ S) (hw : w ∉ S) (hy : y ∉ S) :
    TC.angledTurn s e p v w y + TC.angledTurn s e p w y v + TC.angledTurn s e p y v w = 0 := by
  classical
  have e1 : ({w, y, v} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have e2 : ({y, v, w} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have r1 : paramDet (TC.chart {v, w, y}) f w y v = paramDet (TC.chart {v, w, y}) f v w y :=
    Complex.triangleDet_rotate _ _ _
  have r2 : paramDet (TC.chart {v, w, y}) f y v w = paramDet (TC.chart {v, w, y}) f v w y :=
    (Complex.triangleDet_rotate _ _ _).symm
  simp only [angledTurn, e1, e2, r1, r2, sideTurning, hv, hw, hy, or_self, if_false]
  linear_combination (Real.sign (paramDet (TC.chart {v, w, y}) f v w y)) * hs.2 hv hw hy true

/-- **A side of the boundary** turns `2 π` or `0` as the labels change or not. -/
theorem exists_angledTurn_boundary (hs : TC.IsSmoothAt s v w y)
    (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) (h1 : v ≠ w) (h2 : w ≠ y) (h3 : y ≠ v)
    (hv : v ∈ (C.boundary 2).space) (hw : w ∈ (C.boundary 2).space)
    (hseg : segment ℝ v w ⊆ (C.boundary 2).space) (hvS : v ∉ S) (hwS : w ∉ S) :
    ∃ n : ℤ, TC.angledTurn s e p v w y = (if TC.chart {v, w, y} (TC.fst true {v, w, y} (v, s)) = e v
      ↔ TC.chart {v, w, y} (TC.fst true {v, w, y} (w, s)) = e w then 0 else 2 * π) +
        n * (4 * π) := by
  classical
  obtain ⟨hf, hc, hN, -⟩ := TC.spec ht
  obtain ⟨-, a, ha⟩ := TC.near _ hf (TC.mem_triangles.1 ht).2 _ hf (TC.mem_triangles.1 ht).2
    ⟨v, by simp, by simp⟩
  simp only [Finset.coe_insert, Finset.coe_singleton] at ha
  have hne : paramDet (TC.chart {v, w, y}) f v w y ≠ 0 := by
    rw [paramDet, ha (subset_convexHull ℝ _ (by simp)), ha (subset_convexHull ℝ _ (by simp)),
      ha (subset_convexHull ℝ _ (by simp))]
    exact Complex.triangleDet_ne_zero_of_injOn (a := (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ))
      (affineIndependent_triangle hf h1 h2 h3) ((hc.injOn_param.mono hN).congr ha)
  have hsgn : Real.sign (paramDet (TC.chart {v, w, y}) f v w y) = 1 ∨
      Real.sign (paramDet (TC.chart {v, w, y}) f v w y) = -1 := by
    rcases hne.lt_or_gt with e' | e'
    exacts [Or.inr (Real.sign_of_neg e'), Or.inl (Real.sign_of_pos e')]
  simp only [angledTurn, sideTurning, cornerAngle, hv, hw, hvS, hwS, or_self, if_true, if_false,
    (hs.1 hvS hwS true).2 hseg, labelAngle]
  by_cases hA : TC.chart {v, w, y} (TC.fst true {v, w, y} (v, s)) = e v <;>
    by_cases hB : TC.chart {v, w, y} (TC.fst true {v, w, y} (w, s)) = e w <;>
      simp only [hA, hB, iff_self, iff_false, false_iff, not_true, if_true, if_false] <;>
        rcases hsgn with e' | e' <;> rw [e']
  all_goals first
    | (refine ⟨0, ?_⟩; push_cast; ring1)
    | (refine ⟨-1, ?_⟩; push_cast; ring1)

/-- **Cancellation across an interior side modulo `4 π`.** -/
theorem exists_angle_cancel (h : IsCutSurface X (regionAt X x₀) C f)
    (hP : ∀ z ∈ C.space, z ∉ S → IsPushOffAt W.space X C.space (C.boundary 2).space f P z)
    (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles)
    (ht' : ({v, w, y'} : Finset (Fin k → ℝ)) ∈ TC.triangles) (h1 : v ≠ w) (h2 : w ≠ y)
    (h3 : y ≠ v) (h2' : w ≠ y') (h3' : y' ≠ v) (hne : y ≠ y')
    (hw : w ∉ (C.boundary 2).space) :
    ∃ U : Set E, (v ∉ (C.boundary 2).space → U ∈ 𝓝[W.space] f v) ∧ U ∈ 𝓝[W.space] f w ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (e : (Fin k → ℝ) → E) (p : (Fin k → ℝ) → unitInterval → E),
        (v ∈ (C.boundary 2).space → e v ∈ P v s) →
        (v ∉ (C.boundary 2).space → v ∉ S → IsPairPath U X (P v s) (p v)) →
        (w ∉ S → IsPairPath U X (P w s) (p w)) →
          ∃ n : ℤ, TC.angledTurn s e p v w y + TC.angledTurn s e p v w y' = n * (4 * π) := by
  classical
  obtain ⟨hf, hc, hN, hC⟩ := TC.spec ht
  obtain ⟨hf', hc', hN', -⟩ := TC.spec ht'
  set t : Finset (Fin k → ℝ) := {v, w, y}
  set t' : Finset (Fin k → ℝ) := {v, w, y'}
  have h30 := (TC.mem_triangles.1 ht).2
  have h30' := (TC.mem_triangles.1 ht').2
  obtain ⟨hNt', a, ha⟩ := TC.near t hf h30 t' hf' h30' ⟨v, by simp [t], by simp [t']⟩
  obtain ⟨-, b, hb⟩ := TC.near t hf h30 t hf h30 ⟨v, by simp [t], by simp [t]⟩
  obtain ⟨-, a', ha'⟩ := TC.near t' hf' h30' t' hf' h30' ⟨v, by simp [t'], by simp [t']⟩
  simp only [t, t', Finset.coe_insert, Finset.coe_singleton] at hNt' ha hb ha'
  have hneg := paramDet_mul_neg hc hf hf' h1 h2 h3 h2' h3' hne hN hNt' hb ha
  have hopp : Real.sign (paramDet (TC.chart t) f v w y) =
      -Real.sign (paramDet (TC.chart t) f v w y') := by
    rcases mul_neg_iff.1 hneg with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      simp [Real.sign_of_pos, Real.sign_of_neg, e1, e2]
  by_cases hS : v ∈ S ∨ w ∈ S
  · -- a spoke
    refine ⟨W.space, fun _ => self_mem_nhdsWithin, self_mem_nhdsWithin,
      Eventually.of_forall fun s e p _ _ _ => ⟨0, ?_⟩⟩
    obtain ⟨x, hxS, hxt, hxt'⟩ : ∃ x ∈ S, x ∈ t ∧ x ∈ t' := by
      rcases hS with hS | hS
      exacts [⟨v, hS, by simp [t], by simp [t']⟩, ⟨w, hS, by simp [t], by simp [t']⟩]
    have hchart : TC.chart t' = TC.chart t := (TC.centre t' hf' h30' t hf h30 x hxS hxt' hxt).1
    have hnB : v ∉ (C.boundary 2).space := (TC.apart t hf x hxt hxS v (by simp [t])).2
    simp only [angledTurn, sideTurning, cornerAngle, hS, hnB, hw, if_true, if_false, t, t']
      at hopp hchart ⊢
    rw [hchart, hopp]
    push_cast
    ring
  push Not at hS
  have hind := affineIndependent_triangle hf' h1 h2' h3'
  have hsub : convexHull ℝ ({v, w, y'} : Set (Fin k → ℝ)) ⊆ TC.domain t ∩ TC.domain t' :=
    subset_inter hNt' hN'
  have hedge : ({v, w} : Finset (Fin k → ℝ)) ∈ TC.K.faces :=
    TC.K.down_closed hf (by intro z; simp [t]; tauto) (Finset.insert_nonempty _ _)
  have hseg : segment ℝ v w ⊆ convexHull ℝ {v, w, y} :=
    segment_subset_convexHull (by simp) (by simp)
  have hPseg : ∀ z ∈ segment ℝ v w,
      IsPushOffAt W.space X C.space (C.boundary 2).space f P z := fun z hz =>
    hP z (hC (hseg hz)) (TC.notMem_exceptional hedge (by simp [hS.1, hS.2])
      (by rwa [Finset.coe_pair, convexHull_pair]))
  have hbound := TC.side_inter_boundary ht' h1 h2' h3' hw
  by_cases hv : v ∈ (C.boundary 2).space
  · have hvN : v ∈ TC.domain t ∧ v ∈ TC.domain t' :=
      ⟨hN (subset_convexHull ℝ _ (by simp)), hN' (subset_convexHull ℝ _ (by simp))⟩
    obtain ⟨U, hU, hev⟩ := hc.exists_angle_boundary hc' h hind hsub ha ha' hv hbound.1 h1.symm
      hPseg (hc.mem_nhds v hvN.1) (hc'.mem_nhds v hvN.2) (hseg.trans hN)
      ((segment_subset_convexHull (by simp) (by simp) :
        segment ℝ v w ⊆ convexHull ℝ {v, w, y'}).trans hN')
      (TC.lift t hf h30 ⟨v, by simp [t], hv⟩ true) (TC.lift t' hf' h30' ⟨v, by simp [t'], hv⟩ true)
    refine ⟨U, fun h' => absurd hv h', hU, ?_⟩
    filter_upwards [hev] with s hs e p hev' _ hpw
    obtain ⟨n, hn⟩ := hs (e v) (p w) (hev' hv) (hpw hS.2)
    refine ⟨n, ?_⟩
    have hp : TC.product true t s =
          liftProduct (TC.kind t) (TC.fst true t) (TC.snd true t) s ∧
        TC.product true t' s = liftProduct (TC.kind t') (TC.fst true t') (TC.snd true t') s :=
      ⟨by rw [product, if_pos ⟨v, by simp [t], hv⟩], by rw [product, if_pos ⟨v, by simp [t'], hv⟩]⟩
    simp only [angledTurn, sideTurning, cornerAngle, hS.1, hS.2, hv, hw, or_self, if_true,
      if_false]
    rw [hp.1, hp.2, hopp]
    linear_combination hn
  · obtain ⟨U, hUv, hUw, hev⟩ := hc.exists_angle_interior hc' h hind hsub ha ha'
      (hbound.2 hv) hPseg
    refine ⟨U, fun _ => hUv, hUw, ?_⟩
    filter_upwards [hev,
      TC.eventually_product_side h (fun _ => hP) ht h1 h2 h3 hv hw hS.1 hS.2,
      TC.eventually_product_side h (fun _ => hP) ht' h1 h2' h3' hv hw hS.1 hS.2]
      with s hs hpr hpr' e p _ hpv hpw
    obtain ⟨n, hn⟩ := hs (p v) (p w) (hpv hv hS.1) (hpw hS.2)
    refine ⟨n, ?_⟩
    simp only [angledTurn, sideTurning, cornerAngle, hS.1, hS.2, hv, hw, or_self, if_false]
    rw [hpr true, hpr' true, hopp]
    linear_combination hn

open scoped Classical in
/-- The sides along which the chosen points change their labels. -/
def swappedSides (s : ℝ) (e : (Fin k → ℝ) → E) : Finset (Finset (Fin k → ℝ)) :=
  (TC.triangles.biUnion fun t => t.powersetCard 2).filter (TC.IsSwappedSide s e)

/-- **The total.**  The exponents in all are half the number of changes of label, up to an
integer. -/
theorem eventually_sum_exponents (h : IsCutSurface X (regionAt X x₀) C f)
    (hS : ↑S ⊆ C.space \ (C.boundary 2).space)
    (hP : ∀ z ∈ C.space, z ∉ S → IsPushOffAt W.space X C.space (C.boundary 2).space f P z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ e : (Fin k → ℝ) → E,
      (∀ z ∈ (C.boundary 2).space, {z} ∈ TC.K.faces → e z ∈ P z s) →
        ∃ n : ℤ, ∑ x ∈ S, c x = ((TC.swappedSides s e).card : ℝ) / 2 + n := by
  classical
  set B := (C.boundary 2).space
  set T := TC.triangles
  set V₀ : Finset (Fin k → ℝ) := T.biUnion id
  set I : Finset ((Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) := V₀ ×ˢ V₀ ×ˢ V₀
  have hcancel : ∀ v w y y', ({v, w, y} : Finset (Fin k → ℝ)) ∈ T →
      ({v, w, y'} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ y → y ≠ v → w ≠ y' → y' ≠ v → y ≠ y' →
      w ∉ B → ∃ U : Set E, (v ∉ B → U ∈ 𝓝[W.space] f v) ∧ U ∈ 𝓝[W.space] f w ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (e : (Fin k → ℝ) → E) (p : (Fin k → ℝ) → unitInterval → E),
          (v ∈ B → e v ∈ P v s) → (v ∉ B → v ∉ S → IsPairPath U X (P v s) (p v)) →
          (w ∉ S → IsPairPath U X (P w s) (p w)) →
            ∃ n : ℤ, TC.angledTurn s e p v w y + TC.angledTurn s e p v w y' = n * (4 * π) :=
    fun v w y y' ht ht' h1 h2 h3 h2' h3' hne hw =>
      TC.exists_angle_cancel h hP ht ht' h1 h2 h3 h2' h3' hne hw
  choose! U hUv hUw hUev using hcancel
  let good : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → Prop := fun v w y y' =>
    ({v, w, y} : Finset (Fin k → ℝ)) ∈ T ∧ ({v, w, y'} : Finset (Fin k → ℝ)) ∈ T ∧ v ≠ w ∧
      w ≠ y ∧ y ≠ v ∧ w ≠ y' ∧ y' ≠ v ∧ y ≠ y' ∧ w ∉ B
  let Ufull : (Fin k → ℝ) → Set E := fun z => ⋂ i ∈ (↑(V₀ ×ˢ I) :
      Set ((Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ))),
    {a | good i.1 i.2.1 i.2.2.1 i.2.2.2 → (z = i.1 ∧ z ∉ B ∨ z = i.2.1) →
      a ∈ U i.1 i.2.1 i.2.2.1 i.2.2.2}
  have hUfull : ∀ z, Ufull z ∈ 𝓝[W.space] f z := fun z => by
    refine (biInter_mem (V₀ ×ˢ I).finite_toSet).2 fun ⟨v, w, y, y'⟩ _ => ?_
    by_cases hg : good v w y y' ∧ (z = v ∧ z ∉ B ∨ z = w)
    · obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, hz⟩ := hg
      rcases hz with ⟨rfl, hzB⟩ | rfl
      · exact mem_of_superset (hUv z w y y' g1 g2 g3 g4 g5 g6 g7 g8 g9 hzB) fun a ha _ _ => ha
      · exact mem_of_superset (hUw v z y y' g1 g2 g3 g4 g5 g6 g7 g8 g9) fun a ha _ _ => ha
    · exact univ_mem' fun a hg' hz => absurd ⟨hg', hz⟩ hg
  have hjoin : ∀ z ∈ V₀, z ∉ B → ∃ U' ∈ 𝓝[W.space] f z,
      ∀ a ∈ U' \ X, ∀ a' ∈ U' \ X, JoinedIn {b | b ∈ Ufull z ∧ b ∉ X} a a' := fun z hz hzB => by
    obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨hf, h30⟩ := TC.mem_triangles.1 ht
    obtain ⟨hN, -⟩ := TC.near t hf h30 t hf h30 ⟨z, hzt, hzt⟩
    exact (TC.isChart t hf h30).exists_joined_off h (hN (subset_convexHull ℝ _ hzt)) hzB (hUfull z)
  choose! U' hU' hjoined using hjoin
  have hVC : ∀ z ∈ V₀, z ∈ C.space := fun z hz => by
    obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.1 hz
    exact TC.space_eq ▸ mem_space_iff.2
      ⟨t, (TC.mem_triangles.1 ht).1, subset_convexHull ℝ _ hzt⟩
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ V₀, z ∉ B → z ∉ S → ∀ a ∈ P z s, a ∈ U' z \ X := by
    refine V₀.eventually_all.2 fun z hz => ?_
    by_cases hzB : z ∈ B
    · exact Eventually.of_forall fun s h' => absurd hzB h'
    by_cases hzS : z ∈ S
    · exact Eventually.of_forall fun s _ h' => absurd hzS h'
    filter_upwards [eventually_pair_forall isCompact_singleton
      (singleton_subset_iff.2 (hVC z hz))
      (fun z' hz' => mem_singleton_iff.1 hz' ▸ hP z (hVC z hz) hzS) (p := fun _ a => a ∈ U' z)
      fun z' hz' => tendsto_snd.eventually (mem_singleton_iff.1 hz' ▸ hU' z hz hzB)]
      with s hs _ _ a ha
    obtain ⟨h1, -, h2⟩ := hs z rfl a ha
    exact ⟨h1, fun hX => hzB (h2.1 hX)⟩
  have hsmooth : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i ∈ I,
      ({i.1, i.2.1, i.2.2} : Finset (Fin k → ℝ)) ∈ T → TC.IsSmoothAt s i.1 i.2.1 i.2.2 := by
    refine I.eventually_all.2 fun i _ => ?_
    by_cases hi : ({i.1, i.2.1, i.2.2} : Finset (Fin k → ℝ)) ∈ T
    · exact (TC.eventually_isSmoothAt h (fun _ => hP) hi).mono fun s hs _ => hs
    · exact Eventually.of_forall fun s h' => absurd h' hi
  have hside : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i ∈ V₀ ×ˢ I, good i.1 i.2.1 i.2.2.1 i.2.2.2 →
      ∀ (e : (Fin k → ℝ) → E) (p : (Fin k → ℝ) → unitInterval → E),
        (i.1 ∈ B → e i.1 ∈ P i.1 s) →
        (i.1 ∉ B → i.1 ∉ S →
          IsPairPath (U i.1 i.2.1 i.2.2.1 i.2.2.2) X (P i.1 s) (p i.1)) →
        (i.2.1 ∉ S → IsPairPath (U i.1 i.2.1 i.2.2.1 i.2.2.2) X (P i.2.1 s) (p i.2.1)) →
          ∃ n : ℤ, TC.angledTurn s e p i.1 i.2.1 i.2.2.1 +
            TC.angledTurn s e p i.1 i.2.1 i.2.2.2 = n * (4 * π) := by
    refine (V₀ ×ˢ I).eventually_all.2 fun i _ => ?_
    by_cases hg : good i.1 i.2.1 i.2.2.1 i.2.2.2
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg
      exact (hUev _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9).mono fun s hs _ => hs
    · exact Eventually.of_forall fun s h' => absurd h' hg
  filter_upwards [hnear, hsmooth, hside,
    S.eventually_all.2 fun x hx => TC.eventually_star h hx] with s hnear hsmooth hside hstar e he
  -- the paths
  have hpath : ∀ z, ∃ p : unitInterval → E, z ∈ V₀ → z ∉ B → z ∉ S →
      IsPairPath (Ufull z) X (P z s) p := fun z => by
    obtain ⟨a, b, hab⟩ := Sym2.exists.1 ⟨P z s, rfl⟩
    by_cases hz : z ∈ V₀ ∧ z ∉ B ∧ z ∉ S
    · obtain ⟨hz0, hzB, hzS⟩ := hz
      have j1 := hjoined z hz0 hzB a (hnear z hz0 hzB hzS a (hab ▸ Sym2.mem_mk_left _ _)) b
        (hnear z hz0 hzB hzS b (hab ▸ Sym2.mem_mk_right _ _))
      exact ⟨j1.somePath, fun _ _ _ => ⟨j1.somePath.continuous, fun t => j1.somePath_mem t,
        by rw [j1.somePath.source, j1.somePath.target, hab]⟩⟩
    · exact ⟨fun _ => a, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hz⟩
  choose p hp using hpath
  set D := TC.angledTurn s e p
  have hV : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T → v ∈ V₀ ∧ w ∈ V₀ ∧ y ∈ V₀ :=
    fun {v w y} ht => ⟨Finset.mem_biUnion.2 ⟨_, ht, by simp⟩,
      Finset.mem_biUnion.2 ⟨_, ht, by simp⟩, Finset.mem_biUnion.2 ⟨_, ht, by simp⟩⟩
  have hsm : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T → TC.IsSmoothAt s v w y :=
    fun {v w y} ht => hsmooth (v, w, y) (by simp [I, hV ht]) ht
  have hperm : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T →
      ({w, v, y} : Finset (Fin k → ℝ)) ∈ T := fun {v w y} ht => by
    rwa [show ({w, v, y} : Finset (Fin k → ℝ)) = {v, w, y} by ext z; simp; tauto]
  have hvert : ∀ {z}, z ∈ V₀ → {z} ∈ TC.K.faces := fun {z} hz => by
    obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.1 hz
    exact TC.K.down_closed (TC.mem_triangles.1 ht).1 (Finset.singleton_subset_iff.2 hzt)
      (Finset.singleton_nonempty z)
  -- the sides
  let A : Finset (Fin k → ℝ) → ℝ → Prop := fun d r =>
    ∃ n : ℤ, r = (if TC.IsSwappedSide s e d then 2 * π else 0) + n * (4 * π)
  have hA : ∀ v w y, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ y → y ≠ v →
      (T.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, y}} ∧ A {v, w} (D v w y) ∨
        ∃ y', y' ≠ y ∧ y' ≠ v ∧ y' ≠ w ∧
          (T.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, y}, {v, w, y'}} ∧
          A {v, w} (D v w y + D v w y') := by
    intro v w y ht h1 h2 h3
    rcases TC.side_cases ht h1 with ⟨hv, hw, hseg, hfil⟩ | ⟨hint, y', n1, n2, n3, ht', hfil⟩
    · refine Or.inl ⟨hfil, ?_⟩
      obtain ⟨n, hn⟩ := TC.exists_angledTurn_boundary (e := e) (p := p) (hsm ht) ht h1 h2 h3 hv hw
        hseg (fun hvS => (hS hvS).2 hv) fun hwS => (hS hwS).2 hw
      refine ⟨n, hn.trans ?_⟩
      congr 1
      by_cases hiff : TC.chart {v, w, y} (TC.fst true {v, w, y} (v, s)) = e v ↔
          TC.chart {v, w, y} (TC.fst true {v, w, y} (w, s)) = e w
      · rw [if_pos hiff, if_neg]
        rintro ⟨v', w', y'', hd, -, hfil', hne'⟩
        have hv' : v ∈ ({v', w'} : Finset (Fin k → ℝ)) := hd ▸ Finset.mem_insert_self v {w}
        have hw' : w ∈ ({v', w'} : Finset (Fin k → ℝ)) := hd ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv' hw'
        rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
        · exact h1 rfl
        · rw [hfil] at hfil'
          exact hne' (Finset.singleton_injective hfil' ▸ hiff)
        · rw [show (T.filter fun t => w ∈ t ∧ v ∈ t) = T.filter fun t => v ∈ t ∧ w ∈ t from
            Finset.filter_congr fun t _ => and_comm, hfil] at hfil'
          exact hne' (Finset.singleton_injective hfil' ▸ hiff.symm)
        · exact h1 rfl
      · rw [if_neg hiff, if_pos ⟨v, w, y, rfl, h1, hfil, hiff⟩]
    refine Or.inr ⟨y', n1, n2, n3, hfil, ?_⟩
    have hns : ¬TC.IsSwappedSide s e {v, w} := by
      rintro ⟨v', w', y'', hd, hne', hfil', -⟩
      have hv' : v ∈ ({v', w'} : Finset (Fin k → ℝ)) := hd ▸ Finset.mem_insert_self v {w}
      have hw' : w ∈ ({v', w'} : Finset (Fin k → ℝ)) := hd ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv' hw'
      have hcard : ({{v, w, y}, {v, w, y'}} : Finset (Finset (Fin k → ℝ))).card = 2 := by
        refine Finset.card_pair fun e' => ?_
        have : y' ∈ ({v, w, y} : Finset (Fin k → ℝ)) := e' ▸ by simp
        simp [n1, n2, n3] at this
      rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
      · exact h1 rfl
      · rw [← hfil, hfil', Finset.card_singleton] at hcard
        exact absurd hcard (by norm_num)
      · rw [← hfil, show (T.filter fun t => v ∈ t ∧ w ∈ t) = T.filter fun t => w ∈ t ∧ v ∈ t from
          Finset.filter_congr fun t _ => and_comm, hfil', Finset.card_singleton] at hcard
        exact absurd hcard (by norm_num)
      · exact h1 rfl
    have key : ∀ a b, ({a, b, y} : Finset (Fin k → ℝ)) ∈ T →
        ({a, b, y'} : Finset (Fin k → ℝ)) ∈ T → a ≠ b → b ≠ y → y ≠ a → b ≠ y' → y' ≠ a →
        b ∉ B → ∃ n : ℤ, D a b y + D a b y' = n * (4 * π) := by
      intro a b hta htb g3 g4 g5 g6 g7 g9
      have hg : good a b y y' := ⟨hta, htb, g3, g4, g5, g6, g7, n1.symm, g9⟩
      obtain ⟨ha, hb, hy⟩ := hV hta
      have hi : (a, b, y, y') ∈ V₀ ×ˢ I := by simp [I, ha, hb, hy, (hV htb).2.2]
      refine hside _ hi hg e p (fun haB => he a haB (hvert ha))
        (fun hB' hS' => (hp a ha hB' hS').mono fun z hz => ?_)
        fun hS' => (hp b hb g9 hS').mono fun z hz => ?_
      · exact mem_iInter₂.1 hz _ (Finset.mem_coe.2 hi) hg (Or.inl ⟨rfl, hB'⟩)
      · exact mem_iInter₂.1 hz _ (Finset.mem_coe.2 hi) hg (Or.inr rfl)
    simp only [A, if_neg hns, zero_add]
    by_cases hw : w ∈ B
    · have hv : v ∉ B := hint.resolve_right (not_not.2 hw)
      have := key w v (hperm ht) (hperm ht') h1.symm h3.symm h2.symm n2.symm n3 hv
      simp only [D] at this ⊢
      rwa [TC.angledTurn_comm (hsm ht), TC.angledTurn_comm (hsm ht')] at this
    · exact key v w ht ht' h1 h2 h3 n3.symm n2 hw
  -- the sum over the triangles
  let h' : (Fin k → ℝ) → Finset (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun x t v w => Real.sign (paramDet (TC.chart t) f v w x) * segTurn (TC.product true t s) v w
  let Ψ : Finset (Fin k → ℝ) → ℝ := fun t => ∑ x ∈ S, if x ∈ t then rimSum x (h' x t) t else 0
  let Φ : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun v w y =>
    (1 / 2 : ℝ) * (D v w y + D w v y)
  have hΦ : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T → Φ v w y = D v w y :=
    fun {v w y} ht => by
      simp only [Φ, D, TC.angledTurn_comm (hsm ht)]; ring
  obtain ⟨G, hG, hsum⟩ := exists_sum_sides_eq (T := T) (fun t ht => (TC.mem_triangles.1 ht).2)
    (Φ := Φ) (Ψ := Ψ) (A := A) (fun v w y => by simp only [Φ]; ring)
    (fun v w y ht h1 h2 h3 => by
      have e1 : ({w, y, v} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
      have e2 : ({y, v, w} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
      have ht1 : ({w, y, v} : Finset (Fin k → ℝ)) ∈ T := e1 ▸ ht
      have ht2 : ({y, v, w} : Finset (Fin k → ℝ)) ∈ T := e2 ▸ ht
      rw [hΦ ht, hΦ ht1, hΦ ht2]
      have hexc : ∀ a b x, ({a, b, x} : Finset (Fin k → ℝ)) ∈ T → a ≠ b → b ≠ x → x ≠ a → x ∈ S →
          Ψ {a, b, x} = D a b x + D b x a + D x a b := by
        intro a b x hta g1 g2 g3 hx
        have hta' := hperm hta
        have i1 := TC.angledTurn_exceptional (s := s) (e := e) (p := p) hta g2 g3 hx
        have i2 := TC.angledTurn_exceptional (s := s) (e := e) (p := p) hta' g3.symm g2.symm hx
        have c1 := TC.angledTurn_comm (e := e) (p := p) (hsm hta)
        have hbx : ({b, x, a} : Finset (Fin k → ℝ)) ∈ T := by
          rwa [show ({b, x, a} : Finset (Fin k → ℝ)) = {a, b, x} by ext z; simp; tauto]
        have hxa : ({x, a, b} : Finset (Fin k → ℝ)) ∈ T := by
          rwa [show ({x, a, b} : Finset (Fin k → ℝ)) = {a, b, x} by ext z; simp; tauto]
        have c2 := TC.angledTurn_comm (e := e) (p := p) (hsm hbx)
        have c3 := TC.angledTurn_comm (e := e) (p := p) (hsm hxa)
        simp only [Ψ]
        rw [Finset.sum_eq_single x (fun z hz hzx => if_neg fun hzt => hzx
          ((TC.apart _ (TC.mem_triangles.1 hta).1 x (by simp) hx z hzt).1 hz))
          (fun hn => absurd hx hn), if_pos (by simp : x ∈ ({a, b, x} : Finset (Fin k → ℝ))),
          rimSum_triangle g1 g2 g3]
        rw [show ({b, a, x} : Finset (Fin k → ℝ)) = {a, b, x} by ext z; simp; tauto] at i2
        simp only [h', D]
        linear_combination -(1 / 2 : ℝ) * i1 - (1 / 2 : ℝ) * i2 + (1 / 2 : ℝ) * c1 +
          (1 / 2 : ℝ) * c2 + (1 / 2 : ℝ) * c3
      by_cases hy : y ∈ S
      · exact hexc v w y ht h1 h2 h3 hy
      by_cases hv : v ∈ S
      · have := hexc w y v ht1 h2 h3 h1 hv
        rw [e1] at this
        linarith
      by_cases hw : w ∈ S
      · have := hexc y v w ht2 h3 h1 h2 hw
        rw [e2] at this
        linarith
      rw [TC.angledTurn_regular (hsm ht) hv hw hy]
      refine Finset.sum_eq_zero fun x hx => if_neg fun hxt => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
      rcases hxt with rfl | rfl | rfl <;> contradiction)
    (fun v w y ht h1 h2 h3 => by
      rw [hΦ ht]
      rcases hA v w y ht h1 h2 h3 with h' | ⟨y', n1, n2, n3, hfil, h0⟩
      · exact Or.inl h'
      · have ht' : ({v, w, y'} : Finset (Fin k → ℝ)) ∈ T :=
          (Finset.mem_filter.1 (hfil.symm ▸ by simp :
            ({v, w, y'} : Finset (Fin k → ℝ)) ∈ T.filter fun t => v ∈ t ∧ w ∈ t)).1
        exact Or.inr ⟨y', n1, n2, n3, hfil, by rw [hΦ ht']; exact h0⟩)
  have hleft : ∑ t ∈ T, Ψ t = 4 * π * ∑ x ∈ S, c x := by
    simp only [Ψ]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_filter]
    exact hstar x hx true
  choose! m hm using hG
  rw [hleft, Finset.sum_congr rfl hm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul, ← Finset.sum_mul] at hsum
  refine ⟨∑ d ∈ T.biUnion fun t => t.powersetCard 2, m d, ?_⟩
  push_cast
  rw [swappedSides]
  have hpi : (4 * π) ≠ 0 := by positivity
  refine mul_left_cancel₀ hpi (hsum.trans ?_)
  ring

end TriangleCharts

end FurtherTheory.RegionGleam

end
