/-
Perturbations of the equation of anti-self-duality near the walls between two links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CarriedInside
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Restretch
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.WallSlices

/-!
# Perturbations near walls

In the part between two links of a cube the neighbourhood of a wall is a piece of a cylinder.  Slice
terms with a weight which depends on the time are perturbations there.  Perturbations which live
near two walls are carried to the parts between other links.

## Main results

* `FurtherProofs.Orbifold.IsClockCube.exists_sliceTerm`: slice terms near a wall.
* `FurtherProofs.Orbifold.IsClockCube.exists_isPairTerm_smul`: perturbations of pairs of links.
* `FurtherProofs.Orbifold.IsClockCube.exists_isPairTerm`: they are carried to other parts.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube

section Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {r : ℝ}
  {w : ∀ k, Wall F (N k) r} {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁}
  {W : F₁.Ends N ε}

/-- **Identifications with a piece** between walls for other metrics. -/
theorem IsPiece.exists_isIdentification_stretch (h : IsPiece w W) {G : T.Stretch} {G₁ : T₁.Stretch}
    {U : Set M} (hU : IsOpen U) (hUw : ∀ x ∈ U, ∀ k, ε k * (w k).place x < r + 1)
    (hG : ∀ x : O, (x : M) ∈ U → ∀ k, (x : M) ∈ (w k).core →
      G.toFun x = G₁.toFun x * (w k).metric.toFun x)
    (hG' : ∀ x : O, (x : M) ∈ U → (∀ k, (x : M) ∉ (w k).core) → G.toFun x = G₁.toFun x) :
    ∃ j : OpenPartialHomeomorph M O, j.source = U ∧ (∀ x ∈ U, (j x : M) = x) ∧
      (F.stretch G).toMetricBundle.IsIdentification (F₁.stretch G₁).toMetricBundle j := by
  obtain ⟨G₂, i, h1, h1', hi, hi', hi''⟩ := h.exists_isIdentification
  set j := i.restrOpen _ (hU.preimage continuous_subtype_val)
  have hj : (F₁.stretch G₁).toMetricBundle.IsIdentification (F.stretch G).toMetricBundle j := by
    refine MetricBundle.IsIdentification.restretch (hi''.restrOpen _) fun x hx => ?_
    show G.toFun (i x) = _ * G₂.toFun (i x)
    rw [hi' x hx.1]
    by_cases hx' : ∃ k, (x : M) ∈ (w k).core
    · obtain ⟨k, hk⟩ := hx'
      rw [hG x hx.2 k hk, h1 k x hk]
    · push Not at hx'
      rw [hG' x hx.2 hx', h1' x hx', mul_one]
  have h2 {x : M} (hx : x ∈ U) : ∃ y ∈ j.source, (y : M) = x ∧ j y = x := by
    have h3 : (⟨x, h.mem_iff.2 fun k => (hUw x hx k).trans (by linarith)⟩ : O) ∈ i.source :=
      hi.superset (hUw x hx)
    exact ⟨_, ⟨h3, hx⟩, rfl, hi' _ h3⟩
  refine ⟨j.symm, Subset.antisymm (fun x hx => ?_) fun x hx => ?_, fun x hx => ?_, hj.symm⟩
  · have h3 := j.map_target hx
    exact (hi' _ h3.1).symm.trans (j.right_inv hx) ▸ h3.2
  · obtain ⟨y, hy, -, hyx⟩ := h2 hx
    exact hyx ▸ j.map_source hy
  · obtain ⟨y, hy, rfl, hyx⟩ := h2 hx
    nth_rewrite 1 [← hyx]
    rw [j.left_inv hy]

/-- Points near a wall lie in its core. -/
private theorem Wall.mem_core {N : SliceDatum J} (k : Wall F N r) {x : M}
    (hx : |k.place x| < r + 4) : x ∈ k.core :=
  k.target_subset (k.mem_target_iff.2 hx)

/-- The place of a point near a wall. -/
private theorem Wall.place_map_of_abs_lt {N : SliceDatum J} (k : Wall F N r) {a : ℝ}
    (ha : |a| < r + 4) (y : N.Slice) : k.place (k.map (a, y)) = a :=
  k.place_map (k.source_eq.superset ⟨abs_lt.1 ha, mem_univ y⟩)

end Piece

/-- The series with the coefficients `a • x` is a multiple of a slice term. -/
private theorem TermSpace.exists_value_eq {N : SliceDatum (𝓡 3)} (V : TermSpace N) (x : SumSpace) :
    ∃ X : SliceTerm N.bundle, ∀ (a : ℝ) {B}, N.bundle.IsConnection B → ∀ y,
      V.value 0 (a • x) B y = a • X.toFun B y := by
  obtain ⟨C, hC⟩ := V.exists_hasSum ‖x‖₊
  obtain ⟨X, -, hX⟩ := hC x le_rfl
  refine ⟨X, fun a {B} hB y => ?_⟩
  rw [TermSpace.value, zero_smul, zero_add, ← ((hX B hB y).const_smul a).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [smul_smul, ← mul_div_assoc]
  rfl

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin n → Fin (m + 2)) → FloerSlice}
  {B : Set (Fin n → Fin (m + 2))} {K : ∀ v : B, Wall F (S v).datum r} {t : M → ℝ} {g : ℝ × ℝ → ℝ}
  {q : (Fin n → Fin (m + 2)) → M → ℝ} {v u s w v' u' : B} {V : ∀ s : B, TermSpace (S s).datum}
  {β α : ℝ → SumSpace}

open Classical in
/-- The connection on a slice near a wall in the frames of another metric. -/
private theorem Passage.wallSlice_eq (p : Passage (K v) (K u)) {G : p.frame.Stretch} {x : p.part}
    {a y} (hx : (x : M) = (K s).map (a, y))
    (hG : G.toFun x = if s = v ∨ s = u then 1 else (K s).metric.toFun x) (A : p.part → FormSpace) :
    p.wallSlice s A a y = WithLp.toLp 2 fun i => G.components A x i.succ := by
  have h : (K s).map (a, y) ∈ p.part := hx ▸ x.2
  obtain rfl : x = ⟨_, h⟩ := Subtype.ext hx
  refine (dif_pos h).trans (PiLp.ext fun i => ?_)
  show _ = ∑ l, G.toFun _ i.succ l • A _ l
  rw [hG]

namespace IsClockCube

variable (h : IsClockCube t g q K) (hr : 0 < r)
include h hr

open Classical in
/-- Inside of a passage the metric of a wall is the given one off a compact set. -/
private theorem exists_isCompact (hu : u ≤ s) (hv : s ≤ v) (p : Passage (K v) (K u)) :
    ∃ k : Set p.part, IsCompact k ∧ ∀ x ∉ k,
      (if s = v ∨ s = u then 1 else (K s).metric.toFun x) = 1 := by
  by_cases hs : s = v ∨ s = u
  · exact ⟨∅, isCompact_empty, fun x _ => if_pos hs⟩
  refine ⟨Subtype.val ⁻¹' (K s).core, Topology.IsInducing.subtypeVal.isCompact_preimage'
    (K s).isCompact_core fun x hx => ?_, fun x hx => (if_neg hs).trans ((K s).metric_eq_one hx)⟩
  push Not at hs
  rw [Subtype.range_coe]
  refine p.isPiece.mem_iff.2 (Sum.rec (fun _ => ?_) fun _ => ?_)
  · show -1 * (K v).place x < r + 3
    linarith [h.le_place (hv.lt_of_ne hs.1) hx]
  · show 1 * (K u).place x < r + 3
    linarith [h.place_le (hu.lt_of_ne' hs.2) hx]

/-- **Slice terms near a wall** are perturbations between two links. -/
theorem exists_sliceTerm (hu : u ≤ s) (hv : s ≤ v) (p : Passage (K v) (K u))
    (P₀ : SliceTerm (S s).datum.bundle) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {a b : ℝ}
    (ha : -(r + 4) < a) (hb : b < r + 4) (hav : s = v → -(r + 1) < a) (hbu : s = u → b < r + 1)
    (hφs : tsupport φ ⊆ Icc a b) :
    ∃ P : Perturbation p.bundle, P.IsInside {x | (K s).place x ∈ Icc a b} ∧
      ∀ {A}, p.bundle.IsConnection A → ∀ {q y} (h : (K s).map (q, y) ∈ p.part), |q| < r + 4 →
        P.toFun A ⟨(K s).map (q, y), h⟩ =
          φ q • liftForm (P₀.toFun (p.wallSlice s A q) y) := by
  obtain ⟨G, j, hj, hjs, hjc, hG⟩ := p.exists_isIdentification h hr hu hv
  obtain ⟨k, hk, hGk⟩ := h.exists_isCompact hr hu hv p
  have h0 {c : ℝ} (hc : c ∈ Icc a b) : |c| < r + 4 :=
    abs_lt.2 ⟨ha.trans_le hc.1, hc.2.trans_lt hb⟩
  have hC : IsCompact (Icc a b ×ˢ univ : Set (ℝ × (S s).Space)) := isCompact_Icc.prod isCompact_univ
  have hCj : Icc a b ×ˢ univ ⊆ j.source := fun z hz => hjs.superset ⟨h0 hz.1,
    fun h => (hav h).trans_le hz.1.1, fun h => hz.1.2.trans_lt (hbu h)⟩
  have hφ' (m : ℕ) : ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C := by
    simp only [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ((show HasCompactSupport φ from isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ)
      hφs).iteratedFDeriv m).exists_bound_of_continuous
        (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  obtain ⟨P, hP, hPA⟩ := QuaternionBundle.exists_isInside_image hk
    (fun x hx => (hG x).trans (hGk x hx)) hj hC hCj (Q := P₀.perturbation φ hφ hφ')
    ⟨fun z hz => ⟨hφs hz, mem_univ _⟩, fun hfg z _ =>
      P₀.majorant_perturbation_congr hφ hφ' fun hz' y => hfg ⟨hφs hz', mem_univ y⟩⟩
  have h3 : j '' (Icc a b ×ˢ univ) = {x : p.part | (K s).place x ∈ Icc a b} := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩
      show (K s).place (j z) ∈ Icc a b
      rw [hjc z (hCj hz), (K s).place_map_of_abs_lt (h0 hz.1)]
      exact hz.1
    · have h4 : (x : M) ∈ (K s).map.target := (K s).mem_target_iff.2 (h0 hx)
      have h5 := (K s).map.right_inv h4
      have h6 : ((K s).map.symm x).1 ∈ Icc a b := by
        rw [← (K s).place_map ((K s).map.map_target h4), h5]
        exact hx
      exact ⟨_, ⟨h6, mem_univ _⟩, Subtype.ext ((hjc _ (hCj ⟨h6, mem_univ _⟩)).trans h5)⟩
  refine ⟨P, h3 ▸ hP, fun {A} hA {c y} hc hc' => ?_⟩
  by_cases hcab : c ∈ Icc a b
  · obtain ⟨A', hA', hAA'⟩ := hA.exists_eq_components hj hC hCj
    have h4 (y : (S s).Space) : (c, y) ∈ Icc a b ×ˢ univ := ⟨hcab, mem_univ y⟩
    have h5 : p.wallSlice s A c = InstantonKnot.timeSlice A' c := funext fun y =>
      (p.wallSlice_eq (hjc _ (hCj (h4 y))) (hG _) A).trans
        (congrArg (fun v : FormSpace => WithLp.toLp 2 fun i : Fin 3 => v i.succ) (hAA' _ (h4 y)))
    have h6 : j (c, y) = ⟨_, hc⟩ := Subtype.ext (hjc _ (hCj (h4 y)))
    rw [← h6, hPA hA hA' hAA' _ (h4 y), h5]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport fun h4 => hcab (hφs h4), zero_smul]
    refine P.eq_zero fun h4 => hcab ?_
    have h5 := hP.support_subset h4
    rw [h3, mem_ofPred_eq, (K s).place_map_of_abs_lt hc'] at h5
    exact h5

/-- **Perturbations of a pair** of links which are multiples of given ones at all times. -/
theorem exists_isPairTerm_smul (hu : u ≤ w) (hw : w < s) (hv : s ≤ v) (p : Passage (K v) (K u))
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφs : tsupport φ ⊆ Icc (1 / 4) (3 / 4)) (hψs : tsupport ψ ⊆ Icc (1 / 4) (3 / 4))
    (x y : SumSpace) : ∃ P, p.IsPairTerm V s w (fun a => φ a • x) (fun a => ψ a • y) P := by
  obtain ⟨X, hX⟩ := (V s).exists_value_eq x
  obtain ⟨Y, hY⟩ := (V w).exists_value_eq y
  obtain ⟨P, hP, hPX⟩ := h.exists_sliceTerm hr (hu.trans hw.le) hv p X
    (φ := fun c => φ (r + 33 / 8 - c)) (a := r + 27 / 8) (b := r + 31 / 8) (by fun_prop)
    (by linarith) (by linarith) (fun _ => by linarith) (fun hsu => absurd hu (hsu ▸ hw.not_ge))
    (closure_minimal (fun c hc => by
      have h1 := hφs (subset_tsupport φ hc)
      constructor <;> linarith [h1.1, h1.2]) isClosed_Icc)
  obtain ⟨Q, hQ, hQY⟩ := h.exists_sliceTerm hr hu (hw.le.trans hv) p Y
    (φ := fun c => ψ (r + 33 / 8 + c)) (a := -(r + 31 / 8)) (b := -(r + 27 / 8)) (by fun_prop)
    (by linarith) (by linarith) (fun hwv => absurd hv (hwv ▸ hw.not_ge)) (fun _ => by linarith)
    (closure_minimal (fun c hc => by
      have h1 := hψs (subset_tsupport ψ hc)
      constructor <;> linarith [h1.1, h1.2]) isClosed_Icc)
  have h1 {c : ℝ} (hc : c ∈ Icc (r + 27 / 8) (r + 31 / 8)) :
      r + 33 / 8 - c ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    constructor <;> linarith [hc.1, hc.2]
  have h2 {c : ℝ} (hc : c ∈ Icc (-(r + 31 / 8)) (-(r + 27 / 8))) :
      r + 33 / 8 + c ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    constructor <;> linarith [hc.1, hc.2]
  have h3 {e : B} {c : ℝ} (hc : |c| < r + 4) (z : (S e).Space) : (K e).map (c, z) ∈ (K e).core :=
    (K e).mem_core (by rwa [(K e).place_map_of_abs_lt hc])
  refine ⟨P + Q, ⟨union_subset (fun x hx => .inl (h1 (hP.support_subset hx))) fun x hx =>
    .inr (h2 (hQ.support_subset hx)), fun hfg => congrArg₂ (· + ·)
      (hP.majorant_congr fun x hx => hfg (.inl (h1 hx)))
      (hQ.majorant_congr fun x hx => hfg (.inr (h2 hx))), fun f x hx => ?_⟩,
    fun {A} hA {c z} hc hc' => ?_, fun {A} hA {c z} hc hc' => ?_⟩
  · exact (congrArg₂ (· + ·) (hP.majorant_eq_zero f fun h3 => hx (.inl (h1 h3)))
      (hQ.majorant_eq_zero f fun h3 => hx (.inr (h2 h3)))).trans (add_zero 0)
  · have h4 : Q.toFun A ⟨(K s).map (c, z), hc⟩ = 0 := Q.eq_zero fun h4 => by
      linarith [h.place_le hw (h3 hc' z), (hQ.support_subset h4).1]
    rw [hX _ (p.isConnection_wallSlice h hr (hu.trans hw.le) hv hA hc hc')]
    refine (congrArg₂ (· + ·) (hPX hA hc hc') h4).trans ((add_zero _).trans ?_)
    exact ((InstantonKnot.headForm 3 ℍ[ℝ]).map_smul _ _).symm
  · have h4 : P.toFun A ⟨(K w).map (c, z), hc⟩ = 0 := P.eq_zero fun h4 => by
      linarith [h.le_place hw (h3 hc' z), (hP.support_subset h4).2]
    rw [hY _ (p.isConnection_wallSlice h hr hu (hw.le.trans hv) hA hc hc')]
    refine (congrArg₂ (· + ·) h4 (hQY hA hc hc')).trans ((zero_add _).trans ?_)
    exact ((InstantonKnot.headForm 3 ℍ[ℝ]).map_smul _ _).symm

open Classical in
/-- **The places near two walls** in a passage. -/
private theorem exists_chart (hu : u ≤ w) (hw : w < s) (hv : s ≤ v) (p : Passage (K v) (K u)) :
    ∃ (G : p.frame.Stretch) (k : Set p.part) (j : OpenPartialHomeomorph M p.part), IsCompact k ∧
      (∀ x ∉ k, G.toFun x = 1) ∧
      (F.stretch ((K s).metric * (K w).metric)).toMetricBundle.IsIdentification
        (p.bundle.stretch G).toMetricBundle j ∧
      j.source = {x | (K s).place x ∈ Ioo 0 (r + 4) ∨ (K w).place x ∈ Ioo (-(r + 4)) 0} ∧
      (∀ x ∈ j.source, (j x : M) = x) ∧ ∀ x : p.part, ∀ e, e = s ∨ e = w → (x : M) ∈ (K e).core →
        G.toFun x = if e = v ∨ e = u then 1 else (K e).metric.toFun x := by
  have hus := hu.trans hw.le
  have hwv := hw.le.trans hv
  have hsw := (h.areApart hw).disjoint_core
  obtain ⟨G, -, -, -, -, hG⟩ := p.exists_isIdentification h hr hus hv
  obtain ⟨G', -, -, -, -, hG'⟩ := p.exists_isIdentification h hr hu hwv
  obtain ⟨k, hk, hGk⟩ := h.exists_isCompact hr hus hv p
  obtain ⟨k', hk', hGk'⟩ := h.exists_isCompact hr hu hwv p
  let f (e : B) (x : M) : Matrix (Fin 4) (Fin 4) ℝ :=
    if e = v ∨ e = u then 1 else (K e).metric.toFun x
  -- near each of the two walls only its metric counts
  have h1 {f : B → M → Matrix (Fin 4) (Fin 4) ℝ} (hf : ∀ e, ∀ x ∉ (K e).core, f e x = 1) {e : B}
      (he : e = s ∨ e = w) {x : M} (hx : x ∈ (K e).core) : f s x * f w x = f e x := by
    rcases he with rfl | rfl
    · rw [hf w x (disjoint_left.1 hsw hx), mul_one]
    · rw [hf s x (disjoint_right.1 hsw hx), one_mul]
  have h2 (e : B) (x : M) (hx : x ∉ (K e).core) : f e x = 1 :=
    ite_eq_left_iff.2 fun _ => (K e).metric_eq_one hx
  let U : Set M := {x | (K s).place x ∈ Ioo 0 (r + 4) ∨ (K w).place x ∈ Ioo (-(r + 4)) 0}
  have h3 {x : M} (hx : x ∈ U) :
      (∃ e, (e = s ∨ e = w) ∧ u ≤ e ∧ e ≤ v ∧ x ∈ (K e).core) ∧ -1 * (K v).place x < r + 1 ∧
        1 * (K u).place x < r + 1 := by
    rcases hx with hx | hx
    · have h4 : x ∈ (K s).core := (K s).mem_core (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)
      refine ⟨⟨s, .inl rfl, hus, hv, h4⟩, ?_, by linarith [h.place_le (hu.trans_lt hw) h4]⟩
      rcases hv.eq_or_lt with rfl | hv
      · linarith [hx.1]
      · linarith [h.le_place hv h4]
    · have h4 : x ∈ (K w).core := (K w).mem_core (abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩)
      refine ⟨⟨w, .inr rfl, hu, hwv, h4⟩, by linarith [h.le_place (hw.trans_le hv) h4], ?_⟩
      rcases hu.eq_or_lt with rfl | hu
      · linarith [hx.2]
      · linarith [h.place_le hu h4]
  have h5 (x : p.part) : (G * G').toFun x = f s x * f w x := by
    rw [MetricFrame.Stretch.mul_toFun, hG, hG']
  obtain ⟨j, hjs, hjc, hj⟩ : ∃ j : OpenPartialHomeomorph M p.part,
      j.source = U ∧ (∀ x ∈ U, (j x : M) = x) ∧
      (F.stretch ((K s).metric * (K w).metric)).toMetricBundle.IsIdentification
        (p.bundle.stretch (G * G')).toMetricBundle j := by
    refine p.isPiece.exists_isIdentification_stretch ((isOpen_Ioo.preimage
      (K s).continuous_place).union (isOpen_Ioo.preimage (K w).continuous_place))
      (fun x hx => Sum.rec (fun _ => (h3 hx).2.1) fun _ => (h3 hx).2.2) (fun x hx k hxk => ?_)
      fun x hx hxk => ?_
    · obtain ⟨⟨e, he, hue, hev, hxe⟩, -⟩ := h3 hx
      rw [h5, h1 h2 he hxe, MetricFrame.Stretch.mul_toFun,
        h1 (f := fun e => (K e).metric.toFun) (fun e x => (K e).metric_eq_one) he hxe]
      rcases k with k | k
      · rcases hev.eq_or_lt with rfl | hev
        · exact (congrArg (· * _) (if_pos (.inl rfl))).trans (one_mul _) |>.symm
        · exact (disjoint_left.1 (h.areApart hev).disjoint_core hxk hxe).elim
      · rcases hue.eq_or_lt with rfl | hue
        · exact (congrArg (· * _) (if_pos (.inr rfl))).trans (one_mul _) |>.symm
        · exact (disjoint_left.1 (h.areApart hue).disjoint_core hxe hxk).elim
    · have h6 (e : B) : (K e).metric.toFun x = f e x := by
        by_cases he : e = v ∨ e = u
        · refine Eq.trans ((K e).metric_eq_one ?_) (if_pos he).symm
          rcases he with rfl | rfl
          · exact hxk (.inl ())
          · exact hxk (.inr ())
        · exact (if_neg he).symm
      rw [h5, MetricFrame.Stretch.mul_toFun, h6, h6]
  exact ⟨G * G', k ∪ k', j, hk.union hk', fun x hx => by
    rw [MetricFrame.Stretch.mul_toFun, hG, hG', hGk x fun h => hx (.inl h),
      hGk' x fun h => hx (.inr h), one_mul], hj, hjs, fun x hx => hjc x (hjs.subset hx),
    fun x e he hx => (h5 x).trans (h1 h2 he hx)⟩

/-- **Perturbations of pairs are carried** to the parts between other links. -/
theorem exists_isPairTerm (hw : w < s) (hu : u ≤ w) (hv : s ≤ v) (hu' : u' ≤ w) (hv' : s ≤ v')
    (p : Passage (K v) (K u)) (p' : Passage (K v') (K u'))
    (hβ : ∀ a, β a ≠ 0 → a ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hα : ∀ a, α a ≠ 0 → a ∈ Icc (1 / 4 : ℝ) (3 / 4)) {P} (hP : p.IsPairTerm V s w β α P) :
    ∃ P', p'.IsPairTerm V s w β α P' := by
  obtain ⟨G, k, j, hk, hG, hj, hjs, hjc, hGe⟩ := h.exists_chart hr hu hw hv p
  obtain ⟨G', k', j', hk', hG', hj', hjs', hjc', hGe'⟩ := h.exists_chart hr hu' hw hv' p'
  let C : Set M := {x | r + 33 / 8 - (K s).place x ∈ Icc (1 / 4) (3 / 4) ∨
    r + 33 / 8 + (K w).place x ∈ Icc (1 / 4) (3 / 4)}
  have h1 {x : M} (hx : x ∈ C) :
      (K s).place x ∈ Ioo 0 (r + 4) ∨ (K w).place x ∈ Ioo (-(r + 4)) 0 :=
    hx.imp (fun h => ⟨by linarith [h.2], by linarith [h.1]⟩)
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hC : IsCompact C := ((K s).isCompact_core.union (K w).isCompact_core).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_const.sub (K s).continuous_place)).union
      (isClosed_Icc.preimage (continuous_const.add (K w).continuous_place))) fun x hx =>
    (h1 hx).imp (fun h => (K s).mem_core (abs_lt.2 ⟨by linarith [h.1], h.2⟩))
      fun h => (K w).mem_core (abs_lt.2 ⟨h.1, by linarith [h.2]⟩)
  have hCj : C ⊆ j.source := fun x hx => hjs.superset (h1 hx)
  have hCj' : C ⊆ j'.source := fun x hx => hjs'.superset (h1 hx)
  have h2 {O : Opens M} {j : OpenPartialHomeomorph M O} (hj : C ⊆ j.source)
      (hj' : ∀ x ∈ j.source, (j x : M) = x) : j '' C = {x : O | (x : M) ∈ C} := by
    refine Subset.antisymm ?_ fun x hx => ⟨x, hx, Subtype.ext (hj' _ (hj hx))⟩
    rintro _ ⟨x, hx, rfl⟩
    show (j x : M) ∈ C
    rwa [hj' x (hj hx)]
  obtain ⟨Q, hQ, hQA⟩ := QuaternionBundle.exists_isInside_preimage hk hG hj hC hCj
    (P := P) (h2 hCj hjc ▸ hP.isInside.isWithin)
  obtain ⟨P', hP', hPA'⟩ := QuaternionBundle.exists_isInside_image hk' hG' hj' hC hCj' hQ.isWithin
  have h5 {e : B} {c : ℝ} (hc : |c| < r + 4) (y : (S e).Space) :
      (K e).place ((K e).map (c, y)) = c ∧ (K e).map (c, y) ∈ (K e).core := by
    have h6 := (K e).place_map_of_abs_lt hc y
    exact ⟨h6, (K e).mem_core (by rwa [h6])⟩
  have key {e : B} (he : e = s ∨ e = w) {A'} (hA' : p'.bundle.IsConnection A') {c : ℝ}
      {y : (S e).Space} (hc : (K e).map (c, y) ∈ p'.part) (hce : |c| < r + 4)
      (hcC : ∀ y, (K e).map (c, y) ∈ C) : ∃ A, p.bundle.IsConnection A ∧
        ∃ hc' : (K e).map (c, y) ∈ p.part, P'.toFun A' ⟨_, hc⟩ = P.toFun A ⟨_, hc'⟩ ∧
          p.wallSlice e A c = p'.wallSlice e A' c := by
    obtain ⟨A₀, hA₀, hAA₀⟩ := hA'.exists_eq_components hj' hC hCj'
    obtain ⟨A, hA, hAA⟩ := hA₀.exists_components_eq hj hC hCj
    have h3 (y) := hjc _ (hCj (hcC y))
    have h3' (y) := hjc' _ (hCj' (hcC y))
    have h4 (y : (S e).Space) := (h5 hce y).2
    refine ⟨A, hA, h3 y ▸ Subtype.coe_prop _, ?_, funext fun y => ?_⟩
    · have h6 : j' ((K e).map (c, y)) = ⟨_, hc⟩ := Subtype.ext (h3' y)
      have h7 : j ((K e).map (c, y)) = ⟨_, h3 y ▸ Subtype.coe_prop _⟩ := Subtype.ext (h3 y)
      rw [← h6, ← h7, hPA' hA' hA₀ hAA₀ _ (hcC y), hQA hA hA₀ hAA _ (hcC y)]
    · rw [p.wallSlice_eq (h3 y) ((hGe _ e he ((h3 y).symm ▸ h4 y)).trans (by rw [h3])),
        p'.wallSlice_eq (h3' y) ((hGe' _ e he ((h3' y).symm ▸ h4 y)).trans (by rw [h3'])),
        hAA _ (hcC y), hAA₀ _ (hcC y)]
  have h3 {e : B} {x : SumSpace} (hx : x = 0) (A c y) :
      liftForm ((V e).value 0 x (p'.wallSlice e A c) y) = 0 := by
    have h4 : (V e).value 0 x (p'.wallSlice e A c) y = 0 := by simp [TermSpace.value, hx]
    rw [h4]
    exact (InstantonKnot.headForm 3 ℍ[ℝ]).map_zero
  have h4 {x : p'.part} (hx : (x : M) ∉ C) (A) : P'.toFun A x = 0 :=
    P'.eq_zero fun h4 => hx ((h2 hCj' hjc').subset (hP'.support_subset h4))
  refine ⟨P', h2 hCj' hjc' ▸ hP', fun {A'} hA' {c y} hc hcs => ?_, fun {A'} hA' {c y} hc hcw => ?_⟩
  · by_cases hcβ : r + 33 / 8 - c ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · obtain ⟨A, hA, hc', h6, h7⟩ := key (.inl rfl) hA' hc hcs fun y =>
        .inl (by rwa [(h5 hcs y).1])
      rw [h6, hP.eq_before hA hc' hcs, h7]
    · rw [h3 (by_contra fun h6 => hcβ (hβ _ h6)), h4]
      rintro (h6 | h6)
      · rw [(h5 hcs y).1] at h6
        exact hcβ h6
      · linarith [h6.1, h.place_le hw (h5 hcs y).2]
  · by_cases hcα : r + 33 / 8 + c ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · obtain ⟨A, hA, hc', h6, h7⟩ := key (.inr rfl) hA' hc hcw fun y =>
        .inr (by rwa [(h5 hcw y).1])
      rw [h6, hP.eq_after hA hc' hcw, h7]
    · rw [h3 (by_contra fun h6 => hcα (hα _ h6)), h4]
      rintro (h6 | h6)
      · linarith [h6.1, h.le_place hw (h5 hcw y).2]
      · rw [(h5 hcw y).1] at h6
        exact hcα h6

end IsClockCube

end FurtherProofs.Orbifold
