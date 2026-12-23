/-
Logarithms of maps to the circle across a simple closed curve of a surface.
-/
import Canon.Lemmas.Surface.CurveComplementComponents
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Topology.ExtendFrom

/-!
# Circle maps off a curve of a surface of genus two

Off a simple closed curve `β`, let a map to the circle have a logarithm.  Near a point of the curve
it differs from a logarithm across the curve by one constant on each side, and the two constants
agree either at every point of the curve or at none.  On a surface whose classes of maps
to the circle have rank four this leaves windings off `β` under any two linear conditions on the
classes.  Each component of the complement reaches every point of the curve.

## Main results

* `FloerLinks.Greene.isNull_of_tendsto`: a logarithm off the curve with a limit at one point of
  the curve makes the map null.
* `FloerLinks.Greene.subset_closure_component`: components reach the whole curve.
* `FloerLinks.Greene.exists_not_isNull_restrict_compl`: the windings off the curve.
-/

noncomputable section

open Set Filter Topology Bruschlinsky Module
open scoped Real

namespace FloerLinks.Greene

variable {X : Type*} [TopologicalSpace X]

/-- A map to the circle has a logarithm on a neighbourhood of each point. -/
theorem exists_log_nhds (u : C(X, Circle)) (p : X) :
    ∃ (V : Set X) (L : X → ℝ), IsOpen V ∧ p ∈ V ∧ ContinuousOn L V ∧
      ∀ q ∈ V, Circle.exp (L q) = u q := by
  obtain ⟨e, he⟩ := Circle.exp_surjective (u p)
  obtain ⟨φ, hφ, hφexp⟩ := isLocalHomeomorph_circleExp e
  refine ⟨u ⁻¹' φ.target, fun q => φ.symm (u q), φ.open_target.preimage u.continuous, ?_,
    φ.continuousOn_symm.comp u.continuous.continuousOn fun _ hq => hq, fun q hq => ?_⟩
  · rw [mem_preimage, ← he, hφexp]
    exact φ.map_source hφ
  · rw [hφexp]
    exact φ.right_inv hq

/-- Two logarithms of one map differ by one whole number of turns on a connected set. -/
theorem exists_int_of_exp_eqOn {D : Set X} (hD : IsPreconnected D) {A B : X → ℝ}
    (hA : ContinuousOn A D) (hB : ContinuousOn B D)
    (h : ∀ q ∈ D, Circle.exp (A q) = Circle.exp (B q)) :
    ∃ n : ℤ, EqOn A (fun q => B q + n * (2 * π)) D := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun q hq => hq.elim⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h x₀ hx₀)
  refine ⟨n, Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (g₂ := fun q => B q + n * (2 * π)) hD hA
    (hB.add continuousOn_const) (fun q hq => ?_) hx₀ hn⟩
  simp only [Function.comp_apply]
  rw [h q hq, Circle.exp_eq_exp]
  exact ⟨-n, by push_cast; ring⟩

/-- A simple closed curve has two sides in every neighbourhood of each of its points. -/
theorem exists_sides_subset [T2Space X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {β : Set X}
    (hβ : Surface.IsSimpleClosedCurve β) {p : X} (hp : p ∈ β) {V : Set X} (hV : IsOpen V)
    (hpV : p ∈ V) :
    ∃ (U : Set X) (D : Bool → Set X), IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧ (∀ s, IsPathConnected (D s)) ∧
      (∀ s, D s ⊆ U \ β) ∧ (U \ β ⊆ D true ∪ D false) ∧ ∀ s, β ∩ U ⊆ closure (D s) := by
  obtain ⟨e, hpe, hp0, himg⟩ := hβ.planarAt hX hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hV) 0
    ⟨hp0 ▸ e.map_source hpe, by rw [mem_preimage, ← hp0, e.left_inv hpe]; exact hpV⟩
  have ht : Metric.ball 0 ε ⊆ e.target := fun z hz => (hball hz).1
  have hline : ∀ z ∈ e.target, (e.symm z ∈ β ↔ z.im = 0) := fun z hz => by
    constructor <;> intro h
    · exact (himg.subset ⟨e.symm z, ⟨h, e.map_target hz⟩, e.right_inv hz⟩).1
    · obtain ⟨y, ⟨hy, hys⟩, rfl⟩ := himg.superset ⟨h, hz⟩
      rwa [e.left_inv hys]
  let half : Bool → Set ℂ := fun s =>
    Metric.ball 0 ε ∩ {z | if s then 0 < z.im else z.im < 0}
  refine ⟨e.symm '' Metric.ball 0 ε, fun s => e.symm '' half s,
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball ht,
    ⟨0, Metric.mem_ball_self hε, by rw [← hp0, e.left_inv hpe]⟩,
    image_subset_iff.2 fun z hz => (hball hz).2,
    fun s => (Surface.isPathConnected_halfBall hε s).image'
      (e.continuousOn_symm.mono (inter_subset_left.trans ht)), ?_, ?_, ?_⟩
  · rintro s _ ⟨z, ⟨hz, hzs⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hz, fun hzβ => ?_⟩
    have h0 := (hline z (ht hz)).1 hzβ
    cases s <;> simp [h0] at hzs
  · rintro _ ⟨⟨z, hz, rfl⟩, hzβ⟩
    rcases lt_or_gt_of_ne fun h => hzβ ((hline z (ht hz)).2 h) with h | h
    · exact Or.inr ⟨z, ⟨hz, by simpa using h⟩, rfl⟩
    · exact Or.inl ⟨z, ⟨hz, by simpa using h⟩, rfl⟩
  · rintro s _ ⟨hyβ, z, hz, rfl⟩
    refine ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (ht hz))
      ).continuousWithinAt).mem_closure_image (Metric.isOpen_ball.inter_closure ⟨hz, ?_⟩)
    have h0 := (hline z (ht hz)).1 hyβ
    cases s
    · show z ∈ closure {z : ℂ | z.im < 0}
      rw [Complex.closure_setOfPred_im_lt]
      exact h0.le
    · show z ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      exact h0.ge

variable [T2Space X] (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {β : Set X}
  (hβ : Surface.IsSimpleClosedCurve β)

include hX hβ in
/-- Off the curve is everywhere dense. -/
theorem dense_compl_curve : Dense βᶜ := fun p => by
  by_cases hp : p ∈ β
  · obtain ⟨U, D, -, hpU, -, -, hDU, -, hcl⟩ := exists_sides_subset hX hβ hp isOpen_univ trivial
    exact closure_mono (fun q hq => (hDU true hq).2) (hcl true ⟨hp, hpU⟩)
  · exact subset_closure hp

omit [T2Space X] in
/-- On each side of the curve a logarithm off it is a logarithm across, turned a whole number of
times. -/
theorem exists_turns {u : C(X, Circle)} {C : Set X} {θ : X → ℝ} (hθ : ContinuousOn θ C)
    (he : ∀ q ∈ C, Circle.exp (θ q) = u q) {U : Set X} {L : X → ℝ} (hL : ContinuousOn L U)
    (hLe : ∀ q ∈ U, Circle.exp (L q) = u q) {D : Set X} (hD : IsPathConnected D) (hDC : D ⊆ C)
    (hDU : D ⊆ U) : ∃ n : ℤ, EqOn θ (fun q => L q + n * (2 * π)) D :=
  exists_int_of_exp_eqOn hD.isConnected.isPreconnected (hθ.mono hDC) (hL.mono hDU)
    fun q hq => (he q (hDC hq)).trans (hLe q (hDU hq)).symm

omit [T2Space X] in
/-- With one number of turns on the part of `U` in `C`, the logarithm has a limit from `C`. -/
theorem tendsto_of_eqOn {C : Set X} {θ L : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hL : ContinuousOn L U) {n : ℤ} (h : EqOn θ (fun q => L q + n * (2 * π)) (U ∩ C)) {q : X}
    (hq : q ∈ U) : Tendsto θ (𝓝[C] q) (𝓝 (L q + n * (2 * π))) := by
  refine (((hL.continuousAt (hU.mem_nhds hq)).tendsto.add_const _).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hq), self_mem_nhdsWithin] with y hy hyC
  exact (h ⟨hy, hyC⟩).symm

include hX hβ in
/-- **A logarithm off the curve with a limit at one point of the curve makes the map null.** -/
theorem isNull_of_tendsto {u : C(X, Circle)} {θ : X → ℝ} (hθ : ContinuousOn θ βᶜ)
    (he : ∀ q ∈ βᶜ, Circle.exp (θ q) = u q) {p : X} (hp : p ∈ β) {y : ℝ}
    (hy : Tendsto θ (𝓝[βᶜ] p) (𝓝 y)) : IsNull u := by
  have hdense := dense_compl_curve hX hβ
  let Z : Set β := {q | ∃ y, Tendsto θ (𝓝[βᶜ] (q : X)) (𝓝 y)}
  have hloc : ∀ q : β, ∃ O ∈ 𝓝 q, O ⊆ Z ∨ O ⊆ Zᶜ := by
    intro q
    obtain ⟨V, L, hV, hqV, hL, hLe⟩ := exists_log_nhds u (q : X)
    obtain ⟨U, D, hU, hqU, hUV, hD, hDU, hcov, hcl⟩ := exists_sides_subset hX hβ q.2 hV hqV
    have hLU : ContinuousOn L U := hL.mono hUV
    choose n hn using fun s => exists_turns hθ he hLU (fun z hz => hLe z (hUV hz)) (hD s)
      (fun z hz => (hDU s hz).2) fun z hz => (hDU s hz).1
    refine ⟨Subtype.val ⁻¹' U, (hU.preimage continuous_subtype_val).mem_nhds hqU, ?_⟩
    by_cases hnn : n true = n false
    · refine Or.inl fun z hz => ⟨_, tendsto_of_eqOn hU hLU (n := n true) ?_ hz⟩
      intro w hw
      rcases hcov hw with h | h
      · exact hn true h
      · rw [hnn]; exact hn false h
    · refine Or.inr fun z hz hzZ => hnn ?_
      obtain ⟨y', hy'⟩ := hzZ
      have hlim : ∀ s, y' = L z + n s * (2 * π) := fun s => by
        have := mem_closure_iff_nhdsWithin_neBot.1 (hcl s ⟨z.2, hz⟩)
        refine tendsto_nhds_unique (hy'.mono_left (nhdsWithin_mono _ fun w hw => (hDU s hw).2)) ?_
        refine (((hLU.continuousAt (hU.mem_nhds hz)).tendsto.add_const _).mono_left
          nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hn s hw).symm
      have h2 := (hlim true).symm.trans (hlim false)
      have h3 : (n true : ℝ) = n false := by
        have := mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (add_left_cancel h2)
        exact this
      exact_mod_cast h3
  have hclopen : IsClopen Z := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_),
      isOpen_iff_mem_nhds.2 fun q hq => ?_⟩ <;> obtain ⟨O, hO, h | h⟩ := hloc q
    · exact absurd (h (mem_of_mem_nhds hO)) hq
    · exact mem_of_superset hO h
    · exact mem_of_superset hO h
    · exact absurd hq (h (mem_of_mem_nhds hO))
  have : PreconnectedSpace β := by
    obtain ⟨γ, hγ, rfl⟩ := hβ
    exact Subtype.preconnectedSpace (isPreconnected_range hγ.continuous)
  have hZ : Z = univ := hclopen.eq_univ ⟨⟨p, hp⟩, y, hy⟩
  have hall : ∀ q, ∃ y, Tendsto θ (𝓝[βᶜ] q) (𝓝 y) := fun q => by
    by_cases hq : q ∈ β
    · exact hZ.superset (mem_univ (⟨q, hq⟩ : β))
    · exact ⟨θ q, (hθ q hq).tendsto⟩
  have hc := continuous_extendFrom hdense hall
  refine ⟨⟨extendFrom βᶜ θ, hc⟩, fun q => (congrFun (Continuous.ext_on hdense
    (Circle.exp.continuous.comp hc) u.continuous fun z hz => ?_) q).symm⟩
  show Circle.exp (extendFrom βᶜ θ z) = u z
  rw [extendFrom_eq (hdense z) (hθ z hz).tendsto]
  exact he z hz

include hX hβ in
/-- Every component of the complement reaches every point of the curve. -/
theorem subset_closure_component [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    (hc : IsClosed β) {x : X} (hx : x ∈ βᶜ) : β ⊆ closure (pathComponentIn βᶜ x) := by
  set C := pathComponentIn βᶜ x
  have hCo : IsOpen C := hc.isOpen_compl.pathComponentIn x
  have hxC : x ∈ C := mem_pathComponentIn_self hx
  obtain ⟨γ, hγ, hγr⟩ := id hβ
  have hne : (β ∩ closure C).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hclosed : closure C = C := by
      refine subset_antisymm (fun z hz => ?_) subset_closure
      have hzβ : z ∈ βᶜ := fun hzβ => (h.subset ⟨hzβ, hz⟩ :)
      obtain ⟨w, hw, hwC⟩ := mem_closure_iff.1 hz _ (hc.isOpen_compl.pathComponentIn z)
        (mem_pathComponentIn_self hzβ)
      exact JoinedIn.trans hwC (JoinedIn.symm hw)
    have huniv : C = univ := IsClopen.eq_univ ⟨closure_eq_iff_isClosed.1 hclosed, hCo⟩ ⟨x, hxC⟩
    exact pathComponentIn_subset (huniv.superset (mem_univ (γ 1))) (hγr ▸ mem_range_self 1)
  have : PreconnectedSpace β :=
    hγr ▸ Subtype.preconnectedSpace (isPreconnected_range hγ.continuous)
  have hclopen : IsClopen (Subtype.val ⁻¹' closure C : Set β) := by
    refine ⟨isClosed_closure.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun q hq => ?_⟩
    obtain ⟨U, D, hU, hqU, -, hD, hDU, hcov, hcl⟩ :=
      exists_sides_subset hX hβ q.2 isOpen_univ trivial
    obtain ⟨w, hwU, hwC⟩ := mem_closure_iff.1 hq U hU hqU
    obtain ⟨s, hws⟩ : ∃ s, w ∈ D s := by
      rcases hcov ⟨hwU, pathComponentIn_subset hwC⟩ with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    have hDC : D s ⊆ C := fun z hz =>
      JoinedIn.trans hwC (((hD s).joinedIn w hws z hz).mono fun v hv => (hDU s hv).2)
    exact mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hqU)
      fun z hz => closure_mono hDC (hcl s ⟨z.2, hz⟩)
  obtain ⟨q, hq, hqC⟩ := hne
  exact fun z hz => (hclopen.eq_univ ⟨⟨q, hq⟩, hqC⟩).superset (mem_univ (⟨z, hz⟩ : β))

omit [T2Space X] in
/-- A null map on a set has a logarithm that is continuous on the set. -/
theorem exists_log_of_isNull_restrict {u : C(X, Circle)} {C : Set X} (h : IsNull (u.restrict C)) :
    ∃ θ : X → ℝ, ContinuousOn θ C ∧ ∀ q ∈ C, Circle.exp (θ q) = u q := by
  classical
  obtain ⟨F, hF⟩ := h
  refine ⟨fun q => if h : q ∈ C then F ⟨q, h⟩ else 0, ?_, fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun q => by simp
  · simp only [dif_pos hq]
    exact (hF ⟨q, hq⟩).symm

omit [T2Space X] in
/-- Two conditions on classes of rank four leave a kernel of rank at least two. -/
theorem two_le_finrank_ker [Module.Finite ℤ (H1 X)] (hrk : finrank ℤ (H1 X) = 4)
    (A : H1 X →ₗ[ℤ] Fin 2 → ℤ) : 2 ≤ finrank ℤ (LinearMap.ker A) := by
  have h1 := (LinearMap.ker A).finrank_quotient_add_finrank
  rw [A.quotKerEquivRange.finrank_eq, hrk] at h1
  have h2 := Submodule.finrank_le (LinearMap.range A)
  rw [finrank_fin_fun] at h2
  omega

include hX in
/-- **Windings off a curve.**  On a surface whose classes of maps to the circle have rank four,
whatever two linear conditions are put on the classes, a map satisfying them has no logarithm off
a given simple closed curve. -/
theorem exists_not_isNull_restrict_compl [Module.Finite ℤ (H1 X)] (hrk : finrank ℤ (H1 X) = 4)
    {c : C(Circle, X)} (hc : IsEmbedding c)
    (A : H1 X →ₗ[ℤ] Fin 2 → ℤ) :
    ∃ u : C(X, Circle), A (cls u) = 0 ∧ ¬ IsNull (u.restrict (range c)ᶜ) := by
  have hscc : Surface.IsSimpleClosedCurve (range c) := ⟨c, hc, rfl⟩
  by_contra hcon
  push Not at hcon
  set β := range c
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (two_le_finrank_ker hrk A)
  obtain ⟨u₁, hu₁⟩ := cls_surjective (f 0 : H1 X)
  obtain ⟨u₂, hu₂⟩ := cls_surjective (f 1 : H1 X)
  obtain ⟨θ₁, hθ₁, he₁⟩ := exists_log_of_isNull_restrict (hcon u₁ (hu₁ ▸ (f 0).2))
  obtain ⟨θ₂, hθ₂, he₂⟩ := exists_log_of_isNull_restrict (hcon u₂ (hu₂ ▸ (f 1).2))
  obtain ⟨V₁, L₁, hV₁, hp₁, hL₁, hLe₁⟩ := exists_log_nhds u₁ (c 1)
  obtain ⟨V₂, L₂, hV₂, hp₂, hL₂, hLe₂⟩ := exists_log_nhds u₂ (c 1)
  obtain ⟨U, D, hU, hpU, hUV, hD, hDU, hcov, -⟩ :=
    exists_sides_subset hX hscc (mem_range_self (1 : Circle)) (hV₁.inter hV₂) ⟨hp₁, hp₂⟩
  have hUV₁ : U ⊆ V₁ := hUV.trans inter_subset_left
  have hUV₂ : U ⊆ V₂ := hUV.trans inter_subset_right
  choose m hm using fun s => exists_turns hθ₁ he₁ (hL₁.mono hUV₁)
    (fun z hz => hLe₁ z (hUV₁ hz)) (hD s) (fun z hz => (hDU s hz).2) fun z hz => (hDU s hz).1
  choose n hn using fun s => exists_turns hθ₂ he₂ (hL₂.mono hUV₂)
    (fun z hz => hLe₂ z (hUV₂ hz)) (hD s) (fun z hz => (hDU s hz).2) fun z hz => (hDU s hz).1
  obtain ⟨i, j, hij, hne⟩ : ∃ i j : ℤ, i * (m true - m false) + j * (n true - n false) = 0 ∧
      (i ≠ 0 ∨ j ≠ 0) := by
    by_cases h : m true - m false = 0
    · exact ⟨1, 0, by rw [h]; ring, Or.inl one_ne_zero⟩
    · exact ⟨n true - n false, -(m true - m false), by ring, Or.inr (neg_ne_zero.2 h)⟩
  set θ : X → ℝ := fun q => i * θ₁ q + j * θ₂ q
  set L : X → ℝ := fun q => i * L₁ q + j * L₂ q
  have hθL : EqOn θ (fun q => L q + ((i * m true + j * n true : ℤ) : ℝ) * (2 * π)) (U ∩ βᶜ) := by
    intro q hq
    have hc' : (i : ℝ) * m true + j * n true = i * m false + j * n false := by
      have : i * m true + j * n true = i * m false + j * n false := by linarith
      exact_mod_cast this
    rcases hcov hq with h | h
    · simp only [θ, L, hm true h, hn true h]; push_cast; ring
    · simp only [θ, L, hm false h, hn false h]; push_cast; linear_combination (-(2 * π)) * hc'
  have hnull : IsNull (u₁ ^ i * u₂ ^ j) := by
    refine isNull_of_tendsto hX hscc (θ := θ)
      ((continuousOn_const.mul hθ₁).add (continuousOn_const.mul hθ₂))
      (fun q hq => ?_) (mem_range_self (1 : Circle))
      (tendsto_of_eqOn hU ((continuousOn_const.mul (hL₁.mono hUV₁)).add
        (continuousOn_const.mul (hL₂.mono hUV₂))) hθL hpU)
    simp only [θ, ContinuousMap.mul_apply, ContinuousMap.zpow_apply, Circle.exp_add]
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_zsmul, he₁ q hq, he₂ q hq]
  rw [← cls_eq_zero_iff, cls_mul, cls_zsmul, cls_zsmul, hu₁, hu₂] at hnull
  have h0 : i • f 0 + j • f 1 = 0 := Subtype.ext (by simpa using hnull)
  have hz := Fintype.linearIndependent_iff.1 hf ![i, j] (by simpa [Fin.sum_univ_two] using h0)
  exact hne.elim (fun h => h (hz 0)) fun h => h (hz 1)

end FloerLinks.Greene
