/-
Limits of regular differentials on converging stable curves.
-/
import Canon.Lemmas.GromovWitten.Hodge.Coefficient
import Canon.Lemmas.GromovWitten.Hodge.TestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelLimit
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Functions

/-!
# Limits of regular differentials

Let stable curves converge to a stable curve `C`.  By duality with the functions with simple poles,
which converge, the coefficients of regular differentials at points tending to sufficiently many
points of `C` have as limits those of a regular differential of `C`, and when they converge the
differentials converge everywhere off the special points.

## Main definitions

* `RiemannSurface.TendsToForm`: differentials on converging surfaces tend to a differential.

## Main results

* `RiemannSurface.exists_regularOneForms_of_tendsto`: limits of regular differentials are regular.
* `RiemannSurface.tendsToForm_of_tendsto`: convergence at test points is convergence.
* `RiemannSurface.eventually_regularValues_injective`: test points stay test points.
-/

open Filter Set Topology Metric StableMappingClass.Moduli Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {κ : Type*} {κ' : α → Type*}
  {ι : Type*} {l : Filter α} {h : ∀ a, X → Y a} {node : κ → X × X}
  {nodeY : ∀ a, κ' a → Y a × Y a} {p : ι → X} {B : Set X}

/-- Following coordinates pull back along filters. -/
theorem IsCoordinateLimit.comp_tendsto {z : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    {φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ} (hz : IsCoordinateLimit l h z c r φ) {β : Type*}
    {l' : Filter β} {f : β → α} (hf : Tendsto f l' l) :
    IsCoordinateLimit l' (fun b => h (f b)) z c r fun b => φ (f b) :=
  ⟨hz.mem_atlas, hz.pos, hz.subset_target, hf.eventually hz.eventually_chart,
    fun u hu => hf.eventually (hz.tendsto u hu)⟩

/-- Distinct points off `B` have pole coordinates among given following coordinates. -/
theorem IsCurveLimit.exists_poleCoordinates [T2Space X] [Finite ι]
    (H : IsCurveLimit l node nodeY h B) (hp : Function.Injective p) (hpB : ∀ j, p j ∉ B)
    {z : ι → OpenPartialHomeomorph X ℂ} {r : ι → ℝ} {φ : ι → ∀ a, OpenPartialHomeomorph (Y a) ℂ}
    (hz : ∀ j, p j ∈ (z j).source)
    (hlim : ∀ j, IsCoordinateLimit l h (z j) (z j (p j)) (r j) (φ j)) :
    ∃ P : PoleCoordinates l h p B, P.chart = z ∧ P.coord = φ := by
  obtain ⟨U, hU, hdisj⟩ := ((finite_range p).union H.finite_special).t2_separation
  have hsmall : ∀ j, ∃ ε > 0, closedBall (z j (p j)) ε ⊆ (z j).symm ⁻¹' U (p j) := fun j =>
    Metric.nhds_basis_closedBall.mem_iff.1
      (((z j).continuousAt_symm ((z j).map_source (hz j))).preimage_mem_nhds
        (by rw [(z j).left_inv (hz j)]; exact (hU (p j)).2.mem_nhds (hU (p j)).1))
  choose ε hε hεU using hsmall
  have hsub : ∀ j, (z j).symm '' closedBall (z j (p j)) (min (r j) (ε j)) ⊆ U (p j) := fun j =>
    image_subset_iff.2 ((closedBall_subset_closedBall (min_le_right _ _)).trans (hεU j))
  refine ⟨⟨z, fun j => min (r j) (ε j), φ, hz, fun j => (hlim j).mono (lt_min (hlim j).pos (hε j))
    (min_le_left _ _), fun j => ?_, fun i j hij => ?_⟩, rfl, rfl⟩
  · refine Set.disjoint_left.2 fun y hy hyB => ?_
    exact Set.disjoint_left.1 (hdisj (Or.inl (mem_range_self j)) (Or.inr hyB)
      fun he => hpB j (he ▸ hyB)) (hsub j hy) (hU y).1
  · exact (hdisj (Or.inl (mem_range_self i)) (Or.inl (mem_range_self j)) (hp.ne hij)).mono
      (hsub i) (hsub j)

end StableMappingClass.Moduli

namespace RiemannSurface

/-- Differentials `θ a` on surfaces `Y a` tend to the differential `θ₀` by the maps `h a` off `B`:
in coordinates which follow a coordinate near a point off `B`, their coefficients at points tending
to it tend to that of `θ₀`. -/
def TendsToForm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
    [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] (l : Filter α) (h : ∀ a, X → Y a)
    (B : Set X) (θ : ∀ a, atlas ℂ (Y a) → ℂ → ℂ) (θ₀ : atlas ℂ X → ℂ → ℂ) : Prop :=
  ∀ x ∉ B, ∀ (z : OpenPartialHomeomorph X ℂ) (r : ℝ) (φ : ∀ a, OpenPartialHomeomorph (Y a) ℂ),
    x ∈ z.source → IsCoordinateLimit l h z (z x) r φ → ∀ y : ∀ a, Y a,
      (∀ V ∈ 𝓝 x, ∀ᶠ a in l, y a ∈ h a '' V) →
        Tendsto (fun a => coefficient (φ a) (y a) (θ a)) l (𝓝 (coefficient z x θ₀))

variable {g n m : ℕ} {C : StableNodalCurve g n} {α : Type*} {D : α → StableNodalCurve g m}
  {l : Filter α} {h : ∀ a, C.carrier → (D a).carrier} {B : Set C.carrier} {ι : Type*} [Fintype ι]
  {p : ι → C.carrier} (P : PoleCoordinates l h p B) {q : ∀ a, ι → (D a).carrier}

include P in
/-- Eventually the poles on the converging curves are different and no branches, and the
coordinates there are holomorphic. -/
private theorem eventually_injective_pole (H : IsCurveLimit l C.node (fun a => (D a).node) h B)
    (hq : IsPoleFamily l h p q) :
    ∀ᶠ a in l, Function.Injective (Sum.elim (q a) fun s : Fin (D a).nodes × Bool =>
      if s.2 then ((D a).node s.1).2 else ((D a).node s.1).1) ∧ ∀ j, P.coord j a ∈
        IsManifold.maximalAtlas 𝓘(ℂ) ω (D a).carrier ∧ q a j ∈ (P.coord j a).source := by
  filter_upwards [P.eventually_pole H hq] with a ha
  have hpole : ∀ j, P.pole q j a ∈ ball (P.centre j) (P.radius j / 2) := fun j =>
    ball_subset_ball (by linarith [(P.isLimit j).pos]) (ha j).2.2.2.1
  have hsymm : ∀ j, (P.coord j a).symm (P.pole q j a) = q a j := fun j =>
    (P.coord j a).left_inv (ha j).2.2.1
  refine ⟨Function.Injective.sumElim (fun i j hij => ?_) (D a).injective_branch fun j s hs => ?_,
    fun j => ⟨(ha j).1, (ha j).2.2.1⟩⟩
  · exact (((ha j).2.2.2.2 _ (hpole j)).1 i ((hsymm j).trans hij.symm)).1
  · obtain ⟨k, _ | _⟩ := s
    · exact (((ha j).2.2.2.2 _ (hpole j)).2 k).1 ((hsymm j).trans (by simpa using hs))
    · exact (((ha j).2.2.2.2 _ (hpole j)).2 k).2 ((hsymm j).trans (by simpa using hs))

omit [Fintype ι] in
include P in
/-- The points and the branches of the limit are different. -/
private theorem injective_sumElim_branch (H : IsCurveLimit l C.node (fun a => (D a).node) h B)
    (hp : Function.Injective p) :
    Function.Injective (Sum.elim p fun s : Fin C.nodes × Bool =>
      if s.2 then (C.node s.1).2 else (C.node s.1).1) :=
  hp.sumElim C.injective_branch fun j s hs => P.notMem_special j (by
    obtain ⟨k, _ | _⟩ := s
    exacts [hs ▸ by simpa using (H.node_mem k).1, hs ▸ by simpa using (H.node_mem k).2])

include P in
/-- When the values at the points determine the regular differentials, the limit has no more
functions with simple poles than the converging curves. -/
private theorem eventually_finrank_le (H : IsCurveLimit l C.node (fun a => (D a).node) h B)
    (hq : IsPoleFamily l h p q) (hp : Function.Injective p)
    (hreg : Function.Injective (regularValues C.node p)) :
    ∀ᶠ a in l, finrank ℂ (polarFunctions C.node p) ≤
      finrank ℂ (polarFunctions (D a).node (q a)) := by
  have := C.compactSpace
  filter_upwards [eventually_injective_pole P H hq] with a ha
  have h1 := finrank_polarFunctions_add_finrank_regularValues C.connected
    (injective_sumElim_branch P H hp)
  rw [LinearMap.finrank_range_of_inj hreg, finrank_regularOneForms] at h1
  have h2 := le_finrank_polarFunctions_add_genus (D a) (q := q a) fun i j hij =>
    Sum.inl_injective (ha.1 (a₁ := .inl i) (a₂ := .inl j) hij)
  omega

include P in
/-- **A limit of regular differentials is regular.**  When the coefficients at the poles converge,
the limits are the coefficients of a regular differential. -/
theorem exists_regularOneForms_of_tendsto (H : IsCurveLimit l C.node (fun a => (D a).node) h B)
    (hq : IsPoleFamily l h p q) (hp : Function.Injective p)
    (hreg : Function.Injective (regularValues C.node p)) {u : Ultrafilter α}
    (hu : (u : Filter α) ≤ l) {θ : ∀ a, regularOneForms (D a).node} {v : ι → ℂ}
    (hv : ∀ j, Tendsto (fun a => coefficient (P.coord j a) (q a j)
      (θ a : atlas ℂ (D a).carrier → ℂ → ℂ)) (u : Filter α) (𝓝 (v j))) :
    ∃ θ₀ : regularOneForms C.node, ∀ j,
      coefficient (P.chart j) (p j) (θ₀ : atlas ℂ C.carrier → ℂ → ℂ) = v j := by
  classical
  have := C.compactSpace
  have := fun a => (D a).compactSpace
  cases isEmpty_or_nonempty ι
  · exact ⟨0, fun j => isEmptyElim j⟩
  -- the factors of the change of coordinates
  set d : ι → ℂ := fun j => coefficient (P.chart j) (p j) fun _ _ => 1 with hd
  have hcoef : ∀ (η : atlas ℂ C.carrier → ℂ → ℂ) j, coefficient (P.chart j) (p j) η =
      η ⟨chartAt ℂ (p j), chart_mem_atlas ℂ (p j)⟩ (chartAt ℂ (p j) (p j)) * d j := fun η j => by
    rw [hd]
    simp only [coefficient_apply, one_mul]
  have hd0 : ∀ j, d j ≠ 0 := fun j => by
    rw [hd]
    simp only [coefficient_apply, one_mul]
    exact deriv_coordinate_ne_zero (P.isLimit j).mem_atlas (IsManifold.chart_mem_maximalAtlas (p j))
      (P.mem_source j) (mem_chart_source ℂ (p j))
  obtain ⟨θ₀, hθ₀⟩ := (exists_regularValues_eq_iff (injective_sumElim_branch P H hp)
    fun j => v j / d j).2 fun F => by
    obtain ⟨G, hG, -, hnum⟩ := P.exists_tendsto H hq (eventually_finrank_le P H hq hp hreg) F.2
    have hlim : ∀ j, Tendsto (fun a => numerator (P.coord j a) (P.pole q j a) (G a)
        (P.pole q j a)) l (𝓝 (numerator (P.chart j) (P.centre j) F (P.centre j))) := fun j => by
      have hr := (P.isLimit j).pos
      have hsub : ball (P.centre j) (P.radius j) ⊆ (P.chart j).target :=
        ball_subset_closedBall.trans (P.isLimit j).subset_target
      obtain ⟨K, hK, hFK⟩ := polarFunctions.exists_eq_div F.2 (P.isLimit j).mem_atlas
        (P.mem_source j) isOpen_ball (mem_ball_self hr) hsub fun w hw hne ⟨i, hi⟩ => by
          have hwd : (P.chart j).symm w ∈ P.disc j := mem_image_of_mem _ (ball_subset_closedBall hw)
          obtain rfl : i = j := by
            by_contra hij
            exact Set.disjoint_left.1 (P.pairwise_disjoint hij) (P.mem_disc i) (hi ▸ hwd)
          exact hne (by rw [hi, (P.chart i).right_inv (hsub hw)])
      have hc : ContinuousAt (numerator (P.chart j) (P.centre j) F) (P.centre j) :=
        (hK.continuousOn.congr (numerator_eqOn isOpen_ball hK.continuousOn hFK)).continuousAt
          (ball_mem_nhds _ hr)
      refine (hnum j (P.radius j / 8) (by linarith)).tendsto_comp hc.continuousWithinAt ?_
      refine tendsto_nhdsWithin_iff.2 ⟨P.tendsto_pole hq j, ?_⟩
      exact (P.tendsto_pole hq j).eventually (closedBall_mem_nhds _ (by linarith))
    have hsum : ∀ᶠ a in l, ∑ j, numerator (P.coord j a) (P.pole q j a) (G a) (P.pole q j a) *
        coefficient (P.coord j a) (q a j) (θ a : atlas ℂ (D a).carrier → ℂ → ℂ) = 0 := by
      filter_upwards [eventually_injective_pole P H hq] with a ha
      rw [← sum_residueMap_mul_regularValues_eq_zero ha.1 ⟨G a, hG a⟩ (θ a)]
      exact Finset.sum_congr rfl fun j _ =>
        numerator_mul_coefficient (ha.2 j).1 (ha.2 j).2 ⟨G a, hG a⟩ _
    have h1 := tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ =>
      ((hlim j).mono_left hu).mul (hv j)) (tendsto_const_nhds.congr' ((hsum.filter_mono hu).mono
        fun a ha => ha.symm))
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := numerator_mul_coefficient (P.isLimit j).mem_atlas (P.mem_source j) F fun _ _ => 1
    rw [mul_one] at h2
    rw [← h2, mul_assoc, mul_div_cancel₀ _ (hd0 j)]
    rfl
  exact ⟨θ₀, fun j => by rw [hcoef, ← div_mul_cancel₀ (v j) (hd0 j), ← congrFun hθ₀ j]; rfl⟩

omit [Fintype ι] in
/-- Coefficients at points which determine the regular differentials determine them. -/
theorem eq_of_coefficient_eq (hreg : Function.Injective (regularValues C.node p))
    {z : ι → OpenPartialHomeomorph C.carrier ℂ}
    (hz : ∀ j, z j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier ∧ p j ∈ (z j).source)
    {θ θ' : regularOneForms C.node}
    (h : ∀ j, coefficient (z j) (p j) (θ : atlas ℂ C.carrier → ℂ → ℂ) =
      coefficient (z j) (p j) (θ' : atlas ℂ C.carrier → ℂ → ℂ)) : θ = θ' :=
  hreg (funext fun j => mul_right_cancel₀ (deriv_coordinate_ne_zero (hz j).1
    (IsManifold.chart_mem_maximalAtlas (p j)) (hz j).2 (mem_chart_source ℂ (p j))) (h j))

include P in
/-- Convergence at test points is convergence at any other point off the special points. -/
private theorem tendsto_coefficient_of_notMem
    (H : IsCurveLimit l C.node (fun a => (D a).node) h B)
    (hq : IsPoleFamily l h p q) (hp : Function.Injective p)
    (hreg : Function.Injective (regularValues C.node p))
    {θ : ∀ a, regularOneForms (D a).node} {θ₀ : regularOneForms C.node}
    (hv : ∀ j, Tendsto (fun a => coefficient (P.coord j a) (q a j)
      (θ a : atlas ℂ (D a).carrier → ℂ → ℂ)) l
        (𝓝 (coefficient (P.chart j) (p j) (θ₀ : atlas ℂ C.carrier → ℂ → ℂ))))
    {x : C.carrier} (hx : x ∉ B) (hxp : x ∉ range p) {z : OpenPartialHomeomorph C.carrier ℂ} {r : ℝ}
    {φ : ∀ a, OpenPartialHomeomorph (D a).carrier ℂ} (hxz : x ∈ z.source)
    (hz : IsCoordinateLimit l h z (z x) r φ) {y : ∀ a, (D a).carrier}
    (hy : ∀ V ∈ 𝓝 x, ∀ᶠ a in l, y a ∈ h a '' V) :
    Tendsto (fun a => coefficient (φ a) (y a) (θ a : atlas ℂ (D a).carrier → ℂ → ℂ)) l
      (𝓝 (coefficient z x (θ₀ : atlas ℂ C.carrier → ℂ → ℂ))) := by
  let p' : Option ι → C.carrier := fun o => o.elim x p
  let q' : ∀ a, Option ι → (D a).carrier := fun a o => o.elim (y a) (q a)
  have hp' : Function.Injective p' := by
    rintro (_ | i) (_ | j) hij
    exacts [rfl, (hxp ⟨j, hij.symm⟩).elim, (hxp ⟨i, hij⟩).elim, congrArg some (hp hij)]
  have hq' : IsPoleFamily l h p' q' := by
    rintro (_ | j)
    exacts [hy, hq j]
  obtain ⟨P', hchart, hcoord⟩ := H.exists_poleCoordinates (p := p') hp'
    (Option.rec hx P.notMem_special) (z := fun o => o.elim z P.chart)
    (r := fun o => o.elim r P.radius) (φ := fun o => o.elim φ P.coord)
    (Option.rec hxz P.mem_source) (Option.rec hz P.isLimit)
  have hreg' : Function.Injective (regularValues C.node p') := fun η η' he =>
    hreg (funext fun j => congrFun he (some j))
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun u hu => ?_
  set f : α → ℂ := fun a => coefficient (φ a) (y a) (θ a : atlas ℂ (D a).carrier → ℂ → ℂ)
  -- after rescaling all coefficients are bounded
  set s : α → ℂ := fun a => ((1 + ‖f a‖)⁻¹ : ℝ) with hs
  have hpos : ∀ a, 0 < 1 + ‖f a‖ := fun a => by positivity
  have hsn : ∀ a, ‖s a‖ = (1 + ‖f a‖)⁻¹ := fun a => by
    rw [hs, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hpos a).le)]
  have hsf : ∀ a, ‖s a * f a‖ = 1 - ‖s a‖ := fun a => by
    rw [norm_mul, hsn, eq_sub_iff_add_eq, ← mul_add_one, add_comm ‖f a‖,
      inv_mul_cancel₀ (hpos a).ne']
  obtain ⟨s₀, -, hs₀⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (u.map s)
    (by
      refine le_principal_iff.2 (Filter.mem_map.2 (univ_mem' fun a => ?_))
      rw [mem_preimage, mem_closedBall_zero_iff]
      linarith [hsf a, norm_nonneg (s a * f a)])
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (u.map (s * f))
    (by
      refine le_principal_iff.2 (Filter.mem_map.2 (univ_mem' fun a => ?_))
      rw [mem_preimage, mem_closedBall_zero_iff]
      exact (hsf a).le.trans (by linarith [norm_nonneg (s a)]))
  have hs₀ : Tendsto s u (𝓝 s₀) := hs₀
  have ht : Tendsto (fun a => s a * f a) u (𝓝 t) := ht
  have hnorm : ‖t‖ = 1 - ‖s₀‖ := tendsto_nhds_unique (ht.norm.congr hsf)
    (tendsto_const_nhds.sub hs₀.norm)
  obtain ⟨θ₁, hθ₁⟩ := exists_regularOneForms_of_tendsto P' H hq' hp' hreg' hu
    (θ := fun a => s a • θ a) (v := fun o => o.elim t fun j =>
      s₀ * coefficient (P.chart j) (p j) (θ₀ : atlas ℂ C.carrier → ℂ → ℂ)) (by
        rw [hcoord]
        rintro (_ | j)
        · exact ht.congr fun a => (map_smul (coefficient (φ a) (y a)) (s a) _).symm
        · exact (hs₀.mul ((hv j).mono_left hu)).congr fun a =>
            (map_smul (coefficient (P.coord j a) (q a j)) (s a) _).symm)
  rw [hchart] at hθ₁
  have he : θ₁ = s₀ • θ₀ := eq_of_coefficient_eq hreg (z := P.chart)
    (fun j => ⟨(P.isLimit j).mem_atlas, P.mem_source j⟩) fun j =>
      (hθ₁ (some j)).trans (map_smul (coefficient (P.chart j) (p j)) s₀ _).symm
  have ht' : t = s₀ * coefficient z x (θ₀ : atlas ℂ C.carrier → ℂ → ℂ) :=
    (hθ₁ none).symm.trans (by rw [he]; exact map_smul (coefficient z x) s₀ _)
  have hs0 : s₀ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ht'
    simp [ht'] at hnorm
  have h1 := ht.div hs₀ hs0
  rw [ht', mul_div_cancel_left₀ _ hs0] at h1
  refine h1.congr fun a => mul_div_cancel_left₀ (f a) fun h0 => ?_
  rw [← norm_eq_zero, hsn] at h0
  exact (inv_pos.2 (hpos a)).ne' h0

include P in
/-- **Convergence at test points is convergence.** -/
theorem tendsToForm_of_tendsto (H : IsCurveLimit l C.node (fun a => (D a).node) h B)
    (hq : IsPoleFamily l h p q) (hp : Function.Injective p)
    (hreg : Function.Injective (regularValues C.node p))
    {θ : ∀ a, regularOneForms (D a).node} {θ₀ : regularOneForms C.node}
    (hv : ∀ j, Tendsto (fun a => coefficient (P.coord j a) (q a j)
      (θ a : atlas ℂ (D a).carrier → ℂ → ℂ)) l
        (𝓝 (coefficient (P.chart j) (p j) (θ₀ : atlas ℂ C.carrier → ℂ → ℂ)))) :
    TendsToForm l h B (fun a => (θ a : atlas ℂ (D a).carrier → ℂ → ℂ)) θ₀ := by
  intro x hx z r φ hxz hz y hy
  have := C.compactSpace
  -- other test points, off the point
  have hfin : (B ∪ insert x (range p)).Finite :=
    H.finite_special.union ((finite_range p).insert x)
  obtain ⟨p₂, hp₂, hp₂U, hreg₂⟩ := exists_regularValues_bijective (node := C.node)
    hfin.isClosed.isOpen_compl fun w => by
      obtain ⟨v, hv, hvU⟩ := exists_mem_connectedComponent_notMem hfin w
      exact ⟨v, hvU, hv⟩
  obtain ⟨P₂⟩ := H.nonempty_poleCoordinates hp₂ fun j hj => (hp₂U j).1 (Or.inl hj)
  exact tendsto_coefficient_of_notMem P₂ H isPoleFamily_comp hp₂ hreg₂.1 (fun j =>
    tendsto_coefficient_of_notMem P H hq hp hreg hv (P₂.notMem_special j)
      (fun hj => (hp₂U j).1 (Or.inr (Or.inr hj))) (P₂.mem_source j) (P₂.isLimit j)
      (isPoleFamily_comp j)) hx (fun ⟨j, hj⟩ => (hp₂U j).1 (Or.inr (Or.inl hj))) hxz hz hy

/-- Convergence of regular differentials pulls back along filters. -/
theorem TendsToForm.comp_tendsto (H : IsCurveLimit l C.node (fun a => (D a).node) h B)
    {θ : ∀ a, regularOneForms (D a).node} {θ₀ : regularOneForms C.node}
    (hθ : TendsToForm l h B (fun a => (θ a : atlas ℂ (D a).carrier → ℂ → ℂ)) θ₀) {β : Type*}
    {l' : Filter β} {f : β → α} (hf : Tendsto f l' l) :
    TendsToForm l' (fun b => h (f b)) B
      (fun b => (θ (f b) : atlas ℂ (D (f b)).carrier → ℂ → ℂ)) θ₀ := by
  have := C.compactSpace
  obtain ⟨p, hp, hpU, hreg⟩ := exists_regularValues_bijective (node := C.node)
    H.finite_special.isClosed.isOpen_compl fun w => by
      obtain ⟨v, hv, hvU⟩ := exists_mem_connectedComponent_notMem H.finite_special w
      exact ⟨v, hvU, hv⟩
  obtain ⟨P⟩ := H.nonempty_poleCoordinates hp fun j => (hpU j).1
  let P' : PoleCoordinates l' (fun b => h (f b)) p B :=
    ⟨P.chart, P.radius, fun j b => P.coord j (f b), P.mem_source,
      fun j => (P.isLimit j).comp_tendsto hf, P.disjoint_special, P.pairwise_disjoint⟩
  exact tendsToForm_of_tendsto P' (H.comp_tendsto hf) isPoleFamily_comp hp hreg.1 fun j =>
    (hθ _ (P.notMem_special j) _ _ _ (P.mem_source j) (P.isLimit j) _ (isPoleFamily_comp j)).comp hf

include P in
/-- **Test points stay test points**: when the values at the points determine the regular
differentials of the limit, eventually the values at the poles determine those of the converging
curves. -/
theorem eventually_regularValues_injective (H : IsCurveLimit l C.node (fun a => (D a).node) h B)
    (hq : IsPoleFamily l h p q) (hp : Function.Injective p)
    (hreg : Function.Injective (regularValues C.node p)) :
    ∀ᶠ a in l, Function.Injective (regularValues (D a).node (q a)) := by
  have := C.compactSpace
  have := fun a => (D a).compactSpace
  cases isEmpty_or_nonempty ι
  · have h1 : finrank ℂ (regularOneForms C.node) = 0 :=
      finrank_zero_iff.2 (hreg.subsingleton)
    refine .of_forall fun a => ?_
    rw [finrank_regularOneForms, ← finrank_regularOneForms (D a)] at h1
    have := finrank_zero_iff.1 h1
    exact Function.injective_of_subsingleton _
  obtain ⟨y, -, hy, hev⟩ := exists_testPoints (node := C.node) (p := p) H.finite_special
  obtain ⟨e, he, -⟩ := P.eventually_exists_linearEquiv H hq hy hev
    (eventually_finrank_le P H hq hp hreg)
  filter_upwards [he, eventually_injective_pole P H hq] with a ha hinj
  have h1 := finrank_polarFunctions_add_finrank_regularValues C.connected
    (injective_sumElim_branch P H hp)
  have h2 := finrank_polarFunctions_add_finrank_regularValues (D a).connected hinj.1
  rw [LinearMap.finrank_range_of_inj hreg, finrank_regularOneForms] at h1
  rw [← (LinearEquiv.ofBijective (e a) ha.1).finrank_eq] at h2
  refine LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 ?_)
  have h3 := (regularValues (D a).node (q a)).finrank_range_add_finrank_ker
  rw [finrank_regularOneForms] at h3
  omega

end RiemannSurface
