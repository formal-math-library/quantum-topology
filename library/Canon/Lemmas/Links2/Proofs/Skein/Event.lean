/-
A core that moves through another one, and paths that cross the discriminant.
-/
import Canon.Lemmas.Knot.SingularLinkMap
import Canon.Lemmas.Knot.SingularLinkMarking
import Canon.Lemmas.Skein.Transparency.Event
import Canon.Published2.FiniteType.DiscriminantCrossing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Events of moving cores

In a family of bands in a three-manifold an *event* of the proofs (`Skein.IsEvent`) is a moment at
which the moving core crosses another core. The cores are then a path of closed curves that crosses
the discriminant (`Published2.FiniteType.IsDiscriminantCrossing`).

## Main definition

* `coreLoops B δ`: the cores of the bands `B`, with period `2π`, and with the line in place of the
  interval `[-δ, δ]` of times.

## Main result

* `isEvent_iff`: a family of bands has an event exactly when one band moves and the cores are a path
  that crosses the discriminant in the given point.
-/

open Set
open scoped Manifold ContDiff Real

namespace Published2.Links.SkeinEvent

open Knot Published2.FiniteType

/-! ### The times -/

/-- The line mapped onto the interval `[-δ, δ]`, with `0` as the only zero. -/
noncomputable def time (δ u : ℝ) : ℝ :=
  δ * (2 * u / (1 + u ^ 2))

variable {δ : ℝ}

/-- The map of the times is smooth. -/
theorem contDiff_time : ContDiff ℝ ∞ (time δ) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_id).div
    (contDiff_const.add (contDiff_id.pow 2)) fun u => by positivity)

/-- Its values are times of the interval. -/
theorem time_mem (hδ : 0 < δ) (u : ℝ) : time δ u ∈ Icc (-δ) δ := by
  have h : |2 * u / (1 + u ^ 2)| ≤ 1 := by
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> nlinarith [sq_nonneg (u + 1), sq_nonneg (u - 1)]
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  constructor <;> unfold time <;> nlinarith

/-- It has one zero. -/
theorem time_eq_zero_iff (hδ : 0 < δ) {u : ℝ} : time δ u = 0 ↔ u = 0 := by
  have : 1 + u ^ 2 ≠ 0 := by positivity
  simp [time, hδ.ne', this]

/-- Every time of the interval is a value. -/
theorem exists_time_eq {x : ℝ} (hx : x ∈ Icc (-δ) δ) : ∃ u, time δ u = x := by
  have h₁ : time δ (-1) = -δ := by norm_num [time]
  have h₂ : time δ 1 = δ := by norm_num [time]
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (f := time δ) (a := -1) (b := 1) (by norm_num)
    contDiff_time.continuous.continuousOn (by rwa [h₁, h₂])
  exact ⟨u, hu⟩

/-- It is regular at its zero. -/
theorem hasDerivAt_time_zero : HasDerivAt (time δ) (2 * δ) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).div
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1) (by norm_num)).const_mul δ
  exact h.congr_deriv (by simp [mul_comm])

/-! ### The cores -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {B : ℝ → Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {s₁ s₂ : ℝ}

/-- **The cores of a family of bands**, as closed curves of period `2π`, at all times of the
interval `[-δ, δ]`. -/
noncomputable def coreLoops (B : ℝ → Fin n → ℝ × ℝ → M) (δ : ℝ) : ℝ → Fin n → ℝ → M :=
  fun u i t => B (time δ u) i (t / (2 * π), 0)

/-- Three vectors of a space of dimension three span it exactly when they are linearly
independent. -/
theorem span_iff_linearIndependent (hE : Module.finrank ℝ E = 3) (x y z : E) {c d : ℝ} (hc : c ≠ 0)
    (hd : d ≠ 0) : (∀ v, ∃ (a : ℝ × ℝ) (b : ℝ), a.1 • x + a.2 • z + b • y = v) ↔
      LinearIndependent ℝ ![c • x, c • y, d • z] := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have h (v : E) : v ∈ Submodule.span ℝ (range ![c • x, c • y, d • z]) ↔
      ∃ (a : ℝ × ℝ) (b : ℝ), a.1 • x + a.2 • z + b • y = v := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨(f 0 * c, f 2 * d), f 1 * c, ?_⟩
      simp [Fin.sum_univ_three, mul_smul]
      abel
    · rintro ⟨a, b, rfl⟩
      refine ⟨![a.1 / c, b / c, a.2 / d], ?_⟩
      simp [Fin.sum_univ_three, smul_smul, hc, hd]
      abel
  simp only [← h]
  exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank (fun v _ => h v)
    (by simp [hE]), fun h v => (h.span_eq_top_of_card_eq_finrank' (by simp [hE])).ge trivial⟩

/-- The velocity of the image of a curve of a normed space. -/
theorem velocity_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M}
    (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) {γ : ℝ → F} {γ' x : F} {t : ℝ} (hγ : HasDerivAt γ γ' t)
    (hx : γ t = x) : velocity I (fun s => f (γ s)) t = mfderiv 𝓘(ℝ, F) I f x γ' := by
  rw [velocity_comp_left hx (hf.mdifferentiable (by simp) x) hγ.differentiableAt.mdifferentiableAt,
    velocity_eq_deriv, hγ.deriv]

/-- Points of the circles of length `1` as points of those of length `2π`. -/
theorem sameParam_iff {p q : Fin n × ℝ} : SameParam p q ↔
    p.1 = q.1 ∧ ∃ m : ℤ, p.2 / (2 * π) = q.2 / (2 * π) + m := by
  refine and_congr_right fun _ => exists_congr fun m => ?_
  have := Real.pi_pos
  field_simp
  constructor <;> intro h <;> linarith

section

variable (hB : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2)

include hB in
/-- The cores depend smoothly on the time. -/
theorem contMDiff_coreLoops (i : Fin n) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
    fun x : ℝ × ℝ => coreLoops B δ x.1 i x.2 :=
  (hB i).comp ((contDiff_time.contMDiff.comp contMDiff_fst).prodMk_space
    (((contDiff_id.div_const _).contMDiff.comp contMDiff_snd).prodMk_space contMDiff_const))

include hB in
/-- A core is immersed where its band is. -/
theorem mfderiv_coreLoops_ne_zero {u : ℝ} {i : Fin n} {t : ℝ}
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (B (time δ u) i) (t / (2 * π), 0))) :
    mfderiv 𝓘(ℝ, ℝ) I (coreLoops B δ u i) t ≠ 0 := by
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (B (time δ u) i) :=
    (hB i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hγ := ((hasDerivAt_id t).div_const (2 * π)).prodMk (hasDerivAt_const t (0 : ℝ))
  have hv : velocity I (coreLoops B δ u i) t = _ := velocity_comp hb hγ rfl
  rw [ne_eq, ← velocity_eq_zero_iff, hv]
  exact fun h0 => absurd (congrArg Prod.fst (h (h0.trans (map_zero _).symm)))
    (one_div_ne_zero (by positivity))

include hB in
/-- The velocities at the crossing of two cores span the tangent space exactly when they are
linearly independent. -/
theorem transverse_iff (hE : Module.finrank ℝ E = 3) (hδ : 0 < δ)
    (hfix : ∀ u, B u i₁ = B 0 i₁) :
    (∀ v : E, ∃ (a : ℝ × ℝ) (c : ℝ),
      (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => B q.2 i₂ (q.1, 0)) (s₂, 0) a) +
        (show E from mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => B 0 i₁ (y, 0)) s₁ c) = v) ↔
      LinearIndependent ℝ ![velocity I (coreLoops B δ 0 i₂) (s₂ * (2 * π)),
        velocity I (coreLoops B δ 0 i₁) (s₁ * (2 * π)),
        velocity I (fun u => coreLoops B δ u i₂ (s₂ * (2 * π))) 0 -
          velocity I (fun u => coreLoops B δ u i₁ (s₁ * (2 * π))) 0] := by
  have hπ : 2 * π ≠ 0 := by positivity
  have h0 : time δ 0 = 0 := (time_eq_zero_iff hδ).2 rfl
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => B q.2 i₂ (q.1, 0) :=
    (hB i₂).comp (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)).contMDiff
  have hC : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun y : ℝ => B 0 i₁ (y, 0) :=
    (hB i₁).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contMDiff
  let A : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => B q.2 i₂ (q.1, 0)) (s₂, 0)
  let C : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => B 0 i₁ (y, 0)) s₁
  have h₁ : velocity I (coreLoops B δ 0 i₂) (s₂ * (2 * π)) = (1 / (2 * π)) • A (1, 0) := by
    refine (velocity_comp hA (γ := fun t => (t / (2 * π), time δ 0)) (x := (s₂, 0))
      (((hasDerivAt_id _).div_const (2 * π)).prodMk (hasDerivAt_const _ _))
      (by simp [h0, hπ])).trans ?_
    change A (1 / (2 * π), 0) = _
    rw [← map_smul]
    simp
  have h₂ : velocity I (coreLoops B δ 0 i₁) (s₁ * (2 * π)) = (1 / (2 * π)) • C 1 := by
    have e : coreLoops B δ 0 i₁ = fun t => B 0 i₁ (t / (2 * π), 0) := by
      funext t
      rw [coreLoops, h0]
    rw [e]
    refine (velocity_comp hC (γ := fun t => t / (2 * π)) (x := s₁)
      ((hasDerivAt_id _).div_const (2 * π)) (by simp [hπ])).trans ?_
    change C (1 / (2 * π)) = _
    rw [← map_smul]
    simp
  have h₃ : velocity I (fun u => coreLoops B δ u i₂ (s₂ * (2 * π))) 0 = (2 * δ) • A (0, 1) := by
    refine (velocity_comp hA (γ := fun u => (s₂ * (2 * π) / (2 * π), time δ u)) (x := (s₂, 0))
      ((hasDerivAt_const _ _).prodMk hasDerivAt_time_zero) (by simp [h0, hπ])).trans ?_
    change A (0, 2 * δ) = _
    rw [← map_smul]
    simp
  have h₄ : velocity I (fun u => coreLoops B δ u i₁ (s₁ * (2 * π))) 0 = 0 := by
    have e : (fun u => coreLoops B δ u i₁ (s₁ * (2 * π))) = fun _ => B 0 i₁ (s₁, 0) := by
      funext u
      rw [coreLoops, hfix, mul_div_cancel_right₀ _ hπ]
    rw [e, velocity_eq_zero_iff, mfderiv_const]
  rw [h₁, h₂, h₃, h₄, sub_zero, ← span_iff_linearIndependent hE _ _ _ (one_div_ne_zero hπ)
    (mul_ne_zero two_ne_zero hδ.ne')]
  refine forall_congr' fun v => exists_congr fun a => exists_congr fun c => ?_
  change A a + C c = v ↔ _
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add]
  simp

end

/-- Two points of the cores coincide only at the time `0`, and there only in the given points. -/
def MeetOnce (B : ℝ → Fin n → ℝ × ℝ → M) (δ : ℝ) (p₁ p₂ : Fin n × ℝ) : Prop :=
  ∀ (u : ℝ) (p q : Fin n × ℝ), coreLoops B δ u p.1 p.2 = coreLoops B δ u q.1 q.2 →
    SameParam p q ∨ u = 0 ∧ (SameParam p p₂ ∧ SameParam q p₁ ∨ SameParam p p₁ ∧ SameParam q p₂)

omit [TopologicalSpace M] in
/-- The cores have period `2π`. -/
theorem coreLoops_eq (hper : ∀ u i s t, B u i (s + 1, t) = B u i (s, t)) (u : ℝ) {p q : Fin n × ℝ}
    (h : SameParam p q) : coreLoops B δ u p.1 p.2 = coreLoops B δ u q.1 q.2 := by
  obtain ⟨h₁, m, h₂⟩ := sameParam_iff.1 h
  have := (show Function.Periodic (fun s => B (time δ u) q.1 (s, 0)) 1 from
    fun s => hper _ _ s 0).int_mul m (q.2 / (2 * π))
  rw [coreLoops, coreLoops, h₁, h₂]
  simpa using this

/-- The cores cross the discriminant, with the double point in the given points, exactly when they
coincide only there and their velocities are independent. -/
theorem isDiscriminantCrossing_iff [IsManifold I ∞ M] [T2Space M] (hδ : 0 < δ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2)
    (hper : ∀ u i s t, B u i (s + 1, t) = B u i (s, t))
    (himm : ∀ u ∈ Icc (-δ) δ, ∀ i s,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (B u i) (s, 0)))
    (hint : ∀ u ∈ Icc (-δ) δ, ∀ i s, I.IsInteriorPoint (B u i (s, 0))) {p₁ p₂ : Fin n × ℝ}
    (hp : ¬ SameParam p₂ p₁) (hmeet : coreLoops B δ 0 p₂.1 p₂.2 = coreLoops B δ 0 p₁.1 p₁.2) :
    IsDiscriminantCrossing I (coreLoops B δ) ↔ MeetOnce B δ p₁ p₂ ∧
      LinearIndependent ℝ ![velocity I (coreLoops B δ 0 p₂.1) p₂.2,
        velocity I (coreLoops B δ 0 p₁.1) p₁.2, velocity I (fun u => coreLoops B δ u p₂.1 p₂.2) 0 -
          velocity I (fun u => coreLoops B δ u p₁.1 p₁.2) 0] := by
  have hsmooth (u : ℝ) (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (coreLoops B δ u i) :=
    (contMDiff_coreLoops hB i).comp (contMDiff_const.prodMk contMDiff_id)
  have hne (u : ℝ) (i : Fin n) (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) I (coreLoops B δ u i) t ≠ 0 :=
    mfderiv_coreLoops_ne_zero hB (himm _ (time_mem hδ u) _ _)
  constructor
  · intro h
    refine ⟨fun u p q hpq => ?_, h.linearIndependent _ _ hp hmeet⟩
    by_cases hu : u = 0
    · obtain ⟨K₀, hK₀⟩ := h.exists_singularLink
      obtain ⟨br, hbr⟩ := K₀.exists_marking
      rw [hK₀] at hbr
      rcases (hbr.1 p q).1 (hu ▸ hpq) with h' | ⟨j, b, h₁, h₂⟩
      · exact .inl h'
      obtain ⟨j', b', h₃, h₄⟩ := ((hbr.1 p₂ p₁).1 hmeet).resolve_left hp
      obtain rfl : j = j' := Subsingleton.elim _ _
      refine .inr ⟨hu, ?_⟩
      by_cases hb : b = b'
      · subst hb
        exact .inl ⟨h₁.trans h₃.symm, h₂.trans h₄.symm⟩
      · obtain rfl : b = !b' := by cases b <;> cases b' <;> simp_all
        rw [Bool.not_not] at h₂
        exact .inr ⟨h₁.trans h₄.symm, h₂.trans h₃.symm⟩
    · obtain ⟨L, hL⟩ := h.exists_link u hu
      exact .inl ((L.apply_eq_iff_sameParam p q).1 (by rw [hL, hpq]))
  · rintro ⟨h, hlin⟩
    let K : MarkedSingularLink I M n 1 :=
      .mk (coreLoops B δ 0) (fun _ b => bif b then p₂ else p₁) (hsmooth 0) (hne 0)
        (fun i t => hint _ (time_mem hδ 0) _ _)
        (fun p q => ⟨fun h' => (h 0 p q h').imp_right fun h' => h'.2.elim
            (fun h' => ⟨0, true, h'⟩) fun h' => ⟨0, false, h'⟩, fun h' => by
          rcases h' with h' | ⟨j, b, h₁, h₂⟩
          · exact coreLoops_eq hper 0 h'
          rw [coreLoops_eq hper 0 h₁, coreLoops_eq hper 0 h₂]
          cases b <;> simp [hmeet]⟩)
        (fun j b j' b' h' => ⟨Subsingleton.elim _ _, by
          cases b <;> cases b' <;> first | rfl | exact (hp h').elim | exact (hp h'.symm).elim⟩)
        fun j => by
          convert hlin.comp ![0, 1] (by decide) using 1
          funext i
          fin_cases i <;> rfl
    refine ⟨contMDiff_coreLoops hB, fun u hu => ⟨{
      toFun := coreLoops B δ u
      contMDiff' := hsmooth u
      periodic' i t := coreLoops_eq hper u (sameParam_add_two_pi i t)
      mfderiv_ne_zero' := hne u
      injective' i j s t h' := (h u (i, s) (j, t) h').resolve_right fun h => hu h.1 }, rfl⟩,
      ⟨K.1, rfl⟩, fun p q hpq h' => ?_⟩
    have hv {p q : Fin n × ℝ} (e : SameParam p q) : velocity I (coreLoops B δ 0 p.1) p.2 =
        velocity I (coreLoops B δ 0 q.1) q.2 := K.velocity_eq_of_sameParam e
    have ht {p q : Fin n × ℝ} (e : SameParam p q) :
        (fun u => coreLoops B δ u p.1 p.2) = fun u => coreLoops B δ u q.1 q.2 :=
      funext fun u => coreLoops_eq hper u e
    obtain ⟨-, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := (h 0 p q h').resolve_left hpq
    · rwa [hv h₁, hv h₂, ht h₁, ht h₂]
    · rw [hv h₁, hv h₂, ht h₁, ht h₂]
      exact MarkedSingularLink.linearIndependent_swap_neg_sub hlin

/-- The events in a smooth family of bands, of period `1` and immersed in the interior along their
cores, in which only the band `i₂` moves. -/
theorem isEvent_iff_of_family [IsManifold I ∞ M] [T2Space M] (hE : Module.finrank ℝ E = 3)
    (hδ : 0 < δ) (hB : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2)
    (hper : ∀ u i s t, B u i (s + 1, t) = B u i (s, t)) (hfix : ∀ u, ∀ i, i ≠ i₂ → B u i = B 0 i)
    (himm : ∀ u ∈ Icc (-δ) δ, ∀ i s,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (B u i) (s, 0)))
    (hint : ∀ u ∈ Icc (-δ) δ, ∀ i s, I.IsInteriorPoint (B u i (s, 0))) :
    Skein.IsEvent I B i₁ i₂ s₁ s₂ δ ↔
      i₁ ≠ i₂ ∧ B 0 i₂ (s₂, 0) = B 0 i₁ (s₁, 0) ∧ IsDiscriminantCrossing I (coreLoops B δ) := by
  have hπ : 2 * π ≠ 0 := by positivity
  have h0 : time δ 0 = 0 := (time_eq_zero_iff hδ).2 rfl
  have hP (i j : Fin n) (s s' : ℝ) : SameParam (i, s * (2 * π)) (j, s' * (2 * π)) ↔
      i = j ∧ ∃ m : ℤ, s = s' + m := by simp [sameParam_iff, hπ]
  have hL (u : ℝ) (i : Fin n) (s : ℝ) :
      coreLoops B δ u i (s * (2 * π)) = B (time δ u) i (s, 0) := by
    rw [coreLoops, mul_div_cancel_right₀ _ hπ]
  have key (hne : i₁ ≠ i₂) (hmeet : B 0 i₂ (s₂, 0) = B 0 i₁ (s₁, 0)) :=
    isDiscriminantCrossing_iff hδ hB hper himm hint (p₁ := (i₁, s₁ * (2 * π)))
      (p₂ := (i₂, s₂ * (2 * π))) (fun h => hne h.1.symm) (by rw [hL, hL, h0, hmeet])
  constructor
  · intro he
    refine ⟨he.ne, he.meet, (key he.ne he.meet).2 ⟨fun u p q h => ?_,
      (transverse_iff hB hE hδ fun u => hfix u i₁ he.ne).1 he.transverse⟩⟩
    have hu := time_mem hδ u
    have hm (p q : Fin n × ℝ) (hp : p.1 = i₂) (hq : q.1 ≠ i₂)
        (h : coreLoops B δ u p.1 p.2 = coreLoops B δ u q.1 q.2) :
        u = 0 ∧ SameParam p (i₂, s₂ * (2 * π)) ∧ SameParam q (i₁, s₁ * (2 * π)) := by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := he.unique _ hu q.1 hq (p.2 / (2 * π)) (q.2 / (2 * π)) (by
        rwa [← hp])
      simp only [sameParam_iff, mul_div_cancel_right₀ _ hπ]
      exact ⟨(time_eq_zero_iff hδ).1 h₁, ⟨hp, h₃⟩, h₂, h₄⟩
    by_cases hpq : p.1 = q.1
    · obtain ⟨m, hm⟩ := he.embedded _ hu q.1 (q.2 / (2 * π)) (p.2 / (2 * π)) (hpq ▸ h.symm)
      exact .inl (sameParam_iff.2 ⟨hpq, m, hm⟩)
    by_cases hp : p.1 = i₂
    · obtain ⟨h0, h⟩ := hm p q hp (fun hq => hpq (hp.trans hq.symm)) h
      exact .inr ⟨h0, .inl h⟩
    by_cases hq : q.1 = i₂
    · obtain ⟨h0, h⟩ := hm q p hq hp h.symm
      exact .inr ⟨h0, .inr h.symm⟩
    · refine (he.disjoint _ _ hp hq hpq (p.2 / (2 * π)) (q.2 / (2 * π)) ?_).elim
      rwa [← hfix (time δ u) _ hp, ← hfix (time δ u) _ hq]
  · rintro ⟨hne, hmeet, h⟩
    obtain ⟨hM, hlin⟩ := (key hne hmeet).1 h
    have hM' {u : ℝ} (hu : u ∈ Icc (-δ) δ) {i j : Fin n} {s s' : ℝ}
        (h : B u i (s, 0) = B u j (s', 0)) : (i = j ∧ ∃ m : ℤ, s = s' + m) ∨ u = 0 ∧
          ((i = i₂ ∧ ∃ m : ℤ, s = s₂ + m) ∧ (j = i₁ ∧ ∃ m : ℤ, s' = s₁ + m) ∨
            (i = i₁ ∧ ∃ m : ℤ, s = s₁ + m) ∧ (j = i₂ ∧ ∃ m : ℤ, s' = s₂ + m)) := by
      obtain ⟨v, rfl⟩ := exists_time_eq hu
      simpa only [hP, time_eq_zero_iff hδ] using
        hM v (i, s * (2 * π)) (j, s' * (2 * π)) (by rw [hL, hL, h])
    refine ⟨hδ, hne, hB, hper, hfix, himm, hint, fun u hu i s s' h => ?_,
      fun i j hi hj hij s s' h => ?_, fun u hu i hi s s' h => ?_, hmeet,
      (transverse_iff hB hE hδ fun u => hfix u i₁ hne).2 hlin⟩
    · obtain ⟨-, m, h⟩ | ⟨-, ⟨⟨h, -⟩, h', -⟩ | ⟨⟨h, -⟩, h', -⟩⟩ := hM' hu h
      · exact ⟨-m, by push_cast; linarith⟩
      · exact (hne (h'.symm.trans h)).elim
      · exact (hne (h.symm.trans h')).elim
    · obtain ⟨h, -⟩ | ⟨-, ⟨⟨h, -⟩, -⟩ | ⟨-, h, -⟩⟩ := hM' ⟨by linarith, hδ.le⟩ h
      exacts [hij h, hi h, hj h]
    · obtain ⟨h, -⟩ | ⟨h0, ⟨⟨-, h⟩, h'⟩ | ⟨⟨h, -⟩, -⟩⟩ := hM' hu h
      exacts [(hi h.symm).elim, ⟨h0, h'.1, h, h'.2⟩, (hne h.symm).elim]

/-- **Events.** In a three-manifold there is an event of the proofs at the given points of two bands
of `B` exactly when

* `B` is a smooth family of bands, of period `1` and immersed in the interior along their cores, in
  which only the band `i₂` moves, and
* the cores of the two bands meet in the given points, and all cores together are a path that
  crosses the discriminant. -/
theorem isEvent_iff [IsManifold I ∞ M] [T2Space M] (hE : Module.finrank ℝ E = 3) :
    Skein.IsEvent I B i₁ i₂ s₁ s₂ δ ↔
      (0 < δ ∧ (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2) ∧
        (∀ u i s t, B u i (s + 1, t) = B u i (s, t)) ∧ (∀ u, ∀ i, i ≠ i₂ → B u i = B 0 i) ∧
        ∀ u ∈ Icc (-δ) δ, ∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (B u i) (s, 0)) ∧
          I.IsInteriorPoint (B u i (s, 0))) ∧
      i₁ ≠ i₂ ∧ B 0 i₂ (s₂, 0) = B 0 i₁ (s₁, 0) ∧ IsDiscriminantCrossing I (coreLoops B δ) := by
  constructor
  · intro h
    exact ⟨⟨h.pos, h.smooth, h.periodic, h.fixed,
      fun u hu i s => ⟨h.immersed u hu i s, h.interior u hu i s⟩⟩,
      (isEvent_iff_of_family hE h.pos h.smooth h.periodic h.fixed h.immersed h.interior).1 h⟩
  · rintro ⟨⟨hδ, hB, hper, hfix, him⟩, h⟩
    exact (isEvent_iff_of_family hE hδ hB hper hfix (fun u hu i s => (him u hu i s).1)
      fun u hu i s => (him u hu i s).2).2 h

end Published2.Links.SkeinEvent
