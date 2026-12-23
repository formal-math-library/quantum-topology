/-
Limits of functions with given polar parts on a varying model curve.
-/
import Canon.Lemmas.GromovWitten.Functions.Basic
import Canon.Lemmas.GromovWitten.Functions.MarkDisc

/-!
# Limits of polar functions

Let model curves `D(w)` tend to `D(w₀)`, and let polar parts at the marks, read in the discs around
them, converge.  Functions with these polar parts that are bounded off the discs converge along
every finer ultrafilter to a function on `D(w₀)` with the limiting polar parts.  Nothing is asked
of the poles, so they may vanish in the limit.

## Main definitions

* `GromovWitten.PolarPartsTendsto`: convergence of the polar parts.
* `GromovWitten.polarLim`: the limit of functions.

## Main results

* `GromovWitten.PolarPartsTendsto.isPolarFunction_polarLim`.
* `GromovWitten.PolarPartsTendsto.tendstoUniformlyOn_polarLim`,
  `GromovWitten.PolarPartsTendsto.tendstoUniformlyOn_regularLim`: convergence.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff
open StableMappingClass.Moduli StableMappingClass.Moduli.CoverDiscs

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}

section Regular

variable {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8}

/-- In the disc of a mark a polar function differs from its polar part by a holomorphic function. -/
theorem differentiableOn_sub_polar {hN : ∃ f P r, F.Normalises f P r} {R : Fin n → ℂ → ℂ}
    {f : F.Carrier w hw → ℂ} (h : IsPolarFunction (F.curve w hN hw)
      (fun i P => R i (markCoord F w hw i P)) f) {i : Fin n} {S : Set ℂ} (hS : IsOpen S)
    (hS2 : S ⊆ ball 0 2) (hR : DifferentiableOn ℂ (R i) (S \ {w.2.2 i})) :
    DifferentiableOn ℂ (fun ζ => f (discPoint F w hw i ζ) - R i ζ) S := by
  intro ζ hζ
  have hζ2 : ‖ζ‖ < 2 := mem_ball_zero_iff.1 (hS2 hζ)
  have hp := mdifferentiableAt_discPoint hw (i := i) hζ2
  by_cases he : ζ = w.2.2 i
  · subst he
    have h1 := h.sub i
    change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun P : F.Carrier w hw => f P - R i (markCoord F w hw i P))
      (F.markPoint w hw i) at h1
    rw [← discPoint_mark hw] at h1
    refine (mdifferentiableAt_iff_differentiableAt.1 ((h1.comp _ hp).congr_of_eventuallyEq
      ?_)).differentiableWithinAt
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hζ2] with v hv
    simp only [comp_apply, markCoord_discPoint hw hv.le]
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (discPoint F w hw i ζ) :=
      h.mdifferentiableAt _ fun j hj => he (by
        change F.markPoint w hw j = _ at hj
        rw [← discPoint_mark hw] at hj
        obtain ⟨rfl, h⟩ := discPoint_injective hw ((Param.norm_mark_lt hw j).le.trans (by norm_num))
          hζ2.le hj
        exact h.symm)
    have h2 := hR.differentiableAt ((hS.sdiff isClosed_singleton).mem_nhds ⟨hζ, he⟩)
    exact ((mdifferentiableAt_iff_differentiableAt.1 (h1.comp ζ hp)).sub h2).differentiableWithinAt

end Regular

variable {α : Type*} {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {w₀ : Param F.crit C.nodes n} {R : α → Fin n → ℂ → ℂ} {R₀ : Fin n → ℂ → ℂ} {ρ : ℝ}

/-- The model curves tend to the one at `w₀`; in the ball of radius `ρ` around the limit of a mark
the polar parts `R a i` and `R₀ i` are holomorphic off the mark, and the first tend to the second
uniformly on the compact sets without the mark. -/
structure PolarPartsTendsto (l : Filter α) (w : α → Param F.crit C.nodes n)
    (w₀ : Param F.crit C.nodes n) (R : α → Fin n → ℂ → ℂ) (R₀ : Fin n → ℂ → ℂ) (ρ : ℝ) : Prop where
  tendsto : Tendsto w l (𝓝 w₀)
  pos : 0 < ρ
  le_one : ρ ≤ 1
  differentiableOn : ∀ i, ∀ᶠ a in l,
    DifferentiableOn ℂ (R a i) (ball (w₀.2.2 i) ρ \ {(w a).2.2 i})
  differentiableOn_limit : ∀ i, DifferentiableOn ℂ (R₀ i) (ball (w₀.2.2 i) ρ \ {w₀.2.2 i})
  tendstoUniformlyOn : ∀ i, ∀ K ⊆ ball (w₀.2.2 i) ρ \ {w₀.2.2 i}, IsCompact K →
    TendstoUniformlyOn (fun a => R a i) (R₀ i) l K

namespace PolarPartsTendsto

variable {l : Filter α} (h : PolarPartsTendsto l w w₀ R R₀ ρ)
include h

/-- The marks converge. -/
theorem tendsto_mark (i : Fin n) : Tendsto (fun a => (w a).2.2 i) l (𝓝 (w₀.2.2 i)) :=
  ((by fun_prop : Continuous fun v : Param F.crit C.nodes n => v.2.2 i).tendsto w₀).comp h.tendsto

/-- On a compact set without the limit of the mark the polar parts are bounded. -/
theorem exists_bound {i : Fin n} {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ ball (w₀.2.2 i) ρ \ {w₀.2.2 i}) : ∃ M, ∀ᶠ a in l, ∀ ζ ∈ K, ‖R a i ζ‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((h.differentiableOn_limit i).continuousOn.mono
    hKs)
  refine ⟨1 + M, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h.tendstoUniformlyOn i K hKs hK) 1 one_pos]
    with a ha ζ hζ
  have h1 := ha ζ hζ
  rw [dist_comm, dist_eq_norm] at h1
  calc ‖R a i ζ‖ = ‖(R a i ζ - R₀ i ζ) + R₀ i ζ‖ := by rw [sub_add_cancel]
    _ ≤ ‖R a i ζ - R₀ i ζ‖ + ‖R₀ i ζ‖ := norm_add_le _ _
    _ ≤ 1 + M := add_le_add h1.le (hM ζ hζ)

end PolarPartsTendsto

variable (F) in
/-- The part of `C` off the discs of radius `3 / 2` around the critical points and branches and off
the discs of radius `ρ / 2` around the marks of `D(w₀)`. -/
def controlSet (w₀ : Param F.crit C.nodes n) (ρ : ℝ) : Set C.carrier :=
  {x | (∀ s : Cut F.crit C.nodes, x ∉ (F.coord (.inl s)).symm '' ball 0 (3 / 2)) ∧
    ∀ i, x ∉ (F.coord (.inr i)).symm '' ball (w₀.2.2 i) (ρ / 2)}

/-- A ball around a mark of `D(w₀)` lies in the disc. -/
theorem ball_mark_subset (hw₀ : ‖w₀‖ < 1 / 8) (hρ : ρ ≤ 1) (i : Fin n) :
    ball (w₀.2.2 i) ρ ⊆ ball 0 2 := fun ζ hζ => by
  have h1 := Param.norm_mark_lt hw₀ i
  rw [mem_ball, dist_eq_norm] at hζ
  rw [mem_ball_zero_iff]
  calc ‖ζ‖ = ‖(ζ - w₀.2.2 i) + w₀.2.2 i‖ := by rw [sub_add_cancel]
    _ ≤ ‖ζ - w₀.2.2 i‖ + ‖w₀.2.2 i‖ := norm_add_le _ _
    _ < 2 := by linarith

/-- The control set is compact and lies in the core. -/
theorem isCompact_controlSet (hw₀ : ‖w₀‖ < 1 / 8) (hρ : ρ ≤ 1) :
    IsCompact (controlSet F w₀ ρ) ∧ controlSet F w₀ ρ ⊆ F.core := by
  have := C.compactSpace
  constructor
  · refine IsClosed.isCompact ?_
    have h1 : IsClosed {x : C.carrier | ∀ s : Cut F.crit C.nodes,
        x ∉ (F.coord (.inl s)).symm '' ball 0 (3 / 2)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun s => (F.isOpen_image_symm _ isOpen_ball
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))).isClosed_compl
    have h2 : IsClosed {x : C.carrier | ∀ i,
        x ∉ (F.coord (.inr i)).symm '' ball (w₀.2.2 i) (ρ / 2)} := by
      simp only [ofPred_forall]
      refine isClosed_iInter fun i => (F.isOpen_image_symm _ isOpen_ball ?_).isClosed_compl
      by_cases hρ0 : 0 ≤ ρ
      · exact ((ball_subset_ball (by linarith)).trans (ball_mark_subset hw₀ hρ i)).trans
          ball_subset_closedBall
      · rw [ball_eq_empty.2 (by linarith)]
        exact empty_subset _
    exact h1.inter h2
  · intro x hx hx'
    obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 hx'
    have hz1 := mem_closedBall_zero_iff.1 hz
    exact hx.1 s ⟨z, mem_ball_zero_iff.2 (hz1.trans_lt (by norm_num)), rfl⟩

variable (F) in
/-- A mark of `D(w)` as a point of the core. -/
def markCore (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (i : Fin n) : F.core :=
  ⟨(F.coord (.inr i)).symm (w.2.2 i),
    symm_mem_core ((Param.norm_mark_lt hw i).le.trans (by norm_num))⟩

/-- Points of the disc of a mark are in no disc of a critical point or branch. -/
theorem symm_notMem_cut {i : Fin n} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) (s : Cut F.crit C.nodes) :
    (F.coord (.inr i)).symm ζ ∉ (F.coord (.inl s)).symm '' closedBall 0 2 := by
  rintro ⟨z, hz, he⟩
  exact absurd (F.eq_of_symm_eq (mem_closedBall_zero_iff.1 hz) hζ he).1 (by simp)

/-- Polar functions are holomorphic at the model points. -/
theorem IsPolarFunction.mdifferentiableAt_modelPoint {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8}
    {hN : ∃ f P r, F.Normalises f P r} {T : Fin n → F.Carrier w hw → ℂ} {f : F.Carrier w hw → ℂ}
    (h : IsPolarFunction (F.curve w hN hw) T f) (s : Cut F.crit C.nodes) (z : ℂ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (F.modelPoint w hw s z) :=
  h.mdifferentiableAt _ fun i => ofCore_ne_modelPoint (x := markCore F w hw i)
    (fun _ => symm_notMem_cut ((Param.norm_mark_lt hw i).le.trans (by norm_num)) _) s z

/-- Circles around the marks lie in the control set. -/
theorem symm_mem_controlSet (hw₀ : ‖w₀‖ < 1 / 8) (hρ1 : ρ ≤ 1) {i : Fin n} {ζ : ℂ}
    (h₁ : ρ / 2 ≤ dist ζ (w₀.2.2 i)) (h₂ : dist ζ (w₀.2.2 i) < ρ) :
    (F.coord (.inr i)).symm ζ ∈ controlSet F w₀ ρ := by
  have hζ : ‖ζ‖ ≤ 2 := (mem_ball_zero_iff.1 (ball_mark_subset hw₀ hρ1 i h₂)).le
  refine ⟨fun s hs => symm_notMem_cut hζ s (image_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by norm_num))) hs), fun j => ?_⟩
  rintro ⟨z, hz, he⟩
  obtain ⟨hj, rfl⟩ := F.eq_of_symm_eq (mem_ball_zero_iff.1 (ball_mark_subset hw₀ hρ1 j
    (ball_subset_ball (by linarith [dist_nonneg (x := z) (y := w₀.2.2 j), mem_ball.1 hz]) hz))).le
    hζ he
  obtain rfl := Sum.inr_injective hj
  exact absurd (mem_ball.1 hz) (not_lt.2 h₁)

namespace PolarPartsTendsto

variable {l : Filter α} (h : PolarPartsTendsto l w w₀ R R₀ ρ) (hw₀ : ‖w₀‖ < 1 / 8)
  {hN : ∃ f P r, F.Normalises f P r} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
  (hΦ : ∀ᶠ a in l, IsPolarFunction (F.curve (w a) hN (hw a))
    (fun i P => R a i (markCoord F (w a) (hw a) i P)) (Φ a)) {B : ℝ}
  (hB : ∀ᶠ a in l, ∀ x : F.core, (x : C.carrier) ∈ controlSet F w₀ ρ →
    ‖Φ a (F.ofCore (w a) (hw a) x)‖ ≤ B)
include h hw₀ hΦ hB

/-- Functions bounded on the control set have bounded regular parts at the marks. -/
theorem exists_regular_bound (i : Fin n) {r : ℝ} (hr : ρ / 2 ≤ r) (hrρ : r < ρ) :
    ∃ M, ∀ᶠ a in l, ∀ ζ ∈ closedBall (w₀.2.2 i) r,
      ‖Φ a (discPoint F (w a) (hw a) i ζ) - R a i ζ‖ ≤ M := by
  have hr0 : 0 < r := (half_pos h.pos).trans_le hr
  have hsub : sphere (w₀.2.2 i) r ⊆ ball (w₀.2.2 i) ρ \ {w₀.2.2 i} := fun ζ hζ =>
    ⟨by rw [mem_ball, mem_sphere.1 hζ]; exact hrρ, fun he => by
      rw [mem_singleton_iff.1 he] at hζ
      exact hr0.ne' (by rw [← mem_sphere.1 hζ, dist_self])⟩
  obtain ⟨M, hM⟩ := h.exists_bound (isCompact_sphere _ _) hsub
  refine ⟨B + M, ?_⟩
  filter_upwards [hΦ, hB, hM, h.differentiableOn i] with a ha hb hm hd ζ hζ
  have hball := ball_mark_subset hw₀ h.le_one i
  have hdiff := differentiableOn_sub_polar ha isOpen_ball hball hd
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (w₀.2.2 i) r)
    (f := fun ζ => Φ a (discPoint F (w a) (hw a) i ζ) - R a i ζ) isBounded_ball
    (hdiff.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hrρ))).diffContOnCl
    (fun z hz => ?_) (by rwa [closure_ball _ hr0.ne'])
  rw [frontier_ball _ hr0.ne'] at hz
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.1 (hball (hsub hz).1)).le
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hm z hz))
  rw [discPoint_eq _ hz2]
  exact hb _ (symm_mem_controlSet hw₀ h.le_one (by rwa [mem_sphere.1 hz]) (hsub hz).1)

/-- **Functions bounded on the control set** form a family of holomorphic functions off the
marks. -/
theorem isHolomorphicFamily : IsHolomorphicFamily l w₀ hw (fun a => markCore F (w a) (hw a))
    (markCore F w₀ hw₀) Φ where
  tendsto := h.tendsto
  tendsto_pole i := by
    rw [tendsto_subtype_rng]
    exact ((F.coord _).continuousAt_symm (F.closedBall_subset _ (mem_closedBall_zero_iff.2
      ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num))))).tendsto.comp (h.tendsto_mark i)
  notMem_disc i s := symm_notMem_cut ((Param.norm_mark_lt hw₀ i).le.trans (by norm_num)) s
  mdifferentiableAt := hΦ.mono fun a ha P hP => ha.mdifferentiableAt P hP
  node_eq := hΦ.mono fun a ha => ha.node_eq
  bounded K hK hK₀ := by
    have hcl : IsClosed (Subtype.val '' K : Set C.carrier) :=
      (hK.image continuous_subtype_val).isClosed
    -- the part of `K` in the disc of a mark
    have hmark : ∀ i, ∃ M, ∀ᶠ a in l, ∀ ζ ∈ closedBall (w₀.2.2 i) (ρ / 2),
        (F.coord (.inr i)).symm ζ ∈ Subtype.val '' K →
          ‖Φ a (discPoint F (w a) (hw a) i ζ)‖ ≤ M := by
      intro i
      have hsub : closedBall (w₀.2.2 i) (ρ / 2) ⊆ ball (w₀.2.2 i) ρ :=
        closedBall_subset_ball (half_lt_self h.pos)
      set S := closedBall (w₀.2.2 i) (ρ / 2) ∩ (F.coord (.inr i)).symm ⁻¹' (Subtype.val '' K)
      have hS : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset
        (((F.coord (.inr i)).continuousOn_symm.mono ((hsub.trans
          (ball_mark_subset hw₀ h.le_one i)).trans (ball_subset_closedBall.trans
            (F.closedBall_subset _)))).preimage_isClosed_of_isClosed isClosed_closedBall hcl)
        inter_subset_left
      obtain ⟨M₁, h₁⟩ := h.exists_bound (i := i) hS fun ζ hζ => ⟨hsub hζ.1, fun he => by
        obtain ⟨x, hx, hxe⟩ := hζ.2
        rw [mem_singleton_iff.1 he] at hxe
        exact hK₀ i (by rwa [show markCore F w₀ hw₀ i = x from Subtype.ext hxe.symm])⟩
      obtain ⟨M₂, h₂⟩ := h.exists_regular_bound hw₀ hΦ hB i le_rfl (half_lt_self h.pos)
      refine ⟨M₂ + M₁, ?_⟩
      filter_upwards [h₁, h₂] with a ha₁ ha₂ ζ hζ hζK
      calc ‖Φ a (discPoint F (w a) (hw a) i ζ)‖ =
            ‖(Φ a (discPoint F (w a) (hw a) i ζ) - R a i ζ) + R a i ζ‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (ha₂ ζ hζ) (ha₁ ζ ⟨hζ, hζK⟩))
    choose M hM using hmark
    refine ⟨B ⊔ ∑ i, |M i|, ?_⟩
    filter_upwards [hΦ, hB, eventually_all.2 hM] with a ha hb hm x hx
    by_cases hc : (x : C.carrier) ∈ controlSet F w₀ ρ
    · exact (hb x hc).trans le_sup_left
    simp only [controlSet, mem_ofPred_eq, not_and_or, not_forall, not_not] at hc
    obtain ⟨s, z, hz, he⟩ | ⟨i, ζ, hζ, he⟩ := hc
    · have hz3 : ‖z‖ < 3 / 2 := mem_ball_zero_iff.1 hz
      have hz2 : ‖z‖ < 2 := hz3.trans (by norm_num)
      have hz1 : 1 < ‖z‖ := (F.symm_mem_core_iff hz2.le).1 (he ▸ x.2) rfl
      obtain ⟨hroom, hrad⟩ := collarRoot_mem (hw a) s hz1
      rw [← modelPoint_collarRoot (hw := hw a) s hz1 hz2 he.symm]
      refine (norm_le_of_collars (M := B) ha.mdifferentiableAt_modelPoint le_rfl
        (fun s' v y h₁ h₂ hy => hb y ?_) ⟨hroom, hrad.trans_lt hz2⟩ (hrad.trans_le hz3.le)).trans
          le_sup_left
      have hv2 : ‖v‖ ≤ 2 := h₂.trans (by norm_num)
      rw [hy]
      refine ⟨fun s'' hs => ?_, fun j hj => ?_⟩
      · obtain ⟨v', hv', he'⟩ := hs
        rw [mem_ball_zero_iff] at hv'
        obtain ⟨-, rfl⟩ := F.eq_of_symm_eq (hv'.le.trans (by norm_num)) hv2 he'
        exact absurd hv' (not_lt.2 h₁)
      · obtain ⟨v', hv', he'⟩ := hj
        exact absurd (F.eq_of_symm_eq (mem_ball_zero_iff.1 (ball_mark_subset hw₀ h.le_one j
          (ball_subset_ball (half_le_self h.pos.le) hv'))).le hv2 he').1 (by simp)
    · have hζ2 : ‖ζ‖ ≤ 2 := (mem_ball_zero_iff.1 (ball_mark_subset hw₀ h.le_one i
        (ball_subset_ball (half_le_self h.pos.le) hζ))).le
      have h1 := hm i ζ (ball_subset_closedBall hζ) ⟨x, hx, he.symm⟩
      rw [discPoint_eq _ hζ2, show (⟨_, symm_mem_core hζ2⟩ : F.core) = x from Subtype.ext he] at h1
      exact h1.trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |M i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans le_sup_right))

end PolarPartsTendsto

section Limit

/-- The limit of the regular parts at a mark, in the coordinate of its disc. -/
def regularLim (u : Ultrafilter α) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ) (R : α → Fin n → ℂ → ℂ)
    (i : Fin n) (ζ : ℂ) : ℂ :=
  limUnder (u : Filter α) fun a => Φ a (discPoint F (w a) (hw a) i ζ) - R a i ζ

open scoped Classical in
/-- The limit of functions with polar parts; at a mark it has the value that belongs to its polar
part. -/
def polarLim (u : Ultrafilter α) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ) (R : α → Fin n → ℂ → ℂ)
    (R₀ : Fin n → ℂ → ℂ) (w₀ : Param F.crit C.nodes n) (hw₀ : ‖w₀‖ < 1 / 8)
    (P : F.Carrier w₀ hw₀) : ℂ :=
  if h : ∃ i, F.markPoint w₀ hw₀ i = P then
    regularLim u Φ R h.choose (w₀.2.2 h.choose) + R₀ h.choose (w₀.2.2 h.choose)
  else limitFun u Φ w₀ hw₀ (markCore F w₀ hw₀) P

/-- Off the marks the limit is that of holomorphic functions. -/
theorem polarLim_of_ne {u : Ultrafilter α} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
    {hw₀ : ‖w₀‖ < 1 / 8} {P : F.Carrier w₀ hw₀} (hP : ∀ i, F.markPoint w₀ hw₀ i ≠ P) :
    polarLim u Φ R R₀ w₀ hw₀ P = limitFun u Φ w₀ hw₀ (markCore F w₀ hw₀) P :=
  dif_neg fun ⟨i, hi⟩ => hP i hi

/-- At a mark. -/
theorem polarLim_mark {u : Ultrafilter α} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
    {hw₀ : ‖w₀‖ < 1 / 8} (i : Fin n) : polarLim u Φ R R₀ w₀ hw₀ (F.markPoint w₀ hw₀ i) =
      regularLim u Φ R i (w₀.2.2 i) + R₀ i (w₀.2.2 i) := by
  have h : ∃ j, F.markPoint w₀ hw₀ j = F.markPoint w₀ hw₀ i := ⟨i, rfl⟩
  have h1 : h.choose = i := markPoint_injective hw₀ h.choose_spec
  rw [polarLim, dif_pos h, h1]

namespace PolarPartsTendsto

variable {u : Ultrafilter α} (h : PolarPartsTendsto (u : Filter α) w w₀ R R₀ ρ) (hw₀ : ‖w₀‖ < 1 / 8)
  {hN : ∃ f P r, F.Normalises f P r} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
  (hΦ : ∀ᶠ a in (u : Filter α), IsPolarFunction (F.curve (w a) hN (hw a))
    (fun i P => R a i (markCoord F (w a) (hw a) i P)) (Φ a)) {B : ℝ}
  (hB : ∀ᶠ a in (u : Filter α), ∀ x : F.core, (x : C.carrier) ∈ controlSet F w₀ ρ →
    ‖Φ a (F.ofCore (w a) (hw a) x)‖ ≤ B)
include h hw₀ hΦ hB

/-- The regular parts at a mark converge to a holomorphic function. -/
theorem tendstoUniformlyOn_regularLim (i : Fin n) :
    DifferentiableOn ℂ (regularLim u Φ R i) (ball (w₀.2.2 i) ρ) ∧
      ∀ K ⊆ ball (w₀.2.2 i) ρ, IsCompact K → TendstoUniformlyOn
        (fun a ζ => Φ a (discPoint F (w a) (hw a) i ζ) - R a i ζ) (regularLim u Φ R i)
          (u : Filter α) K := by
  refine differentiableOn_limUnder_of_bounded u isOpen_ball fun c hc => ?_
  obtain ⟨r, hr, hrρ⟩ := exists_between (max_lt (mem_ball.1 hc) (half_lt_self h.pos))
  obtain ⟨M, hM⟩ := h.exists_regular_bound hw₀ hΦ hB i ((le_max_right _ _).trans hr.le) hrρ
  have hsub : ball c (r - dist c (w₀.2.2 i)) ⊆ ball (w₀.2.2 i) r := ball_subset (by simp)
  refine ⟨r - dist c (w₀.2.2 i), sub_pos.2 ((le_max_left _ _).trans_lt hr), M, ?_⟩
  filter_upwards [hM, hΦ, h.differentiableOn i] with a ha hp hd
  exact ⟨(differentiableOn_sub_polar hp isOpen_ball (ball_mark_subset hw₀ h.le_one i) hd).mono
    (hsub.trans (ball_subset_ball hrρ.le)), fun z hz => ha z (ball_subset_closedBall (hsub hz))⟩

/-- In the disc of a mark the limit is the sum of the regular and the polar part. -/
theorem polarLim_discPoint {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ ball (w₀.2.2 i) ρ) :
    polarLim u Φ R R₀ w₀ hw₀ (discPoint F w₀ hw₀ i ζ) = regularLim u Φ R i ζ + R₀ i ζ := by
  have hζ2 : ‖ζ‖ ≤ 2 := (mem_ball_zero_iff.1 (ball_mark_subset hw₀ h.le_one i hζ)).le
  by_cases he : ζ = w₀.2.2 i
  · rw [he, discPoint_mark, polarLim_mark]
  have hne : ∀ j, F.markPoint w₀ hw₀ j ≠ discPoint F w₀ hw₀ i ζ := fun j hj => by
    rw [← discPoint_mark hw₀] at hj
    obtain ⟨rfl, h'⟩ := discPoint_injective hw₀ ((Param.norm_mark_lt hw₀ j).le.trans (by norm_num))
      hζ2 hj
    exact he h'.symm
  rw [polarLim_of_ne hne]
  have h1 := ((h.tendstoUniformlyOn_regularLim hw₀ hΦ hB i).2 {ζ} (singleton_subset_iff.2 hζ)
    isCompact_singleton).tendsto_at (mem_singleton ζ)
  have h2 := (h.tendstoUniformlyOn i {ζ} (singleton_subset_iff.2 ⟨hζ, he⟩)
    isCompact_singleton).tendsto_at (mem_singleton ζ)
  have h3 := ((h.isHolomorphicFamily hw₀ hΦ hB).tendstoUniformlyOn_limitFun (hw₀ := hw₀)
    (isCompact_singleton (x := (⟨_, symm_mem_core hζ2⟩ : F.core))) fun j hj => hne j (by
      rw [discPoint_eq hw₀ hζ2, ← mem_singleton_iff.1 hj]
      rfl)).tendsto_at (mem_singleton _)
  rw [← discPoint_eq hw₀ hζ2] at h3
  refine tendsto_nhds_unique h3 ((h1.add h2).congr fun a => ?_)
  rw [sub_add_cancel, discPoint_eq _ hζ2]

/-- **The limit has the limiting polar parts.** -/
theorem isPolarFunction_polarLim : IsPolarFunction (F.curve w₀ hN hw₀)
    (fun i P => R₀ i (markCoord F w₀ hw₀ i P)) (polarLim u Φ R R₀ w₀ hw₀) where
  mdifferentiableAt P hP := by
    have := F.riemannSurface_carrier w₀ hw₀
    refine ((h.isHolomorphicFamily hw₀ hΦ hB).mdifferentiableAt_limitFun
      (hw₀ := hw₀) (P := P) hP).congr_of_eventuallyEq ?_
    filter_upwards [(finite_range (F.markPoint w₀ hw₀)).isClosed.isOpen_compl.mem_nhds
      (show P ∈ (range (F.markPoint w₀ hw₀))ᶜ from fun ⟨i, hi⟩ => hP i hi)] with Q hQ
    exact polarLim_of_ne fun i hi => hQ ⟨i, hi⟩
  node_eq k :=
    have hs : ∀ s, polarLim u Φ R R₀ w₀ hw₀ (F.specialPoint w₀ hw₀ s) =
        limitFun u Φ w₀ hw₀ (markCore F w₀ hw₀) (F.specialPoint w₀ hw₀ s) := fun s =>
      polarLim_of_ne fun _ => F.specialPoint_ne_ofCore w₀ hw₀ _ _
    (hs _).trans (((h.isHolomorphicFamily hw₀ hΦ hB).limitFun_node k).trans (hs _).symm)
  sub i := by
    change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun P : F.Carrier w₀ hw₀ => polarLim u Φ R R₀ w₀ hw₀ P -
      R₀ i (markCoord F w₀ hw₀ i P)) (F.markPoint w₀ hw₀ i)
    have hζ : ‖w₀.2.2 i‖ < 2 := (Param.norm_mark_lt hw₀ i).trans (by norm_num)
    rw [← discPoint_mark hw₀]
    have hd : DifferentiableAt ℂ (regularLim u Φ R i)
        (markCoord F w₀ hw₀ i (discPoint F w₀ hw₀ i (w₀.2.2 i))) := by
      rw [markCoord_discPoint hw₀ hζ.le]
      exact (h.tendstoUniformlyOn_regularLim hw₀ hΦ hB i).1.differentiableAt
        (ball_mem_nhds _ h.pos)
    refine ((mdifferentiableAt_iff_differentiableAt.2 hd).comp _
      (mdifferentiableAt_markCoord hw₀ hζ.le)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_discPoint hw₀ hζ (ball_mem_nhds _ h.pos)] with P hP
    obtain ⟨v, hv, rfl⟩ := hP
    simp only [comp_apply]
    rw [h.polarLim_discPoint hw₀ hΦ hB hv, markCoord_discPoint hw₀
      (mem_ball_zero_iff.1 (ball_mark_subset hw₀ h.le_one i hv)).le, add_sub_cancel_right]

/-- On compact subsets of the core without the marks the functions converge uniformly. -/
theorem tendstoUniformlyOn_polarLim {K : Set F.core} (hK : IsCompact K)
    (hK₀ : ∀ i, markCore F w₀ hw₀ i ∉ K) :
    TendstoUniformlyOn (fun a x => Φ a (F.ofCore (w a) (hw a) x))
      (fun x => polarLim u Φ R R₀ w₀ hw₀ (F.ofCore w₀ hw₀ x)) (u : Filter α) K :=
  ((h.isHolomorphicFamily hw₀ hΦ hB).tendstoUniformlyOn_limitFun hK hK₀).congr_right fun _ hx =>
    (polarLim_of_ne fun i hi => hK₀ i ((show markCore F w₀ hw₀ i = _ from
      (F.model w₀ hw₀).inl_injective hi) ▸ hx)).symm

end PolarPartsTendsto

end Limit

end GromovWitten
