/-
The figure of a ribbon graph that shows a family of bands, and the route of a core that is cut at a
handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.PictureRoute
import Canon.Lemmas.FurtherNotions.KirbyRoute.Shape

/-!
# The route of a core that is cut at a handle

A ribbon graph with the figure of a picture shows the family of bands.  A core that runs over a
handle may be cut at this handle.  Its ribbons then run through the feet of the other handles.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.shows_of_figure`: a ribbon graph whose figure is a
  part of a picture shows the family of bands.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.Shows.exists_route_of_crossing`: the route of a core
  that is cut at a handle.
-/

open Set Function RibbonGraphB FurtherNotions.KirbyRoute
open CategoryTheory (Category MonoidalCategory RightRigidCategory Arrow)

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {C E : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] [Category E]
  {A B : Boundary C} {s t n N : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ}
  {c : AttachingMap → ℝ} {g : Fin n → ℝ × ℝ → V.region.Front} {X : Set (ℝ × ℝ × ℝ)}
  {D : Diagram A B} {Y : E} {u : AttachingMap → Bool → Arrow E}

/-- A ribbon graph whose figure is a part of a picture, up to the colours. -/
theorem shows_of_figure (h1 : ∀ z ∈ D.figure.1, ∃ ν, (z.1, z.2.1, ν, Y) ∈ (V.picture ρ g Y u).1)
    (h2 : ∀ z ∈ (V.picture ρ g Y u).1, z.1 ∉ X → ∃ z' ∈ D.figure.1, z'.1 = z.1)
    (h3 : ∀ z ∈ (V.picture ρ g Y u).2, ∃ a, (z.1, a) ∈ D.figure.2)
    (h4 : ∀ φ ∈ V.region.feet, ∀ e, ∀ q ∈ unitSquare, V.footSquare ρ φ e q ∉ X) :
    V.Shows ρ g X D where
  exists_isPicturePoint r σ hσ := by
    obtain ⟨ν', p, τ, ν, hp, a, ha, b, -, k, h⟩ := h1 _ ⟨r, σ, hσ, 1, one_pos, 1, one_pos, 0, rfl⟩
    refine ⟨p, τ, ν, hp, (Prod.ext_iff.1 h).1.symm, a, ha, ?_⟩
    simpa using (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  exists_strand_eq p τ ν hp hpX := by
    obtain ⟨_, ⟨r, σ, hσ, a, -, b, -, k, rfl⟩, h⟩ :=
      h2 _ ⟨p, τ, ν, hp, 1, one_pos, 1, one_pos, 0, rfl⟩ hpX
    exact ⟨r, σ, hσ, h.symm⟩
  exists_plaque_eq φ hφ e := by
    obtain ⟨a, w, hw⟩ := h3 _ ⟨φ, hφ, e, rfl⟩
    exact ⟨w, fun q hq => congrFun (congrArg Prod.fst hw) ⟨q, hq⟩⟩
  footSquare_notMem := h4

/-- Ribbon graphs with the same ribbons and squares show the same bands, whatever their colours. -/
theorem Shows.of_figure {C' : Type*} [Category C'] [MonoidalCategory C'] [RightRigidCategory C']
    {A' B' : Boundary C'} {D' : Diagram A' B'} (hD : V.Shows ρ g X D)
    (hs : shape D.figure = shape D'.figure) : V.Shows ρ g X D' where
  exists_isPicturePoint r σ hσ := by
    obtain ⟨_, ⟨r', σ', hσ', a, ha, b, -, k, rfl⟩, h⟩ :=
      (congrArg Prod.fst hs).ge ⟨_, ⟨r, σ, hσ, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    simp only [Prod.mk.injEq, one_mul] at h
    obtain ⟨p, τ, ν, hp, h3, a', ha', h4⟩ := hD.exists_isPicturePoint r' σ' hσ'
    exact ⟨p, τ, ν, hp, h3.trans h.1, a * a', mul_pos ha ha', by
      rw [← h.2.1, mul_smul, h4, smul_smul]⟩
  exists_strand_eq p τ ν hp hpX := by
    obtain ⟨r, σ, hσ, h⟩ := hD.exists_strand_eq p τ ν hp hpX
    obtain ⟨_, ⟨r', σ', hσ', a, -, b, -, k, rfl⟩, h'⟩ :=
      (congrArg Prod.fst hs).le ⟨_, ⟨r, σ, hσ, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    exact ⟨r', σ', hσ', h.trans (congrArg Prod.fst h').symm⟩
  exists_plaque_eq φ hφ e := by
    obtain ⟨v, hv⟩ := hD.exists_plaque_eq φ hφ e
    obtain ⟨_, ⟨v', rfl⟩, h⟩ := (congrArg Prod.snd hs).le ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v', fun q hq => (congrFun h ⟨q, hq⟩).trans (hv hq)⟩
  footSquare_notMem := hD.footSquare_notMem

/-- The picture of a family of bands shows it. -/
theorem shows_of_figure_eq {Y : C} {u : AttachingMap → Bool → Arrow C}
    (h : D.figure = V.picture ρ g Y u) : V.Shows ρ g ∅ D := by
  refine shows_of_figure (Y := Y) (u := u) (fun z hz => ?_) (fun z hz _ => ⟨z, h ▸ hz, rfl⟩)
    (fun z hz => ⟨z.2, h ▸ hz⟩) fun _ _ _ _ _ => notMem_empty _
  rw [h] at hz
  obtain ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩ := hz
  exact ⟨_, p, τ, ν, hp, a, ha, b, hb, k, rfl⟩

/-- **The route of a core that is cut at a handle.**  A core that runs over the handle `φ` is a
curve through the feet of the other handles. -/
theorem Shows.exists_route_of_crossing (hD : V.Shows (cutRadius c) g X D)
    (hg : V.IsStraight (cutRadius c) g) (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space} (hv : ‖v‖ = cutRadius c φ e)
    {i : Fin n} {x₀ : ℝ} (h : φ e v ∈ V.region.trace {g i (x₀, 0)})
    {ι : Fin N → AttachingMap} (hι : Injective ι) (hf : ∀ j, ι j ∈ V.region.feet)
    (hιφ : ∀ j, ι j ≠ φ) :
    ∃ R : Route D.graph N, R.arcs = {r | D.strand r '' Icc 0 1 ⊆ V.coreSet g i} ∧ ∀ j e,
      EqOn (D.plaque (R.foot (j, e))) (V.footSquare (cutRadius c) (ι j) e) unitSquare := by
  have hρ := hg.isCut
  have key : ∀ p ∈ V.region.trace {g i (x₀, 0)}, ∃ d w, ‖w‖ = cutRadius c φ d ∧ φ d w = p := by
    intro p hp
    have hr := hρ.mem φ hφ e
    rw [← hv] at hr
    rcases Region.rel_of_mem_trace h hp with h1 | ⟨ψ, hψ, d, w, hw, h1, rfl⟩
    · exact ⟨e, v, hv, h1⟩
    · obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective _ hφ _ hψ e d v
        (mem_closedBall_of_mem_shell hr) w (mem_closedBall_of_mem_shell hw) h1
      exact ⟨!e, invert v, by rw [norm_invert, hv, cutRadius_not], rfl⟩
  refine hD.exists_route hg hup hι hf (i := i) (x₀ := x₀) ?_ ?_
  · rintro r σ hσ ⟨p, hp, h1⟩
    obtain ⟨d, w, hw, rfl⟩ := key p hp
    obtain ⟨top, x, hx, rfl⟩ := hg.exists_couponSquare_eq hφ hw hp
    obtain ⟨a, ha⟩ := hD.exists_plaque_eq φ hφ d
    have hq := Diagram.mem_unitSquare_level hx top
    obtain ⟨e', top', h2, h3, -⟩ := D.strand_plaque r a σ _ hσ hq (h1.symm.trans (ha hq).symm)
    exact ⟨e', a, top', h3, h2⟩
  · rintro j d top x hx ⟨p, hp, h1⟩
    obtain ⟨d', w, hw, rfl⟩ := key p hp
    have hr := hρ.mem _ (hf j) d
    have hr' := hρ.mem φ hφ d'
    refine hιφ j (V.region.isFeet.injective _ (hf j) _ hφ d d' _ (mem_closedBall_zero_iff.2 ?_) w
      (mem_closedBall_zero_iff.2 ?_) (V.injective_toCube h1.symm)).1
    · exact (norm_couponSquare_le (by linarith [hr.1]) d
        (Diagram.mem_unitSquare_level hx top)).trans hr.2.le
    · exact hw.le.trans hr'.2.le

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
