/-
Maps of space that take one ribbon diagram onto another.
-/
import Canon.Bridge.Proofs.CGP.Graph.Figure
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Published2.GraphsIn.Map

/-!
# Moved ribbon diagrams and images of ribbon graphs

A map `θ` of space takes the diagram `D'` onto the diagram `D` in the sense of
`RibbonGraphB.Diagram.IsMoved` when it takes ribbons to ribbons and coupons to coupons, colours
apart.  A diagram without ends is a ribbon graph of space, `RibbonGraphB.spaceGraph`, and for such
diagrams this means that the image of the ribbon graph of `D'` under `θ` is that of `D`, once the
colours agree.

## Main results

* `Published2.Links.GraphsIn.image_eq_iff`: the image of the figure.
* `Published2.Links.GraphsIn.map_spaceGraph_eq_iff`: the image of the ribbon graph.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe v u

namespace Published2.Links.GraphsIn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Figure

variable {A B A' B' : Boundary C} {D' : Diagram A' B'} {D : Diagram A B}
  {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)}
  {e : Fin D'.graph.coupons ≃ Fin D.graph.coupons}

variable (D' D θ e) in
/-- Under the map `θ` of space, ribbons and coupons of the diagrams that correspond have the same
colours. -/
def KeepsColours : Prop :=
  (∀ r' s' r s, D'.IsParam r' s' → D.IsParam r s → D.strand r s = θ (D'.strand r' s') →
      D.colouring.ribbon r = D'.colouring.ribbon r') ∧
    ∀ c, Arrow.mk (D.colouring.coupon (e c)) = Arrow.mk (D'.colouring.coupon c)

/-- The ribbons of a figure in terms of the velocities in their directions. -/
private theorem mem_figure_iff {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ D.figure.1 ↔ ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (D.strand r s, a • D.dirVel r s, b • D.framing r s + c • D.dirVel r s,
        D.colouring.ribbon r) := by
  refine exists_congr fun r => exists_congr fun s => and_congr_right fun _ => exists_congr fun a =>
    and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ => ?_
  have ho : outward (D.graph.dir r) * outward (D.graph.dir r) = 1 := by
    cases D.graph.dir r <;> simp [outward]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c * outward (D.graph.dir r), ?_⟩
    rw [Diagram.dirVel, smul_smul, smul_smul, mul_assoc c, ho, mul_one]
  · rintro ⟨c, rfl⟩
    exact ⟨c * outward (D.graph.dir r), by rw [Diagram.dirVel, smul_smul, smul_smul]⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The images of two coloured points of ribbons, under `θ` and under the identity, are equal when
their points, their vectors and their colours correspond. -/
private theorem image_ribbon_eq {p' p d' d f' f : ℝ × ℝ × ℝ} {X' X : C} (hp : p = θ p')
    (hd : fderiv ℝ θ p' d' = d) (hf : fderiv ℝ θ p' f' = f) (hX : X = X') :
    (⟨id p, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) id p d,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) id p f, X⟩ :
        Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) =
      ⟨θ p', mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) θ p' d',
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) θ p' f', X'⟩ := by
  subst hp hd hf hX
  rw [mfderiv_id, mfderiv_eq_fderiv]
  rfl

/-- The figure of a diagram is the image of that of a diagram which is moved onto it. -/
theorem image_eq_of_isMoved (h : D'.IsMoved D θ V e) (hc : KeepsColours D' D θ e) :
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) θ D'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id D.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨r', s', hs', a, ha, b, hb, c, rfl⟩ := mem_figure_iff.1 hz
    obtain ⟨r, s, hs, h1, ⟨α, hα, h2⟩, β, hβ, γ, h3⟩ := h.strand r' s' hs'
    refine ⟨_, mem_figure_iff.2 ⟨r, s, hs, a * α, mul_pos ha hα, b * β, mul_pos hb hβ,
      b * γ + c * α, rfl⟩, image_ribbon_eq h1 ?_ ?_ (hc.1 r' s' r s (.inr hs') (.inr hs) h1)⟩
    · rw [map_smul, h2, smul_smul]
    · rw [map_add, map_smul, map_smul, h2, h3]
      module
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := mem_figure_iff.1 hz
    obtain ⟨r', s', hs', h0⟩ := h.strand_surj r s hs
    obtain ⟨r₁, s₁, hs₁, h1, ⟨α, hα, h2⟩, β, hβ, γ, h3⟩ := h.strand r' s' hs'
    obtain ⟨rfl, hper⟩ := D.eq_apply_of_strand_eq (.inr hs₁) (.inr hs) (h1.trans h0)
    rw [hper _ fun hr => D.periodic_dirVel hr] at h2 h3
    rw [hper _ fun hr => (D.annular_periodic _ hr).2] at h3
    refine ⟨_, mem_figure_iff.2 ⟨r', s', hs', a / α, div_pos ha hα, b / β, div_pos hb hβ,
      (c - b / β * γ) / α, rfl⟩,
      (image_ribbon_eq h0.symm ?_ ?_ (hc.1 r' s' _ s (.inr hs') (.inr hs) h0.symm)).symm⟩
    · rw [map_smul, h2, smul_smul, div_mul_cancel₀ _ hα.ne']
    · rw [map_add, map_smul, map_smul, h2, h3, smul_smul, div_mul_cancel₀ _ hα.ne', smul_add,
        smul_smul, smul_smul, div_mul_cancel₀ _ hβ.ne']
      module
  · rintro ⟨_, ⟨c', rfl⟩, h1, h2⟩
    exact ⟨_, ⟨e c', rfl⟩, h1.trans (hc.2 c').symm, (h.coupon c').trans h2⟩
  · rintro ⟨_, ⟨c, rfl⟩, h1, h2⟩
    obtain ⟨c', rfl⟩ := e.surjective c
    exact ⟨_, ⟨c', rfl⟩, h1.trans (hc.2 c'), (h.coupon c').symm.trans h2⟩

/-- Only the values of the map matter. -/
theorem isMoved_congr {θ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : D'.IsMoved D θ V e) (hθ : EqOn θ θ' V) :
    D'.IsMoved D θ' V e := by
  have hd : ∀ p ∈ V, fderiv ℝ θ' p = fderiv ℝ θ p := fun p hp =>
    (Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds hp) hθ).fderiv_eq.symm
  have hm : ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, D'.strand r' s' ∈ V := fun r' s' hs' =>
    h.support_subset (D'.strand_mem_support_or r' (.inr hs'))
  refine ⟨h.isOpen, h.support_subset, h.contDiffOn.congr fun p hp => (hθ hp).symm,
    h.injOn.congr hθ, fun p hp => ?_, fun r' s' hs' => ?_, fun r s hs => ?_, fun c' => ?_⟩
  · rw [hd p hp]
    exact h.det_pos p hp
  · rw [hd _ (hm r' s' hs'), ← hθ (hm r' s' hs')]
    exact h.strand r' s' hs'
  · obtain ⟨r', s', hs', h1⟩ := h.strand_surj r s hs
    exact ⟨r', s', hs', (hθ (hm r' s' hs')).symm.trans h1⟩
  · obtain ⟨ρ, hρ, h1⟩ := h.coupon c'
    exact ⟨ρ, fun q => (hθ (h.plaque_mem c' q.2)).symm.trans (hρ q), h1⟩

open Published2.GraphsIn (EmbedsNear map)

/-- **Moved diagrams have images as figures.** A map of space that embeds the surroundings of one
diagram, keeping the orientation, takes it onto another diagram and keeps the colours exactly when
the figure of the second is the image of that of the first. -/
theorem image_eq_iff
    (h : EmbedsNear spaceManifoldOrientation spaceManifoldOrientation θ D'.support) :
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) θ D'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id D.figure ↔
      ∃ V e, D'.IsMoved D θ V e ∧ KeepsColours D' D θ e := by
  refine ⟨fun hfig => ?_, fun ⟨V, e, hV, hc⟩ => image_eq_of_isMoved hV hc⟩
  obtain ⟨U, hU, hD, hsm, hinj, ho⟩ := h
  obtain ⟨θ', V, e, hV, -, hθ, hc⟩ := Diagram.exists_isMoved_of_image_eq (ψ := id) (U := univ)
    ⟨isOpen_univ, contMDiff_id.contMDiffOn, injOn_id _, fun p _ => by
      rw [mfderiv_id]; exact Function.injective_id⟩ (subset_univ _)
    (fun p _ => Manifold.Orientation.Preserves.id _ p)
    ⟨hU, hsm, hinj, fun p hp => by
      obtain ⟨L, hL, -⟩ := ho p hp
      exact (funext hL : ⇑L = _) ▸ L.injective⟩ hD ho hfig
  exact ⟨V, e, isMoved_congr hV hθ, fun r' s' r s hr' hr hrs => hc.1 r' s' r s hr' hr (hrs.trans
    (hθ (hV.support_subset (D'.strand_mem_support_or r' hr'))).symm), hc.2⟩

end Figure

open Published2.GraphsIn (EmbedsNear map)

variable {D' D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **Moved diagrams are images.** The image under `θ` of the ribbon graph of a diagram without ends
is the ribbon graph of another such diagram exactly when `θ` takes the one diagram onto the other
and keeps the colours. -/
theorem map_spaceGraph_eq_iff
    (h : EmbedsNear spaceManifoldOrientation spaceManifoldOrientation θ (spaceGraph D').support) :
    map (spaceGraph D') θ h = spaceGraph D ↔
      ∃ V e, D'.IsMoved D θ V e ∧ KeepsColours D' D θ e := by
  have hs : (spaceGraph D').support = D'.support :=
    (InManifold.Drawing.support_graph _).trans (image_id _)
  have hfig : (map (spaceGraph D') θ h).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) θ D'.figure := by
    obtain ⟨U, hU, hD, hsm, -, -⟩ := id h
    rw [hs] at hD
    refine (Figure.image_comp id θ D'.figure (fun _ _ => mdifferentiableAt_id) fun z hz => ?_).symm
    refine (hsm.contMDiffAt (hU.mem_nhds (hD ?_))).mdifferentiableAt (by simp)
    rw [Diagram.support_eq_figure]
    exact .inl ⟨z, hz, rfl⟩
  rw [← image_eq_iff (hs ▸ h)]
  exact ⟨fun he => hfig.symm.trans (congrArg InManifold.figure he),
    fun he => InManifold.ext_figure (hfig.trans he)⟩

end Published2.Links.GraphsIn
