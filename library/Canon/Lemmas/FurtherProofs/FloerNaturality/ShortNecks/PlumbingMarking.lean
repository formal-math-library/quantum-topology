/-
The connected sum with a torus as a copy of the sewn surface of a shrunk coordinate.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.JoinedPath
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckScale
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairMap
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation

/-!
# The marking of a connected sum with a torus

A connected sum of a surface with a torus, glued by `z w = ε`, is diffeomorphic to the surface sewn
to the torus of two angles at a shrunk coordinate `4 z / l`.  There the coordinates are glued by
`z w = l / 48`, and a diffeomorphism `s` of the old surface that stretches a small disc by the
factor `48 ε / l` takes this rule to the other one.

## Main definitions

* `FurtherProofs.FloerNaturality.IsOrientedPiece`: partial diffeomorphisms that preserve
  orientation.

## Main results

* `FurtherProofs.FloerNaturality.exists_diffeomorph_of_pieces`: two of them that cover both
  surfaces are restrictions of a diffeomorphism.
* `FurtherProofs.FloerNaturality.exists_plumbingMarking`: the marking.
-/

open Set Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.FloerNaturality

section Pieces

variable {P Q R : Type*} [TopologicalSpace P] [ChartedSpace ℂ P] [TopologicalSpace Q]
  [ChartedSpace ℂ Q] [TopologicalSpace R] [ChartedSpace ℂ R]

/-- The partial homeomorphism `e` is smooth both ways and preserves orientation. -/
def IsOrientedPiece (e : OpenPartialHomeomorph P Q) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target ∧
    IsOrientationPreservingOn e e.source

/-- Composites. -/
theorem IsOrientedPiece.trans {e : OpenPartialHomeomorph P Q} {f : OpenPartialHomeomorph Q R}
    (he : IsOrientedPiece e) (hf : IsOrientedPiece f) : IsOrientedPiece (e ≫ₕ f) := by
  refine ⟨hf.1.comp (he.1.mono fun x hx => hx.1) fun x hx => hx.2,
    he.2.1.comp (hf.2.1.mono fun x hx => hx.1) fun x hx => hx.2, fun x hx => ?_⟩
  have h1 := (he.1.contMDiffAt (e.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have h2 := (hf.1.contMDiffAt (f.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp)
  refine (mul_pos (hf.2.2 _ hx.2) (he.2.2 _ hx.1)).trans_eq ?_
  refine (LinearMap.det_comp _ _).symm.trans ?_
  exact congrArg ContinuousLinearMap.det (mfderiv_comp x h2 h1).symm

/-- Holomorphic pieces, both ways. -/
theorem isOrientedPiece_of_contMDiffOn {e : OpenPartialHomeomorph P Q}
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) :
    IsOrientedPiece e ∧ IsOrientedPiece e.symm :=
  ⟨⟨contMDiffOn_real he.1, contMDiffOn_real he.2, fun _ hx => det_mfderiv_pos e he.1 he.2 hx⟩,
    contMDiffOn_real he.2, contMDiffOn_real he.1,
    fun _ hx => det_mfderiv_pos e.symm he.2 he.1 hx⟩

/-- Diffeomorphisms that preserve orientation. -/
theorem isOrientedPiece_diffeomorph {φ : P ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q}
    (hφ : IsOrientationPreservingOn φ univ) :
    IsOrientedPiece φ.toHomeomorph.toOpenPartialHomeomorph :=
  ⟨φ.contMDiff.contMDiffOn, φ.symm.contMDiff.contMDiffOn, hφ⟩

/-- **Two pieces that cover both surfaces** are restrictions of a diffeomorphism. -/
theorem exists_diffeomorph_of_pieces {e f : OpenPartialHomeomorph P Q} (he : IsOrientedPiece e)
    (hf : IsOrientedPiece f) (heq : EqOn e f (e.source ∩ f.source))
    (hinj : ∀ x ∈ e.source, ∀ y ∈ f.source, e x = f y → x = y)
    (hs : e.source ∪ f.source = univ) (ht : e.target ∪ f.target = univ) :
    ∃ h : P ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q, IsOrientationPreservingOn h univ ∧
      EqOn h e e.source ∧ EqOn h f f.source := by
  obtain ⟨F, hFs, hFt, h₁, h₂, h₁', h₂'⟩ := Stab.exists_glue e f heq hinj
  rw [hs] at hFs
  rw [ht] at hFt
  have hev : ∀ x, (x ∈ e.source ∧ F =ᶠ[𝓝 x] e) ∨ (x ∈ f.source ∧ F =ᶠ[𝓝 x] f) := fun x =>
    (hs ▸ mem_univ x : x ∈ e.source ∪ f.source).imp
      (fun h => ⟨h, h₁.eventuallyEq_of_mem (e.open_source.mem_nhds h)⟩)
      fun h => ⟨h, h₂.eventuallyEq_of_mem (f.open_source.mem_nhds h)⟩
  refine ⟨⟨(F.toHomeomorphOfSourceEqUnivTargetEqUniv hFs hFt).toEquiv, fun x => ?_, fun y => ?_⟩,
    fun x _ => ?_, h₁, h₂⟩
  · rcases hev x with ⟨hx, h⟩ | ⟨hx, h⟩
    · exact (he.1.contMDiffAt (e.open_source.mem_nhds hx)).congr_of_eventuallyEq h
    · exact (hf.1.contMDiffAt (f.open_source.mem_nhds hx)).congr_of_eventuallyEq h
  · rcases (ht ▸ mem_univ y : y ∈ e.target ∪ f.target) with hy | hy
    · exact (he.2.1.contMDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq
        (h₁'.eventuallyEq_of_mem (e.open_target.mem_nhds hy))
    · exact (hf.2.1.contMDiffAt (f.open_target.mem_nhds hy)).congr_of_eventuallyEq
        (h₂'.eventuallyEq_of_mem (f.open_target.mem_nhds hy))
  · rcases hev x with ⟨hx, h⟩ | ⟨hx, h⟩
    · exact (he.2.2 x hx).trans_eq (congrArg ContinuousLinearMap.det h.mfderiv_eq.symm)
    · exact (hf.2.2 x hx).trans_eq (congrArg ContinuousLinearMap.det h.mfderiv_eq.symm)

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T]

/-- **A surface covered by two parts** is determined by the parts and the points which are
identified. -/
theorem exists_diffeomorph_of_parts {f₁ : OpenPartialHomeomorph S P}
    {f₂ : OpenPartialHomeomorph T P} {g₁ : OpenPartialHomeomorph S Q}
    {g₂ : OpenPartialHomeomorph T Q} (hf₁ : IsOrientedPiece f₁.symm) (hf₂ : IsOrientedPiece f₂.symm)
    (hg₁ : IsOrientedPiece g₁) (hg₂ : IsOrientedPiece g₂) (hs₁ : f₁.source ⊆ g₁.source)
    (hs₂ : f₂.source ⊆ g₂.source) (hf : f₁.target ∪ f₂.target = univ)
    (hg : g₁ '' f₁.source ∪ g₂ '' f₂.source = univ)
    (hiff : ∀ x ∈ f₁.source, ∀ y ∈ f₂.source, f₁ x = f₂ y ↔ g₁ x = g₂ y) :
    ∃ h : P ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q, IsOrientationPreservingOn h univ ∧
      (∀ x ∈ f₁.source, h (f₁ x) = g₁ x) ∧ ∀ y ∈ f₂.source, h (f₂ y) = g₂ y := by
  have h₁ : (f₁.symm ≫ₕ g₁).source = f₁.target :=
    Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h, hs₁ (f₁.map_target h)⟩
  have h₂ : (f₂.symm ≫ₕ g₂).source = f₂.target :=
    Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h, hs₂ (f₂.map_target h)⟩
  have hkey : ∀ p ∈ f₁.target, ∀ q ∈ f₂.target, g₁ (f₁.symm p) = g₂ (f₂.symm q) ↔ p = q :=
    fun p hp q hq => by
      rw [← hiff _ (f₁.map_target hp) _ (f₂.map_target hq), f₁.right_inv hp, f₂.right_inv hq]
  obtain ⟨h, ho, he₁, he₂⟩ := exists_diffeomorph_of_pieces (hf₁.trans hg₁) (hf₂.trans hg₂)
    (fun p hp => (hkey p (h₁ ▸ hp.1) p (h₂ ▸ hp.2)).2 rfl)
    (fun p hp q hq h => (hkey p (h₁ ▸ hp) q (h₂ ▸ hq)).1 h) (by rw [h₁, h₂, hf])
    (eq_univ_of_forall fun q => (hg ▸ mem_univ q : q ∈ g₁ '' f₁.source ∪ g₂ '' f₂.source).imp
      (fun ⟨x, hx, hxq⟩ => ⟨hxq ▸ g₁.map_source (hs₁ hx), by
        rw [mem_preimage, ← hxq, g₁.left_inv (hs₁ hx)]; exact hx⟩)
      fun ⟨x, hx, hxq⟩ => ⟨hxq ▸ g₂.map_source (hs₂ hx), by
        rw [mem_preimage, ← hxq, g₂.left_inv (hs₂ hx)]; exact hx⟩)
  refine ⟨h, ho, fun x hx => ?_, fun y hy => ?_⟩
  · exact (he₁ (h₁ ▸ f₁.map_source hx)).trans (congrArg g₁ (f₁.left_inv hx))
  · exact (he₂ (h₂ ▸ f₂.map_source hy)).trans (congrArg g₂ (f₂.left_inv hy))

end Pieces

section Shrunk

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {z : OpenPartialHomeomorph S ℂ} {l : ℝ} {c c₀ : BoundaryCoordinates S 1}
  (hz : closedBall 0 1 ⊆ z.target) (hc : IsShrunkCoordinate c c₀ l)
  (hs₀ : (c₀.coord 0).source = z.symm '' ball 0 1)
  (hc₀ : ∀ x ∈ (c₀.coord 0).source, c₀.coord 0 x = 4 * z x)

include hz hc hs₀ hc₀

omit [RiemannSurface S] in
/-- The shrunk coordinate is `4 z / l`. -/
theorem coord_symm_of_shrunk {v : ℂ} (hv : ‖v‖ < l) :
    z.symm v ∈ (c.coord 0).source ∧ c.coord 0 (z.symm v) = 4 * v / l := by
  have hl := hc.pos
  have hv1 : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hv.trans_le hc.le_one)
  have hs : z.symm v ∈ (c₀.coord 0).source := hs₀ ▸ mem_image_of_mem _ hv1
  have h4 : c₀.coord 0 (z.symm v) = 4 * v := by
    rw [hc₀ _ hs, z.right_inv (hz (ball_subset_closedBall hv1))]
  have hm : z.symm v ∈ (c.coord 0).source := (hc.mem_source _).2 ⟨hs, by
    rw [h4, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith⟩
  refine ⟨hm, ?_⟩
  rw [← h4, hc.coord_eq _ hm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')]

/-- The old piece is the surface off the disc `|z| ≤ l / 16`. -/
theorem oldMap_source_of_shrunk : (oldMap c).source = (z.symm '' closedBall 0 (l / 16))ᶜ := by
  have hl := hc.pos
  rw [oldMap_source]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    have hu' := mem_closedBall_zero_iff.1 hu
    have hut : u ∈ (c.coord 0).target := hc.target ▸ mem_ball_zero_iff.2 (by linarith)
    have hx := (c.coord 0).map_target hut
    have hx₀ := ((hc.mem_source _).1 hx).1
    have h1 := hc.coord_eq _ hx
    rw [hc₀ _ hx₀, (c.coord 0).right_inv hut] at h1
    obtain ⟨v, hv, he⟩ := hs₀ ▸ hx₀
    rw [← he, z.right_inv (hz (ball_subset_closedBall hv))] at h1
    refine ⟨v, mem_closedBall_zero_iff.2 ?_, he⟩
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le,
      show ‖(4 : ℂ)‖ = 4 by norm_num] at h2
    nlinarith
  · rintro _ ⟨v, hv, rfl⟩
    have hv' := mem_closedBall_zero_iff.1 hv
    obtain ⟨h1, h2⟩ := coord_symm_of_shrunk hz hc hs₀ hc₀ (v := v) (by linarith)
    refine ⟨_, mem_closedBall_zero_iff.2 ?_, (c.coord 0).left_inv h1⟩
    rw [h2, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, div_le_iff₀ hl,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    linarith

/-- The rule of the sewn surface is `z τ = l / 16`, with `τ` the coordinate of the two angles. -/
theorem oldMap_eq_newMap_iff_of_shrunk {x : S} (hx : x ∈ (oldMap c).source) {y : AngleTorus}
    (hy : y ∈ (newMap c).source) : oldMap c x = newMap c y ↔ ‖centredLift y‖ < 1 ∧
      ∃ v : ℂ, ‖v‖ < l ∧ z.symm v = x ∧ v * centredLift y = l / 16 := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.pos.ne'
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := coord_of_oldMap_eq_newMap c hx hy h
    refine ⟨(mem_torusCoordinates_source y).1 h3, ?_⟩
    obtain ⟨h5, h6⟩ := (hc.mem_source x).1 h1
    have h7 := hc₀ x h5
    rw [hs₀] at h5
    obtain ⟨v, hv, rfl⟩ := h5
    rw [h7, z.right_inv (hz (ball_subset_closedBall hv)), norm_mul,
      show ‖(4 : ℂ)‖ = 4 by norm_num] at h6
    have hvl : ‖v‖ < l := by linarith
    refine ⟨v, hvl, rfl, ?_⟩
    rw [(coord_symm_of_shrunk hz hc hs₀ hc₀ hvl).2] at h2 h4
    have hv0 : v ≠ 0 := fun h0 => h2 (by simp [h0])
    rw [coord_torusCoordinates, inv_div, eq_div_iff (mul_ne_zero (by norm_num) hv0)] at h4
    linear_combination h4 / 16
  · rintro ⟨h1, v, hv, rfl, h2⟩
    obtain ⟨h3, h4⟩ := coord_symm_of_shrunk hz hc hs₀ hc₀ hv
    have hv0 : v ≠ 0 := fun h0 => by
      rw [h0, zero_mul, eq_comm, div_eq_zero_iff] at h2
      exact h2.elim hlC (by norm_num)
    have h5 : torusCoordinates.coord 0 y = (c.coord 0 (z.symm v))⁻¹ := by
      rw [coord_torusCoordinates, h4, inv_div, eq_div_iff (mul_ne_zero (by norm_num) hv0)]
      linear_combination 16 * h2
    rw [oldMap_eq_newMap c hx h3, ← h5,
      (torusCoordinates.coord 0).left_inv ((mem_torusCoordinates_source y).2 h1)]

end Shrunk

/-- **The marking of a connected sum with a torus.**  The connected sum glued by `z w = ε` is the
surface sewn to the torus of two angles at the coordinate `4 z / l`, by a diffeomorphism `s` that
stretches the disc `|z| ≤ l / 12` to the disc `|z| ≤ 4 ε` on the old piece and by a marking `ψ` of
the torus, with `w` a third of the coordinate of the two angles, on the new one. -/
theorem exists_plumbingMarking {S T R : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
    [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R] {z : OpenPartialHomeomorph S ℂ}
    {w : OpenPartialHomeomorph T ℂ} {ε l k : ℝ} {e₁ : OpenPartialHomeomorph S R}
    {e₂ : OpenPartialHomeomorph T R} (hp : IsPlumbing z w ε e₁ e₂)
    (hz : closedBall 0 1 ⊆ z.target) (hw : closedBall 0 1 ⊆ w.target)
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (hk : 1 ≤ k) (hkl : k * l = 48 * ε)
    {c c₀ : BoundaryCoordinates S 1} (hc : IsShrunkCoordinate c c₀ l)
    (hs₀ : (c₀.coord 0).source = z.symm '' ball 0 1)
    (hc₀ : ∀ x ∈ (c₀.coord 0).source, c₀.coord 0 x = 4 * z x)
    {ψ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T} (hψ : IsOrientationPreservingOn ψ univ)
    (hψw : ∀ ζ ∈ closedBall (0 : ℂ) 1, ψ (centredProj ((3 : ℝ) * ζ)) = w.symm ζ)
    {s : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs : IsOrientationPreservingOn s univ)
    (hsz : ∀ v ∈ closedBall (0 : ℂ) (l / 12), s (z.symm v) = z.symm (k * v)) :
    ∃ h : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R, IsOrientationPreservingOn h univ ∧
      (∀ x ∈ (oldMap c).source, s x ∈ e₁.source ∧ h (oldMap c x) = e₁ (s x)) ∧
      ∀ y, 3 / 4 < ‖centredLift y‖ → ψ y ∈ e₂.source ∧ h (newMap c y) = e₂ (ψ y) := by
  obtain ⟨hε0, hε4⟩ := hε
  have hl := hc.pos
  have hk0 : 0 < k := by linarith
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
  have hklC : (k : ℂ) * l = 48 * ε := by exact_mod_cast hkl
  have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have hkn : ∀ v : ℂ, ‖(k : ℂ) * v‖ = k * ‖v‖ := fun v => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
  have hnl : ‖(l : ℂ) / 16‖ = l / 16 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, show ‖(16 : ℂ)‖ = 16 by norm_num]
  have hball : ∀ {r : ℝ}, r ≤ 1 → ∀ {u : ℂ}, ‖u‖ ≤ 1 →
      (z.symm u ∈ (z.symm '' closedBall 0 r)ᶜ ↔ r < ‖u‖) := fun {r} hr {u} hu => by
    rw [mem_compl_iff, ← not_le, not_iff_not]
    refine ⟨fun ⟨v, hv, he⟩ => ?_, fun h => ⟨u, mem_closedBall_zero_iff.2 h, rfl⟩⟩
    rw [← z.symm.injOn (hz (closedBall_subset_closedBall hr hv))
      (hz (mem_closedBall_zero_iff.2 hu)) he]
    exact mem_closedBall_zero_iff.1 hv
  have hmem₁ : ∀ {u : ℂ}, ‖u‖ ≤ 1 → (z.symm u ∈ e₁.source ↔ ε < ‖u‖) := fun hu =>
    hp.1 ▸ hball (by linarith) hu
  have hold := oldMap_source_of_shrunk hz hc hs₀ hc₀
  have hmem : ∀ {v : ℂ}, ‖v‖ ≤ 1 → (z.symm v ∈ (oldMap c).source ↔ l / 16 < ‖v‖) := fun hv =>
    hold ▸ hball (by linarith [hc.le_one]) hv
  -- the stretched disc and the marked disc
  have hsx : ∀ {v : ℂ}, ‖v‖ ≤ l / 12 → s (z.symm v) = z.symm (k * v) := fun hv =>
    hsz _ (mem_closedBall_zero_iff.2 hv)
  have hxs : ∀ {u : ℂ}, ‖u‖ ≤ 4 * ε → ∀ {x}, s x = z.symm u →
      ∃ v, ‖v‖ * k = ‖u‖ ∧ k * v = u ∧ z.symm v = x := fun {u} hu {x} hx => by
    have hv : (k : ℂ) * (u / k) = u := mul_div_cancel₀ _ hkC
    have hn : k * ‖u / k‖ = ‖u‖ := by rw [← hkn, hv]
    refine ⟨u / k, by rw [← hn, mul_comm], hv, s.injective ?_⟩
    exact (hsx (by nlinarith)).trans ((congrArg z.symm hv).trans hx.symm)
  have hψ3 : ∀ {y}, ‖centredLift y‖ ≤ 3 → ψ y = w.symm (centredLift y / 3) := fun {y} hy => by
    rw [← hψw _ (mem_closedBall_zero_iff.2 ?_)]
    · rw [Complex.ofReal_ofNat, mul_div_cancel₀ _ three_ne_zero, centredProj_centredLift]
    · rw [norm_div, hn3]
      linarith
  have hτ : ∀ {ζ : ℂ}, ‖ζ‖ < 1 → ∀ {y}, ψ y = w.symm ζ → centredLift y = 3 * ζ :=
    fun {ζ} hζ {y} he => by
      have h3 : ‖3 * ζ‖ < π := by
        rw [norm_mul, hn3]
        linarith [Real.pi_gt_three]
      rw [← hψw _ (mem_closedBall_zero_iff.2 hζ.le), Complex.ofReal_ofNat] at he
      rw [ψ.injective he, centredLift_centredProj h3]
  have h₁ : ∀ x ∈ (oldMap c).source, s x ∈ e₁.source := fun x hx => by
    rw [hp.1]
    rintro ⟨u, hu, he⟩
    have hu' := mem_closedBall_zero_iff.1 hu
    obtain ⟨v, hv, -, hvx⟩ := hxs (by linarith) he.symm
    exact (hold ▸ hx) ⟨v, mem_closedBall_zero_iff.2 (by nlinarith), hvx⟩
  have h₂ : ∀ y, 3 / 4 < ‖centredLift y‖ → ψ y ∈ e₂.source := fun y hy => by
    rw [hp.2.1]
    rintro ⟨v, hv, he⟩
    have hv' := mem_closedBall_zero_iff.1 hv
    rw [hτ (by linarith) he.symm, norm_mul, hn3] at hy
    linarith
  have hO : IsOpen {y : AngleTorus | 3 / 4 < ‖centredLift y‖} := by
    simpa only [compl_ofPred, not_le] using
      (isClosed_norm_centredLift_le (by norm_num : (3 / 4 : ℝ) < 1)).isOpen_compl
  have hnew : ∀ {y}, y ∈ (newMap c).source ↔ 1 / 16 < ‖centredLift y‖ := fun {y} => by
    rw [newMap_source c hc.target, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_le]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  -- the two rules agree
  have hiff : ∀ x ∈ (oldMap c).source, ∀ y, 3 / 4 < ‖centredLift y‖ →
      (oldMap c x = newMap c y ↔ e₁ (s x) = e₂ (ψ y)) := fun x hx y hy => by
    rw [oldMap_eq_newMap_iff_of_shrunk hz hc hs₀ hc₀ hx (hnew.2 (by linarith)),
      hp.2.2.2.2.2 _ (h₁ x hx) _ (h₂ y hy)]
    constructor
    · rintro ⟨hy1, v, hvl, rfl, hv⟩
      have hn : ‖v‖ * ‖centredLift y‖ = l / 16 := by rw [← norm_mul, hv, hnl]
      have hv12 : ‖v‖ < l / 12 := by nlinarith
      have hkv : ‖k * v‖ < 1 := by
        rw [hkn]
        nlinarith
      have hwt : centredLift y / 3 ∈ w.target := hw (mem_closedBall_zero_iff.2 (by
        rw [norm_div, hn3]
        linarith))
      have hzt : k * v ∈ z.target := hz (mem_closedBall_zero_iff.2 hkv.le)
      rw [hsx hv12.le, hψ3 (by linarith), z.right_inv hzt, w.right_inv hwt]
      refine ⟨z.map_target hzt, w.map_target hwt, hkv, ?_⟩
      linear_combination k / 3 * hv + hklC / 48
    · rintro ⟨h1, h2, h3, h4⟩
      have hn : ‖z (s x)‖ * ‖w (ψ y)‖ = ε := by
        rw [← norm_mul, h4, Complex.norm_real, Real.norm_of_nonneg hε0.le]
      have hu : ε < ‖z (s x)‖ := (hmem₁ h3.le).1 ((z.left_inv h1).symm ▸ h₁ x hx)
      have hm : ‖w (ψ y)‖ < 1 := by
        by_contra! hle
        nlinarith
      have hy3 := hτ hm (w.left_inv h2).symm
      rw [hy3, norm_mul, hn3] at hy
      obtain ⟨v, hvn, hv, rfl⟩ := hxs (u := z (s x)) (by nlinarith) (z.left_inv h1).symm
      have hvl : ‖v‖ < l := by nlinarith
      have hvy : v * centredLift y = l / 16 := mul_left_cancel₀ hkC (by
        rw [hy3]
        linear_combination 3 * w (ψ y) * hv + 3 * h4 - hklC / 16)
      have hvy' : ‖v‖ * ‖centredLift y‖ = l / 16 := by rw [← norm_mul, hvy, hnl]
      have hv16 := (hmem (hvl.le.trans hc.le_one)).1 hx
      exact ⟨by nlinarith, v, hvl, rfl, hvy⟩
  -- the pieces cover both surfaces
  have hcov : (oldMap c).target ∪ ((newMap c).restrOpen _ hO).target = univ := by
    refine eq_univ_of_forall fun q => (mem_oldMap_target_or c q).elim Or.inl fun hq => ?_
    by_cases hy : 3 / 4 < ‖centredLift ((newMap c).symm q)‖
    · exact Or.inr ⟨hq, hy⟩
    have hys := (newMap c).map_target hq
    have hy16 := hnew.1 hys
    have hy0 : centredLift ((newMap c).symm q) ≠ 0 := norm_pos_iff.1 (by linarith)
    have hv : l / 16 / centredLift ((newMap c).symm q) * centredLift ((newMap c).symm q) =
      (l / 16 : ℂ) := div_mul_cancel₀ _ hy0
    have hvn := congrArg norm hv
    rw [norm_mul, hnl] at hvn
    have hvl : ‖l / 16 / centredLift ((newMap c).symm q)‖ < l := by nlinarith
    have hvs := (hmem (hvl.le.trans hc.le_one)).2 (by nlinarith)
    have he := (oldMap_eq_newMap_iff_of_shrunk hz hc hs₀ hc₀ hvs hys).2
      ⟨by linarith, _, hvl, rfl, hv⟩
    rw [(newMap c).right_inv hq] at he
    exact Or.inl (he ▸ (oldMap c).map_source hvs)
  have hcov' : (e₁ ∘ s) '' (oldMap c).source ∪
      (e₂ ∘ ψ) '' ((newMap c).restrOpen _ hO).source = univ := by
    refine eq_univ_of_forall fun q => (hp.2.2.2.2.1 ▸ mem_univ q : q ∈ e₁.target ∪ e₂.target).elim
      (fun hq => ?_) fun hq => ?_
    · have hx := s.apply_symm_apply (e₁.symm q)
      have hq' := e₁.map_target hq
      by_cases hxo : s.symm (e₁.symm q) ∈ (oldMap c).source
      · exact Or.inl ⟨_, hxo, (congrArg e₁ hx).trans (e₁.right_inv hq)⟩
      rw [hold, mem_compl_iff, not_not] at hxo
      obtain ⟨v, hv, he⟩ := hxo
      have hv' := mem_closedBall_zero_iff.1 hv
      rw [← he, hsx (hv'.trans (by linarith))] at hx
      have hkv : ‖k * v‖ ≤ 3 * ε := by
        rw [hkn]
        nlinarith
      have hεv := (hmem₁ (by linarith)).1 (hx ▸ hq')
      have hζ : k * v * (ε / (k * v)) = (ε : ℂ) :=
        mul_div_cancel₀ _ (norm_pos_iff.1 (hε0.trans hεv))
      have hn := congrArg norm hζ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le] at hn
      have hζ1 : ‖ε / (k * v)‖ < 1 := by
        by_contra! hle
        nlinarith
      have hψζ := hψw _ (mem_closedBall_zero_iff.2 hζ1.le)
      have hyn : 3 / 4 < ‖centredLift (centredProj ((3 : ℝ) * (ε / (k * v))))‖ := by
        rw [hτ hζ1 hψζ, norm_mul, hn3]
        nlinarith
      have hzt := hz (mem_closedBall_zero_iff.2 (by linarith : ‖k * v‖ ≤ 1))
      have hwt := hw (mem_closedBall_zero_iff.2 hζ1.le)
      refine Or.inr ⟨_, ⟨hnew.2 (by linarith), hyn⟩, ?_⟩
      refine ((hp.2.2.2.2.2 _ hq' _ (h₂ _ hyn)).2 ?_).symm.trans (e₁.right_inv hq)
      rw [hψζ, ← hx, z.right_inv hzt, w.right_inv hwt]
      exact ⟨z.map_target hzt, w.map_target hwt, by linarith, hζ⟩
    · have hy := ψ.apply_symm_apply (e₂.symm q)
      have hq' := e₂.map_target hq
      by_cases hyn : 3 / 4 < ‖centredLift (ψ.symm (e₂.symm q))‖
      · exact Or.inr ⟨_, ⟨hnew.2 (by linarith), hyn⟩, (congrArg e₂ hy).trans (e₂.right_inv hq)⟩
      rw [hψ3 (by linarith)] at hy
      set ζ := centredLift (ψ.symm (e₂.symm q)) / 3 with hζ
      have hζn : ‖ζ‖ ≤ 1 / 4 := by
        rw [hζ, norm_div, hn3]
        linarith
      have hεζ : ε < ‖ζ‖ := by
        by_contra! hle
        rw [← hy, hp.2.1] at hq'
        exact hq' ⟨ζ, mem_closedBall_zero_iff.2 hle, rfl⟩
      have hu : ε / ζ * ζ = (ε : ℂ) := div_mul_cancel₀ _ (norm_pos_iff.1 (hε0.trans hεζ))
      have hn := congrArg norm hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le] at hn
      have hu1 : ‖ε / ζ‖ < 1 := by
        by_contra! hle
        nlinarith
      have hx := s.apply_symm_apply (z.symm (ε / ζ))
      have hxs' : z.symm (ε / ζ) ∈ e₁.source := (hmem₁ hu1.le).2 (by nlinarith)
      have hxo : s.symm (z.symm (ε / ζ)) ∈ (oldMap c).source := by
        rw [hold]
        rintro ⟨v, hv, he⟩
        have hv' := mem_closedBall_zero_iff.1 hv
        rw [← he, hsx (hv'.trans (by linarith))] at hx
        refine (hball (by linarith : 3 * ε ≤ 1) hu1.le).2 (by nlinarith) ⟨k * v, ?_, hx⟩
        rw [mem_closedBall_zero_iff, hkn]
        nlinarith
      have hzt := hz (mem_closedBall_zero_iff.2 hu1.le)
      have hwt := hw (mem_closedBall_zero_iff.2 (by linarith : ‖ζ‖ ≤ 1))
      refine Or.inl ⟨_, hxo, (congrArg e₁ hx).trans (.trans ?_ (e₂.right_inv hq))⟩
      refine (hp.2.2.2.2.2 _ hxs' _ hq').2 ?_
      rw [← hy, z.right_inv hzt, w.right_inv hwt]
      exact ⟨z.map_target hzt, w.map_target hwt, hu1, hu⟩
  have hf₂ : IsOrientedPiece ((newMap c).restrOpen _ hO).symm :=
    (isOrientedPiece_of_contMDiffOn (e := (newMap c).restrOpen _ hO)
      ⟨(contMDiffOn_newMap c).1.mono inter_subset_left,
        (contMDiffOn_newMap c).2.mono inter_subset_left⟩).2
  obtain ⟨h, ho, hh₁, hh₂⟩ := exists_diffeomorph_of_parts (f₁ := oldMap c)
    (f₂ := (newMap c).restrOpen _ hO) (g₁ := s.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e₁)
    (g₂ := ψ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e₂)
    (isOrientedPiece_of_contMDiffOn (contMDiffOn_oldMap c)).2 hf₂
    ((isOrientedPiece_diffeomorph hs).trans (isOrientedPiece_of_contMDiffOn
      (FloerTheory.StageEdges.contMDiffOn_omega_and_symm hp.2.2.1)).1)
    ((isOrientedPiece_diffeomorph hψ).trans (isOrientedPiece_of_contMDiffOn
      (FloerTheory.StageEdges.contMDiffOn_omega_and_symm hp.2.2.2.1)).1)
    (fun x hx => ⟨mem_univ _, h₁ x hx⟩) (fun y hy => ⟨mem_univ _, h₂ y hy.2⟩) hcov hcov'
    fun x hx y hy => hiff x hx y hy.2
  exact ⟨h, ho, fun x hx => ⟨h₁ x hx, hh₁ x hx⟩,
    fun y hy => ⟨h₂ y hy, hh₂ y ⟨hnew.2 (by linarith), hy⟩⟩⟩

end FurtherProofs.FloerNaturality

end
