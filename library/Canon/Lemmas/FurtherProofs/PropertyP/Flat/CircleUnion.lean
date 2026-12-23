/-
Actions of the circle on unions of two parts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleAction
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SlitSum

/-!
# Actions of the circle on unions

If a piece is the union of two parts, and the line acts on both so that the actions agree where the
parts meet, then the line acts on the piece.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_isCircleAction`: unions of two parts.
* `FurtherProofs.PropertyP.Piece.IsSlitSum.exists_isCircleAction`: slit sums.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Complex

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y W : Piece G q}

section Cover

variable {l : X → W} {r : Y → W} {U : Set X} {V : Set Y} (hl : IsPartOn l U) (hr : IsPartOn r V)
  (hW : ∀ z, (∃ x ∈ U, l x = z) ∨ ∃ y ∈ V, r y = z)

include hl hr hW

/-- Smooth families of maps on a union of two parts. -/
theorem exists_contMDiff_of_parts {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f : ℝ → X → N} {f' : ℝ → Y → N}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) I ∞ (fun z : ℝ × X => f z.1 z.2) (univ ×ˢ U))
    (hf' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) I ∞ (fun z : ℝ × Y => f' z.1 z.2) (univ ×ˢ V))
    (h : ∀ x ∈ U, ∀ y ∈ V, l x = r y → ∀ s, f s x = f' s y) :
    ∃ F : ℝ → W → N, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) I ∞ (fun z : ℝ × W => F z.1 z.2) ∧
      (∀ x ∈ U, ∀ s, F s (l x) = f s x) ∧ ∀ y ∈ V, ∀ s, F s (r y) = f' s y := by
  classical
  let F (s : ℝ) (z : W) : N := if hz : ∃ x ∈ U, l x = z then f s hz.choose
    else f' s ((hW z).resolve_left hz).choose
  have hFl : ∀ x ∈ U, ∀ s, F s (l x) = f s x := fun x hx s => by
    have hz : ∃ y ∈ U, l y = l x := ⟨x, hx, rfl⟩
    rw [show F s (l x) = f s hz.choose from dif_pos hz,
      hl.injOn hz.choose_spec.1 hx hz.choose_spec.2]
  have hFr : ∀ y ∈ V, ∀ s, F s (r y) = f' s y := fun y hy s => by
    by_cases hz : ∃ x ∈ U, l x = r y
    · obtain ⟨x, hx, hxy⟩ := hz
      rw [← hxy, hFl x hx, h x hx y hy hxy]
    · have hz' := (hW (r y)).resolve_left hz
      rw [show F s (r y) = f' s hz'.choose from dif_neg hz,
        hr.injOn hz'.choose_spec.1 hy hz'.choose_spec.2]
  have key {Z : Piece G q} {k : Z → W} {O : Set Z} {φ : ℝ → Z → N} (hk : IsPartOn k O)
      (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) I ∞ (fun z : ℝ × Z => φ z.1 z.2) (univ ×ˢ O))
      (hF : ∀ x ∈ O, ∀ s, F s (k x) = φ s x) (s : ℝ) {x : Z} (hx : x ∈ O) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) I ∞ (fun z : ℝ × W => F z.1 z.2) (s, k x) := by
    have : Nonempty Z := ⟨x⟩
    obtain ⟨k', hk', hkk⟩ := hk.exists_inverse
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞
        (fun z : ℝ × W => (z.1, k' z.2)) (s, k x) :=
      contMDiffAt_fst.prodMk ((hk'.contMDiffAt (mem_image_of_mem k hx)).comp (s, k x)
        contMDiffAt_snd)
    have h2 : (univ ×ˢ O : Set (ℝ × Z)) ∈ 𝓝 (s, k' (k x)) := by
      rw [hkk x hx]
      exact (isOpen_univ.prod hk.isOpen).mem_nhds ⟨trivial, hx⟩
    refine ((hφ.contMDiffAt h2).comp (s, k x) h1).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod hk.isOpen_image).mem_nhds
      (show (s, k x) ∈ univ ×ˢ (k '' O) from ⟨trivial, mem_image_of_mem k hx⟩)]
    rintro ⟨t, _⟩ ⟨-, y, hy, rfl⟩
    show F t (k y) = φ t (k' (k y))
    rw [hkk y hy, hF y hy]
  refine ⟨F, fun z => ?_, hFl, hFr⟩
  obtain ⟨s, z⟩ := z
  obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := hW z
  · exact key hl hf hFl s hx
  · exact key hr hf' hFr s hy

/-- **Actions of the circle on a union of two parts.** -/
theorem exists_isCircleAction {g : G} {Θ : ℝ → X → X} {ζ : X → ℂ}
    (hΘ : IsCircleAction (𝓡 4) g Θ ζ) (hU : ∀ s, ∀ x ∈ U, Θ s x ∈ U) {Θ' : ℝ → Y → Y} {ζ' : Y → ℂ}
    (hΘ' : IsCircleAction (𝓡 4) g Θ' ζ') (hV : ∀ s, ∀ y ∈ V, Θ' s y ∈ V)
    (h : ∀ x ∈ U, ∀ y ∈ V, l x = r y → (∀ s, l (Θ s x) = r (Θ' s y)) ∧ ζ x = ζ' y) :
    ∃ (Θ'' : ℝ → W → W) (ζ'' : W → ℂ), IsCircleAction (𝓡 4) g Θ'' ζ'' ∧
      (∀ x ∈ U, (∀ s, Θ'' s (l x) = l (Θ s x)) ∧ ζ'' (l x) = ζ x) ∧
      ∀ y ∈ V, (∀ s, Θ'' s (r y) = r (Θ' s y)) ∧ ζ'' (r y) = ζ' y := by
  have hs {Z : Piece G q} {k : Z → W} {O : Set Z} {φ : ℝ → Z → Z} {ξ : Z → ℂ} (hk : IsPartOn k O)
      (hφ : IsCircleAction (𝓡 4) g φ ξ) (hO : ∀ s, ∀ x ∈ O, φ s x ∈ O) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun z : ℝ × Z => k (φ z.1 z.2)) (univ ×ˢ O) :=
    hk.contMDiffOn.comp hφ.contMDiff.contMDiffOn fun z hz => hO z.1 z.2 hz.2
  obtain ⟨Θ'', hs1, h1, h1'⟩ := exists_contMDiff_of_parts hl hr hW (hs hl hΘ hU) (hs hr hΘ' hV)
    fun x hx y hy hxy => (h x hx y hy hxy).1
  obtain ⟨ζ'', hs2, h2, h2'⟩ := exists_contMDiff_of_parts hl hr hW (I := 𝓘(ℝ, ℂ))
    (f := fun _ => ζ) (f' := fun _ => ζ') (hΘ.contMDiff_angle.comp contMDiff_snd).contMDiffOn
    (hΘ'.contMDiff_angle.comp contMDiff_snd).contMDiffOn
    fun x hx y hy hxy _ => (h x hx y hy hxy).2
  have key {Z : Piece G q} {k : Z → W} {O : Set Z} {φ : ℝ → Z → Z} {ξ : Z → ℂ} (hk : IsPartOn k O)
      (hφ : IsCircleAction (𝓡 4) g φ ξ) (hO : ∀ s, ∀ x ∈ O, φ s x ∈ O)
      (h1 : ∀ x ∈ O, ∀ s, Θ'' s (k x) = k (φ s x)) (h2 : ∀ x ∈ O, ∀ s, ζ'' s (k x) = ξ x) {x : Z}
      (hx : x ∈ O) : Θ'' 0 (k x) = k x ∧ (∀ s t, Θ'' (s + t) (k x) = Θ'' s (Θ'' t (k x))) ∧
      Θ'' 1 (k x) = g • k x ∧ (∀ (γ : G) s, Θ'' s (γ • k x) = γ • Θ'' s (k x)) ∧
      ‖ζ'' 0 (k x)‖ = 1 ∧ (∀ γ : G, ζ'' 0 (γ • k x) = ζ'' 0 (k x)) ∧
      ∀ s, ζ'' 0 (Θ'' s (k x)) = exp ((2 * Real.pi * s : ℝ) * I) * ζ'' 0 (k x) := by
    refine ⟨by rw [h1 x hx, hφ.zero], fun s t => ?_, ?_, fun γ s => ?_, ?_, fun γ => ?_,
      fun s => ?_⟩
    · rw [h1 x hx, h1 x hx, h1 _ (hO t x hx), hφ.add]
    · rw [h1 x hx, hφ.one, hk.map_smul g hx]
    · rw [← hk.map_smul γ hx, h1 _ (hk.smul_mem γ hx), hφ.smul, hk.map_smul γ (hO s x hx), h1 x hx]
    · rw [h2 x hx, hφ.norm_angle]
    · rw [← hk.map_smul γ hx, h2 _ (hk.smul_mem γ hx), hφ.angle_smul, h2 x hx]
    · rw [h1 x hx, h2 _ (hO s x hx), hφ.angle_apply, h2 x hx]
  have hall (z : W) := (hW z).elim (fun ⟨x, hx, hz⟩ => hz ▸ key hl hΘ hU h1 h2 hx)
    fun ⟨y, hy, hz⟩ => hz ▸ key hr hΘ' hV h1' h2' hy
  exact ⟨Θ'', ζ'' 0, ⟨hs1, fun z => (hall z).1, fun s t z => (hall z).2.1 s t,
    fun z => (hall z).2.2.1, fun γ s z => (hall z).2.2.2.1 γ s,
    hs2.comp (contMDiff_const.prodMk contMDiff_id), fun z => (hall z).2.2.2.2.1,
    fun γ z => (hall z).2.2.2.2.2.1 γ, fun s z => (hall z).2.2.2.2.2.2 s⟩,
    fun x hx => ⟨h1 x hx, h2 x hx 0⟩, fun y hy => ⟨h1' y hy, h2' y hy 0⟩⟩

end Cover

/-- **Actions of the circle on slit sums.** -/
theorem IsSlitSum.exists_isCircleAction {s : ℍ[ℝ]} {T : X → X} {h : X → ℂ} {χ : X → ℝ} {V : Set X}
    {l r : X → W} (hW : IsSlitSum s T h χ V l r) {g : G} {Θ : ℝ → X → X} {ζ : X → ℂ}
    (hΘ : IsCircleAction (𝓡 4) g Θ ζ) (hh : ∀ s x, h (Θ s x) = h x)
    (hT : ∀ x ∈ V, T x ∈ V ∧ h (T x) = h x ∧ ζ (T x) = ζ x)
    (hV : ∀ s, ∀ x ∈ V, Θ s x ∈ V ∧ T (Θ s x) = Θ s (T x)) :
    ∃ (Θ' : ℝ → W → W) (ζ' : W → ℂ), IsCircleAction (𝓡 4) g Θ' ζ' ∧
      (∀ x, -h x ∈ slitPlane → (∀ s, Θ' s (l x) = l (Θ s x)) ∧ ζ' (l x) = ζ x) ∧
      ∀ x ∈ V, h x ∈ slitPlane → (∀ s, Θ' s (r x) = r (Θ s x)) ∧ ζ' (r x) = ζ x := by
  have key {x y : X} (hx : -h x ∈ slitPlane) (hy : y ∈ V ∧ h y ∈ slitPlane) (hxy : l x = r y) :
      (∀ s, l (Θ s x) = r (Θ s y)) ∧ ζ x = ζ y := by
    obtain ⟨hxV, h1⟩ := hW.of_eq hx hy.1 hy.2 hxy
    have h0 : h x ∈ slitPlane := mem_slitPlane_iff.2 (.inr h1)
    rcases h1.lt_or_gt with h2 | h2
    · rw [hW.eq_of_im_neg hxV h2] at hxy
      obtain ⟨h3, h4, h5⟩ := hT x hxV
      obtain rfl := hW.isPartOn_right.injOn ⟨h3, h4 ▸ h0⟩ hy hxy
      exact ⟨fun s => by rw [hW.eq_of_im_neg (hV s x hxV).1 (by rwa [hh]), (hV s x hxV).2],
        h5.symm⟩
    · rw [hW.eq_of_im_pos hxV h2] at hxy
      obtain rfl := hW.isPartOn_right.injOn ⟨hxV, h0⟩ hy hxy
      exact ⟨fun s => hW.eq_of_im_pos (hV s x hxV).1 (by rwa [hh]), rfl⟩
  obtain ⟨Θ', ζ', h1, h2, h3⟩ := Piece.exists_isCircleAction hW.isPartOn_left hW.isPartOn_right
    (fun z => (hW.exists_eq z).imp_right fun ⟨y, hy, hy', h⟩ => ⟨y, ⟨hy, hy'⟩, h⟩) hΘ
    (fun s x hx => (congrArg (fun w => -w ∈ slitPlane) (hh s x)).mpr hx) hΘ
    (fun s x hx => ⟨(hV s x hx.1).1, (congrArg (· ∈ slitPlane) (hh s x)).mpr hx.2⟩)
    fun x hx y hy hxy => key hx hy hxy
  exact ⟨Θ', ζ', h1, h2, fun x hx hx' => h3 x ⟨hx, hx'⟩⟩

end FurtherProofs.PropertyP.Piece
