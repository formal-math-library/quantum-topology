/-
Drawable framed tangles with disks are put on top of each other.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Moved
import Canon.Lemmas.StatementNotions.DrawnEnds
import Canon.Lemmas.StatementNotions.KirbyOperations
import Canon.Lemmas.Tangle.MorseWordPieces

/-!
# Stacks of drawable tangles

Isotopies of two boxes, one on top of the other, are one isotopy of the common box.  So the product
of two framed tangles with disks which are carried to drawn Kirby tangles is carried to one, too.

## Main results

* `Kirby.exists_isSupportedFamily_stack`: the isotopy of the common box.
* `Kirby.halfPlanes_of_isProduct`: the half planes of a product.
* `Kirby.IsMoved.stack`, `Kirby.exists_isMoved_stack`, `Kirby.IsDrawable.stack`: products of moved
  and of drawable tangles.
-/

open Filter Function Metric Set TangleB Manifold StatementNotions StatementNotions.KirbyDrawing
open scoped ContDiff Topology

noncomputable section

namespace Manifold.IsSupportedFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set E} {Θ : ℝ → E → E}

/-- A supported family, moved by a translation. -/
theorem conj_add (h : IsSupportedFamily O Θ) (v : E) :
    IsSupportedFamily ((· + v) '' O) fun t x => Θ t (x - v) + v := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, h5⟩ := h
  have hs : ContDiff ℝ ∞ fun p : ℝ × E => (p.1, p.2 - v) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  refine ⟨(h1.comp hs).add contDiff_const, fun x => by simp [h2],
    ⟨fun t x => Θ' t (x - v) + v, (h3.comp hs).add contDiff_const, fun t x => by simp [h4]⟩,
    (· + v) '' C, hC.image (continuous_id.add continuous_const), image_mono hCO, fun t x hx => ?_⟩
  simp only
  rw [h5 t (x - v) fun h => hx ⟨_, h, sub_add_cancel x v⟩, sub_add_cancel]

/-- A family supported in `O` is the identity near the points outside `O`. -/
theorem eventually_eq (h : IsSupportedFamily O Θ) (t : ℝ) {x : E} (hx : x ∉ O) :
    ∀ᶠ y in 𝓝 x, Θ t y = y := by
  obtain ⟨-, -, -, C, hC, hCO, h5⟩ := h
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hCO h)] with y hy using h5 t y hy

end Manifold.IsSupportedFamily

namespace Kirby

variable {a c a₁ c₁ a₂ c₂ b d b₁ d₁ b₂ d₂ : ℕ} {𝒟₁ 𝒟₂ ℰ₁ ℰ₂ : Set (Set (ℝ × ℝ × ℝ))}

/-- **Isotopies of two boxes**, one on top of the other, are one isotopy of the common box. -/
theorem exists_isSupportedFamily_stack {w h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    {Θ₁ Θ₂ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (H₁ : IsSupportedFamily (openBox w h₁) Θ₁)
    (H₂ : IsSupportedFamily (openBox w h₂) Θ₂) :
    ∃ Θ, IsSupportedFamily (openBox w (h₁ + h₂)) Θ ∧
      (∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ≤ h₁ → pushPair (Θ 1) q = pushPair (Θ₁ 1) q) ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), 0 ≤ q.1.2.2 →
        pushPair (Θ 1) (q.1 + (0, 0, h₁), q.2) =
          ((pushPair (Θ₂ 1) q).1 + (0, 0, h₁), (pushPair (Θ₂ 1) q).2) := by
  set v : ℝ × ℝ × ℝ := (0, 0, h₁) with hv
  have H₂' := H₂.conj_add v
  have key : ∀ {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)), f =ᶠ[𝓝 q.1] g →
      pushPair f q = pushPair g q := fun q h => by
    rw [pushPair, pushPair, h.eq_of_nhds, h.fderiv_eq]
  refine ⟨fun t p => Θ₂ t (Θ₁ t p - v) + v, (H₂'.mono ?_).comp (H₁.mono fun p hp =>
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.trans (by linarith)⟩),
    fun q hq => key q ?_, fun q hq => ?_⟩
  · rintro _ ⟨p, ⟨p1, p2, p3, p4, p5, p6⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hv, Prod.fst_add, Prod.snd_add] <;> linarith
  · have h1 : (Θ₁ 1 q.1).2.2 ≤ h₁ := by
      by_cases h : q.1 ∈ openBox w h₁
      · exact (H₁.mapsTo 1 h).2.2.2.2.2.le
      · rwa [H₁.eq_of_notMem 1 h]
    refine ((H₁.contDiff 1).continuous.tendsto q.1).eventually (H₂'.eventually_eq 1 ?_)
    rintro ⟨p, hp, e⟩
    have h2 : (p + v).2.2 = p.2.2 + h₁ := rfl
    rw [show p + v = Θ₁ 1 q.1 from e] at h2
    linarith [hp.2.2.2.2.1]
  · have h1 : (fun p => Θ₂ 1 (Θ₁ 1 p - v) + v) =ᶠ[𝓝 (q.1 + v)] fun p => Θ₂ 1 (p - v) + v := by
      filter_upwards [H₁.eventually_eq 1 (x := q.1 + v) fun h => by
        have h2 : (q.1 + v).2.2 = q.1.2.2 + h₁ := rfl
        linarith [h.2.2.2.2.2]] with p hp
      rw [hp]
    rw [key _ h1]
    refine Prod.ext (by simp [pushPair]) ?_
    show fderiv ℝ (fun p => Θ₂ 1 (p - v) + v) (q.1 + v) q.2 = fderiv ℝ (Θ₂ 1) q.1 q.2
    rw [fderiv_add_const, fderiv_comp_sub, add_sub_cancel_right]

variable {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂} {T : FramedTangleB a c}
  {K₁ : FramedTangleB b₁ d₁} {K₂ : FramedTangleB b₂ d₂} {K : FramedTangleB b d}

theorem snd_snd_mem_Icc_of_mem_halfPlanes {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ halfPlanes T) : q.1.2.2 ∈ Icc 0 T.height := by
  obtain ⟨ν, v, hν, -⟩ := hq
  exact T.snd_snd_mem_Icc_of_mem_framing (q := (q.1, ν)) hν

/-- The half planes of a product of framed tangles are those of its factors. -/
theorem halfPlanes_of_isProduct (h : T₂.IsProduct T₁ T) :
    halfPlanes T = halfPlanes T₁ ∪ (fun q => (q.1 + (0, 0, T₁.height), q.2)) '' halfPlanes T₂ := by
  have hf := h.2
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro q ⟨ν, v, hν, hv, s, r, hs, e⟩
    rw [hf] at hν
    obtain hν | ⟨q', hq', e'⟩ := hν
    · exact Or.inl ⟨ν, v, hν, (h.1.mem_orientedCarrier_iff_of_le
        (T₁.snd_snd_mem_Icc_of_mem_framing hν).2).1 hv, s, r, hs, e⟩
    · obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
      rw [← e1, h.1.add_mem_orientedCarrier_iff (T₂.snd_snd_mem_Icc_of_mem_framing hq').1] at hv
      exact Or.inr ⟨(q'.1, q.2), ⟨q'.2, v, hq', hv, s, r, hs, e⟩, Prod.ext e1 rfl⟩
  · rintro q ⟨ν, v, hν, hv, s, r, hs, e⟩
    exact ⟨ν, v, hf ▸ Or.inl hν, (h.1.mem_orientedCarrier_iff_of_le
      (T₁.snd_snd_mem_Icc_of_mem_framing hν).2).2 hv, s, r, hs, e⟩
  · rintro _ ⟨q, ⟨ν, v, hν, hv, s, r, hs, e⟩, rfl⟩
    exact ⟨ν, v, hf ▸ Or.inr ⟨_, hν, rfl⟩, (h.1.add_mem_orientedCarrier_iff
      (T₂.snd_snd_mem_Icc_of_mem_framing hν).1).2 hv, s, r, hs, e⟩

/-- Isotopies of two boxes that carry two framed tangles with disks to others carry a product of the
framed tangles to every product of the others. -/
theorem IsMoved.stack (h₁ : IsMoved T₁ 𝒟₁ K₁ ℰ₁) (h₂ : IsMoved T₂ 𝒟₂ K₂ ℰ₂)
    (h : T₂.IsProduct T₁ T) (h' : K₂.IsProduct K₁ K) (hd₁ : ∀ Δ ∈ 𝒟₁, ∀ p ∈ Δ, p.2.2 ≤ T₁.height)
    (hd₂ : ∀ Δ ∈ 𝒟₂, ∀ p ∈ Δ, 0 ≤ p.2.2) :
    IsMoved T (𝒟₁ ∪ ((· + (0, 0, T₁.height)) '' ·) '' 𝒟₂) K
      (ℰ₁ ∪ ((· + (0, 0, T₁.height)) '' ·) '' ℰ₂) := by
  obtain ⟨w₁, k₁, Θ₁, hΘ₁, o₁, p₁, rfl⟩ := h₁
  obtain ⟨w₂, k₂, Θ₂, hΘ₂, o₂, p₂, rfl⟩ := h₂
  rw [h.1.1] at hΘ₂
  obtain ⟨Θ, hΘ, hlow, hup⟩ :=
    exists_isSupportedFamily_stack T₁.height_pos T₂.height_pos hΘ₁ hΘ₂
  have key : ∀ {S₁ S₂ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}, (∀ q ∈ S₁, q.1.2.2 ≤ T₁.height) →
      (∀ q ∈ S₂, 0 ≤ q.1.2.2) →
      pushPair (Θ 1) '' (S₁ ∪ (fun q => (q.1 + (0, 0, T₁.height), q.2)) '' S₂) =
        pushPair (Θ₁ 1) '' S₁ ∪
          (fun q => (q.1 + (0, 0, T₁.height), q.2)) '' (pushPair (Θ₂ 1) '' S₂) :=
    fun {S₁ S₂} hS₁ hS₂ => by
      rw [image_union, image_image, image_image]
      exact congrArg₂ _ (image_congr fun q hq => hlow q (hS₁ q hq))
        (image_congr fun q hq => hup q (hS₂ q hq))
  refine ⟨?_, ?_, Θ, ?_, ?_, ?_, ?_⟩
  · rw [h'.1.2.1, h.1.2.1, w₁]
  · rw [h'.1.2.2.1, h.1.2.2.1, k₁, k₂]
  · rwa [h.1.2.1, h.1.2.2.1, add_comm]
  · rw [h.1.2.2.2.2, h'.1.2.2.2.2, k₁, ← o₁, ← o₂]
    exact key (fun q hq => (T₁.snd_snd_mem_Icc_of_mem_orientedCarrier hq).2)
      fun q hq => (T₂.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1
  · rw [halfPlanes_of_isProduct h, halfPlanes_of_isProduct h', k₁, ← p₁, ← p₂]
    exact key (fun q hq => (snd_snd_mem_Icc_of_mem_halfPlanes hq).2)
      fun q hq => (snd_snd_mem_Icc_of_mem_halfPlanes hq).1
  · rw [image_union, image_image, image_image]
    refine congrArg₂ _ (image_congr fun Δ hΔ => ?_) (image_congr fun Δ hΔ => ?_)
    · exact image_congr fun p hp => congrArg Prod.fst (hlow (p, 0) (hd₁ Δ hΔ p hp))
    · rw [image_image, image_image]
      exact image_congr fun p hp => congrArg Prod.fst (hup (p, 0) (hd₂ Δ hΔ p hp))

/-- An isotopy of the box does not move the points on its faces. -/
theorem IsMoved.mem_orientedCarrier_iff (h : IsMoved T₁ 𝒟₁ K₁ ℰ₁) {p : ℝ × ℝ × ℝ}
    (hp : p ∉ openBox T₁.width T₁.height) (v : ℝ × ℝ × ℝ) :
    (p, v) ∈ K₁.orientedCarrier ↔ (p, v) ∈ T₁.orientedCarrier := by
  obtain ⟨-, -, Θ, hΘ, ho, -⟩ := h
  have key : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∉ openBox T₁.width T₁.height →
      pushPair (Θ 1) q = q := fun q hq => by
    have hq' : Θ 1 =ᶠ[𝓝 q.1] id := hΘ.eventually_eq 1 hq
    rw [pushPair, hq'.eq_of_nhds, hq'.fderiv_eq]
    simp
  rw [← ho]
  refine ⟨fun ⟨q, hq, e⟩ => ?_, fun h => ⟨_, h, key _ hp⟩⟩
  have hq1 : Θ 1 q.1 = p := congrArg Prod.fst e
  rw [key q fun h => hp (hq1 ▸ hΘ.mapsTo 1 h)] at e
  exact e ▸ hq

/-- The parametrisation of the image does not matter. -/
theorem IsMoved.of_isReparam {b d : ℕ} {K K' : FramedTangleB b d} (h : IsMoved T 𝒟₁ K ℰ₁)
    (hK : K.IsReparam K') : IsMoved T 𝒟₁ K' ℰ₁ := by
  have ho := hK.toTangleB.orientedCarrier_eq
  have hp : halfPlanes K = halfPlanes K' := by
    unfold halfPlanes
    rw [ho, hK.framing_eq]
  rwa [IsMoved, ← hK.toTangleB.width_eq, ← hK.toTangleB.height_eq, ho, ← hp]

/-- **Products of moved tangles are moved.**  Isotopies of two boxes carry framed tangles with disks
to Kirby tangles with vertical ends.  After a change of their parametrisations these have a product,
and an isotopy carries every product of the framed tangles to it. -/
theorem exists_isMoved_stack {m₁ m₂ : ℕ} {K₁ : KirbyTangle b₁ d₁ m₁} {K₂ : KirbyTangle b₂ d₂ m₂}
    (hv₁ : K₁.toTangleB.HasVerticalEnds) (hv₂ : K₂.toTangleB.HasVerticalEnds)
    (hm₁ : IsMoved T₁ 𝒟₁ K₁.toFramedTangleB (range fun i => K₁.disk i '' closedBall 0 1))
    (hm₂ : IsMoved T₂ 𝒟₂ K₂.toFramedTangleB (range fun i => K₂.disk i '' closedBall 0 1))
    (h : T₂.IsProduct T₁ T) :
    ∃ (S₁ : FramedTangleB b₁ d₁) (S₂ : FramedTangleB b₂ d₂) (h₁ : K₁.toFramedTangleB.IsReparam S₁)
      (h₂ : K₂.toFramedTangleB.IsReparam S₂) (b d : ℕ) (S : FramedTangleB b d)
      (hP : (K₂.reparam h₂).toFramedTangleB.IsProduct (K₁.reparam h₁).toFramedTangleB S),
      S.toTangleB.HasVerticalEnds ∧ IsMoved T (𝒟₁ ∪ ((· + (0, 0, T₁.height)) '' ·) '' 𝒟₂) S
        (range fun i => (KirbyTangle.stack hP).disk i '' closedBall 0 1) := by
  -- both are reparametrised so that their ends are straight
  obtain ⟨S₁, hS₁, hs₁, hvS₁, hbS₁, -⟩ :=
    K₁.exists_isReparam_hasStraightEnds hv₁ K₁.isBlackboard.hasBlackboardEnds
  obtain ⟨S₂, hS₂, hs₂, hvS₂, hbS₂, -⟩ :=
    K₂.exists_isReparam_hasStraightEnds hv₂ K₂.isBlackboard.hasBlackboardEnds
  have hm₁' := hm₁.of_isReparam hS₁
  have hm₂' := hm₂.of_isReparam hS₂
  have hh : S₁.height = T₁.height := hm₁'.2.1
  -- their ends match, as those of the given tangles do
  have hends : ∀ x v, ((x, 0, 0), v) ∈ S₂.orientedCarrier ↔
      ((x, 0, S₁.height), v) ∈ S₁.orientedCarrier := fun x v => by
    rw [hm₂'.mem_orientedCarrier_iff fun h => h.2.2.2.2.1.ne rfl, hh,
      hm₁'.mem_orientedCarrier_iff fun h => h.2.2.2.2.2.ne rfl]
    exact h.1.2.2.2.1 x v
  obtain ⟨b, d, S, -, -, hP⟩ := FramedTangleB.exists_isProduct
    (hm₂'.1.trans (h.1.1.trans hm₁'.1.symm)) hends hs₂ hs₁ hbS₂ hbS₁
  have hP' : (K₂.reparam hS₂).toFramedTangleB.IsProduct (K₁.reparam hS₁).toFramedTangleB S := hP
  refine ⟨S₁, S₂, hS₁, hS₂, b, d, S, hP', hP.1.hasVerticalEnds hvS₂ hvS₁, ?_⟩
  -- disks that are carried into the open box lie in it
  have hdisk : ∀ {a₀ c₀ m b₀ d₀ : ℕ} {L : KirbyTangle a₀ c₀ m} {T₀ : FramedTangleB b₀ d₀}
      {𝒟 : Set (Set (ℝ × ℝ × ℝ))}, IsMoved T₀ 𝒟 L.toFramedTangleB
        (range fun i => L.disk i '' closedBall 0 1) → ∀ Δ ∈ 𝒟, Δ ⊆ openBox T₀.width T₀.height := by
    rintro a₀ c₀ m b₀ d₀ L T₀ 𝒟 ⟨hw, hh, Θ, hΘ, -, -, e⟩ Δ hΔ p hp
    obtain ⟨i, hi⟩ := e.subset (mem_image_of_mem _ hΔ)
    obtain ⟨w, hw', e'⟩ := hi.symm.subset (mem_image_of_mem _ hp)
    rw [← hΘ.mem_iff 1, ← e', ← hw, ← hh]
    exact (L.areSpanningDisks.2.2.1 i w hw').2
  have hK : (K₁.reparam hS₁).height = T₁.height := hh
  rw [KirbyTangle.range_image_disk_stack, hK]
  exact hm₁'.stack hm₂' h hP (fun Δ hΔ p hp => (hdisk hm₁ Δ hΔ hp).2.2.2.2.2.le)
    fun Δ hΔ p hp => (hdisk hm₂ Δ hΔ hp).2.2.2.2.1.le

/-- **Products of drawable tangles are drawable.** -/
theorem IsDrawable.stack (h₁ : IsDrawable T₁ 𝒟₁) (h₂ : IsDrawable T₂ 𝒟₂) (h : T₂.IsProduct T₁ T) :
    IsDrawable T (𝒟₁ ∪ ((· + (0, 0, T₁.height)) '' ·) '' 𝒟₂) := by
  obtain ⟨p, q, D₁, _, _, m₁, K₁, hK₁, hv₁, hm₁⟩ := h₁
  obtain ⟨r, s, D₂, _, _, m₂, K₂, hK₂, hv₂, hm₂⟩ := h₂
  obtain ⟨S₁, S₂, hS₁, hS₂, a', c', S, hP, hv, hm⟩ := exists_isMoved_stack hv₁ hv₂ hm₁ hm₂ h
  have i₁ : K₁.IsPlanarIsotopic (K₁.reparam hS₁) :=
    isPlanarIsotopic_of_isReparam (hasRegularProjection_of_draws hK₁) (isRescaling_refl K₁) hS₁ rfl
  have i₂ : K₂.IsPlanarIsotopic (K₂.reparam hS₂) :=
    isPlanarIsotopic_of_isReparam (hasRegularProjection_of_draws hK₂) (isRescaling_refl K₂) hS₂ rfl
  have hd := KirbyTangle.range_disk_stack hP
  -- the numbers of strands between the diagrams agree
  obtain rfl : q = r := by
    rw [← (hK₁.planarIsotopy i₁).length_botWord_topWord.2,
      ← (hK₂.planarIsotopy i₂).length_botWord_topWord.1]
    exact congrArg _ hP.1.botWord_eq_topWord.symm
  exact ⟨p, s, D₁.comp D₂, a', c', _, KirbyTangle.stack hP, (hK₁.planarIsotopy i₁).comp
    (hK₂.planarIsotopy i₂) hP.1 hd (hasRegularProjection_of_isProduct
      (hasRegularProjection_of_isPlanarIsotopic i₁) (hasRegularProjection_of_isPlanarIsotopic i₂)
      hP.1 hd), hv, hm⟩

end Kirby

end
