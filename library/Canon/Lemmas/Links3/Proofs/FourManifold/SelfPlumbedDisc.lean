import Canon.Lemmas.DiscEmbedding.HandleModel.KinkEmbedding
import Canon.Published3.DiscEmbedding.KinkyHandle

/-!
# Standard self-plumbed discs are kinky handles

In the proof of the disc embedding theorem a standard self-plumbed disc is a map of the product of
the disc of radius `6` and the unit disc. It is plumbed at the unit discs about `-4` and `4`. After
a change of scale it is a kinky handle with one kink.

## Main results

* `Published3.Links.SelfPlumbedDisc.isPlumbed_iff`: the coincidences of a standard self-plumbed disc
  are those of the official plumbing of the discs of radius `1 / 6` about `-2 / 3` and `2 / 3`.
* `Published3.Links.SelfPlumbedDisc.isKinkyHandle`: a standard self-plumbed disc is a kinky handle.
-/

open Metric DiscEmbedding DiscEmbedding.StageHandle

namespace Published3.Links.SelfPlumbedDisc

/-- The change of scale from the handle `D² × D²` to the one with a base disc of radius `6`. -/
noncomputable def scale (p : ℂ × ℂ) : ℂ × ℂ := (6 * p.1, p.2)

/-- The change of scale is injective. -/
theorem scale_injective : Function.Injective scale := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (mul_left_cancel₀ (by norm_num) h1) h2

/-- The change of scale takes the handle to the larger one. -/
theorem image_scale :
    scale '' closedBall 0 1 = closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 := by
  ext p
  simp only [Set.mem_image, Set.mem_prod, mem_closedBall_zero_iff, norm_prod_le_iff]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, h2⟩
    rw [scale, norm_mul, Complex.norm_ofNat]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨(p.1 / 6, p.2), ⟨?_, h2⟩, Prod.ext (mul_div_cancel₀ _ (by norm_num)) rfl⟩
    rw [norm_div, Complex.norm_ofNat]
    linarith

/-- The points that are glued in a standard self-plumbed disc are glued by the official plumbing. -/
theorem isPlumbedPair_iff {n : ℤ} {p q : ℂ × ℂ} :
    IsPlumbedPair (decide (n = -1)) (-2 / 3) (2 / 3) (1 / 6) p q ↔
      ∃ a : ℂ × ℂ, ‖a.1‖ ≤ 1 ∧ ‖a.2‖ ≤ 1 ∧ scale p = (-4 + a.1, a.2) ∧ scale q = plumbMate n a := by
  have hswap (a : ℂ × ℂ) : plumbingSwap (decide (n = -1)) a =
      (sheetFlip (decide (n = -1)) a.2, sheetFlip (decide (n = -1)) a.1) := by
    by_cases h : n = -1 <;> simp [plumbingSwap, sheetFlip, h, Prod.ext_iff]
  have hscale {c d z w : ℂ} {p : ℂ × ℂ} (h : 6 * c = d) :
      p = (c + (1 / 6 : ℝ) * z, w) ↔ scale p = (d + z, w) := by
    have e : scale (c + (1 / 6 : ℝ) * z, w) = (d + z, w) :=
      Prod.ext (by rw [← h, scale]; push_cast; ring) rfl
    rw [← e, scale_injective.eq_iff]
  refine exists_congr fun a => ?_
  rw [mem_closedBall_zero_iff, norm_prod_le_iff, and_assoc, hswap, hscale (d := -4) (by norm_num),
    hscale (d := 4) (by norm_num)]
  rfl

/-- **Standard self-plumbed discs.** A map of the handle with a base disc of radius `6` is a
standard self-plumbed disc exactly when, after the change of scale, it is continuous on `D² × D²`
and its coincidences are those of the official plumbing of the discs of radius `1 / 6` about
`-2 / 3` and `2 / 3`. -/
theorem isPlumbed_iff {X : Type*} [TopologicalSpace X] {n : ℤ} {K : ℂ × ℂ → X} :
    IsPlumbed n K ↔ ContinuousOn (K ∘ scale) (closedBall 0 1) ∧
      ∀ p ∈ closedBall (0 : ℂ × ℂ) 1, ∀ q ∈ closedBall (0 : ℂ × ℂ) 1,
        (K ∘ scale) p = (K ∘ scale) q ↔
          p = q ∨ IsPlumbedPair (decide (n = -1)) (-2 / 3) (2 / 3) (1 / 6) p q ∨
            IsPlumbedPair (decide (n = -1)) (-2 / 3) (2 / 3) (1 / 6) q p := by
  have hscale : Continuous scale := by
    unfold scale
    fun_prop
  have hmaps : Set.MapsTo scale (closedBall 0 1) (closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1) :=
    image_scale ▸ Set.mapsTo_image _ _
  have hinv (p : ℂ × ℂ) : scale (p.1 / 6, p.2) = p :=
    Prod.ext (mul_div_cancel₀ _ (by norm_num)) rfl
  simp only [isPlumbedPair_iff]
  constructor
  · refine fun h => ⟨h.continuousOn.comp hscale.continuousOn hmaps,
      fun p hp q hq => ⟨fun e => ?_, ?_⟩⟩
    · rcases h.eq_imp _ (hmaps hp) _ (hmaps hq) e with e | ⟨a, h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      exacts [.inl (scale_injective e), .inr (.inl ⟨a, h1, h2, h3, h4⟩),
        .inr (.inr ⟨a, h1, h2, h3, h4⟩)]
    · rintro (rfl | ⟨a, h1, h2, h3, h4⟩ | ⟨a, h1, h2, h3, h4⟩)
      · rfl
      · exact (congrArg K h3).trans ((h.plumbed a h1 h2).trans (congrArg K h4).symm)
      · exact (congrArg K h4).trans ((h.plumbed a h1 h2).symm.trans (congrArg K h3).symm)
  · rintro ⟨hc, h⟩
    refine ⟨?_, fun a h1 h2 => ?_, fun z hz w hw e => ?_⟩
    · refine (hc.comp (f := fun p : ℂ × ℂ => (p.1 / 6, p.2)) (by fun_prop) ?_).congr fun p _ =>
        congrArg K (hinv p).symm
      rw [← image_scale]
      rintro _ ⟨q, hq, rfl⟩
      change ((scale q).1 / 6, (scale q).2) ∈ _
      rwa [scale_injective (hinv (scale q))]
    · have hflip (z : ℂ) : ‖sheetFlip (decide (n = -1)) z‖ = ‖z‖ := by
        by_cases h : n = -1 <;> simp [sheetFlip, h]
      have hm : plumbMate n a ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 := by
        refine ⟨mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_),
          mem_closedBall_zero_iff.2 ((hflip _).trans_le h1)⟩
        rw [hflip, Complex.norm_ofNat]
        linarith
      obtain ⟨p, hp, e1⟩ := image_scale ▸ mem_domain_boxPlace h1 h2
      obtain ⟨q, hq, e2⟩ := image_scale ▸ hm
      exact (congrArg K e1).symm.trans (((h p hp q hq).2 (.inr (.inl ⟨a, h1, h2, e1, e2⟩))).trans
        (congrArg K e2))
    · rw [← image_scale] at hz hw
      obtain ⟨p, hp, rfl⟩ := hz
      obtain ⟨q, hq, rfl⟩ := hw
      rcases (h p hp q hq).1 e with rfl | ⟨a, h1, h2, h3, h4⟩ | ⟨a, h1, h2, h3, h4⟩
      exacts [.inl rfl, .inr ⟨a, h1, h2, .inl ⟨h3, h4⟩⟩, .inr ⟨a, h1, h2, .inr ⟨h3, h4⟩⟩]

/-- The gluing of two boxes does not depend on their order. -/
theorem isPlumbedPair_comm {s : Bool} {a b : ℂ} {r : ℝ} {p q : ℂ × ℂ}
    (h : IsPlumbedPair s a b r p q) : IsPlumbedPair s b a r q p := by
  obtain ⟨z, hz, h1, h2⟩ := h
  refine ⟨plumbingSwap s z, ?_, h2, h1.trans ?_⟩
  · cases s <;> simpa [plumbingSwap, Prod.norm_def, max_comm] using hz
  · cases s <;> simp [plumbingSwap]

/-- **Standard self-plumbed discs are kinky handles.** There is one kink. Its sign is positive for
`n = -1` and negative otherwise. -/
theorem isKinkyHandle {X : Type*} [TopologicalSpace X] {n : ℤ} {K : ℂ × ℂ → X}
    (h : IsPlumbed n K) : IsKinkyHandle (fun _ : Fin 1 => decide (n = -1)) (K ∘ scale) := by
  obtain ⟨hc, hp⟩ := isPlumbed_iff.1 h
  refine ⟨one_pos, hc, fun x => bif x.2 then 2 / 3 else -2 / 3, fun _ => 1 / 6, by norm_num, ?_, ?_,
    fun p hp' q hq => (hp p hp' q hq).trans (or_congr_right ?_)⟩
  · rintro ⟨i, _ | _⟩ <;> refine closedBall_subset_ball' ?_ <;> norm_num [dist_eq_norm]
  · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ hij <;>
      first
      | exact (hij (Prod.ext (Subsingleton.elim i j) rfl)).elim
      | exact closedBall_disjoint_closedBall (by norm_num [dist_eq_norm])
  · rw [Fin.exists_fin_one, Bool.exists_bool]
    exact or_congr_right ⟨isPlumbedPair_comm, isPlumbedPair_comm⟩

end Published3.Links.SelfPlumbedDisc
