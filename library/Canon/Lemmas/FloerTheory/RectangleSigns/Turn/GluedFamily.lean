/-
Coordinates of open pieces glued to an orientation of a one-manifold.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.TurnedEnds
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds

/-!
# Glued families of coordinates

Coordinates of an open piece, times a sign, are coordinates of the whole space.  Two orienting
families of open pieces that cover the space, and whose coordinates run together near the common
points up to the sign of the second, glue to an orienting family of the space.  A homeomorphism
carries a family to its image up to any sign, and to any family whose coordinates run with it.

## Main definitions

* `FloerTheory.RectangleSigns.pushCoordinates`: the coordinates of a piece in the space.
* `FloerTheory.RectangleSigns.RunTogether`: coordinates of two families that run together.

## Main results

* `FloerTheory.RectangleSigns.runTogether_push_of_pair`: one pair decides at each point.
* `FloerTheory.RectangleSigns.isOrientingFamily_glue`: the glued family.
* `FloerTheory.RectangleSigns.carriesCoordinates_push`: homeomorphisms carry families.
-/

open Set Filter Topology FloerAnalysis
open FloerTheory.SignedRectangles (CarriesCoordinates)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {A A' B B' : Type*}

/-- The coordinates `C` of a piece of `B` in `B`, times the sign `ε`. -/
def pushCoordinates (ι : A → B) (ε : ℤ) (C : Set (Set A × (A → ℝ))) : Set (Set B × (B → ℝ)) :=
  (fun c : Set A × (A → ℝ) => (ι '' c.1, fun b => (ε : ℝ) * Function.extend ι c.2 0 b)) '' C

variable [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B']

/-- Near each common point the coordinates of `D` order the points as `ε` times those of `C`. -/
def RunTogether (ε : ℤ) (C D : Set (Set B × (B → ℝ))) : Prop :=
  ∀ p, ∀ c ∈ C, ∀ d ∈ D, p ∈ c.1 → p ∈ d.1 → ∃ V ∈ 𝓝 p, ∀ a ∈ V, ∀ b ∈ V,
    d.2 a < d.2 b ↔ (ε : ℝ) * c.2 a < (ε : ℝ) * c.2 b

variable {ι : A → B} {κ : A' → B} {ε : ℤ} {C : Set (Set A × (A → ℝ))}
  {D : Set (Set A' × (A' → ℝ))}

omit [TopologicalSpace A] [TopologicalSpace B] in
/-- The values of a pushed coordinate on the piece. -/
theorem push_apply (hι : Function.Injective ι) (f : A → ℝ) (a : A) :
    (ε : ℝ) * Function.extend ι f 0 (ι a) = ε * f a := by
  rw [hι.extend_apply]

/-- Coordinates of one orienting family of a piece run together in the space. -/
theorem runTogether_push_self (hι : IsOpenEmbedding ι) (hC : GLUB.IsOrientingFamily C) (ε : ℤ) :
    RunTogether 1 (pushCoordinates ι ε C) (pushCoordinates ι ε C) := by
  rintro p _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ ⟨u, hu, rfl⟩ ⟨u', hu', he⟩
  obtain rfl := hι.injective he
  obtain ⟨V, hV, hord⟩ := hC.agree c hc d hd u' ⟨hu, hu'⟩
  refine ⟨ι '' V, hι.isOpenMap.image_mem_nhds hV, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  simp only [push_apply hι.injective, Int.cast_one, one_mul]
  rcases lt_trichotomy (ε : ℝ) 0 with h | h | h
  · rw [mul_lt_mul_left_of_neg h, mul_lt_mul_left_of_neg h]
    exact (hord b hb a ha).symm
  · simp [h]
  · rw [mul_lt_mul_iff_right₀ h, mul_lt_mul_iff_right₀ h]
    exact (hord a ha b hb).symm

/-- **One pair decides**: orienting families of two pieces run together up to `ε` if near each
common point one coordinate of each does. -/
theorem runTogether_push_of_pair (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hC : GLUB.IsOrientingFamily C) (hD : GLUB.IsOrientingFamily D)
    (h : ∀ u v, ι u = κ v → ∃ c ∈ C, ∃ d ∈ D, u ∈ c.1 ∧ v ∈ d.1 ∧ ∃ V ∈ 𝓝 u,
      ∀ a ∈ V, ∀ b ∈ V, ∀ a' b', ι a = κ a' → ι b = κ b' →
        (d.2 a' < d.2 b' ↔ (ε : ℝ) * c.2 a < (ε : ℝ) * c.2 b)) :
    RunTogether ε (pushCoordinates ι 1 C) (pushCoordinates κ 1 D) := by
  rintro _ _ ⟨c', hc', rfl⟩ _ ⟨d', hd', rfl⟩ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  obtain ⟨c, hc, d, hd, huc, hvd, V, hV, hord⟩ := h u v he.symm
  obtain ⟨V₀, hV₀, hcc⟩ := hC.agree c hc c' hc' u ⟨huc, hu⟩
  obtain ⟨V₁, hV₁, hdd⟩ := hD.agree d hd d' hd' v ⟨hvd, hv⟩
  refine ⟨ι '' (V ∩ V₀) ∩ κ '' V₁, inter_mem (hι.isOpenMap.image_mem_nhds (inter_mem hV hV₀))
    (he ▸ hκ.isOpenMap.image_mem_nhds hV₁), ?_⟩
  rintro _ ⟨⟨a, ⟨ha, ha₀⟩, rfl⟩, a', ha', ea⟩ _ ⟨⟨b, ⟨hb, hb₀⟩, rfl⟩, b', hb', eb⟩
  simp only [Int.cast_one, one_mul, hι.injective.extend_apply]
  rw [← ea, ← eb, hκ.injective.extend_apply, hκ.injective.extend_apply, ← hdd a' ha' b' hb',
    hord a ha b hb a' b' ea.symm eb.symm]
  rcases lt_trichotomy (ε : ℝ) 0 with h | h | h
  · rw [mul_lt_mul_left_of_neg h, mul_lt_mul_left_of_neg h]
    exact hcc b hb₀ a ha₀
  · simp [h]
  · rw [mul_lt_mul_iff_right₀ h, mul_lt_mul_iff_right₀ h]
    exact hcc a ha₀ b hb₀

/-- The pushed coordinates are continuous and injective on open sets. -/
theorem isCoordinate_push (hε : (ε : ℝ) ≠ 0) (hι : IsOpenEmbedding ι)
    (hC : GLUB.IsOrientingFamily C) :
    ∀ c ∈ pushCoordinates ι ε C, IsOpen c.1 ∧ ContinuousOn c.2 c.1 ∧ InjOn c.2 c.1 := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨hι.isOpenMap _ (hC.isOpen c hc), ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine (continuousWithinAt_const).mul ?_
    refine ContinuousAt.continuousWithinAt (hι.continuousAt_iff.1 ?_)
    simp only [Function.comp_def, hι.injective.extend_apply]
    exact (hC.continuousOn c hc).continuousAt ((hC.isOpen c hc).mem_nhds ha)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    simp only [hι.injective.extend_apply] at e
    exact congrArg ι (hC.injOn c hc ha hb (mul_left_cancel₀ hε e))

/-- **The glued family** of two pieces that cover the space. -/
theorem isOrientingFamily_glue (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hC : GLUB.IsOrientingFamily C) (hD : GLUB.IsOrientingFamily D) (hε : ε = 1 ∨ ε = -1)
    (hcover : ∀ b, b ∈ range ι ∨ b ∈ range κ)
    (h : RunTogether ε (pushCoordinates ι 1 C) (pushCoordinates κ 1 D)) :
    GLUB.IsOrientingFamily (pushCoordinates ι 1 C ∪ pushCoordinates κ ε D) := by
  have hε0 : (ε : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hall : ∀ c ∈ pushCoordinates ι 1 C ∪ pushCoordinates κ ε D,
      IsOpen c.1 ∧ ContinuousOn c.2 c.1 ∧ InjOn c.2 c.1 := fun c hc =>
    hc.elim (isCoordinate_push (by norm_num) hι hC c) (isCoordinate_push hε0 hκ hD c)
  have hmix : ∀ c ∈ pushCoordinates ι 1 C, ∀ d ∈ pushCoordinates κ ε D, ∀ p, p ∈ c.1 → p ∈ d.1 →
      ∃ V ∈ 𝓝 p, ∀ a ∈ V, ∀ b ∈ V, c.2 a < c.2 b ↔ d.2 a < d.2 b := by
    rintro c hc _ ⟨d, hd, rfl⟩ p hp hp'
    obtain ⟨V, hV, hord⟩ := h p c hc _ ⟨d, hd, rfl⟩ hp hp'
    refine ⟨V, hV, fun a ha b hb => ?_⟩
    have h1 := hord a ha b hb
    have h2 := hord b hb a ha
    simp only [Int.cast_one, one_mul] at h1 h2 ⊢
    rcases hε with rfl | rfl
    · simpa using h1.symm
    · push_cast at h1 h2 ⊢
      simp only [neg_one_mul, neg_lt_neg_iff] at h1 h2 ⊢
      exact h2.symm
  refine ⟨fun c hc => (hall c hc).1, fun c hc => (hall c hc).2.1, fun c hc => (hall c hc).2.2,
    fun b => ?_, ?_⟩
  · rcases hcover b with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨c, hc, ha⟩ := hC.exists_mem a
      exact ⟨_, Or.inl ⟨c, hc, rfl⟩, a, ha, rfl⟩
    · obtain ⟨c, hc, ha⟩ := hD.exists_mem a
      exact ⟨_, Or.inr ⟨c, hc, rfl⟩, a, ha, rfl⟩
  · rintro c (hc | hc) c' (hc' | hc') p ⟨hp, hp'⟩
    · obtain ⟨V, hV, hord⟩ := runTogether_push_self hι hC 1 p c hc c' hc' hp hp'
      exact ⟨V, hV, fun a ha b hb => by simpa using (hord a ha b hb).symm⟩
    · exact hmix c hc c' hc' p hp hp'
    · obtain ⟨V, hV, hord⟩ := hmix c' hc' c hc p hp' hp
      exact ⟨V, hV, fun a ha b hb => (hord a ha b hb).symm⟩
    · obtain ⟨V, hV, hord⟩ := runTogether_push_self hκ hD ε p c hc c' hc' hp hp'
      exact ⟨V, hV, fun a ha b hb => by simpa using (hord a ha b hb).symm⟩

variable {E : Set (Set B × (B → ℝ))}

/-- **A homeomorphism carries coordinates** to their images up to any sign. -/
theorem carriesCoordinates_push (f : B ≃ₜ B') :
    CarriesCoordinates f E (pushCoordinates f ε E) ε := by
  rintro u _ ⟨c, hc, rfl⟩ ⟨u', hu', he⟩
  obtain rfl := f.injective he
  refine ⟨c, hc, hu', univ, univ_mem, fun a _ b _ hab => ?_⟩
  simpa [push_apply f.injective] using hab

omit [TopologicalSpace B'] in
/-- Coordinates carried to two families are carried to their union. -/
theorem carriesCoordinates_union {f : B → B'} {E₁ E₂ : Set (Set B' × (B' → ℝ))}
    (h₁ : CarriesCoordinates f E E₁ ε) (h₂ : CarriesCoordinates f E E₂ ε) :
    CarriesCoordinates f E (E₁ ∪ E₂) ε := fun u c' hc' hu =>
  hc'.elim (fun h => h₁ u c' h hu) fun h => h₂ u c' h hu

omit [TopologicalSpace B'] in
/-- More coordinates carry as well. -/
theorem carriesCoordinates_mono {f : B → B'} {E' : Set (Set B × (B → ℝ))}
    {E₁ : Set (Set B' × (B' → ℝ))} (h : CarriesCoordinates f E E₁ ε) (hE : E ⊆ E') :
    CarriesCoordinates f E' E₁ ε := fun u c' hc' hu =>
  (h u c' hc' hu).imp fun _ hc => ⟨hE hc.1, hc.2⟩

omit [TopologicalSpace A] in
/-- **A homeomorphism carries pushed coordinates of a piece** to those of the piece. -/
theorem carriesCoordinates_piece (f : B ≃ₜ B') {ι : A → B'} (hι : Function.Injective ι)
    (hε : ε = 1 ∨ ε = -1) :
    CarriesCoordinates f (pushCoordinates (fun a => f.symm (ι a)) ε C) (pushCoordinates ι 1 C)
      ε := by
  rintro u _ ⟨c, hc, rfl⟩ ⟨a, ha, he⟩
  have hj : Function.Injective fun a => f.symm (ι a) := f.symm.injective.comp hι
  have hu : f.symm (ι a) = u := by rw [he, f.symm_apply_apply]
  have hext : ∀ w, Function.extend (fun a => f.symm (ι a)) c.2 0 w =
      Function.extend ι c.2 0 (f w) := fun w => by
    by_cases hw : ∃ a, ι a = f w
    · obtain ⟨a, hw⟩ := hw
      rw [← hw, hι.extend_apply, show w = f.symm (ι a) by rw [hw, f.symm_apply_apply],
        hj.extend_apply (e' := (0 : B → ℝ))]
    · rw [Function.extend_apply' _ _ _ hw, Function.extend_apply']
      · rfl
      · rintro ⟨a, rfl⟩
        exact hw ⟨a, (f.apply_symm_apply _).symm⟩
  refine ⟨_, ⟨c, hc, rfl⟩, ⟨a, ha, hu⟩, univ, univ_mem, fun v _ w _ hvw => ?_⟩
  simp only [Int.cast_one, one_mul] at hvw
  simp only [hext, ← mul_assoc]
  rcases hε with rfl | rfl <;> simpa using hvw

omit [TopologicalSpace A] in
/-- **Coordinates carried twice**: pushed coordinates are carried to a family whose coordinates,
pulled back, run with them. -/
theorem carriesCoordinates_of_runTogether {A₀ : Type*} [TopologicalSpace A₀] (g : A₀ ≃ₜ B)
    (f : B ≃ₜ B') {E₀ : Set (Set A₀ × (A₀ → ℝ))} {ι : A → B'} (hι : Function.Injective ι)
    {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hcover : ∀ u a, ι a = f (g u) → ∃ c ∈ E₀, u ∈ c.1)
    (h : RunTogether ε E₀ (pushCoordinates (fun a => g.symm (f.symm (ι a))) 1 C)) :
    CarriesCoordinates f (pushCoordinates g η E₀) (pushCoordinates ι 1 C) (η * ε) := by
  rintro u _ ⟨d, hd, rfl⟩ ⟨a, ha, he⟩
  set j := fun a => g.symm (f.symm (ι a))
  have hj : Function.Injective j := g.symm.injective.comp (f.symm.injective.comp hι)
  have hu : j a = g.symm u := by simp [j, he]
  obtain ⟨c, hc, huc⟩ := hcover (g.symm u) a (by simp [he])
  obtain ⟨V, hV, hord⟩ := h (g.symm u) c hc _ ⟨d, hd, rfl⟩ huc ⟨a, ha, hu⟩
  have hext : ∀ w, Function.extend ι d.2 0 (f w) = Function.extend j d.2 0 (g.symm w) := fun w => by
    by_cases hw : ∃ a, ι a = f w
    · obtain ⟨a, hw⟩ := hw
      rw [← hw, hι.extend_apply, show g.symm w = j a by simp [j, hw], hj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hw, Function.extend_apply']
      · rfl
      · rintro ⟨a, ha⟩
        exact hw ⟨a, f.symm.injective ((g.symm.injective ha).trans (f.symm_apply_apply w).symm)⟩
  refine ⟨_, ⟨c, hc, rfl⟩, ⟨_, huc, g.apply_symm_apply u⟩, g.symm ⁻¹' V,
    g.symm.continuous.continuousAt.preimage_mem_nhds hV, fun v hv w hw hvw => ?_⟩
  have hg : ∀ x, Function.extend g c.2 0 x = c.2 (g.symm x) := fun x => by
    conv_lhs => rw [← g.apply_symm_apply x]
    exact g.injective.extend_apply _ _ _
  simp only [Int.cast_one, one_mul, hext] at hvw
  have key := (hord _ hv _ hw).1 (by simpa using hvw)
  simp only [hg]
  rcases hη with rfl | rfl <;> simpa using key

end FloerTheory.RectangleSigns

end
