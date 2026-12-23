/-
Maps of the strips of rectangles that shift the four ends.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Ends

/-!
# Shifts of the four ends

The four ends of the strip of a rectangle are numbered like the vertices: below, at the origin, at
the height and above, each with a coordinate whose second component tends to `-∞` there.  A shift
by `m` carries each end into the one `m` places on and multiplies abscissas with bounded weighted
derivative into such abscissas.  The turn shifts by one, shifts compose, and in each end a chart
family along a rectangle depends on the abscissa alone.

## Main definitions

* `FloerTheory.RectangleSigns.endPoint`: the coordinates at the ends.
* `FloerTheory.RectangleSigns.IsEndShift`: the shifts.

## Main results

* `FloerTheory.RectangleSigns.isEndShift_turnStrip`: the turn.
* `FloerTheory.RectangleSigns.IsEndShift.comp`: composition.
* `FloerTheory.RectangleSigns.exists_endCurve`: a chart family in the ends.
* `FloerTheory.RectangleSigns.exists_endPoint_lt`: the points outside a compact set.
-/

open Complex Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {h k k₁ k₂ : ℝ} {T T' : ℝ × ℝ → ℝ × ℝ} {m m' : Fin 4}

/-- The coordinate at the end `e` of the strip of a rectangle of height `h`. -/
def endPoint (h : ℝ) (e : Fin 4) (x : ℝ × ℝ) : ℝ × ℝ :=
  ![x, holoMap (cornerMap 0) x, holoMap (cornerMap h) x, (x.1, -x.2)] e

/-- The abscissa at an end is in the unit interval and its derivative is below the weight. -/
theorem endPoint_abscissa (h : ℝ) (e : Fin 4) {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    DifferentiableAt ℝ (fun y => (endPoint h e y).1) x ∧ (endPoint h e x).1 ∈ Icc (0 : ℝ) 1 ∧
      Punctured.scale ({0, h} : Finset ℝ) x * ‖fderiv ℝ (fun y => (endPoint h e y).1) x‖ ≤ 2 := by
  have hf : DifferentiableAt ℝ (Prod.fst : ℝ × ℝ → ℝ) x ∧ x.1 ∈ Icc (0 : ℝ) 1 ∧
      Punctured.scale ({0, h} : Finset ℝ) x * ‖fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) x‖ ≤ 2 :=
    ⟨differentiableAt_fst, (interior_subset hx).1, (mul_le_one₀ (Punctured.scale_spec _ x).2.1
      (norm_nonneg _) (by
        rw [fderiv_fst]
        exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans one_le_two⟩
  have hc : ∀ c ∈ ({0, h} : Finset ℝ), DifferentiableAt ℝ (fun y => (holoMap (cornerMap c) y).1) x ∧
      (holoMap (cornerMap c) x).1 ∈ Icc (0 : ℝ) 1 ∧ Punctured.scale ({0, h} : Finset ℝ) x *
        ‖fderiv ℝ (fun y => (holoMap (cornerMap c) y).1) x‖ ≤ 2 := fun c hc =>
    have h1 := scale_mul_norm_fderiv_cornerMap_fst hc hx
    ⟨h1.1, holoMap_cornerMap_fst_mem c (interior_subset hx), h1.2⟩
  fin_cases e
  · exact hf
  · exact hc 0 (by simp)
  · exact hc h (by simp)
  · exact hf

/-- The coordinate at an end is continuous on the open strip. -/
theorem continuousOn_endPoint (h : ℝ) (e : Fin 4) :
    ContinuousOn (endPoint h e) (interior strip) := by
  have hc : ∀ c : ℝ, ContinuousOn (holoMap (cornerMap c)) (interior strip) :=
    fun c q hq => (hasFDerivAt_holoMap (hasDerivAt_cornerMap (c := c)
      (mem_interior_strip_iff.1 hq))).continuousAt.continuousWithinAt
  fin_cases e
  · exact continuousOn_id
  · exact hc 0
  · exact hc h
  · exact (continuous_fst.prodMk continuous_snd.neg).continuousOn

/-- A map between the strips that shifts the ends by `m`. -/
structure IsEndShift (k k₁ : ℝ) (T : ℝ × ℝ → ℝ × ℝ) (m : Fin 4) : Prop where
  mapsTo : MapsTo T (Punctured.puncturedStrip ({0, k} : Finset ℝ))
    (Punctured.puncturedStrip ({0, k₁} : Finset ℝ))
  mapsTo_interior : MapsTo T (interior strip) (interior strip)
  abscissa : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ interior strip, ∀ f : ℝ × ℝ → ℝ, DifferentiableAt ℝ f (T x) →
    Punctured.scale ({0, k₁} : Finset ℝ) (T x) * ‖fderiv ℝ f (T x)‖ ≤ 2 →
    DifferentiableAt ℝ (fun y => f (T y)) x ∧
      Punctured.scale ({0, k} : Finset ℝ) x * ‖fderiv ℝ (fun y => f (T y)) x‖ ≤ K
  ends : ∀ R : ℝ, ∃ S, R ≤ S ∧ ∀ x ∈ interior strip, ∀ e,
    (endPoint k e x).2 < -S → (endPoint k₁ (e + m) (T x)).2 < -R

/-- **The turn shifts the ends by one.** -/
theorem isEndShift_turnStrip (hk : 0 < k) :
    IsEndShift k (dualHeight k) (holoMap (turnStrip k)) 1 where
  mapsTo := mapsTo_turnStrip_puncturedStrip hk
  mapsTo_interior x hx := by
    rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_turnStrip (mem_interior_strip_iff.1 hx)
  abscissa :=
    let ⟨K, hK2, hK⟩ := exists_scale_mul_norm_fderiv_comp_turn hk
    ⟨K, by linarith, hK⟩
  ends R := by
    obtain ⟨S, hS, hends⟩ := exists_turnStrip_ends hk R
    refine ⟨S, hS, fun x hx e he => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hends x hx
    fin_cases e
    · exact h₂ he
    · exact h₄ he
    · exact neg_lt_neg (h₃ he)
    · exact h₁ (neg_lt_neg_iff.1 he)

/-- **Shifts compose.** -/
theorem IsEndShift.comp (h₁ : IsEndShift k k₁ T m) (h₂ : IsEndShift k₁ k₂ T' m') :
    IsEndShift k k₂ (T' ∘ T) (m + m') where
  mapsTo := h₂.mapsTo.comp h₁.mapsTo
  mapsTo_interior := h₂.mapsTo_interior.comp h₁.mapsTo_interior
  abscissa := by
    obtain ⟨K₁, hK₁, hb₁⟩ := h₁.abscissa
    obtain ⟨K₂, hK₂, hb₂⟩ := h₂.abscissa
    refine ⟨K₁ * K₂ / 2, by positivity, fun x hx f hf hf2 => ?_⟩
    obtain ⟨hd, hb⟩ := hb₂ (T x) (h₁.mapsTo_interior hx) f hf hf2
    obtain ⟨hd', hb'⟩ := hb₁ x hx (fun y => (2 / K₂) * f (T' y)) (hd.const_mul _) (by
      rw [fderiv_const_mul hd, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (div_mul_cancel₀ _ hK₂.ne'))
    have hd'' : DifferentiableAt ℝ (fun y => f (T' (T y))) x :=
      (hd'.const_mul (K₂ / 2)).congr_of_eventuallyEq (Eventually.of_forall fun y => by field_simp)
    refine ⟨hd'', ?_⟩
    rw [fderiv_const_mul hd'', norm_smul, Real.norm_of_nonneg (by positivity),
      mul_left_comm] at hb'
    have h2 := mul_le_mul_of_nonneg_left hb' (show 0 ≤ K₂ / 2 by positivity)
    rw [← mul_assoc, show K₂ / 2 * (2 / K₂) = 1 by field_simp, one_mul] at h2
    exact h2.trans_eq (by ring)
  ends R := by
    obtain ⟨S₂, hS₂, he₂⟩ := h₂.ends R
    obtain ⟨S₁, hS₁, he₁⟩ := h₁.ends S₂
    refine ⟨S₁, hS₂.trans hS₁, fun x hx e he => ?_⟩
    rw [← add_assoc]
    exact he₂ _ (h₁.mapsTo_interior hx) _ (he₁ x hx e he)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {Ta Tb Tc Td : Set X} {x₁ x₂ x₃ x₄ : X} {ρ R : ℝ}

/-- **A chart family in the ends**: beyond a depth it is that on a curve over the abscissa, and
its zero section there is the vertex. -/
theorem exists_endCurve (H : IsRectangleChart Ta Tb Tc Td h x₁ x₂ x₃ x₄ Φ Ψ V W ρ R) :
    ∃ (S : ℝ) (γ : Fin 4 → ℝ → ℝ × ℝ),
      (∀ e, ∀ σ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (γ e) σ ∧ (γ e σ, (0 : Fin d → ℂ)) ∈ V ∧
        Φ (γ e σ, 0) = ![x₁, x₂, x₃, x₄] e) ∧
      ∀ e, ∀ p ∈ interior strip, (endPoint h e p).2 < -S → ∀ w, (p, w) ∈ V →
        (γ e (endPoint h e p).1, w) ∈ V ∧ Φ (p, w) = Φ (γ e (endPoint h e p).1, w) := by
  obtain ⟨R₀, -, hinv⟩ := exists_cornerInv_rectangle (h := h) H.height_pos
  set T₁ := max R R₀ + h + 1 with hT₁
  have hh := H.height_pos
  have hR : R < T₁ := by linarith [le_max_left R R₀]
  have hR₀ : R₀ ≤ T₁ := by linarith [le_max_right R R₀]
  have hT₀ : h < T₁ := by linarith [le_max_left R R₀, H.time_nonneg]
  have hcor : ∀ c ∈ ({0, h} : Finset ℝ), ∀ σ ∈ Icc (0 : ℝ) 1,
      holoMap (cornerInv c) (σ, -T₁) ∈ rectangleStrip h ∧
        holoMap (cornerMap c) (holoMap (cornerInv c) (σ, -T₁)) = (σ, -T₁) ∧
        ContDiffAt ℝ ∞ (fun σ : ℝ => holoMap (cornerInv c) (σ, -T₁)) σ := by
    intro c hc σ hσ
    obtain ⟨⟨a₀, b₀, c₀⟩, ⟨a₁, b₁, c₁⟩⟩ := hinv σ hσ (-T₁) (neg_le_neg hR₀)
    have hl : ContDiffAt ℝ ∞ (fun σ : ℝ => (σ, -T₁)) σ :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨a₀, by rw [← cornerCoordAt_eq, cornerCoordAt_zero, b₀],
        c₀.comp (g := holoMap (cornerInv 0)) σ hl⟩
    · exact ⟨a₁, by rw [← cornerCoordAt_eq, b₁], c₁.comp (g := holoMap (cornerInv c)) σ hl⟩
  have hvert : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, (t < 0 ∨ h < t) →
      ((σ, t) : ℝ × ℝ) ∈ rectangleStrip h := fun σ hσ t ht => mem_rectangleStrip.2
    ⟨hσ, fun _ => ht.elim (fun e => ⟨e.ne, (e.trans hh).ne⟩)
      fun e => ⟨(hh.trans e).ne', e.ne'⟩⟩
  have hint : interior strip ⊆ rectangleStrip h :=
    rectangleStrip_eq h ▸ Punctured.interior_strip_subset
  refine ⟨T₁, fun e σ => ![(σ, -T₁), holoMap (cornerInv 0) (σ, -T₁),
    holoMap (cornerInv h) (σ, -T₁), (σ, T₁)] e, fun e σ hσ => ?_, fun e p hp he w hw => ?_⟩
  · have hlo := hvert σ hσ (-T₁) (Or.inl (by linarith))
    have hhi := hvert σ hσ T₁ (Or.inr hT₀)
    have hl : ∀ t : ℝ, ContDiffAt ℝ ∞ (fun σ : ℝ => (σ, t)) σ := fun t =>
      (contDiff_id.prodMk contDiff_const).contDiffAt
    obtain ⟨m₀, e₀, c₀⟩ := hcor 0 (by simp) σ hσ
    obtain ⟨m₁, e₁, c₁⟩ := hcor h (by simp) σ hσ
    fin_cases e
    · exact ⟨hl _, H.zero_mem hlo, H.zero_neg _ (H.zero_mem hlo) (neg_lt_neg hR)⟩
    · exact ⟨c₀, H.zero_mem m₀, H.zero_origin _ m₀
        ((congrArg Prod.snd e₀).trans_lt (neg_lt_neg hR))⟩
    · exact ⟨c₁, H.zero_mem m₁, H.zero_height _ m₁
        ((congrArg Prod.snd e₁).trans_lt (neg_lt_neg hR))⟩
    · exact ⟨hl _, H.zero_mem hhi, H.zero_pos _ (H.zero_mem hhi) hR⟩
  · have hσ := (endPoint_abscissa h e hp).2.1
    have he' : (endPoint h e p).2 < -R := he.trans (neg_lt_neg hR)
    have hpct : ∀ c ∈ ({0, h} : Finset ℝ), (holoMap (cornerMap c) p).2 < -R →
        (holoMap (cornerMap c) p).1 ∈ Icc (0 : ℝ) 1 →
        (holoMap (cornerInv c) ((holoMap (cornerMap c) p).1, -T₁), w) ∈ V ∧
          Φ (p, w) = Φ (holoMap (cornerInv c) ((holoMap (cornerMap c) p).1, -T₁), w) := by
      intro c hc hd hI
      obtain ⟨hm, heq, -⟩ := hcor c hc _ hI
      exact H.static_puncture c hc (p, w) _ hw (hint hp) hm hd
        (by rw [heq]; exact neg_lt_neg hR) (by rw [heq])
    fin_cases e
    · exact H.static_neg (p, w) (-T₁) hw he' (neg_lt_neg hR)
    · exact hpct 0 (by simp) he' hσ
    · exact hpct h (by simp) he' hσ
    · exact H.static_pos (p, w) T₁ hw (neg_lt_neg_iff.1 he') hR

/-- **Outside a compact set** of the punctured strip a point is deep in one of the ends. -/
theorem exists_endPoint_lt (k S : ℝ) :
    ∃ K ⊆ Punctured.puncturedStrip ({0, k} : Finset ℝ), IsCompact K ∧
      ∀ p ∈ interior strip, p ∉ K → ∃ e, (endPoint k e p).2 < -S := by
  obtain ⟨δ, hδ, hdeep⟩ := exists_deep_at (h := k) S
  refine ⟨(Icc (0 : ℝ) 1 ×ˢ Icc (-S) S) \ (ball 0 δ ∪ ball (0, k) δ), fun p hp => ?_,
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_ball.union isOpen_ball), fun p hp hpK => ?_⟩
  · rw [← rectangleStrip_eq]
    refine ⟨⟨hp.1.1, trivial⟩, fun h0 => hp.2 ?_⟩
    rcases h0 with h0 | h0
    · exact Or.inl (by rw [h0]; exact mem_ball_self hδ)
    · exact Or.inr (by rw [mem_singleton_iff.1 h0]; exact mem_ball_self hδ)
  have hr : p ∈ rectangleStrip k := rectangleStrip_eq k ▸ Punctured.interior_strip_subset hp
  have hI := (interior_subset hp).1
  simp only [Set.mem_sdiff, mem_prod, not_and_or, not_not, mem_Icc, not_le, mem_union] at hpK
  rcases hpK with ((hs | hs) | (hlo | hhi)) | hb | hb
  · exact absurd hI.1 (not_le.2 hs)
  · exact absurd hI.2 (not_le.2 hs)
  · exact ⟨0, hlo⟩
  · exact ⟨3, neg_lt_neg hhi⟩
  · exact ⟨1, (hdeep p hr).1 (mem_ball_zero_iff.1 hb)⟩
  · refine ⟨2, ?_⟩
    show (holoMap (cornerMap k) p).2 < -S
    rw [← cornerCoordAt_eq]
    refine (hdeep p hr).2 ?_
    rw [show p + (0, -k) = p - (0, k) by ext <;> simp [sub_eq_add_neg]]
    exact mem_ball_iff_norm.1 hb

end FloerTheory.RectangleSigns

end
