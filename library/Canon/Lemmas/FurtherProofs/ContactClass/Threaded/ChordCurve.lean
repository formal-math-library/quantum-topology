/-
Arcs in a page that are chords.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.State

/-!
# Arcs that are chords

An arc in a page with both ends on the binding, near which the phase is constant, is a chord if the
set is a curve near it that is positive beyond the ends of the arc.  This is used for closed curves
that are embedded but for exceptional parameters.

## Main definitions

* `FurtherProofs.ContactClass.IsEmbeddedOff γ O`: the closed curve `γ` is embedded off the
  exceptional parameters in `O`.

## Main results

* `FurtherProofs.ContactClass.isChord_of_page`: arcs of curves that are chords.
* `FurtherProofs.ContactClass.IsEmbeddedOff.isChord`: arcs of closed curves that are chords.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- An arc of a curve, with the parameters of the unit interval. -/
theorem image_affine_arc {X : Type*} (γ : ℝ → X) {a b : ℝ} (hab : a < b) :
    (fun s => γ (a + s * (b - a))) '' Icc 0 1 = γ '' Icc a b := by
  have hl0 : 0 < b - a := sub_pos.2 hab
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.2 hab.le)), le_sub_iff_add_le'.1
        (mul_le_of_le_one_left (sub_nonneg.2 hab.le) hs.2)⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨(u - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hu.1) hl0.le, (div_le_one hl0).2
      (sub_le_sub hu.2 le_rfl)⟩, ?_⟩
    dsimp only
    rw [div_mul_cancel₀ _ hl0.ne', add_sub_cancel]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The velocity of a curve with an affine change of the parameter. -/
theorem mfderiv_comp_affine {γ : ℝ → M} {b l s : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ (b + s * l)) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => γ (b + s * l)) s (1 : ℝ)) =
      l • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (b + s * l) (1 : ℝ)) := by
  have h1 : HasDerivAt (fun s : ℝ => b + s * l) l s := by
    simpa using ((hasDerivAt_id s).mul_const l).const_add b
  have h2 := mfderiv_comp_apply s h h1.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h2
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (b + s * l)
  have h3 : fderiv ℝ (fun s : ℝ => b + s * l) s (1 : ℝ) = l := by
    rw [fderiv_apply_one_eq_deriv, h1.deriv]
  have h4 : D l = l • D 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  exact h2.trans ((congrArg D h3).trans h4)

/-- The smooth closed curve `γ` is embedded off the exceptional parameters in `O`. -/
structure IsEmbeddedOff (γ : ℝ → M) (O : Set ℝ) : Prop where
  /-- The curve is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ
  /-- The curve is closed. -/
  periodic : Periodic γ (2 * Real.pi)
  /-- The curve is immersed. -/
  mfderiv_ne_zero : ∀ u ∉ O, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u ≠ 0
  /-- The curve is simple. -/
  eq_or_mem : ∀ u v, γ u = γ v → (∃ k : ℤ, v = u + k * (2 * Real.pi)) ∨ u ∈ O ∧ v ∈ O

/-- A knot is embedded. -/
theorem isEmbeddedOff_knot (K : Knot.Link (𝓡 3) M 1) : IsEmbeddedOff (K 0) ∅ :=
  ⟨K.contMDiff 0, K.periodic 0, fun u _ => K.mfderiv_ne_zero 0 u, fun _ _ h =>
    Or.inl (by
      obtain ⟨-, k, hk⟩ := K.injective h
      exact ⟨-k, by push_cast; linarith⟩)⟩

section

variable {γ : ℝ → M} {O : Set ℝ} (hγ : IsEmbeddedOff γ O)

include hγ

/-- The curve is covered by the arcs of one period. -/
theorem IsEmbeddedOff.exists_mem_Ico (a u : ℝ) : ∃ t ∈ Ico a (a + 2 * Real.pi), γ t = γ u := by
  obtain ⟨t, ht, h⟩ := hγ.periodic.exists_mem_Ico Real.two_pi_pos u a
  exact ⟨t, ht, h.symm⟩

/-- The curve is embedded on every period. -/
theorem IsEmbeddedOff.eq_or_mem_of_lt {s t : ℝ} (hst : s ≤ t) (hts : t < s + 2 * Real.pi)
    (h : γ s = γ t) : s = t ∨ s ∈ O ∧ t ∈ O := by
  refine (hγ.eq_or_mem s t h).imp_left fun ⟨k, hk⟩ => ?_
  have hpi := Real.pi_pos
  have h1 : (-1 : ℝ) < k := by nlinarith
  have h2 : (k : ℝ) < 1 := by nlinarith
  have h3 : k = 0 := by
    have h4 : -1 < k := by exact_mod_cast h1
    have h5 : k < 1 := by exact_mod_cast h2
    omega
  rw [h3, Int.cast_zero, zero_mul] at hk
  exact le_antisymm hst (sub_nonpos.1 (sub_le_iff_le_add'.2 hk.le))

end

variable {B : Set M} {π : M → ℂ} {φ : M → ℝ} {a b η τ : ℝ}

/-- **Chords.**  An arc of a curve in a page, with both ends on the binding and a constant phase
near it, is a chord of a set if it crosses the binding transversally, if the curve is positive
beyond the ends of the arc, and if near the arc the set is the curve. -/
theorem isChord_of_page {γ : ℝ → M} {Γ : Set M} (hab : a < b) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hd : ∀ u ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u ≠ 0) (hinj : InjOn γ (Icc a b)) (ha : γ a ∈ B)
    (hb : γ b ∈ B) (hpage : ∀ u ∈ Ioo a b, γ u ∉ B ∧ π (γ u) = -Complex.exp (τ * Complex.I))
    (hη : 0 < η) (hpos : ∀ u ∈ Ioo (a - η) a ∪ Ioo b (b + η), γ u ∈ positivePart B π φ Γ)
    (hφ : ∀ u ∈ Icc a b, ∀ᶠ x in 𝓝 (γ u), φ x = τ)
    (htr : ∀ u : ℝ, u = a ∨ u = b → ∃ f, IsAcross π f (γ u) ∧ (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ))) ≠ 0)
    (hΓ : γ '' Icc a b ⊆ Γ)
    (hnear : ∀ ε > 0, ∀ᶠ x in 𝓝ˢ (γ '' Icc a b), x ∈ Γ → x ∈ γ '' Ioo (a - ε) (b + ε)) :
    IsChord B π φ Γ (fun s => γ (a + s * (b - a))) τ := by
  set l := b - a with hl
  have hl0 : 0 < l := sub_pos.2 hab
  have hend : ∀ s : ℝ, s = 0 ∨ s = 1 → a + s * l = a ∨ a + s * l = b := by
    rintro s (rfl | rfl)
    · exact Or.inl (by ring)
    · exact Or.inr (by rw [hl]; ring)
  have hmem : ∀ s : ℝ, s = 0 ∨ s = 1 → γ (a + s * l) ∈ B := fun s hs => by
    rcases hend s hs with h | h <;> rw [h]
    exacts [ha, hb]
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, a + s * l ∈ Icc a b := fun s hs =>
    ⟨le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.2 hab.le)), le_sub_iff_add_le'.1
        (mul_le_of_le_one_left (sub_nonneg.2 hab.le) hs.2)⟩
  have himage : (fun s => γ (a + s * l)) '' Icc 0 1 = γ '' Icc a b := image_affine_arc γ hab
  have hder : ∀ s, (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => γ (a + s * l)) s (1 : ℝ)) =
      l • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (a + s * l) (1 : ℝ)) :=
    fun s => mfderiv_comp_affine (hγ.mdifferentiable (by simp) _)
  refine ⟨fun s hs h0 => hd _ (hIcc s hs) ?_, fun s hs t ht h => ?_,
    hmem 0 (Or.inl rfl), hmem 1 (Or.inr rfl),
    fun s hs => hpage (a + s * l)
        ⟨lt_add_of_pos_right _ (mul_pos hs.1 (sub_pos.2 hab)), lt_sub_iff_add_lt'.1
        (mul_lt_of_lt_one_left (sub_pos.2 hab) hs.2)⟩, fun s hs => ?_, ?_,
    himage.trans_subset hΓ, η / l, div_pos hη hl0,
    (hγ.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff).contMDiffOn,
    fun s hs => hpos (a + s * l) ?_, fun ε hε => ?_⟩
  · let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (a + s * l)
    have h1 : l • D 1 = 0 := (hder s).symm.trans (DFunLike.congr_fun h0 (1 : ℝ))
    have h2 : D = 0 := ContinuousLinearMap.ext_ring ((smul_eq_zero.1 h1).resolve_left hl0.ne')
    exact h2
  · exact mul_right_cancel₀ hl0.ne' (add_left_cancel (hinj (hIcc s hs) (hIcc t ht) h))
  · obtain ⟨f, hf, hfd⟩ := htr _ (hend s hs)
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ (a + s * l))
    let y : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (a + s * l) (1 : ℝ)
    refine ⟨f, hf, fun h0 => hfd ?_⟩
    have h1 : l • D y = 0 := (D.map_smul l y).symm.trans ((congrArg D (hder s)).symm.trans h0)
    exact (smul_eq_zero.1 h1).resolve_left hl0.ne'
  · rw [himage, eventually_nhdsSet_iff_forall]
    rintro _ ⟨u, hu, rfl⟩
    exact hφ u hu
  · have h1 : η / l * l = η := div_mul_cancel₀ _ hl0.ne'
    rcases hs with hs | hs
    · exact Or.inl ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · exact Or.inr
        ⟨sub_lt_iff_lt_add'.1 (lt_mul_of_one_lt_left (sub_pos.2 hab) hs.1), by nlinarith [hs.2]⟩
  · rw [himage]
    filter_upwards [hnear (ε * l) (mul_pos hε hl0)] with x hx hxΓ
    obtain ⟨u, hu, rfl⟩ := hx hxΓ
    refine ⟨(u - a) / l, ⟨(lt_div_iff₀ hl0).2 (by linarith [hu.1]), (div_lt_iff₀ hl0).2
      (by linarith [hu.2])⟩, ?_⟩
    dsimp only
    rw [div_mul_cancel₀ _ hl0.ne', add_sub_cancel]

/-- **Chords of a closed curve.**  An arc of a closed curve in a page, with both ends on the binding
and a constant phase near it, is a chord if the curve is embedded near it, crosses the binding
transversally and is positive beyond the ends of the arc. -/
theorem IsEmbeddedOff.isChord [T2Space M] {γ : ℝ → M} {O : Set ℝ} (hγ : IsEmbeddedOff γ O)
    (hab : a < b) (hba : b < a + 2 * Real.pi) (hO : ∀ u ∈ Icc a b, u ∉ O) (ha : γ a ∈ B)
    (hb : γ b ∈ B) (hpage : ∀ u ∈ Ioo a b, γ u ∉ B ∧ π (γ u) = -Complex.exp (τ * Complex.I))
    (hη : 0 < η) (hpos : ∀ u ∈ Ioo (a - η) a ∪ Ioo b (b + η), γ u ∈ positivePart B π φ (range γ))
    (hφ : ∀ u ∈ Icc a b, ∀ᶠ x in 𝓝 (γ u), φ x = τ)
    (htr : ∀ u, γ u ∈ B → ∃ f, IsAcross π f (γ u) ∧ (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ))) ≠ 0) :
    IsChord B π φ (range γ) (fun s => γ (a + s * (b - a))) τ := by
  refine isChord_of_page hab hγ.contMDiff (fun u hu => hγ.mfderiv_ne_zero u (hO u hu))
    (fun u hu t ht h => ?_) ha hb hpage hη hpos hφ
    (fun u hu => htr u (by rcases hu with rfl | rfl <;> assumption)) (image_subset_range _ _)
    fun ε hε => ?_
  · rcases le_total u t with h1 | h1
    · exact (hγ.eq_or_mem_of_lt h1 (ht.2.trans_lt (hba.trans_le (add_le_add hu.1 le_rfl)))
        h).resolve_right fun h =>
        hO u hu h.1
    · exact ((hγ.eq_or_mem_of_lt h1 (hu.2.trans_lt (hba.trans_le (add_le_add ht.1 le_rfl)))
        h.symm).resolve_right fun h =>
        hO u hu h.2).symm
  · obtain ⟨δ, hδ, hδε, hδb⟩ : ∃ δ > 0, δ ≤ ε ∧ 2 * δ ≤ a + 2 * Real.pi - b :=
      ⟨min ε ((a + 2 * Real.pi - b) / 2), lt_min hε (div_pos (sub_pos.2 hba) zero_lt_two),
        min_le_left _ _, by linarith [min_le_right ε ((a + 2 * Real.pi - b) / 2)]⟩
    have hC : IsClosed (γ '' Icc (b + δ) (a + 2 * Real.pi - δ)) :=
      (isCompact_Icc.image hγ.contMDiff.continuous).isClosed
    filter_upwards [hC.isOpen_compl.mem_nhdsSet.2 (by
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
      have h1 := (hγ.eq_or_mem_of_lt ((le_add_of_le_of_nonneg hs.2 hδ.le).trans ht.1)
          (by linarith [hs.1, ht.2])
        h.symm).resolve_right fun h => hO s hs h.1
      exact ht.1.not_gt (lt_add_of_le_of_pos (h1.ge.trans hs.2) hδ))] with x hx hxK
    obtain ⟨u', rfl⟩ := hxK
    obtain ⟨u, hu, hu'⟩ := hγ.exists_mem_Ico (a - δ) u'
    rw [← hu'] at hx ⊢
    have h1 : a - δ ≠ u := by
      rintro rfl
      exact hx ⟨a - δ + 2 * Real.pi, ⟨by linarith, by linarith⟩, hγ.periodic _⟩
    have h2 : u < b + δ := lt_of_not_ge fun h => hx ⟨u, ⟨h, by linarith [hu.2]⟩, rfl⟩
    exact ⟨u, ⟨by linarith [lt_of_le_of_ne hu.1 h1], h2.trans_le (add_le_add le_rfl hδε)⟩, rfl⟩

end FurtherProofs.ContactClass
