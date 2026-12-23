/-
The words of discs near buildings of framed discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Words
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Affine
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.StarWord

/-!
# Words of discs near buildings of framed discs

The word of a disc near a building is that of the upper disc with the words of the lower discs put
in, for all values of the letters in monoids.

## Main result

* `KnotContact.Gluing.IsStar.eventually_arcWord_eq`.
-/

open Set Filter Topology
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsFramedSetting IsEndDisc)

variable {K₀ : SpaceKnot} {q₀ : Space} {S : LinkCoordinates K₀ q₀} {𝒯 : Set Target} {L : Set Phase}
  {R : ℝ} {ι ν : Type} [Finite ι] {V : Cylinders ν} {F : ν → S.FramedChord} {N : Phase → Phase}
  {δ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n} {E : ∀ i, MarkedDisc (k' i) (n' i)}
  {p : ι → Fin k} {c : ν} {e : Fin k → ν} {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- **The words of discs near a building** are that of the upper disc with those of the lower discs
put in. -/
theorem IsStar.eventually_arcWord_eq (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hV : IsFramedSetting 𝒯 L R V F) {A : Fin (k + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.map D.point (fun i => F (e i)) (F c) A)
    {A' : ∀ i, Fin (k' i + 1) → Fin 3 → ℤ} (hA' : ∀ i, S.HasClasses (E i).map (E i).point
      (fun x => F (e' i x)) (F (e (p i))) (A' i)) {S₀ S₁ : Subgroup ℝˣ} {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    (hT : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T s).IsSame (T₀.scale (Real.exp (-b))))
    {K : ℕ} {e₀ : Fin K → ν} (j : Fin K ≃ StarIndex p k') (he : ∀ x, e₀ x = starEnds p e e' (j x))
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    {v : ℕ → HalfMap} {y : ℕ → Fin K → ℝ} {w : ℕ → ℂ → Phase} (hy : ∀ m, StrictMono (y m))
    (hw : ∀ m, IsEndDisc T₀ L R V (y m) c e₀ (w m)) (hvw : ∀ m, ∀ z : UpperHalfPlane, v m z = w m z)
    (hv : TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map) v)
    {B : ℕ → Fin (K + 1) → Fin 3 → ℤ}
    (hB : ∀ m, S.HasClasses (w m) (y m) (fun x => F (e₀ x)) (F c) (B m)) :
    ∀ᶠ m in atTop, ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W),
      (∀ (n : ℤ) (w : W), Commute (κ (ofAdd ![0, 0, n])) w) →
      ((∀ n : ℤ, κ (ofAdd ![0, 0, n]) = 1) ∨ ∀ t : ℝ, (∀ x, t ≠ y m x) → (w m t).1 ≠ q₀) →
      ∀ (l : StarIndex p k' → W) (u : Fin k → W),
        (∀ i, u (p i) = arcWord κ (A' i) fun x => l (.inr ⟨i, x⟩)) → (∀ i, u i.1 = l (.inl i)) →
          arcWord κ (B m) (fun x => l (j x)) = arcWord κ A u := by
  have hp := h.injective
  have hlow : ∀ i, lowerMap p E (p i) = (E i).map := fun i => hp.extend_apply _ _ i
  obtain ⟨s, a, b, r₀, q, t, r, -, hpos, hdisc, hstar⟩ :=
    h.exists_tendstoStar_of_tendstoNeck hV.toIsSetting hT₀ hT j he hj hy hw hvw hv
  have h1 : ∀ i : Fin k, ∃ (m : ℕ) (σ : Fin m ≃ {j : StarIndex p k' // source p k' j = i})
      (A₁ : Fin (m + 1) → Fin 3 → ℤ), i ∈ range p → (StrictMono fun x => starPoint p E (σ x)) ∧
        S.IsFramedDisc (lowerMap p E i) (fun x => starPoint p E (σ x))
          (fun x => F (starEnds p e e' (σ x))) (F (e i)) ∧
        S.HasClasses (lowerMap p E i) (fun x => starPoint p E (σ x))
          (fun x => F (starEnds p e e' (σ x))) (F (e i)) A₁ ∧
        ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) (l : StarIndex p k' → W)
          (u : Fin k → W), (∀ i, u (p i) = arcWord κ (A' i) fun x => l (.inr ⟨i, x⟩)) →
            u i = arcWord κ A₁ fun x => l (σ x) := by
    intro i
    by_cases hi : i ∈ range p
    · obtain ⟨i, rfl⟩ := hi
      refine ⟨k' i, Equiv.ofBijective _ (bijective_inr hp i), A' i, fun _ => ?_⟩
      rw [hlow]
      exact ⟨(h.isSpread_lower i).2, hV.isFramedDisc (h.isEndDisc_lower i).2, hA' i,
        fun κ l u hu => hu i⟩
    · have : Finite {j : StarIndex p k' // source p k' j = i} := inferInstance
      obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin {j : StarIndex p k' // source p k' j = i}
      exact ⟨m, σ.symm, 0, fun h => (hi h).elim⟩
  choose m σ A₁ h1 using h1
  have h2 : ∀ x, source p k' x ∉ range p → F (starEnds p e e' x) = F (e (source p k' x)) := by
    rintro (x | ⟨i, x⟩) hx
    · rfl
    · exact (hx ⟨i, rfl⟩).elim
  have h3 : ∀ m, S.IsFramedDisc (fun z => scaleFibre (r₀ m) (w m (b m + a m * z)))
      (fun x => (y m (j.symm x) - b m) / a m) (fun x => F (starEnds p e e' x)) (F c) := fun m => by
    have h3 := hV.isFramedDisc ((hdisc m).comp_equiv j.symm)
    simp only [he, j.apply_symm_apply] at h3
    exact h3
  filter_upwards [hA.carries_of_tendstoStar h.isSpread.2 (hV.isFramedDisc h.isEndDisc.2) σ
    (fun i hi => (h1 i hi).1) (fun i hi => (h1 i hi).2.1) (fun i hi => (h1 i hi).2.2.1) h2 h3 hstar]
    with n hn W _ κ hκ hq l u hu hu'
  refine LinkCoordinates.HasClasses.arcWord_eq (fun x x' hx => div_lt_div_of_pos_right
      (sub_lt_sub_right (hy n hx) _) (hpos n).1) (hV.isFramedDisc (hdisc n))
    ((LinkCoordinates.hasClasses_affine (hpos n).1 (hpos n).2).2 (hB n)) j
    (fun x => by rw [j.symm_apply_apply]) (fun x => by rw [he]) hκ
    (hq.imp_right fun hq t ht => ?_)
    (hn κ l u (fun i hi => (h1 i hi).2.2.2 κ l u hu) ?_).frequently
  · have h4 := hq (b n + a n * t) fun x hx => ht x ?_
    · simpa [scaleFibre] using h4
    · rw [← hx, add_sub_cancel_left, mul_div_cancel_left₀ _ (hpos n).1.ne']
  · rintro (x | ⟨i, x⟩) hx
    · exact hu' x
    · exact (hx ⟨i, rfl⟩).elim

end KnotContact.Gluing

end
