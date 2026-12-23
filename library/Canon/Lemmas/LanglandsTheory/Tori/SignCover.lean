import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DModCoproduct
import Canon.Lemmas.LanglandsSpectral.TORI.RootFrames

/-!
# D-modules on the pairs of a point and a sign

Over a prestack in groupoids `Y`, the points with an element of their algebra that squares to one
are covered on clopen parts by the two sections of signs, as `2` is invertible.  So their
D-modules are the pairs of D-modules on `Y`.

## Main results

* `LanglandsTheory.isEquivalence_piLift_signPairsSection`: the decomposition.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack SSet InfinityCat

namespace LanglandsTheory

variable {k : Type u} [CommRing k] (Y : ClassicalPrestack k)

/-- The points of a prestack with an element of their algebra that squares to one. -/
abbrev signPairs : ClassicalPrestack k :=
  elementsPrestack Y (Y.p ⋙ LanglandsSpectral.unitRoots k)

/-- The section with a constant sign. -/
def signPairsSection (σ : ℤˣ) : Y.toBasedCategory ⥤ᵇ (signPairs Y).toBasedCategory where
  toFunctor :=
    { obj y := ⟨y, ⟨((σ : ℤ) : Y.p.obj y), by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]⟩⟩
      map {_ _} m := CategoryOfElements.homMk _ _ m (Subtype.ext (map_intCast _ _))
      map_id _ := rfl
      map_comp _ _ := rfl }
  w := rfl

variable [Algebra ℚ k]

/-- In a non-zero algebra containing the rationals the two signs are different. -/
theorem sign_cast_injective {R : Type u} [CommRing R] [Algebra k R] [Nontrivial R] {σ τ : ℤˣ}
    (h : ((σ : ℤ) : R) = ((τ : ℤ) : R)) : σ = τ := by
  have h2 : IsUnit (2 : R) := by
    have := ((isUnit_iff_ne_zero.2 (two_ne_zero (α := ℚ))).map (algebraMap ℚ k)).map
      (algebraMap k R)
    simpa only [map_ofNat] using this
  have hne : (1 : R) ≠ -1 := fun h1 => h2.ne_zero (by
    rw [← one_add_one_eq_two, ← add_neg_cancel (1 : R)]
    exact congrArg ((1 : R) + ·) h1)
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
  · rfl
  · exact absurd (by simpa using h) hne
  · exact absurd (by simpa using h.symm) hne
  · rfl

/-- **D-modules on the pairs of a point and a sign are the pairs of D-modules.** -/
theorem isEquivalence_piLift_signPairsSection :
    InfinityCat.IsEquivalence
      (Pi.lift fun σ : ULift.{u + 1} ℤˣ => dmodPullback (signPairsSection Y σ.down)) := by
  refine isEquivalence_piLift_dmodPullback (fun σ : ULift.{u + 1} ℤˣ => signPairsSection Y σ.down)
    (fun σ z z' _ _ => ⟨fun f g h => congrArg (fun m => m.1) h,
      fun m => ⟨m.1, CategoryOfElements.ext _ _ _ rfl⟩⟩) ?_ ?_
  · rintro ⟨σ⟩ ⟨τ⟩ z z' _ hn ⟨m⟩
    let f : z ⟶ z' := m.1
    have h : ((σ : ℤ) : Y.p.obj z') = ((τ : ℤ) : Y.p.obj z') :=
      (map_intCast (Y.p.map f).hom (σ : ℤ)).symm.trans (congrArg Subtype.val m.2)
    have : Nontrivial (Y.p.obj z') := hn
    exact congrArg ULift.up (sign_cast_injective (k := k) h)
  · rintro ⟨y, r, hr⟩ _
    let R := Y.p.obj y
    let c : R := algebraMap k R (algebraMap ℚ k 2⁻¹)
    have hc : c * 2 = 1 := by
      rw [show (2 : R) = algebraMap k R (algebraMap ℚ k 2) by simp only [map_ofNat],
        ← map_mul, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, map_one]
    let r' : R := r
    have hr' : r' * r' = 1 := hr
    have he : IsIdempotentElem (c * (1 + r')) := by
      change c * (1 + r') * (c * (1 + r')) = c * (1 + r')
      linear_combination (c * c) * hr' + c * (1 + r') * hc
    refine ⟨2, (![c * (1 + r'), 1 - c * (1 + r')] : Fin 2 → R),
      ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩, fun l b φ _ hl => ?_⟩
    · fin_cases i
      · exact he
      · exact he.one_sub
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · exact he.mul_one_sub_self
      · exact he.one_sub_mul_self
    · exact (Fin.sum_univ_two _).trans (add_sub_cancel _ _)
    · obtain ⟨b, s, hs⟩ := b
      let g : R →+* Y.p.obj b := (Y.p.map φ.1).hom.toRingHom
      have hg : g r' = s := congrArg Subtype.val φ.2
      let s' : Y.p.obj b := s
      have hcs : g c * 2 = 1 := by rw [← map_ofNat g 2, ← map_mul, hc, map_one]
      have key : s' = 1 ∨ s' = -1 := by
        fin_cases l
        · left
          have h1 : g (c * (1 + r')) = 1 := hl
          rw [map_mul, map_add, map_one, hg] at h1
          linear_combination 2 * h1 + (-(1 + s')) * hcs
        · right
          have h1 : g (1 - c * (1 + r')) = 1 := hl
          rw [map_sub, map_mul, map_add, map_one, hg] at h1
          linear_combination (-2 : Y.p.obj b) * h1 + (-(1 + s')) * hcs
      obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ((σ : ℤ) : Y.p.obj b) = s' := by
        rcases key with h | h
        · exact ⟨1, by rw [Units.val_one, Int.cast_one, h]⟩
        · exact ⟨-1, by rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, h]⟩
      exact ⟨⟨σ⟩, b, ⟨CategoryOfElements.homMk _ _ (𝟙 b) (Subtype.ext (by
        change (Y.p.map (𝟙 b)).hom ((σ : ℤ) : Y.p.obj b) = s'
        rw [Y.p.map_id]
        exact hσ))⟩⟩

end LanglandsTheory

end
