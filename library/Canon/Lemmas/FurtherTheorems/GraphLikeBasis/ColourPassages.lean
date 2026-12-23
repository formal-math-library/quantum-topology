/-
Two neighbouring colours of the Temperley–Lieb category pass through their common third colours.
-/
import Canon.Lemmas.TemperleyLieb.FusionFunctor
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated
import Canon.TuraevViro.Admissible

/-!
# Passages of two colours through a third

At a loop value where `Δ 0, …, Δ k` are not zero and `Δ (k + 1)` vanishes let `a, b ≤ k` be two
colours.  By the fusion rules the idempotents on two neighbouring bundles of `a` and `b` strands
are, modulo negligible morphisms, the sum of one passage through each colour admissible with `a`
and `b`.

## Main results

* `FurtherTheorems.GraphLikeBasis.isNegligible_sub_passages`
-/

universe u

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Finset TemperleyLiebB
open TuraevViro (Admissible)

namespace FurtherTheorems.GraphLikeBasis

variable {K : Type u} [Field K] {δ : K} {k a b : ℕ}

/-- For each colour `c` admissible with `a` and `b` let `F c` be a morphism from the colour `c` to
the colours `a` and `b` side by side, with left inverse `M c`.  Then the idempotents of `a` and `b`
side by side are the sum of the passages `M c ≫ F c`, up to a negligible morphism. -/
theorem isNegligible_sub_passages
    (hu : ∀ j : ℕ, j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (h0 : (Polynomial.Chebyshev.S K (k + 1 : ℕ)).eval δ = 0) (hk : 1 ≤ k) (ha : a ≤ k)
    (hb : b ≤ k) {J : ∀ c, TLCat.obj K δ c ⟶ TLCat.obj K δ c} (hJ : ∀ c, J c = jonesWenzl K δ c)
    {F : ∀ c, TLCat.obj K δ c ⟶ TLCat.obj K δ (a + b)}
    {M : ∀ c, TLCat.obj K δ (a + b) ⟶ TLCat.obj K δ c}
    (hF : ∀ c, Admissible (k + 2) a b c → J c ≫ F c ≫ tensorHom (J a) (J b) = F c)
    (hM : ∀ c, Admissible (k + 2) a b c → tensorHom (J a) (J b) ≫ M c ≫ J c = M c)
    (hFM : ∀ c, Admissible (k + 2) a b c → F c ≫ M c = J c) :
    IsNegligible K δ (tensorHom (J a) (J b) -
      ∑ c ∈ range (k + 2) with Admissible (k + 2) a b c, M c ≫ F c) := by
  have hU : ∀ {c}, c ≤ k + 1 → ∀ j : ℕ, j < c → IsUnit ((Polynomial.Chebyshev.S K j).eval δ) :=
    fun hc j hj => (hu j (by omega)).isUnit
  have hJJ : ∀ {c}, c ≤ k + 1 → J c ≫ J c = J c := fun hc => by
    rw [hJ]
    exact jonesWenzl_mul_self (hU hc)
  have hP : ∀ {c} (hc : c ≤ k + 1), jwKaroubi K δ c = ⟨TLCat.obj K δ c, J c, hJJ hc⟩ :=
    fun hc => (jwKaroubi_of_isUnit (hU hc)).trans (Karoubi.ext rfl (by
      simp only [hJ, eqToHom_refl]
      exact (Category.comp_id _).trans (Category.id_comp _).symm))
  have hle : ∀ {c}, Admissible (k + 2) a b c → c ≤ k := fun h => by
    have := h.2.2.1
    omega
  set w := tensorHom (J a) (J b) with hw
  have hww : w ≫ w = w := by
    rw [hw, tensorHom_comp_tensorHom, hJJ (by omega), hJJ (by omega)]
  -- the difference `e` vanishes on every `F c`
  set e := w - ∑ c ∈ range (k + 2) with Admissible (k + 2) a b c, M c ≫ F c with he
  have hJF : ∀ {c}, Admissible (k + 2) a b c → J c ≫ F c = F c := fun {c} h => by
    rw [← hF c h, ← Category.assoc, hJJ (by have := hle h; omega)]
  have hFw : ∀ {c}, Admissible (k + 2) a b c → F c ≫ w = F c := fun {c} h => by
    rw [← hF c h, Category.assoc, Category.assoc, hww]
  have hwM : ∀ {c}, Admissible (k + 2) a b c → w ≫ M c = M c := fun {c} h => by
    rw [← hM c h, ← Category.assoc, hww]
  have hMJ : ∀ {c}, Admissible (k + 2) a b c → M c ≫ J c = M c := fun {c} h => by
    rw [← hM c h, Category.assoc, Category.assoc, hJJ (by have := hle h; omega)]
  have hwew : w ≫ e ≫ w = e := by
    rw [he, Preadditive.sub_comp, Preadditive.comp_sub, hww, hww, Preadditive.sum_comp,
      Preadditive.comp_sum]
    refine congrArg _ (sum_congr rfl fun c hc => ?_)
    rw [Category.assoc, hFw (mem_filter.1 hc).2, ← Category.assoc, hwM (mem_filter.1 hc).2]
  have hFe : ∀ {c}, Admissible (k + 2) a b c → F c ≫ e = 0 := fun {c} h => by
    rw [he, Preadditive.comp_sub, hFw h, Preadditive.comp_sum, sum_eq_single c, ← Category.assoc,
      hFM c h, hJF h, sub_self]
    · intro c' hc' hne
      have h' := (mem_filter.1 hc').2
      rw [← hJF h, ← hMJ h', ← Category.assoc, Category.assoc (J c), ← Category.assoc (F c),
        jonesWenzl_comp_comp_eq_zero (k + 1) hu (Nat.lt_succ_of_le (hle h))
          (Nat.lt_succ_of_le (hle h')) hne.symm _ (hJ c) _ (hJ c'), zero_comp]
    · exact fun hc => absurd (mem_filter.2 ⟨mem_range.2 (by have := hle h; omega), h⟩) hc
  -- in the semisimple quotient the classes of the `F c` span the morphisms from the colours `c`
  obtain ⟨o, hs, hne, hdec⟩ := karoubiQuotient_schur K δ (k + 1) hu h0
  obtain ⟨⟨B, ⟨hB⟩, ⟨φ⟩⟩, hdim⟩ := fusion_rules_of_schur k hk hu o hs hne hdec
    (isZero_functor_obj_jwKaroubi K δ (k + 1) hu h0) a b ha hb
  let X : Karoubi (TLCat K δ) := ⟨TLCat.obj K δ (a + b), w, hww⟩
  have hX : karoubiTensor (jwKaroubi K δ a) (jwKaroubi K δ b) = X := by
    rw [hP (by omega), hP (by omega)]
    rfl
  rw [hX] at φ hdim
  let Q := Quotient.functor (karoubiNegligibleRel K δ)
  let E : X ⟶ X := ⟨e, hwew⟩
  suffices hE : Q.map E = 0 by
    have h1 : IsNegligible K δ (e - 0) :=
      (Quotient.functor_map_eq_iff _ _ _).1 (hE.trans (Q.map_zero _ _).symm)
    rwa [sub_zero] at h1
  suffices h : φ.inv ≫ Q.map E = 0 by
    rw [← Category.id_comp (Q.map E), ← φ.hom_inv_id, Category.assoc, h, comp_zero]
  suffices h : ∀ {c}, Admissible (k + 2) a b c →
      ∀ v : Q.obj (jwKaroubi K δ c) ⟶ Q.obj X, v ≫ Q.map E = 0 by
    refine hB.isColimit.hom_ext fun ⟨c, hc⟩ =>
      (Category.assoc _ _ _).symm.trans ((h (c := c) ?_ _).trans comp_zero.symm)
    rw [abs_le, Int.ModEq] at hc
    rw [Admissible, Nat.even_iff]
    omega
  intro c h
  have hc : c ≤ k + 1 := (hle h).trans k.le_succ
  have hd : Module.finrank K (Q.obj (jwKaroubi K δ c) ⟶ Q.obj X) = 1 :=
    (hdim c (hle h)).trans (if_pos (by
      rw [Int.ModEq, abs_le]
      rw [Admissible, Nat.even_iff] at h
      omega))
  have hn : 𝟙 (Q.obj (jwKaroubi K δ c)) ≠ 0 := hne ⟨c, Nat.lt_succ_of_le (hle h)⟩
  rw [hP hc] at hd hn ⊢
  intro v
  let f : (⟨TLCat.obj K δ c, J c, hJJ hc⟩ : Karoubi (TLCat K δ)) ⟶ X := ⟨F c, hF c h⟩
  let m : X ⟶ (⟨TLCat.obj K δ c, J c, hJJ hc⟩ : Karoubi (TLCat K δ)) := ⟨M c, hM c h⟩
  have hf : Q.map f ≠ 0 := fun h1 => hn (by
    rw [← Q.map_id, show 𝟙 _ = f ≫ m from Karoubi.hom_ext _ _ (hFM c h).symm, Q.map_comp, h1,
      zero_comp])
  obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hf).1 hd v
  rw [Linear.smul_comp, ← Q.map_comp, show f ≫ E = 0 from Karoubi.hom_ext _ _ (hFe h),
    Q.map_zero, smul_zero]

end FurtherTheorems.GraphLikeBasis
