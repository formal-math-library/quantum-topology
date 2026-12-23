/-
Homology classes of a complex on generators and levels that are homogeneous modulo an integer.
-/
import Canon.FloerAnalysis.Naturality.IntegralLift
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.ContactCurves.CobordismReduction

/-!
# Classes that are homogeneous modulo an integer

For degrees `M` of the generators the pair `[x, i]` has the degree `M x + 2 i`.  A class of the
homology is homogeneous modulo `N` when it has a cycle whose degrees agree modulo `N`.  The image of
a class under a map is homogeneous if the coefficients reach one degree only from a cycle of it, and
reduction modulo two keeps homogeneous classes.

## Main definitions

* `FurtherProofs.OpenBook.IsHomogeneousModulo`: the property.

## Main results

* `FurtherProofs.OpenBook.isHomogeneousModulo_apply`: images under induced maps.
* `FurtherProofs.OpenBook.IsHomogeneousModulo.reduction`: reduction modulo two.
-/

open HeegaardFloer FloerAnalysis
open scoped Polynomial

noncomputable section

namespace FurtherProofs.OpenBook

variable {R : Type*} [CommRing R] {G G' : Type*} {L : Set ℤ} {M : G → ℤ} {M' : G' → ℤ} {N : ℕ}
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}

/-- The class is *homogeneous modulo* `N` for the degrees `M` of the generators: it has a cycle in
which the degrees `M x + 2 i` of all pairs `[x, i]` agree modulo `N`. -/
def IsHomogeneousModulo (M : G → ℤ) (N : ℕ) (e : levelHomology c L) : Prop :=
  ∃ (k : ℤ) (v : G × L →₀ R) (hv : Module.AEval'.of (lowerLevel R G L) v ∈
      stableCycles (lowerLevel R G L) (levelDifferential c L)),
    (∀ p ∈ v.support, levelDegree M p ≡ k [ZMOD (N : ℤ)]) ∧ Submodule.Quotient.mk ⟨_, hv⟩ = e

/-- The negative of such a class is one. -/
theorem IsHomogeneousModulo.neg {e : levelHomology c L} (h : IsHomogeneousModulo M N e) :
    IsHomogeneousModulo M N (-e) := by
  obtain ⟨k, v, hv, hk, rfl⟩ := h
  exact ⟨k, -v, by rw [map_neg]; exact neg_mem hv, by rwa [Finsupp.support_neg],
    congrArg Submodule.Quotient.mk (Subtype.ext (map_neg _ _))⟩

/-- The property depends only on the differences of the degrees. -/
theorem IsHomogeneousModulo.congr {M₁ : G → ℤ} (hM : ∀ x y, M₁ x - M₁ y = M x - M y)
    {e : levelHomology c L} (h : IsHomogeneousModulo M N e) : IsHomogeneousModulo M₁ N e := by
  obtain ⟨k, v, hv, hk, rfl⟩ := h
  rcases v.support.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
  · exact ⟨k, v, hv, by simp [h0], rfl⟩
  · refine ⟨k + (M₁ q.1 - M q.1), v, hv, fun p hp => ?_, rfl⟩
    have h1 : levelDegree M₁ p = levelDegree M p + (M₁ q.1 - M q.1) := by
      have := hM p.1 q.1
      simp only [levelDegree]
      omega
    rw [h1]
    exact (hk p hp).add_right _

/-- A term of the image of a chain comes from a term of the chain by a non-zero coefficient. -/
theorem exists_of_mem_support_levelMap {d : G → G' → ℤ → R} {v : G × L →₀ R} {q : G' × L}
    (hq : q ∈ (levelMap d L v).support) : ∃ p ∈ v.support, d p.1 q.1 ((p.2 : ℤ) - q.2) ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  refine Finsupp.mem_support_iff.1 hq ?_
  rw [levelMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ (finsum_induction (p := fun w : G' × L →₀ R => w q = 0) rfl
    (fun u w hu hw => by simp [hu, hw]) fun p' => ?_)
  by_cases h : p' = q
  · subst h
    rw [Finsupp.single_eq_same, hno p hp]
  · exact Finsupp.single_eq_of_ne (Ne.symm h)

/-- **The image of a class** is homogeneous if all pairs that the coefficients of the map reach from
one cycle of it have one degree. -/
theorem isHomogeneousModulo_apply {d : G → G' → ℤ → R}
    {m : levelHomology c L →ₗ[R[X]] levelHomology c' L} (hm : InducesOnHomology (levelMap d L) m)
    {v : G × L →₀ R} (hv : Module.AEval'.of (lowerLevel R G L) v ∈
      stableCycles (lowerLevel R G L) (levelDifferential c L))
    (hd : ∀ p ∈ v.support, ∀ p' ∈ v.support, ∀ q q' : G' × L,
      d p.1 q.1 ((p.2 : ℤ) - q.2) ≠ 0 → d p'.1 q'.1 ((p'.2 : ℤ) - q'.2) ≠ 0 →
        levelDegree M' q ≡ levelDegree M' q' [ZMOD (N : ℤ)]) :
    IsHomogeneousModulo M' N (m (Submodule.Quotient.mk ⟨_, hv⟩)) := by
  obtain ⟨hfv, he⟩ := hm.2.2 v hv
  rw [he]
  rcases (levelMap d L v).support.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
  · exact ⟨0, _, hfv, by simp [h0], rfl⟩
  · refine ⟨levelDegree M' q, _, hfv, fun q' hq' => ?_, rfl⟩
    obtain ⟨p, hp, hne⟩ := exists_of_mem_support_levelMap hq
    obtain ⟨p', hp', hne'⟩ := exists_of_mem_support_levelMap hq'
    exact hd p' hp' p hp q' q hne' hne

/-- **The reduction modulo two** of a hat class over the integers that is homogeneous modulo `N` is
homogeneous modulo `N`. -/
theorem IsHomogeneousModulo.reduction [Finite G] {b : G → G → ℤ → ℤ} {b₂ : G → G → ℤ → ZMod 2}
    (hb : ∀ x y n, (b x y n : ZMod 2) = b₂ x y n) {e : levelHomology b Flavour.hat.levels}
    {e₂ : levelHomology b₂ Flavour.hat.levels} (he : IsModTwoReduction e e₂)
    (h : IsHomogeneousModulo M N e) : IsHomogeneousModulo M N e₂ := by
  obtain ⟨k, v, hv, hk, rfl⟩ := h
  have hv₂ : Module.AEval'.of (lowerLevel (ZMod 2) G Flavour.hat.levels)
      (ContactCurves.CobordismReduction.mapTwo _ v) ∈
      stableCycles (lowerLevel (ZMod 2) G Flavour.hat.levels)
        (levelDifferential b₂ Flavour.hat.levels) := by
    rw [PolynomialHomology.mem_stableCycles
      (ContactCurves.CobordismReduction.commute_lowerLevel_hat b₂),
      ← ContactCurves.CobordismReduction.mapTwo_levelDifferential hb,
      (PolynomialHomology.mem_stableCycles
        (ContactCurves.CobordismReduction.commute_lowerLevel_hat b)).1 hv, map_zero]
  refine ⟨k, _, hv₂, fun p hp => hk p (Finsupp.mem_support_iff.2 fun h0 => ?_), ?_⟩
  · exact Finsupp.mem_support_iff.1 hp (by simp [h0])
  · exact (ContactCurves.CobordismReduction.existsUnique_isModTwoReduction_hat hb _).unique
      ⟨⟨_, hv⟩, ⟨_, hv₂⟩, rfl, by simp, rfl⟩ he

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
