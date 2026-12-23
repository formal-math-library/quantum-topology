/-
Lemmas only: the parity of the greatest degree of the hat homology.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TestSign
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.TopDegree

/-!
# The parity of the greatest degree

Two diagrams have corresponding generators with the same signs, and homology in the same absolute
degrees with the same signs.  Count the degrees of both by one function on the generators.  Then the
greatest degrees of the two hat homologies have the same parity.

## Main results

* `FurtherNotions.KnotFloer.exists_isGreatest_classDegrees`: the greatest degree.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels
  HeegaardFloer.MaslovParity Finsupp FurtherNotions.LinkKnotFloer

noncomputable section

namespace FurtherNotions.KnotFloer

variable {D D' : PointedDiagram} {δ : PointedDegree}

/-- Degrees of homology, counted by a function or by the absolute degree. -/
theorem mem_classDegrees_iff_hasCycle {G : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {M : G → ℤ} {N : G → ℚ} {r : ℚ} {c : ℤ} (h : ∀ x, N x = r + (M x - c : ℤ)) (e : ℤ) :
    e ∈ classDegrees d M ↔ HasCycle N (r + (e - c : ℤ)) d := by
  have : {x | M x = e} = {x | N x = r + (e - c : ℤ)} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, h, add_right_inj, Int.cast_inj, sub_left_inj]
  rw [HasCycle, ← this]
  rfl

/-- When all generators are joined they have the signs of the parities of their degrees. -/
theorem mem_signSet_of_joined (hδ : IsMoveDegree δ) (hk : D.k = 1) {M : D.Generator → ℤ}
    (hM : ∀ x y m, D.HasDegreeDifference x y m → M x - M y = m)
    (hjoin : ∀ x y, ∃ m, D.HasDegreeDifference x y m) (x : D.Generator) :
    (∀ y, IsTorsionAt D y) ∧ (∀ y, δ D y = δ D x + (M y - M x : ℤ)) ∧
      ∀ y, y ∈ signSet δ D (δ D x) (torusSign D.lower D.upper x.1) := by
  have ht : ∀ y, IsTorsionAt D y := fun y m hm => by
    have := hM y y m hm
    omega
  refine ⟨ht, fun y => ?_, fun y => ?_⟩
  · obtain ⟨m, hm⟩ := hjoin y x
    rw [hM y x m hm, ← hδ.classes D hk y x m (ht y) hm]
    ring
  · obtain ⟨m, hm⟩ := hjoin x y
    exact mem_signSet_of_hasDegreeDifference hδ hk hm ⟨ht x, 0, by simp, by simp⟩

/-- **The parity of the greatest degree.**  The degrees of corresponding generators of the two
diagrams have the same parity. -/
theorem exists_isGreatest_classDegrees (hδ : IsMoveDegree δ) (hk : D.k = 1) (hk' : D'.k = 1)
    (hA : D.IsAdmissible) (hA' : D'.IsAdmissible)
    (hc : ∀ q r η, HasHat δ D (signSet δ D q η) r ↔ HasHat δ D' (signSet δ D' q η) r)
    (g : D.Generator ≃ D'.Generator)
    (hg : ∀ x, torusSign D'.lower D'.upper (g x).1 = torusSign D.lower D.upper x.1)
    {M : D.Generator → ℤ} {M' : D'.Generator → ℤ} (hMM' : ∀ x, Even (M' (g x) - M x))
    (hM : ∀ x y m, D.HasDegreeDifference x y m → M x - M y = m)
    (hM' : ∀ x y m, D'.HasDegreeDifference x y m → M' x - M' y = m)
    (hjoin : ∀ x y, ∃ m, D.HasDegreeDifference x y m)
    (hjoin' : ∀ x y, ∃ m, D'.HasDegreeDifference x y m) {𝒜 : AnalyticData D} {J : PlusPath D}
    (hJ : IsPlusRegular 𝒜 J) {𝒜' : AnalyticData D'} {J' : PlusPath D'} (hJ' : IsPlusRegular 𝒜' J')
    {c' : ℤ} (h : IsGreatest (classDegrees (D'.hatDifferential J') M') c') :
    ∃ c, IsGreatest (classDegrees (D.hatDifferential J) M) c ∧ c.negOnePow = c'.negOnePow := by
  obtain ⟨z, hz, -, hzr⟩ := h.1
  obtain ⟨x', hx'⟩ := support_nonempty_iff.2 fun h0 : z = 0 => hzr (h0 ▸ zero_mem _)
  replace hx' : M' x' = c' := (mem_supported _ _).1 hz hx'
  obtain ⟨ht', hδ', hS'⟩ := mem_signSet_of_joined hδ hk' hM' hjoin' x'
  obtain ⟨r, hr⟩ : ∃ r, δ D' x' = r := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, torusSign D'.lower D'.upper x'.1 = η := ⟨_, rfl⟩
  rw [hr, hη] at hS'
  have key' : ∀ e : ℤ, e ∈ classDegrees (D'.hatDifferential J') M' ↔
      HasHat δ D (signSet δ D r η) (r + (e - c' : ℤ)) := fun e => by
    rw [hc, hasHat_iff hδ hk' hA' ht' hS' hJ']
    refine mem_classDegrees_iff_hasCycle (fun y => ?_) e
    rw [← hr, ← hx', hδ']
  -- a generator of the first diagram
  obtain ⟨x, ⟨-, n, hn, hs⟩, hx⟩ := ((key' c').1 h.1).exists_eq hk
  obtain ⟨ht, hδM, hS⟩ := mem_signSet_of_joined hδ hk hM hjoin x
  rw [sub_self, Int.cast_zero, add_zero] at hx
  obtain rfl : n = 0 := by
    rw [hx] at hn
    have : (n : ℚ) = 0 := by linarith
    exact_mod_cast this
  rw [Int.negOnePow_zero, mul_one] at hs
  rw [hs, hx] at hS
  have key : ∀ e : ℤ, e ∈ classDegrees (D.hatDifferential J) M ↔
      HasHat δ D (signSet δ D r η) (r + (e - M x : ℤ)) := fun e => by
    rw [hasHat_iff hδ hk hA ht hS hJ]
    exact mem_classDegrees_iff_hasCycle (fun y => by rw [hδM, hx]) e
  have hshift : ∀ e : ℤ, e ∈ classDegrees (D.hatDifferential J) M ↔
      e - M x + c' ∈ classDegrees (D'.hatDifferential J') M' := fun e => by
    rw [key, key', add_sub_cancel_right]
  refine ⟨M x, ⟨(hshift _).2 (by simpa using h.1), fun e he => ?_⟩, ?_⟩
  · have := h.2 ((hshift e).1 he)
    omega
  · obtain ⟨m, hm⟩ := hjoin x (g.symm x')
    have h₁ := negOnePow_of_hasDegreeDifference hm
    rw [← hM _ _ _ hm, hs, ← hg (g.symm x'), g.apply_symm_apply, hη, Int.units_mul_self,
      Int.negOnePow_eq_one_iff] at h₁
    have h₂ := hMM' (g.symm x')
    rw [g.apply_symm_apply, hx'] at h₂
    rw [Int.negOnePow_eq_iff, ← sub_sub_sub_cancel_right _ _ (M (g.symm x'))]
    exact h₁.sub h₂

end FurtherNotions.KnotFloer
