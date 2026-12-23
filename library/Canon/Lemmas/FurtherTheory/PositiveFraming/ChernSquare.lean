/-
The square of the first Chern class of a class of triangles is unique.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.Signature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex

/-!
# The square of the first Chern class

On a pointed triple a class of triangles has at most one square of the first Chern class, and so at
most one number `(c₁² - 2 χ - 3 σ) / 4`, whatever dual domain computes it.  When one domain of
square `k ≠ 0` spans all of them rationally, a class of value `l` on it has the square `l² / k`, for
a form of either sign.

## Main results

* `FloerAnalysis.HasTriangleChernSquare.unique`: the square is unique.
* `FloerAnalysis.HasTriangleShift.unique`: the number `(c₁² - 2 χ - 3 σ) / 4` is unique.
* `FloerAnalysis.IsPointedTriple.hasTriangleChernSquare_iff`: the square in rank one.
-/

open scoped Manifold
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}

omit [Nonempty S] in
/-- The domains of an intersection number are periodic. -/
theorem HasIntersectionPairing.isTriplyPeriodicDomain {P P' : S → ℤ} {q : ℤ}
    (h : HasIntersectionPairing a b c z P P' q) :
    IsTriplyPeriodicDomain a b c z P ∧ IsTriplyPeriodicDomain a b c z P' := by
  obtain ⟨_, _, _, _, _, _, h₁, h₂, -⟩ := h
  exact ⟨⟨_, _, _, h₁⟩, _, _, _, h₂⟩

omit [Nonempty S] in
/-- Two domains of a pointed triple have one intersection number. -/
theorem HasIntersectionPairing.unique (hS : HasFreeSides a b c) {P P' : S → ℤ} {q q' : ℤ}
    (h : HasIntersectionPairing a b c z P P' q) (h' : HasIntersectionPairing a b c z P P' q') :
    q = q' := by
  obtain ⟨_, _, _, _, _, _, h₁, h₂, e⟩ := h'
  exact (h.eq_sum hS h₁ h₂ (fun _ _ => rfl) fun _ _ => rfl).trans e.symm

/-- **A class of triangles has at most one square** of its first Chern class. -/
theorem HasTriangleChernSquare.unique (hT : IsPointedTriple a b c z) {q q' : ℚ}
    (h : HasTriangleChernSquare z ψ q) (h' : HasTriangleChernSquare z ψ q') : q = q' := by
  obtain ⟨R, m, Q, hm, hQ, hR, rfl⟩ := h
  obtain ⟨R', m', Q', hm', hQ', hR', rfl⟩ := h'
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ {P P' : S → ℤ} {k : ℤ}, HasIntersectionPairing a b c z P P' k → k = 0 := by
      rintro _ _ _ ⟨_, _, _, _, _, _, -, -, rfl⟩
      simp
    rw [h0 hQ, h0 hQ']
    simp
  have hS := FloerTheory.AbsoluteGrading.hasFreeSides_of_isPointedTriple hT
  obtain ⟨L, -, -, hL⟩ :=
    (FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos hd hT).exists_pairing ψ
  have pR := hQ.isTriplyPeriodicDomain.1
  have pR' := hQ'.isTriplyPeriodicDomain.1
  obtain ⟨l₁, c₁, i₁⟩ := hR R pR
  obtain ⟨l₂, c₂, i₂⟩ := hR R' pR'
  obtain ⟨l₃, c₃, i₃⟩ := hR' R pR
  obtain ⟨l₄, c₄, i₄⟩ := hR' R' pR'
  obtain rfl : l₃ = l₁ := ((hL R pR _).1 c₃).trans ((hL R pR _).1 c₁).symm
  obtain rfl : l₄ = l₂ := ((hL R' pR' _).1 c₄).trans ((hL R' pR' _).1 c₂).symm
  have e₁ : Q = m * l₃ := hQ.unique hS i₁
  have e₂ : Q' = m' * l₄ := hQ'.unique hS i₄
  have e₃ : m * l₄ = m' * l₃ := i₂.unique hS (i₃.symm hT)
  have hm₀ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm.ne'
  have hm₀' : (m' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm'.ne'
  have e₄ : (m : ℚ) * l₄ = m' * l₃ := by exact_mod_cast e₃
  rw [e₁, e₂]
  push_cast
  field_simp
  linarith

/-- **A class of triangles has at most one number** `(c₁² - 2 χ - 3 σ) / 4`. -/
theorem HasTriangleShift.unique {n : ℕ} {r r' : ℚ} (h : HasTriangleShift z n ψ r)
    (h' : HasTriangleShift z n ψ r') : r = r' := by
  obtain ⟨hT, q, σ, hq, hσ, rfl⟩ := h
  obtain ⟨-, q', σ', hq', hσ', rfl⟩ := h'
  rw [hq.unique hT.1 hq', hT.1.existsUnique_isTripleSignature.unique hσ hσ']

/-- The value of a class on a rational multiple of a domain. -/
theorem HasQuadraticIndex.mul_pairing (hQ : HasQuadraticIndex a b c z x y v) {T P : S → ℤ}
    {m r l l' : ℤ} (hT : HasTriangleChernPairing z ψ T l') (hP : HasTriangleChernPairing z ψ P l)
    (pT : IsTriplyPeriodicDomain a b c z T) (pP : IsTriplyPeriodicDomain a b c z P)
    (h : ∀ p ∈ offTriple a b c, m * T p = r * P p) : m * l' = r * l := by
  obtain ⟨L, hadd, hcongr, hL⟩ := hQ.exists_pairing ψ
  let V : AddSubgroup (S → ℤ) :=
    { carrier := {T | IsTriplyPeriodicDomain a b c z T}
      add_mem' := fun h h' => h.add h'
      zero_mem' := by simpa using pP.combination 0 0 pP
      neg_mem' := fun h => h.neg }
  let Lh : V →+ ℤ := AddMonoidHom.mk' (fun T => L T) fun T T' => hadd _ _ T.2 T'.2
  have e₁ : Lh (m • ⟨T, pT⟩) = m * l' := by
    rw [map_zsmul, (hL T pT _).1 hT]
    rfl
  have e₂ : Lh (r • ⟨P, pP⟩) = r * l := by
    rw [map_zsmul, (hL P pP _).1 hP]
    rfl
  rw [← e₁, ← e₂]
  exact hcongr _ _ (m • (⟨T, pT⟩ : V)).2 (r • (⟨P, pP⟩ : V)).2 fun p hp => by simpa using h p hp

/-- **The square in rank one**: when the domain `P` of square `k ≠ 0` spans all periodic domains
rationally, a class of value `l` on `P` has the square `l² / k`. -/
theorem IsPointedTriple.hasTriangleChernSquare_iff (hT : IsPointedTriple a b c z) (hd : 0 < d)
    {P : S → ℤ} {k l : ℤ} (hP : HasIntersectionPairing a b c z P P k) (hk : k ≠ 0)
    (hspan : ∀ T, IsTriplyPeriodicDomain a b c z T →
      ∃ m r : ℤ, m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * T p = r * P p)
    (hl : HasTriangleChernPairing z ψ P l) (q : ℚ) :
    HasTriangleChernSquare z ψ q ↔ q = (l : ℚ) ^ 2 / k := by
  suffices h : HasTriangleChernSquare z ψ ((l : ℚ) ^ 2 / k) from
    ⟨fun h' => h'.unique hT h, fun e => e ▸ h⟩
  have hS := FloerTheory.AbsoluteGrading.hasFreeSides_of_isPointedTriple hT
  have hQ : HasQuadraticIndex a b c z x y v :=
    FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos hd hT
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
  have pP := hP.isTriplyPeriodicDomain.1
  have pR : IsTriplyPeriodicDomain a b c z ((l * k) • P) := by
    simpa using pP.combination (l * k) 0 pP
  have key : ∀ {T : S → ℤ} {i m r : ℤ}, HasIntersectionPairing a b c z ((l * k) • P) T i →
      (∀ p ∈ offTriple a b c, m * T p = r * P p) →
      m * i = l * k * (k * r) := fun {T i m r} h e => by
    simpa [Matrix.mulVec, dotProduct] using h.eq_linearCombination hS (fun _ : Fin 1 => pP)
      (M := fun _ _ => k) (fun _ _ => hP) (m := 1) (m' := m) (fun _ => l * k) (fun _ => r)
      (fun p _ => by simp) fun p hp => by simpa using e p hp
  obtain ⟨Q, hQQ⟩ := pR.exists_intersectionPairing pR
  refine ⟨_, k * k, Q, mul_self_pos.2 hk, hQQ, fun T pT => ⟨L T, (hL T pT _).2 rfl, ?_⟩, ?_⟩
  · obtain ⟨m, r, hm, e⟩ := hspan T pT
    obtain ⟨i, hi⟩ := pR.exists_intersectionPairing pT
    have e₁ := key hi e
    have e₂ := hQ.mul_pairing ((hL T pT _).2 rfl) hl pT pP e
    have : i = k * k * L T := mul_left_cancel₀ hm (by linear_combination e₁ - k * k * e₂)
    exact this ▸ hi
  · have e := key hQQ (m := 1) (r := l * k) fun p _ => by simp
    have hk' : (k : ℚ) ≠ 0 := Int.cast_ne_zero.2 hk
    rw [one_mul] at e
    rw [e]
    push_cast
    field_simp

end FloerAnalysis
