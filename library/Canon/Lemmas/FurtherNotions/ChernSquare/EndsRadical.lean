/-
The radical of the intersection form of a triple comes from its ends.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.TripleClasses
import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.FreeSides

/-!
# The radical comes from the ends

On a pointed triple of positive genus with a class of triangles, a periodic domain with intersection
number zero with all periodic domains has a multiple which is a sum of domains that each have a
boundary on two of the families only.  Indeed the classes of the circles of the families span
Lagrangians `A`, `B`, `C` of the first homology, and the elements of `B` orthogonal to
`C ∩ (A + B)` are in `C + A ∩ B`.

So a first Chern class that vanishes on the domains of the ends vanishes on the radical.

## Main results

* `FurtherNotions.ChernSquare.orthogonal_inf_sup`: the linear algebra of three Lagrangians.
* `FurtherNotions.ChernSquare.exists_sum_of_radical`: the sum.
* `FurtherNotions.ChernSquare.hasTriangleChernPairing_zero_of_ends`: the first Chern class.
-/

open scoped Manifold ContDiff
open Set Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherNotions.ChernSquare

/-- **Three Lagrangians.**  The orthogonal space of `C ∩ (A + B)` is `C + A ∩ B`. -/
theorem orthogonal_inf_sup {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : LinearMap.BilinForm K V} (hn : Q.Nondegenerate) (hr : Q.IsRefl)
    {A B C : Submodule K V} (hA : Q.orthogonal A = A) (hB : Q.orthogonal B = B)
    (hC : Q.orthogonal C = C) : Q.orthogonal (C ⊓ (A ⊔ B)) = C ⊔ A ⊓ B := by
  have hsup : ∀ X Y : Submodule K V, Q.orthogonal (X ⊔ Y) = Q.orthogonal X ⊓ Q.orthogonal Y :=
    fun X Y => le_antisymm (le_inf (Q.orthogonal_le le_sup_left) (Q.orthogonal_le le_sup_right))
      fun v hv w hw => by
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
        rw [map_add, LinearMap.add_apply, hv.1 x hx, hv.2 y hy, add_zero]
  have h : Q.orthogonal (A ⊓ B) = A ⊔ B := by
    conv_lhs => rw [← hA, ← hB, ← hsup]
    exact LinearMap.BilinForm.orthogonal_orthogonal hn hr _
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hn hr (C ⊔ A ⊓ B), hsup, hC, h]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

/-- **The radical comes from the ends.**  A periodic domain with intersection number zero with all
periodic domains has a non-zero multiple which off the circles is a sum of three periodic domains,
without boundary on `a`, on `b` and on `c`. -/
theorem exists_sum_of_radical (hd : 0 < d) (hT : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {R : S → ℤ} (pR : IsTriplyPeriodicDomain a b c z R)
    (hR : ∀ P, IsTriplyPeriodicDomain a b c z P → HasIntersectionPairing a b c z R P 0) :
    ∃ (m : ℤ) (P : Fin 3 → S → ℤ), m ≠ 0 ∧ (∃ jb jc, HasPeriodicBoundary a b c z (P 0) 0 jb jc) ∧
      (∃ ja jc, HasPeriodicBoundary a b c z (P 1) ja 0 jc) ∧
      (∃ ja jb, HasPeriodicBoundary a b c z (P 2) ja jb 0) ∧
      ∀ p ∈ offTriple a b c, m * R p = ∑ i, P i p := by
  have := hT.1.compactSpace
  have hS := hasFreeSides_of_isPointedTriple hT
  obtain ⟨ja, jb, jc, hRb⟩ := pR
  obtain ⟨Q, hQ, halt, hn, hfin, hdim⟩ := exists_intersectionForm_of_system ℚ hT.1 hT.2.1
  have hr : Q.IsRefl := LinearMap.BilinForm.IsAlt.isRefl halt
  set A := systemSpan ℚ hT.2.1
  set B := systemSpan ℚ hT.2.2.1
  set C := systemSpan ℚ hT.2.2.2.1
  -- the class determines an integral combination of the circles of one family
  have hinj : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) {j j' : Fin d → ℤ},
      ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) =
        ∑ i, (j' i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) → j = j' := fun hg j j' h =>
    funext fun i => Int.cast_injective
      ((linearIndependent_circleClass ℚ hg).eq_coords_of_eq h i)
  have hmem : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) (j : Fin d → ℤ),
      ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) ∈ systemSpan ℚ hg := fun hg j =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set α := ∑ i, (ja i : ℚ) • circleClass ℚ (circleMap (hT.2.1.1 i))
  set β := ∑ i, (jb i : ℚ) • circleClass ℚ (circleMap (hT.2.2.1.1 i))
  set γ := ∑ i, (jc i : ℚ) • circleClass ℚ (circleMap (hT.2.2.2.1.1 i))
  have hsum : α + β + γ = 0 := LinearMap.ext fun u => by
    have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hRb) u
    simp only [α, β, γ, LinearMap.add_apply, sum_smul_circleClass_apply,
      LinearMap.zero_apply] at h ⊢
    exact_mod_cast h
  -- the class on `b` is orthogonal to the classes on `c` of all periodic domains
  have hβ : β ∈ Q.orthogonal (C ⊓ (A ⊔ B)) := fun φ hφ => by
    obtain ⟨hφC, hφ⟩ := hφ
    obtain ⟨φa, hφa, φb, hφb, e⟩ := Submodule.mem_sup.1 hφ
    obtain ⟨m, ka, kb, kc, P, hm, -, -, ec, hP, -⟩ := exists_periodicBoundary_of_sum_eq_zero hT hd ψ
      (neg_mem hφa) (neg_mem hφb) hφC (by rw [← e]; abel)
    have h := (hR P ⟨_, _, _, hP⟩).eq_sum hS hRb hP (fun _ _ => rfl) fun _ _ => rfl
    have h' := hQ.sum_apply hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.2.2.1 jb kc
    rw [← ec, ← h, Int.cast_zero, map_smul, smul_eq_mul] at h'
    exact hr _ _ ((mul_eq_zero.1 h').resolve_left (Int.cast_ne_zero.2 hm))
  rw [orthogonal_inf_sup hn hr (hQ.orthogonal_systemSpan hn hdim hT.2.1)
    (hQ.orthogonal_systemSpan hn hdim hT.2.2.1) (hQ.orthogonal_systemSpan hn hdim hT.2.2.2.1)] at hβ
  obtain ⟨κ, hκ, δ, ⟨hδA, hδB⟩, e⟩ := Submodule.mem_sup.1 hβ
  have hκB : κ ∈ B := eq_sub_of_add_eq e ▸ sub_mem (hmem hT.2.2.1 jb) hδB
  -- the three parts
  obtain ⟨m₁, a₁, b₁, c₁, P₁, hm₁, ea₁, eb₁, ec₁, hP₁, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ (neg_mem hδA) hδB (zero_mem C) (by abel)
  obtain ⟨m₂, a₂, b₂, c₂, P₂, hm₂, ea₂, eb₂, ec₂, hP₂, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ (zero_mem A) hκB (neg_mem hκ) (by abel)
  obtain ⟨m₃, a₃, b₃, c₃, P₃, hm₃, ea₃, eb₃, ec₃, hP₃, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ (add_mem (hmem hT.2.1 ja) hδA) (zero_mem B)
      (add_mem (hmem hT.2.2.2.1 jc) hκ) (by linear_combination (norm := module) hsum + e)
  obtain rfl : c₁ = 0 := hinj hT.2.2.2.1 (by simp [← ec₁])
  obtain rfl : a₂ = 0 := hinj hT.2.1 (by simp [← ea₂])
  obtain rfl : b₃ = 0 := hinj hT.2.2.1 (by simp [← eb₃])
  set m := m₁ * m₂ * m₃ with hm
  have ea : m • ja = (m₁ * m₂) • a₃ + (m₂ * m₃) • a₁ := hinj hT.2.1 (by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, add_smul,
      mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← ea₁, ← ea₃, hm]
    module)
  have eb : m • jb = (m₁ * m₃) • b₂ + (m₂ * m₃) • b₁ := hinj hT.2.2.1 (by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, add_smul,
      mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← eb₁, ← eb₂, hm]
    linear_combination (norm := module) (-(m₁ * m₂ * m₃) : ℚ) • e)
  have ec : m • jc = (m₁ * m₃) • c₂ + (m₁ * m₂) • c₃ := hinj hT.2.2.2.1 (by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, add_smul,
      mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← ec₂, ← ec₃, hm]
    module)
  have hsmul : ∀ {P : S → ℤ} {ja jb jc : Fin d → ℤ} (n : ℤ),
      HasPeriodicBoundary a b c z P ja jb jc →
        HasPeriodicBoundary a b c z (n • P) (n • ja) (n • jb) (n • jc) := fun n h => by
    simpa using h.combination n 0 h
  have h₁ := hsmul (m₂ * m₃) hP₁
  have h₂ := hsmul (m₁ * m₃) hP₂
  have h₃ := hsmul (m₁ * m₂) hP₃
  rw [smul_zero] at h₁ h₂ h₃
  refine ⟨m, ![(m₁ * m₃) • P₂, (m₁ * m₂) • P₃, (m₂ * m₃) • P₁],
    mul_ne_zero (mul_ne_zero hm₁ hm₂) hm₃, ⟨_, _, h₂⟩, ⟨_, _, h₃⟩, ⟨_, _, h₁⟩, fun p hp => ?_⟩
  have hD := (hsmul m hRb).combination 1 (-1) ((h₂.combination 1 1 h₃).combination 1 1 h₁)
  simp only [ea, eb, ec, one_smul, zero_add, add_zero, neg_smul, add_neg_cancel] at hD
  have := hT.eq_zero_of_boundary_zero hD p hp
  simp [Fin.sum_univ_three] at this ⊢
  linarith

/-- **The first Chern class on the radical.**  If it vanishes on the periodic domains of the ends,
which have a boundary on two of the families only, then it vanishes on the domains with
intersection number zero with all domains. -/
theorem hasTriangleChernPairing_zero_of_ends (hd : 0 < d) (hT : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (h : ∀ P ja jb jc, HasPeriodicBoundary a b c z P ja jb jc → ja = 0 ∨ jb = 0 ∨ jc = 0 →
      HasTriangleChernPairing z ψ P 0) {R : S → ℤ} (pR : IsTriplyPeriodicDomain a b c z R)
    (hR : ∀ P, IsTriplyPeriodicDomain a b c z P → HasIntersectionPairing a b c z R P 0) :
    HasTriangleChernPairing z ψ R 0 := by
  have hQ : HasQuadraticIndex a b c z x y v := hasQuadraticIndex_of_pos hd hT
  obtain ⟨L, hadd, hcongr, hL⟩ := hQ.exists_pairing ψ
  obtain ⟨m, P, hm, ⟨jb, jc, h₀⟩, ⟨ja', jc', h₁⟩, ⟨ja'', jb'', h₂⟩, hP⟩ :=
    exists_sum_of_radical hd hT ψ pR hR
  have hPp : ∀ i, IsTriplyPeriodicDomain a b c z (P i) :=
    Fin.forall_fin_succ.2 ⟨⟨_, _, _, h₀⟩, Fin.forall_fin_two.2 ⟨⟨_, _, _, h₁⟩, ⟨_, _, _, h₂⟩⟩⟩
  have hP0 : ∀ i, HasTriangleChernPairing z ψ (P i) 0 :=
    Fin.forall_fin_succ.2 ⟨h _ _ _ _ h₀ (Or.inl rfl), Fin.forall_fin_two.2
      ⟨h _ _ _ _ h₁ (Or.inr (Or.inl rfl)), h _ _ _ _ h₂ (Or.inr (Or.inr rfl))⟩⟩
  have h1 := FloerTheory.GradingAgreement.hasTriangleChernPairing_sum hQ hPp (l := 0) hP0 1
  have h2 := FloerTheory.GradingAgreement.hasTriangleChernPairing_sum hQ (P := fun _ : Fin 1 => R)
    (fun _ => pR) (l := fun _ => L R) (fun _ => (hL R pR _).2 rfl) fun _ => m
  have q1 := IsTriplyPeriodicDomain.sum (1 : Fin 3 → ℤ) hPp
  have q2 := IsTriplyPeriodicDomain.sum (fun _ : Fin 1 => m) fun _ => pR
  have e := ((hL _ q2 _).1 h2).trans ((hcongr _ _ q2 q1 fun p hp => by simp [hP p hp]).trans
    ((hL _ q1 _).1 h1).symm)
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero] at e
  exact (hL R pR 0).2 ((mul_eq_zero.1 e).resolve_left hm).symm

end FurtherNotions.ChernSquare
