/-
The product of the corners of the twisted surgery triangle is zero.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductClasses

/-!
# The product is zero

At a second corner of the residue `k` the triangles of non-zero weight are those of the two
reference triangles at the windows of `k`, one with the first corner of that window and one with
that of the next.  They end at one third corner, have one label and are oddly many each, so in
characteristic two the sum over all first corners vanishes.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.product_cases`: the triangles that weigh.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.product_sum_eq_zero`: the sum vanishes.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen exponentOf_eq)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- A reference triangle serves for the windows moved by the periods. -/
theorem IsCornerReference.exists_add_mul {k : Fin q} {w v : ℤ} (r : ℤ)
    {ψ₀ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner (n * w)).1 (D.secondCorner k).1 (D.thirdCorner k).1} {f₀ : S → ℤ}
    (h : D.IsCornerReference p k w v ψ₀ f₀) :
    ∃ ψ₁, D.IsCornerReference p k (w + q * r) (v + q * r) ψ₁ f₀ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have e : D.firstCorner (n * (w + q * r)) = D.firstCorner (n * w) := by
    rw [show n * (w + q * r) = n * w + n * r * q by ring, D.firstCorner_add_mul]
  have hval : cornerValues m a (w + q * r) (v + q * r) = cornerValues m a w v := by
    simp only [cornerValues, add_left_inj]
  unfold IsCornerReference
  rw [hval, e]
  exact ⟨ψ₀, h₁, h₂, h₃, h₄, h₅⟩

variable (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
  (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η) (hη : b + ε * q ≤ F.s₀ + η / 2)
  (hι : Topology.IsEmbedding ι)

include Pf G hη hι

/-- **The triangles of non-zero weight** at the second corner of the window `V` vanish where one
of the two references does; those that vanish there have its corners and the label of both. -/
theorem product_cases {N : ℕ} (hN : 0 < N) (hNa : N ≤ a) (hNm : N + a + 1 ≤ m)
    (href : ∀ (k : Fin q) (w v : ℤ), v = w ∨ v = w - 1 →
      strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) →
      strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) →
      ∃ ψ₀ f₀, D.IsCornerReference p k w v ψ₀ f₀)
    {k : Fin q} {V : ℤ} (hkV : (q : ℤ) ∣ ((k : ℕ) : ℤ) - n * V)
    {ψ₀ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner (n * V)).1 (D.secondCorner k).1 (D.thirdCorner k).1} {f₀ : S → ℤ}
    (h₀ : D.IsCornerReference p k V V ψ₀ f₀)
    {ψ₁ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner (n * (V + 1))).1 (D.secondCorner k).1 (D.thirdCorner k).1} {f₁ : S → ℤ}
    (h₁ : D.IsCornerReference p k (V + 1) V ψ₁ f₁)
    {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hnn : ∀ x y v (s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ) F.core L x y v),
      ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core, ∀ r, IsTriangleMultiplicity u s.1.1 r → 0 ≤ r)
    {i : ℤ} {v : Gen (shiftedFamily F φ γ) F.core}
    (s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ) F.core L (D.firstCorner i)
      (D.secondCorner k) v) :
    ((∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core, f₀ u = 0 → IsTriangleMultiplicity u s.1.1 0) →
      ((q : ℤ) ∣ i - n * V ∧ v = D.thirdCorner k ∧
        triangleWeight (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
          (twistedPoints F p) L s = AddMonoidAlgebra.single ((m - a - 1 : ℕ) : ZMod m) 1) ∧
      ¬ ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core, f₁ u = 0 → IsTriangleMultiplicity u s.1.1 0) ∧
    ((∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core, f₁ u = 0 → IsTriangleMultiplicity u s.1.1 0) →
      (q : ℤ) ∣ i - n * (V + 1) ∧ v = D.thirdCorner k ∧
        triangleWeight (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
          (twistedPoints F p) L s = AddMonoidAlgebra.single ((m - a - 1 : ℕ) : ZMod m) 1) ∧
    (triangleWeight (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
          (twistedPoints F p) L s ≠ 0 →
      (∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core, f₀ u = 0 → IsTriangleMultiplicity u s.1.1 0) ∨
      ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core, f₁ u = 0 → IsTriangleMultiplicity u s.1.1 0) := by
  have hp3 := D.twistedPoints_mem_tripleOutside Pf G
  obtain ⟨-, -, hf₀p, hval₀, -⟩ := id h₀
  obtain ⟨-, -, hf₁p, hval₁, -⟩ := id h₁
  simp only [cornerValues, if_pos, Prod.ext_iff] at hval₀
  rw [cornerValues, if_neg (by omega), Prod.ext_iff] at hval₁
  simp only at hval₁
  obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities s.1.1
  have hgu : ∀ {u}, u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core → ∀ r, IsTriangleMultiplicity u s.1.1 r ↔ r = g u := fun {u} hu r => by
    obtain ⟨e₁, e₂, e₃⟩ := notMem_range_of_three hu
    exact ⟨fun h => (existsUnique_isTriangleMultiplicity e₁ e₂ e₃ s.1.1).unique h
      (hg u e₁ e₂ e₃), fun h => h ▸ hg u e₁ e₂ e₃⟩
  have hg0 : ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core, 0 ≤ g u := fun u hu => hnn _ _ _ s u hu _ ((hgu hu _).2 rfl)
  have hwt : triangleWeight (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ)
      F.core (twistedPoints F p) L s = AddMonoidAlgebra.single
        (((g (twistedPoints F p 2)).toNat : ZMod m) - ((g (twistedPoints F p 1)).toNat : ZMod m))
        (AdjoinRoot.root _ ^ (g p).toNat) := by
    have he : ∀ r, triangleExponent (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
        (twistedPoints F p) s.1.1 r = (g (twistedPoints F p r)).toNat := fun r =>
      exponentOf_eq (n := fun r => g (twistedPoints F p r)) (fun j r => hgu (hp3 j).1 r) r
    rw [triangleWeight, weight_twistedValue, he 0, he 1, he 2]
    rfl
  -- below the bound it is one of the two references
  have hclass : g p < N →
      ((q : ℤ) ∣ i - n * V ∧ v = D.thirdCorner k ∧ g p = 0 ∧ ∀ u ∉ circleSet
        (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core,
          g u = f₀ u) ∨
      ((q : ℤ) ∣ i - n * (V + 1) ∧ v = D.thirdCorner k ∧ g p = 0 ∧ ∀ u ∉ circleSet
        (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core,
          g u = f₁ u) := by
    intro hlt
    obtain ⟨w, u, hwu, ⟨l', hl'⟩, ⟨l, hl⟩, hv, hgp, hdom⟩ :=
      D.product_classes Pf G hη hι href hNa hNm s.1.2 hg hg0 hlt
    obtain ⟨r, hr⟩ : (q : ℤ) ∣ u - V := D.first.strands.coprime.dvd_of_dvd_mul_left (by
      obtain ⟨l₀, hl₀⟩ := hkV
      exact ⟨l₀ - l, by linear_combination hl₀ - hl⟩)
    obtain rfl : u = V + q * r := by omega
    rcases hwu with hwu | hwu
    · obtain rfl : w = V + q * r := hwu.symm
      obtain ⟨ψ, hψ⟩ := IsCornerReference.exists_add_mul D r h₀
      exact Or.inl ⟨⟨l' + n * r, by linear_combination hl'⟩, hv, hgp, hdom ψ _ hψ⟩
    · obtain rfl : w = V + 1 + q * r := by omega
      obtain ⟨ψ, hψ⟩ := IsCornerReference.exists_add_mul D r h₁
      exact Or.inr ⟨⟨l' + n * r, by linear_combination hl'⟩, hv, hgp, hdom ψ _ hψ⟩
  have hzero : ∀ {f : S → ℤ}, (∀ u ∉ circleSet (shiftedFamily F φ γ) ∪
      circleSet (fractionalFamily F δ) ∪ circleSet F.core, f u = 0 →
        IsTriangleMultiplicity u s.1.1 0) → ∀ j, f (twistedPoints F p j) = 0 →
          g (twistedPoints F p j) = 0 := fun hb j hj =>
    ((hgu (hp3 j).1 0).1 (hb _ (hp3 j).1 hj)).symm
  refine ⟨fun hb => ?_, fun hb => ?_, fun h => ?_⟩
  · have hgp : g p = 0 := hzero hb 0 hf₀p
    have hg1 := hzero hb 1 hval₀.1
    rcases hclass (by omega) with ⟨hd, hv, -, hdom⟩ | ⟨-, -, -, hdom⟩
    · refine ⟨⟨hd, hv, ?_⟩, fun hb' => ?_⟩
      · rw [hwt, hgp, Int.toNat_zero, pow_zero, hg1, hdom _ (hp3 2).1, hval₀.2, Int.toNat_zero,
          Nat.cast_zero, sub_zero, show ((m : ℤ) - a - 1).toNat = m - a - 1 by omega]
      · have := hzero hb' 2 hval₁.2
        rw [hdom _ (hp3 2).1, hval₀.2] at this
        omega
    · rw [hdom _ (hp3 1).1, hval₁.1] at hg1
      omega
  · have hgp : g p = 0 := hzero hb 0 hf₁p
    have hg2 := hzero hb 2 hval₁.2
    rcases hclass (by omega) with ⟨-, -, -, hdom⟩ | ⟨hd, hv, -, hdom⟩
    · rw [hdom _ (hp3 2).1, hval₀.2] at hg2
      omega
    · refine ⟨hd, hv, ?_⟩
      rw [hwt, hgp, Int.toNat_zero, pow_zero, hg2, hdom _ (hp3 1).1, hval₁.1, Int.toNat_zero,
        Nat.cast_zero, zero_sub, show ((a : ℤ) + 1).toNat = a + 1 by omega]
      refine congrArg (fun x => AddMonoidAlgebra.single x (1 : TruncatedPolynomial N))
        (neg_eq_of_add_eq_zero_left ?_)
      rw [← Nat.cast_add, show m - a - 1 + (a + 1) = m by omega, ZMod.natCast_self]
  · have hlt : g p < N := by
      by_contra hle
      refine h ?_
      have hroot : (AdjoinRoot.root ((Polynomial.X : Polynomial (ZMod 2)) ^ N)) ^ N = 0 := by
        rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
      rw [hwt, pow_eq_zero_of_le (by omega) hroot, AddMonoidAlgebra.single_zero]
    rcases hclass hlt with ⟨-, -, -, hdom⟩ | ⟨-, -, -, hdom⟩
    · exact Or.inl fun u hu h0 => (hgu hu 0).2 (by rw [hdom u hu, h0])
    · exact Or.inr fun u hu h0 => (hgu hu 0).2 (by rw [hdom u hu, h0])

/-- **The product of the corners is zero** for a family whose triangles are non-negative, if at
both reference triangles of every residue they are oddly many. -/
theorem product_sum_eq_zero {N : ℕ} (hN : 0 < N) (hNa : N ≤ a) (hNm : N + a + 1 ≤ m)
    {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hnn : ∀ x y v (s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ) F.core L x y v),
      ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core, ∀ r, IsTriangleMultiplicity u s.1.1 r → 0 ≤ r)
    (href : ∀ (k : Fin q) (w v : ℤ), v = w ∨ v = w - 1 →
      strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) →
      strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) →
      ∃ ψ₀ f₀, D.IsCornerReference p k w v ψ₀ f₀)
    (hodd : ∀ k : Fin q, ∃ V : ℤ, (q : ℤ) ∣ ((k : ℕ) : ℤ) - n * V ∧
      (∃ ψ₀ f₀, D.IsCornerReference p k V V ψ₀ f₀ ∧
        Odd (Nat.card {s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ) F.core L
            (D.firstCorner (n * V)) (D.secondCorner k) (D.thirdCorner k) //
          ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
            circleSet F.core, f₀ u = 0 → IsTriangleMultiplicity u s.1.1 0})) ∧
      ∃ ψ₁ f₁, D.IsCornerReference p k (V + 1) V ψ₁ f₁ ∧
        Odd (Nat.card {s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ) F.core L
            (D.firstCorner (n * (V + 1))) (D.secondCorner k) (D.thirdCorner k) //
          ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
            circleSet F.core, f₁ u = 0 → IsTriangleMultiplicity u s.1.1 0}))
    (k : Fin q) (v : Gen (shiftedFamily F φ γ) F.core) :
    ∑ i : Fin q, triangleSum (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ)
      F.core (twistedPoints F p) L (D.firstCorner ((i : ℕ) : ℤ)) (D.secondCorner k) v = 0 := by
  classical
  have hqz : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  obtain ⟨V, hkV, ⟨ψ₀, f₀, h₀, o₀⟩, ψ₁, f₁, h₁, o₁⟩ := hodd k
  have main := fun (i : ℤ) (s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ) F.core L
      (D.firstCorner i) (D.secondCorner k) v) =>
    D.product_cases Pf G hη hι (i := i) hN hNa hNm href (k := k) (V := V) hkV h₀ h₁ hnn s
  set c₀ : TwistedRing N m := AddMonoidAlgebra.single ((m - a - 1 : ℕ) : ZMod m) 1
  set card : ℤ → (S → ℤ) → ℕ := fun i f => Nat.card {s : Triangle (shiftedFamily F φ γ)
    (fractionalFamily F δ) F.core L (D.firstCorner i) (D.secondCorner k) v //
      ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core, f u = 0 → IsTriangleMultiplicity u s.1.1 0}
  have hodd' : ∀ {W : ℤ} {f : S → ℤ}, Odd (Nat.card {s : Triangle (shiftedFamily F φ γ)
      (fractionalFamily F δ) F.core L (D.firstCorner (n * W)) (D.secondCorner k) (D.thirdCorner k)
        //
        ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
          circleSet F.core, f u = 0 → IsTriangleMultiplicity u s.1.1 0}) →
      ∀ i : ℤ, (q : ℤ) ∣ i - n * W → v = D.thirdCorner k → Odd (card i f) := by
    rintro W f ho i ⟨l', hl'⟩ rfl
    have e : D.firstCorner i = D.firstCorner (n * W) := by
      rw [show i = n * W + l' * q by linear_combination hl', D.firstCorner_add_mul]
    simp only [card]
    rw [e]
    exact ho
  -- the sum at one first corner
  have hrow : ∀ i : ℤ, triangleSum (twistedValue N m) (shiftedFamily F φ γ)
      (fractionalFamily F δ) F.core (twistedPoints F p) L (D.firstCorner i) (D.secondCorner k) v =
        ((card i f₀ + card i f₁ : ℕ) : TwistedRing N m) * c₀ := by
    intro i
    have hfin : ∀ {W : ℤ} {f : S → ℤ}, (∀ s : Triangle (shiftedFamily F φ γ)
        (fractionalFamily F δ) F.core L (D.firstCorner i) (D.secondCorner k) v,
        (∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
          circleSet F.core, f u = 0 → IsTriangleMultiplicity u s.1.1 0) →
            (q : ℤ) ∣ i - n * W ∧ v = D.thirdCorner k) →
        ((q : ℤ) ∣ i - n * W → v = D.thirdCorner k → Odd (card i f)) →
        {s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ) F.core L (D.firstCorner i)
          (D.secondCorner k) v | ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪
            circleSet (fractionalFamily F δ) ∪ circleSet F.core,
              f u = 0 → IsTriangleMultiplicity u s.1.1 0}.Finite := by
      intro W f hd ho
      by_contra hinf
      obtain ⟨s, hs⟩ := (Set.Infinite.nonempty hinf)
      have := Nat.finite_of_card_ne_zero (ho (hd s hs).1 (hd s hs).2).pos.ne'
      exact hinf (Set.finite_coe_iff.1 this)
    have s₀ := hfin (W := V) (f := f₀) (fun s h => ⟨((main i s).1 h).1.1, ((main i s).1 h).1.2.1⟩)
      fun h h' => hodd' o₀ i h h'
    have s₁ := hfin (W := V + 1) (f := f₁)
      (fun s h => ⟨((main i s).2.1 h).1, ((main i s).2.1 h).2.1⟩) fun h h' => hodd' o₁ i h h'
    have hdisj : Disjoint s₀.toFinset s₁.toFinset := Finset.disjoint_left.2 fun s h h' =>
      ((main i s).1 (s₀.mem_toFinset.1 h)).2 (s₁.mem_toFinset.1 h')
    rw [triangleSum, finsum_eq_sum_of_support_subset _ (s := s₀.toFinset ∪ s₁.toFinset)
        (fun s h => ((main i s).2.2 h).elim
          (fun h => Finset.mem_union_left _ (s₀.mem_toFinset.2 h))
          fun h => Finset.mem_union_right _ (s₁.mem_toFinset.2 h)),
      Finset.sum_congr rfl (g := fun _ => c₀) fun s h => (Finset.mem_union.1 h).elim
        (fun h => ((main i s).1 (s₀.mem_toFinset.1 h)).1.2.2)
        fun h => ((main i s).2.1 (s₁.mem_toFinset.1 h)).2.2,
      Finset.sum_const, nsmul_eq_mul, Finset.card_union_of_disjoint hdisj,
      ← Nat.card_eq_card_finite_toFinset, ← Nat.card_eq_card_finite_toFinset]
    rfl
  simp only [hrow]
  rw [← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_add_distrib]
  by_cases hv : v = D.thirdCorner k
  swap
  · have e₀ : ∀ i, card i f₀ = 0 := fun i => Nat.card_eq_zero.2 (Or.inl ⟨fun s =>
      hv ((main i s.1).1 s.2).1.2.1⟩)
    have e₁ : ∀ i, card i f₁ = 0 := fun i => Nat.card_eq_zero.2 (Or.inl ⟨fun s =>
      hv ((main i s.1).2.1 s.2).2.1⟩)
    simp [e₀, e₁]
  have hcol : ∀ {W : ℤ} {f : S → ℤ}, (∀ i : ℤ, ∀ s : {s : Triangle (shiftedFamily F φ γ)
      (fractionalFamily F δ) F.core L (D.firstCorner i) (D.secondCorner k) v //
        ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
          circleSet F.core, f u = 0 → IsTriangleMultiplicity u s.1.1 0}, (q : ℤ) ∣ i - n * W) →
      (∀ i : ℤ, (q : ℤ) ∣ i - n * W → Odd (card i f)) →
      Odd (∑ i : Fin q, card ((i : ℕ) : ℤ) f) := by
    intro W f hd ho
    set i₀ : Fin q := ⟨(n * W % q).toNat, by
      have := Int.emod_nonneg (n * W) hqz.ne'
      have := Int.emod_lt_of_pos (n * W) hqz
      omega⟩
    have hval : ((i₀ : ℕ) : ℤ) = n * W % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')
    rw [Finset.sum_eq_single i₀ (fun j _ hj => ?_) (by simp)]
    · exact ho _ ⟨-(n * W / q), by rw [hval, Int.emod_def]; ring⟩
    · refine Nat.card_eq_zero.2 (Or.inl ⟨fun s => hj (Fin.ext ?_)⟩)
      have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hd _ s))
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2), ← hval] at h
      exact_mod_cast h
  obtain ⟨j₀, hj₀⟩ := hcol (fun i s => ((main i s.1).1 s.2).1.1) fun i h => hodd' o₀ i h hv
  obtain ⟨j₁, hj₁⟩ := hcol (fun i s => ((main i s.1).2.1 s.2).1) fun i h => hodd' o₁ i h hv
  have h2 : (2 : TwistedRing N m) = 0 := by rw [← one_add_one_eq_two, ZModModule.add_self]
  rw [hj₀, hj₁, show 2 * j₀ + 1 + (2 * j₁ + 1) = 2 * (j₀ + j₁ + 1) by ring, Nat.cast_mul,
    Nat.cast_two, h2, zero_mul, zero_mul]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
