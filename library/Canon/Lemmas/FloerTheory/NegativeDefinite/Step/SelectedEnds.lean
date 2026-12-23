/-
Chain maps of the triangles of classes that are invariant under splicing.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.NegativeDefiniteFilling.BasepointPotential

/-!
# Selected triangles at every multiplicity

Let finitely many discs and triangles of each multiplicity at the basepoint have evenly many
configurations over each class of index one.  A set of classes of triangles that is invariant
under splicing of discs then gives, with a cycle at the second corner, a chain map at every
multiplicity.  When the classes are sorted by a function that is invariant under splicing, these
chain maps add up to the count of all triangles, as the maps of the `Spin^c` structures of a
cobordism do.

## Main results

* `FloerTheory.NegativeDefinite.convolve_selectedLevelCount_comm`: the chain map of a selection.
* `FloerTheory.NegativeDefinite.finsum_selectedLevelCount`: the sum over all values of the sorting.
-/

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Degeneration
  FloerAnalysis.MinusTriangle FloerAnalysis.BasepointChange

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- Pairs of first and second pieces with multiplicities adding up to `n`, sorted by that of the
first piece. -/
theorem finite_and_natCard_split {ι : Type*} [Finite ι] {A B : ι → Type*}
    {mA : ∀ i, A i → ℤ → Prop} {mB : ∀ i, B i → ℤ → Prop}
    (hA : ∀ i a k k', mA i a k → mA i a k' → k = k')
    (hA0 : ∀ i a k, mA i a k → 0 ≤ k) (hB0 : ∀ i b k, mB i b k → 0 ≤ k)
    [∀ i k, Finite {a // mA i a k}] [∀ i k, Finite {b // mB i b k}]
    {C : (Σ i, A i × B i) → Prop} {n : ℤ}
    (hC : ∀ s, C s ↔ ∃ k l, k + l = n ∧ mA s.1 s.2.1 k ∧ mB s.1 s.2.2 l) :
    Finite {s // C s} ∧ (Nat.card {s // C s} : ZMod 2) =
      ∑ᶠ i, ∑ k ∈ Finset.Icc 0 n,
        (Nat.card {a // mA i a k} : ZMod 2) * Nat.card {b // mB i b (n - k)} := by
  have := Fintype.ofFinite ι
  let e : (Σ (i : ι) (k : ↥(Finset.Icc (0 : ℤ) n)),
      {a // mA i a k.1} × {b // mB i b (n - k.1)}) ≃ {s // C s} := Equiv.ofBijective
    (fun s => ⟨⟨s.1, s.2.2.1.1, s.2.2.2.1⟩,
      (hC _).2 ⟨s.2.1.1, n - s.2.1.1, by omega, s.2.2.1.2, s.2.2.2.2⟩⟩) ⟨by
        rintro ⟨i, ⟨k, hk⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨i', ⟨k', hk'⟩, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ e
        simp only at e
        cases e
        obtain rfl : k = k' := hA i a k k' ha ha'
        rfl, by
        rintro ⟨⟨i, a, b⟩, hs⟩
        obtain ⟨k, l, hkl, ha, hb⟩ := (hC _).1 hs
        have := hA0 i a k ha
        have := hB0 i b l hb
        exact ⟨⟨i, ⟨k, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, ⟨a, ha⟩,
          ⟨b, by rwa [show n - k = l by omega]⟩⟩, rfl⟩⟩
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, finsum_eq_sum_of_fintype]
  simp only [Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort (Finset.Icc (0 : ℤ) n)
    fun k => (Nat.card {a // mA i a k} : ZMod 2) * Nat.card {b // mB i b (n - k)}

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {p : S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
include hα hβ hγ hαβ hβγ hαγ

/-- **The coefficients of a selection are numbers of selected triangles.** -/
theorem selectedLevelCount_eq_natCard
    (P : ∀ x y v : SymmetricProductSpace S d,
      TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Prop)
    (hp : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k))
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) :
    selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := y.1)
        (fun x' v' ψ => P x' y.1 v' ψ) K x.1 v.1 n =
      (Nat.card {t : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
          (x : SymmetricProductSpace S d) y v //
        IsTriangleMultiplicity p t.1.1 n ∧ P _ _ _ t.1.1} : ZMod 2) := by
  rw [selectedLevelCount, ← Nat.card_coe_set_eq]
  refine congrArg Nat.cast (Nat.card_eq_of_bijective
    (fun t => ⟨t.1.2.1, t.1.1.1, t.2.2, fun μ => ⟨fun hμ =>
      (Polygon.existsUnique_isTriangleIndex hα hβ hγ hαβ hβγ hαγ t.1.1.1).unique hμ t.1.1.2,
        fun h => h ▸ t.1.1.2⟩, fun m => ⟨fun hm => (existsUnique_isTriangleMultiplicity
          (fun k => (hp k).1) (fun k => (hp k).2.1) (fun k => (hp k).2.2) t.1.1.1).unique hm t.2.1,
        fun h => h ▸ t.2.1⟩, t.1.2.2⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨⟨ψ, h⟩, u, hu⟩, hm⟩ ⟨⟨⟨ψ', h'⟩, u', hu'⟩, hm'⟩ e
    obtain rfl : u = u' := congrArg Subtype.val e
    obtain rfl : ψ = ψ' := hu.choose_spec.1.symm.trans hu'.choose_spec.1
    rfl
  · rintro ⟨u, ψ, hP, h0, hn, hu⟩
    exact ⟨⟨⟨⟨ψ, (h0 0).2 rfl⟩, u, hu⟩, (hn n).2 rfl, hP⟩, rfl⟩

variable (h : LevelEnds α β γ p Jab Jbc Jac K)
include h

/-- The counts of selected triangles vanish for negative multiplicities. -/
theorem selectedLevelCount_eq_zero_of_neg
    (P : ∀ x y v : SymmetricProductSpace S d,
      TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Prop)
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) {n : ℤ} (hn : n < 0) :
    selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := y.1)
      (fun x' v' ψ => P x' y.1 v' ψ) K x.1 v.1 n = 0 := by
  rw [selectedLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ P h.off]
  have : IsEmpty {t : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
      (x : SymmetricProductSpace S d) y v //
      IsTriangleMultiplicity p t.1.1 n ∧ P _ _ _ t.1.1} :=
    ⟨fun t => hn.not_ge (h.nonneg x y v t.1 n t.2.1)⟩
  simp

/-- **The selections of the values of a sorting add up to all triangles**, only finitely many of
them having any. -/
theorem finsum_selectedLevelCount {Γ : Type*}
    (κ : ∀ x y v : SymmetricProductSpace S d,
      TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Γ)
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) :
    (Function.support fun g => selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := y.1)
        (fun x' v' ψ => κ x' y.1 v' ψ = g) K x.1 v.1 n).Finite ∧
      ∑ᶠ g, selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := y.1)
          (fun x' v' ψ => κ x' y.1 v' ψ = g) K x.1 v.1 n =
        triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K x.1 y.1 v.1 n := by
  classical
  have := h.finite x y v n
  have := Fintype.ofFinite (LevelTriangle α β γ p K x y v n)
  let c : LevelTriangle α β γ p K x y v n → Γ := fun t => κ _ _ _ t.1.1.1
  have key : ∀ g, selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := y.1)
      (fun x' v' ψ => κ x' y.1 v' ψ = g) K x.1 v.1 n =
        ((Finset.univ.filter fun t => c t = g).card : ZMod 2) := fun g => by
    rw [selectedLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ
      (fun x' y' v' ψ => κ x' y' v' ψ = g) h.off,
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  simp only [key]
  have hs : (Function.support fun g => ((Finset.univ.filter fun t => c t = g).card : ZMod 2)) ⊆
      ↑(Finset.univ.image c) := fun g hg => by
    by_contra hno
    refine hg ?_
    dsimp only
    rw [Finset.filter_eq_empty_iff.2 fun t _ e => hno
      (Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, Finset.mem_univ t, e⟩)), Finset.card_empty,
      Nat.cast_zero]
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs,
    triangleLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ h.off, Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_card_image c Finset.univ, Nat.cast_sum]

/-- **The chain map of a selection.**  For classes selected invariantly under splicing and a
cycle of every multiplicity at the second corner, the selected triangles commute with the counts
of discs. -/
theorem convolve_selectedLevelCount_comm [Finite (Gen α β)] [Finite (Gen β γ)]
    [Finite (Gen α γ)]
    (P : ∀ x y v : SymmetricProductSpace S d,
      TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Prop)
    (hfirst : ∀ (x x' : Gen α β) (y : Gen β γ) (v : Gen α γ)
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 x'.1)
      (ψ : TriangleClass _ _ _ x'.1 y.1 v.1), P _ _ _ (spliceFirst φ ψ) ↔ P _ _ _ ψ)
    (hsecond : ∀ (x : Gen α β) (y y' : Gen β γ) (v : Gen α γ)
      (φ : WhitneyClass (torus (range ∘ β)) (torus (range ∘ γ)) y.1 y'.1)
      (ψ : TriangleClass _ _ _ x.1 y'.1 v.1), P _ _ _ (spliceSecond φ ψ) ↔ P _ _ _ ψ)
    (hthird : ∀ (x : Gen α β) (y : Gen β γ) (v' v : Gen α γ)
      (ψ : TriangleClass _ _ _ x.1 y.1 v'.1)
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) v'.1 v.1),
      P _ _ _ (spliceThird ψ φ) ↔ P _ _ _ ψ)
    (θ : Gen β γ) (hθ : ∀ y (k : ℤ), DiscLevels.count β γ p Jbc θ y k = 0) :
    FlavourLevels.convolve (DiscLevels.count α β p Jab)
        (fun (x : Gen α β) (v : Gen α γ) => selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p
          (θ := θ.1) (fun x' v' ψ => P x' θ.1 v' ψ) K x.1 v.1) =
      FlavourLevels.convolve (fun (x : Gen α β) (v : Gen α γ) =>
          selectedLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p (θ := θ.1)
            (fun x' v' ψ => P x' θ.1 v' ψ) K x.1 v.1)
        (DiscLevels.count α γ p Jac) := by
  funext x v n
  have h₁ : ∀ k, p ∉ (range ∘ α) k := fun k => (h.off k).1
  have h₂ : ∀ k, p ∉ (range ∘ β) k := fun k => (h.off k).2.1
  have h₃ : ∀ k, p ∉ (range ∘ γ) k := fun k => (h.off k).2.2
  have hab : p ∈ offCurves (range ∘ α) (range ∘ β) := by
    simp [offCurves, curveUnion, fun k => (h.off k).1, fun k => (h.off k).2.1]
  have hbc : p ∈ offCurves (range ∘ β) (range ∘ γ) := by
    simp [offCurves, curveUnion, fun k => (h.off k).2.1, fun k => (h.off k).2.2]
  have hac : p ∈ offCurves (range ∘ α) (range ∘ γ) := by
    simp [offCurves, curveUnion, fun k => (h.off k).1, fun k => (h.off k).2.2]
  have := h.finite_ab
  have := h.finite_bc
  have := h.finite_ac
  have hfin : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (k : ℤ),
      Finite {t : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
          (x : SymmetricProductSpace S d) y v //
        IsTriangleMultiplicity p t.1.1 k ∧ P _ _ _ t.1.1} := fun x y v k =>
    have := h.finite x y v k
    Finite.of_injective (fun t => (⟨t.1, t.2.1⟩ : LevelTriangle α β γ p K x y v k))
      fun t t' e => Subtype.ext (congrArg (fun u => u.1) e)
  let G := glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x θ v
  let C : Configurations (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x θ v → Prop :=
    fun t => IsTriangleMultiplicity p (G t) n ∧ P _ _ _ (G t)
  have key : ∀ {x' : Gen α β} {y' : Gen β γ} {v' : Gen α γ}
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x'.1 y'.1 v'.1), ∃! k, IsTriangleMultiplicity p ψ k :=
    fun ψ => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ ψ
  obtain ⟨f₁, e₁⟩ := finite_and_natCard_split
    (A := fun x' : Gen α β => Disc α β Jab x x')
    (B := fun x' => RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
      (x' : SymmetricProductSpace S d) θ v)
    (mA := fun _ a k => IsClassMultiplicity (range ∘ α) (range ∘ β) p a.1.1 k)
    (mB := fun _ b k => IsTriangleMultiplicity p b.1.1 k ∧ P _ _ _ b.1.1)
    (fun _ a k k' hk hk' => (CLS.existsUnique_hasClassMultiplicity h₁ h₂ a.1.1).unique hk hk')
    (fun x' a k hk => h.nonneg_ab x x' a k hk) (fun x' b k hk => h.nonneg x' θ v b k hk.1)
    (C := fun s => C (.inl (.inl s))) (n := n) fun ⟨x', a, b⟩ => by
      obtain ⟨k, hk, hku⟩ := CLS.existsUnique_hasClassMultiplicity h₁ h₂ a.1.1
      obtain ⟨l, hl, hlu⟩ := key b.1.1
      have hm := isTriangleMultiplicity_spliceFirst h₁ h₂ h₃ hk hl
      refine ⟨fun ⟨hn, hP⟩ => ⟨k, l, (key _).unique hm hn, hk, hl,
        (hfirst x x' θ v a.1.1 b.1.1).1 hP⟩, ?_⟩
      rintro ⟨k', l', hkl, hk', hl', hP⟩
      obtain rfl := hku k' hk'
      obtain rfl := hlu l' hl'
      exact ⟨hkl ▸ hm, (hfirst x x' θ v a.1.1 b.1.1).2 hP⟩
  obtain ⟨f₂, e₂⟩ := finite_and_natCard_split
    (A := fun y' : Gen β γ => Disc β γ Jbc θ y')
    (B := fun y' => RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
      (x : SymmetricProductSpace S d) y' v)
    (mA := fun _ a k => IsClassMultiplicity (range ∘ β) (range ∘ γ) p a.1.1 k)
    (mB := fun _ b k => IsTriangleMultiplicity p b.1.1 k ∧ P _ _ _ b.1.1)
    (fun _ a k k' hk hk' => (CLS.existsUnique_hasClassMultiplicity h₂ h₃ a.1.1).unique hk hk')
    (fun y' a k hk => h.nonneg_bc θ y' a k hk) (fun y' b k hk => h.nonneg x y' v b k hk.1)
    (C := fun s => C (.inl (.inr s))) (n := n) fun ⟨y', a, b⟩ => by
      obtain ⟨k, hk, hku⟩ := CLS.existsUnique_hasClassMultiplicity h₂ h₃ a.1.1
      obtain ⟨l, hl, hlu⟩ := key b.1.1
      have hm := isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ hk hl
      refine ⟨fun ⟨hn, hP⟩ => ⟨k, l, (key _).unique hm hn, hk, hl,
        (hsecond x θ y' v a.1.1 b.1.1).1 hP⟩, ?_⟩
      rintro ⟨k', l', hkl, hk', hl', hP⟩
      obtain rfl := hku k' hk'
      obtain rfl := hlu l' hl'
      exact ⟨hkl ▸ hm, (hsecond x θ y' v a.1.1 b.1.1).2 hP⟩
  obtain ⟨f₃, e₃⟩ := finite_and_natCard_split
    (A := fun v' : Gen α γ => RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
      (x : SymmetricProductSpace S d) θ v')
    (B := fun v' => Disc α γ Jac v' v)
    (mA := fun _ a k => IsTriangleMultiplicity p a.1.1 k ∧ P _ _ _ a.1.1)
    (mB := fun _ b k => IsClassMultiplicity (range ∘ α) (range ∘ γ) p b.1.1 k)
    (fun _ a k k' hk hk' => (key a.1.1).unique hk.1 hk'.1)
    (fun v' a k hk => h.nonneg x θ v' a k hk.1) (fun v' b k hk => h.nonneg_ac v' v b k hk)
    (C := fun s => C (.inr s)) (n := n) fun ⟨v', a, b⟩ => by
      obtain ⟨k, hk, hku⟩ := key a.1.1
      obtain ⟨l, hl, hlu⟩ := CLS.existsUnique_hasClassMultiplicity h₁ h₃ b.1.1
      have hm := isTriangleMultiplicity_spliceThird h₁ h₂ h₃ hk hl
      refine ⟨fun ⟨hn, hP⟩ => ⟨k, l, (key _).unique hm hn,
        ⟨hk, (hthird x θ v' v a.1.1 b.1.1).1 hP⟩, hl⟩, ?_⟩
      rintro ⟨k', l', hkl, ⟨hk', hP⟩, hl'⟩
      obtain rfl := hku k' hk'
      obtain rfl := hlu l' hl'
      exact ⟨hkl ▸ hm, (hthird x θ v' v a.1.1 b.1.1).2 hP⟩
  let E : {t // C t} ≃ ({s // C (.inl (.inl s))} ⊕ {s // C (.inl (.inr s))}) ⊕ {s // C (.inr s)} :=
    Equiv.subtypeSum.trans (Equiv.sumCongr Equiv.subtypeSum (Equiv.refl _))
  have : Finite {t // C t} := Finite.of_equiv _ E.symm
  have hzero : (Nat.card {t // C t} : ZMod 2) = 0 := by
    refine BrokenCount.natCard_eq_zero_of_fibers (fun t : {t // C t} => G t.1) fun ψ => ?_
    by_cases hψ : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 ∧
      IsTriangleMultiplicity p ψ n ∧ P _ _ _ ψ
    · refine Eq.trans (congrArg Nat.cast (Nat.card_congr
        { toFun := fun t => ⟨t.1.1, t.2⟩
          invFun := fun t => ⟨⟨t.1, by
            show IsTriangleMultiplicity p (G t.1) n ∧ P _ _ _ (G t.1)
            rw [show G t.1 = ψ from t.2]
            exact hψ.2⟩, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })) (h.even x θ v ψ hψ.1)
    · have : IsEmpty {t : {t // C t} // G t.1 = ψ} := by
        refine ⟨fun ⟨⟨t, ht⟩, e⟩ => hψ ⟨?_, e ▸ ht.1, e ▸ ht.2⟩⟩
        subst e
        rcases t with ((t | t) | t)
        · exact Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
        · exact Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
        · exact Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
      simp
  rw [Nat.card_congr E, Nat.card_sum, Nat.card_sum, Nat.cast_add, Nat.cast_add, e₁, e₂, e₃]
    at hzero
  have hmid : ∀ (y' : Gen β γ) (k : ℤ), 0 ≤ k →
      (Nat.card {a : Disc β γ Jbc θ y' //
        IsClassMultiplicity (range ∘ β) (range ∘ γ) p a.1.1 k} : ZMod 2) = 0 := fun y' k hk =>
    (DiscLevels.levelCount_eq_natCard hβ hγ hβγ hbc hk (h.finite_bc _ _ _)).symm.trans (hθ y' k)
  rw [finsum_eq_zero_of_forall_eq_zero (f := fun y' : Gen β γ => ∑ k ∈ Finset.Icc (0 : ℤ) n,
    (Nat.card {a : Disc β γ Jbc θ y' //
        IsClassMultiplicity (range ∘ β) (range ∘ γ) p a.1.1 k} : ZMod 2) * _)
    fun y' => Finset.sum_eq_zero fun k hk => by
      rw [hmid y' k (Finset.mem_Icc.1 hk).1, zero_mul], add_zero, CharTwo.add_eq_zero] at hzero
  simp only [FlavourLevels.convolve]
  refine (finsum_congr fun x' => Finset.sum_congr rfl fun k hk => ?_).trans
    (hzero.trans (finsum_congr fun v' => Finset.sum_congr rfl fun k hk => ?_))
  · rw [DiscLevels.levelCount_eq_natCard hα hβ hαβ hab (Finset.mem_Icc.1 hk).1
        (h.finite_ab _ _ _),
      selectedLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ P h.off]
  · rw [DiscLevels.levelCount_eq_natCard hα hγ hαγ hac
        (by have := (Finset.mem_Icc.1 hk).2; omega) (h.finite_ac _ _ _),
      selectedLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ P h.off]

end FloerTheory.NegativeDefinite

end
