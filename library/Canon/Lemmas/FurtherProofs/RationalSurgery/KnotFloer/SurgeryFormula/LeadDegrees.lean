/-
The degree of the leading parts of a residue.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ProductDegrees
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SpanArcs

/-!
# The leading parts of a residue

Let the first and fourth families of a window product span the surface.  Then a tuple of index `j`
has classes of the second map to every generator with each `E` congruent to `j`, and those of one
`E` have one degree.  If a function `ρ` of the indices differs from `k` to `k + n` by the degrees
of the parts to their common index, the grading `M₂ + ρ` less the degree at a tuple is constant on
the tuples of the indices of one residue modulo `n` in a bounded range.  For the leading parts
this is one degree.

## Main definitions

* `KnotFloer.SurgeryFormula.HasIndex`: the indices of a tuple.
* `KnotFloer.SurgeryFormula.IsPartDegree`: the degree of the classes of one `E`.

## Main results

* `KnotFloer.SurgeryFormula.IsWindowProduct.exists_class`: a class of each `E`.
* `KnotFloer.SurgeryFormula.IsWindowProduct.exists_isPartDegree`: it has one degree.
* `KnotFloer.SurgeryFormula.IsWindowProduct.lead_eq`: the constant of a residue.
-/

noncomputable section

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis
open scoped Manifold Real

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {p : S} {k₀ : Fin d} {u : C(S, Circle)}
  {Hc He : Fin d → ℝ → ℝ} {n : ℤ} {q m : ℕ} {θ θ' θ'' : ℤ → SymmetricProductSpace S d}
  {τ₁ : ℤ → ℝ} {t₂ r₂ : ℤ → Fin d → ℝ} {τ₃ : ℤ → ℝ}
  {M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ}
  {M₂ : ↥(torus (range ∘ a) ∩ torus (range ∘ c)) → ℤ}
  {Me : ↥(torus (range ∘ a) ∩ torus (range ∘ e)) → ℤ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- *An index of a tuple*: congruent to `-q` times its turns modulo `N`. -/
def HasIndex (c : Fin d → Circle → S) (H : Fin d → ℝ → ℝ) (q : ℕ) (N : ℤ)
    (y : SymmetricProductSpace S d) (j : ℤ) : Prop :=
  ∃ (t : Fin d → ℝ) (ℓ : ℤ), SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = y ∧
    ∑ k, H k (t k) = ℓ * (2 * π) ∧ N ∣ j + q * ℓ

/-- *The degree of the part* `E` of the second map. -/
def IsPartDegree (a c e : Fin d → Circle → S) (p : S) (H : Fin d → ℝ → ℝ) (q : ℕ) (N : ℤ)
    (θ' : ℤ → SymmetricProductSpace S d) (t₂ : ℤ → Fin d → ℝ)
    (M₂ : ↥(torus (range ∘ a) ∩ torus (range ∘ c)) → ℤ)
    (Me : ↥(torus (range ∘ a) ∩ torus (range ∘ e)) → ℤ) (E r : ℤ) : Prop :=
  ∀ y v V ℓ g Δa Δb Δc, HasArcs a c e p y.1 (θ' V) v.1 Δa Δb Δc g →
    ∑ k, H k (t₂ V k + Δb k) = (ℓ : ℤ) * (2 * π) → N * V - q * ℓ = E →
      Me v = M₂ y - g + r

/-- A tuple with a degree at an index has that index. -/
theorem DegreeAt.hasIndex {τ : ℤ → ℝ} {H : Fin d → ℝ → ℝ} {N : ℤ}
    {y : SymmetricProductSpace S d} {j g : ℤ}
    (h : DegreeAt a b c p k₀ θ τ H q (fun w => N * (w - 1)) M y j g) :
    HasIndex c H q N y j := by
  obtain ⟨w, t, ℓ, ht, hℓ, hj, -⟩ := h
  exact ⟨t, ℓ, ht, hℓ, w - 1, by linarith⟩

variable (W : IsWindowProduct a b c e p k₀ u Hc He n q m θ θ' θ'' τ₁ t₂ r₂ τ₃)
  (h₂ : ∀ V, MeridianTriple a c e p k₀ (θ' V) M₂ Me)
  (hspan : ∀ ℓ : C(Circle, S), ∃ i j : Fin d → ℤ, ∀ f : C(S, Circle),
    Circle.degree (f.comp ℓ) =
      ∑ k, i k * Circle.degree (f.comp ⟨a k, (h₂ 0).family₁.continuous k⟩) +
        ∑ k, j k * Circle.degree (f.comp ⟨e k, (h₂ 0).family₃.continuous k⟩))

include W h₂ hspan

/-- **A class of each `E`** congruent to an index, to any generator. -/
theorem IsWindowProduct.exists_class {y : SymmetricProductSpace S d}
    (hy : y ∈ torus (range ∘ a)) {E : ℤ} (hE : HasIndex c Hc q (n + q * m) y E)
    (v : ↥(torus (range ∘ a) ∩ torus (range ∘ e))) :
    ∃ V ℓ g Δa Δb Δc, HasArcs a c e p y (θ' V) v.1 Δa Δb Δc g ∧
      (∑ k, Hc k (t₂ V k + Δb k) = (ℓ : ℤ) * (2 * π)) ∧ (n + q * m) * V - q * ℓ = E := by
  obtain ⟨t, ℓ, ht, hℓ, K, hK⟩ := hE
  obtain ⟨g, hS, hd⟩ := (h₂ K).closed
  obtain ⟨Δa, Δc, g₂, h⟩ := exists_hasArcs_of_span (p := p) hS hd (h₂ K).family₁ (h₂ K).family₂
    (h₂ K).family₃ (h₂ K).crosses₁₂ (h₂ K).crosses₂₃ (h₂ K).crosses₁₃ hspan (W.start₃ K) ht hy
    ⟨_, fun k => mem_range_self _, W.start₄ K⟩ v.2
  exact ⟨K, ℓ, g₂, Δa, _, Δc, h, by simpa using hℓ, by linarith⟩

/-- **One degree for each part.** -/
theorem IsWindowProduct.exists_isPartDegree (E : ℤ) :
    ∃ r, IsPartDegree a c e p Hc q (n + q * m) θ' t₂ M₂ Me E r := by
  by_cases H : ∃ y v V ℓ g Δa Δb Δc,
      HasArcs a c e p (y : ↥(torus (range ∘ a) ∩ torus (range ∘ c))).1 (θ' V)
        (v : ↥(torus (range ∘ a) ∩ torus (range ∘ e))).1 Δa Δb Δc g ∧
      (∑ k, Hc k (t₂ V k + Δb k) = (ℓ : ℤ) * (2 * π)) ∧ (n + q * m) * V - q * ℓ = E
  · obtain ⟨y, v, V, ℓ, g, Δa, Δb, Δc, h, hℓ, hE⟩ := H
    refine ⟨Me v - M₂ y + g, fun y' v' V' ℓ' g' Δa' Δb' Δc' h' hℓ' hE' => ?_⟩
    obtain ⟨g₀, hS, hd⟩ := (h₂ 0).closed
    obtain ⟨χ⟩ := exists_whitneyClass_of_span hS hd (h₂ 0).family₁ (h₂ 0).family₃ hspan v.2 v'.2
    obtain ⟨μ, k, A, B, -, -, hχ⟩ := exists_hasDiscArcs (h₂ 0).family₁ (h₂ 0).family₃
      (h₂ 0).crosses₁₃ (h₂ 0).notMem₁ (h₂ 0).notMem₃ χ
    have := W.part_degree_eq h₂ h hℓ h' hℓ' (hE.trans hE'.symm) hχ
    linarith
  · exact ⟨0, fun y v V ℓ g Δa Δb Δc h hℓ hE =>
      absurd ⟨y, v, V, ℓ, g, Δa, Δb, Δc, h, hℓ, hE⟩ H⟩

variable (h₁ : ∀ w, MeridianTriple a b c p k₀ (θ w) M M₂)
  (h₃ : ∀ V, MeridianTriple a b e p k₀ (θ'' V) M Me)
  {y y' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))} {j j' g g' : ℤ}

include h₁ h₃

/-- **Across two parts to one index**: the degrees less the grading differ as those of the
parts. -/
theorem DegreeAt.of_isPartDegree (v : ↥(torus (range ∘ a) ∩ torus (range ∘ e)))
    (hP : DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y.1 j g)
    {δ δ' r r' : ℤ} (hδ : δ = 0 ∨ δ = 1) (hδ' : δ' = 0 ∨ δ' = 1)
    (hj : j + δ * n = j' + δ' * n) (hy' : HasIndex c Hc q (n + q * m) y'.1 j')
    (hr : IsPartDegree a c e p Hc q (n + q * m) θ' t₂ M₂ Me (j + δ * (n + q * m)) r)
    (hr' : IsPartDegree a c e p Hc q (n + q * m) θ' t₂ M₂ Me (j' + δ' * (n + q * m)) r') :
    DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y'.1 j'
      (g - M₂ y - r + M₂ y' + r') := by
  have hshift : ∀ {z : SymmetricProductSpace S d} {i l : ℤ}, HasIndex c Hc q (n + q * m) z i →
      HasIndex c Hc q (n + q * m) z (i + l * (n + q * m)) :=
    fun {z i l} ⟨t, ℓ, ht, hℓ, hd⟩ => ⟨t, ℓ, ht, hℓ, by
      rw [add_right_comm]; exact dvd_add hd (dvd_mul_left _ _)⟩
  obtain ⟨V, ℓ, g₂, Δa, Δb, Δc, h, hℓ, hE⟩ :=
    W.exists_class h₂ hspan y.2.1 (hshift (l := δ) hP.hasIndex) v
  obtain ⟨V', ℓ', g₂', Δa', Δb', Δc', h', hℓ', hE'⟩ :=
    W.exists_class h₂ hspan y'.2.1 (hshift (l := δ') hy') v
  have hR := hP.exists_of_entry W h₁ h₃ h hℓ hδ hE
  have := (hj ▸ hR).of_entry W h₁ h₃ h' hℓ' hδ' hE'
  have e₁ := hr y v V ℓ g₂ Δa Δb Δc h hℓ hE
  have e₂ := hr' y' v V' ℓ' g₂' Δa' Δb' Δc' h' hℓ' hE'
  convert this using 1
  linarith

variable {ρ : ℤ → ℤ} {K : ℤ}

/-- **One degree for a residue.**  If `ρ` changes from `k` to `k + n` as the degrees of their parts
to the index `k + n` in the range, the grading `M₂ + ρ` less the degree is constant on a residue
there. -/
theorem IsWindowProduct.lead_eq (v : ↥(torus (range ∘ a) ∩ torus (range ∘ e)))
    (hgen : ∀ k, |k| ≤ K → ∃ z : ↥(torus (range ∘ a) ∩ torus (range ∘ c)),
      HasIndex c Hc q (n + q * m) z.1 k)
    (hρ : ∀ k r r', |k| ≤ K → |k + n| ≤ K →
      IsPartDegree a c e p Hc q (n + q * m) θ' t₂ M₂ Me (k + (n + q * m)) r →
      IsPartDegree a c e p Hc q (n + q * m) θ' t₂ M₂ Me (k + n) r' → ρ (k + n) + r = ρ k + r')
    (hy : DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y.1 j g)
    (hy' : DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y'.1 j' g')
    (hj : |j| ≤ K) (hj' : |j'| ≤ K) (hdvd : n ∣ j' - j) :
    M₂ y + ρ j - g = M₂ y' + ρ j' - g' := by
  -- upwards along `n`
  have up : ∀ (i : ℕ) (y y' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))) (j g g' : ℤ),
      |j| ≤ K → |j + i * n| ≤ K →
      DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y.1 j g →
      DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y'.1 (j + i * n) g' →
      M₂ y + ρ j - g = M₂ y' + ρ (j + i * n) - g' := by
    intro i
    induction i with
    | zero =>
      intro y y' j g g' _ _ h h'
      simp only [Nat.cast_zero, zero_mul, add_zero] at h' ⊢
      obtain ⟨r, hr⟩ := W.exists_isPartDegree h₂ hspan (M₂ := M₂) (Me := Me) (j + 0 * (n + q * m))
      have := DegreeAt.unique W.lifts₃ h₁ W.shift_first h' (h.of_isPartDegree W h₂ hspan h₁ h₃ v
        (.inl rfl) (.inl rfl) rfl h'.hasIndex hr hr)
      linarith
    | succ i ih =>
      intro y y' j g g' hj hj' h h'
      push_cast at hj' h' ⊢
      rw [show j + (i + 1 : ℤ) * n = j + n + i * n by ring] at hj' h' ⊢
      have hjn : |j + n| ≤ K := by
        rw [abs_le] at hj hj' ⊢
        rcases le_total 0 n with hn | hn <;> constructor <;> nlinarith
      obtain ⟨z, hz⟩ := hgen _ hjn
      obtain ⟨r, hr⟩ := W.exists_isPartDegree h₂ hspan (M₂ := M₂) (Me := Me) (j + 1 * (n + q * m))
      obtain ⟨r', hr'⟩ := W.exists_isPartDegree h₂ hspan (M₂ := M₂) (Me := Me)
        (j + n + 0 * (n + q * m))
      have hz' := h.of_isPartDegree W h₂ hspan h₁ h₃ v (.inr rfl) (.inl rfl)
        (show j + 1 * n = j + n + 0 * n by ring) hz hr hr'
      have := ih z y' (j + n) _ g' hjn hj' hz' h'
      have := hρ j r r' hj hjn (by simpa using hr) (by simpa using hr')
      linarith
  obtain ⟨i, hi⟩ := hdvd
  obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · obtain rfl : j' = j + i * n := by linarith
    exact up i y y' j g g' hj hj' hy hy'
  · obtain rfl : j = j' + i * n := by linarith
    exact (up i y' y j' g' g hj' hj hy' hy).symm

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
