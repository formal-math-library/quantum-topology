import Canon.Lemmas.GeometricCanonicalBasis.LineGysin
import Canon.Lemmas.GeometricCanonicalBasis.SplitAction

/-!
# Exchange of neighbouring lines at different vertices

We consider representations of an oriented graph with a decomposition into lines that gives a stable
flag. If two neighbouring lines at different vertices are exchanged, the flag is still stable if no
arrow joins the two lines. This closed subscheme gives a morphism between the direct images of the
constant sheaves for the two orders of the lines.

## Main results

* `isLineSplitting_iff`: the conditions on the arrows in terms of the components.
* `exists_splitAction_swap`: the morphism and its action on the polynomials in the classes of the
  lines.
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

section Splitting

variable {I Ω : Type u} {out inn : Ω → I} {n N : ℕ} {R : Type*} [CommRing R] {w : Fin n → I}
  {ρ : Ω → Fin n → Fin n → Prop} {x : Ω → Matrix (Fin N) (Fin N) R}
  {f : Fin n → Matrix (Fin N) (Fin N) R}

open Classical in
/-- The product of a line with a sum of lines at the same vertex. -/
theorem mul_sum_eq_ite (hf : ∀ r, IsLine (f r)) (hf' : ∀ r s, r ≠ s → w r = w s → f r * f s = 0)
    (r : Fin n) (p : Fin n → Prop) :
    f r * ∑ s with w s = w r ∧ p s, f s = if p r then f r else 0 := by
  rw [Finset.mul_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single r, (hf r).mul_self]
    · exact fun s hs hr => hf' r s hr.symm (Finset.mem_filter.1 hs).2.1.symm
    · exact fun hr => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ r, rfl, h⟩) hr
  · refine Finset.sum_eq_zero fun s hs => hf' r s ?_ (Finset.mem_filter.1 hs).2.1.symm
    rintro rfl
    exact h (Finset.mem_filter.1 hs).2.2

open Classical in
/-- The conditions on the arrows in terms of the components. -/
theorem isLineSplitting_iff : IsLineSplitting out inn w ρ x f ↔ (∀ r, IsLine (f r)) ∧
    (∀ r s, r ≠ s → w r = w s → f r * f s = 0) ∧
    ∀ h r, w r = out h → (∑ s with w s = inn h, f s) * x h * f r = x h * f r ∧
      ∀ s, w s = inn h → ¬ρ h r s → f s * x h * f r = 0 := by
  refine ⟨fun H => ⟨H.isLine, H.mul_eq_zero, fun h r hr => ⟨?_, fun s hs hρ => ?_⟩⟩,
    fun H => ⟨H.1, H.2.1, fun h r hr => ?_⟩⟩
  · have h₁ : (∑ s with w s = inn h, f s) * ∑ s with w s = inn h ∧ ρ h r s, f s =
        ∑ s with w s = inn h ∧ ρ h r s, f s := by
      conv_rhs => rw [← Finset.filter_filter, Finset.sum_filter]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← (Finset.mem_filter.1 hs).2, mul_sum_eq_ite H.isLine H.mul_eq_zero]
    rw [Matrix.mul_assoc, ← H.stable h r hr, Matrix.mul_assoc, ← Matrix.mul_assoc, h₁]
  · rw [Matrix.mul_assoc, ← H.stable h r hr, Matrix.mul_assoc, ← Matrix.mul_assoc, ← hs,
      mul_sum_eq_ite H.isLine H.mul_eq_zero, if_neg hρ, Matrix.zero_mul]
  · rw [← (H.2.2 h r hr).1]
    simp only [Finset.sum_mul]
    refine Finset.sum_subset (fun s hs => ?_) fun s hs hs' => (H.2.2 h r hr).2 s ?_ fun hρ => hs' ?_
    · simp_all
    · simp_all
    · simp_all

/-- Exchange of two neighbouring lines at different vertices with no arrow between them. -/
theorem IsLineSplitting.comp_swap {a b : Fin n} (hab : a.1 + 1 = b.1)
    (H : IsLineSplitting out inn (w ∘ Equiv.swap a b) (fun _ r s => r ≤ s) x f)
    (h₀ : ∀ h, out h = w b → inn h = w a → f b * x h * f a = 0) :
    IsLineSplitting out inn w (fun _ r s => r ≤ s) x (f ∘ Equiv.swap a b) := by
  classical
  rw [isLineSplitting_iff] at H ⊢
  obtain ⟨h₁, h₂, h₃⟩ := H
  refine ⟨fun r => h₁ _, fun r s hrs hw => h₂ _ _ (by simpa) (by simpa), fun h r hr => ?_⟩
  obtain ⟨h₄, h₅⟩ := h₃ h (Equiv.swap a b r) (by simpa)
  refine ⟨?_, fun s hs hrs => ?_⟩
  · rw [← Finset.sum_equiv (Equiv.swap a b) (g := f) (fun s => ?_) fun s _ => rfl] at h₄
    · exact h₄
    · simp
  · by_cases h₆ : Equiv.swap a b r ≤ Equiv.swap a b s
    · obtain ⟨rfl, rfl⟩ : s = a ∧ r = b := by
        rw [not_le, Fin.lt_def] at hrs
        rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h₆
        split_ifs at h₆ <;> simp only [Fin.le_def, Fin.ext_iff] at * <;> omega
      simpa using h₀ h hr.symm hs.symm
    · exact h₅ _ (by simpa) h₆

end Splitting

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

variable {I Ω : Type u} [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k] {N n : ℕ} {ℓ : ℕ}
  [Fact ℓ.Prime] {w : Fin n → I} {S : Scheme.{u}}

/-- **The exchange of two neighbouring lines at different vertices.** It acts on the polynomials in
the classes of the lines as the exchange of two variables, followed by the multiplication with a
power of their difference. -/
theorem exists_splitAction_swap {c : LineClass ℓ k (Fin N)} (hc : c.IsInvariant) {a b : Fin n}
    (hab : a.1 + 1 = b.1) {p : lineScheme out inn k N w ⟶ S}
    {p' : lineScheme out inn k N (w ∘ Equiv.swap a b) ⟶ S} (hp : AgreeOnSums p p') {q : ℕ}
    (hq : Nat.card {h // out h = w b ∧ inn h = w a} = q) :
    ∃ t : ShiftedHom (direct ℓ p) (direct ℓ p') (2 * q : ℤ), ∀ f (i j : ℤ) (e : 2 * q + i = j),
      (splitAction c p f i).comp t e =
        splitAction c p' ((X a - X b) ^ q * rename (Equiv.swap a b) f) j := by
  classical
  let e := (Finite.equivFinOfCardEq hq).symm
  have H := isSplitting_splitLine out inn k N (w ∘ Equiv.swap a b) fun _ r s => r ≤ s
  let f := splitLine out inn k N (w ∘ Equiv.swap a b) fun _ r s => r ≤ s
  let x (h : Ω) : Matrix (Fin N) (Fin N) _ :=
    pointMatrix (splitMap out inn k N (w ∘ Equiv.swap a b) fun _ r s => r ≤ s) h
  obtain ⟨Z, i, h₀, hi⟩ := hc.exists_gysin_pow (S := S) (splitMap out inn k N _ _ ≫
    repSpace out inn k (fun _ => N) ↘ Spec (.of k)) H.isLine a b (b := fun j => f b * x (e j) * f a)
    fun j => by
      simp only [← Matrix.mul_assoc, (H.isLine b).mul_self, f]
      rw [Matrix.mul_assoc, (H.isLine a).mul_self]
  have hZ : IsLineSplitting (N := N) out inn w (fun _ r s => r ≤ s)
      (pointMatrix (i ≫ splitMap out inn k N (w ∘ Equiv.swap a b) fun _ r s => r ≤ s))
      ((fun r => (f r).map i.appTop.hom) ∘ Equiv.swap a b) := by
    have h₁ := H.map i.appTop.hom
    rw [show (fun h => Matrix.map _ _) = _ from funext fun h => (pointMatrix_comp i _ h).symm] at h₁
    refine h₁.comp_swap hab fun h hb ha => ?_
    have h₂ := h₀ (e.symm ⟨h, hb, ha⟩)
    rw [Equiv.apply_symm_apply, Matrix.map_mul, Matrix.map_mul] at h₂
    rw [pointMatrix_comp]
    exact h₂
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_hom_splitScheme hZ
  have hgp : g ≫ p = i ≫ p' :=
    hp g i hg fun v => Finset.sum_equiv (Equiv.swap a b) (fun s => by simp) fun r _ => hg' r
  obtain ⟨γ, hγ⟩ := hi (p := p') hgp.symm
  refine ⟨directMap g rfl ≫ γ, fun P m m' e => ?_⟩
  rw [← hγ _ m m' e, c.lineAction_rename, ← ShiftedHom.mk₀_comp 0 rfl,
    ← ShiftedHom.comp_assoc _ _ _ (zero_add m) _ (by omega), ShiftedHom.comp_mk₀,
    c.lineAction_directMap _ _ _ g rfl (isSplitting_splitLine out inn k N w _).isLine,
    ← Category.assoc, hg, Category.assoc]
  exact congrArg (fun f => (c.lineAction _ _ f P m).comp γ e) (funext hg')

end ComparisonTheorems.GeometricCanonicalBasis
