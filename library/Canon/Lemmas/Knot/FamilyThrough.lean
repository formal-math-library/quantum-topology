/-
Smooth families of links through links with a given property.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam

/-!
# Families of links with a property

Isotopies through links with a property `P`, for instance through transverse links or through
closed braids, form an equivalence relation on the links with `P`.

## Main definitions and results

* `Knot.Link.JoinedThrough P L L'`: a smooth family of links with the property `P` joins `L` to
  `L'`.
* `Knot.Link.JoinedThrough.trans`: two such families can be run one after the other.
* `Knot.Link.joinedThrough_of_curveFamily`: a family of curves that are links with the property
  over the unit interval gives such a family.
* `Knot.Link.joinedThrough_reparam`: a link is joined to its increasing reparametrisations.
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {P : Link I M n → Prop} {L L' L'' : Link I M n}

/-- A smooth family of links, every one of which has the property `P`, leads from `L` to `L'`. -/
def JoinedThrough (P : Link I M n → Prop) (L L' : Link I M n) : Prop :=
  ∃ F : ℝ → Link I M n, IsSmoothFamily F ∧ F 0 = L ∧ F 1 = L' ∧ ∀ u, P (F u)

/-- A link with the property is joined to itself. -/
theorem JoinedThrough.refl (h : P L) : JoinedThrough P L L :=
  ⟨fun _ => L, isSmoothFamily_const L, rfl, rfl, fun _ => h⟩

/-- The first link of a family has the property. -/
theorem JoinedThrough.left (h : JoinedThrough P L L') : P L := by
  obtain ⟨F, -, h0, -, hP⟩ := h
  exact h0 ▸ hP 0

/-- The last link of a family has the property. -/
theorem JoinedThrough.right (h : JoinedThrough P L L') : P L' := by
  obtain ⟨F, -, -, h1, hP⟩ := h
  exact h1 ▸ hP 1

/-- Links joined by a family are isotopic. -/
theorem JoinedThrough.isotopic (h : JoinedThrough P L L') : L.IsotopicB L' := by
  obtain ⟨F, hF, h0, h1, -⟩ := h
  exact ⟨F, hF, h0, h1⟩

/-- A family can be run backwards. -/
theorem JoinedThrough.symm (h : JoinedThrough P L L') : JoinedThrough P L' L := by
  obtain ⟨F, hF, h0, h1, hP⟩ := h
  exact ⟨fun u => F (1 - u),
    IsSmoothFamily.comp hF (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id),
    by simpa using h1, by simpa using h0, fun u => hP _⟩

/-- Two families are run one after the other, each slowed down near its ends. -/
theorem JoinedThrough.trans (h : JoinedThrough P L L') (h' : JoinedThrough P L' L'') :
    JoinedThrough P L L'' := by
  obtain ⟨F, hF, hF0, hF1, hFP⟩ := h
  obtain ⟨G, hG, hG0, hG1, hGP⟩ := h'
  have hF' : IsSmoothFamily fun u => F (Real.smoothTransition (3 * u)) :=
    IsSmoothFamily.comp hF (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hG' : IsSmoothFamily fun u => G (Real.smoothTransition (3 * u - 2)) :=
    IsSmoothFamily.comp hG (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨fun u => if u < 1 / 2 then F (Real.smoothTransition (3 * u))
      else G (Real.smoothTransition (3 * u - 2)),
    IsSmoothFamily.glue hF' hG' (a := 1 / 3) (b := 1 / 2) (c := 2 / 3) (by norm_num) (by norm_num)
      ?_, ?_, ?_, ?_⟩
  · intro u hu hu'
    simp only [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * u),
      Real.smoothTransition.zero_of_nonpos (by linarith : 3 * u - 2 ≤ 0), hF1, hG0]
  · simp [hF0]
  · have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [show ¬ ((1 : ℝ) < 1 / 2) by norm_num, if_false, h2, hG1]
  · intro u
    by_cases hu : u < 1 / 2 <;> simp only [hu, if_true, if_false]
    exacts [hFP _, hGP _]

/-- Relabelling all links of a family gives a family, if the property survives relabelling. -/
theorem JoinedThrough.reindex (σ : Equiv.Perm (Fin n))
    (hσ : ∀ K : Link I M n, P K → P (K.reindex σ)) (h : JoinedThrough P L L') :
    JoinedThrough P (L.reindex σ) (L'.reindex σ) := by
  obtain ⟨F, hF, h0, h1, hP⟩ := h
  exact ⟨fun u => (F u).reindex σ, IsSmoothFamily.sublink hF _, h0 ▸ rfl, h1 ▸ rfl,
    fun u => hσ _ (hP u)⟩

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A jointly smooth family of closed curves whose members over `[0, 1]` are links with the
property `P` joins the links at its ends, the property being one of the curves. -/
theorem joinedThrough_of_curveFamily {P : Link 𝓘(ℝ, V) V n → Prop}
    (L L' : Link 𝓘(ℝ, V) V n) (Γ : ℝ → Fin n → ℝ → V)
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hP : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ K : Link 𝓘(ℝ, V) V n, (∀ i t, K i t = Γ u i t) → P K)
    (h0 : ∀ i t, Γ 0 i t = L i t) (h1 : ∀ i t, Γ 1 i t = L' i t) : JoinedThrough P L L' := by
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ (Real.smoothTransition p.1) i p.2 := fun i =>
    (hΓ i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hcurve : ∀ u i, ContDiff ℝ ∞ (Γ (Real.smoothTransition u) i) := fun u i =>
    (hjoint i).comp (contDiff_const.prodMk contDiff_id (f := fun _ : ℝ => u))
  refine ⟨fun u => ofContDiff (Γ (Real.smoothTransition u)) (hcurve u) (hper _ (hφ u))
    (hderiv _ (hφ u)) (hinj _ (hφ u)), fun i => contMDiff_prod_iff_contDiff.2 (hjoint i), ?_, ?_,
    fun u => hP _ (hφ u) _ fun i t => rfl⟩
  · ext i t
    simp [Real.smoothTransition.zero, h0]
  · ext i t
    simp [Real.smoothTransition.one, h1]

end NormedSpace

/-- A link is joined to a link that runs through the same components at increasing smooth changes
of parameter, by convex combinations of the changes of parameter, if the property survives such
changes. -/
theorem joinedThrough_reparam
    (hP : ∀ (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
      (hpos : ∀ i t, 0 < deriv (φ i) t)
      (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi), P (L.reparam φ hφ hpos hper))
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    JoinedThrough P L (L.reparam φ hφ hpos hper) := by
  have hψ : ∀ (u : ℝ) (i : Fin n), ContDiff ℝ ∞ fun t : ℝ =>
      (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t := fun u i =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ i))
  have hψpos : ∀ (u : ℝ) (i : Fin n) (t : ℝ), 0 < deriv (fun t : ℝ =>
      (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t) t := by
    intro u i t
    have hd : HasDerivAt (fun t : ℝ =>
        (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t)
        ((1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * deriv (φ i) t) t :=
      ((hasDerivAt_id t).const_mul _).add
        ((((hφ i).differentiable (by simp)).differentiableAt).hasDerivAt.const_mul _)
    rw [hd.deriv]
    rcases (Real.smoothTransition.le_one u).lt_or_eq with h | h
    · have : 0 ≤ Real.smoothTransition u * deriv (φ i) t :=
        mul_nonneg (Real.smoothTransition.nonneg u) (hpos i t).le
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) zero_lt_one) this
    · rw [h]
      exact add_pos_of_nonneg_of_pos (by norm_num) (mul_pos zero_lt_one (hpos i t))
  have hψper : ∀ (u : ℝ) (i : Fin n) (t : ℝ),
      (1 - Real.smoothTransition u) * (t + 2 * Real.pi) +
          Real.smoothTransition u * φ i (t + 2 * Real.pi) =
        (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t + 2 * Real.pi := by
    intro u i t
    rw [hper]
    ring
  refine ⟨fun u => L.reparam _ (hψ u) (hψpos u) (hψper u), fun i => ?_, ?_, ?_,
    fun u => hP _ _ _ _⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - Real.smoothTransition p.1) * p.2 + Real.smoothTransition p.1 * φ i p.2 :=
      ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hφ i).comp contDiff_snd))
    have hc' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ =>
        (1 - Real.smoothTransition p.1) * p.2 + Real.smoothTransition p.1 * φ i p.2 :=
      contMDiff_prod_iff_contDiff.2 hc
    exact (L.contMDiff i).comp hc'
  · ext i t
    simp [Real.smoothTransition.zero]
  · ext i t
    simp [Real.smoothTransition.one]

end Knot.Link
