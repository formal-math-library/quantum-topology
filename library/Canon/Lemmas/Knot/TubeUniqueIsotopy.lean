/-
Uniqueness of tubes: the knots carried by two tubes of the same link.
-/
import Canon.Lemmas.Knot.FrameTwist
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Knot.TubeStraighten

/-!
# Uniqueness of tubes

Two tubes `A` and `B` of the same link differ, as far as the knots they carry are concerned, by
a twist and possibly a reflection of the discs: for every component `i` there are an integer `k`
and a sign `ε` such that the knot carried by `B` from a closed curve `c = (c₁, c₂)` of the solid
torus is isotopic to the knot carried by `A` from the curve `(c₁, e^{ik c₁} c₂)`, or
`(c₁, e^{ik c₁} conj c₂)` when `ε = false`.  This is the uniqueness of tubular neighbourhoods, in
the form in which satellite constructions use it.

The isotopy is made of three parts: `B` is shrunk radially into the image of `A`
(`Knot.isCoreFamily_radialShrink`), where it reads `A ∘ G` for an embedding `G` of the solid
torus fixing the core (`Knot.Tube.exists_isCoreFamily_lift`); `G` is straightened to its
derivative across the core (`Knot.exists_isCoreFamily_straighten`); and the resulting loop of
linear maps of the plane is deformed to a rotation (`Knot.exists_isCoreFamily_frame_twist_sign`).

* `Knot.Link.IsotopicOff S D D'`: an isotopy from `D` to `D'` that does not meet the set `S`.
* `Knot.Tube.exists_twist_isotopicOff`: the statement above, with all its data: the isotopy
  avoids the points of the component that are not on the curve, the sign is that of the
  determinant of the derivative of `G` across the core, and the parallel of `B` is
  null-homologous exactly when that of the twisted tube `A.twist k` is.
* `Knot.Tube.exists_twist_isotopic`: the statement above.
* `Knot.Tube.exists_isotopic_of_parallelHomology_eq_one_sphere`: in the 3-sphere, tubes that are
  zero-framed on the component carry isotopic knots from every curve, up to the reflection of the
  discs.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The links `D` and `D'` are isotopic off the set `S`: they are joined by a smooth family of
links none of which meets `S`. -/
def IsotopicOff (S : Set M) (D D' : Link I M n) : Prop :=
  ∃ F : ℝ → Link I M n, IsSmoothFamily F ∧ F 0 = D ∧ F 1 = D' ∧ ∀ u j t, F u j t ∉ S

/-- Links that are isotopic off a set are isotopic. -/
theorem IsotopicOff.isotopic {S : Set M} {D D' : Link I M n} (h : IsotopicOff S D D') :
    D.IsotopicB D' := by
  obtain ⟨F, hF, h0, h1, -⟩ := h
  exact ⟨F, hF, h0, h1⟩

/-- Links that are isotopic off a set are isotopic off every smaller set. -/
theorem IsotopicOff.mono {S S' : Set M} {D D' : Link I M n} (h : IsotopicOff S D D')
    (hS : S' ⊆ S) : IsotopicOff S' D D' := by
  obtain ⟨F, hF, h0, h1, hoff⟩ := h
  exact ⟨F, hF, h0, h1, fun u j t hx => hoff u j t (hS hx)⟩

/-- Two members of a smooth family of links that does not meet a set are isotopic off it. -/
theorem isotopicOff_of_isSmoothFamily {F : ℝ → Link I M n} (hF : IsSmoothFamily F) {S : Set M}
    (hS : ∀ u j t, F u j t ∉ S) (a b : ℝ) : IsotopicOff S (F a) (F b) := by
  refine ⟨fun u => F (a + u * (b - a)),
    IsSmoothFamily.comp hF (φ := fun u => a + u * (b - a))
      (contDiff_const.add (contDiff_id.mul contDiff_const)), ?_, ?_, fun u j t => hS _ j t⟩
  · simp
  · simp

/-- Isotopy off a set is transitive. -/
theorem IsotopicOff.trans {S : Set M} {D D' D'' : Link I M n} (h : IsotopicOff S D D')
    (h' : IsotopicOff S D' D'') : IsotopicOff S D D'' := by
  obtain ⟨F, hF, hF0, hF1, hFS⟩ := h
  obtain ⟨G, hG, hG0, hG1, hGS⟩ := h'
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
    have h1 : Real.smoothTransition (3 * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h1, h2, hF1, hG0]
  · simp [hF0]
  · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h1, if_false, h2, hG1]
  · intro u j t
    by_cases hu : u < 1 / 2
    · simp only [hu, if_true]
      exact hFS _ j t
    · simp only [hu, if_false]
      exact hGS _ j t

end Link

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The knots carried by a tube from the images of a curve under two members of a core family
are isotopic, off the points of the component that do not lie on the curve. -/
theorem exists_isotopicOff_of_isCoreFamily (T : Tube L) (i : Fin n) {Γ : ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : IsCoreFamily Γ) {c : ℝ → ℝ × ℂ} (hc : ContDiff ℝ ∞ c) (u₀ u₁ : ℝ)
    {D : Link (𝓡 3) M 1} (hD : ∀ t, D 0 t = T i (Γ u₀ (c t))) :
    ∃ D' : Link (𝓡 3) M 1, (∀ t, D' 0 t = T i (Γ u₁ (c t))) ∧
      Link.IsotopicOff {x | x ∈ Set.range (L i) ∧ ∀ t, (c t).2 = 0 → x ≠ L i (c t).1} D D' := by
  obtain ⟨F, hF, hFv⟩ := T.exists_isSmoothFamily_of_isCoreFamily i hΓ hc u₀ hD
  have e : F u₀ = D := by
    refine Link.ext fun j t => ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hFv, hD]
  refine ⟨F u₁, fun t => hFv u₁ t, ?_⟩
  rw [← e]
  refine Link.isotopicOff_of_isSmoothFamily hF (fun u j t hx => ?_) u₀ u₁
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [hFv] at hx
  by_cases h0 : (c t).2 = 0
  · refine hx.2 t h0 ?_
    have e1 : c t = ((c t).1, 0) := Prod.ext rfl h0
    rw [e1, hΓ.core, T.core]
  · exact T.apply_isCoreFamily_notMem_range i hΓ u h0 hx.1

/-- **Uniqueness of tubes.**  Let `A` and `B` be tubes of the same link and `i` a component.
There are an integer `k` and a sign `ε` such that, for every smooth curve `c = (c₁, c₂)` of
`ℝ × ℂ` from which `B` carries a knot `D`, the tube `A` carries a knot `D'` from the curve
`(c₁, e^{ik c₁} c₂)`, or `(c₁, e^{ik c₁} conj c₂)` when `ε = false`, and `D` is isotopic to `D'`
through knots that meet the `i`-th component of the link only at the points of the core that `c`
passes through.  Moreover:

* a radial shrinking of `B` reads `A ∘ G` for an embedding `G` of the solid torus fixing the
  core, and `ε = true` exactly if the derivative of `G` across the core has positive determinant;
* the parallel of `B` is null-homologous in the complement of the component exactly if the
  parallel of the twisted tube `A.twist k'` is, for any `k'` with `k' i = k`. -/
theorem exists_twist_isotopicOff (A B : Tube L) (i : Fin n) :
    ∃ (S : ℝ) (G : ℝ × ℂ → ℝ × ℂ) (k : ℤ) (ε : Bool), 0 ≤ S ∧ IsCoreFamily (fun _ : ℝ => G) ∧
      (∀ p : ℝ × ℂ, A i (G p) = B i (p.1, radialShrink S p.2)) ∧
      (ε = true ↔ ∀ t, 0 < coreDet G t) ∧
      (∀ k' : Fin n → ℤ, k' i = k →
        (B.parallelHomology i = 1 ↔ (A.twist k').parallelHomology i = 1)) ∧
      ∀ c : ℝ → ℝ × ℂ, ContDiff ℝ ∞ c → ∀ D : Link (𝓡 3) M 1, (∀ t, D 0 t = B i (c t)) →
        ∃ D' : Link (𝓡 3) M 1,
          (∀ t, D' 0 t = A i ((c t).1, Complex.exp (k * (c t).1 * Complex.I) *
            (if ε then (c t).2 else (starRingEnd ℂ) (c t).2))) ∧
          Link.IsotopicOff {x | x ∈ Set.range (L i) ∧ ∀ t, (c t).2 = 0 → x ≠ L i (c t).1}
            D D' := by
  obtain ⟨S, G, hS, hG, hAG⟩ := A.exists_isCoreFamily_lift B i
  obtain ⟨Γ₃, a, b, hΓ₃, hΓ₃1, ha, hb, hpa, hpb, hdet, hne, hΓ₃0⟩ :=
    exists_isCoreFamily_straighten hG
  obtain ⟨Γ₄, k, ε, hΓ₄, hΓ₄0, hΓ₄1, hε⟩ := exists_isCoreFamily_frame_twist_sign ha hb hpa hpb
    (fun t => by rw [hdet]; exact hne t)
  have hΓ₁ := isCoreFamily_radialShrink hS
  have key : ∀ c : ℝ → ℝ × ℂ, ContDiff ℝ ∞ c → ∀ D : Link (𝓡 3) M 1,
      (∀ t, D 0 t = B i (c t)) → ∃ D' : Link (𝓡 3) M 1,
        (∀ t, D' 0 t = A i ((c t).1, Complex.exp (k * (c t).1 * Complex.I) *
          (if ε then (c t).2 else (starRingEnd ℂ) (c t).2))) ∧
        Link.IsotopicOff {x | x ∈ Set.range (L i) ∧ ∀ t, (c t).2 = 0 → x ≠ L i (c t).1}
          D D' := by
    intro c hc D hD
    obtain ⟨D₁, hD₁, h1⟩ := B.exists_isotopicOff_of_isCoreFamily i hΓ₁ hc 0 1 (D := D)
      (fun t => by
        rw [hD]
        simp [Real.smoothTransition.zero, radialShrink_zero_left])
    obtain ⟨D₂, hD₂, h2⟩ := A.exists_isotopicOff_of_isCoreFamily i hΓ₃ hc 1 0 (D := D₁)
      (fun t => by
        rw [hD₁, hΓ₃1, hAG]
        simp [Real.smoothTransition.one])
    obtain ⟨D₃, hD₃, h3⟩ := A.exists_isotopicOff_of_isCoreFamily i hΓ₄ hc 0 1 (D := D₂)
      (fun t => by rw [hD₂, hΓ₃0, hΓ₄0])
    exact ⟨D₃, fun t => by rw [hD₃, hΓ₄1], (h1.trans h2).trans h3⟩
  refine ⟨S, G, k, ε, hS, hG, hAG, ?_, ?_, key⟩
  · rw [hε]
    simp only [hdet]
  · intro k' hk'
    obtain ⟨D', hD', F, hF, hF0, hF1, hoff⟩ := key (fun t => (t, 1))
      (contDiff_id.prodMk contDiff_const) (B.longKnot i 0 1) (fun t => by simp)
    refine B.parallelHomology_eq_one_iff_of_isSmoothFamily (A.twist k') i F hF
      (fun u t hx => hoff u 0 t ⟨hx, fun t' h0 => absurd h0 one_ne_zero⟩)
      (fun t => by rw [hF0]; simp) (fun t => ?_)
    rw [hF1, hD', twist_apply, hk']
    cases ε <;> simp

/-- **Uniqueness of tubes, for the knots they carry.**  Let `A` and `B` be tubes of the same
link and `i` a component.  There are an integer `k` and a sign `ε` such that every knot carried
by `B` from a smooth curve `c = (c₁, c₂)` of `ℝ × ℂ` is isotopic to the knot carried by `A` from
the curve `(c₁, e^{ik c₁} c₂)`, or from `(c₁, e^{ik c₁} conj c₂)` when `ε = false`. -/
theorem exists_twist_isotopic (A B : Tube L) (i : Fin n) :
    ∃ (k : ℤ) (ε : Bool), ∀ c : ℝ → ℝ × ℂ, ContDiff ℝ ∞ c → ∀ D : Link (𝓡 3) M 1,
      (∀ t, D 0 t = B i (c t)) → ∃ D' : Link (𝓡 3) M 1,
        (∀ t, D' 0 t = A i ((c t).1, Complex.exp (k * (c t).1 * Complex.I) *
          (if ε then (c t).2 else (starRingEnd ℂ) (c t).2))) ∧ D.IsotopicB D' := by
  obtain ⟨-, -, k, ε, -, -, -, -, -, key⟩ := A.exists_twist_isotopicOff B i
  refine ⟨k, ε, fun c hc D hD => ?_⟩
  obtain ⟨D', hD', h⟩ := key c hc D hD
  exact ⟨D', hD', h.isotopic⟩

/-- **Uniqueness of tubes with null-homologous parallels.**  Let `A` and `B` be tubes of the
same link whose parallels on the component `i` are null-homologous in the complement of that
component, and suppose that `A` has at most one framing number there.  Then there is a sign `ε`
such that every knot carried by `B` from a smooth curve `c = (c₁, c₂)` of `ℝ × ℂ` is isotopic to
the knot carried by `A` from the same curve, or from `(c₁, conj c₂)` when `ε = false`. -/
theorem exists_isotopic_of_parallelHomology_eq_one (A B : Tube L) (i : Fin n)
    (hu : ∀ a a' : ℤ, A.HasFraming i a → A.HasFraming i a' → a = a')
    (hA : A.parallelHomology i = 1) (hB : B.parallelHomology i = 1) :
    ∃ ε : Bool, ∀ c : ℝ → ℝ × ℂ, ContDiff ℝ ∞ c → ∀ D : Link (𝓡 3) M 1,
      (∀ t, D 0 t = B i (c t)) → ∃ D' : Link (𝓡 3) M 1,
        (∀ t, D' 0 t = A i ((c t).1, if ε then (c t).2 else (starRingEnd ℂ) (c t).2)) ∧
          D.IsotopicB D' := by
  obtain ⟨-, -, k, ε, -, -, -, -, hfr, key⟩ := A.exists_twist_isotopicOff B i
  have hk : k = 0 := by
    have h1 : (A.twist fun _ => k).HasFraming i (-k + k) := by
      unfold HasFraming
      rw [neg_add_cancel, zpow_zero]
      exact (hfr (fun _ => k) rfl).1 hB
    have h2 : A.HasFraming i (-k) := (A.hasFraming_twist_iff (fun _ => k) i (-k)).1 h1
    have h3 : A.HasFraming i 0 := by
      unfold HasFraming
      rw [zpow_zero]
      exact hA
    exact neg_eq_zero.1 (hu _ _ h2 h3)
  subst hk
  refine ⟨ε, fun c hc D hD => ?_⟩
  obtain ⟨D', hD', h⟩ := key c hc D hD
  refine ⟨D', fun t => ?_, h.isotopic⟩
  rw [hD']
  simp

/-- **Uniqueness of zero-framed tubes in the 3-sphere.**  Let `A` and `B` be tubes of the same
link of the 3-sphere whose parallels on the component `i` are null-homologous in the complement
of that component.  Then there is a sign `ε` such that every knot carried by `B` from a smooth
curve `c = (c₁, c₂)` of `ℝ × ℂ` is isotopic to the knot carried by `A` from the same curve, or
from `(c₁, conj c₂)` when `ε = false`. -/
theorem exists_isotopic_of_parallelHomology_eq_one_sphere
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (A B : Tube L)
    (i : Fin n) (hA : A.parallelHomology i = 1) (hB : B.parallelHomology i = 1) :
    ∃ ε : Bool, ∀ c : ℝ → ℝ × ℂ, ContDiff ℝ ∞ c →
      ∀ D : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∀ t, D 0 t = B i (c t)) →
          ∃ D' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
            (∀ t, D' 0 t = A i ((c t).1, if ε then (c t).2 else (starRingEnd ℂ) (c t).2)) ∧
              D.IsotopicB D' :=
  A.exists_isotopic_of_parallelHomology_eq_one B i (fun _ _ h h' => h.unique_sphere h') hA hB

end Tube

end Knot
