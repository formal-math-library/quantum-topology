/-
Isomorphisms of marked bundles over cobordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FourCobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedNear

/-!
# Marked bundles over cobordisms

Two bundles with the same marking over a cobordism of orbifolds of dimension three are isomorphic.
The isomorphism fits to their lifts to the unit quaternions.  Before the cobordism it is a given
one, and after it does not depend on the time.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsMarked.exists_isConjugation_cobordism`
-/

open scoped Quaternion
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 4}

/-- The lifts of a marked bundle are given where the point is neither singular nor marked. -/
private theorem exists_mem_iff {w : Set X} {F' : QuaternionBundle T'} {w' : Set X'} {κ : Type*}
    {O : κ → Set X'} {p : κ → X' → ℍ[ℝ]} (hF' : F'.IsMarked w' O p)
    {j : OpenPartialHomeomorph X X'}
    (hj : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hjw : ∀ x, j x ∈ w' ↔ x ∈ w) (x : X) : (∃ k, j x ∈ O k) ↔ x ∈ (singularSet I X ∪ w)ᶜ := by
  obtain ⟨e, he⟩ := hj x
  rw [← mem_iUnion, hF'.isUnitLift.iUnion_eq, mem_compl_iff, mem_compl_iff, mem_union, mem_union,
    he.mem_singularSet_iff, hjw]

variable [I.Boundaryless] [T2Space X] [I'.Boundaryless]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {J : ModelWithCorners ℝ E₃ H₃} {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace J N] {S S' : MetricFrame J N 3} {B : QuaternionBundle S}
  {B' : QuaternionBundle S'}

/-- **Marked bundles over cobordisms are isomorphic.**  The time is `τ`.  The isomorphism `g` is
given before the time `0`, and after the time `1` the bundles are cylinders along `c`. -/
theorem QuaternionBundle.IsMarked.exists_isConjugation_cobordism (hd : IsLocallyDouble I X)
    (hX : IsSharp I X) {w : Set X} (hw : IsMarking I w) {F : QuaternionBundle T}
    (hF : F.IsMarked w (fun _ : Unit => (singularSet I X ∪ w)ᶜ) fun _ _ => 1)
    {F' : QuaternionBundle T'} {w' : Set X'} {κ : Type*} {O : κ → Set X'} {p : κ → X' → ℍ[ℝ]}
    (hF' : F'.IsMarked w' O p) {j : OpenPartialHomeomorph X X'} (hjs : j.source = univ)
    (hj : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hjw : ∀ x, j x ∈ w' ↔ x ∈ w) {τ : X → ℝ} (hτ : IsSmoothFunction I τ)
    (hτc : ∀ a b, IsCompact (τ ⁻¹' Icc a b))
    (hτS : ∀ x, ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, 1 < τ y) ∧
      ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X)
    {A : Set X} {hA : IsOpen A} {g : X → ℍ[ℝ]} (hAτ : ∀ x, τ x < 0 → x ∈ A)
    (hg : F.IsConjugation F' (j.restrOpen A hA) (singularSet I X ∪ w)ᶜ g)
    (hgp : ∀ k, ContinuousOn (fun y => (p k (j y))⁻¹ * g y) (A ∩ j ⁻¹' O k))
    {c : OpenPartialHomeomorph (ℝ × N) X} (hc : c.source = Ioi 0 ×ˢ univ)
    (hct : c.target = {x | 1 < τ x}) (hcτ : ∀ t y, 0 < t → τ (c (t, y)) = 1 + t)
    (hB : B.cylinder.AgreesAlong F.toMetricBundle c)
    (hB' : B'.cylinder.AgreesAlong F'.toMetricBundle (c.trans j))
    (hcw : ∀ s t y, 0 < s → 0 < t → c (s, y) ∈ w → c (t, y) ∈ w)
    (hcp : ∀ k s t y, 0 < s → 0 < t → j (c (s, y)) ∈ O k →
      j (c (t, y)) ∈ O k ∧ p k (j (c (t, y))) = p k (j (c (s, y)))) :
    ∃ f : X → ℍ[ℝ], F.IsConjugation F' j (singularSet I X ∪ w)ᶜ f ∧
      (∀ k, ContinuousOn (fun y => (p k (j y))⁻¹ * f y) (j ⁻¹' O k)) ∧
      (∃ a, ∀ x, τ x < a → f x = g x) ∧
        ∃ (b : ℝ) (h : N → ℍ[ℝ]), ∀ t y, b ≤ t → f (c (t, y)) = h y := by
  have hOV := exists_mem_iff hF' hj hjw
  have hcS {t : ℝ} {y : N} (ht : 0 < t) : c (t, y) ∈ singularSet I X ↔ y ∈ singularSet J N := by
    obtain ⟨e, he, -⟩ := hB.isPositive (t, y) (hc.superset ⟨ht, mem_univ y⟩)
    rw [he.mem_singularSet_iff, singularSet_prod, mem_prod, and_iff_right (mem_univ _)]
  obtain ⟨U, hU, f, hUu, hf, hfp, ⟨a, -, ha⟩, hb⟩ :=
    QuaternionBundle.exists_isConjugation_cobordism_of_forall hd F F' hjs
      (V := (singularSet I X ∪ w)ᶜ) (P := fun k => j ⁻¹' O k) (p := fun k x => p k (j x)) (Q := ∅)
      (by rw [← preimage_compl, compl_compl]; exact hw.isNonseparating)
      (fun y hy => hX y (by
        have h1 := mt proj_mem_singularSet.2 fun h => hy (.inl h)
        push Not at h1
        exact h1))
      (fun x hx q => by simpa using (hF.isUnitLift.isUnitFrame ()).2 x hx q)
      (fun k => (hF'.isUnitLift.isOpen k).preimage (continuousOn_univ.1 (hjs ▸ j.continuousOn)))
      (fun x hx => mem_iUnion.2 ((hOV x).2 hx))
      (fun k x => norm_ne_zero_iff.1 (by simp [(hF'.isUnitLift.isUnitFrame k).1]))
      (fun x => by
        obtain ⟨A, hA, g, hxA, hg, hgp⟩ := hF.exists_isConjugation_near hd hX hw hF'
          (fun x _ => hj x) (fun x _ => hjw x) (hjs ▸ mem_univ x)
        exact ⟨A, hA, g, hxA, hg, fun k => (hgp k).mono fun y hy =>
          ⟨⟨hy.1.1, hjs ▸ mem_univ y⟩, hy.1.2⟩⟩) hτ hτc isOpen_empty (fun x hx => hx.elim)
      (fun x => (hτS x).imp fun C h => ⟨h.1, h.2.1, h.2.2.1.imp fun y hy => ⟨hy.1, .inr hy.2⟩,
        h.2.2.2⟩) hAτ hg (fun k => (hgp k).mono inter_subset_left) hc hct hcτ hB hB'
      (fun s t y hs ht h => by
        rintro (h1 | h1)
        exacts [h (.inl ((hcS hs).2 ((hcS ht).1 h1))), h (.inr (hcw t s y ht hs h1))])
      fun k s t y hs ht => hcp k s t y (one_half_pos.trans hs) (one_half_pos.trans ht)
  have hU' (x : X) : x ∈ U := hUu (notMem_empty x)
  exact ⟨f, hf.of_eqOn (fun x _ => ⟨hjs ▸ mem_univ x, hU' x⟩) fun _ _ => rfl,
    fun k => (hfp k).mono fun x hx => ⟨⟨hU' x, hx⟩, (hOV x).1 ⟨k, hx⟩⟩, ⟨a, ha⟩, hb⟩

end FurtherProofs.Orbifold
