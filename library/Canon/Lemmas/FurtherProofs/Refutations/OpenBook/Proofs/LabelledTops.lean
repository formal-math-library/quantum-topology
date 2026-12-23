/-
The product of the tops of a frame for the surgery triangle has two labels.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.MeridianJump
import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.Proofs.TopTriangle
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LabelledSums

/-!
# The labels of the product of the tops

In the quadruple of a frame for the surgery triangle the product of the first two tops is zero in
the field with two elements, because the triangles at the third top come in two classes.  These have
different multiplicities on the two sides of the meridian, so with this difference as a label the
product is the third top with the labels zero and one.

## Main definitions

* `FurtherProofs.OpenBook.labelPoints`: the basepoint and the points beside the meridian.

## Main results

* `FurtherProofs.OpenBook.triangleSum_tops`: the product of the tops.
-/

open Function Set FloerAnalysis FloerAnalysis.Weighted FloerAnalysis.Degeneration HeegaardFloer
open HeegaardFloer.CurveFamily Manifold3 FloerTheory.RectangleSigns
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open scoped Manifold Matrix

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t) (ε : ℝ)

/-- The basepoint and the points on the two sides of the meridian. -/
def labelPoints : Fin 3 → S := ![F.base, meridianPoint F ε true, meridianPoint F ε false]

variable [RiemannSurface S] [Nonempty S] {F ε} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hε : 0 < ε} {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
  (hεr : ε ≤ F.radius / 2) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

open scoped Classical in
include h hε16 hεr hS hc in
/-- **The product of the tops has two labels.** -/
theorem triangleSum_tops
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hends : TriangleEnds labelValue F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      (labelPoints F ε) Jab Jbc Jac L)
    {x : Gen F.meridianSystem (F.middleSystem hε hε')} (hx : x.1 = F.topFirst ε)
    {y : Gen (F.middleSystem hε hε') (F.longitudeSystem ε)} (hy : y.1 = F.topSecond ε)
    {z : Gen F.meridianSystem (F.longitudeSystem ε)} (hz : z.1 = F.topThird)
    (hdom : ∀ v (s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
      x y v), ∃ g : S → ℤ, HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) x.1 y.1 v.1 g ∧ (∀ p ∉ F.upperSet hε hε', 0 ≤ g p) ∧
      ∀ p ∉ F.upperSet hε hε', ∀ n, IsTriangleMultiplicity p s.1.1 n ↔ n = g p)
    {T₁ : F.TopRegions hε hε' (-1) ((0 : ℤ) : ℝ) (3 / 10)}
    {T₂ : F.TopRegions hε hε' 1 ((1 : ℤ) : ℝ) (7 / 10)}
    (hodd₁ : Odd (Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) L x y z //
      ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k}, IsTriangleMultiplicity p s.1.1 0}))
    (hodd₂ : Odd (Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) L x y z //
      ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k}, IsTriangleMultiplicity p s.1.1 0}))
    (v : Gen F.meridianSystem (F.longitudeSystem ε)) :
    triangleSum labelValue F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      (labelPoints F ε) L x y v =
        if v = z then AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1 else 0 := by
  have : CompactSpace S := hS.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain ⟨z, hz'⟩ := z
  obtain rfl : x = F.topFirst ε := hx
  obtain rfl : y = F.topSecond ε := hy
  obtain rfl : z = F.topThird := hz
  have hr' := h.le_radius
  have hε4 : ε < 1 / 4 := by linarith
  have hc₁ : IsCorner (-1) 0 (3 / 10) := Or.inl ⟨rfl, rfl, rfl⟩
  have hc₂ : IsCorner 1 1 (7 / 10) := Or.inr ⟨rfl, rfl, rfl⟩
  have hbase : F.base ∉ F.upperSet hε hε' := notMem_upperSet_iff.2 h.base_notMem.2
  obtain ⟨ψ₁, f₁, -, hμ₁, hf₁, hp₁⟩ := T₁.exists_class h hε4 hc₁
  obtain ⟨ψ₂, f₂, -, hμ₂, hf₂, hp₂⟩ := T₂.exists_class h hε4 hc₂
  have hp₁' := fun p hp => hp₁ p (notMem_upperSet_iff.1 hp).1 (notMem_upperSet_iff.1 hp).2.1
    (notMem_upperSet_iff.1 hp).2.2
  have hp₂' := fun p hp => hp₂ p (notMem_upperSet_iff.1 hp).1 (notMem_upperSet_iff.1 hp).2.1
    (notMem_upperSet_iff.1 hp).2.2
  obtain ⟨hs₁, hs₂, hsT₂, hsT₁⟩ := h.samples hε16
  have hε8 : ε < 1 / 8 := by linarith
  have hε2 : ε < 1 / 2 := by linarith
  -- a triangle that misses the basepoint
  have key : ∀ v (s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
      ⟨F.topFirst ε, hx'⟩ ⟨F.topSecond ε, hy'⟩ v), IsTriangleMultiplicity F.base s.1.1 0 →
      v.1 = F.topThird ∧ ∃ a : ℤ, (∀ m m', IsTriangleMultiplicity (labelPoints F ε 1) s.1.1 m →
        IsTriangleMultiplicity (labelPoints F ε 2) s.1.1 m' → m - m' = a) ∧
        ((a = 1 ∧ (∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k},
            IsTriangleMultiplicity p s.1.1 0) ∧
          ¬ ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k},
            IsTriangleMultiplicity p s.1.1 0) ∨
        a = 0 ∧ (∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k},
            IsTriangleMultiplicity p s.1.1 0) ∧
          ¬ ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k},
            IsTriangleMultiplicity p s.1.1 0) := by
    intro v s hs
    obtain ⟨g, hg, hnn, hmult⟩ := hdom v s
    have hg0 : g F.base = 0 := ((hmult _ hbase 0).1 hs).symm
    obtain ⟨hv, hA, hB, hor⟩ := h.eq_topThird_and_eqOn hε16 hεr hS hc hμ₁ hμ₂ hf₁ hf₂ hp₁' hp₂'
      v.2 s.1.2 hg hg0 hnn fun p hp => (hmult p hp _).2 rfl
    refine ⟨hv, g (F.squeezedTorus ε (1 / 10, 1 / 10)), fun m m' hm hm' => ?_, ?_⟩
    · have hoff := fun b => notMem_upperSet_iff.2 ⟨(meridianPoint_notMem F hε hε' hε2 hr' b).2 1,
        (meridianPoint_notMem F hε hε' hε2 hr' b).2 2,
        (meridianPoint_notMem F hε hε' hε2 hr' b).2 3⟩
      rw [(hmult _ (hoff true) m).1 hm, (hmult _ (hoff false) m').1 hm']
      exact (meridianJump_of_triangle_upper F hε hε' hε2 hr' hg).trans
        (congrArg Prod.fst (label_eq_of_base_eq_zero hε8 hr' hg hg0))
    · rcases hor with e | e
      · refine Or.inl ⟨(e _ hs₁).trans hA, fun p hp => (hmult p hp.1 0).2 ?_, fun h0 => ?_⟩
        · rw [e p hp.1, (hp₁' p hp.1).2.1 hp.2]
        · have := (hmult _ hs₁ 0).1 (h0 (F.squeezedTorus ε (1 / 10, 1 / 10)) ⟨hs₁, hsT₂ T₂⟩)
          rw [e _ hs₁, hA] at this
          exact zero_ne_one this
      · refine Or.inr ⟨(e _ hs₁).trans ((hp₂' _ hs₁).2.1 (hsT₂ T₂)),
          fun p hp => (hmult p hp.1 0).2 ?_, fun h0 => ?_⟩
        · rw [e p hp.1, (hp₂' p hp.1).2.1 hp.2]
        · have := (hmult _ hs₂ 0).1 (h0 (F.squeezedTorus ε (7 / 10, 7 / 10)) ⟨hs₂, hsT₁ T₁⟩)
          rw [e _ hs₂, hB] at this
          exact zero_ne_one this
  have hP := fun (s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
      ⟨F.topFirst ε, hx'⟩ ⟨F.topSecond ε, hy'⟩ v) i => existsUnique_isTriangleMultiplicity
    (fun k => (hends.off i k).1) (fun k => (hends.off i k).2.1) (fun k => (hends.off i k).2.2)
      s.1.1
  ext r
  refine (coeff_finsum_labelValue hP (hends.nonneg _ _ v) (hends.finite _ _ v) r).trans ?_
  by_cases hv : v.1 = F.topThird
  swap
  · rw [if_neg fun e => hv (congrArg Subtype.val e)]
    exact (congrArg Nat.cast (@Nat.card_of_isEmpty _ ⟨fun s => hv (key v s.1 s.2.1).1⟩)).trans
      Nat.cast_zero
  obtain ⟨v, hv'⟩ := v
  obtain rfl : v = F.topThird := hv
  rw [if_pos rfl]
  have hlab : ∀ s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
      ⟨F.topFirst ε, hx'⟩ ⟨F.topSecond ε, hy'⟩ ⟨F.topThird, hv'⟩,
      IsTriangleMultiplicity F.base s.1.1 0 ∧ (∃ m,
        IsTriangleMultiplicity (labelPoints F ε 1) s.1.1 (m + r) ∧
          IsTriangleMultiplicity (labelPoints F ε 2) s.1.1 m) ↔
      r = 1 ∧ (∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k},
          IsTriangleMultiplicity p s.1.1 0) ∨
        r = 0 ∧ ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k},
          IsTriangleMultiplicity p s.1.1 0 := by
    intro s
    have hb : (∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k},
          IsTriangleMultiplicity p s.1.1 0) ∨ (∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k},
          IsTriangleMultiplicity p s.1.1 0) → IsTriangleMultiplicity F.base s.1.1 0 := by
      rintro (h0 | h0)
      exacts [h0 F.base ⟨hbase, T₁.base_notMem hε4 hr' hc₁⟩,
        h0 F.base ⟨hbase, T₂.base_notMem hε4 hr' hc₂⟩]
    have hm : ∀ a : ℤ, (∀ m m', IsTriangleMultiplicity (labelPoints F ε 1) s.1.1 m →
        IsTriangleMultiplicity (labelPoints F ε 2) s.1.1 m' → m - m' = a) →
        ((∃ m, IsTriangleMultiplicity (labelPoints F ε 1) s.1.1 (m + r) ∧
          IsTriangleMultiplicity (labelPoints F ε 2) s.1.1 m) ↔ r = a) := fun a ha => by
      obtain ⟨m, hm, -⟩ := hP s 1
      obtain ⟨m', hm', -⟩ := hP s 2
      refine ⟨fun ⟨i, hi, hi'⟩ => by rw [← ha _ _ hi hi', add_sub_cancel_left], fun e =>
        ⟨m', ?_, hm'⟩⟩
      rwa [e, ← ha m m' hm hm', add_sub_cancel]
    constructor
    · rintro ⟨h0, h1⟩
      obtain ⟨-, a, ha, ⟨rfl, h2, -⟩ | ⟨rfl, h2, -⟩⟩ := key _ s h0
      exacts [Or.inl ⟨(hm _ ha).1 h1, h2⟩, Or.inr ⟨(hm _ ha).1 h1, h2⟩]
    · rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
      · have h0 := hb (Or.inl h1)
        obtain ⟨-, a, ha, ⟨rfl, -, -⟩ | ⟨-, -, h2⟩⟩ := key _ s h0
        exacts [⟨h0, (hm _ ha).2 rfl⟩, absurd h1 h2]
      · have h0 := hb (Or.inr h1)
        obtain ⟨-, a, ha, ⟨-, -, h2⟩ | ⟨rfl, -, -⟩⟩ := key _ s h0
        exacts [absurd h1 h2, ⟨h0, (hm _ ha).2 rfl⟩]
  refine (congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight hlab))).trans ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : r = 1
  · subst h1
    rw [if_neg zero_ne_one, if_pos rfl, zero_add]
    refine (congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_))).trans
      (ZMod.natCast_eq_one_iff_odd.2 hodd₁)
    exact ⟨fun e => e.elim And.right fun e => absurd e.1 one_ne_zero, fun e => Or.inl ⟨rfl, e⟩⟩
  by_cases h0 : r = 0
  · subst h0
    rw [if_neg one_ne_zero, if_pos rfl, add_zero]
    refine (congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_))).trans
      (ZMod.natCast_eq_one_iff_odd.2 hodd₂)
    exact ⟨fun e => e.elim (fun e => absurd e.1 zero_ne_one) And.right, fun e => Or.inr ⟨rfl, e⟩⟩
  have : IsEmpty {s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
      ⟨F.topFirst ε, hx'⟩ ⟨F.topSecond ε, hy'⟩ ⟨F.topThird, hv'⟩ //
        r = 1 ∧ (∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k},
          IsTriangleMultiplicity p s.1.1 0) ∨
        r = 0 ∧ ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k},
          IsTriangleMultiplicity p s.1.1 0} :=
    ⟨fun s => s.2.elim (fun e => h1 e.1) fun e => h0 e.1⟩
  rw [Nat.card_of_isEmpty, if_neg (Ne.symm h0), if_neg (Ne.symm h1), Nat.cast_zero, add_zero]

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
