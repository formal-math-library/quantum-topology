/-
The index of a loop at a generator that has periodic classes of index zero with all jumps.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star

/-!
# Loops at a generator with all periodic classes

On a diagram with one basepoint the complement of the upper circles is connected, so a domain
that does not jump across the lower circles is constant.  If periodic classes of index zero at a
generator take all jumps across the lower circles, every class from the generator to itself is
one of them and a multiple of the surface, so its index is twice its multiplicity at the
basepoint.

## Main results

* `FloerAnalysis.PointedDiagram.eq_of_forall_hasJump_zero_lower`: domains without jumps across
  the lower circles are constant.
* `FloerAnalysis.PointedDiagram.maslovIndex_loop_of_jumps`: the index of a loop.
-/

noncomputable section

open Set Filter HeegaardFloer
open scoped Manifold Topology

namespace FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable (D : PointedDiagram) [Subsingleton (Fin D.k)]

/-- With one basepoint the complement of the upper circles is connected. -/
theorem isPreconnected_compl_upper : IsPreconnected (⋃ j, range (D.upper j))ᶜ := by
  rcases Set.eq_empty_or_nonempty (⋃ j, range (D.upper j))ᶜ with h | ⟨p, hp⟩
  · rw [h]; exact isPreconnected_empty
  obtain ⟨m, hm, -⟩ := D.upper_component p hp
  refine isPreconnected_of_forall p fun q hq => ?_
  obtain ⟨m', hm', -⟩ := D.upper_component q hq
  rw [Subsingleton.elim m' m] at hm'
  refine ⟨connectedComponentIn (⋃ j, range (D.upper j))ᶜ p, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hp, ?_, isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq hm, ← connectedComponentIn_eq hm']
  exact mem_connectedComponentIn hq

/-- **No jumps below.**  With one basepoint a function locally constant off the circles that does
not jump across the lower circles takes one value off the circles. -/
theorem eq_of_forall_hasJump_zero_lower {f : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ᶠ q in 𝓝 p, f q = f p)
    (h0 : ∀ i θ, (∀ j, D.lower i (Circle.exp θ) ∉ range (D.upper j)) → HasJump f (D.lower i) θ 0)
    {p q : D.Surface} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) : f p = f q := by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  set U : Set D.Surface := (⋃ j, range (D.upper j))ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite hb.isClosed_range).isOpen_compl
  have hsub : offCurves (range ∘ D.lower) (range ∘ D.upper) ⊆ U := fun x hx h => hx (Or.inr h)
  have hnear : ∀ x ∈ U, ∃ c, HasValueNear D.lower D.upper f x c := by
    intro x hx
    by_cases hxo : x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)
    · exact ⟨f x, (hf x hxo).mono fun z hz _ => hz, subset_closure hxo⟩
    rcases not_not.1 hxo with h | h
    swap
    · exact absurd h hx
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    have hoff : ∀ j, D.lower i (Circle.exp θ) ∉ range (D.upper j) := fun j hj =>
      hx (mem_iUnion.2 ⟨j, hj⟩)
    exact exists_hasValueNear_of_mem_lower ha hb hf i θ hoff (h0 i θ hoff)
  choose! c hc using hnear
  have hcont : ContinuousOn c U := fun x hx =>
    (continuousAt_const (y := c x)).congr (by
      filter_upwards [(hc x hx).1.eventually_nhds, hUo.mem_nhds hx] with y hy hyU
      obtain ⟨z, hz, hzo⟩ := mem_closure_iff_nhds.1 (hc y hyU).2 _ (inter_mem hy (hc y hyU).1)
      exact (hz.1 hzo).symm.trans (hz.2 hzo)) |>.continuousWithinAt
  have hval : ∀ z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), c z = f z := fun z hz =>
    ((hc z (hsub hz)).1.self_of_nhds hz).symm
  rw [← hval p hp, ← hval q hq]
  exact D.isPreconnected_compl_upper.constant hcont (hsub hp) (hsub hq)

/-- **The index of a loop.**  If classes of index zero at a generator, zero at the basepoint, take
all jumps across the lower circles, every class from the generator to itself has twice the index
of its multiplicity at the basepoint. -/
theorem maslovIndex_loop_of_jumps {θ : D.Generator}
    (hjumps : ∀ n : Fin D.d → ℤ, ∃ (π : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) θ.1 θ.1) (g : D.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) π g ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) π 0 ∧ (∀ i, g (D.w i) = 0) ∧
      ∀ k t, (∀ j, D.lower k (Circle.exp t) ∉ range (D.upper j)) →
        HasJump g (D.lower k) t (n k))
    (i₀ : Fin D.k)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) θ.1 θ.1} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n) : μ = 2 * n := by
  have ha := D.isCurveFamily_lower
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨s, t, -, -, hs, ht, -, -, hjump, -⟩ :=
    exists_boundary_jumps ha D.isCurveFamily_upper hf
  have he : ∀ k, Circle.exp (t k) = Circle.exp (s k) :=
    congrFun ((isClosedEmbedding_mk_curves ha).injective (ht.trans hs.symm))
  choose N hN using fun k => Circle.exp_eq_exp.1 (he k)
  obtain ⟨π, g, hg, hπ, hgw, hgjump⟩ := hjumps N
  have hconst : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      f q - g q = f (D.w i₀) - g (D.w i₀) := fun q hq =>
    D.eq_of_forall_hasJump_zero_lower (f := fun x => f x - g x)
      (fun p hp => by
        filter_upwards [hf.eventually_eq ha D.isCurveFamily_upper hp,
          hg.eventually_eq ha D.isCurveFamily_upper hp] with z h₁ h₂
        rw [h₁, h₂])
      (fun k φ hoff => by
        have h := (hjump k φ hoff).sub (hgjump k φ hoff)
        rw [hN k, DomainDetermines.crossCount_add_int_mul, sub_self] at h
        exact h)
      hq (D.w_notMem i₀)
  have hk : (D.k : ℤ) = 1 := by
    exact_mod_cast le_antisymm (Fin.subsingleton_iff_le_one.1 ‹_›) i₀.pos
  have h := D.isMaslovIndex_eq_add hπ hμ hg hf (n := f (D.w i₀)) fun q hq => by
    have := hconst q hq
    rw [hgw i₀, sub_zero] at this
    linarith
  rw [h, hk, (hf _ (D.w_notMem i₀) n).1 hn]
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram
