/-
The rule of signs that counts the jumps of a domain across the lower circles.
-/
import Canon.Lemmas.FloerApplications.Based.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.HatMaps

/-!
# The rule of degrees on the lower circles

One number for each lower circle gives signs to the functions that jump by one number across each
lower circle: the sign is that of the sum of the products.  The domain of a class from a generator
to itself has such jumps.  For two families of upper circles these signs come from one sign of the
triple, which reads the function just left and just right of a point of each lower circle.

## Main definitions

* `FurtherNotions.SuturedTransfer.lowerRule`: the rule of the numbers.

## Main results

* `FurtherNotions.SuturedTransfer.isTotalOn_lowerRule`: it gives a sign to each loop.
* `FurtherNotions.SuturedTransfer.haveTripleSigns_lowerRule`: the sign of a triple.
* `FurtherNotions.SuturedTransfer.exists_isTwist_lowerRule`: the twists of a system.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Based FarFloer.Sutured
open FarFloer.Signs (offTriple)
open CurveFamily (IsCurveFamily Crosses)

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- The rule of one number for each lower circle: the sign of the sum of the products of the numbers
and the jumps. -/
def lowerRule (D : BasedDiagram) (n : Fin D.d → ℤ) : SignRule D := fun F ε =>
  ∃ v : Fin D.d → ℤ, (∀ i s, D.lower i (Circle.exp s) ∉ circleSet D.upper →
    HasJump F (D.lower i) s (v i)) ∧ ε = (-1) ^ (∑ i, n i * v i)

/-- The rule gives a sign to the domain of each class from a generator to itself. -/
theorem isTotalOn_lowerRule (D : BasedDiagram) (n : Fin D.d → ℤ) (S : Set D.Generator) :
    IsTotalOn (lowerRule D n) S := fun x _ φ F hF h0 => by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hbc : IsClosed (circleSet D.upper) := isClosed_iUnion_of_finite hb.isClosed_range
  have hP := D.isPeriodicDomain_sub_const hF h0
  simp only [sub_zero] at hP
  choose v h using Surgery.exists_hasJump_of_isSplit ha hbc (finite_curves_inter ha hb D.crosses)
    (isSplit_of_isPeriodicDomain (isClosed_iUnion_of_finite ha.isClosed_range) hbc
      (fun p hp => MOV.exists_isCrossingChart_of_crosses ha hb D.crosses hp) hP)
  exact ⟨_, v, h, rfl⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S}

/-- Each circle of a family has a point off two families that cross it. -/
theorem exists_exp_notMem (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hac : Crosses a c) (i : Fin d) :
    ∃ s : ℝ, a i (Circle.exp s) ∉ circleSet b ∪ circleSet c := by
  have : Nontrivial Circle := ⟨⟨1, Circle.exp Real.pi, fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    norm_num [Circle.coe_exp] at this⟩⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := ((infinite_range_of_injective (ha.injective i)).sdiff
    ((finite_curves_inter ha hb hab).union (finite_curves_inter ha hc hac))).nonempty
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  have hm : a i (Circle.exp s) ∈ circleSet a := mem_iUnion.2 ⟨i, mem_range_self _⟩
  exact ⟨s, fun h => hz (h.imp (fun h => ⟨hm, h⟩) fun h => ⟨hm, h⟩)⟩

/-- The points beside a circle of a family, near a point off a closed set, are off the family and
the set. -/
theorem eventually_sidePoint_notMem (ha : IsCurveFamily a) {B : Set S} (hB : IsClosed B) {i : Fin d}
    {s : ℝ} (h : a i (Circle.exp s) ∉ B) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      sidePoint (a i) s t ∉ circleSet a ∪ B ∧ sidePoint (a i) s (-t) ∉ circleSet a ∪ B := by
  have harr : IsArrangement a := ⟨ha.injective, ha.contMDiff, ha.velocity_ne_zero,
    fun i j hij => finite_empty.subset (ha.disjoint hij).inter_eq.subset⟩
  obtain ⟨-, -, -, hs⟩ := harr.exists_jump (f := fun _ => 0)
    (fun _ _ => Eventually.of_forall fun _ => rfl) i (θ := s) (by
      rintro ⟨j, k, hjk, hj, hk⟩
      exact disjoint_left.1 (ha.disjoint hjk) hj hk)
  have ht := tendsto_sidePoint (a i) s
  have hn := ht.comp (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero)
  filter_upwards [hs, (ht.mono_left nhdsWithin_le_nhds).eventually
    (hB.isOpen_compl.eventually_mem h), (hn.mono_left nhdsWithin_le_nhds).eventually
    (hB.isOpen_compl.eventually_mem h)] with t h₁ h₂ h₃
  exact ⟨not_or.2 ⟨h₁.1, h₂⟩, not_or.2 ⟨h₁.2, h₃⟩⟩

/-- **The sign of a triple** for the rules of one number for each lower circle. -/
theorem haveTripleSigns_lowerRule {Λ : Type*} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c) (n : Λ → Fin d → ℤ) :
    HaveTripleSigns a b c
      (fun l F ε => ∃ v : Fin d → ℤ, (∀ i s, a i (Circle.exp s) ∉ circleSet b →
        HasJump F (a i) s (v i)) ∧ ε = (-1) ^ (∑ i, n l i * v i))
      (fun l F ε => ∃ v : Fin d → ℤ, (∀ i s, a i (Circle.exp s) ∉ circleSet c →
        HasJump F (a i) s (v i)) ∧ ε = (-1) ^ (∑ i, n l i * v i)) := by
  classical
  intro l
  choose s hs using exists_exp_notMem ha hb hc hab hac
  have hcl : IsClosed (circleSet b ∪ circleSet c) :=
    (isClosed_iUnion_of_finite hb.isClosed_range).union
      (isClosed_iUnion_of_finite hc.isClosed_range)
  set O := offTriple (range ∘ a) (range ∘ b) (range ∘ c) with hO
  have hside : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, sidePoint (a i) (s i) t ∈ O ∧
      sidePoint (a i) (s i) (-t) ∈ O := eventually_all.2 fun i => by
    filter_upwards [eventually_sidePoint_notMem ha hcl (hs i)] with t ht
    have hoff : ∀ z ∉ circleSet a ∪ (circleSet b ∪ circleSet c), z ∈ O := fun z hz =>
      ⟨fun h => hz (h.imp id Or.inl), fun h => hz (Or.inr h)⟩
    exact ⟨hoff _ ht.1, hoff _ ht.2⟩
  let U : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  -- the extended function and the sum of its differences
  let ext : (↥O → ℤ) → S → ℤ := fun F z => if h : z ∈ O then F ⟨z, h⟩ else 0
  let σ : (↥O → ℤ) → ℝ → ℤ := fun F t =>
    ∑ i, n l i * (ext F (sidePoint (a i) (s i) t) - ext F (sidePoint (a i) (s i) (-t)))
  -- the sign of a function whose differences are those of a vector
  have key : ∀ (F : S → ℤ) (v : Fin d → ℤ), (∀ i, HasJump F (a i) (s i) (v i)) →
      (if ∀ᶠ t in U, Even (σ (fun p => F p) t) then 1 else -1 : ℤˣ) =
        (-1) ^ (∑ i, n l i * v i) := fun F v hv => by
    have h : ∀ᶠ t in U, σ (fun p => F p) t = ∑ i, n l i * v i := hU (by
      filter_upwards [hside, eventually_all.2 hv] with t ht hv
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ext, dif_pos (ht i).1, dif_pos (ht i).2, hv i])
    rcases Int.even_or_odd (∑ i, n l i * v i) with he | ho
    · rw [if_pos (h.mono fun t ht => ht ▸ he), he.neg_one_zpow]
    · rw [if_neg fun h' => ?_, ho.neg_one_zpow]
      obtain ⟨t, h₁, h₂⟩ := (h.and h').exists
      exact Int.not_even_iff_odd.2 ho (h₁ ▸ h₂)
  refine ⟨fun F => if ∀ᶠ t in U, Even (σ F t) then 1 else -1, ⟨fun F H => ?_, fun k => ?_,
    fun x y φ F hF => ?_⟩, fun F ε hF => ?_⟩
  · have hadd : ∀ t, Even (σ (F + H) t) ↔ (Even (σ F t) ↔ Even (σ H t)) := fun t => by
      rw [← Int.even_add, ← Finset.sum_add_distrib]
      refine iff_of_eq (congrArg Even (Finset.sum_congr rfl fun i _ => ?_))
      have he : ∀ z, ext (F + H) z = ext F z + ext H z := fun z => by
        by_cases hz : z ∈ O <;> simp [ext, hz]
      rw [he, he]
      ring
    have h : (∀ᶠ t in U, Even (σ (F + H) t)) ↔
        ((∀ᶠ t in U, Even (σ F t)) ↔ ∀ᶠ t in U, Even (σ H t)) := by
      simp only [hadd, iff_def, Filter.eventually_and, Ultrafilter.eventually_imp]
    by_cases h₁ : ∀ᶠ t in U, Even (σ F t) <;> by_cases h₂ : ∀ᶠ t in U, Even (σ H t) <;>
      simp [h, h₁, h₂]
  · exact (key (fun _ => k) 0 fun i => hasJump_const k).trans (by simp)
  · refine (key F 0 fun i => ?_).trans (by simp)
    have : Nonempty S := ⟨a i 1⟩
    have he := hF.eventually_eq hb hc (p := a i (Circle.exp (s i))) (hs i)
    have ht := tendsto_sidePoint (a i) (s i)
    have hn := ht.comp (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero)
    filter_upwards [(ht.mono_left nhdsWithin_le_nhds).eventually he,
      (hn.mono_left nhdsWithin_le_nhds).eventually he] with t h₁ h₂
    exact sub_eq_zero.2 (h₁.trans h₂.symm)
  · rcases hF with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact key F v fun i => hv i _ fun h => hs i (Or.inl h)
    · exact key F v fun i => hv i _ fun h => hs i (Or.inr h)

/-- **Every system has a twist** by the rule. -/
theorem exists_isTwist_lowerRule (D : BasedDiagram) (n : Fin D.d → ℤ) (S : Set D.Generator)
    (o : TamedSystems D) : ∃ o₁, IsTwist (lowerRule D n) S o o₁ := by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  obtain ⟨G, ⟨hmul, hconst, -⟩, hs⟩ :=
    haveTripleSigns_lowerRule ha hb hb D.crosses D.crosses (fun _ : Unit => n) ()
  have hcongr : ∀ F F' : D.Surface → ℤ,
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), F' q = F q) →
      G (fun q => F' q) = G fun q => F q := fun F F' h =>
    congrArg G (funext fun q => h q q.2.1)
  choose f hf using fun (x y : D.Generator) (φ : DiskClass D x y) => exists_isDomain φ
  obtain ⟨o₁, h₁⟩ := FarFloer.Signs.exists_orientation_of_character ha hb D.crosses o
    (κ := fun x y φ => G fun q => f x y φ q)
    (fun x y z φ φ' => by
      refine (hcongr (f x y φ + f y z φ') _ ?_).trans (hmul _ _)
      exact (hf x z _).eqOn (isDomain_juxtapose x.2 y.2 z.2 (hf x y φ) (hf y z φ')))
    fun x y φ φ' F F' k hF hF' hk => by
      refine (hcongr (f x y φ + fun _ => k) _ fun q hq => ?_).trans
        ((hmul _ _).trans (by rw [hconst, mul_one]))
      rw [(hf x y φ').eqOn hF' hq, hk q hq, Pi.add_apply, (hf x y φ).eqOn hF hq]
  refine ⟨o₁, fun x _ φ F ε hF _ hε => ?_⟩
  rw [← hs F ε (Or.inl hε), ← hcongr F (f x x φ) ((hf x x φ).eqOn hF)]
  exact h₁ φ

end FurtherNotions.SuturedTransfer

end
