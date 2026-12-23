/-
Weighted counts of discs over marked surfaces are locally constant.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.LowFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopContinuation

/-!
# Weighted discs along curves of marked surfaces

The discs of index one of the paths over marked surfaces are weighted by their multiplicities at
finitely many points.  Modulo two the weighted discs of one level are those with odd multiplicity,
so their number is locally constant along curves of marked surfaces with continuous paths.

## Main definitions

* `FurtherProofs.FloerNaturality.markedLoops`: the weighted counts over a marked surface.

## Main results

* `FurtherProofs.FloerNaturality.eventually_markedLoops_eq`: they are locally constant.
-/

open Set Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FurtherTheory.RibbonMaps (pointDiscs loopDiscs valueModTwo)
open scoped Manifold ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **The weight of a point modulo two**: the discs of one level with odd multiplicity there. -/
theorem pointDiscs_eq_classCount {S Z : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y : Degeneration.Gen α β} (f : Z → S) (z p : Z) {n : ℤ}
    (hfin : Finite (DiscLevels.LevelDisc α β (f z) J x y n)) :
    pointDiscs α β (f z) (f p) J x y n = classCount f (range ∘ α) (range ∘ β) J x.1 y.1
      fun _ M => M z n ∧ valueModTwo (M p) = 1 := by
  classical
  set v : DiscLevels.LevelDisc α β (f z) J x y n → ZMod 2 := fun t =>
    valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) (f p) t.1.1.1)
  let e : (Σ φ : {φ : Degeneration.Cls α β x y // IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧
        IsClassMultiplicity (range ∘ α) (range ∘ β) (f z) φ n ∧
          valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) (f p) φ) = 1},
      ↥(Degeneration.Orbits α β J φ.1)) ≃ {t // v t = 1} :=
    { toFun := fun t => ⟨⟨⟨⟨t.1.1, t.1.2.1⟩, t.2⟩, t.1.2.2.1⟩, t.1.2.2.2⟩
      invFun := fun t => ⟨⟨t.1.1.1.1, t.1.1.1.2, t.1.2, t.2⟩, t.1.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := Fintype.ofFinite (DiscLevels.LevelDisc α β (f z) J x y n)
  refine Eq.trans (b := (Nat.card {t // v t = 1} : ZMod 2)) ?_
    ((congrArg Nat.cast (Nat.card_congr e).symm).trans
      (HatDifferential.diskCount_eq_natCard (Finite.of_equiv _ e.symm)).symm)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  exact (finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun t _ =>
    (by decide : ∀ a : ZMod 2, a = if a = 1 then 1 else 0) (v t))

variable {D : PointedDiagram} {ι : Type*} [Fintype ι]

/-- The discs over the marked surface `X` between the generators in `S`, weighted by the sum of
their multiplicities at the points `q`. -/
abbrev markedLoops (m : Fin D.k) (S : Set D.Generator) (q : ι → D.Surface)
    (X : MarkedSurface D.Surface) (P : (markedDiagram D X).target.Path D.d) (x y : S) :
    ℤ → ZMod 2 :=
  loopDiscs (markedDiagram D X).lower (markedDiagram D X).upper ((markedDiagram D X).w m)
    (X.map ∘ q) P (markedGenerator D X x) (markedGenerator D X y)

variable {A : AnalyticData D} {S : Set D.Generator} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin D.k}
  {q : ι → D.Surface}

/-- **The weighted counts are locally constant.** -/
theorem eventually_markedLoops_eq (hk : D.k = 1) (hS : IsClassClosed D S)
    (hord : HasDomainOrder D S) {c : ℝ → MarkedSurface D.Surface} {r : ∀ t, LowPath A 3 S (c t)}
    (hr : IsContinuousCurve A.nearDiagonal c fun t => (r t).1) :
    ∀ᶠ t in 𝓝 0, markedLoops m S q (c t) (r t).1 = markedLoops m S q (c 0) (r 0).1 := by
  have key : ∀ (t : ℝ) (x y : S) (n : ℤ), markedLoops m S q (c t) (r t).1 x y n =
      ∑ i, classCount (c t).map (range ∘ (markedDiagram D (c t)).lower)
        (range ∘ (markedDiagram D (c t)).upper) (r t).1 (markedGenerator D (c t) x).1
        (markedGenerator D (c t) y).1 fun _ M => M (D.w m) n ∧ valueModTwo (M (q i)) = 1 := by
    intro t x y n
    obtain ⟨l, w, hw⟩ := (markedData (c t) A).exists_range_eq_marked
    exact Finset.sum_congr rfl fun i _ => pointDiscs_eq_classCount (c t).map (D.w m) (q i)
      ((r t).2.2.finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top (r t).2.1 hk
        (fun x hx y h => (isClassClosed_markedGenerator hS x y h).1 hx) hw
        (hasDomainOrder_marked (c t) hord).hasStrongDomainAntichain.hasDomainAntichain m
        (mem_image_of_mem _ x.2) (mem_image_of_mem _ y.2) n)
  filter_upwards [hr.eventually (fun t => (r t).2.1) hk (by norm_num) ENNReal.ofNat_ne_top
    (fun x hx y h => (hS x y h).1 hx) hord (r 0).2.2] with t ht
  exact funext₂ fun x y => funext fun n => (key t x y n).trans ((Finset.sum_congr rfl fun i _ =>
    ht.2 x x.2 y y.2 _).trans (key 0 x y n).symm)

end FurtherProofs.FloerNaturality

end
