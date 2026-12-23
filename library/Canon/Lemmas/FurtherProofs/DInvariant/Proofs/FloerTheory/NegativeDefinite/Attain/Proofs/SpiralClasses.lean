import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.MiddleLift
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SideMultiplicity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralClimb
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.TurnMap

/-!
# One value over one class

At a pushed twisted frame with many negative turns `N` let a map to the circle have the lifts of
`exists_spiralLifts`.  The values of the levels over the generators of one joined class are
congruent modulo the turns along the meridian, so each has one level with a given value near a
quarter of the turns, joined to the others.  A middle generator joined to one of them has this
value, so its last vertex is on the climb and it is the level of a generator of the class.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_levelTurns`: the edges and the
  values of the levels.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_joinedLevel`: one level over each
  generator of a class.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_climbLevel`: the level of a point on
  the climb.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_joinedPreimage`: they are levels of
  the class.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_spiralMatch`: a class is matched
  with one by spirals.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Orientation FloerAnalysis.Surgery FloerAnalysis.Winding FarFloer.Signs

open FloerAnalysis.Isotopy (IsBand cutTriangle)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The value of a level near a quarter of the turns is near its turns. -/
theorem abs_levelValue_add_le {t a : ℕ} {μ N j : ℤ} {C R Rx : ℝ}
    (hR : R = (2 * t + 4) * C + 2 * π * |(μ : ℝ)| * (C + a + 3))
    (hRx : |Rx| ≤ (2 * t + 4) * C + 2 * π * |(μ : ℝ)| * C)
    (hj : |(j : ℝ) - N / 4| ≤ 1) : |Rx - 2 * π * μ * j + 2 * π * μ * (N / 4)| ≤ R := by
  obtain ⟨a1, a2⟩ := abs_le.1 hRx
  have hpos : 0 ≤ 2 * π * |(μ : ℝ)| := by positivity
  have h1 : |2 * π * μ * ((j : ℝ) - N / 4)| ≤ 2 * π * |(μ : ℝ)| := by
    rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_of_le_one_right hpos hj
  obtain ⟨c1, c2⟩ := abs_le.1 h1
  have h2 : 0 ≤ 2 * π * |(μ : ℝ)| * a := by positivity
  rw [hR, abs_le]
  constructor <;> linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F G : TriangleFrame S t} {a m : ℕ} {w₀ : ℝ}
  (hP : IsPush G a w₀) (ha : 0 < a) (hm : m ≤ a)
  {ι : Type*} [Finite ι] {cir : ι → Fin (t + 1)} {gam : ι → ℝ → ℝ} {W L c : ℝ} {N : ℤ}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet ((hP.frame ha hm).families hε hε' i))ᶜ}
  {Mu : S → S}
  -- the frames
  (h : (hP.frame ha hm).IsSmall Q K circ lo hi ch q hε hε')
  (hε3 : 3 * ε < 1) (hεr : 2 * ε ≤ (hP.frame ha hm).radius) (hε2 : ε < 1 / 2)
  (hK : Disjoint ((hP.frame ha hm).thinSet (3 * ε) (2 * ε)) K)
  (hadm : ((hP.frame ha hm).quadruple h hS hc).IsAdmissible) (hWF : W ≤ F.radius)
  (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
  (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
    ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
  (hlow : G.lower = F.lower)
  (htor : G.torus = fun x =>
    F.torus (x.2 + c + N * Real.periodicStep 0 (2 * W) id x.1, -x.1))
  (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
    ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
      (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
  (hW : 0 < W) (hc2 : |c| ≤ 1 / 2)
  (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
    BijOn Mu (range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).meridianSystem i.castSucc))
      (range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).middleSystem hε hε' i.castSucc)) ∧
      ∀ x ∈ range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).meridianSystem i.castSucc),
        (hP.frame ha hm).HasLocalTriangle (hP.frame ha hm).meridianSystem
          ((hP.frame ha hm).middleSystem hε hε') ε k i.castSucc x
          ((hP.frame ha hm).band i (0, 0)) (Mu x))
  -- the logarithms
  {f : C(S, Circle)} {μ : ℤ} (hμ : μ ≠ 0) {W₁ C : ℝ} {U : ℝ × ℝ → ℝ} (hWW : W ≤ W₁)
  (hW₁ : W₁ < F.radius) (hUc : ContinuousOn U {x | |x.2| ≤ W₁})
  (hUe : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → Circle.exp (U x) = f (F.torus x))
  (hUp : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → U (x.1 + 1, x.2) = U x + 2 * π * μ)
  (hUb : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → |U x - 2 * π * μ * x.1| ≤ C)
  {La H : Fin (t + 1) → C(ℝ, ℝ)}
  (hLa : ∀ k s, Circle.exp (La k s) = f (F.lower k (Circle.exp s)) ∧
    La k (s + 2 * π) = La k s ∧ |La k s| ≤ C)
  {f' : C(S, Circle)} (hac : IsCurveFamily (hP.frame ha hm).lower)
  (hbc : IsCurveFamily (hP.frame ha hm).meridianSystem)
  (hcc : IsCurveFamily ((hP.frame ha hm).middleSystem hε hε'))
  (hLe : ∀ k s, Circle.exp (La k s) = f' ((hP.frame ha hm).lower k (Circle.exp s)))
  (hLd : ∀ k, Circle.degree (f'.comp ⟨(hP.frame ha hm).lower k, hac.continuous k⟩) = 0)
  (hHe : ∀ k s, Circle.exp (H k s) =
    f' ((hP.frame ha hm).middleSystem hε hε' k (Circle.exp s)))
  (hHk : ∀ k, k ≠ Fin.last t →
    Circle.degree (f'.comp ⟨(hP.frame ha hm).middleSystem hε hε' k, hcc.continuous k⟩) = 0 ∧
    Circle.degree (f'.comp ⟨(hP.frame ha hm).meridianSystem k, hbc.continuous k⟩) = 0 ∧
    ∀ s, |H k s| ≤ C)
  (hbl : Circle.degree
    (f'.comp ⟨(hP.frame ha hm).meridianSystem (Fin.last t), hbc.continuous _⟩) = μ)
  (hQd : |(Circle.degree (f'.comp ⟨(hP.frame ha hm).middleSystem hε hε' (Fin.last t),
      hcc.continuous _⟩) : ℝ) - μ * N| * π ≤ C + 2 * π * |(μ : ℝ)| * (a + 2))
  (hHU : ∀ u ∈ Ioc (-W) 0, H (Fin.last t) (2 * π * u) =
    U (middleHeight hε hε' u + c + N * Real.periodicStep 0 (2 * W) id u, -u))
  (hHb : ∀ u : ℝ, |u| ≤ 1 / 2 →
    |H (Fin.last t) (2 * π * u) - 2 * π * μ * N * Real.periodicStep 0 (2 * W) id u| ≤
      C + 2 * π * |(μ : ℝ)| * (a + 2))
  -- the depth and the numbers
  {w b : ℝ} (hw : 0 < w) (hwb : w < b) (hbW : b < W)
  (hgam : ∀ p, ∀ y ∈ Icc 0 w, |gam p y| ≤ C)
  (hfall : ∀ p, AntitoneOn
    (fun u => c + N * Real.periodicStep 0 (2 * W) id u - gam p (-u)) (Icc (-b) b))
  {R : ℝ} (hR : R = (2 * t + 4) * C + 2 * π * |(μ : ℝ)| * (C + a + 3))
  (hN : (N : ℝ) < -(8 * R + 8))
  (hlev : ∀ j : ℤ, |(j : ℝ) - N / 4| ≤ 2 * R + C + 5 →
    (∀ p, (j : ℝ) ∈ Ioo (3 / 10 * ε + (c + N * Real.periodicStep 0 (2 * W) id 0 - gam p 0))
      (3 / 10 * ε + (c + N * Real.periodicStep 0 (2 * W) id (-w) - gam p w))) ∧
    (j : ℝ) ∈ Ioo (3 / 10 * ε + N * Real.periodicStep 0 (2 * W) id 0)
      (3 / 10 * ε + N * Real.periodicStep 0 (2 * W) id (-w)))

omit [CompactSpace S] [Finite ι] in
include h hε2 hWF hstrand hlines hlow htor hann hMu hw hwb hbW hgam hc2 in
/-- **The level of a point on the climb.**  A middle generator with its last vertex on the climb
near a quarter of the turns is the end of a level near it. -/
theorem exists_climbLevel {V : Fin (t + 1) → S} {ς : Equiv.Perm (Fin (t + 1))}
    (hVm : ∀ k, V k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).middleSystem hε hε' (ς k)))
    {u : ℝ} (hu : u ∈ Ioo (-w) 0)
    (hVl : V (ς.symm (Fin.last t)) = G.torus (u, middleHeight hε hε' u))
    (hnear : |(N : ℝ) * Real.periodicStep 0 (2 * W) id u - N / 4| ≤ R) :
    ∃ (P : Fin (t + 1) → S) (p : ι) (θ : ℝ) (j : ℤ),
      (∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).meridianSystem (ς k))) ∧
      cir p = ς.symm (Fin.last t) ∧ P (cir p) = F.torus (gam p 0, 0) ∧
      θ ∈ Icc (0 : ℝ) 1 ∧ w * θ = -u ∧
      middleHeight hε hε' (-(w * θ)) +
        (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ)) - gam p (w * θ)) = j ∧
      |(j : ℝ) - N / 4| ≤ 2 * R + C + 5 ∧
      update (Mu ∘ P) (ς.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ)) = V := by
  have hw' : w < W ∧ w < 1 / 2 := ⟨hwb.trans hbW, by linarith [F.radius_lt]⟩
  obtain ⟨P, p, θ, j, hPm, hcir, hPp, hθ, hwθ, hj, hEnd⟩ :=
    exists_levelEnd_eq hP ha hm (σ := fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u) h
      hstrand hlines hlow htor hann (fun k i => (hMu k i).1) hw hw' hVm ⟨hu.1.le, hu.2.le⟩ hVl
  refine ⟨P, p, θ, j, hPm, hcir, hPp, hθ, hwθ, hj, ?_, hEnd⟩
  have hanti := (strictAnti_middleHeight hε hε').antitone
  have h1 := hanti hu.2.le
  rw [show middleHeight hε hε' 0 = 3 / 10 * ε from middleHeight_zero hε hε'] at h1
  have h2 := hanti (show (-(1 / 2) : ℝ) ≤ u by linarith [hu.1, hw'.2])
  have h3 := (middleHeight_mem_Icc hε hε' (u := 1 / 2) ⟨by linarith, by linarith⟩).2
  have h4 : middleHeight hε hε' (-(1 / 2) + 1) = middleHeight hε hε' (-(1 / 2)) - 1 := by
    rw [← Int.cast_one]
    exact diagonalHeight_add_intCast _ _ hε hε' _ _ 1
  norm_num at h4
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hnear
  obtain ⟨b1, b2⟩ := abs_le.1 (hgam p (w * θ) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  obtain ⟨c1, c2⟩ := abs_le.1 hnear
  obtain ⟨d1, d2⟩ := abs_le.1 hc2
  rw [hwθ, neg_neg] at hj
  rw [hwθ] at b1 b2
  rw [abs_le]
  constructor <;> linarith

include hS h hc hε3 hεr hε2 hK hadm hWF hstrand hlines hlow htor hann hW hMu hWW hW₁ hUc hUe hUp hUb
  hLa hbc hcc hHe hHk hHU hw hwb hbW hgam hfall hlev

/-- **The edges and values of the levels** of a generator. -/
theorem exists_levelTurns {P : Fin (t + 1) → S} {τ : Equiv.Perm (Fin (t + 1))} {p : ι}
    {x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1}
    (hx : x.1 = SymmetricProductSpace.mk P)
    (hPm : ∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ k)))
    (hcir : cir p = τ.symm (Fin.last t)) (hPp : P (cir p) = F.torus (gam p 0, 0)) :
    ∃ Rx : ℝ, |Rx| ≤ (2 * t + 4) * C + 2 * π * |(μ : ℝ)| * C ∧
      ∀ j : ℤ, |(j : ℝ) - N / 4| ≤ 2 * R + C + 5 → ∃ θ ∈ Icc (0 : ℝ) 1,
        middleHeight hε hε' (-(w * θ)) +
          (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ)) - gam p (w * θ)) = j ∧
        ∃ (sv r : Fin (t + 1) → ℝ)
          (pa : Path (SymmetricProductSpace.mk P) (SymmetricProductSpace.mk
            (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ)))))
          (pb : Path (SymmetricProductSpace.mk P) ((hP.frame ha hm).topFirst ε))
          (pc : Path ((hP.frame ha hm).topFirst ε) (SymmetricProductSpace.mk
            (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))))),
          SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv k))) =
            SymmetricProductSpace.mk
              (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) ∧
          SymmetricProductSpace.mk
              (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) =
            SymmetricProductSpace.mk
              (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) ∧
          r (Fin.last t) = 2 * π * -(w * θ) ∧
          ∑ k, (La k (sv k) - H k (r k)) = Rx - 2 * π * μ * j ∧
          (∀ s : unitInterval, pa s ∈ torus (range ∘ (hP.frame ha hm).lower)) ∧
          (∀ s : unitInterval, pb s ∈ torus (range ∘ (hP.frame ha hm).meridianSystem)) ∧
          (∀ s : unitInterval,
            pc s ∈ torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) ∧
          (∀ g : C(S, Circle), Circle.displacement (ClassExistence.productMap g) pa =
            Circle.displacement (ClassExistence.productMap g) pb +
              Circle.displacement (ClassExistence.productMap g) pc) ∧
          Circle.displacement (ClassExistence.productMap f') pc =
            (∑ k, (H k (r k) - H k 0)) / (2 * π) := by
  have hwW : w < W := hwb.trans hbW
  have hw2 : w < 1 / 2 := by linarith [F.radius_lt]
  have hσ : ContDiff ℝ ∞ fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u :=
    contDiff_const.mul (contDiff_periodicStep_id hW (by linarith [F.radius_lt]))
  obtain ⟨Rx, hRx, hval⟩ := exists_levelValue hP ha hm
    (σ := fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u) hlow htor hann hstrand hw hwW
    hw2 p f hWW hW₁ hUc hUe hUp hUb (hgam p 0 ⟨le_rfl, hw.le⟩) hLa
    (fun k hk => (hHk k hk).2.2) hHU hPm (fun k i => (hMu k i).1.mapsTo) hcir
  refine ⟨Rx, hRx, fun j hj => ?_⟩
  obtain ⟨η, hp⟩ := hstrand p
  have hγ : ContinuousOn (gam p) (Icc 0 w) := fun y hy => (hp.differentiableAt y
    ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨θ, ⟨hθ, heq⟩, -⟩ := existsUnique_levelHeight hε hε' hw hwb.le hσ.continuous hγ
    (hfall p) ((hlev j hj).1 p)
  obtain ⟨-, -, -, -, -, -, -, -, pa, pb, pc, hpa, hpb, hpc, hsum, hpcd⟩ :=
    exists_levelClass hP ha hm h hε3 hεr hε2 hK hadm hWF hstrand hlines hlow hσ htor hann hw
      hwb hbW p (hfall p) hMu hx hPm hcir hPp hθ j ((hlev j hj).1 p) heq
      (Good := fun _ _ _ => True) (by intros; trivial)
  obtain ⟨sv, r, hsv, hr, hrl, hv⟩ := hval θ hθ j heq
  refine ⟨θ, hθ, heq, sv, r, pa, pb, pc, hsv, hr, hrl, hv, hpa, hpb, hpc, hsum,
    hpcd f' H hcc hHe (fun k hk => (hHk k hk).1) r hr ?_⟩
  rw [hrl, abs_lt]
  constructor <;> nlinarith [mul_le_of_le_one_right hw.le hθ.2, mul_nonneg hw.le hθ.1,
    Real.pi_pos]

include hμ hac hbc hLe hLd hbl hR hN

omit hN in
/-- **One level over each generator of a class.**  Over a generator joined to `x₀` one level has
the value of the level `j₀` over `x₀`, and their ends are joined. -/
theorem exists_joinedLevel {P₀ P : Fin (t + 1) → S} {τ₀ τ : Equiv.Perm (Fin (t + 1))} {p₀ p : ι}
    {x₀ x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1}
    (hx₀ : x₀.1 = SymmetricProductSpace.mk P₀) (hx : x.1 = SymmetricProductSpace.mk P)
    (hP₀ : ∀ k, P₀ k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ₀ k)))
    (hc₀ : cir p₀ = τ₀.symm (Fin.last t)) (hp₀ : P₀ (cir p₀) = F.torus (gam p₀ 0, 0))
    (hPm : ∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ k)))
    (hcir : cir p = τ.symm (Fin.last t)) (hPp : P (cir p) = F.torus (gam p 0, 0))
    (φ : WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
      (torus (range ∘ (hP.frame ha hm).meridianSystem))
      (SymmetricProductSpace.mk P₀) (SymmetricProductSpace.mk P))
    {j₀ : ℤ} (hj₀ : |(j₀ : ℝ) - N / 4| ≤ 1) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (0 : ℝ) 1)
    (heq₀ : middleHeight hε hε' (-(w * θ₀)) +
      (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ₀)) - gam p₀ (w * θ₀)) = j₀) :
    ∃ j : ℤ, |(j : ℝ) - N / 4| ≤ 2 * R + C + 5 ∧ ∃ θ ∈ Icc (0 : ℝ) 1,
      middleHeight hε hε' (-(w * θ)) +
        (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ)) - gam p (w * θ)) = j ∧
      (∀ sv r sv₀ r₀ : Fin (t + 1) → ℝ,
        SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv k))) =
          SymmetricProductSpace.mk
            (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) →
        SymmetricProductSpace.mk
            (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) =
          SymmetricProductSpace.mk
            (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) →
        r (Fin.last t) = 2 * π * -(w * θ) →
        SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv₀ k))) =
          SymmetricProductSpace.mk
            (update (Mu ∘ P₀) (τ₀.symm (Fin.last t)) (F.torus (gam p₀ (w * θ₀), w * θ₀))) →
        SymmetricProductSpace.mk
            (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r₀ k))) =
          SymmetricProductSpace.mk
            (update (Mu ∘ P₀) (τ₀.symm (Fin.last t)) (F.torus (gam p₀ (w * θ₀), w * θ₀))) →
        r₀ (Fin.last t) = 2 * π * -(w * θ₀) →
        ∑ k, (La k (sv k) - H k (r k)) = ∑ k, (La k (sv₀ k) - H k (r₀ k))) ∧
      Nonempty (WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).middleSystem hε hε'))
        (SymmetricProductSpace.mk
          (update (Mu ∘ P₀) (τ₀.symm (Fin.last t)) (F.torus (gam p₀ (w * θ₀), w * θ₀))))
        (SymmetricProductSpace.mk
          (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))))) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hLa 0 0).2.2
  have hpos : 0 ≤ 2 * π * |(μ : ℝ)| := by positivity
  have hRpos : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨R₀, hR₀, hlev₀⟩ := exists_levelTurns hP ha hm h hε3 hεr hε2 hK hadm hWF hstrand hlines
    hlow htor hann hW hMu hWW hW₁ hUc hUe hUp hUb hLa hbc hcc hHe hHk hHU hw hwb hbW hgam hfall hlev
    hx₀ hP₀ hc₀ hp₀
  obtain ⟨Rx, hRx, hlevx⟩ := exists_levelTurns hP ha hm h hε3 hεr hε2 hK hadm hWF hstrand hlines
    hlow htor hann hW hMu hWW hW₁ hUc hUe hUp hUb hLa hbc hcc hHe hHk hHU hw hwb hbW hgam hfall hlev
    hx hPm hcir hPp
  obtain ⟨θ₀', hθ₀', heq₀', sv₀, r₀, A₀, B₀, C₀, hsv₀, hr₀, hrl₀, hv₀, hA₀, hB₀, hC₀, hsum₀,
    hCd₀⟩ := hlev₀ j₀ (by linarith)
  obtain ⟨η, hp⟩ := hstrand p₀
  have hγ : ContinuousOn (gam p₀) (Icc 0 w) := fun y hy => (hp.differentiableAt y
    ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
  obtain rfl : θ₀' = θ₀ := (existsUnique_levelHeight hε hε' hw hwb.le
    (continuous_const.mul (contDiff_periodicStep_id hW (by linarith [F.radius_lt])).continuous)
    hγ (hfall p₀) ((hlev j₀ (by linarith)).1 p₀)).unique ⟨hθ₀', heq₀'⟩ ⟨hθ₀, heq₀⟩
  obtain ⟨θ', -, -, sv', r', A', B', C', hsv', hr', -, hv', hA', hB', -, hsum', hCd'⟩ :=
    hlevx j₀ (by linarith)
  obtain ⟨sx, hsx⟩ : ∃ s : Fin (t + 1) → ℝ,
      SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (s k))) =
        SymmetricProductSpace.mk P₀ := by
    choose s hs using fun k => show ∃ r : ℝ,
        (hP.frame ha hm).lower k (Circle.exp r) = P₀ k from by
      obtain ⟨z, hz⟩ := (hP₀ k).1
      obtain ⟨r, rfl⟩ := Circle.exp_surjective z
      exact ⟨r, hz⟩
    exact ⟨s, congrArg SymmetricProductSpace.mk (funext hs)⟩
  obtain ⟨n, hn⟩ := exists_turnValue_congr hac hbc f' hLe (Fin.last t) hLd
    (fun k hk => (hHk k hk).2.1) φ A₀ B₀ C₀ hA₀ hB₀ A' B' C' hA' hB' (hsum₀ f') (hsum' f')
    hsx hsv₀ hsv' hCd₀ hCd'
  rw [hv₀, hv', hbl] at hn
  have hnb : |(n : ℝ)| ≤ R := by
    have h1 : |(n : ℝ) * μ * (2 * π)| ≤ 2 * R := by
      rw [show (n : ℝ) * μ * (2 * π) = Rx - R₀ by linarith]
      refine (abs_sub _ _).trans ?_
      rw [hR]
      nlinarith [mul_nonneg hpos (Nat.cast_nonneg a (α := ℝ))]
    rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos] at h1
    have hμ1 : (1 : ℝ) ≤ |(μ : ℝ)| := by exact_mod_cast Int.one_le_abs hμ
    nlinarith [mul_le_mul_of_nonneg_left hμ1 (abs_nonneg (n : ℝ)), Real.two_le_pi,
      abs_nonneg (n : ℝ)]
  have hj : |((j₀ + n : ℤ) : ℝ) - N / 4| ≤ 2 * R + C + 5 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hj₀
    obtain ⟨b1, b2⟩ := abs_le.1 hnb
    push_cast
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨θ, hθ, heq, sv, r, A, B, C', hsv, hr, hrl, hv, hA, hB, hC', hsum, hCd⟩ :=
    hlevx (j₀ + n) hj
  have hval : ∑ k, (La k (sv k) - H k (r k)) = ∑ k, (La k (sv₀ k) - H k (r₀ k)) := by
    rw [hv, hv₀]
    push_cast
    linarith
  refine ⟨j₀ + n, hj, θ, hθ, heq, fun s1 r1 s0 r0 h1 h2 h3 h4 h5 h6 => ?_, ?_⟩
  · rw [turnValue_eq_of_angles hac hcc f' hLe hHe (Fin.last t) hLd (fun k hk => (hHk k hk).1)
      (h1.trans hsv.symm) (h2.trans hr.symm) (h3.trans hrl.symm),
      turnValue_eq_of_angles hac hcc f' hLe hHe (Fin.last t) hLd (fun k hk => (hHk k hk).1)
      (h4.trans hsv₀.symm) (h5.trans hr₀.symm) (h6.trans hrl₀.symm)]
    exact hval
  refine nonempty_whitneyClass_of_turnValue (F := La) (H := H) hS (by omega) hac hbc hcc f' hLe
    (Fin.last t) (fun k hk => ⟨Pi.single k 1, fun u => ?_⟩) hLd (fun k hk => (hHk k hk).2.1)
    (hbl.symm ▸ hμ) φ A₀ B₀ C₀ hA₀ hB₀ hC₀ A B C' hA hB hC' hsum₀ hsum hsx hsv₀ hsv hCd₀ hCd
    hval.symm
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hk
  rw [Finset.sum_eq_single_of_mem i.castSucc (Finset.mem_univ _) fun j _ hne => by simp [hne],
    Pi.single_eq_same, one_mul]
  exact (degree_middleSystem_castSucc (hP.frame ha hm) hε hε' i u (hcc.continuous _)
    (hbc.continuous _)).symm

include hQd hHb hc2

omit hbl in
/-- **Joined middle generators are levels of the class.**  A middle generator joined to the level
`j₀` over `x₀` is one level over a generator joined to `x₀`, with the same value. -/
theorem exists_joinedPreimage {P₀ : Fin (t + 1) → S} {τ₀ : Equiv.Perm (Fin (t + 1))} {p₀ : ι}
    {x₀ : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1}
    (hx₀ : x₀.1 = SymmetricProductSpace.mk P₀)
    (hP₀ : ∀ k, P₀ k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ₀ k)))
    (hc₀ : cir p₀ = τ₀.symm (Fin.last t)) (hp₀ : P₀ (cir p₀) = F.torus (gam p₀ 0, 0))
    {j₀ : ℤ} (hj₀ : |(j₀ : ℝ) - N / 4| ≤ 1) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (0 : ℝ) 1)
    (heq₀ : middleHeight hε hε' (-(w * θ₀)) +
      (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ₀)) - gam p₀ (w * θ₀)) = j₀)
    {v : SymmetricProductSpace S (t + 1)}
    (hv : v ∈ torus (range ∘ (hP.frame ha hm).lower) ∩
      torus (range ∘ (hP.frame ha hm).middleSystem hε hε'))
    (χ : WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
      (torus (range ∘ (hP.frame ha hm).middleSystem hε hε'))
      (SymmetricProductSpace.mk
        (update (Mu ∘ P₀) (τ₀.symm (Fin.last t)) (F.torus (gam p₀ (w * θ₀), w * θ₀)))) v) :
    ∃ (P : Fin (t + 1) → S) (τ : Equiv.Perm (Fin (t + 1))) (p : ι) (j : ℤ) (θ : ℝ),
      (∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).meridianSystem (τ k))) ∧
      cir p = τ.symm (Fin.last t) ∧ P (cir p) = F.torus (gam p 0, 0) ∧
      SymmetricProductSpace.mk P ∈ torus (range ∘ (hP.frame ha hm).lower) ∩
        torus (range ∘ (hP.frame ha hm).meridianSystem) ∧
      Nonempty (WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).meridianSystem))
        (SymmetricProductSpace.mk P₀) (SymmetricProductSpace.mk P)) ∧
      |(j : ℝ) - N / 4| ≤ 2 * R + C + 5 ∧ θ ∈ Icc (0 : ℝ) 1 ∧
      middleHeight hε hε' (-(w * θ)) +
        (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ)) - gam p (w * θ)) = j ∧
      v = SymmetricProductSpace.mk
        (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) ∧
      ∀ sv r sv₀ r₀ : Fin (t + 1) → ℝ,
        SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv k))) = v →
        SymmetricProductSpace.mk
            (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) = v →
        r (Fin.last t) = 2 * π * -(w * θ) →
        SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv₀ k))) =
          SymmetricProductSpace.mk
            (update (Mu ∘ P₀) (τ₀.symm (Fin.last t)) (F.torus (gam p₀ (w * θ₀), w * θ₀))) →
        SymmetricProductSpace.mk
            (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r₀ k))) =
          SymmetricProductSpace.mk
            (update (Mu ∘ P₀) (τ₀.symm (Fin.last t)) (F.torus (gam p₀ (w * θ₀), w * θ₀))) →
        r₀ (Fin.last t) = 2 * π * -(w * θ₀) →
        ∑ k, (La k (sv k) - H k (r k)) = ∑ k, (La k (sv₀ k) - H k (r₀ k)) := by
  have hW2 : W < 1 / 2 := by linarith [F.radius_lt]
  have hw' : w < W ∧ w < 1 / 2 := ⟨hwb.trans hbW, by linarith⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hLa 0 0).2.2
  have hRpos : 0 ≤ R := by rw [hR]; positivity
  have hQ : |(Circle.degree (f'.comp ⟨(hP.frame ha hm).middleSystem hε hε' (Fin.last t),
      hcc.continuous _⟩) : ℝ) - μ * N| * π ≤ R := by
    refine hQd.trans ?_
    have hpos : 0 ≤ 2 * π * |(μ : ℝ)| := by positivity
    rw [hR]
    nlinarith [mul_nonneg hpos hC, mul_nonneg (Nat.cast_nonneg t (α := ℝ)) hC]
  have hσ : Continuous fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u :=
    continuous_const.mul (contDiff_periodicStep_id hW hW2).continuous
  have hγ : ∀ p, ContinuousOn (gam p) (Icc 0 w) := fun p y hy => by
    obtain ⟨η, hp⟩ := hstrand p
    exact (hp.differentiableAt y
      ⟨by linarith [hy.1], by linarith [hy.2, hw'.1]⟩).continuousAt.continuousWithinAt
  obtain ⟨R₀, hR₀, hlev₀⟩ := exists_levelTurns hP ha hm h hε3 hεr hε2 hK hadm hWF hstrand hlines
    hlow htor hann hW hMu hWW hW₁ hUc hUe hUp hUb hLa hbc hcc hHe hHk hHU hw hwb hbW hgam hfall
    hlev hx₀ hP₀ hc₀ hp₀
  obtain ⟨θ₀', hθ₀', heq₀', sv₀, r₀, A₀, B₀, C₀, hsv₀, hr₀, hrl₀, hv₀, hA₀, hB₀, hC₀, hsum₀,
    hCd₀⟩ := hlev₀ j₀ (by linarith)
  obtain rfl : θ₀' = θ₀ := (existsUnique_levelHeight hε hε' hw hwb.le hσ (hγ p₀) (hfall p₀)
    ((hlev j₀ (by linarith)).1 p₀)).unique ⟨hθ₀', heq₀'⟩ ⟨hθ₀, heq₀⟩
  obtain ⟨V, ς, u, sv, r, hvV, hVm, hu, hVl, hnear, hsv, hr, hrl, hval⟩ :=
    exists_joinedClimb (F := hP.frame ha hm) hW hW2 hw hw'.2.le hμ hac hcc hLe hLd
      (fun k s => (hLa k s).2.2) hHe (fun k hk => ⟨(hHk k hk).1, (hHk k hk).2.2⟩) hQd hHb hR hN
      (fun j hj => (hlev j hj).2) hsv₀ hr₀
      (hv₀ ▸ abs_levelValue_add_le hR hR₀ hj₀) hv χ
  obtain ⟨P, p, θ, j, hPm, hcir, hPp, hθ, hwθ, hj, hjn, hEnd⟩ :=
    exists_climbLevel hP ha hm h hε2 hWF hstrand hlines hlow htor hann hc2 hMu hw hwb hbW hgam
      hVm hu hVl hnear
  subst hvV hEnd
  have hPmem : SymmetricProductSpace.mk P ∈
      torus (range ∘ (hP.frame ha hm).lower) ∩
        torus (range ∘ (hP.frame ha hm).meridianSystem) :=
    ⟨⟨P, fun k => (hPm k).1, rfl⟩, P ∘ ς.symm, fun k => by
      have := (hPm (ς.symm k)).2
      rw [ς.apply_symm_apply] at this
      exact this,
      ((SymmetricProductSpace.mk_eq_mk_iff P (P ∘ ς.symm)).2 ⟨ς.symm, rfl⟩).symm⟩
  obtain ⟨Rx, -, hlevx⟩ := exists_levelTurns hP ha hm h hε3 hεr hε2 hK hadm hWF hstrand hlines
    hlow htor hann hW hMu hWW hW₁ hUc hUe hUp hUb hLa hbc hcc hHe hHk hHU hw hwb hbW hgam hfall
    hlev (x := (⟨SymmetricProductSpace.mk P, hPmem⟩ :
      ((hP.frame ha hm).quadruple h hS hc).Generator 0 1)) rfl hPm hcir hPp
  obtain ⟨θ', hθ', heq', sv', r', A, B, C', hsv', hr', hrl', -, hA, hB, hC', hsum, hCd⟩ :=
    hlevx j hjn
  obtain rfl : θ' = θ := (existsUnique_levelHeight hε hε' hw hwb.le hσ (hγ p) (hfall p)
    ((hlev j hjn).1 p)).unique ⟨hθ', heq'⟩ ⟨hθ, hj⟩
  have hval' : ∑ k, (La k (sv' k) - H k (r' k)) = ∑ k, (La k (sv₀ k) - H k (r₀ k)) := by
    rw [← hval]
    exact turnValue_eq_of_angles hac hcc f' hLe hHe (Fin.last t) hLd (fun k hk => (hHk k hk).1)
      (hsv'.trans hsv.symm) (hr'.trans hr.symm) (by rw [hrl', hrl, hwθ, neg_neg])
  refine ⟨P, ς, p, j, θ', hPm, hcir, hPp, hPmem, ?_, hjn, hθ, hj, rfl,
    fun s1 r1 s0 r0 h1 h2 h3 h4 h5 h6 => ?_⟩
  · refine nonempty_whitneyClass_first_of_turnValue (F := La) (H := H) hS (by omega) hac hbc hcc
      f' hLe (Fin.last t) (fun k hk => ⟨Pi.single k 1, fun u => ?_⟩) hLd
      (fun k hk => (hHk k hk).1) (turns_ne_zero hμ hRpos hN hQ) χ A₀ B₀ C₀ hA₀ hB₀ hC₀ A B C'
      hA hB hC' hsum₀ hsum hsv₀ hsv' hCd₀ hCd hval'.symm
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hk
    rw [Finset.sum_eq_single_of_mem i.castSucc (Finset.mem_univ _) fun j _ hne => by simp [hne],
      Pi.single_eq_same, one_mul]
    exact degree_middleSystem_castSucc (hP.frame ha hm) hε hε' i u (hcc.continuous _)
      (hbc.continuous _)
  · rw [turnValue_eq_of_angles hac hcc f' hLe hHe (Fin.last t) hLd (fun k hk => (hHk k hk).1)
      (h1.trans hsv'.symm) (h2.trans hr'.symm) (h3.trans hrl'.symm),
      turnValue_eq_of_angles hac hcc f' hLe hHe (Fin.last t) hLd (fun k hk => (hHk k hk).1)
      (h4.trans hsv₀.symm) (h5.trans hr₀.symm) (h6.trans hrl₀.symm)]
    exact hval'

omit [Nonempty S] [CompactSpace S] [Finite ι] hS hc h hac hε3 hεr hε2 hK hadm hWF hlines hLe hLd
  hHe hR hμ hbl hQd hHb hc2 hN in
/-- Levels over one generator of one value are one. -/
theorem levelHeight_eq_of_value (hμ : μ ≠ 0) {P : Fin (t + 1) → S}
    {τ : Equiv.Perm (Fin (t + 1))} {p : ι}
    (hPm : ∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ k)))
    (hcir : cir p = τ.symm (Fin.last t)) {θ θ' : ℝ} {j j' : ℤ} {I : ℝ}
    (hj : |(j : ℝ) - N / 4| ≤ 2 * R + C + 5) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (heq : middleHeight hε hε' (-(w * θ)) +
      (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ)) - gam p (w * θ)) = j)
    (hθ' : θ' ∈ Icc (0 : ℝ) 1)
    (heq' : middleHeight hε hε' (-(w * θ')) +
      (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ')) - gam p (w * θ')) = j')
    (hI : ∀ sv r : Fin (t + 1) → ℝ,
      SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv k))) =
        SymmetricProductSpace.mk
          (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) →
      SymmetricProductSpace.mk
          (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) =
        SymmetricProductSpace.mk
          (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) →
      r (Fin.last t) = 2 * π * -(w * θ) → ∑ k, (La k (sv k) - H k (r k)) = I)
    (hI' : ∀ sv r : Fin (t + 1) → ℝ,
      SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv k))) =
        SymmetricProductSpace.mk
          (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ'), w * θ'))) →
      SymmetricProductSpace.mk
          (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) =
        SymmetricProductSpace.mk
          (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ'), w * θ'))) →
      r (Fin.last t) = 2 * π * -(w * θ') → ∑ k, (La k (sv k) - H k (r k)) = I) :
    θ = θ' := by
  have hwW : w < W := hwb.trans hbW
  obtain ⟨Rx, -, hval⟩ := exists_levelValue hP ha hm
    (σ := fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u) hlow htor hann hstrand hw hwW
    (by linarith [F.radius_lt]) p f hWW hW₁ hUc hUe hUp hUb (hgam p 0 ⟨le_rfl, hw.le⟩) hLa
    (fun k hk => (hHk k hk).2.2) hHU hPm (fun k i => (hMu k i).1.mapsTo) hcir
  obtain ⟨sv, r, hsv, hr, hrl, hv⟩ := hval θ hθ j heq
  obtain ⟨sv', r', hsv', hr', hrl', hv'⟩ := hval θ' hθ' j' heq'
  rw [hI sv r hsv hr hrl] at hv
  rw [hI' sv' r' hsv' hr' hrl'] at hv'
  have hjj : (j' : ℝ) = j := mul_left_cancel₀
    (mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.2 hμ)) (by linarith)
  obtain ⟨η, hp⟩ := hstrand p
  have hγ : ContinuousOn (gam p) (Icc 0 w) := fun y hy => (hp.differentiableAt y
    ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
  exact (existsUnique_levelHeight hε hε' hw hwb.le
    (continuous_const.mul (contDiff_periodicStep_id hW (by linarith [F.radius_lt])).continuous)
    hγ (hfall p) ((hlev j hj).1 p)).unique ⟨hθ, heq⟩ ⟨hθ', heq'.trans hjj⟩

omit [CompactSpace S] [Finite ι] hS hc h hεr hε2 hK hadm hWF hlines hW hfall hlev hc2 hHb hbl in
/-- Discs between ends of levels of one value have equal multiplicities on the two sides of the
middle circle within half a turn after the meridian. -/
theorem eventually_sides_levels {P P' : Fin (t + 1) → S} {τ τ' : Equiv.Perm (Fin (t + 1))}
    {p p' : ι} {θ θ' : ℝ} {j j' : ℤ} {I : ℝ}
    (hPm : ∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ k)))
    (hcir : cir p = τ.symm (Fin.last t)) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (heq : middleHeight hε hε' (-(w * θ)) +
      (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ)) - gam p (w * θ)) = j)
    (hI : ∀ sv r : Fin (t + 1) → ℝ,
      SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv k))) =
        SymmetricProductSpace.mk
          (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) →
      SymmetricProductSpace.mk
          (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) =
        SymmetricProductSpace.mk
          (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) →
      r (Fin.last t) = 2 * π * -(w * θ) → ∑ k, (La k (sv k) - H k (r k)) = I)
    (hPm' : ∀ k, P' k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ' k)))
    (hcir' : cir p' = τ'.symm (Fin.last t)) (hθ' : θ' ∈ Icc (0 : ℝ) 1)
    (heq' : middleHeight hε hε' (-(w * θ')) +
      (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ')) - gam p' (w * θ')) = j')
    (hI' : ∀ sv r : Fin (t + 1) → ℝ,
      SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv k))) =
        SymmetricProductSpace.mk
          (update (Mu ∘ P') (τ'.symm (Fin.last t)) (F.torus (gam p' (w * θ'), w * θ'))) →
      SymmetricProductSpace.mk
          (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) =
        SymmetricProductSpace.mk
          (update (Mu ∘ P') (τ'.symm (Fin.last t)) (F.torus (gam p' (w * θ'), w * θ'))) →
      r (Fin.last t) = 2 * π * -(w * θ') → ∑ k, (La k (sv k) - H k (r k)) = I)
    {v v' : SymmetricProductSpace S (t + 1)}
    (hv : v = SymmetricProductSpace.mk
      (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))))
    (hv' : v' = SymmetricProductSpace.mk
      (update (Mu ∘ P') (τ'.symm (Fin.last t)) (F.torus (gam p' (w * θ'), w * θ'))))
    (χ : WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
      (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) v v')
    {s₁ : ℝ} (hs₁ : 0 < s₁ ∧ s₁ < π)
    (hside : (hP.frame ha hm).middleSystem hε hε' (Fin.last t) (Circle.exp s₁) ∉
      circleSet (hP.frame ha hm).lower) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ k,
      IsClassMultiplicity (range ∘ (hP.frame ha hm).lower)
        (range ∘ (hP.frame ha hm).middleSystem hε hε')
        (FloerAnalysis.sidePoint
          ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) s₁ r) χ k ∧
      IsClassMultiplicity (range ∘ (hP.frame ha hm).lower)
        (range ∘ (hP.frame ha hm).middleSystem hε hε')
        (FloerAnalysis.sidePoint
          ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) s₁ (-r)) χ k := by
  have hw' : w < W ∧ w < 1 / 2 := ⟨hwb.trans hbW, by linarith [F.radius_lt]⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hLa 0 0).2.2
  have hRpos : 0 ≤ R := by rw [hR]; positivity
  have hQ := turns_ne_zero hμ hRpos hN (hQd.trans (by
    have hpos : 0 ≤ 2 * π * |(μ : ℝ)| := by positivity
    rw [hR]
    nlinarith [mul_nonneg hpos hC, mul_nonneg (Nat.cast_nonneg t (α := ℝ)) hC]))
  obtain ⟨Rx, -, hx⟩ := exists_levelValue hP ha hm
    (σ := fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u) hlow htor hann hstrand hw hw'.1
    hw'.2 p f hWW hW₁ hUc hUe hUp hUb (hgam p 0 ⟨le_rfl, hw.le⟩) hLa
    (fun k hk => (hHk k hk).2.2) hHU hPm (fun k i => (hMu k i).1.mapsTo) hcir
  obtain ⟨Rx', -, hx'⟩ := exists_levelValue hP ha hm
    (σ := fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u) hlow htor hann hstrand hw hw'.1
    hw'.2 p' f hWW hW₁ hUc hUe hUp hUb (hgam p' 0 ⟨le_rfl, hw.le⟩) hLa
    (fun k hk => (hHk k hk).2.2) hHU hPm' (fun k i => (hMu k i).1.mapsTo) hcir'
  obtain ⟨sv, r, hsv, hr, hrl, -⟩ := hx θ hθ j heq
  obtain ⟨sv', r', hsv', hr', hrl', -⟩ := hx' θ' hθ' j' heq'
  refine eventually_multiplicity_sides hac hcc f' hLe hHe (Fin.last t) hLd
    (fun k hk => (hHk k hk).1) hQ χ (hsv.trans hv.symm) (hsv'.trans hv'.symm) (hr.trans hv.symm)
    (hr'.trans hv'.symm) ((hI sv r hsv hr hrl).trans (hI' sv' r' hsv' hr' hrl').symm) hside
    (FarFloer.Cosmetic.crossCount_eq_zero fun n hn => ?_)
  have key : ∀ θ ∈ Icc (0 : ℝ) 1, 2 * π * -(w * θ) ∈ Icc (-π) 0 := fun θ hθ => by
    have h1 : w * θ ≤ 1 / 2 := (mul_le_of_le_one_right hw.le hθ.2).trans hw'.2.le
    have h2 := mul_nonneg hw.le hθ.1
    constructor <;> nlinarith [Real.pi_pos]
  have hn' := uIcc_subset_Icc (hrl ▸ key θ hθ) (hrl' ▸ key θ' hθ') hn
  have e1 : (-1 : ℝ) < n := by nlinarith [hn'.1, Real.pi_pos]
  have e2 : (n : ℝ) < 0 := by nlinarith [hn'.2, Real.pi_pos]
  have e1' : (-1 : ℤ) < n := by exact_mod_cast e1
  have e2' : n < 0 := by exact_mod_cast e2
  omega

/-- **A class is matched with one by spirals.**  The generators joined to `x₀` correspond to the
middle generators joined to one, by spiral triangles to them; discs between the latter have equal
multiplicities on the two sides of the middle circle at every angle `s₁` within half a turn after
the meridian and off the lower circles. -/
theorem exists_spiralMatch {s₁ : ℝ} (hs₁ : 0 < s₁ ∧ s₁ < π)
    (hside : (hP.frame ha hm).middleSystem hε hε' (Fin.last t) (Circle.exp s₁) ∉
      circleSet (hP.frame ha hm).lower)
    {Good : ∀ x v : SymmetricProductSpace S (t + 1),
      TriangleClass (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).meridianSystem))
        (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) x
        ((hP.frame ha hm).topFirst ε) v → Prop}
    (hGood : ∀ (x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1)
      (v : ((hP.frame ha hm).quadruple h hS hc).Generator 0 2)
      (ψ : ((hP.frame ha hm).quadruple h hS hc).TriClass x (h.topFirst hS hc) v)
      (τ : Equiv.Perm (Fin (t + 1))) (P V : Fin (t + 1) → S) (p : ι) (B : ℝ × ℝ → S)
      (T : ℝ → ℝ) (θ : ℝ) (j : ℤ)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace
        ((hP.frame ha hm).quadruple h hS hc).Surface ((hP.frame ha hm).quadruple h hS hc).d))
      (Ψ : Fin (t + 1) → ℂ → S) (Φ : ℂ → ℝ × ℝ),
      x.1 = SymmetricProductSpace.mk P → v.1 = SymmetricProductSpace.mk V →
      (∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).meridianSystem (τ k))) →
      (∀ k, V k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).middleSystem hε hε' (τ k))) →
      cir p = τ.symm (Fin.last t) → P (cir p) = F.torus (gam p 0, 0) →
      V (cir p) = F.torus (gam p (w * θ), w * θ) → θ ∈ Ioo (0 : ℝ) 1 → IsBand B →
      (∀ x : ℝ × ℝ, |x.2| ≤ 1 → B x = F.torus (gam p (w * x.2) + x.1 / (2 * π), w * x.2)) →
      (∀ u, |u| ≤ w → T u = c + N * Real.periodicStep 0 (2 * W) id u - gam p (-u)) →
      spiralCurve hε hε' w T θ = 2 * π * j →
      (∀ k (i : Fin t), τ k = i.castSucc →
        (hP.frame ha hm).HasLocalTriangle (hP.frame ha hm).meridianSystem
          ((hP.frame ha hm).middleSystem hε hε') ε k i.castSucc (P k)
          ((hP.frame ha hm).band i (0, 0)) (V k)) →
      u ∈ triangleModuli 𝓘(ℝ, Fin ((hP.frame ha hm).quadruple h hS hc).d → ℂ)
        (fun _ => StandardDisk.smulI 0) ψ →
      (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) →
      Ψ (τ.symm (Fin.last t)) = B ∘ Φ →
      (∀ k, τ k ≠ Fin.last t → Ψ k '' closedBall 0 1 ⊆ (hP.frame ha hm).piece (τ k)) →
      ContinuousOn Φ (closedBall 0 1) →
      BijOn Φ (closedBall 0 1) (cutTriangle (spiralCurve hε hε' w T) (2 * π * j) θ) →
      HasCutSides (spiralCurve hε hε' w T) (2 * π * j) θ Φ →
      IsSpiralFactors (hP.frame ha hm) hε hε' τ Ψ →
      Good x.1 v.1 ψ)
    (x₀ : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1) :
    ∃ (v₀ : ((hP.frame ha hm).quadruple h hS hc).Generator 0 2)
      (e : {x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1 //
          Nonempty (WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
            (torus (range ∘ (hP.frame ha hm).meridianSystem)) x₀.1 x.1)} ≃
        {v : ((hP.frame ha hm).quadruple h hS hc).Generator 0 2 //
          Nonempty (WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
            (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) v₀.1 v.1)})
      (ψ : ∀ x, ((hP.frame ha hm).quadruple h hS hc).TriClass x.1 (h.topFirst hS hc) (e x).1),
      (∀ x : {x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1 //
          Nonempty (WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
            (torus (range ∘ (hP.frame ha hm).meridianSystem)) x₀.1 x.1)},
        Good x.1.1 (e x).1.1 (ψ x) ∧
        IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from
          (hP.frame ha hm).base) (ψ x) 0 ∧
        (∀ z : S, (∀ i : Fin t, ∀ s y, |y| ≤ 3 * ε → z ≠ (hP.frame ha hm).band i (s, y)) →
          (∀ y : ℝ × ℝ, |y.2| < W → z ≠ F.torus y) →
          IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from z)
            (ψ x) 0) ∧
        (∀ i : Fin t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : ℝ, |y| < 1 → ∀ s : ℝ, s = π - δ ∨ s = π + δ →
          IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from
            (hP.frame ha hm).band i (s, y)) (ψ x) 0) ∧
        ∀ Δ : MultiAnalyticData ((hP.frame ha hm).quadruple h hS hc),
          Surgery.HasOddCountAt Δ 0 1 2 x.1.1 (h.topFirst hS hc).1 (e x).1.1
            {z | (∀ i, z ∉ circleSet (((hP.frame ha hm).quadruple h hS hc).curve i)) ∧
              IsTriangleMultiplicity z (ψ x) 0}) ∧
      ∀ x x' (χ : WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
          (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) (e x).1.1 (e x').1.1),
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ k,
          IsClassMultiplicity (range ∘ (hP.frame ha hm).lower)
            (range ∘ (hP.frame ha hm).middleSystem hε hε')
            (FloerAnalysis.sidePoint
              ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) s₁ r) χ k ∧
          IsClassMultiplicity (range ∘ (hP.frame ha hm).lower)
            (range ∘ (hP.frame ha hm).middleSystem hε hε')
            (FloerAnalysis.sidePoint
              ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) s₁ (-r)) χ k := by
  classical
  have hW2 : W < 1 / 2 := by linarith [F.radius_lt]
  have hw' : w < W ∧ w < 1 / 2 := ⟨hwb.trans hbW, by linarith⟩
  have hRpos : 0 ≤ R := by
    have : 0 ≤ C := (abs_nonneg _).trans (hLa 0 0).2.2
    rw [hR]; positivity
  have hC : 0 ≤ C := (abs_nonneg _).trans (hLa 0 0).2.2
  have hσ : ContDiff ℝ ∞ fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u :=
    contDiff_const.mul (contDiff_periodicStep_id hW hW2)
  obtain ⟨P₀, τ₀, p₀, hx₀, hP₀, hc₀, hp₀⟩ := exists_strandData hP ha hm hW hstrand hlines hlow
    (σ := fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u) htor hann hw hw' ⟨x₀.1, x₀.2⟩
  set j₀ := ⌊(N : ℝ) / 4⌋ with hj₀def
  have hj₀ : |(j₀ : ℝ) - N / 4| ≤ 1 := by
    rw [abs_le, hj₀def]
    constructor <;> linarith [Int.floor_le ((N : ℝ) / 4), Int.lt_floor_add_one ((N : ℝ) / 4)]
  obtain ⟨R₀, -, hlev₀⟩ := exists_levelTurns hP ha hm h hε3 hεr hε2 hK hadm hWF hstrand hlines
    hlow htor hann hW hMu hWW hW₁ hUc hUe hUp hUb hLa hbc hcc hHe hHk hHU hw hwb hbW hgam hfall
    hlev hx₀ hP₀ hc₀ hp₀
  obtain ⟨θ₀, hθ₀, heq₀, sv₀, r₀, -, -, -, hsv₀, hr₀, hrl₀, -⟩ := hlev₀ j₀ (by linarith)
  obtain ⟨v₀, -, hv₀, -⟩ := exists_levelClass hP ha hm h hε3 hεr hε2 hK hadm hWF hstrand hlines
    hlow hσ htor hann hw hwb hbW p₀ (hfall p₀) hMu hx₀ hP₀ hc₀ hp₀ hθ₀ j₀
    ((hlev j₀ (by linarith)).1 p₀) heq₀ hGood
  -- one level over each generator of the class
  have hfwd : ∀ x : {x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1 //
      Nonempty (WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).meridianSystem)) x₀.1 x.1)},
      ∃ (P : Fin (t + 1) → S) (τ : Equiv.Perm (Fin (t + 1))) (p : ι) (j : ℤ) (θ : ℝ)
        (v : {v : ((hP.frame ha hm).quadruple h hS hc).Generator 0 2 //
          Nonempty (WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
            (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) v₀.1 v.1)})
        (ψ : ((hP.frame ha hm).quadruple h hS hc).TriClass x.1 (h.topFirst hS hc) v.1),
        (x.1.1 = SymmetricProductSpace.mk P ∧
          (∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
            range ((hP.frame ha hm).meridianSystem (τ k))) ∧
          cir p = τ.symm (Fin.last t) ∧ P (cir p) = F.torus (gam p 0, 0) ∧
          |(j : ℝ) - N / 4| ≤ 2 * R + C + 5 ∧ θ ∈ Icc (0 : ℝ) 1 ∧
          middleHeight hε hε' (-(w * θ)) +
            (c + N * Real.periodicStep 0 (2 * W) id (-(w * θ)) - gam p (w * θ)) = j ∧
          v.1.1 = SymmetricProductSpace.mk
            (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) ∧
          ∀ sv r : Fin (t + 1) → ℝ,
            SymmetricProductSpace.mk (fun k => (hP.frame ha hm).lower k (Circle.exp (sv k))) =
              SymmetricProductSpace.mk
                (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) →
            SymmetricProductSpace.mk
                (fun k => (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (r k))) =
              SymmetricProductSpace.mk
                (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) →
            r (Fin.last t) = 2 * π * -(w * θ) →
            ∑ k, (La k (sv k) - H k (r k)) = ∑ k, (La k (sv₀ k) - H k (r₀ k))) ∧
        (Good x.1.1 v.1.1 ψ ∧
          IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from
            (hP.frame ha hm).base) ψ 0 ∧
          (∀ z : S, (∀ i : Fin t, ∀ s y, |y| ≤ 3 * ε → z ≠ (hP.frame ha hm).band i (s, y)) →
            (∀ y : ℝ × ℝ, |y.2| < W → z ≠ F.torus y) →
            IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from z)
              ψ 0) ∧
          (∀ i : Fin t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : ℝ, |y| < 1 → ∀ s : ℝ,
            s = π - δ ∨ s = π + δ →
            IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from
              (hP.frame ha hm).band i (s, y)) ψ 0) ∧
          ∀ Δ : MultiAnalyticData ((hP.frame ha hm).quadruple h hS hc),
            Surgery.HasOddCountAt Δ 0 1 2 x.1.1 (h.topFirst hS hc).1 v.1.1
              {z | (∀ i, z ∉ circleSet (((hP.frame ha hm).quadruple h hS hc).curve i)) ∧
                IsTriangleMultiplicity z ψ 0}) := by
    rintro ⟨x, hx'⟩
    obtain ⟨φ⟩ := id hx'
    obtain ⟨P, τ, p, hx, hPm, hcir, hPp⟩ := exists_strandData hP ha hm hW hstrand hlines hlow
      (σ := fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u) htor hann hw hw' ⟨x.1, x.2⟩
    obtain ⟨j, hj, θ, hθ, heq, hval, hjoin⟩ := exists_joinedLevel hP ha hm h hε3 hεr hε2 hK hadm
      hWF hstrand hlines hlow htor hann hW hMu hμ hWW hW₁ hUc hUe hUp hUb hLa hac hbc hcc hLe hLd
      hHe hHk hbl hHU hw hwb hbW hgam hfall hR hlev hx₀ hx hP₀ hc₀ hp₀ hPm hcir hPp
      (hx ▸ hx₀ ▸ φ) hj₀ hθ₀ heq₀
    obtain ⟨v, ψ, hv, hg, hbase, hzero, hlens, hodd, -⟩ := exists_levelClass hP ha hm h hε3 hεr
      hε2 hK hadm hWF hstrand hlines hlow hσ htor hann hw hwb hbW p (hfall p) hMu hx hPm hcir hPp
      hθ j ((hlev j hj).1 p) heq hGood
    exact ⟨P, τ, p, j, θ, ⟨v, hv₀.symm ▸ hv.symm ▸ hjoin⟩, ψ,
      ⟨hx, hPm, hcir, hPp, hj, hθ, heq, hv,
        fun sv r h1 h2 h3 => hval sv r sv₀ r₀ h1 h2 h3 hsv₀ hr₀ hrl₀⟩,
      hg, hbase, hzero, hlens, hodd⟩
  choose Pf τf pf jf θf vf ψf hdata hprop using hfwd
  have hinj : Injective vf := fun x x' e => by
    obtain ⟨hx, hPm, hcir, hPp, -, hθ, heq, hv, -⟩ := hdata x
    obtain ⟨hx', hPm', hcir', hPp', -, hθ', heq', hv', -⟩ := hdata x'
    have e' := hv.symm.trans ((congrArg (fun v => v.1.1) e).trans hv')
    have := levelEnd_injective hP ha hm (σ := fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u)
      h hWF hstrand hlines hlow htor hann (fun k i => (hMu k i).1) hw hw' hPm hcir hPp hθ heq hPm'
      hcir' hPp' hθ' heq' e'
    exact Subtype.ext (Subtype.ext (hx.trans ((congrArg SymmetricProductSpace.mk this).trans
      hx'.symm)))
  have hsurj : Surjective vf := by
    rintro ⟨v, ⟨χ⟩⟩
    obtain ⟨P, τ, p, j, θ, hPm, hcir, hPp, hmem, hjoin, hj, hθ, heq, hv, hval⟩ :=
      exists_joinedPreimage hP ha hm h hε3 hεr hε2 hK hadm hWF hstrand hlines hlow htor hann hW
        hc2 hMu hμ hWW hW₁ hUc hUe hUp hUb hLa hac hbc hcc hLe hLd hHe hHk hQd hHU hHb hw hwb
        hbW hgam hfall hR hN hlev hx₀ hP₀ hc₀ hp₀ hj₀ hθ₀ heq₀ v.2 (hv₀ ▸ χ)
    let x : {x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1 //
        Nonempty (WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
          (torus (range ∘ (hP.frame ha hm).meridianSystem)) x₀.1 x.1)} :=
      ⟨⟨SymmetricProductSpace.mk P, hmem⟩, hx₀.symm ▸ hjoin⟩
    obtain ⟨hx, hPm', hcir', hPp', -, hθ', heq', hv', hval'⟩ := hdata x
    refine ⟨x, Subtype.ext (Subtype.ext ?_)⟩
    rw [hv', hv]
    obtain ⟨eP, eτ, ep⟩ := strandData_unique hP ha hm hW hstrand hlines hx.symm hPm' hcir' hPp'
      hPm hcir hPp
    generalize Pf x = P' at eP hv' hval'
    generalize τf x = τ' at eτ hv' hval'
    generalize pf x = p' at ep hv' heq' hval'
    subst eP eτ ep
    rw [levelHeight_eq_of_value hP ha hm hstrand hlow htor hann hW hMu hWW hW₁ hUc hUe hUp hUb
      hLa hbc hcc hHk hHU hw hwb hbW hgam hfall hlev hμ hPm hcir hj hθ heq hθ' heq'
      (fun sv r h1 h2 h3 => hval sv r sv₀ r₀ (h1.trans hv.symm) (h2.trans hv.symm) h3 hsv₀ hr₀
        hrl₀) hval']
  refine ⟨v₀, Equiv.ofBijective vf ⟨hinj, hsurj⟩, ψf, hprop, fun x x' χ => ?_⟩
  -- equal values do not jump at `s₁`
  obtain ⟨-, hPm, hcir, -, -, hθ, heq, hv, hval⟩ := hdata x
  obtain ⟨-, hPm', hcir', -, -, hθ', heq', hv', hval'⟩ := hdata x'
  exact eventually_sides_levels hP ha hm hε3 hstrand hlow htor hann hMu hμ hWW hW₁ hUc hUe hUp
    hUb hLa hac hbc hcc hLe hLd hHe hHk hQd hHU hw hwb hbW hgam hR hN hPm
    hcir hθ heq hval hPm' hcir' hθ' heq' hval' hv hv' χ hs₁ hside

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
