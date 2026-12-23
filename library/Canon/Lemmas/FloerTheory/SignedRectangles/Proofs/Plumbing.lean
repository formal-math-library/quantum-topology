/-
Four regular families of triangles plumbed into a regular family of rectangles for a truncation.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.RectangleFacts

/-!
# Regular plumbed families of rectangles

Four regular families over triangles are plumbed at the large and small heights into one family
over rectangles, and a perturbation between makes the rectangles of index at most zero that wind
at most `β` times about the basepoints regular.  The rigid ones then lie in a band of heights, where
they are regular in each frame, are finitely many, and the classes of index zero have the ends of
the six kinds of configurations.  The family is what coordinates that orient the rectangles are
read in (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, §8.4.3).  Other bounds serve as well, if the rectangle has them that is left when
a class with them splits off a disc.

## Main definitions

* `FloerTheory.SignedRectangles.IsPlumbing`: a plumbed family that is regular in the classes with a
  property.
* `FloerTheory.SignedRectangles.IsRegularPlumbing`: a regular plumbed family up to `β`.
* `FloerTheory.SignedRectangles.IsKeptByPieces`: the property passes to the pieces of a class.

## Main results

* `FloerTheory.SignedRectangles.exists_isPlumbing_of_heights`: the family, from regular ends.
* `FloerTheory.SignedRectangles.exists_isRegularPlumbing`: the family up to `β`.
* `FloerTheory.SignedRectangles.IsRegularPlumbing.finite_rectangles`: the rigid rectangles.
* `FloerTheory.SignedRectangles.IsRegularPlumbing.hasEndsOver`: the ends.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal NNReal Real

noncomputable section

namespace FloerTheory.SignedRectangles

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {i j l o : Fin N}

variable (p i j l o) in
/-- The family `Jr` is plumbed from the four families below the height `a` and above `b`, its
rectangles of index at most zero in the classes with `P` are regular, those of index zero in each of
the first two frames in which they are higher than a fifth, and the rigid ones lie between `a` and
`b` and are regular in every frame there. -/
structure IsPlumbing (J : Fin N → Fin N → D.PathOn) (K₁ K₂ K₃ K₄ : D.FamilyOn)
    (P : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
      {v : D.Generator i o}, D.RectClass x y z v → Prop)
    (σ : ℝ → ℝ) (T a b : ℝ) (Jr : RectangleFields D.Surface D.d) : Prop where
  pos : 0 < a
  lt : a < b
  one_le : 1 ≤ T
  two_mul_lt : 2 * T < b
  family : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr
  first : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁
  second : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂
  third : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃
  fourth : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄
  small : ∀ h, 0 < h → h ≤ a → T < dualModulus (h / 2) ∧
    σ h = Real.cosh (π * h) / Real.sinh (π * h) ∧
    ∀ z, (h, z) ∈ rectangleDomain → Jr (h, z) = flippedFamily h K₃ K₄ z
  large : ∀ h, b ≤ h → σ h = 0 ∧
    ∀ z, (h, z) ∈ rectangleDomain → Jr (h, z) = rectangleFamily (h / 2) K₁ K₂ z
  tamed : ∀ G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q,
    ∃ C : ℝ≥0, ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (Jr q)
  regular : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (R : D.RectClass x y z v), P R → ∀ μ, μ ≤ 0 →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
    ∀ q ∈ rectangleModuli Jr R,
      (1 / 5 ≤ q.1 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q) ∨
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q)
  band : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (R : D.RectClass x y z v), P R → ∀ μ, μ ≤ -1 →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
    ∀ q ∈ rectangleModuli Jr R, q.1 ∈ Ioo a b
  frames : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (R : D.RectClass x y z v), P R →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) →
    ∀ q ∈ rectangleModuli Jr R,
      IsRegularInFrames (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q
  high : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (R : D.RectClass x y z v), P R →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R 0 →
    ∀ q ∈ rectangleModuli Jr R,
      (1 / 5 < q.1 →
        IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q) ∧
      (1 / 5 < dualHeight q.1 → IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i)
        p (turnedFamily Jr) (turnPair q))

variable (p i j l o) in
/-- A plumbed family that is regular in the classes that wind at most `β` times about the
basepoints. -/
abbrev IsRegularPlumbing (J : Fin N → Fin N → D.PathOn) (K₁ K₂ K₃ K₄ : D.FamilyOn) (β : ℕ)
    (σ : ℝ → ℝ) (T a b : ℝ) (Jr : RectangleFields D.Surface D.d) : Prop :=
  IsPlumbing Δ p i j l o J K₁ K₂ K₃ K₄
    (fun R => ∀ m r, HasRectangleWinding (D.w m) R r → r ≤ (β : ℤ)) σ T a b Jr

/-- The rectangle that is left when a class with `P` splits off a holomorphic disc has `P`. -/
structure IsKeptByPieces (J : Fin N → Fin N → D.PathOn)
    (P : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
      {v : D.Generator i o}, D.RectClass x y z v → Prop) : Prop where
  first : ∀ {x x' : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} {φ : D.DiscClass x x'} {R : D.RectClass x' y z v},
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 x'.1 φ, P (spliceRectangleFirst φ R) → P R
  second : ∀ {x : D.Generator i j} {y y' : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} {φ : D.DiscClass y y'} {R : D.RectClass x y' z v},
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y.1 y'.1 φ, P (spliceRectangleSecond φ R) → P R
  third : ∀ {x : D.Generator i j} {y : D.Generator j l} {z z' : D.Generator l o}
    {v : D.Generator i o} {φ : D.DiscClass z z'} {R : D.RectClass x y z' v},
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) z.1 z'.1 φ, P (spliceRectangleThird φ R) → P R
  last : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v v' : D.Generator i o} {R : D.RectClass x y z v'} {φ : D.DiscClass v' v},
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve o)) v'.1 v.1 φ, P (spliceRectangleLast R φ) → P R

variable {Δ} in
/-- A bound on the winding about the basepoints passes to the pieces. -/
theorem isKeptByPieces_winding_le {J : Fin N → Fin N → D.PathOn} (hJ : ∀ a b,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o) (β : ℤ) :
    IsKeptByPieces J fun {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
      {v : D.Generator i o} (R : D.RectClass x y z v) =>
        ∀ m r, HasRectangleWinding (D.w m) R r → r ≤ β := by
  have off : ∀ {q : D.Surface}, q ∉ (⋃ c, familySet D.curve c) → ∀ d c,
      q ∉ (range ∘ D.curve d) c := fun hq d c => D.notMem_circle hq d c
  exact
    { first := fun u hu hs => Δ.winding_le_of_splice hij (hJ i j) hu (fun t ht n r =>
        hasRectangleWinding_spliceRectangleFirst (off ht i) (off ht j) (off ht l) (off ht o)) hs
      second := fun u hu hs => Δ.winding_le_of_splice hjl (hJ j l) hu (fun t ht n r =>
        hasRectangleWinding_spliceRectangleSecond (off ht i) (off ht j) (off ht l) (off ht o)) hs
      third := fun u hu hs => Δ.winding_le_of_splice hlo (hJ l o) hu (fun t ht n r =>
        hasRectangleWinding_spliceRectangleThird (off ht i) (off ht j) (off ht l) (off ht o)) hs
      last := fun u hu hs => Δ.winding_le_of_splice hio (hJ i o) hu (fun t ht n r hn hr =>
        add_comm n r ▸ hasRectangleWinding_spliceRectangleLast (off ht i) (off ht j) (off ht l)
          (off ht o) hr hn) hs }

/-- **A regular plumbed family from regular ends.**  Let a family be plumbed from the four below the
height `lo` and above `hi`, and let its rectangles of index at most zero in the classes with `P` be
regular and of index zero at large and at small heights.  A perturbation between makes it regular in
these classes. -/
theorem exists_isPlumbing_of_heights (hp : 2 < p) (hp' : p ≠ ⊤) {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
    {P : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
      {v : D.Generator i o}, D.RectClass x y z v → Prop}
    {J₀ : RectangleFields D.Surface D.d} {σ : ℝ → ℝ} {T lo hi : ℝ} (hT : 1 ≤ T)
    (g₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
    (g₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
    (g₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
    (g₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄)
    (hlo0 : 0 < lo) (hhi : 2 * T < hi)
    (hJ₀ : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ J₀)
    (hsmall : ∀ h, 0 < h → h ≤ lo → T < dualModulus (h / 2) ∧
      σ h = Real.cosh (π * h) / Real.sinh (π * h) ∧
      ∀ z, (h, z) ∈ rectangleDomain → J₀ (h, z) = flippedFamily h K₃ K₄ z)
    (hlarge : ∀ h, hi ≤ h → σ h = 0 ∧
      ∀ z, (h, z) ∈ rectangleDomain → J₀ (h, z) = rectangleFamily (h / 2) K₁ K₂ z)
    {H : ℝ} (hH : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), P R → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli J₀ R, H ≤ q.1 →
        μ = 0 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p J₀ q)
    {L : ℝ} (hL0 : 0 < L) (hL : ∀ (x : D.Generator i j) (y : D.Generator j l)
      (z : D.Generator l o) (v : D.Generator i o) (R : D.RectClass x y z v), P R → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli J₀ R, q.1 ≤ L →
        μ = 0 ∧ IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p
          (turnedFamily J₀) (turnPair q)) :
    ∃ a b Jr, IsPlumbing Δ p i j l o J K₁ K₂ K₃ K₄ P σ T a b Jr := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hcoef := Δ.hasRectangleCoefficients hij.ne hjl.ne hlo.ne ![J i j, J j l, J l o, J i o]
    ![fun _ => 0, fun _ => 0, σ, fun _ => 0]
  have hcoef' := Δ.hasRectangleCoefficients hjl.ne hlo.ne hio.ne'
    (turnedPaths ![J i j, J j l, J l o, J i o])
    (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
  obtain ⟨hVo, hdiag, -, hg⟩ := Δ.data_conditions
  have htame : ∀ {a b : ℝ}, 0 < a → ∀ (J' : PerturbedSpace Δ.nearDiagonal Δ.metric J₀ a b)
      (G' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
        fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      ∃ C : ℝ≥0, ∀ q ∈ rectangleDomain,
        IsTamedField Δ.metric G' Δ.nearDiagonal C (extendFamily J₀ J'.1 q) := fun ha J' G' =>
    exists_isTamedField_extendFamily (G := G') hg hdiag hVo hJ₀ hP (hJ i l) (hJ j o) g₁ g₂ g₃ g₄
      hlo0 hhi (fun h h0 hh => ⟨(hsmall h h0 hh).1, (hsmall h h0 hh).2.2⟩)
      (fun h hh => (hlarge h hh).2) ha J'
  set a := min (min lo L) (1 / 5)
  set M := max (max hi H) (max a (dualHeight (1 / 5)))
  set b := M + 1
  have ha : 0 < a := lt_min (lt_min hlo0 hL0) (by norm_num)
  obtain ⟨⟨hhiM, hHM⟩, haM, hdM⟩ : (hi ≤ M ∧ H ≤ M) ∧ a ≤ M ∧ dualHeight (1 / 5) ≤ M := by
    simp [M]
  have hab : a < b := haM.trans_lt (lt_add_one M)
  have hbd : dualHeight (1 / 5) ≤ b := hdM.trans (lt_add_one M).le
  have hbH : H ≤ b := hHM.trans (lt_add_one M).le
  have hbhi : hi ≤ b := hhiM.trans (lt_add_one M).le
  have hlow : ∀ {t : ℝ}, 0 < t → b ≤ t → dualHeight t ≤ 1 / 5 := fun ht hbt => by
    have he := exp_neg_dualHeight ht
    have h₅ := exp_neg_dualHeight (show (0 : ℝ) < 1 / 5 by norm_num)
    have hexp : Real.exp (-(Real.pi * _)) ≤ Real.exp (-(Real.pi * _)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hbd.trans hbt) Real.pi_pos.le))
    refine le_of_mul_le_mul_left (neg_le_neg_iff.1 (Real.exp_le_exp.1 ?_)) Real.pi_pos
    linarith
  obtain ⟨J', hJ'⟩ := Δ.exists_perturbation_isRegularInFrames hij.ne hjl.ne hlo.ne hio.ne hil.ne
    hp hp' hjo.ne hP hJ₀ ha hab.le
  have hall : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), P R → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli (extendFamily J₀ J'.1) R, (q.1 ∈ Ioo a b ∨ μ = 0) ∧
        ((1 / 5 ≤ q.1 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p
            (extendFamily J₀ J'.1) q) ∨
          IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p
            (turnedFamily (extendFamily J₀ J'.1)) (turnPair q)) ∧
        (1 / 5 < q.1 → IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p
          (extendFamily J₀ J'.1) q) ∧
        (1 / 5 < dualHeight q.1 →
          IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p
            (turnedFamily (extendFamily J₀ J'.1)) (turnPair q)) := by
    intro x y z v R hR μ hμ hi' q hq
    by_cases hb : q.1 ∈ Ioo a b
    · have hr := hJ' q x.1 y.1 z.1 v.1 hb (isSmoothRectangle_of_mem hq)
      exact ⟨Or.inl hb, hr.regular_or_turned hq.1, fun h => (hr.1 h.le).1,
        fun h => (hr.2 h.le).1⟩
    have hq₀ := (mem_rectangleModuli_extendFamily_iff J' hb).1 hq
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hb
    rcases hb with hle | hge
    · obtain ⟨h0, hr⟩ := hL x y z v R hR μ hμ hi' q hq₀
        (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hr' := hr.extendFamily_turned_of_le hp hp' hJ₀ ha hcoef' J' hq.1 hle
      exact ⟨Or.inr h0, Or.inr hr', fun h => absurd (hle.trans (min_le_right _ _)) h.not_ge,
        fun _ => hr'⟩
    · obtain ⟨h0, hr⟩ := hH x y z v R hR μ hμ hi' q hq₀ (hbH.trans hge)
      have hr' := hr.extendFamily_of_le hp hp' hJ₀ ha hcoef J' hge
      exact ⟨Or.inr h0, Or.inl ⟨by linarith, hr'⟩, fun _ => hr',
        fun h => absurd (hlow hq.1 hge) h.not_ge⟩
  refine ⟨a, b, extendFamily J₀ J'.1, ⟨ha, hab, hT, hhi.trans_le hbhi,
    isRectangleFamily_extendFamily hJ₀ ha J', g₁, g₂, g₃, g₄, fun h h0 hh => ?_,
    fun h hh => ⟨(hlarge h (hbhi.trans hh)).1, fun z hz => ?_⟩, htame ha J',
    fun x y z v R hR μ hμ hi' q hq => (hall x y z v R hR μ hμ hi' q hq).2.1,
    fun x y z v R hR μ hμ hi' q hq =>
      (hall x y z v R hR μ (by omega) hi' q hq).1.resolve_right (by omega),
    fun x y z v R hR hi' q hq => hJ' q _ _ _ _
      ((hall x y z v R hR (-1) (by norm_num) hi' q hq).1.resolve_right (by norm_num))
      (isSmoothRectangle_of_mem hq),
    fun x y z v R hR hi' q hq => (hall x y z v R hR 0 le_rfl hi' q hq).2.2⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hsmall h h0 (hh.trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨h₁, h₂, fun z hz =>
      (extendFamily_eq_of_height J' (fun hb => hb.1.not_ge hh) z).trans (h₃ z hz)⟩
  · exact (extendFamily_eq_of_height J' (fun hb => hb.2.not_ge hh) z).trans
      ((hlarge h (hbhi.trans hh)).2 z hz)

variable {J : Fin N → Fin N → D.PathOn}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hgood : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
  (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
  (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄)
  [Subsingleton (Fin D.k)] (m : Fin D.k)
include hp hp' hadm hJ hgood hij hjl hlo hK₁ hK₂ hK₃ hK₄ m

/-- **A regular plumbed family exists** for each truncation. -/
theorem exists_isRegularPlumbing (β : ℕ) : ∃ (σ : ℝ → ℝ) (T a b : ℝ) (Jr : _),
    IsRegularPlumbing Δ p i j l o J K₁ K₂ K₃ K₄ β σ T a b Jr := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hfred : ∀ (T : ℝ) a b c, a < b → b < c → HasTriangleFredholm (range ∘ D.curve a)
      (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c)
      (J a c) T p :=
    fun T a b c hab hbc => Δ.hasTriangleFredholm hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
      (hJ b c) (hJ a c) hp hp' T
  have hindex : ∀ (T : ℝ) a b c, a < b → b < c → HasTriangleFredholmIndex (range ∘ D.curve a)
      (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked Δ.nearDiagonal Δ.metric (J a b) (J b c)
      (J a c) T p :=
    fun T a b c hab hbc => Δ.hasTriangleFredholmIndex hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
      (hJ b c) (hJ a c) hp hp' T
  have hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b) := fun a b h =>
    (hgood a b h).toIsRegularPath.hasPositiveIndex hp hp'
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have hsq := Δ.hasSmallSquaresUpTo m hp hp' hij hjl hlo hJ hpos hK₁ hK₂ hK₃ hK₄ G he β
  obtain ⟨T, hT, g₁, g₂, g₃, g₄, J₀, σ, lo, hi, hlo0, -, hhi, hJ₀, hsmall, hlarge⟩ :=
    Δ.exists_plumbedFamily hJ hK₁.2 hK₂.2 hK₃.2 hK₄.2
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hcoef := Δ.hasRectangleCoefficients hij.ne hjl.ne hlo.ne ![J i j, J j l, J l o, J i o]
    ![fun _ => 0, fun _ => 0, σ, fun _ => 0]
  have hcoef' := Δ.hasRectangleCoefficients hjl.ne hlo.ne hio.ne'
    (turnedPaths ![J i j, J j l, J l o, J i o])
    (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
  obtain ⟨hVo, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C₀, hC₀⟩ := exists_isTamedField_rectangleFamily (G := G) hdiag hg hJ₀ hP hVo (hJ i l)
    (hJ j o) (hJ i j) (hJ j l) (hJ l o) (hJ i o) g₁ g₂ g₃ g₄ hlo0 hhi
    (fun h h0 hh => ⟨(hsmall h h0 hh).1, (hsmall h h0 hh).2.2⟩) fun h hh => (hlarge h hh).2
  choose E₀ hE₀ using fun x y z v => Δ.exists_energy_bound_rectangleModuli_le hij.ne hjl.ne hlo.ne
    hio.ne hJ₀ hP G hadm hC₀ x y z v β
  have hlarge₀ : ∀ S > hi / 2, ∀ z, (2 * S, z) ∈ rectangleDomain →
      J₀ (2 * S, z) = rectangleFamily S K₁ K₂ z := fun S hS z hz => by
    simpa using (hlarge (2 * S) (by linarith)).2 z hz
  have hsmall₀ : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      J₀ (h, z) = flippedFamily h K₃ K₄ z := fun h h0 hh => (hsmall h h0 hh).2.2
  -- regularity far out at both ends
  obtain ⟨H, hH⟩ := Δ.exists_height_isRegularRectangle_of_index g₁ g₂ hlarge₀ hJ hpos G he hij
    hjl hlo hp hp' (hfred T i j l hij hjl) (hfred T i l o hil hlo) (hindex T i j l hij hjl)
    (hindex T i l o hil hlo) hK₁.1 hK₂.1 hJ₀ hcoef β
    (fun x y z v => ⟨E₀ x y z v, hE₀ x y z v⟩)
    fun x y z v q R hR hμ hq hh hbig E hE => hsq.growing T (hi / 2) J₀ g₁ g₂ hlarge₀ x y z v E q
      (fun n => ⟨R n, hq n, hR n, hμ n⟩) hh hbig hE
  obtain ⟨L, hL0, hL⟩ := Δ.exists_height_isRegularRectangle_turned_of_index g₃ g₄ hsmall₀ hJ hpos
    G he hij hjl hlo hlo0 hp hp' (hfred T j l o hjl hlo) (hfred T i j o hij hjo)
    (hindex T j l o hjl hlo) (hindex T i j o hij hjo) hK₃.1 hK₄.1 hJ₀ hcoef' β
    (fun x y z v => ⟨E₀ x y z v, hE₀ x y z v⟩)
    fun x y z v q R hR hμ hq hh hbig E hE => hsq.vanishing T lo J₀ g₃ g₄ hlo0 hsmall₀ x y z v E q
      (fun n => ⟨R n, hq n, hR n, hμ n⟩) hh (fun n => (hbig n).symm) hE
  exact ⟨σ, T, exists_isPlumbing_of_heights Δ hp hp' hJ hij hjl hlo hT g₁ g₂ g₃ g₄ hlo0 hhi hJ₀
    hsmall hlarge hH hL0 hL⟩

namespace IsRegularPlumbing

variable {Δ}
variable {β : ℕ} {σ : ℝ → ℝ} {T a b : ℝ} {Jr : RectangleFields D.Surface D.d}
  (h : IsRegularPlumbing Δ p i j l o J K₁ K₂ K₃ K₄ β σ T a b Jr)
include h

/-- **The rigid rectangles up to `β` are finitely many.** -/
theorem finite_rectangles (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) :
    {t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
        x y z v | ∀ r, HasRectangleWinding (D.w m) t.1.1 r → r ≤ (β : ℤ)}.Finite := by
  have hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b) := fun a b h =>
    (hgood a b h).toIsRegularPath.hasPositiveIndex hp hp'
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨C, htame⟩ := h.tamed G
  have hsq := Δ.hasSmallSquaresUpTo m hp hp' hij hjl hlo hJ hpos hK₁ hK₂ hK₃ hK₄ G he β
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  choose E hE using fun x y z v => Δ.exists_energy_bound_rectangleModuli_le hij.ne hjl.ne hlo.ne
    ((hij.trans hjl).trans hlo).ne h.family hP G hadm htame x y z v β
  exact Δ.finite_rectangles_of_index hij hjl hlo h.family hJ G he
    (fun x y z v => ⟨E x y z v, hE x y z v⟩) hpos h.pos
    (fun x y z v R hR μ hμ hi' q hq => Ioo_subset_Icc_self (h.band x y z v R hR μ hμ hi' q hq))
    (fun x y z v R q hR hq E' h₀ hE' hh₀ hh => hsq.converging σ Jr h.family h.regular x y z v E' q
      h₀ (fun n => ⟨R n, hq n, (hR n).1, (hR n).2⟩) hh hh₀ hE') hp hp' h.regular m x y z v

/-- **The ends of the classes of index zero up to `β`.** -/
theorem hasEndsOver {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {k : D.RectClass x y z v}
    (hk : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0)
    (hkβ : ∀ r, HasRectangleWinding (D.w m) k r → r ≤ (β : ℤ)) :
    D.HasEndsOver (he i j hij.ne).isClosedEmbedding.isEmbedding (D.indexSelection i j l o) J Jr
      K₁ K₂ K₃ K₄ k := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b) := fun a b h =>
    (hgood a b h).toIsRegularPath.hasPositiveIndex hp hp'
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨C, htame⟩ := h.tamed G
  have hsq := Δ.hasSmallSquaresUpTo m hp hp' hij hjl hlo hJ hpos hK₁ hK₂ hK₃ hK₄ G he β
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  obtain ⟨E, hE⟩ := Δ.exists_energy_bound_rectangleModuli_le hij.ne hjl.ne hlo.ne hio.ne h.family
    hP G hadm htame x y z v β
  have hwm : ∀ c r, HasRectangleWinding (D.w c) k r → r ≤ (β : ℤ) := fun c r hr =>
    hkβ r (Subsingleton.elim c m ▸ hr)
  have hlarge : ∀ S > b / 2, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z := fun S hS z hz => by
    simpa using (h.large (2 * S) (by linarith)).2 z hz
  have hsmall : ∀ t, 0 < t → t ≤ a → ∀ z, (t, z) ∈ rectangleDomain →
      Jr (t, z) = flippedFamily t K₃ K₄ z := fun t h0 ht => (h.small t h0 ht).2.2
  have hdisc : ∀ c d (hcd : c < d) (r s : D.Generator c d) (φ : D.DiscClass r s),
      IsMaslovIndex (range ∘ D.curve c) (range ∘ D.curve d) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J c d) (torus (range ∘ D.curve c))
        (torus (range ∘ D.curve d)) r.1 s.1 φ,
      TR.IsRegularDisc p (J c d) (torus (range ∘ D.curve c)) (torus (range ∘ D.curve d)) r.1 s.1
        u := fun c d hcd r s φ hφ u hu => by
    obtain ⟨-, hW, -, hhol⟩ := id hu
    exact (hgood c d hcd).regular (hgood c d hcd).path r s u ⟨hW, hhol⟩
      (D.exists_ne_of_index_one hcd.ne hφ hu)
  have hkept := isKeptByPieces_winding_le hJ hij.ne hjl.ne hlo.ne hio.ne (β : ℤ)
  have hemb := (he i j hij.ne).isClosedEmbedding.isEmbedding
  refine Δ.hasEndsOver_of_index hij hjl hlo hp hp' hJ hpos h.family G h.first h.second h.third
    h.fourth (lo := a) (TJ := b / 2) h.pos hlarge hsmall
    (fun c d f hcd hdf =>
      Δ.hasTriangleFredholm hcd.ne hdf.ne (hcd.trans hdf).ne (hJ c d) (hJ d f) (hJ c f) hp hp' T)
    (fun c d f hcd hdf => Δ.hasTriangleFredholmIndex hcd.ne hdf.ne (hcd.trans hdf).ne (hJ c d)
      (hJ d f) (hJ c f) hp hp' T)
    hK₁.1 hK₂.1 hK₃.1 hK₄.1 h.regular he hE
    (fun q h₀ => hsq.converging σ Jr h.family h.regular x y z v _ q h₀)
    (fun q => hsq.growing T (b / 2) Jr h.first h.second hlarge x y z v _ q)
    (fun q => hsq.vanishing T a Jr h.third h.fourth h.pos hsmall x y z v _ q) hk hwm
    (fun x' φ R hφ hR hs u hu q hq => ?_) (fun y' φ R hφ hR hs u hu q hq => ?_)
    (fun z' φ R hφ hR hs u hu q hq => ?_) fun v' φ R hφ hR hs u hu q hq => ?_
  · have hb := hkept.first u hu (hs.symm ▸ hwm)
    subst hs
    exact Δ.isGluedEnd_first hemb hij.ne hjl.ne hlo.ne hio.ne hP h.family.moved hp hp' hil.ne
      hjo.ne (h.frames _ _ _ _ R hb hR q hq) hR hq hφ hu (hdisc i j hij _ _ φ hφ u hu)
  · have hb := hkept.second u hu (hs.symm ▸ hwm)
    subst hs
    exact Δ.isGluedEnd_second hemb hij.ne hjl.ne hlo.ne hio.ne hP h.family.moved hp hp' hil.ne
      hjo.ne (h.frames _ _ _ _ R hb hR q hq) hR hq hφ hu (hdisc j l hjl _ _ φ hφ u hu)
  · have hb := hkept.third u hu (hs.symm ▸ hwm)
    subst hs
    exact Δ.isGluedEnd_third hemb hij.ne hjl.ne hlo.ne hio.ne hP h.family.moved hp hp' hil.ne
      hjo.ne (h.frames _ _ _ _ R hb hR q hq) hR hq hφ hu (hdisc l o hlo _ _ φ hφ u hu)
  · have hb := hkept.last u hu (hs.symm ▸ hwm)
    subst hs
    exact Δ.isGluedEnd_last hemb hij.ne hjl.ne hlo.ne hio.ne hP h.family.moved hp hp' hil.ne
      hjo.ne (h.frames _ _ _ _ R hb hR q hq) hR hq hφ hu (hdisc i o hio _ _ φ hφ u hu)

end IsRegularPlumbing

end FloerTheory.SignedRectangles

end
