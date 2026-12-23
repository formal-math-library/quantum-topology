/-
A family over rectangles plumbed at both degenerations from four families over triangles,
and its perturbations at the heights between.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFamilyExists
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.RectangleSliceRegular

/-!
# The perturbed plumbed families

Four families over triangles with common paths at their vertices have a common corner
size, so a family over rectangles is plumbed from them outside a compact interval of heights.  A
perturbation at the heights in `(a, b)` leaves it so outside a larger interval, hence tamed with
one constant, and a rectangle at a height `b` or beyond is one of the plumbed family and keeps its
regularity, which sees the family on one side of the height only.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_plumbedFamily`: the family.
* `FloerAnalysis.exists_isTamedField_extendFamily`: one constant tames a perturbation.
* `FloerAnalysis.mem_rectangleModuli_extendFamily_iff`: the rectangles outside `(a, b)`.
* `FloerAnalysis.IsRegularRectangle.extendFamily_of_le`: regularity beyond `b`.
-/

open Complex Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

section Perturbation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {σ : ℝ → ℝ}
  {J₀ : RectangleFields S d} {a b : ℝ}

/-- At a height outside `(a, b)` an extension is the given family. -/
theorem extendFamily_eq_of_height (J : PerturbedSpace V g J₀ a b) {h : ℝ} (hh : h ∉ Ioo a b)
    (w : ℂ) : extendFamily J₀ J.1 (h, w) = J₀ (h, w) :=
  extendFamily_eq_of_notMem J fun hm => hh hm.1

/-- The rectangles of an extension at a height outside `(a, b)` are those of the given family. -/
theorem mem_rectangleModuli_extendFamily_iff (J : PerturbedSpace V g J₀ a b)
    {Ta Tb Tc Td : Set (SymmetricProductSpace S d)} {x y z v : SymmetricProductSpace S d}
    {R : RectangleClass Ta Tb Tc Td x y z v}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hq : q.1 ∉ Ioo a b) :
    q ∈ rectangleModuli (extendFamily J₀ J.1) R ↔ q ∈ rectangleModuli J₀ R := by
  have e : (fun ζ => extendFamily J₀ J.1 (q.1, ζ)) = fun ζ => J₀ (q.1, ζ) :=
    funext (extendFamily_eq_of_height J hq)
  simp only [rectangleModuli, mem_ofPred_eq, e]

/-- **Regularity beyond `b`.**  A regular rectangle of the given family at a height `b` or beyond
is one of every extension. -/
theorem IsRegularRectangle.extendFamily_of_le {c₁ c₂ c₃ c₄ : Fin d → Circle → S} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hJ₀ : IsRectangleFamily V g P σ J₀) (ha : 0 < a)
    (hcoef : HasRectangleCoefficients c₁ c₂ c₃ c₄ V g P ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
    (J : PerturbedSpace V g J₀ a b)
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hq : b ≤ q.1)
    (hreg : IsRegularRectangle c₁ c₂ c₃ c₄ p J₀ q) :
    IsRegularRectangle c₁ c₂ c₃ c₄ p (extendFamily J₀ J.1) q := by
  refine hreg.congr_heights hp hp' hJ₀.moved (isRectangleFamily_extendFamily hJ₀ ha J).moved hcoef
    (s := 1)
    fun t ht w => extendFamily_eq_of_height J (fun hm => ?_) w
  rw [one_mul, sub_nonneg] at ht
  exact (hm.2.trans_le (hq.trans ht)).false

variable [CompactSpace S]
  {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {c₁ c₂ c₃ c₄ : Fin d → Set S} {B : Set S}
  {Jac Jbe : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {F₁ F₂ F₃ F₄ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **One constant tames a perturbation** of a family plumbed at both ends. -/
theorem exists_isTamedField_extendFamily
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (I * v) (I * w) = g.inner p v w)
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hVo : IsOpen V) (hJ₀ : IsRectangleFamily V g P σ J₀)
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k))
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac)
    (hbe : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbe)
    (h₁ : IsTriangleFamily c₁ c₂ c₃ B V g (P 0) (P 1) Jac T F₁)
    (h₂ : IsTriangleFamily c₁ c₃ c₄ B V g Jac (P 2) (P 3) T F₂)
    (h₃ : IsTriangleFamily c₂ c₃ c₄ B V g (P 1) (P 2) Jbe T F₃)
    (h₄ : IsTriangleFamily c₁ c₂ c₄ B V g (P 0) Jbe (P 3) T F₄) {lo hi : ℝ} (hlo : 0 < lo)
    (hhi : 2 * T < hi)
    (hsmall : ∀ h, 0 < h → h ≤ lo → T < dualModulus (h / 2) ∧
      ∀ z, (h, z) ∈ rectangleDomain → J₀ (h, z) = flippedFamily h F₃ F₄ z)
    (hlarge : ∀ h, hi ≤ h → ∀ z, (h, z) ∈ rectangleDomain →
      J₀ (h, z) = rectangleFamily (h / 2) F₁ F₂ z)
    (ha : 0 < a) (J : PerturbedSpace V g J₀ a b) :
    ∃ C : ℝ≥0, ∀ q ∈ rectangleDomain, IsTamedField g G V C (extendFamily J₀ J.1 q) := by
  refine exists_isTamedField_rectangleFamily hV hg (isRectangleFamily_extendFamily hJ₀ ha J) hP
    hVo hac hbe (hP 0) (hP 1) (hP 2) (hP 3) h₁ h₂ h₃ h₄ (lt_min hlo ha)
    (hhi.trans_le (le_max_left hi b)) (fun h h0 hh => ?_) fun h hh z hz => ?_
  · obtain ⟨hT, he⟩ := hsmall h h0 (hh.trans (min_le_left _ _))
    exact ⟨hT, fun z hz => (extendFamily_eq_of_height J
      (fun hm => ((hh.trans (min_le_right _ _)).trans_lt hm.1).false) z).trans (he z hz)⟩
  · exact (extendFamily_eq_of_height J
      (fun hm => (hm.2.trans_le ((le_max_right hi b).trans hh)).false) z).trans
        (hlarge h ((le_max_left hi b).trans hh) z hz)

end Perturbation

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {J : Fin N → Fin N → D.PathOn}

/-- **The plumbed family** of four families over triangles: one corner size, and a family
over rectangles plumbed from them at large and at small heights. -/
theorem exists_plumbedFamily
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    {K₁ K₂ K₃ K₄ : D.FamilyOn}
    (h₁ : ∃ T, 1 ≤ T ∧ IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
    (h₂ : ∃ T, 1 ≤ T ∧ IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
    (h₃ : ∃ T, 1 ≤ T ∧ IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
    (h₄ : ∃ T, 1 ≤ T ∧ IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄) :
    ∃ T, 1 ≤ T ∧
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁ ∧
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
        Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂ ∧
      IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
        Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃ ∧
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
        Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄ ∧
      ∃ (J₀ : RectangleFields D.Surface D.d) (σ : ℝ → ℝ) (lo hi : ℝ),
        0 < lo ∧ lo ≤ hi ∧ 2 * T < hi ∧
        IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ J₀ ∧
        (∀ h, 0 < h → h ≤ lo → T < dualModulus (h / 2) ∧
          σ h = Real.cosh (π * h) / Real.sinh (π * h) ∧
          ∀ z, (h, z) ∈ rectangleDomain → J₀ (h, z) = flippedFamily h K₃ K₄ z) ∧
        ∀ h, hi ≤ h → σ h = 0 ∧
          ∀ z, (h, z) ∈ rectangleDomain → J₀ (h, z) = rectangleFamily (h / 2) K₁ K₂ z := by
  obtain ⟨T₁, hT₁, f₁⟩ := h₁
  obtain ⟨T₂, -, f₂⟩ := h₂
  obtain ⟨T₃, -, f₃⟩ := h₃
  obtain ⟨T₄, -, f₄⟩ := h₄
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  set T := max (max T₁ T₂) (max T₃ T₄)
  have hT : 1 ≤ T := hT₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  have g₁ := f₁.mono (T' := T) ((le_max_left _ _).trans (le_max_left _ _))
  have g₂ := f₂.mono (T' := T) ((le_max_right _ _).trans (le_max_left _ _))
  have g₃ := f₃.mono (T' := T) ((le_max_left _ _).trans (le_max_right _ _))
  have g₄ := f₄.mono (T' := T) ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨T, hT, g₁, g₂, g₃, g₄, exists_rectangleFamily hdiag hg hT (hJ i j) (hJ j l) (hJ l o)
    (hJ i o) g₁ g₂ g₃ g₄⟩

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis
