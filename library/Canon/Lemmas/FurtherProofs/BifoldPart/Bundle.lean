/-
The part of a bundle over an open set of a bifold without singular points.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.Atlas

/-!
# Bundles over open parts of a bifold

Over an open set without singular points a bifold bundle with its connections, one-forms and lifts
is one over a manifold.

## Main definitions

* `FurtherProofs.BifoldPart.bundle`: the restriction of a bundle.
* `FurtherProofs.BifoldPart.oneForm`: the restriction of the components of a one-form.

## Main results

* `FurtherProofs.BifoldPart.isConnection_oneForm`, `FurtherProofs.BifoldPart.isOneForm_oneForm`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb TopologicalSpace
open InstantonWeb.FlatModel (mem_signGroup_empty star_zero_end)

noncomputable section

namespace FurtherProofs.BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {O : Opens M}
  (hO : Disjoint (O : Set M) S)

/-- **The restriction of a bundle** to an open part without singular points. -/
def bundle (P : BifoldBundle A) : BifoldBundle (atlas A O hO) where
  transition p q := P.transition p.index q.index
  isRotation p q x y hx hy h := P.isRotation _ _ x y (p.isRegularPoint hx.1) (q.isRegularPoint hy.1)
    (chart_eq_of_atlas hx.1 hy.1 h)
  transition_self p x hx := P.transition_self _ x (p.isRegularPoint hx.1)
  transition_comp p q r x y z hx hy hz h h' := P.transition_comp _ _ _ x y z
    (p.isRegularPoint hx.1) (q.isRegularPoint hy.1) (r.isRegularPoint hz.1)
    (chart_eq_of_atlas hx.1 hy.1 h) (chart_eq_of_atlas hy.1 hz.1 h')
  exists_extension p q U ψ h := by
    obtain ⟨k, hk, h1⟩ := P.exists_extension _ _ U ψ (isLift_of_atlas hO h)
    exact ⟨k, hk, fun r hr _ => h1 r hr (p.isRegularPoint (h.2.1 hr)).2⟩
  nontrivial_action p x hx s hs h := (h (mem_signGroup_empty.1 hs)).elim

variable (A O) in
/-- The restriction of the components of a one-form. -/
def oneForm (b : FrameOneForm A) : FrameOneForm (atlas A O hO) :=
  fun p : Piece A O => p.domain.indicator (b p.index)

theorem oneForm_apply (b : FrameOneForm A) {p : Piece A O} {x : Coord n} (hx : x ∈ p.domain) :
    oneForm A O hO b p x = b p.index x :=
  indicator_of_mem hx _

theorem oneForm_add (b c : FrameOneForm A) :
    oneForm A O hO (b + c) = oneForm A O hO b + oneForm A O hO c :=
  funext fun _ => indicator_add _ _ _

theorem oneForm_smul (s : ℝ) (b : FrameOneForm A) :
    oneForm A O hO (s • b) = s • oneForm A O hO b :=
  funext fun p : Piece A O => indicator_const_smul p.domain s (b p.index)

private theorem contDiffOn_oneForm {b : FrameOneForm A}
    (hb : ∀ i μ, ContDiffOn ℝ ∞ (fun x => b i x μ) (A.domain i)) (p : Piece A O) (μ : Fin n) :
    ContDiffOn ℝ ∞ (fun x => oneForm A O hO b p x μ) p.domain :=
  ((hb p.index μ).mono fun _ hx => (p.isRegularPoint hx).1).congr fun _ hx => by
    rw [oneForm_apply hO b hx]

private theorem star_oneForm {b : FrameOneForm A} (hb : ∀ i x μ, star (b i x μ) = -b i x μ)
    (p : Piece A O) (x : Coord n) (μ : Fin n) :
    star (oneForm A O hO b p x μ) = -oneForm A O hO b p x μ := by
  by_cases hx : x ∈ p.domain
  · rw [oneForm_apply hO b hx, hb]
  · have h : oneForm A O hO b p x = 0 := indicator_of_notMem hx _
    rw [h, Pi.zero_apply, neg_zero]
    exact star_zero_end

/-- **The restriction of a connection.** -/
theorem isConnection_oneForm {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B) :
    (bundle hO P).IsConnection (oneForm A O hO B) := by
  refine ⟨contDiffOn_oneForm hO hB.1, fun p x hx => indicator_of_notMem hx _,
    star_oneForm hO hB.2.2.1, fun p q U ψ h r hr _ μ => ?_⟩
  rw [oneForm_apply hO B (h.2.1 hr), oneForm_apply hO B (h.2.2.1 hr)]
  exact hB.2.2.2 _ _ U ψ (isLift_of_atlas hO h) r hr (p.isRegularPoint (h.2.1 hr)).2 μ

/-- **The restriction of a one-form.** -/
theorem isOneForm_oneForm {P : BifoldBundle A} {b : FrameOneForm A} (hb : P.IsOneForm b) :
    (bundle hO P).IsOneForm (oneForm A O hO b) := by
  refine ⟨contDiffOn_oneForm hO hb.1, fun p x hx => indicator_of_notMem hx _,
    star_oneForm hO hb.2.2.1, fun p q U ψ h r hr _ μ => ?_⟩
  rw [oneForm_apply hO b (h.2.1 hr), oneForm_apply hO b (h.2.2.1 hr)]
  exact hb.2.2.2 _ _ U ψ (isLift_of_atlas hO h) r hr (p.isRegularPoint (h.2.1 hr)).2 μ

end FurtherProofs.BifoldPart
