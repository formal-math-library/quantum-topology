/-
The classes of curves of a surface in the classical limit.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.CurveFamily
import Canon.Lemmas.FurtherTheory.RogerYang.Curves

/-!
# The class of a multicurve

A generalized multicurve on a surface with punctures is a union of immersed loops and of arcs that
end at the punctures.  If links over the same curves have one class in the classical limit, as on a
punctured surface, then a multicurve has a class there: the class of every link with vertical
framing over it.  Regular isotopies keep this class.

## Main definitions

* `FurtherTheory.RogerYang.Multicurve V`: generalized multicurves.
* `FurtherTheory.RogerYang.Multicurve.link`: a link over a multicurve.
* `FurtherTheory.RogerYang.ForgetsHeights o R w`: links over the same curves have one class.

## Main results

* `FurtherTheory.RogerYang.ForgetsHeights.mk_eq`: a link has the class of its projection.
* `FurtherTheory.RogerYang.ForgetsHeights.mk_link_eq_of_family`: regular isotopies keep the class.
* `FurtherTheory.RogerYang.forgetsHeights_of_span`: the hypothesis on punctured surfaces.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.RogerYang

noncomputable section

universe v

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- A generalized multicurve on the surface `Sbar` with the punctures `V`: `n` immersed loops that
miss the punctures and `m` immersed arcs that meet them exactly at their ends.  The curves may meet
each other and themselves in finitely many points. -/
structure Multicurve (V : Set Sbar) where
  (n m : ℕ)
  curve : Fin n ⊕ Fin m → ℝ → Sbar
  isShadow : IsShadow V curve
  finite : (multiplePoints curve).Finite

/-- A link with vertical framing over the multicurve. -/
def Multicurve.link (γ : Multicurve V) : Link V :=
  (γ.isShadow.exists_isLift γ.finite).choose_spec.choose_spec.link γ.isShadow

/-- Links over the same curves have one class in the classical limit, at whatever heights the
strands run.  This holds on punctured surfaces. -/
def ForgetsHeights (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (w : V → Rˣ) :
    Prop :=
  ∀ L L' : Link V, HaveSameCurves V (LinkClass.mk L) (LinkClass.mk L') →
    ClassicalLimit.mk o R w L = ClassicalLimit.mk o R w L'

variable {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R] {w : V → Rˣ}

/-- **A link with vertical framing has the class of its projection.** -/
theorem ForgetsHeights.mk_eq (hw : ForgetsHeights o R w) (γ : Multicurve V) {L : Link V}
    {c : Fin γ.n → ℝ × ℝ → Sbar × ℝ} {a : Fin γ.m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a)
    (e : L.1 = bandSystemSet c a) (hc : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = γ.curve (.inl i) s)
    (ha : ∀ j, ∀ q ∈ bandRect, (a j q).1 = γ.curve (.inr j) q.1) :
    ClassicalLimit.mk o R w L = ClassicalLimit.mk o R w γ.link :=
  let h' := (γ.isShadow.exists_isLift γ.finite).choose_spec.choose_spec
  hw _ _ ⟨_, _, γ.n, γ.m, c, loopBands γ.curve _ _, a, arcBands γ.curve _ _, rfl, rfl,
    h, e, h'.isLinkParam γ.isShadow, rfl, fun i s t ht => ⟨hc i s t ht, rfl⟩,
    fun j q hq => ⟨ha j q hq, rfl⟩⟩

/-- The class of a multicurve does not depend on the heights of the link over it. -/
theorem ForgetsHeights.mk_link (hw : ForgetsHeights o R w) (γ : Multicurve V)
    {H : Fin γ.n ⊕ Fin γ.m → ℝ → ℝ} {r : ℝ} (h : IsLift γ.curve H r) :
    ClassicalLimit.mk o R w (h.link γ.isShadow) = ClassicalLimit.mk o R w γ.link :=
  hw.mk_eq γ (h.isLinkParam γ.isShadow) rfl (fun _ _ _ _ => rfl) fun _ _ _ => rfl

/-- The multicurves of a regular isotopy. -/
def IsCurveFamily.multicurve {n m : ℕ} {K : ℝ → Fin n ⊕ Fin m → ℝ → Sbar}
    (hK : IsCurveFamily V K) (u : Icc (0 : ℝ) 1) : Multicurve V :=
  ⟨n, m, K u, hK.isShadow u u.2, hK.finite u u.2⟩

/-- **Regular isotopies keep the class of a multicurve.** -/
theorem ForgetsHeights.mk_link_eq_of_family (hw : ForgetsHeights o R w) {n m : ℕ}
    {K : ℝ → Fin n ⊕ Fin m → ℝ → Sbar} (hK : IsCurveFamily V K) (u u' : Icc (0 : ℝ) 1) :
    ClassicalLimit.mk o R w (hK.multicurve u).link =
      ClassicalLimit.mk o R w (hK.multicurve u').link := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun u => ClassicalLimit.mk o R w (hK.multicurve u).link)
    (IsLocallyConstant.iff_eventually_eq _ |>.2 fun u₀ => ?_) u u'
  obtain ⟨H, r, h⟩ := (hK.isShadow u₀ u₀.2).exists_isLift (hK.finite u₀ u₀.2)
  have h1 := (eventually_nhds_subtype_iff (Icc (0 : ℝ) 1) u₀ _).2 (hK.eventually_mk_eq u₀.2 h)
  filter_upwards [h1] with u ⟨hu, h', e⟩
  rw [← hw.mk_link (hK.multicurve u) h', ← hw.mk_link (hK.multicurve u₀) h, ClassicalLimit.mk,
    ClassicalLimit.mk]
  exact e ▸ rfl

/-- On a punctured surface with a hyperbolic structure whose reduced links span over `ℤ[v^±]`,
links over the same curves have one class. -/
theorem forgetsHeights_of_span {Sbar : Type v} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n)
    {w : ↥(range (Subtype.val : U → Sbar))ᶜ →
      (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
    (hw : ∀ v, (w v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (Span.reducedSet (Subtype.val : U → Sbar) o _ 1 w) = ⊤)
    (u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ) : ForgetsHeights o R u := by
  have hmk : ∀ {L L' : Link (range (Subtype.val : U → Sbar))ᶜ}, LinkClass.mk L = LinkClass.mk L' →
      ClassicalLimit.mk o R u L = ClassicalLimit.mk o R u L' := fun h => by
    rw [ClassicalLimit.mk, h, ClassicalLimit.mk]
  rintro L₁ L₂ ⟨L, L', p, q, c, c', a, a', h₁, h₂, h, e, h', e', hc, ha⟩
  rw [hmk h₁, hmk h₂]
  exact mk_eq_of_projection_of_span o hU hn hgn hw hspan u h e h' e' hc ha

end FurtherTheory.RogerYang
