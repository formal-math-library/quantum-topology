/-
The two orientations of a generator and the signs of the trajectories that end there.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.DeterminantLines

/-!
# The other orientation of a generator

Orientation data contain an element of a two-element set for each generator.  With the other element
for one generator, the trajectories that come there from the others have the opposite signs.

## Main results

* `InstantonFloer.Admissible.OrientationData.IsFrameSign.reverse`: the signs with the other
  orientation of the end.
* `InstantonFloer.Admissible.OrientationData.exists_reversed`: data with one orientation reversed.
-/

open scoped Manifold ContDiff
open InstantonWeb FurtherProofs.InstantonKnot.Official
open FloerAnalysis.Orientation
open InstantonFloer.Admissible.DetOrientation
open SingularInstanton (Border relSign relSign_comm)

noncomputable section

namespace InstantonFloer.Admissible

/-- Two further unknowns and equations of the second of two joined framings do not change the
orientation. -/
theorem relSign_append_stabilise {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {b c : Border U T}
    (h0 : (fun _ => (0 : ℝ)) ∈ Q0) (h : (c.append b).IsFraming D U0 T0 Q0) :
    (c.append (stabilise b 2)).IsFraming D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0 (c.append b) (c.append (stabilise b 2)) = 1 := by
  obtain ⟨h1, e1⟩ := relSign_append_comm hD h
  have h2 := isFraming_stabilise_append h0 h1 2
  obtain ⟨h3, e3⟩ := relSign_append_comm hD h2
  refine ⟨h3, ?_⟩
  obtain ⟨hm, hn⟩ := stabilise_level b 2
  rw [relSign_comm hD, ← relSign_trans hD h3 h2 h, ← relSign_trans hD h2 h1 h, e1,
    relSign_stabilise_append hD h0 h1 2, e3, hm, hn, ← pow_add, ← pow_add]
  exact Even.neg_one_pow ⟨c.m * b.m + c.n * b.n + 2 * (c.m + c.n), by ring⟩

/-- Transport carries further unknowns and equations along. -/
theorem transport_stabilise {U T : Type*} [AddCommGroup T] {e : T → T} (he : e 0 = 0)
    (e' : U → U) (b : Border U T) (k : ℕ) :
    (stabilise b k).transport e e' = stabilise (b.transport e e') k :=
  (transport_append e e' b _).trans
    (congrArg (fun v => (b.transport e e').append ⟨k, k, fun _ => v, 0, 1⟩) he)

/-- An equation that is reversed before two transports is reversed after them. -/
theorem exists_append_transport_negRow {U T : Type*} (c b : Border U T) (i : Fin b.n)
    (e e₁ : T → T) (e' e₁' : U → U) :
    ∃ k, c.append (((b.negRow i).transport e e').transport e₁ e₁') =
      (c.append ((b.transport e e').transport e₁ e₁')).negRow k := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  exact ⟨_, Border.append_negRow c ⟨m, n, fun j => e₁ (e (ψ j)), fun u => Q (e' (e₁' u)), N⟩ i⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Two further unknowns and equations in the second part of the second border do not change the
sign of the transport. -/
private theorem isTransportSign_append_stabilise {A : BifoldAtlas 3 I M (∅ : Set M)}
    {P : BifoldBundle A} {D : ℝ → ℝ → FramePairPath A → FramePairPath A}
    {b c e : ℝ → Border (FramePairPath A) (FramePairPath A)} {s : ℤ} (hs : s ≠ 0)
    (h : IsTransportSign P D b (fun T => (c T).append (e T)) s) :
    IsTransportSign P D b (fun T => (c T).append (stabilise (e T) 2)) s := by
  refine h.mono fun ε h => h.mono fun T h => ?_
  obtain ⟨⟨U0, hU, hl⟩, T0, hT⟩ := h.1 1 ⟨zero_le_one, le_rfl⟩
  rw [classBorder_append, ← hU, ← hT] at h ⊢
  rw [classBorder_stabilise]
  have hb := (h.isFraming hs).2
  obtain ⟨h1, h2⟩ := relSign_append_stabilise hl zero_mem_classForms hb
  have h3 := transportSign_change_right hl hb h1 h
  rwa [h2, mul_one] at h3

variable [IsManifold I ∞ M] [I.Boundaryless] {o : Manifold.Orientation I M} {w : Set M}
  {a : FloerData o w}

namespace OrientationData

variable {d : OrientationData a} {x y : a.CriticalClass} {B : ℝ → FrameOneForm a.atlas} {σ : ℤ}

/-- **The other orientation of the end** of a trajectory reverses the signs of the bases of the
tangent space. -/
theorem IsFrameSign.reverse {s : ∀ x, DetOrientation (d.representative x).1.1.bundle
      (endOperator d.field a.perturbation (d.representative x).1.1.spin
        (d.representative x).1.1.form)}
    (hx : s x = d.orientation x) (hy : s y ≠ d.orientation y) {k : ℕ}
    {v : Fin k → FramePairPath a.atlas} (h : d.IsFrameSign x y B v σ) :
    (⟨d.field, d.representative, s⟩ : OrientationData a).IsFrameSign x y B v (-σ) := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨p, hp, hσ, τ, β, hτ, hB, b, f, g, c, hb, hm, hf, hg, hc, ht⟩ := h
  obtain ⟨K, hK⟩ := exists_isSlidingFamily (I := I) a.isOriented (fun i => (a.isPositive i).1)
    d.field a.perturbation (d.rep y).spin (d.rep y).isConnection
  have e := switchedOperator_zero_zero d.field a.perturbation (d.rep y).spin (α := (d.rep y).form)
  have hl := e ▸ hK.eventually_isLinearOn 0 0
  obtain ⟨g', hg'⟩ := exists_isGivenBy (s y)
  obtain ⟨-, hn⟩ := stabilise_level g 2
  have hi : g.n < (stabilise g 2).n := by omega
  have h1 := (hg.1.stabilise hl 2).negRow ⟨g.n, hi⟩
  have h2 : HasRelSign (d.rep y).bundle (endOperator d.field a.perturbation (d.rep y).spin
      (d.rep y).form) ((stabilise g 2).negRow ⟨g.n, hi⟩) g' 1 := by
    obtain ⟨r, hr, h2⟩ := hK.exists_hasRelSign 0 0 (e ▸ hg.1) (e ▸ hg'.1)
    rw [e] at h2
    obtain rfl | rfl := Int.isUnit_iff.1 hr
    · exact absurd (hg'.eq ((isGivenBy_iff hl hg).2 ⟨hg'.1, h2⟩)) hy
    · exact ((hg.1.hasRelSign_stabilise hl 2).negRow hl ⟨g.n, hi⟩).mul hl h1 hg.1 hg'.1 h2
  have h0 : conjugate τ 0 = 0 := funext fun t => Prod.ext (funext fun i => funext fun x => by
    simp [conjugate]) (funext fun i => funext fun x => funext fun μ => by simp [conjugate])
  have hs (T : ℝ) (e : FramePairPath a.atlas → FramePairPath a.atlas) :
      stabilise ((g.transport (conjugate τ) e).transport (shift T) (shift (-T))) 2 =
        ((stabilise g 2).transport (conjugate τ) e).transport (shift T) (shift (-T)) :=
    (transport_stabilise rfl _ _ 2).symm.trans
      (congrArg (Border.transport (shift T) (shift (-T))) (transport_stabilise h0 e g 2).symm)
  have h3 := isTransportSign_append_stabilise hσ.ne_zero ht
  simp only [hs] at h3
  choose k hk using fun T : ℝ => exists_append_transport_negRow (c.transport (shift (-T)) (shift T))
    (stabilise g 2) ⟨g.n, hi⟩ (conjugate τ) (shift T) (conjugate fun i r => star (τ i r))
    (shift (-T))
  exact ⟨p, hp, hσ.neg, τ, β, hτ, hB, b, f, (stabilise g 2).negRow ⟨g.n, hi⟩, c, hb, hm,
    (congrArg (IsGivenBy · f) hx).mpr hf, (isGivenBy_iff hl hg').2 ⟨h1, h2.symm hl⟩, hc,
    (congrArg (IsTransportSign _ _ _ · (-σ)) (funext hk)).mpr (h3.negRow_right k)⟩

/-- **One orientation reversed**: the trajectories that end there from the other generators have the
opposite signs. -/
theorem exists_reversed (d : OrientationData a) (y : a.CriticalClass) :
    ∃ d' : OrientationData a, d'.field = d.field ∧ d'.representative = d.representative ∧
      ∀ x ≠ y, (∀ k, d'.trajectories x y k = d.trajectories x y k) ∧
        ∀ B σ, d'.IsTrajectorySign x y B σ ↔ d.IsTrajectorySign x y B (-σ) := by
  classical
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨s, hs, -⟩ := (Nat.card_eq_two_iff' (d.orientation y)).1
    (card_detOrientation_endOperator (I := I) a.isOriented (fun i => (a.isPositive i).1) d.field
      a.perturbation (d.rep y).spin (d.rep y).isConnection)
  have hy : Function.update d.orientation y s y ≠ d.orientation y :=
    (Function.update_self ..).trans_ne hs
  refine ⟨⟨d.field, d.representative, Function.update d.orientation y s⟩, rfl, rfl, fun x hx =>
    ⟨fun k => rfl, fun B σ => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · exact ⟨h.1, IsFrameSign.reverse
      (d := ⟨d.field, d.representative, Function.update d.orientation y s⟩) (s := d.orientation)
        (Function.update_of_ne hx ..).symm hy.symm h.2⟩
  · exact ⟨h.1, neg_neg σ ▸ h.2.reverse (Function.update_of_ne hx ..) hy⟩

end OrientationData

end InstantonFloer.Admissible
