/-
Cylinder functions of loops that avoid a knot.
-/
import Canon.Lemmas.GaugeAnalysis.WebGradientExists
import Canon.Lemmas.GaugeAnalysis.WebValue

/-!
# Lifts over smaller sets

The cylinder functions whose loops lie off the curve `w` and off a set `K` are those of the larger
set `w ∪ K`, computed in the restriction of the lift.  So what is proved for all curves holds for
perturbations whose loops avoid `K`.

## Main definitions

* `FurtherProofs.InstantonKnot.Avoids D K`: the solid tori of the datum `D` avoid `K`.
* `FurtherProofs.InstantonKnot.restrictLift`: a lift over a smaller set.
* `FurtherProofs.InstantonKnot.forgetCurve`: data off `w ∪ K` as data off `w`.

## Main results

* `FurtherProofs.InstantonKnot.eval_forgetCurve`: the cylinder functions agree.
* `FurtherProofs.InstantonKnot.gradient_forgetCurves`: so do the gradients of perturbations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w K R R' : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- The solid tori of the datum avoid the set `K`. -/
def Avoids (D : CylinderDatum A U w) (K : Set M) : Prop := ∀ k t y, ‖y‖ ≤ 1 → D.q k t y ∉ K

/-- Data off a larger set. -/
def forgetCurve (D : CylinderDatum A U (w ∪ K)) : CylinderDatum A U w :=
  { D with
    marked_q := fun k t y hk hy => ⟨(D.marked_q k t y hk hy).1, fun h =>
      (D.marked_q k t y hk hy).2 (.inl h)⟩ }

/-- Data that avoid a set. -/
theorem exists_forgetCurve_eq {D : CylinderDatum A U w} (hD : Avoids D K) :
    ∃ D' : CylinderDatum A U (w ∪ K), forgetCurve D' = D :=
  ⟨{ D with
    marked_q := fun k t y hk hy => ⟨(D.marked_q k t y hk hy).1, fun h =>
      h.elim (D.marked_q k t y hk hy).2 (hD k t y hy)⟩ }, rfl⟩

/-- Data all of whose holonomies are taken in the lift avoid the larger set. -/
theorem avoids_forgetCurve {D : CylinderDatum A U (w ∪ K)} (hD : ∀ k, D.marked k = true) :
    Avoids (forgetCurve D) K := fun k t y hy h => (D.marked_q k t y (hD k) hy).2 (.inr h)

section Lift

variable (L : SpinLift P R) (R')

open Classical in
/-- The piece of the lift from which a piece of its restriction comes. -/
def originalPiece (p : A.Index × Set (Coord n)) : A.Index × Set (Coord n) :=
  if h : ∃ V, (p.1, V) ∈ L.pieces ∧ p.2 = V ∩ A.chart p.1 ⁻¹' R' then (p.1, h.choose) else p

variable {L R'}

theorem originalPiece_spec {p : A.Index × Set (Coord n)}
    (hp : ∃ V, (p.1, V) ∈ L.pieces ∧ p.2 = V ∩ A.chart p.1 ⁻¹' R') :
    ∃ V, originalPiece R' L p = (p.1, V) ∧ (p.1, V) ∈ L.pieces ∧ p.2 = V ∩ A.chart p.1 ⁻¹' R' :=
  ⟨hp.choose, dif_pos hp, hp.choose_spec⟩

variable (L) in
/-- The restriction of a lift to a smaller open set. -/
def restrictLift (hR' : IsOpen R') (h : R' ⊆ R) : SpinLift P R' where
  pieces := {p | ∃ V, (p.1, V) ∈ L.pieces ∧ p.2 = V ∩ A.chart p.1 ⁻¹' R'}
  isOpen_piece := by
    rintro ⟨i, W⟩ ⟨V, hV, h : W = V ∩ A.chart i ⁻¹' R'⟩
    obtain ⟨ho, hV⟩ := L.isOpen_piece _ hV
    rw [h]
    exact ⟨((A.continuousOn_chart i).mono fun x hx => (hV x hx).1.1).isOpen_inter_preimage ho hR',
      fun x hx => ⟨(hV x hx.1).1, hx.2⟩⟩
  exists_piece m hm := by
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m (h hm)
    exact ⟨(p.1, p.2 ∩ A.chart p.1 ⁻¹' R'), ⟨p.2, hp, rfl⟩, x, ⟨hx, hm⟩, rfl⟩
  lift p q := L.lift (originalPiece R' L p) (originalPiece R' L q)
  liftsRotation p hp q hq x hx y hy hxy := by
    obtain ⟨V, hpV, hV, hpV'⟩ := originalPiece_spec hp
    obtain ⟨W, hqW, hW, hqW'⟩ := originalPiece_spec hq
    rw [hpV, hqW]
    exact L.liftsRotation _ hV _ hW x (hpV' ▸ hx).1 y (hqW' ▸ hy).1 hxy
  lift_comp p hp q hq o ho x hx y hy z hz hxy hyz := by
    obtain ⟨V, hpV, hV, hpV'⟩ := originalPiece_spec hp
    obtain ⟨W, hqW, hW, hqW'⟩ := originalPiece_spec hq
    obtain ⟨X, hoX, hX, hoX'⟩ := originalPiece_spec ho
    rw [hpV, hqW, hoX]
    exact L.lift_comp _ hV _ hW _ hX x (hpV' ▸ hx).1 y (hqW' ▸ hy).1 z (hoX' ▸ hz).1 hxy hyz
  continuousOn_lift p hp q hq W ψ hψ := by
    obtain ⟨V, hpV, hV, hpV'⟩ := originalPiece_spec hp
    obtain ⟨X, hqX, hX, hqX'⟩ := originalPiece_spec hq
    rw [hpV, hqX]
    exact (L.continuousOn_lift _ hV _ hX W ψ hψ).mono fun r hr =>
      ⟨⟨hr.1.1, (hpV' ▸ hr.1.2).1⟩, (hqX' ▸ hr.2).1⟩

/-- Holonomy in the restriction of a lift. -/
theorem isSpinHolonomy_restrictLift {hR' : IsOpen R'} {h : R' ⊆ R} {B : FrameOneForm A} {c : ℝ → M}
    {p : A.Index × Set (Coord n)} {x : Coord n} {v : ℍ[ℝ]}
    (hv : IsSpinHolonomy L B c (originalPiece R' L p) x v) :
    IsSpinHolonomy (restrictLift L hR' h) B c p x v := by
  obtain ⟨u, h0, h1, hu, hd⟩ := hv
  refine ⟨fun t q => u t (originalPiece R' L q), h0, h1,
    fun t ht q hq o ho y hy z hz hyt hzt => ?_, fun a b q γ hq ha hb hγ hc => ?_⟩
  · obtain ⟨V, hqV, hV, hqV'⟩ := originalPiece_spec hq
    obtain ⟨W, hoW, hW, hoW'⟩ := originalPiece_spec ho
    show u t (originalPiece R' L o) z = L.lift _ _ y z * u t (originalPiece R' L q) y
    rw [hqV, hoW]
    exact hu t ht _ hV _ hW y (hqV' ▸ hy).1 z (hoW' ▸ hz).1 hyt hzt
  · obtain ⟨V, hqV, hV, hqV'⟩ := originalPiece_spec hq
    show ContinuousOn (fun s => u s (originalPiece R' L q) (γ s)) _ ∧ ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => u s (originalPiece R' L q) (γ s))
        (_ * u t (originalPiece R' L q) (γ t)) t
    rw [hqV]
    exact hd a b _ γ hV ha hb hγ fun t ht => ⟨(hqV' ▸ (hc t ht).1).1, (hc t ht).2⟩

end Lift

variable [IsManifold I ∞ M] {L : SpinLift P (U \ (S ∪ w))} {B : FrameOneForm A}
  (hR' : IsOpen (U \ (S ∪ (w ∪ K))))

/-- The lift off a larger set. -/
abbrev smallerLift (L : SpinLift P (U \ (S ∪ w))) (hR' : IsOpen (U \ (S ∪ (w ∪ K)))) :
    SpinLift P (U \ (S ∪ (w ∪ K))) :=
  restrictLift L hR' (sdiff_subset_sdiff_right (union_subset_union_right S subset_union_left))

/-- The value of a datum off a larger set. -/
theorem value_forgetCurve (D : CylinderDatum A U (w ∪ K)) (hB : P.IsConnection B)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    (forgetCurve D).value L B y = D.value (smallerLift L hR') B y := by
  by_cases hm : ∃ k, D.marked k = true
  · obtain ⟨k₀, hk₀⟩ := id hm
    obtain ⟨p, x, hx, hp, hc⟩ := GaugeAnalysis.exists_baseFrame D (smallerLift L hR') hy k₀
    obtain ⟨hp, hxp⟩ := hp hm
    obtain ⟨V, hpV, hV, hpV'⟩ := originalPiece_spec hp
    choose v hv using fun k => GaugeAnalysis.exists_isHolonomy D hB k hy hx (hc k)
    have hg : ∀ k, ∃ g, (D.marked k = true → IsSpinHolonomy L B (fun t => D.q k t y) (p.1, V) x g) ∧
        (D.marked k = false → g = 1) := fun k => by
      cases h : D.marked k
      · exact ⟨1, by simp, fun _ => rfl⟩
      · obtain ⟨g, hg⟩ := GaugeAnalysis.exists_isSpinHolonomy (forgetCurve D) L hB h hy hV
          (hpV' ▸ hxp).1 (hc k)
        exact ⟨g, fun _ => hg, by simp⟩
    choose g hg using hg
    exact (GaugeAnalysis.value_eq_of_isValue (forgetCurve D) L hB hy ⟨(p.1, V), x, g, v, hx,
      fun _ => ⟨hV, (hpV' ▸ hxp).1⟩, fun k => ⟨hc k, hv k, hg k⟩, rfl⟩).trans
        (GaugeAnalysis.value_eq_of_isValue D _ hB hy ⟨p, x, g, v, hx, fun _ => ⟨hp, hxp⟩,
          fun k => ⟨hc k, hv k, fun h => isSpinHolonomy_restrictLift (hpV ▸ (hg k).1 h),
            (hg k).2⟩, rfl⟩).symm
  · have h : ∀ v, (forgetCurve D).IsValue L B y v ↔ D.IsValue (smallerLift L hR') B y v := fun v =>
      ⟨fun ⟨p, x, g, R, hx, _, hk, hv⟩ => ⟨p, x, g, R, hx, fun h => absurd h hm, fun k =>
        ⟨(hk k).1, (hk k).2.1, fun h => absurd ⟨k, h⟩ hm, (hk k).2.2.2⟩, hv⟩,
        fun ⟨p, x, g, R, hx, _, hk, hv⟩ => ⟨p, x, g, R, hx, fun h => absurd h hm, fun k =>
          ⟨(hk k).1, (hk k).2.1, fun h => absurd ⟨k, h⟩ hm, (hk k).2.2.2⟩, hv⟩⟩
    exact congrArg (fun p : ℝ → Prop => open Classical in if h : ∃! v, p v then h.choose else 0)
      (funext fun v => propext (h v))

/-- **The cylinder function of a datum off a larger set.** -/
theorem eval_forgetCurve (D : CylinderDatum A U (w ∪ K)) (hB : P.IsConnection B) :
    (forgetCurve D).eval L B = D.eval (smallerLift L hR') B := by
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ 1
  · exact congrArg (· * D.μ y) (value_forgetCurve hR' D hB hy)
  · obtain ⟨r, hr, h⟩ := D.support_μ
    have h0 : D.μ y = 0 := h y (hr.le.trans (not_le.1 hy).le)
    show _ * D.μ y = _ * D.μ y
    rw [h0, mul_zero, mul_zero]

/-- The loops of the perturbation avoid the set `K`. -/
def AllAvoid (π : Perturbation A U w) (K : Set M) : Prop :=
  List.Forall (fun t : ℝ × CylinderDatum A U w => Avoids t.2 K) π

/-- Perturbations off a larger set. -/
def forgetCurves (π : Perturbation A U (w ∪ K)) : Perturbation A U w :=
  List.map (fun t : ℝ × CylinderDatum A U (w ∪ K) => (t.1, forgetCurve t.2)) π

omit [IsManifold I ∞ M] in
/-- Perturbations that avoid a set. -/
theorem exists_forgetCurves_eq {π : Perturbation A U w} (hπ : AllAvoid π K) :
    ∃ π' : Perturbation A U (w ∪ K), forgetCurves π' = π := by
  induction π with
  | nil => exact ⟨[], rfl⟩
  | cons t π ih =>
    have h := List.forall_cons _ _ _ |>.1 hπ
    obtain ⟨π', rfl⟩ := ih h.2
    obtain ⟨D, hD⟩ := exists_forgetCurve_eq h.1
    exact ⟨(t.1, D) :: π', congrArg (· :: _) (Prod.ext rfl hD)⟩

/-- The function of a perturbation off a larger set. -/
theorem evals_forgetCurves (π : Perturbation A U (w ∪ K)) (hB : P.IsConnection B) :
    (forgetCurves π).eval L B = π.eval (smallerLift L hR') B := by
  refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun t _ => ?_))
  exact congrArg (t.1 * ·) (eval_forgetCurve hR' t.2 hB)

/-- **The gradient of a perturbation off a larger set.** -/
theorem gradient_forgetCurves (g : BifoldMetric A) (π : Perturbation A U (w ∪ K))
    (hB : P.IsConnection B) :
    (forgetCurves π).gradient g L B = π.gradient g (smallerLift L hR') B := by
  have h : ∀ ν, (forgetCurves π).IsGradient g L B ν ↔ π.IsGradient g (smallerLift L hR') B ν :=
    fun ν => and_congr_right fun _ => forall_congr' fun i => forall_congr' fun C =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun b =>
        forall_congr' fun hb => forall_congr' fun _ => by
          rw [show (fun s : ℝ => (forgetCurves π).eval L (B + s • b)) = fun s =>
            π.eval (smallerLift L hR') (B + s • b) from funext fun s =>
              evals_forgetCurves hR' π (GaugeAnalysis.isConnection_line hB hb s)]
  exact congrArg (fun p : FrameOneForm A → Prop => open Classical in
    if h : ∃! ν, p ν then h.choose else 0) (funext fun ν => propext (h ν))

/-- The derivative of the gradient. -/
theorem gradientDeriv_forgetCurves (g : BifoldMetric A) (π : Perturbation A U (w ∪ K))
    (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b) :
    (forgetCurves π).gradientDeriv g L B b = π.gradientDeriv g (smallerLift L hR') B b := by
  funext i x μ
  exact congrArg (deriv · 0) (funext fun s => by
    rw [gradient_forgetCurves hR' g π (GaugeAnalysis.isConnection_line hB hb s)])

end FurtherProofs.InstantonKnot
