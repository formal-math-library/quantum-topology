/-
Markings of a bifold bundle which is changed off the marked region.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoOff

/-!
# Markings of a changed bundle

Two bundles over a bifold which are isomorphic off a set `K` have the same markings by data `(U, w)`
with `U` off `K`.  On small parts of the pieces of a lift of the first bundle the isomorphism has a
lift to unit quaternions, which carries the lift to one of the second bundle.

## Main results

* `FurtherProofs.Orbifold.Official.IsIsoOff.exists_spinLift`: lifts over sets off `K`.
* `FurtherProofs.Orbifold.Official.IsIsoOff.exists_isMarking`: markings of regions off `K`.
-/

open scoped Quaternion
open Set InstantonWeb
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_mul lifts_star)
open GaugeAnalysis.BifoldConnection (isBundleIso_refl isCompatible_mono isCompatible_refl
  isCompatible_trans)
open GaugeAnalysis.Marking (exists_continuousOn_lifts)
open FlatModel (liftsRotation_one)

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {K : Set M}
  {τ : FrameZeroForm A}

/-- **Lifts off `K`** are lifts of the changed bundle: where an isomorphism of bundles extends to
the lift, its composite with `τ` does. -/
theorem IsIsoOff.exists_spinLift (h : IsIsoOff P Q K τ) {R : Set M} (hR : Disjoint R K)
    (L : SpinLift P R) : ∃ L' : SpinLift Q R,
      (∀ p ∈ L.pieces, Disjoint (A.chart p.1 '' A.domain p.1) K → p ∈ L'.pieces) ∧
      (∀ p ∈ L.pieces, Disjoint (A.chart p.1 '' A.domain p.1) K → ∀ q ∈ L.pieces,
        Disjoint (A.chart q.1 '' A.domain q.1) K → L'.lift p q = L.lift p q) ∧
      ∀ {P₀ : BifoldBundle A} {R₀ T : Set M} {L₀ : SpinLift P₀ R₀} {σ σ' : FrameZeroForm A},
        L₀.IsCompatible L T σ → (∀ i x, A.IsRegularPoint i x → A.chart i x ∈ R →
          σ' i x = τ i x * σ i x) → L₀.IsCompatible L' T σ' := by
  let Z : Set (A.Index × Set (Coord n)) :=
    {q | IsOpen q.2 ∧ (∃ V, (q.1, V) ∈ L.pieces ∧ q.2 ⊆ V) ∧
      ∃ u : Coord n → ℍ[ℝ], ContinuousOn u q.2 ∧ ∀ x ∈ q.2, LiftsRotation (u x) (τ q.1 x)}
  have hZ : ∀ q ∈ Z, ∃ (V : Set (Coord n)) (u : Coord n → ℍ[ℝ]), (q.1, V) ∈ L.pieces ∧ q.2 ⊆ V ∧
      ContinuousOn u q.2 ∧ (∀ x ∈ q.2, LiftsRotation (u x) (τ q.1 x)) ∧
        (q ∈ L.pieces → Disjoint (A.chart q.1 '' A.domain q.1) K → V = q.2 ∧ u = 1) := by
    rintro q ⟨-, ⟨V, hV, hqV⟩, u, hu, hu'⟩
    by_cases hq : q ∈ L.pieces ∧ Disjoint (A.chart q.1 '' A.domain q.1) K
    · exact ⟨q.2, 1, hq.1, Subset.rfl, continuousOn_const, fun x _ => by
        rw [h.eq_one _ hq.2]
        exact liftsRotation_one, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨V, u, hV, hqV, hu, hu', fun h1 h2 => (hq ⟨h1, h2⟩).elim⟩
  choose! V u hV hqV hu hu' hVu using hZ
  have hold {p} (hp : p ∈ L.pieces) (hpK : Disjoint (A.chart p.1 '' A.domain p.1) K) : p ∈ Z :=
    ⟨(L.isOpen_piece p hp).1, ⟨p.2, hp, Subset.rfl⟩, 1, continuousOn_const, fun x _ => by
      rw [h.eq_one _ hpK]
      exact liftsRotation_one⟩
  have hreg {q} (hq : q ∈ Z) {x} (hx : x ∈ q.2) : A.IsRegularPoint q.1 x ∧ A.chart q.1 x ∈ R :=
    (L.isOpen_piece _ (hV q hq)).2 x (hqV q hq hx)
  refine ⟨⟨Z, fun q hq => ⟨hq.1, fun x hx => hreg hq hx⟩, fun m hm => ?_, fun p q x y =>
    u q y * L.lift (p.1, V p) (q.1, V q) x y * star (u p x), fun p hp q hq x hx y hy hxy => ?_,
    fun p hp q hq o ho x hx y hy z hz hxy hyz => ?_, fun p hp q hq W ψ hψ => ?_⟩,
    fun p hp hpK => hold hp hpK, fun p hp hpK q hq hqK => ?_, ?_⟩
  · obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
    have hp' := L.isOpen_piece p hp
    obtain ⟨N, c, hN, hxN, hNp, hc, hcl⟩ := exists_continuousOn_lifts hp'.1
      ((h.contDiffOn p.1).continuousOn.mono fun y hy =>
        ⟨(hp'.2 y hy).1.1, disjoint_left.1 hR (hp'.2 y hy).2⟩)
      (fun y hy => h.isRotation p.1 y (hp'.2 y hy).1.1 (disjoint_left.1 hR (hp'.2 y hy).2)) hx
    exact ⟨(p.1, N), ⟨hN, ⟨p.2, hp, hNp⟩, c, hc, hcl⟩, x, hxN, rfl⟩
  · have h1 := lifts_mul (lifts_mul (hu' q hq y hy) (L.liftsRotation _ (hV p hp) _ (hV q hq) x
      (hqV p hp hx) y (hqV q hq hy) hxy)) (lifts_star (hu' p hp x hx)).1
    rwa [← h.transition_mul p.1 q.1 x y (hreg hp hx).1 (hreg hq hy).1 hxy
      (disjoint_left.1 hR (hreg hp hx).2), mul_assoc (Q.transition _ _ _ _),
      (lifts_star (hu' p hp x hx)).2, mul_one] at h1
  · rw [← L.lift_comp _ (hV p hp) _ (hV q hq) _ (hV o ho) x (hqV p hp hx) y (hqV q hq hy) z
      (hqV o ho hz) hxy hyz]
    simp only [mul_assoc]
    rw [← mul_assoc (star (u q y)), (unit_mul_star (hu' q hq y hy).1).2, one_mul]
  · exact (((hu q hq).comp (hψ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) fun r hr => hr.2).mul
      ((L.continuousOn_lift _ (hV p hp) _ (hV q hq) W ψ hψ).mono fun r hr =>
        ⟨⟨hr.1.1, hqV p hp hr.1.2⟩, hqV q hq hr.2⟩)).mul ((hu p hp).mono fun r hr => hr.1.2).star
  · obtain ⟨h1, h2⟩ := hVu p (hold hp hpK) hp hpK
    obtain ⟨h3, h4⟩ := hVu q (hold hq hqK) hq hqK
    simp [h1, h2, h3, h4]
  · rintro P₀ R₀ T L₀ σ σ' ⟨v, hv1, hv2, hv3⟩ hσ
    refine ⟨fun p q x y => u q y * v p (q.1, V q) x y, fun p hp q hq x hx y hy hxy hT => ?_,
      fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' h1 h2 h3 hT => ?_,
      fun p hp q hq W ψ hψ => ?_⟩
    · have h1 := lifts_mul (hu' q hq y hy) (hv1 p hp _ (hV q hq) x hx y (hqV q hq hy) hxy hT)
      have hx' := ((L₀.isOpen_piece p hp).2 x hx).1
      have hxR : A.chart p.1 x ∈ R := hxy ▸ (hreg hq hy).2
      rwa [← mul_assoc, ← h.transition_mul p.1 q.1 x y hx' (hreg hq hy).1 hxy
        (disjoint_left.1 hR hxR), mul_assoc, ← hσ p.1 x hx' hxR] at h1
    · rw [mul_assoc, hv2 p hp p' hp' _ (hV q hq) _ (hV q' hq') x hx x' hx' y (hqV q hq hy) y'
        (hqV q' hq' hy') h1 h2 h3 hT]
      simp only [mul_assoc]
      rw [← mul_assoc (star (u q y)), (unit_mul_star (hu' q hq y hy).1).2, one_mul]
    · exact ((hu q hq).comp (hψ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) fun r hr =>
        hr.2.1).mul ((hv3 p hp _ (hV q hq) W ψ hψ).mono fun r hr =>
          ⟨hr.1, hqV q hq hr.2.1, hr.2.2⟩)

/-- **Markings off `K`** are markings of the changed bundle. -/
theorem IsIsoOff.exists_isMarking (h : IsIsoOff P Q K τ) {U w : Set M} (hUK : Disjoint U K)
    {L : SpinLift P (U \ (S ∪ w))} (hL : L.IsMarking U w) :
    ∃ L' : SpinLift Q (U \ (S ∪ w)), L'.IsMarking U w ∧ L.IsCompatible L' (U \ (S ∪ w)) τ ∧
      (∀ p ∈ L.pieces, Disjoint (A.chart p.1 '' A.domain p.1) K → p ∈ L'.pieces) ∧
      ∀ p ∈ L.pieces, Disjoint (A.chart p.1 '' A.domain p.1) K → ∀ q ∈ L.pieces,
        Disjoint (A.chart q.1 '' A.domain q.1) K → L'.lift p q = L.lift p q := by
  obtain ⟨L', h1, h2, h3⟩ := h.exists_spinLift (hUK.mono_left sdiff_subset) L
  have h4 : L.IsCompatible L' (U \ (S ∪ w)) τ :=
    h3 (isCompatible_refl L) fun i x _ _ => (mul_one _).symm
  refine ⟨L', ⟨rfl, fun m hm => ⟨(hL.2 m hm).1, fun N hN hmN hNU L₁ h5 => ?_⟩⟩, h4, h1, h2⟩
  have hNw : N \ w ⊆ U \ (S ∪ w) := fun z hz =>
    ⟨(hNU hz.1).1, fun h => h.elim (hNU hz.1).2 hz.2⟩
  have hNK : Disjoint N K := hUK.mono_left fun z hz => (hNU hz).1
  obtain ⟨L₂, -, -, h6⟩ := h.symm.exists_spinLift hNK L₁
  refine (hL.2 m hm).2 N hN hmN hNU L₂ (h6 (isCompatible_trans (isBundleIso_refl Q) hNw
    (isCompatible_mono hNw h4) h5) fun i x hx hxN => ?_)
  rw [one_mul, (h.isRotation i x hx.1 (disjoint_left.1 hNK hxN)).1]

end FurtherProofs.Orbifold.Official
