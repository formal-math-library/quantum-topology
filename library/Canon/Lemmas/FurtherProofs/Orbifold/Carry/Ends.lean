/-
Limits of connections for two bundles over the same four-orbifold with isomorphic ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps

/-!
# Limits of connections for two bundles with isomorphic ends

Far out on each end an isomorphism of two bundles over a four-orbifold is an isomorphism of the
bundles of the slice. Then connections which tend to a critical connection are carried to
connections which tend to the critical connection which corresponds to it.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCarried W' W U V R`: on the ends the
  isomorphisms `U` of the fibres are the isomorphisms `V` of the slices.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.carry_map`: the connections on the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCarried.isTurn`: the reference connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carry_mem_withLimits_iff`: **the limits of
  connections which correspond**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold Filter Function MeasureTheory
open FurtherProofs.InstantonKnot (formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace RegularPart SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : M → FormSpace} {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ}
  {B : ∀ k, QuaternionBundle (S k).frame} {P : ∀ k, SliceTerm (B k)}
  {V : ∀ k, (S k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : ∀ k, (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The ends of the bundles `F'` and `F` are the same up to isomorphisms of the bundles of the
slices. On the end `k` the isomorphisms `U` are the isomorphisms `V k` after the time `R`, at the
regular points. -/
structure Ends.IsCarried (W' : F'.Ends (fun k => (S k).withBundle (B k) (P k)) ε) (W : F.Ends S ε)
    (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (V : ∀ k, (S k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (R : ℝ) : Prop where
  time_eq : W'.time = W.time
  map_eq (k : κ) {p : ℝ × (S k).Slice} : 0 < ε k * p.1 → (W'.endAt k).map p = (W.endAt k).map p
  nonneg : 0 ≤ R
  apply_eq (k : κ) {p : ℝ × (S k).Slice} : R < ε k * p.1 →
    lift ((W.endAt k).map p) ∈ (regular : Set (Cover I M)) → U ((W.endAt k).map p) = V k p.2

variable {W' : F'.Ends (fun k => (S k).withBundle (B k) (P k)) ε} {W : F.Ends S ε} {R : ℝ}
  [J.Boundaryless] [I.Boundaryless] [T2Space M]

/-- **On the ends** connections are carried by the isomorphisms of the slices. -/
theorem IsBundleMap.carry_map (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b)
    (hW : W'.IsCarried W U V R) {k : κ} (hV : (B k).IsTurn (S k).bundle (V k) (c k))
    {A : M → FormSpace} {p : ℝ × (S k).Slice} (hp : R < ε k * p.1)
    (hA : F.forms.IsSmoothAt A ((W.endAt k).map p)) :
    formMap 1 ((U ((W.endAt k).map p)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A ((W.endAt k).map p)) +
      b ((W.endAt k).map p) = hV.cylinder.carry (A ∘ (W.endAt k).map) p := by
  have ho : IsOpen {q : ℝ × (S k).Slice | R < ε k * q.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  have hs {q : ℝ × (S k).Slice} (hq : R < ε k * q.1) : q ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map q).2 (hW.nonneg.trans_lt hq)
  have h1 := (h.comp_isIdentification (F'' := (B k).cylinder)
    (W'.endAt k).isIdentification).restrOpen ho
  have h2 := (hV.cylinder.isBundleMap.trans_isIdentification (F := (S k).bundle.cylinder)
    (W.endAt k).isIdentification).restrOpen ho
  have h3 : ((OpenPartialHomeomorph.refl (ℝ × (S k).Slice)).trans (W.endAt k).map).restrOpen _ ho ≈
      ((W'.endAt k).map.trans (.refl M)).restrOpen _ ho := by
    refine ⟨ext fun q => ?_, fun q hq => (hW.map_eq k (hW.nonneg.trans_lt hq.2)).symm⟩
    refine and_congr_left fun hq => ?_
    have h3 := ((W'.endAt k).mem_source_map q).2 (hW.nonneg.trans_lt hq)
    exact ⟨fun _ => ⟨h3, trivial⟩, fun _ => ⟨trivial, hs hq⟩⟩
  have h4 := (h1.of_eqOnSource h3).formMap_add_eq h2 (A := A) (x := p) ?_ ⟨⟨trivial, hs hp⟩, hp⟩ ?_
  · simp only [Function.comp_apply, hW.map_eq k (hW.nonneg.trans_lt hp)] at h4
    exact h4
  · intro q hq hr
    have h5 := hW.map_eq k (hW.nonneg.trans_lt hq.2)
    refine (congrArg U h5).trans (hW.apply_eq k hq.2 ?_)
    exact ((W.endAt k).isIdentification.toIsIdentification.isPositive.lift_mem_regular_iff
      (hs hq.2)).2 hr
  · exact hA

/-- **Isomorphisms of bundles** which are isomorphisms of the bundles of the slices on the ends: the
reference connections differ by a bounded one-form. -/
theorem Ends.IsCarried.isTurn (hW : W'.IsCarried W U V R)
    (hV : ∀ k, (B k).IsTurn (S k).bundle (V k) (c k))
    (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b) : F'.IsTurn F U b := by
  have h1 : F'.forms.IsSmooth b := MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_shift trivial
  obtain ⟨C, hC⟩ := (W.isEndSystem.isCompact_le (R + 1)).exists_bound_of_continuousOn
    h1.continuous_norm.continuousOn
  have h2 (k : κ) (t : ℝ) (y : (S k).Slice) (ht : R < ε k * t) :
      b ((W.endAt k).map (t, y)) = (hV k).cylinder.carry 0 (0, y) := by
    have h3 := h.carry_map hW (hV k) (A := 0) (p := (t, y)) ht
      (isConnection_zero.1.isSmoothAt _)
    rw [Pi.zero_apply, map_zero, zero_add] at h3
    exact h3
  refine ⟨h, C, fun x => ?_⟩
  obtain hx | hx := le_or_gt (W.time x) (R + 1)
  · simpa using hC x hx
  have hR := hW.nonneg
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (by linarith : 0 < W.time x)
  have hx : R + 1 < ε k * t := hx.trans_eq (W.isEndSystem.apply_map k (t, y) hp)
  -- the same point of the slice at an earlier time
  have h3 : ε k * (ε k * (R + 1)) = R + 1 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h4 : W.time ((W.endAt k).map (ε k * (R + 1), y)) = R + 1 :=
    (W.isEndSystem.apply_map k (ε k * (R + 1), y) (((W.endAt k).mem_source_map _).2
      (h3.symm ▸ by linarith))).trans h3
  have h6 := hC _ h4.le
  rw [norm_norm, h2 k _ y (by linarith), ← h2 k t y (by linarith)] at h6
  exact h6

/-- On the ends connections are constant where those which correspond are so. -/
private theorem carry_map_eq_liftForm_iff (h : F'.IsTurn F U b) (hW : W'.IsCarried W U V R) {k : κ}
    (hV : (B k).IsTurn (S k).bundle (V k) (c k)) {A : M → FormSpace} (hA : F.IsConnection A)
    {C : (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {t : ℝ} {y : (S k).Slice} (ht : R < ε k * t) :
    h.carry A ((W'.endAt k).map (t, y)) = liftForm (hV.carry C y) ↔
      A ((W.endAt k).map (t, y)) = liftForm (C y) := by
  rw [hW.map_eq k (hW.nonneg.trans_lt ht), h.carry_apply,
    h.isBundleMap.carry_map hW hV (p := (t, y)) ht (hA.1.isSmoothAt _)]
  exact hV.carry_eq_liftForm_iff (A := A ∘ (W.endAt k).map) (p := (t, y))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (h : F'.IsTurn F U b) (hW : W'.IsCarried W U V R)
  (hV : ∀ k, (B k).IsTurn (S k).bundle (V k) (c k))
  (hP : ∀ k A, (S k).bundle.IsConnection A →
    (P k).function ((hV k).carry A) = (S k).term.function A) {A : M → FormSpace}
include hW

/-- **Connections near one which is constant on the ends** correspond. -/
theorem IsTurn.carry_mem_near_iff {X : ∀ k, {B // (S k).term.IsCritical B}} :
    h.carry A ∈ W'.near (fun k => (hV k).critical (hP k) (X k)) ↔ A ∈ W.near X := by
  refine h.carry.surjective.exists.trans (exists_congr fun A₀ => ?_)
  constructor
  · rintro ⟨R₀, h1, h2, h3⟩
    exact ⟨max R₀ R, h.isConnection_carry.1 h1, h.isNear_carry.1 h2, fun k t y ht =>
      (carry_map_eq_liftForm_iff h hW (hV k) (h.isConnection_carry.1 h1) (C := (X k).1)
        ((le_max_right _ _).trans_lt ht)).1 (h3 k t y ((le_max_left _ _).trans_lt ht))⟩
  · rintro ⟨R₀, h1, h2, h3⟩
    exact ⟨max R₀ R, h.isConnection_carry.2 h1, h.isNear_carry.2 h2, fun k t y ht =>
      (carry_map_eq_liftForm_iff h hW (hV k) h1 (C := (X k).1)
        ((le_max_right _ _).trans_lt ht)).2 (h3 k t y ((le_max_left _ _).trans_lt ht))⟩

/-- **The limits of connections which correspond** correspond. -/
theorem IsTurn.carry_mem_withLimits_iff {x : ∀ k, (S k).CriticalClass} :
    h.carry A ∈ W'.withLimits (fun k => (hV k).classes (hP k) (x k)) ↔ A ∈ W.withLimits x := by
  refine h.carry.surjective.exists.trans (exists_congr fun A₀ => ?_)
  constructor
  · rintro ⟨R₀, h1, h2, h3⟩
    refine ⟨max R₀ R, h.isConnection_carry.1 h1, h.inClass_carry.1 h2, fun k => ?_⟩
    obtain ⟨X, hX, h4⟩ := h3 k
    obtain ⟨X, rfl⟩ := ((hV k).critical (hP k)).surjective X
    exact ⟨X, ((hV k).classes (hP k)).injective hX, fun t y ht =>
      (carry_map_eq_liftForm_iff h hW (hV k) (h.isConnection_carry.1 h1) (C := X.1)
        ((le_max_right _ _).trans_lt ht)).1 (h4 t y ((le_max_left _ _).trans_lt ht))⟩
  · rintro ⟨R₀, h1, h2, h3⟩
    refine ⟨max R₀ R, h.isConnection_carry.2 h1, h.inClass_carry.2 h2, fun k => ?_⟩
    obtain ⟨X, hX, h4⟩ := h3 k
    exact ⟨(hV k).critical (hP k) X, congrArg ((hV k).classes (hP k)) hX, fun t y ht =>
      (carry_map_eq_liftForm_iff h hW (hV k) h1 (C := X.1)
        ((le_max_right _ _).trans_lt ht)).2 (h4 t y ((le_max_left _ _).trans_lt ht))⟩

end FurtherProofs.Orbifold.QuaternionBundle
