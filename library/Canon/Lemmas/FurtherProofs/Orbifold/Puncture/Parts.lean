/-
Four-orbifolds without some points, and their parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ConeMap
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Existence

/-!
# Parts of punctured four-orbifolds

Let an orbifold have cylindrical ends in the place of some of its points.  A part of the orbifold
then also has such ends in the place of its points: near them the metric and the bundle are those of
the orbifold without the points, and elsewhere they do not change.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_part`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter TopologicalSpace
open FurtherProofs.InstantonKnot (formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' L : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  [TopologicalSpace L] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {W : F.Ends N ε}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {j : OpenPartialHomeomorph M' M}
  {q : ι → M} {K V : Set M} {a : OpenPartialHomeomorph L M} {O : Opens L}

/-- Near the points the part without them lies in the orbifold without them. -/
private theorem apply_eq (p : Puncture W' W j q K) (ha : a.source = univ)
    (hO : ∀ x, x ∈ O ↔ a x ∉ range q) (hV : IsOpen V) {j₁ : OpenPartialHomeomorph O L}
    (hj₁ : ∀ y, j₁ y = y) (hj₁s : j₁.source = univ) {i : OpenPartialHomeomorph O M'}
    (hi : i = ((j₁.trans a).trans (.ofSet V hV)).trans j.symm) (y : O) :
    (y ∈ i.source ↔ a y ∈ V) ∧ i y = j.symm (a y) ∧ j (i y) = a y := by
  have h1 : a y ∈ j.target := p.target_eq.ge ((hO y).1 y.2)
  have h2 : i y = j.symm (a y) := by
    rw [hi, ← hj₁]
    rfl
  refine ⟨?_, h2, h2 ▸ j.right_inv h1⟩
  rw [hi]
  show ((y ∈ j₁.source ∧ j₁ y ∈ a.source) ∧ a (j₁ y) ∈ V) ∧ a (j₁ y) ∈ j.target ↔ _
  rw [hj₁s, ha, hj₁]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨⟨mem_univ _, mem_univ _⟩, h⟩, h1⟩⟩

/-- A new end lies in a part of the orbifold if its point does. -/
private theorem mem_target_iff [T2Space M] (p : Puncture W' W j q K) (ha : a.source = univ)
    (hK : IsCompact (a ⁻¹' K)) {i : ι} {x : ℝ × (N₀ i).Slice} (hx : 0 < x.1) :
    j ((W'.endAt (.inr i)).map x) ∈ a.target ↔ q i ∈ a.target := by
  let γ (t : ℝ) : M := j ((W'.endAt (.inr i)).map (t, x.2))
  have hj : Continuous j := continuousOn_univ.1 (p.source_eq ▸ j.continuousOn)
  have hγ : ContinuousOn γ (Ioi 0) := hj.comp_continuousOn
    ((W'.endAt (.inr i)).map.continuousOn.comp (by fun_prop) fun t ht =>
      ((W'.endAt (.inr i)).mem_source_map (t, x.2)).2 ((show (0 : ℝ) < t from ht).trans_eq
        (one_mul t).symm))
  have hlim : Tendsto γ atTop (𝓝 (q i)) :=
    (p.tendsto i).comp (tendsto_comap_iff.2 tendsto_id)
  have hC : IsClosed (a '' (a ⁻¹' K)) :=
    (hK.image (continuousOn_univ.1 (ha ▸ a.continuousOn))).isClosed
  have hCa : a '' (a ⁻¹' K) ⊆ a.target :=
    image_subset_iff.2 fun y _ => a.map_source (ha ▸ mem_univ y)
  have hγC {t : ℝ} (ht : 0 < t) (h : γ t ∈ a.target) : γ t ∈ a '' (a ⁻¹' K) :=
    ⟨a.symm (γ t), by
      rw [mem_preimage, a.right_inv h]
      exact p.apply_inr_mem i (t, x.2) ht, a.right_inv h⟩
  have hall {t : ℝ} (ht : 0 < t) (h : γ t ∈ a.target) : ∀ s > 0, γ s ∈ a.target := by
    have h1 := isPreconnected_Ioi.subset_left_of_subset_union
      (hγ.isOpen_inter_preimage isOpen_Ioi a.open_target)
      (hγ.isOpen_inter_preimage isOpen_Ioi hC.isOpen_compl)
      (disjoint_left.2 fun s hs hs' => hs'.2 (hγC hs.1 hs.2))
      (fun s hs => (em (γ s ∈ a.target)).imp (fun h => ⟨hs, h⟩) fun h => ⟨hs, fun h' => h (hCa h')⟩)
      ⟨t, ht, ht, h⟩
    exact fun s hs => (h1 hs).2
  refine ⟨fun h => hCa (hC.mem_of_tendsto hlim ?_), fun h => ?_⟩
  · filter_upwards [Ioi_mem_atTop 0] with t ht using hγC ht (hall hx h t ht)
  · obtain ⟨t, ht, ht'⟩ := ((hlim.eventually (a.open_target.mem_nhds h)).and
      (Ioi_mem_atTop 0)).exists
    exact hall ht' ht _ hx

variable [OrbifoldSpace I L] {κ₁ ι₁ : Type*} {N₁ : κ₁ → SliceDatum J} {ε₁ : κ₁ → ℝ}
  {T₁ : MetricFrame I L 4} {F₁ : QuaternionBundle T₁} {W₁ : F₁.Ends N₁ ε₁} {q₁ : ι₁ → L}
  {e : ι₁ → ι}

/-- Maps of bundles are given near each point. -/
private theorem isBundleMap_of_forall {T₁' : MetricFrame I O 4} {F₁' : QuaternionBundle T₁'}
    {j₁ : OpenPartialHomeomorph O L} {U : O → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : O → Matrix (Fin 4) (Fin 4) ℝ}
    {b : O → FormSpace} (h : ∀ x ∈ j₁.source, ∃ (i : OpenPartialHomeomorph O L)
      (U' : O → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (B' : O → Matrix (Fin 4) (Fin 4) ℝ) (b' : O → FormSpace),
        F₁'.IsBundleMap F₁ i U' B' b' ∧ x ∈ i.source ∧ ∀ y ∈ i.source, y ∈ j₁.source ∧ j₁ y = i y ∧
          U' y = U y ∧ B' y = B y ∧ b' y = b y)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hre : ∀ x i, (b x i).re = 0) :
    F₁'.IsBundleMap F₁ j₁ U B b where
  exists_lift {x} hx := by
    obtain ⟨i, U', B', b', hi, hxi, h1⟩ := h x hx
    obtain ⟨e, W, C, c, he⟩ := hi.exists_lift hxi
    refine ⟨e, W, C, c, he.toIsLift.congr fun y hy => ?_, he.isBundleMap, fun {y} hy hy' => ?_⟩
    · obtain ⟨h2, h3, -⟩ := h1 _ (he.proj_mem_source hy)
      exact ⟨h2, h3⟩
    · obtain ⟨-, -, h2, h3, h4⟩ := h1 _ (he.proj_mem_source hy)
      rw [← h2, ← h3, ← h4]
      exact he.apply_eq hy hy'
  map_mul := hmul
  re_eq_zero := hre

variable [I.Boundaryless] [T2Space L]

/-- The bundle without the points: near them it is `F'`, and elsewhere it is `F₁`. -/
private theorem exists_bundle (p : Puncture W' W j q K) (ha : a.source = univ)
    (hO : ∀ x, x ∈ O ↔ a x ∉ range q) (hV : IsOpen V) (hKV : K ⊆ V)
    (hF : F₁.toMetricBundle.IsIdentification F.toMetricBundle (a.trans (.ofSet V hV)))
    {j₁ : OpenPartialHomeomorph O L} (hj₁ : ∀ y, j₁ y = y) (hj₁s : j₁.source = univ)
    (hj₁t : j₁.target = O) (hK : IsOpen (a ⁻¹' K)ᶜ) :
    ∃ (T₁' : MetricFrame I O 4) (F₁' : QuaternionBundle T₁'),
      F₁'.toMetricBundle.IsIdentification F₁.toMetricBundle (j₁.trans (.ofSet _ hK)) ∧
      F₁'.toMetricBundle.IsIdentification F'.toMetricBundle
        (((j₁.trans a).trans (.ofSet V hV)).trans j.symm) := by
  set i : OpenPartialHomeomorph O M' := ((j₁.trans a).trans (.ofSet V hV)).trans j.symm with hi
  set k : OpenPartialHomeomorph O L := j₁.trans (.ofSet _ hK)
  have h0 := apply_eq p ha hO hV hj₁ hj₁s hi
  have hks (y : O) : y ∈ k.source ↔ a y ∉ K := by
    show y ∈ j₁.source ∧ a (j₁ y) ∉ K ↔ _
    rw [hj₁s, hj₁]
    exact and_iff_right (mem_univ _)
  have hkt (x : L) : x ∈ k.target ↔ a x ∉ K := by
    show x ∈ (a ⁻¹' K)ᶜ ∧ x ∈ j₁.target ↔ _
    rw [hj₁t]
    refine ⟨fun h => h.1, fun h => ⟨h, (hO x).2 ?_⟩⟩
    rintro ⟨i, hi⟩
    exact h (hi ▸ mem_of_mem_nhds (p.mem_nhds i))
  have hkx {x : L} (hx : x ∈ k.target) : (k.symm x : L) = x :=
    (hj₁ _).symm.trans (k.right_inv hx)
  have hon := F₁.toMetricBundle.isIdentification_onPart (O := O) (j := j₁) fun y _ => hj₁ y
  have h1 : F₁.toMetricBundle.IsIdentification F'.toMetricBundle (k.symm.trans i) := by
    refine (hF.trans p.isIdentification.symm).of_eqOnSource ⟨ext fun x => ?_, fun x hx => ?_⟩
    · show x ∈ k.target ∧ k.symm x ∈ i.source ↔
        (x ∈ a.source ∧ a x ∈ V) ∧ a x ∈ Kᶜ ∧ a x ∈ j.target
      rw [(h0 _).1, ha, hkt]
      refine ⟨fun h => ?_, fun h => ⟨h.2.1, ?_⟩⟩
      · have h1 := hkx ((hkt x).2 h.1)
        rw [h1] at h
        exact ⟨⟨mem_univ x, h.2⟩, h.1, p.target_eq ▸ (hO x).1 (h1 ▸ (k.symm x).2)⟩
      · rw [hkx ((hkt x).2 h.2.1)]
        exact h.1.2
    · exact (h0 _).2.1.trans (congrArg (fun x => j.symm (a x)) (hkx hx.1))
  have h2 : T'.IsPositive (T₁.onPart O) i.symm := by
    have h2 := hon.toIsIdentification.isPositive.trans
      (hF.toIsIdentification.isPositive.trans p.isPositive.symm)
    rw [← OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc] at h2
    exact h2.symm
  have h3 : F₁.AgreesAlong (F₁.onPart O).toMetricBundle j₁.symm := hon.symm.agreesAlong
  have hc : k.source ∪ i.symm.target = univ := eq_univ_of_forall fun y => by
    by_cases hy : a y ∈ K
    · exact .inr ((h0 y).1.2 (hKV hy))
    · exact .inl ((hks y).2 hy)
  obtain ⟨T₂, F₂, -, h4, h5⟩ := (F₁.onPart O).exists_glued F' k.open_source (j := i.symm) h2 hc
    ((h1.symm.agreesAlong.trans h3).of_eqOn (fun x hx => ⟨⟨hx.1, hx.2⟩, j₁.map_source hx.2.1⟩)
      fun x hx => (j₁.left_inv hx.2.1).symm)
  have h6 : F₁.AgreesAlong F₂.toMetricBundle k.symm :=
    (h3.trans h4).of_eqOn (fun x hx => ⟨hx.2, k.map_target hx⟩) fun x hx => rfl
  obtain ⟨T₃, F₃, -, h7, h8⟩ := QuaternionBundle.exists_isIdentification_pair h6.isPositive
    h6.isCovered h5.isPositive h5.isCovered hc h1
  exact ⟨T₃, F₃, h7.symm, h8.symm⟩

variable [T2Space M]

/-- The ends of a part without the points. -/
private theorem exists_ends (p : Puncture W' W j q K) (ha : a.source = univ)
    (hq : ∀ i, q (e i) = a (q₁ i)) (he : e.Injective) (hqa : ∀ i, q i ∈ a.target → i ∈ range e)
    (hO : ∀ x, x ∈ O ↔ a x ∉ range q) (hV : IsOpen V) (hKV : K ⊆ V)
    {j₁ : OpenPartialHomeomorph O L} (hj₁ : ∀ y, j₁ y = y) (hj₁s : j₁.source = univ)
    (hj₁t : j₁.target = O) (hK : IsCompact (a ⁻¹' K)) (hK' : IsOpen (a ⁻¹' K)ᶜ)
    (hVW : ∀ x ∈ V, W.time x ≤ 0) (hW : ∀ x, a x ∈ V → W₁.time x ≤ 0) {T₁' : MetricFrame I O 4}
    {F₁' : QuaternionBundle T₁'}
    (h₁ : F₁'.toMetricBundle.IsIdentification F₁.toMetricBundle (j₁.trans (.ofSet _ hK')))
    (h₂ : F₁'.toMetricBundle.IsIdentification F'.toMetricBundle
      (((j₁.trans a).trans (.ofSet V hV)).trans j.symm)) :
    ∃ W₁' : F₁'.Ends (Sum.elim N₁ fun i => N₀ (e i)) (Sum.elim ε₁ fun _ => 1),
      (∀ k x, 0 < ε₁ k * x.1 → j₁ ((W₁'.endAt (.inl k)).map x) = (W₁.endAt k).map x) ∧
        ∀ i x, 0 < x.1 → a (j₁ ((W₁'.endAt (.inr i)).map x)) =
          j ((W'.endAt (.inr (e i))).map x) := by
  set i : OpenPartialHomeomorph O M' := ((j₁.trans a).trans (.ofSet V hV)).trans j.symm with hi
  have h0 := apply_eq p ha hO hV hj₁ hj₁s hi
  have his (y : O) : y ∈ i.source ↔ a y ∈ V := (h0 y).1
  have hji (y : O) : j (i y) = a y := (h0 y).2.2
  have hjr (z : M') : j z ∉ range q := p.target_eq.le (j.map_source (p.source_eq ▸ mem_univ z))
  have hit (z : M') : z ∈ i.target ↔ j z ∈ V ∧ j z ∈ a.target := by
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have h1 := (his _).1 (i.map_target hz)
      rw [← hji, i.right_inv hz] at h1
      refine ⟨h1, ?_⟩
      rw [← i.right_inv hz, hji]
      exact a.map_source (ha ▸ mem_univ _)
    · have h1 : a.symm (j z) ∈ O := (hO _).2 (by rw [a.right_inv hz.2]; exact hjr z)
      have h2 : i ⟨a.symm (j z), h1⟩ = z := (h0 _).2.1.trans ((congrArg j.symm
        (a.right_inv hz.2)).trans (j.left_inv (p.source_eq ▸ mem_univ z)))
      rw [← h2]
      exact i.map_source ((his _).2 ((congrArg (· ∈ V) (a.right_inv hz.2)).mpr hz.1))
  have hWV {x : L} (hx : 0 < W₁.time x) : a x ∉ V := fun h => hx.not_ge (hW x h)
  have hWO {x : L} (hx : 0 < W₁.time x) : x ∈ O := (hO x).2 fun ⟨i, hi⟩ =>
    hWV hx (hi ▸ hKV (mem_of_mem_nhds (p.mem_nhds i)))
  have hWm (k : κ₁) {x : ℝ × (N₁ k).Slice} (hx : 0 < ε₁ k * x.1) :
      W₁.time ((W₁.endAt k).map x) = ε₁ k * x.1 :=
    W₁.isEndSystem.apply_map k x (((W₁.endAt k).mem_source_map x).2 hx)
  have hWm' (k : κ₁) {x : ℝ × (N₁ k).Slice} (hx : 0 < ε₁ k * x.1) :
      0 < W₁.time ((W₁.endAt k).map x) := hx.trans_eq (hWm k hx).symm
  -- the old ends
  let eo (k : κ₁) : F₁'.EndAt (N₁ k) (ε₁ k) :=
    { map := (W₁.endAt k).map.trans j₁.symm
      mem_source_map := fun x => ⟨fun hx => ((W₁.endAt k).mem_source_map x).1 hx.1, fun hx =>
        ⟨((W₁.endAt k).mem_source_map x).2 hx, hj₁t.ge (hWO (hWm' k hx))⟩⟩
      isIdentification := ((W₁.endAt k).isIdentification.trans h₁.symm).of_eqOnSource
        ⟨ext fun x => ⟨fun hx => ⟨hx.1, fun h => hWV (hWm' k (((W₁.endAt k).mem_source_map x).1
          hx.1)) (hKV h), hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩, fun _ _ => rfl⟩ }
  -- the new ends
  have hnew (l : ι₁) {x : ℝ × (N₀ (e l)).Slice} (hx : 0 < x.1) :
      (W'.endAt (.inr (e l))).map x ∈ i.target := (hit _).2 ⟨hKV (p.apply_inr_mem _ x hx),
    (mem_target_iff p ha hK hx).2 (hq l ▸ a.map_source (ha ▸ mem_univ _))⟩
  let en (l : ι₁) : F₁'.EndAt (N₀ (e l)) 1 :=
    { map := (W'.endAt (.inr (e l))).map.trans i.symm
      mem_source_map := fun x => ⟨fun hx => ((W'.endAt (.inr (e l))).mem_source_map x).1 hx.1,
        fun hx => ⟨((W'.endAt (.inr (e l))).mem_source_map x).2 hx,
          hnew l (hx.trans_eq (one_mul _))⟩⟩
      isIdentification := (W'.endAt (.inr (e l))).isIdentification.trans h₂.symm }
  have heo (k : κ₁) {x : ℝ × (N₁ k).Slice} (hx : 0 < ε₁ k * x.1) :
      j₁ ((eo k).map x) = (W₁.endAt k).map x := j₁.right_inv (hj₁t.ge (hWO (hWm' k hx)))
  have hen (l : ι₁) {x : ℝ × (N₀ (e l)).Slice} (hx : 0 < x.1) :
      i ((en l).map x) = (W'.endAt (.inr (e l))).map x := i.right_inv (hnew l hx)
  have heot (k : κ₁) {y : O} (hy : y ∈ (eo k).map.target) : (y : L) ∈ (W₁.endAt k).map.target := by
    obtain ⟨x, hx, rfl⟩ := (eo k).map.image_source_eq_target.ge hy
    rw [← hj₁, heo k (((eo k).mem_source_map x).1 hx)]
    exact (W₁.endAt k).map.map_source hx.1
  have hW₁t (k : κ₁) {x : L} (hx : x ∈ (W₁.endAt k).map.target) : 0 < W₁.time x := by
    obtain ⟨y, hy, rfl⟩ := (W₁.endAt k).map.image_source_eq_target.ge hx
    exact hWm' k (((W₁.endAt k).mem_source_map y).1 hy)
  have hent (l : ι₁) {y : O} (hy : y ∈ (en l).map.target) :
      i y ∈ (W'.endAt (.inr (e l))).map.target ∧ a y ∈ K := by
    obtain ⟨x, hx, rfl⟩ := (en l).map.image_source_eq_target.ge hy
    have hx' : 0 < x.1 := (((en l).mem_source_map x).1 hx).trans_eq (one_mul _)
    rw [← hji, hen l hx']
    exact ⟨(W'.endAt (.inr (e l))).map.map_source hx.1, p.apply_inr_mem _ x hx'⟩
  -- the time
  have haL : Continuous a := continuousOn_univ.1 (ha ▸ a.continuousOn)
  obtain ⟨ρ, hρ, h0, h1, hρI⟩ := exists_isSmoothFunction_zero_one_nhds I
    (hV.preimage haL).isClosed_compl hK.isClosed
      (disjoint_compl_left_iff_subset.2 fun x hx => hKV hx)
  have hρ0 {x : L} (hx : a x ∉ V) : ρ x = 0 :=
    (eventually_nhdsSet_iff_forall.1 h0 x hx).self_of_nhds
  have hρ1 {x : L} (hx : a x ∈ K) : ρ x = 1 :=
    (eventually_nhdsSet_iff_forall.1 h1 x hx).self_of_nhds
  let τ (y : O) : ℝ := ρ y * W'.time (i y) + (1 - ρ y) * W₁.time y
  have hτ0 {y : O} (hy : a y ∉ V) : τ y = W₁.time y := by
    simp only [τ, hρ0 hy, zero_mul, zero_add, sub_zero, one_mul]
  have hτ1 {y : O} (hy : ρ y = 1) : τ y = W'.time (i y) := by
    simp only [τ, hy, one_mul, sub_self, zero_mul, add_zero]
  have hτs : IsSmoothFunction I τ := isSmoothFunction_iff.2 fun y => by
    have hL {f : L → ℝ} (hf : IsSmoothFunction I f) :
        IsSmoothFunctionAt I (fun y : O => f y) y := by
      have h2 := (F₁.toMetricBundle.isIdentification_onPart (O := O) (j := j₁) fun y _ =>
        hj₁ y).toIsIdentification.isSmoothFunctionAt_comp_iff (f := f) (x := y) (hj₁s ▸ mem_univ y)
      exact (h2.2 (hf.isSmoothFunctionAt _)).congr_of_eventuallyEq
        (.of_forall fun z => congrArg f (hj₁ z).symm)
    by_cases hy : a y ∈ V
    · exact ((hL hρ).mul ((h₂.toIsIdentification.isSmoothFunctionAt_comp_iff ((his y).2 hy)).2
        (W'.isEndSystem.contMDiff.isSmoothFunctionAt _))).add
          ((contMDiffAt_const.sub (hL hρ)).mul (hL W₁.isEndSystem.contMDiff))
    · refine (hL W₁.isEndSystem.contMDiff).congr_of_eventuallyEq ?_
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (eventually_nhdsSet_iff_forall.1 h0 y hy)] with z hz
      simp only [τ, hz, zero_mul, zero_add, sub_zero, one_mul]
  have hτc (R : ℝ) : IsCompact {y | τ y ≤ R} := by
    have h2 : IsClosed (j '' {z | W'.time z ≤ R}) := ((W'.isEndSystem.isCompact_le R).image
      (continuousOn_univ.1 (p.source_eq ▸ j.continuousOn))).isClosed
    have h3 := (W₁.isEndSystem.isCompact_le (max R 0)).inter_right
      ((isClosed_closure (s := {x | ρ x ≠ 1})).union (h2.preimage haL))
    refine ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun x hx => ?_).2
      h3).of_isClosed_subset (isClosed_le hτs.continuous continuous_const) fun y hy => ⟨?_, ?_⟩
    · refine ⟨⟨x, (hO x).2 ?_⟩, rfl⟩
      obtain ⟨-, hx | ⟨z, -, hz⟩⟩ := hx
      · rintro ⟨i, hi⟩
        refine mem_closure_iff_frequently.1 hx ?_
        filter_upwards [eventually_nhdsSet_iff_forall.1 h1 x
          (hi ▸ mem_of_mem_nhds (p.mem_nhds i) : a x ∈ K)] with z hz hz' using hz' hz
      · exact hz ▸ hjr z
    · by_cases hyV : a y ∈ V
      · exact (hW y hyV).trans (le_max_right _ _)
      · exact (hτ0 hyV).ge.trans (le_max_of_le_left hy)
    · by_cases hρy : ρ y = 1
      · exact .inr ⟨i y, (hτ1 hρy).ge.trans hy, hji y⟩
      · exact .inl (subset_closure hρy)
  refine ⟨{
    endAt := fun
      | .inl k => eo k
      | .inr l => en l
    sign_mul_self := fun
      | .inl k => W₁.sign_mul_self k
      | .inr _ => one_mul 1
    time := τ
    isEndSystem := ⟨hτs, hτc, ?_, ?_, ?_⟩ }, fun k x hx => heo k hx, fun l x hx => ?_⟩
  · rintro (k | l) x hx
    · have hx' : 0 < ε₁ k * x.1 := ((eo k).mem_source_map x).1 hx
      have h2 : ((eo k).map x : L) = (W₁.endAt k).map x := (hj₁ _).symm.trans (heo k hx')
      refine (hτ0 ?_).trans ((congrArg W₁.time h2).trans (hWm k hx'))
      exact h2 ▸ hWV (hWm' k hx')
    · have hx' : 0 < x.1 := (((en l).mem_source_map x).1 hx).trans_eq (one_mul _)
      refine (hτ1 (hρ1 (hent l ((en l).map.map_source hx)).2)).trans
        ((congrArg W'.time (hen l hx')).trans ?_)
      exact W'.isEndSystem.apply_map (.inr (e l)) x hx.1
  · ext y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨k | l, hy⟩ := mem_iUnion.1 hy
      · have h2 := hW₁t k (heot k hy)
        exact h2.trans_eq (hτ0 (hWV h2)).symm
      · obtain ⟨h2, h3⟩ := hent l hy
        exact (W'.isEndSystem.iUnion_target.le (mem_iUnion.2 ⟨.inr (e l), h2⟩)).trans_eq
          (hτ1 (hρ1 h3)).symm
    · rw [mem_iUnion]
      by_cases hyV : a y ∈ V
      · have h2 : 0 < ρ y * W'.time (i y) := by
          have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hρI y).2) (hW y hyV)
          have h4 : 0 < τ y := hy
          linarith
        obtain ⟨k | l, x, hx, hxy⟩ :=
          W'.isEndSystem.exists_map_eq (pos_of_mul_pos_right h2 (hρI y).1)
        · have h3 : 0 < ε k * x.1 := ((W'.endAt (.inl k)).mem_source_map x).1 hx
          refine absurd (hVW _ hyV) (not_le.2 (h3.trans_eq ?_))
          rw [← hji, ← hxy]
          exact (W.isEndSystem.apply_map k x (((W.endAt k).mem_source_map x).2 h3)).symm.trans
            (congrArg W.time (p.apply_inl k x h3).symm)
        · have h3 : 0 < x.1 := (((W'.endAt (.inr l)).mem_source_map x).1 hx).trans_eq (one_mul _)
          obtain ⟨l, rfl⟩ := hqa l ((mem_target_iff p ha hK h3).1 (by
            rw [show (W'.endAt (.inr l)).map x = i y from hxy, hji]
            exact a.map_source (ha ▸ mem_univ _)))
          refine ⟨.inr l, ?_⟩
          have h4 : (en l).map x = y := (congrArg i.symm hxy).trans (i.left_inv ((his y).2 hyV))
          exact h4 ▸ (en l).map.map_source (((en l).mem_source_map x).2 (by rwa [one_mul]))
      · obtain ⟨k, x, hx, hxy⟩ := W₁.isEndSystem.exists_map_eq (hy.trans_eq (hτ0 hyV))
        refine ⟨.inl k, ?_⟩
        have h4 : (eo k).map x = y :=
          (congrArg j₁.symm (hxy.trans (hj₁ y).symm)).trans (j₁.left_inv (hj₁s ▸ mem_univ y))
        exact h4 ▸ (eo k).map.map_source (((eo k).mem_source_map x).2
          (((W₁.endAt k).mem_source_map x).1 hx))
  · rintro (k | l) (k' | l') hkl
    · exact disjoint_left.2 fun y hy hy' => disjoint_left.1
        (W₁.isEndSystem.disjoint fun h => hkl (congrArg _ h)) (heot k hy) (heot k' hy')
    · exact disjoint_left.2 fun y hy hy' => hWV (hW₁t k (heot k hy)) (hKV (hent l' hy').2)
    · exact disjoint_left.2 fun y hy hy' => hWV (hW₁t k' (heot k' hy')) (hKV (hent l hy).2)
    · exact disjoint_left.2 fun y hy hy' => disjoint_left.1
        (W'.isEndSystem.disjoint fun h => hkl (congrArg _ (he (Sum.inr_injective h))))
          (hent l hy).1 (hent l' hy').1
  · exact (congrArg a (hj₁ _)).trans ((hji _).symm.trans (congrArg j (hen l hx)))

/-- **Parts without points.**  The map `a` embeds the orbifold `L` in `M`, and over a neighbourhood
of `K` its bundle is that of `M`.  Then `L` has cylindrical ends in the place of its points `q₁ i`,
and near them it is the orbifold `M'` without the points of `M`. -/
theorem QuaternionBundle.Ends.Puncture.exists_part [Finite ι₁] (p : Puncture W' W j q K)
    (ha : a.source = univ) (he : e.Injective) (hq : ∀ i, q (e i) = a (q₁ i))
    (hqa : ∀ i, q i ∈ a.target → i ∈ range e) (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q₁ i) (hV : IsOpen V)
    (hKV : K ⊆ V) (hF : F₁.toMetricBundle.IsIdentification F.toMetricBundle (a.trans (.ofSet V hV)))
    (hK : IsCompact (a ⁻¹' K)) (hVW : ∀ x ∈ V, W.time x ≤ 0) (hW : ∀ x, a x ∈ V → W₁.time x ≤ 0) :
    ∃ (j₁ : OpenPartialHomeomorph O L) (T₁' : MetricFrame I O 4) (F₁' : QuaternionBundle T₁')
      (W₁' : F₁'.Ends (Sum.elim N₁ fun i => N₀ (e i)) (Sum.elim ε₁ fun _ => 1)),
      (∀ y, j₁ y = y) ∧ Nonempty (Puncture W₁' W₁ j₁ q₁ (a ⁻¹' K)) ∧
        F₁'.toMetricBundle.IsIdentification F'.toMetricBundle
          (((j₁.trans a).trans (.ofSet V hV)).trans j.symm) ∧
        ∀ i x, 0 < x.1 → a (j₁ ((W₁'.endAt (.inr i)).map x)) =
          j ((W'.endAt (.inr (e i))).map x) := by
  classical
  have haL : Continuous a := continuousOn_univ.1 (ha ▸ a.continuousOn)
  have hO' (x : L) : x ∈ O ↔ a x ∉ range q := by
    rw [hO]
    refine ⟨?_, fun h i hi => h ⟨e i, (hq i).trans (congrArg a hi.symm)⟩⟩
    rintro h ⟨i, hi⟩
    obtain ⟨i, rfl⟩ := hqa i (hi ▸ a.map_source (ha ▸ mem_univ x))
    exact h i (a.injOn (ha ▸ mem_univ _) (ha ▸ mem_univ _) (hi.symm.trans (hq i)))
  obtain ⟨j₁, hj₁, hj₁s, hj₁t⟩ := T₁.exists_inclusion hO
  have hK' := hK.isClosed.isOpen_compl
  obtain ⟨T₁', F₁', h₁, h₂⟩ := exists_bundle p ha hO' hV hKV hF hj₁ hj₁s hj₁t hK'
  obtain ⟨W₁', hW₁, hW₂⟩ := exists_ends (W₁ := W₁) p ha hq he hqa hO' hV hKV hj₁ hj₁s hj₁t hK hK'
    hVW hW h₁ h₂
  set i : OpenPartialHomeomorph O M' := ((j₁.trans a).trans (.ofSet V hV)).trans j.symm with hi
  have h0 := apply_eq p ha hO' hV hj₁ hj₁s hi
  have hji (y : O) : j (i y) = a y := (h0 y).2.2
  have hnew (l : ι₁) {x : ℝ × (N₀ (e l)).Slice} (hx : 0 < x.1) :
      i ((W₁'.endAt (.inr l)).map x) = (W'.endAt (.inr (e l))).map x ∧
        a ((W₁'.endAt (.inr l)).map x) ∈ K := by
    have h2 := hW₂ l x hx
    rw [hj₁] at h2
    exact ⟨j.injOn (p.source_eq ▸ mem_univ _) (p.source_eq ▸ mem_univ _) ((hji _).trans h2),
      h2 ▸ p.apply_inr_mem _ x hx⟩
  have hnew' (l : ι₁) {x : ℝ × (N₀ (e l)).Slice} (hx : 0 < x.1) :
      a.symm (j ((W'.endAt (.inr (e l))).map x)) = j₁ ((W₁'.endAt (.inr l)).map x) := by
    rw [← hW₂ l x hx]
    exact a.left_inv (ha.ge (mem_univ _))
  have hql (l : ι₁) : q (e l) ∈ a.target := hq l ▸ a.map_source (ha.ge (mem_univ _))
  have hB : F₁'.IsBundleMap F₁ j₁ (fun y => if a y ∈ K then p.turn (i y) else .refl ℝ ℍ[ℝ])
      (fun y => if a y ∈ K then p.matrix (i y) else 1)
      fun y => if a y ∈ K then p.shift (i y) else 0 := by
    refine isBundleMap_of_forall (fun y _ => ?_) (fun y x z => ?_) fun y k => ?_
    · by_cases hy : a y ∈ V
      · refine ⟨_, _, _, _, (p.isBundleMap.comp_isIdentification h₂).trans_isIdentification hF.symm,
          ⟨⟨(h0 y).1.2 hy, p.source_eq.ge (mem_univ _)⟩, ?_⟩,
          fun z hz => ⟨hj₁s.ge (mem_univ z), ?_, ?_⟩⟩
        · show j (i y) ∈ (a.trans (.ofSet V hV)).target
          rw [hji]
          exact (a.trans (.ofSet V hV)).map_source ⟨ha.ge (mem_univ _), hy⟩
        · show j₁ z = a.symm (j (i z))
          rw [hj₁, hji, a.left_inv (ha.ge (mem_univ _))]
        · by_cases hzK : a z ∈ K
          · rw [if_pos hzK, if_pos hzK, if_pos hzK]
            exact ⟨rfl, rfl, rfl⟩
          · rw [if_neg hzK, if_neg hzK, if_neg hzK]
            exact p.eq_of_notMem ((hji z).symm ▸ hzK)
      · refine ⟨_, _, _, _, isBundleMap_of_isIdentification h₁, ⟨hj₁s.ge (mem_univ y), ?_⟩,
          fun z hz => ⟨hz.1, rfl, ?_⟩⟩
        · show a (j₁ y) ∉ K
          rw [hj₁]
          exact fun h => hy (hKV h)
        · have hzK : a z ∉ K := fun h => hz.2 ((congrArg (a · ∈ K) (hj₁ z)).mpr h)
          rw [if_neg hzK, if_neg hzK, if_neg hzK]
          exact ⟨rfl, rfl, rfl⟩
    · split_ifs
      exacts [p.isBundleMap.map_mul _ x z, rfl]
    · split_ifs
      exacts [p.isBundleMap.re_eq_zero _ k, rfl]
  refine ⟨j₁, T₁', F₁', W₁', hj₁, ⟨{
    source_eq := hj₁s
    target_eq := ?_
    injective := ?_
    isPositive := ?_
    turn := fun y => if a y ∈ K then p.turn (i y) else .refl ℝ ℍ[ℝ]
    matrix := fun y => if a y ∈ K then p.matrix (i y) else 1
    shift := fun y => if a y ∈ K then p.shift (i y) else 0
    isBundleMap := hB
    isClosed := hK.isClosed
    isCompact := hK
    mem_nhds := ?_
    time_nonpos := fun hx => hW _ (hKV hx)
    isIdentification := h₁
    eq_of_notMem := ?_
    apply_inl := hW₁
    apply_inr_mem := ?_
    tendsto := ?_
    exists_rays := ?_
    factor := fun y => if a y ∈ K then p.factor (i y) else 1
    factor_pos := ?_
    matrix_mul_transpose := ?_
    exists_factor_eq := ?_
    exists_static := ?_ }⟩, h₂, hW₂⟩
  · rw [hj₁t]
    ext x
    simp [hO, eq_comm]
  · exact fun k l h => he (p.injective ((hq k).trans ((congrArg a h).trans (hq l).symm)))
  · refine MetricFrame.isPositive_of_det_pos fun y hy => ?_
    obtain ⟨e, W, C, c, he⟩ := hB.exists_lift hy
    refine ⟨e, he.toIsLift, he.derivMatrix_eq ▸ ?_⟩
    split_ifs
    exacts [p.isBundleMap.det_pos p.isPositive (p.source_eq ▸ mem_univ _), by simp]
  · exact fun l => haL.continuousAt.preimage_mem_nhds (hq l ▸ p.mem_nhds (e l))
  · intro y hy
    rw [mem_preimage, hj₁] at hy
    exact ⟨if_neg hy, if_neg hy, if_neg hy⟩
  · intro l x hx
    rw [mem_preimage, hj₁]
    exact (hnew l hx).2
  · intro l
    have h3 := (a.symm.continuousAt (hql l)).tendsto.comp (p.tendsto (e l))
    rw [hq, a.left_inv (ha.ge (mem_univ _))] at h3
    refine h3.congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 0)] with x hx using hnew' l hx
  · intro l
    obtain ⟨P, ρ, hρ, hP, h3⟩ := p.exists_rays (e l)
    obtain ⟨f, hf⟩ := hF.symm.toIsIdentification (q (e l))
      ⟨hKV (mem_of_mem_nhds (p.mem_nhds _)), hql l⟩
    obtain ⟨P', hP', h4⟩ := hf.toIsLift.exists_rays hP (p.tendsto (e l)) h3
    exact ⟨P', ρ, hρ, hP', fun θ hθ => (h4 θ hθ).imp fun y hy t ht => (hy t ht).trans (hnew' l ht)⟩
  · intro y
    split_ifs
    exacts [p.factor_pos _, one_pos]
  · intro y
    split_ifs
    exacts [p.matrix_mul_transpose _, by simp]
  · refine fun l => (p.exists_factor_eq (e l)).imp fun r hr x hx => ?_
    obtain ⟨h2, h3⟩ := hnew l hx
    rw [if_pos h3, h2, hr x hx]
  · obtain ⟨A, R, hA, hβ⟩ := p.exists_static
    obtain ⟨B, hB, hBA⟩ := QuaternionBundle.exists_isConnection_eqOn (F := F₁) (A := A ∘ a)
      hK.isClosed (hV.preimage haL) (fun x hx => hKV hx) fun x hx =>
        ⟨(hF.forms.isSmoothAt_comp_iff ⟨ha.ge (mem_univ x), hx⟩).2 (hA.1.isSmoothAt _),
          fun i => hA.2 _ i⟩
    refine ⟨B, max R 0, hB, fun l => (hβ (e l)).imp fun β h x y hx hy => ?_⟩
    obtain ⟨h2, h3⟩ := hnew l ((le_max_right R 0).trans_lt hx)
    subst hy
    rw [if_pos h3, if_pos h3, if_pos h3, hj₁, hBA h3, ← h x _ ((le_max_left R 0).trans_lt hx) rfl,
      h2, Function.comp_apply, ← hji, h2]

end FurtherProofs.Orbifold
