/-
The orders of the local groups of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Open
import Canon.Lemmas.FurtherProofs.Orbifold.Singular
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.DoublePoint

/-!
# The orders of the local groups

Near a point of the manifold over an orbifold the number of points over the same regular point is
the order of the local group.  If these orders divide `8 / ν` on an orbifold of dimension four, then
the index which sequences of instantons lose in bubbles is a multiple of `ν`.

## Main definitions

* `FurtherProofs.Orbifold.HasOrderAt I q y`: the order of the local group at `y` divides `q`.
* `FurtherProofs.Orbifold.HasOrder q I X`: the orders of all local groups divide `q`.
* `FurtherProofs.Orbifold.HasIndexStep ν I X`: they divide `8 / ν`.

## Main results

* `FurtherProofs.Orbifold.HasOrderAt.exists_isUniformized`: small uniformised sets.
* `FurtherProofs.Orbifold.HasOrderAt.apply`: local homeomorphisms.
* `FurtherProofs.Orbifold.HasOrderAt.of_proj_eq`: the order can be seen at any point of a fibre.
* `FurtherProofs.Orbifold.hasOrderAt_two_iff`: groups of order at most two.
* `FurtherProofs.Orbifold.HasIndexStep.exists_isUniformized`: small uniformised sets.
-/

open scoped Manifold ContDiff Topology
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {q r : ℕ} {y : Cover I X}

variable (I) in
/-- The order of the local group at the point `y` of the manifold divides `q`: near `y` this is the
number of points over the same regular point. -/
def HasOrderAt (q : ℕ) (y : Cover I X) : Prop :=
  ∀ O ∈ 𝓝 y, ∃ W ∈ 𝓝 y, W ⊆ O ∧ ∀ u ∈ W, u ∈ regular → (W ∩ proj ⁻¹' {proj u}).ncard ∣ q

/-- The orders of the local groups divide `q`. -/
def HasOrder (q : ℕ) (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [OrbifoldSpace I X] : Prop :=
  ∀ y : Cover I X, HasOrderAt I q y

theorem HasOrderAt.of_dvd (h : HasOrderAt I q y) (hq : q ∣ r) : HasOrderAt I r y := fun O hO => by
  obtain ⟨W, hW, hWO, h1⟩ := h O hO
  exact ⟨W, hW, hWO, fun u hu hr => (h1 u hu hr).trans hq⟩

/-- **Small uniformised sets** have a number of moves which divides `q`. -/
theorem HasOrderAt.exists_isUniformized [I.Boundaryless] (h : HasOrderAt I q y)
    {O : Set (Cover I X)} (hO : O ∈ 𝓝 y) :
    ∃ W s, y ∈ W ∧ W ⊆ O ∧ IsUniformized W s ∧ s.card ∣ q := by
  obtain ⟨W, s, hy, hWO, hW, hs⟩ := exists_isUniformized_centred hO
  obtain ⟨V, hV, hVW, h1⟩ := h W (hW.isOpen.mem_nhds hy)
  have h2 : ∀ᶠ u in 𝓝 y, ∀ m ∈ s, move m u ∈ V := (Finset.eventually_all s).2 fun m hm => by
    have h3 := (move m).continuousAt (hW.subset_source hm hy)
    rw [ContinuousAt, hs m hm] at h3
    exact h3 hV
  obtain ⟨u, hu, hr⟩ := dense_regular.inter_nhds_nonempty
    (Filter.inter_mem (Filter.inter_mem h2 hV) (hW.isOpen.mem_nhds hy))
  refine ⟨W, s, hy, hWO, hW, ?_⟩
  have h3 : V ∩ proj ⁻¹' {proj u} = W ∩ proj ⁻¹' {proj u} := by
    refine subset_antisymm (inter_subset_inter_left _ hVW) fun z hz => ⟨?_, hz.2⟩
    obtain ⟨m, hm, rfl⟩ := hW.surjOn hr.2 hz
    exact hr.1.1 m hm
  have h4 := h1 u hr.1.2 hu
  rwa [h3, ncard, hW.encard_eq hr.2 hu, ENat.toNat_natCast] at h4

/-- **Local homeomorphisms** over maps of orbifolds which are injective keep the orders. -/
theorem HasOrderAt.apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace J Y] (h : HasOrderAt I q y)
    {e : OpenPartialHomeomorph (Cover I X) (Cover J Y)} (hy : y ∈ e.source)
    (he : ∀ u ∈ e.source, ∀ v ∈ e.source, (proj (e u) : Y) = proj (e v) ↔ (proj u : X) = proj v)
    (hr : ∀ u ∈ e.source, e u ∈ regular → u ∈ regular) : HasOrderAt J q (e y) := fun O hO => by
  obtain ⟨W, hW, hWO, h1⟩ := h (e.source ∩ e ⁻¹' O)
    (Filter.inter_mem (e.open_source.mem_nhds hy) ((e.continuousAt hy).preimage_mem_nhds hO))
  refine ⟨e '' W, e.image_mem_nhds hy hW, image_subset_iff.2 fun u hu => (hWO hu).2, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ hu'
  have h2 : e '' W ∩ proj ⁻¹' {proj (e u)} = e '' (W ∩ proj ⁻¹' {proj u}) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨v, hv, rfl⟩, hvu⟩
      exact ⟨v, ⟨hv, (he _ (hWO hv).1 _ (hWO hu).1).1 hvu⟩, rfl⟩
    · rintro _ ⟨v, ⟨hv, hvu⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, (he _ (hWO hv).1 _ (hWO hu).1).2 hvu⟩
  rw [h2, (e.injOn.mono fun v hv => (hWO hv.1).1).ncard_image]
  exact h1 u hu (hr u (hWO hu).1 hu')

/-- **The order of the local group** at a point of the orbifold can be seen at any point over it. -/
theorem HasOrderAt.of_proj_eq (h : HasOrderAt I q y) {z : Cover I X} (e : (proj y : X) = proj z) :
    HasOrderAt I q z := by
  have key {φ : OpenPartialHomeomorph (Cover I X) (Cover I X)} {y} (h : HasOrderAt I q y)
      (hy : y ∈ φ.source) (hφ : ∀ u ∈ φ.source, (proj (φ u) : X) = proj u ∧
        (φ u ∈ regular ↔ u ∈ regular)) : HasOrderAt I q (φ y) :=
    h.apply hy (fun u hu v hv => by rw [(hφ u hu).1, (hφ v hv).1]) fun u hu => (hφ u hu).2.1
  have h0 (x : Cover I X) (u) (hu : u ∈ (move (base x)).source) :
      (proj (move (base x) u) : X) = proj u ∧ (move (base x) u ∈ regular ↔ u ∈ regular) :=
    ⟨proj_move _ hu, move_mem_regular_iff _ hu⟩
  have h1 : HasOrderAt I q (lift (proj y : X)) := by
    have h1 := (move (base y)).map_source (lift_mem_source y)
    have h2 := (move (base y)).left_inv (lift_mem_source y)
    rw [move_base] at h1 h2
    rw [← h2]
    refine key (φ := (move (base y)).symm) h h1 fun u hu => ?_
    have h3 := h0 y _ ((move (base y)).map_target hu)
    rw [(move (base y)).right_inv hu] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩
  exact move_base z ▸ key (e ▸ h1) (lift_mem_source z) (h0 z)

/-- **Cylinders** have the local groups of their slices. -/
theorem HasOrderAt.prod (h : HasOrderAt I q y) (t : ℝ) :
    HasOrderAt (X := ℝ × X) (𝓘(ℝ, ℝ).prod I) q (t, y) := fun O hO => by
  obtain ⟨U, hU, V, hV, hO⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨W, hW, hWV, h1⟩ := h V hV
  refine ⟨U ×ˢ W, prod_mem_nhds hU hW, (prod_mono_right hWV).trans hO,
    fun (u : ℝ × Cover I X) hu hr => ?_⟩
  have h2 : U ×ˢ W ∩ (proj : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X) → ℝ × X) ⁻¹' {(u.1, proj u.2)} =
      Prod.mk u.1 '' (W ∩ proj ⁻¹' {proj u.2}) := by
    refine subset_antisymm ?_ ?_
    · rintro ⟨s, v⟩ ⟨hv, hvu⟩
      exact ⟨v, ⟨hv.2, congrArg Prod.snd hvu⟩, Prod.ext (congrArg Prod.fst hvu).symm rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨hu.1, hv.1⟩, Prod.ext rfl hv.2⟩
  refine (congrArg (ncard · ∣ q) h2).mpr ?_
  rw [ncard_image_of_injective _ (Prod.mk_right_injective u.1)]
  exact h1 u.2 hu.2 hr.2

theorem HasOrder.prod (h : HasOrder q I X) : HasOrder q (𝓘(ℝ, ℝ).prod I) (ℝ × X) :=
  fun (y : ℝ × Cover I X) => (h y.2).prod y.1

/-- **Open parts** have the local groups of the orbifold. -/
theorem HasOrder.openPart (h : HasOrder q I X) (O : TopologicalSpace.Opens X) : HasOrder q I O :=
  fun (y : coverOver I O) U hU => by
  obtain ⟨W, hW, hWU, h1⟩ := h y.1 (Subtype.val '' U)
    ((coverOver I O).isOpenEmbedding'.isOpenMap.image_mem_nhds hU)
  refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt hW, fun z hz => ?_,
    fun u hu hr => ?_⟩
  · obtain ⟨w, hw, hwz⟩ := hWU hz
    rwa [← Subtype.ext hwz]
  · have h2 : Subtype.val '' (Subtype.val ⁻¹' W ∩ (proj : Cover I O → O) ⁻¹' {proj u}) =
        W ∩ proj ⁻¹' {proj u.1} := by
      refine subset_antisymm ?_ fun v hv => ?_
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨hv.1, congrArg Subtype.val hv.2⟩
      · have hvO : v ∈ coverOver I O := (congrArg (· ∈ O) hv.2).mpr u.2
        exact ⟨⟨v, hvO⟩, ⟨hv.1, Subtype.ext hv.2⟩, rfl⟩
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    exact (congrArg (ncard · ∣ q) h2).mpr (h1 u.1 hu hr)

/-- **Trivial local groups** are those at the points which are not singular. -/
theorem hasOrderAt_one_iff [I.Boundaryless] : HasOrderAt I 1 y ↔ proj y ∉ singularSet I X := by
  rw [proj_mem_singularSet]
  push Not
  refine ⟨fun h => ?_, fun ⟨W, hW, hi⟩ O hO => ?_⟩
  · obtain ⟨W, s, hy, -, hW, hs⟩ := h.exists_isUniformized Filter.univ_mem
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 (Nat.dvd_one.1 hs)
    refine ⟨W, hW.isOpen.mem_nhds hy, fun u hu v hv huv => ?_⟩
    obtain ⟨m, hm, hu'⟩ := hW.surjOn hu ⟨hu, rfl⟩
    obtain ⟨n, hn, hv'⟩ := hW.surjOn hu ⟨hv, huv.symm⟩
    rw [Finset.coe_singleton, mem_singleton_iff] at hm hn
    exact hu'.symm.trans ((hm.trans hn.symm) ▸ hv')
  · refine ⟨O ∩ W, Filter.inter_mem hO hW, inter_subset_left, fun u hu _ => ?_⟩
    rw [Nat.dvd_one, ncard_eq_one]
    exact ⟨u, subset_antisymm (fun v hv => hi hv.1.2 hu.2 hv.2) (singleton_subset_iff.2 ⟨hu, rfl⟩)⟩

/-- **Groups of order at most two.** -/
theorem hasOrderAt_two_iff [I.Boundaryless] : HasOrderAt I 2 y ↔ IsDoubleAt I y := by
  refine ⟨fun h => ?_, fun h O hO => ?_⟩
  · obtain ⟨W, s, hy, -, hW, hs⟩ := h.exists_isUniformized Filter.univ_mem
    refine ⟨W, hW.isOpen.mem_nhds hy, fun u hu => ?_⟩
    refine (encard_le_encard (hW.surjOn hu)).trans ((encard_image_le _ _).trans ?_)
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast Nat.le_of_dvd two_pos hs
  · obtain ⟨W, hW, h1⟩ := h
    refine ⟨O ∩ W, Filter.inter_mem hO hW, inter_subset_left, fun u hu _ => ?_⟩
    have h2 := (encard_le_encard
      (inter_subset_inter_left _ (inter_subset_right : O ∩ W ⊆ W))).trans (h1 u hu.2)
    have h3 : (O ∩ W ∩ proj ⁻¹' {(proj u : X)}).Finite := finite_of_encard_le_coe h2
    have h4 : (O ∩ W ∩ proj ⁻¹' {(proj u : X)}).ncard ≠ 0 :=
      (ncard_pos h3).2 ⟨u, hu, rfl⟩ |>.ne'
    rw [← h3.cast_ncard_eq] at h2
    have h5 : (O ∩ W ∩ proj ⁻¹' {(proj u : X)}).ncard ≤ 2 := by exact_mod_cast h2
    interval_cases h6 : (O ∩ W ∩ proj ⁻¹' {(proj u : X)}).ncard <;> simp_all

theorem hasOrder_two_iff [I.Boundaryless] : HasOrder 2 I X ↔ IsLocallyDouble I X :=
  forall_congr' fun _ => hasOrderAt_two_iff

/-- The orders of the local groups divide `8 / ν`.  On an orbifold of dimension four the index which
is lost in bubbles is then a multiple of `ν`: of four if the local groups have order at most two, of
two if their orders divide four. -/
structure HasIndexStep (ν : ℕ) (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [OrbifoldSpace I X] : Prop where
  dvd : ν ∣ 8
  hasOrder : HasOrder (8 / ν) I X

theorem IsLocallyDouble.hasIndexStep [I.Boundaryless] (h : IsLocallyDouble I X) :
    HasIndexStep 4 I X := ⟨by norm_num, hasOrder_two_iff.2 h⟩

namespace HasIndexStep

variable {ν μ : ℕ}

theorem of_dvd (h : HasIndexStep ν I X) (hμ : μ ∣ ν) : HasIndexStep μ I X :=
  ⟨hμ.trans h.dvd, fun y => (h.hasOrder y).of_dvd (Nat.div_dvd_div_left h.dvd hμ)⟩

theorem prod (h : HasIndexStep ν I X) : HasIndexStep ν (𝓘(ℝ, ℝ).prod I) (ℝ × X) :=
  ⟨h.dvd, h.hasOrder.prod⟩

theorem openPart (h : HasIndexStep ν I X) (O : TopologicalSpace.Opens X) : HasIndexStep ν I O :=
  ⟨h.dvd, h.hasOrder.openPart O⟩

/-- **Small uniformised sets** have at most `8 / ν` moves. -/
theorem exists_isUniformized [I.Boundaryless] (h : HasIndexStep ν I X) {O : Set (Cover I X)}
    (hO : O ∈ 𝓝 y) : ∃ W s, y ∈ W ∧ W ⊆ O ∧ IsUniformized W s ∧ ν * s.card ∣ 8 := by
  obtain ⟨W, s, hy, hWO, hW, hs⟩ := (h.hasOrder y).exists_isUniformized hO
  exact ⟨W, s, hy, hWO, hW, Nat.mul_dvd_of_dvd_div h.dvd hs⟩

end HasIndexStep

end FurtherProofs.Orbifold
