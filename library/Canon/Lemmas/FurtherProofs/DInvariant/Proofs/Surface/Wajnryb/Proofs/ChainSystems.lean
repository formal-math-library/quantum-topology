import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.GenusTwoCrossings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Commute
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Crossing
import Canon.Surface.CurveChain
import Canon.Surface.CutSystem.Action
import Canon.Surface.CutSystem.MoveGraph

/-!
# Cut systems along a chain

In a chain of `2 g` curves on a closed surface of genus `g` the odd curves up to `2 j - 1` and the
even curves from `2 j + 2` form a cut system, and consecutive ones of these systems differ by a
simple move.  A twist about one of the curves has a representative keeping it, and so has a twist
about a disjoint curve.

## Main definitions

* `Surface.Wajnryb.IsAlternate g j i`: the label `i` belongs to the `j`-th system.
* `FurtherProofs.DInvariant.Surface.Wajnryb.alternateSystem`: the cut system.

## Main results

* `FurtherProofs.DInvariant.Surface.intersection_mk_eq_one_of_crossOnce`
* `FurtherProofs.DInvariant.Surface.Wajnryb.alternateSystem_adj`
* `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.exists_rep_image_eq_self`
* `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.exists_rep_image_eq_of_disjoint`
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- Classes of curves that cross once have intersection number one. -/
theorem intersection_mk_eq_one_of_crossOnce (Sg : ClosedOriented S g) {a b : Set S}
    (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b) (h : CrossOnce a b) :
    (CurveClass.mk a ha).intersection (CurveClass.mk b hb) = 1 := by
  have := Sg.isOfType.compactSpace
  rw [CurveClass.intersection_mk]
  refine GenusTwo.geometricIntersection_eq_one h (Order.one_le_iff_ne_zero.2 fun h0 => ?_)
  obtain ⟨b', hb', hcard⟩ := exists_isotopic_encard_inter_eq a b
  rw [h0, Set.encard_eq_zero, ← Set.disjoint_iff_inter_eq_empty] at hcard
  obtain ⟨a₀, F, hF, hF0, -, hF1⟩ :=
    exists_isotopy_image_eq_smooth isClosed_empty ha (disjoint_empty a)
  have hiso := fun K : Set S => IsotopicWithCompactSupport.of_family F hF hF0 isCompact_univ
    (fun _ y hy => absurd trivial hy) K
  refine not_disjoint_of_crossOnce Sg.orientation a₀ (hb.image (F 1).isEmbedding)
    (hF1 ▸ (crossOnce_image_homeomorph (F 1)).2 h) (a := a) (b := b') (hF1 ▸ hiso a)
    ((hiso b).symm.trans hb') hcard

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- Classes of disjoint curves have intersection number zero. -/
theorem intersection_mk_eq_zero_of_disjoint {a b : Set S}
    (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b) (h : Disjoint a b) :
    (CurveClass.mk a ha).intersection (CurveClass.mk b hb) = 0 := by
  rw [CurveClass.intersection_mk]
  refine le_antisymm ?_ zero_le
  exact (geometricIntersection_le_encard_inter_self a b).trans
    (by rw [disjoint_iff_inter_eq_empty.1 h, encard_empty])

/-- A twist has a representative carrying its curve onto itself. -/
theorem IsLeftDehnTwist.exists_rep_image_eq_self {o : Manifold.Orientation (𝓡 2) S} {c : Set S}
    {φ : HomeoMod o (∅ : Set S)} (h : IsLeftDehnTwist o c φ) :
    ∃ F : homeoGroup o (∅ : Set S), (QuotientGroup.mk F : HomeoMod o (∅ : Set S)) = φ ∧
      (F : S ≃ₜ S) '' c = c := by
  obtain ⟨a, F, f, c₀, hF, hf, hca, rfl⟩ := h
  obtain ⟨e, he, -, -, -, hcore, f₁, hf₁, hcl⟩ :=
    exists_band_of_isDehnTwist hf isOpen_univ (subset_univ c₀)
  have hcl' : (QuotientGroup.mk f₁⁻¹ : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f := by
    rw [QuotientGroup.mk_inv, hcl, inv_inv]
  set F₁ : homeoGroup o (∅ : Set S) := ⟨_, diffeoGroup_le_homeoGroup ∅ (f₁⁻¹).2⟩
  refine ⟨a * F₁ * a⁻¹, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      HomeoMod.mk_eq_mk_of_mod (F := F₁) rfl hF hcl']
  have key : (f₁ : S ≃ₜ S).symm '' c₀ = c₀ := by
    have h1 : (f₁ : S ≃ₜ S) '' c₀ = c₀ := by
      rw [← hcore, ← range_comp]
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t + (1 : ℤ) * Canon.Band.step 0, by
          simp only [comp_apply, hf₁, Canon.Band.twist_apply he, Canon.Band.shear]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t - (1 : ℤ) * Canon.Band.step 0, by
          simp only [comp_apply, hf₁, Canon.Band.twist_apply he, Canon.Band.shear,
            sub_add_cancel]⟩
    conv_lhs => rw [← h1, ← image_comp, Homeomorph.symm_comp_self, image_id]
  show ((a : S ≃ₜ S) ∘ (f₁ : S ≃ₜ S).symm ∘ (a : S ≃ₜ S).symm) '' c = c
  rw [← hca, image_comp, image_comp, ← image_comp ((a : S ≃ₜ S).symm) (a : S ≃ₜ S),
    Homeomorph.symm_comp_self, image_id, key]

/-- A twist has a representative keeping a curve disjoint from its own. -/
theorem IsLeftDehnTwist.exists_rep_image_eq_of_disjoint {o : Manifold.Orientation (𝓡 2) S}
    {c a : Set S} {φ : HomeoMod o (∅ : Set S)} (h : IsLeftDehnTwist o c φ)
    (ha : IsSimpleClosedCurve a) (hca : Disjoint c a) :
    ∃ F : homeoGroup o (∅ : Set S), (QuotientGroup.mk F : HomeoMod o (∅ : Set S)) = φ ∧
      (F : S ≃ₜ S) '' a = a := by
  obtain ⟨η, hη, hr⟩ := id ha
  obtain ⟨F, hF, hfix⟩ := h.exists_rep_supported
    (hr ▸ (isCompact_range hη.continuous).isClosed).isOpen_compl hca.subset_compl_right
  exact ⟨F, hF, by rw [EqOn.image_eq (f₂ := id) fun x hx => hfix x fun h => h hx, image_id]⟩

namespace Wajnryb

variable (g) in
/-- The labels of the `j`-th system: odd up to `2 j`, even beyond. -/
def IsAlternate (j i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ 2 * g ∧ (i ≤ 2 * j ∧ Odd i ∨ 2 * j < i ∧ Even i)

/-- The label in position `p` of the `j`-th system, so ordered that each has a dual curve
avoiding those before it. -/
def alternateLabel (g j p : ℕ) : ℕ := if p < j then 2 * p + 1 else 2 * (g + j - p)

/-- The label of the curve dual to that in position `p`. -/
def dualLabel (g j p : ℕ) : ℕ := if p < j then 2 * p + 2 else 2 * (g + j - p) - 1

variable {c : ℕ → Set S}

section Chain

variable {X : Type*} [TopologicalSpace X] {a : ℕ → Set X}

/-- A member of a chain indexed from one is a simple closed curve. -/
theorem isSimpleClosedCurve_chain (hc : IsCurveChain fun i : Fin (2 * g) => a (i + 1)) {i : ℕ}
    (hi : 1 ≤ i) (hi' : i ≤ 2 * g) : IsSimpleClosedCurve (a i) := by
  have h := hc.isSimpleClosedCurve ⟨i - 1, by omega⟩
  rwa [show i - 1 + 1 = i by omega] at h

/-- Neighbours in a chain indexed from one cross once. -/
theorem crossOnce_chain (hc : IsCurveChain fun i : Fin (2 * g) => a (i + 1)) {i : ℕ}
    (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * g) : CrossOnce (a i) (a (i + 1)) := by
  have h := hc.crossOnce ⟨i - 1, by omega⟩ ⟨i, by omega⟩ (by show i = i - 1 + 1; omega)
  simp only at h
  rwa [show i - 1 + 1 = i by omega] at h

/-- Members that are not neighbours are disjoint. -/
theorem disjoint_chain (hc : IsCurveChain fun i : Fin (2 * g) => a (i + 1)) {i k : ℕ}
    (hi : 1 ≤ i) (hi' : i ≤ 2 * g) (hk : 1 ≤ k) (hk' : k ≤ 2 * g)
    (h : i + 1 < k ∨ k + 1 < i) : Disjoint (a i) (a k) := by
  rcases h with h | h
  · have h' := hc.disjoint ⟨i - 1, by omega⟩ ⟨k - 1, by omega⟩
      (by show i - 1 + 2 ≤ k - 1; omega)
    simp only at h'
    rwa [show i - 1 + 1 = i by omega, show k - 1 + 1 = k by omega] at h'
  · have h' := hc.disjoint ⟨k - 1, by omega⟩ ⟨i - 1, by omega⟩
      (by show k - 1 + 2 ≤ i - 1; omega)
    simp only at h'
    rw [show i - 1 + 1 = i by omega, show k - 1 + 1 = k by omega] at h'
    exact h'.symm

end Chain

/-- Different members of a chain have different classes. -/
theorem chainClass_ne (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) {i k : ℕ} (hi : 1 ≤ i) (hik : i < k)
    (hk : k ≤ 2 * g) :
    CurveClass.mk (c i) (isSimpleClosedCurve_chain hc hi (by omega)) ≠
      CurveClass.mk (c k) (isSimpleClosedCurve_chain hc (by omega) hk) := by
  intro he
  obtain ⟨m, hm, hm', hmk⟩ : ∃ m, 1 ≤ m ∧ m ≤ 2 * g ∧
      ((m = k + 1 ∧ i + 1 < m) ∨ (m + 1 = i ∧ m + 1 < k) ∨ (m = i + 1 ∧ m + 1 < k)) := by
    by_cases hk2 : k < 2 * g
    · exact ⟨k + 1, by omega, by omega, by omega⟩
    · by_cases hi2 : 1 < i
      · exact ⟨i - 1, by omega, by omega, by omega⟩
      · exact ⟨i + 1, by omega, by omega, by omega⟩
  have hsm := isSimpleClosedCurve_chain hc hm hm'
  have h0 := fun (p : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 2 * g) (h : p + 1 < m ∨ m + 1 < p) =>
    intersection_mk_eq_zero_of_disjoint (isSimpleClosedCurve_chain hc hp hp') hsm
      (disjoint_chain hc hp hp' hm hm' h)
  rcases hmk with ⟨rfl, h⟩ | ⟨h', h⟩ | ⟨rfl, h⟩
  · have h1 := intersection_mk_eq_one_of_crossOnce Sg (isSimpleClosedCurve_chain hc (by omega) hk)
      hsm (crossOnce_chain hc (by omega) hm')
    rw [← he, h0 i hi (by omega) (by omega)] at h1
    exact zero_ne_one h1
  · subst h'
    have h1 := intersection_mk_eq_one_of_crossOnce Sg (isSimpleClosedCurve_chain hc hi (by omega))
      hsm (crossOnce_chain hc hm (by omega)).symm
    rw [he, h0 k (by omega) hk (by omega)] at h1
    exact zero_ne_one h1
  · have h1 := intersection_mk_eq_one_of_crossOnce Sg (isSimpleClosedCurve_chain hc hi (by omega))
      hsm (crossOnce_chain hc hi hm')
    rw [he, h0 k (by omega) hk (by omega)] at h1
    exact zero_ne_one h1

/-- The labels of a system are those in the `g` positions. -/
theorem isAlternate_iff {j i : ℕ} :
    IsAlternate g j i ↔ ∃ p < g, alternateLabel g j p = i := by
  unfold IsAlternate alternateLabel
  constructor
  · rintro ⟨h1, h2, ⟨h, k, rfl⟩ | ⟨h, k, rfl⟩⟩
    · exact ⟨k, by omega, by rw [if_pos (by omega)]⟩
    · exact ⟨g + j - k, by omega, by rw [if_neg (by omega)]; omega⟩
  · rintro ⟨p, hp, rfl⟩
    split
    · exact ⟨by omega, by omega, .inl ⟨by omega, p, rfl⟩⟩
    · exact ⟨by omega, by omega, .inr ⟨by omega, g + j - p, by omega⟩⟩

/-- The curves in the first `n` positions do not separate. -/
theorem isPreconnected_compl_alternate (Sg : ClosedOriented S g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) {j n : ℕ} (hn : n ≤ g) :
    IsClosed (⋃ p ∈ Iio n, c (alternateLabel g j p)) ∧
      IsPreconnected (⋃ p ∈ Iio n, c (alternateLabel g j p))ᶜ := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  have hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source := fun x =>
    let ⟨Φ, hx⟩ := Canon.exists_complexChart x; ⟨Φ.toOpenPartialHomeomorph, hx⟩
  induction n with
  | zero => exact ⟨by simp, by simpa using (isPreconnected_univ : IsPreconnected (univ : Set S))⟩
  | succ n ih =>
    obtain ⟨hK, hKc⟩ := ih (by omega)
    have hU : (⋃ p ∈ Iio (n + 1), c (alternateLabel g j p)) =
        (⋃ p ∈ Iio n, c (alternateLabel g j p)) ∪ c (alternateLabel g j n) := by
      rw [show Iio (n + 1) = insert n (Iio n) by ext; simp only [mem_Iio, mem_insert_iff]; omega,
        biUnion_insert, union_comm]
    have hl : 1 ≤ alternateLabel g j n ∧ alternateLabel g j n ≤ 2 * g ∧
        1 ≤ dualLabel g j n ∧ dualLabel g j n ≤ 2 * g := by
      unfold alternateLabel dualLabel; split <;> omega
    have ha := isSimpleClosedCurve_chain hc hl.1 hl.2.1
    rw [hU]
    refine ⟨hK.union
      (by obtain ⟨η, hη, hr⟩ := ha; exact hr ▸ (isCompact_range hη.continuous).isClosed),
      isPreconnected_compl_union_of_crossOnce hS hK hKc ha
        (isSimpleClosedCurve_chain hc hl.2.2.1 hl.2.2.2) ?_ ?_ ?_⟩
    · simp only [disjoint_iUnion₂_left, mem_Iio]
      intro p hp
      refine disjoint_chain hc ?_ ?_ hl.1 hl.2.1 ?_ <;> unfold alternateLabel <;>
        split <;> (try split) <;> omega
    · simp only [disjoint_iUnion₂_right, mem_Iio]
      intro p hp
      refine disjoint_chain hc hl.2.2.1 hl.2.2.2 ?_ ?_ ?_ <;> unfold alternateLabel <;>
        (try unfold dualLabel) <;> split <;> (try split) <;> omega
    · unfold alternateLabel dualLabel
      split
      · exact crossOnce_chain hc (by omega) (by omega)
      · have h := crossOnce_chain hc (i := 2 * (g + j - n) - 1) (by omega) (by omega)
        rw [show 2 * (g + j - n) - 1 + 1 = 2 * (g + j - n) by omega] at h
        exact h.symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The classes of the labels of a system are those of the curves in its positions. -/
theorem alternateCurves_eq (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) (j : ℕ) :
    {a : CurveClass S | ∃ (i : ℕ) (h : IsSimpleClosedCurve (c i)), IsAlternate g j i ∧
        a = CurveClass.mk (c i) h} =
      range fun p : Fin g => CurveClass.mk _ (isSimpleClosedCurve_chain hc
        (isAlternate_iff.2 ⟨p, p.2, rfl⟩ : IsAlternate g j (alternateLabel g j p)).1
        (isAlternate_iff.2 ⟨p, p.2, rfl⟩ : IsAlternate g j (alternateLabel g j p)).2.1) := by
  ext a
  constructor
  · rintro ⟨i, h, hi, rfl⟩
    obtain ⟨p, hp', rfl⟩ := isAlternate_iff.1 hi
    exact ⟨⟨p, hp'⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, isAlternate_iff.2 ⟨p, p.2, rfl⟩, rfl⟩

/-- The alternate curves of a chain as a cut system. -/
def alternateSystem (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) {j : ℕ} (hj : j ≤ g) :
    CutSystem S g where
  isOfType := Sg.isOfType
  curves := {a | ∃ (i : ℕ) (h : IsSimpleClosedCurve (c i)), IsAlternate g j i ∧
    a = CurveClass.mk (c i) h}
  ncard_curves := by
    have hp : ∀ p : Fin g, IsAlternate g j (alternateLabel g j p) := fun p =>
      isAlternate_iff.2 ⟨p, p.2, rfl⟩
    let f : Fin g → CurveClass S := fun p =>
      CurveClass.mk _ (isSimpleClosedCurve_chain hc (hp p).1 (hp p).2.1)
    have hf : Injective f := fun p q h => by
      rcases lt_trichotomy (alternateLabel g j p) (alternateLabel g j q) with hlt | he | hlt
      · exact absurd h (chainClass_ne Sg hg hc (hp p).1 hlt (hp q).2.1)
      · refine Fin.ext ?_
        have := p.2; have := q.2
        unfold alternateLabel at he
        split at he <;> split at he <;> omega
      · exact absurd h.symm (chainClass_ne Sg hg hc (hp q).1 hlt (hp p).2.1)
    rw [alternateCurves_eq hc j, ← image_univ, ncard_image_of_injective _ hf, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  exists_curves := by
    have hp : ∀ p : Fin g, IsAlternate g j (alternateLabel g j p) := fun p =>
      isAlternate_iff.2 ⟨p, p.2, rfl⟩
    refine ⟨fun p => c (alternateLabel g j p),
      fun p => isSimpleClosedCurve_chain hc (hp p).1 (hp p).2.1, fun p q hpq => ?_, ⟨?_, ?_⟩, ?_⟩
    · refine disjoint_chain hc (hp p).1 (hp p).2.1 (hp q).1 (hp q).2.1 ?_
      have := p.2; have := q.2; have : (p : ℕ) ≠ q := fun h => hpq (Fin.ext h)
      unfold alternateLabel; split <;> split <;> omega
    · -- the last dual curve leaves the union
      obtain ⟨k, hk⟩ : ∃ k, k + 1 = g := ⟨g - 1, by omega⟩
      have hd : 1 ≤ dualLabel g j k ∧ dualLabel g j k ≤ 2 * g := by
        unfold dualLabel; split <;> omega
      have hsub : ∀ p : Fin g, (p : ℕ) ≠ k →
          Disjoint (c (dualLabel g j k)) (c (alternateLabel g j p)) := fun p hpk => by
        refine disjoint_chain hc hd.1 hd.2 (hp p).1 (hp p).2.1 ?_
        have := p.2
        unfold alternateLabel dualLabel; split <;> split <;> omega
      have hx : CrossOnce (c (alternateLabel g j k)) (c (dualLabel g j k)) := by
        unfold alternateLabel dualLabel
        split
        · exact crossOnce_chain hc (by omega) (by omega)
        · have h := crossOnce_chain hc (i := 2 * (g + j - k) - 1) (by omega) (by omega)
          rw [show 2 * (g + j - k) - 1 + 1 = 2 * (g + j - k) by omega] at h
          exact h.symm
      obtain ⟨φ, hφ, hmeet, hka, hkd⟩ := hx
      refine ⟨φ (0, 1), fun hmem => ?_⟩
      obtain ⟨p, hpm⟩ := mem_iUnion.1 hmem
      have hd1 : φ (0, 1) ∈ c (dualLabel g j k) := by
        show ((0 : ℝ), (1 : ℝ)) ∈ φ ⁻¹' c (dualLabel g j k)
        rw [hkd]; rfl
      by_cases hpk : (p : ℕ) = k
      · have : ((0 : ℝ), (1 : ℝ)) ∈ φ ⁻¹' c (alternateLabel g j k) := by
          show φ (0, 1) ∈ c (alternateLabel g j k); rw [← hpk]; exact hpm
        rw [hka] at this
        exact one_ne_zero (this : (1 : ℝ) = 0)
      · exact disjoint_left.1 (hsub p hpk) hd1 hpm
    · have := (isPreconnected_compl_alternate (j := j) Sg hc le_rfl).2
      convert this using 2
      ext x
      simp only [mem_iUnion, mem_Iio]
      exact ⟨fun ⟨p, h⟩ => ⟨p, p.2, h⟩, fun ⟨p, h, h'⟩ => ⟨⟨p, h⟩, h'⟩⟩
    · exact alternateCurves_eq hc j

/-- The members of the system. -/
theorem mem_alternateSystem {Sg : ClosedOriented S g} {hg : 2 ≤ g}
    {hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)} {j : ℕ} {hj : j ≤ g}
    {a : CurveClass S} : a ∈ (alternateSystem Sg hg hc hj).curves ↔
      ∃ (i : ℕ) (h : IsSimpleClosedCurve (c i)), IsAlternate g j i ∧ a = CurveClass.mk (c i) h :=
  Iff.rfl

/-- Consecutive systems differ by a simple move. -/
theorem alternateSystem_adj (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) {j : ℕ} (hj : j + 1 ≤ g) :
    (CutSystem.moveGraph S g).Adj (alternateSystem Sg hg hc hj)
      (alternateSystem Sg hg hc (Nat.le_of_succ_le hj)) := by
  have h1 := isSimpleClosedCurve_chain hc (i := 2 * j + 1) (by omega) (by omega)
  have h2 := isSimpleClosedCurve_chain hc (i := 2 * j + 2) (by omega) (by omega)
  refine ⟨{a | ∃ (i : ℕ) (h : IsSimpleClosedCurve (c i)), IsAlternate g j i ∧ i ≠ 2 * j + 2 ∧
    a = CurveClass.mk (c i) h}, CurveClass.mk _ h1, CurveClass.mk _ h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, h, ⟨hi, hi', hi''⟩, hne, he⟩
    have : i ≠ 2 * j + 1 := by
      rintro rfl
      rcases hi'' with ⟨h, -⟩ | ⟨-, hev⟩
      · omega
      · exact Nat.not_even_iff_odd.2 ⟨j, rfl⟩ hev
    rcases Nat.lt_or_lt_of_ne this with hl | hl
    · exact chainClass_ne Sg hg hc hi hl (by omega) he.symm
    · exact chainClass_ne Sg hg hc (by omega) hl hi' he
  · rintro ⟨i, h, ⟨hi, hi', -⟩, hne, he⟩
    rcases Nat.lt_or_lt_of_ne hne with hl | hl
    · exact chainClass_ne Sg hg hc hi hl (by omega) he.symm
    · exact chainClass_ne Sg hg hc (by omega) hl hi' he
  · exact chainClass_ne Sg hg hc (i := 2 * j + 1) (by omega) (by omega) (by omega)
  · ext a
    simp only [mem_alternateSystem, mem_insert_iff, mem_ofPred_eq, IsAlternate]
    constructor
    · rintro ⟨i, h, ⟨hi, hi', hi''⟩, rfl⟩
      by_cases he : i = 2 * j + 1
      · subst he; exact .inl rfl
      · refine .inr ⟨i, h, ⟨hi, hi', ?_⟩, ?_, rfl⟩ <;>
          rcases hi'' with ⟨hh, k, rfl⟩ | ⟨hh, k, rfl⟩ <;>
            first
            | omega
            | exact .inl ⟨by omega, k, rfl⟩
            | exact .inr ⟨by omega, k, rfl⟩
    · rintro (rfl | ⟨i, h, ⟨hi, hi', hi''⟩, hne, rfl⟩)
      · exact ⟨_, h1, ⟨by omega, by omega, .inl ⟨by omega, j, rfl⟩⟩, rfl⟩
      · refine ⟨i, h, ⟨hi, hi', ?_⟩, rfl⟩
        rcases hi'' with ⟨hh, k, rfl⟩ | ⟨hh, k, rfl⟩
        · exact .inl ⟨by omega, k, rfl⟩
        · exact .inr ⟨by omega, k, rfl⟩
  · ext a
    simp only [mem_alternateSystem, mem_insert_iff, mem_ofPred_eq, IsAlternate]
    constructor
    · rintro ⟨i, h, hi, rfl⟩
      by_cases he : i = 2 * j + 2
      · subst he; exact .inl rfl
      · exact .inr ⟨i, h, hi, he, rfl⟩
    · rintro (rfl | ⟨i, h, hi, hne, rfl⟩)
      · exact ⟨_, h2, ⟨by omega, by omega, .inr ⟨by omega, j + 1, by omega⟩⟩, rfl⟩
      · exact ⟨i, h, hi, rfl⟩
  · exact intersection_mk_eq_one_of_crossOnce Sg h1 h2 (crossOnce_chain hc (by omega) (by omega))

end Wajnryb

end FurtherProofs.DInvariant.Surface
