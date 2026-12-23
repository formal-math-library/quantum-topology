/-
The Chern class of a gluing of Euler structures.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.ClosedAction
import Canon.Lemmas.FurtherTheory.ChargeChern.PieceGluing

/-!
# The Chern class of a gluing

Let a closed three-manifold be cut along tori into pieces with collars.  The gluing of relative
vector fields on the pieces has the sum of their Chern classes as its Chern class, Turaev's formula
`c (e₀ ∪ e₁) = in₀ (c (e₀)) in₁ (c (e₁))`: the gluing of the opposite fields is opposite to the
gluing, and a field twisted along a knot inside a piece gives a twisted gluing.

## Main definitions

* `FurtherTheory.ChargeChern.IsWall`: pieces with collars and fields along their wall.

## Main results

* `FurtherTheory.ChargeChern.IsWall.homologous_glue`: gluings of homologous fields.
* `FurtherTheory.ChargeChern.IsWall.homologous_glue_neg`: the opposite of a gluing.
* `FurtherTheory.ChargeChern.IsWall.homologyAction_glue`: the Chern class of a gluing.
-/

universe u

open scoped Manifold ContDiff Topology
open Set SmoothEulerStructure AlgebraicTopology Manifold3.IsChargeStructure
open FurtherTheory.IsEulerChernClass

noncomputable section

namespace FurtherTheory.ChargeChern

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {R : ι → Set M} {S : Set M}
  {C : ι → Set (ℝ × ℝ × ℝ → M)} {B : ι → ∀ x : M, TangentSpace (𝓡 3) x}
  {V : ℝ → ∀ x : M, TangentSpace (𝓡 3) x}

/-- The pieces `R i` meet in the wall `S`, with the collar charts `C i`.  The field `B i` is a
non-negative multiple of the first coordinate field of the collars, and the fields `V t`, tangent to
the wall, turn from `V 0` to `-V 0` without ever being opposite to `B i` for `t = 1 / 2`. -/
structure IsWall (R : ι → Set M) (S : Set M) (C : ι → Set (ℝ × ℝ × ℝ → M))
    (B : ι → ∀ x : M, TangentSpace (𝓡 3) x) (V : ℝ → ∀ x : M, TangentSpace (𝓡 3) x) : Prop
    extends IsPieces R S where
  isPreconnected (i : ι) : IsPreconnected (R i)
  nonempty (i : ι) : (R i \ S).Nonempty
  notMem_wall {i : ι} {x : M} (hx : x ∈ interior (R i)) : x ∉ S
  exists_collar {i : ι} {x : M} (hx : x ∈ R i) (hS : x ∈ S) : ∃ c ∈ C i, ∃ p, p.2.2 = 0 ∧ c p = x
  injective {i : ι} {c : ℝ × ℝ × ℝ → M} (hc : c ∈ C i) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p)
  continuous_side (i : ι) : Continuous fun x => (⟨x, B i x⟩ : TangentBundle (𝓡 3) M)
  side_collar {i : ι} {c : ℝ × ℝ × ℝ → M} (hc : c ∈ C i) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) : ∃ b : ℝ, 0 ≤ b ∧ (p.2.2 = 0 → 0 < b) ∧
      B i (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p (b, 0, 0)
  side_off {i : ι} {x : M} (hx : x ∈ R i)
    (hc : ∀ c ∈ C i, ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 → x ≠ c p) : B i x = 0
  continuous_turn : Continuous fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle (𝓡 3) M)
  turn_one (x : M) : V 1 x = -V 0 x
  turn_collar {i : ι} {c : ℝ × ℝ × ℝ → M} (hc : c ∈ C i) {p : ℝ × ℝ × ℝ} (hp : p.2.2 = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (t = 1 / 2 → 0 < a ∨ b ≠ 0) ∧
      V t (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p (a, b, 0)

/-- The differential of a collar chart as a linear map, and its kernel. -/
theorem IsWall.eq_zero (hw : IsWall R S C B V) {i : ι} {c : ℝ × ℝ × ℝ → M} (hc : c ∈ C i)
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    ∃ D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v : ℝ × ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p v : EuclideanSpace ℝ (Fin 3)) = D v) ∧
      ∀ q, D q = 0 → q = 0 :=
  ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p, fun _ => rfl,
    fun _ hv => hw.injective hc hp (hv.trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p)).symm)⟩

/-- A field directed outside a piece is never opposite to a field tangent to the wall. -/
theorem IsWall.segment_ne_zero (hw : IsWall R S C B V) {i : ι} {A : Set M}
    {u : ∀ x : M, TangentSpace (𝓡 3) x} (hu : IsOutwardOn (C i) A u) {x : M} (hxA : x ∈ A)
    (hx : x ∈ R i) (hS : x ∈ S) {t β : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - β) • u x + β • V t x ≠ 0 := by
  obtain ⟨c, hc, p, hp, rfl⟩ := hw.exists_collar hx hS
  obtain ⟨v, hv, hv0⟩ := hu.2 c hc p hp hxA
  obtain ⟨a, b, hab, -, hV⟩ := hw.turn_collar hc hp ht
  obtain ⟨D, hD, hD0⟩ := hw.eq_zero hc (p := p) (by rw [hp]; exact ⟨le_rfl, zero_le_one⟩)
  intro h0
  have h1 : D ((1 - β) • v + β • ((a, b, 0) : ℝ × ℝ × ℝ)) = 0 := by
    rw [map_add, map_smul, map_smul, ← hD, ← hD]
    rw [hv, hV] at h0
    exact h0
  have h2 := hD0 _ h1
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at h2
  obtain ⟨h3, h4, h5⟩ := h2
  obtain h6 : β = 1 := by
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · exact absurd h hv0.ne
  subst h6
  simp only [sub_self, zero_mul, one_mul, zero_add] at h3 h4
  rcases hab with h | h <;> contradiction

/-- The field that turns from an opposite field `ū` to `-u` on a piece, through the field `B`. -/
def turned (B ū u : ∀ x : M, TangentSpace (𝓡 3) x) (t : ℝ) (x : M) : TangentSpace (𝓡 3) x :=
  (1 : ℝ) • ((1 - t) • ū x + (-t) • u x) + (t * (1 - t)) • B x

/-- On a collar the turning field in the coordinates. -/
theorem IsWall.exists_turned_eq (hw : IsWall R S C B V) {i : ι}
    {u ū : ∀ x : M, TangentSpace (𝓡 3) x} (h : IsOppositeOn (C i) (R i) u ū)
    {c : ℝ × ℝ × ℝ → M} (hc : c ∈ C i) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (0 : ℝ) 1) (t : ℝ)
    {D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : ∀ v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p v : EuclideanSpace ℝ (Fin 3)) = D v) :
    ∃ b : ℝ, 0 ≤ b ∧ (p.2.2 = 0 → 0 < b) ∧ turned (B i) ū u t (c p) =
      D ((1 - t) * (Real.sin (Real.pi * p.2.2) + t * b), 0,
        t - (1 - t) * Real.cos (Real.pi * p.2.2)) := by
  obtain ⟨b, hb, hb0, hB⟩ := hw.side_collar hc hp
  obtain ⟨h1, h2⟩ := h.1 c hc p hp
  refine ⟨b, hb, hb0, ?_⟩
  have h3 : turned (B i) ū u t (c p) = (1 : ℝ) • ((1 - t) • (Real.cos (Real.pi * p.2.2) •
      D (0, 0, -1) + Real.sin (Real.pi * p.2.2) • D (1, 0, 0)) + (-t) • D (0, 0, -1)) +
        (t * (1 - t)) • D (b, 0, 0) := by
    rw [turned, h2, h1, hB, hD, hD, hD]
    rfl
  rw [h3]
  simp only [← map_smul, ← map_add]
  congr 1
  ext <;> simp <;> ring

/-- The turning field has no zeros. -/
theorem IsWall.turned_ne_zero (hw : IsWall R S C B V) {i : ι}
    {u ū : ∀ x : M, TangentSpace (𝓡 3) x} (hu : ∀ x ∈ R i, u x ≠ 0)
    (h : IsOppositeOn (C i) (R i) u ū) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : M} (hx : x ∈ R i) :
    turned (B i) ū u t x ≠ 0 := by
  by_cases hex : ∃ c ∈ C i, ∃ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 ∧ x = c p
  · obtain ⟨c, hc, p, hp, rfl⟩ := hex
    obtain ⟨D, hD, hD0⟩ := hw.eq_zero hc hp
    obtain ⟨b, hb, hb0, he⟩ := hw.exists_turned_eq h hc hp t hD
    rw [he]
    intro h0
    have h1 := hD0 _ h0
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h1
    obtain ⟨h1, -, h2⟩ := h1
    have hsin : 0 ≤ Real.sin (Real.pi * p.2.2) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hp.1) (mul_le_of_le_one_right Real.pi_pos.le hp.2)
    rcases mul_eq_zero.1 h1 with h3 | h3
    · have : t = 1 := by linarith
      rw [this] at h2
      norm_num at h2
    · have h4 : Real.sin (Real.pi * p.2.2) = 0 := by nlinarith [mul_nonneg ht.1 hb]
      have h5 : t * b = 0 := by linarith
      rcases hp.1.eq_or_lt with h6 | h6
      · have h7 := hb0 h6.symm
        have h8 : t = 0 := by
          rcases mul_eq_zero.1 h5 with h | h
          · exact h
          · exact absurd h h7.ne'
        rw [h8, ← h6] at h2
        norm_num at h2
      · rcases hp.2.eq_or_lt with h7 | h7
        · rw [h7, mul_one, Real.cos_pi] at h2
          norm_num at h2
        · exact absurd h4 (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h6)
            (mul_lt_of_lt_one_right Real.pi_pos h7)).ne'
  · simp only [not_exists, not_and] at hex
    have h1 := h.2 x hx fun c hc p hp e => hex c hc p hp e
    have h2 := hw.side_off hx fun c hc p hp e => hex c hc p hp e
    have h3 : turned (B i) ū u t x = -u x := by
      rw [turned, h1, h2, smul_zero, add_zero, one_smul, smul_neg, neg_smul, ← neg_add, ← add_smul,
        sub_add_cancel, one_smul]
    rw [h3]
    exact neg_ne_zero.2 (hu x hx)

/-- On the wall the turning field is never opposite to the turning tangent field. -/
theorem IsWall.turned_segment_ne_zero (hw : IsWall R S C B V) {i : ι}
    {u ū : ∀ x : M, TangentSpace (𝓡 3) x} (h : IsOppositeOn (C i) (R i) u ū) {t β : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) {x : M} (hx : x ∈ R i) (hS : x ∈ S) :
    (1 - β) • turned (B i) ū u t x + β • V t x ≠ 0 := by
  obtain ⟨c, hc, p, hp, rfl⟩ := hw.exists_collar hx hS
  have hp' : p.2.2 ∈ Icc (0 : ℝ) 1 := by rw [hp]; exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨D, hD, hD0⟩ := hw.eq_zero hc hp'
  obtain ⟨b, hb, hb0, he⟩ := hw.exists_turned_eq h hc hp' t hD
  obtain ⟨a, d, had, ha, hV⟩ := hw.turn_collar hc hp ht
  rw [he, hV, hD, hp, mul_zero, Real.sin_zero, Real.cos_zero]
  intro h0
  have h1 := hD0 ((1 - β) • ((1 - t) * (0 + t * b), (0 : ℝ), t - (1 - t) * 1) + β • (a, d, 0)) (by
    rw [map_add, map_smul, map_smul]
    exact h0)
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zero_add, mul_one] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  have hb1 := hb0 hp
  rcases mul_eq_zero.1 h3 with h4 | h4
  · obtain rfl : β = 1 := by linarith
    simp only [sub_self, zero_mul, one_mul, zero_add] at h1 h2
    rcases had with h | h <;> contradiction
  · obtain rfl : t = 1 / 2 := by linarith
    rcases hβ.1.eq_or_lt with h5 | h5
    · rw [← h5] at h1
      norm_num at h1
      linarith
    · have h6 : d = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h h5.ne'
        · exact h
      have h7 : 0 < a := (ha rfl).resolve_right fun h => h h6
      nlinarith [mul_pos h5 h7, mul_nonneg (sub_nonneg.2 hβ.2) hb1.le]

variable {a b : ι → ∀ x : M, TangentSpace (𝓡 3) x} {g g' : M → ℝ}

/-- Relative fields on the pieces are continuous and without zeros. -/
theorem isPieceField_of_isRelativeOn (ha : ∀ i, IsRelativeOn (C i) (R i) (a i)) :
    IsPieceField R a := fun i => ⟨(ha i).1, (ha i).2.1⟩

variable [CompactSpace M] [TopologicalSpace.MetrizableSpace M] [Finite ι]

/-- Relative fields on the pieces are glued near the wall. -/
theorem IsWall.exists_isCut [Nonempty ι] (hw : IsWall R S C B V)
    (ha : ∀ i, IsRelativeOn (C i) (R i) (a i)) {Q : Set M} (hQ : IsOpen Q) (hSQ : S ⊆ Q) :
    ∃ g, IsCut R S a (V 0) g ∧ ∀ x ∉ Q, g x = 0 := by
  obtain ⟨x₀, -, hx₀⟩ := hw.nonempty (Classical.arbitrary ι)
  obtain ⟨g, hg, hgQ, -⟩ := ChargeChern.exists_isCut hw.toIsPieces hx₀ (F := fun _ => a)
    (W := fun _ => V 0) (fun i => (ha i).1.comp continuousOn_snd fun p hp => hp.2.1)
    (hw.continuous_turn.comp (f := fun p : ℝ × M => ((0 : ℝ), p.2)) (by fun_prop)).continuousOn
    (fun _ _ i x hx hS β _ => hw.segment_ne_zero (ha i).2 hx hx hS ⟨le_rfl, zero_le_one⟩) hQ hSQ
  exact ⟨g, hg 0 ⟨le_rfl, zero_le_one⟩, hgQ⟩

open Classical in
/-- Homologous relative fields on the pieces have homologous gluings. -/
theorem IsWall.homologous_glue (hw : IsWall R S C B V)
    (hab : ∀ i, HomologousOn (C i) (R i) (a i) (b i)) (hg : IsCut R S a (V 0) g)
    (hg' : IsCut R S b (V 0) g') :
    Homologous (𝓡 3) (glue R g a (V 0)) (glue R g' b (V 0)) := by
  have hV : Continuous fun x => (⟨x, V 0 x⟩ : TangentBundle (𝓡 3) M) :=
    hw.continuous_turn.comp (Continuous.prodMk_right 0)
  have := Fintype.ofFinite ι
  let c : Finset ι → ι → ∀ x : M, TangentSpace (𝓡 3) x := fun s i => if i ∈ s then b i else a i
  have hc : ∀ s i, IsRelativeOn (C i) (R i) (c s i) := fun s i => by
    by_cases hi : i ∈ s
    · simpa only [c, hi, if_true] using (hab i).2.1
    · simpa only [c, hi, if_false] using (hab i).1
  suffices H : ∀ s : Finset ι, ∀ k, IsCut R S (c s) (V 0) k →
      Homologous (𝓡 3) (glue R g a (V 0)) (glue R k (c s) (V 0)) by
    have h1 : c Finset.univ = b := by
      funext i
      simp [c]
    have h2 := H Finset.univ g'
    rw [h1] at h2
    exact h2 hg'
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    have h1 : c ∅ = a := by
      funext i
      simp [c]
    rw [h1] at hk ⊢
    exact homologous_glue_of_isCut hw.toIsPieces hg hk
      (isPieceField_of_isRelativeOn fun i => (hab i).1) hV
  | @insert j s hj ih =>
    intro k hk
    have : Nonempty ι := ⟨j⟩
    obtain ⟨k', hk', -⟩ := hw.exists_isCut (hc s) isOpen_univ (subset_univ S)
    refine (ih k' hk').trans ?_
    obtain ⟨x₀, hx₀, hx₀S⟩ := hw.nonempty j
    obtain ⟨F, hF, hFo, hF01⟩ := (hab j).2.2 x₀ hx₀
    have hcomp : connectedComponentIn (R j) x₀ = R j :=
      (connectedComponentIn_subset _ _).antisymm
        ((hw.isPreconnected j).subset_connectedComponentIn hx₀ subset_rfl)
    rw [hcomp] at hF hFo hF01
    have hne : ∀ i, i ≠ j → c (insert j s) i = c s i := fun i hi => by
      simp [c, Finset.mem_insert, hi]
    have hdiff : R j ∩ {x₀}ᶜ = R j \ {x₀} := rfl
    refine ChargeChern.homologous_glue hw.toIsPieces hx₀S
      (F := fun t i => if i = j then F t else c s i) (V := fun _ => V 0) (fun i => ?_)
      (hV.comp continuous_snd) (fun t ht i x hx hxx => ?_) (fun t ht i x hx hS β _ => ?_)
      (fun i x hx hxx => ?_) (fun i x hx hxx => ?_) (isPieceField_of_isRelativeOn (hc s))
      (isPieceField_of_isRelativeOn (hc _)) hk' hk
    · by_cases hi : i = j
      · subst hi
        simpa only [if_true, hdiff] using hF
      · simp only [hi, if_false]
        exact (hc s i).1.comp continuousOn_snd fun p hp => hp.2.1
    · by_cases hi : i = j
      · subst hi
        simpa only [if_true] using (hFo t ht).1 x ⟨hx, hxx⟩
      · simpa only [hi, if_false] using (hc s i).2.1 x hx
    · by_cases hi : i = j
      · subst hi
        simpa only [if_true] using hw.segment_ne_zero (hFo t ht) ⟨hx, fun e => hx₀S (e ▸ hS)⟩ hx hS
          ⟨le_rfl, zero_le_one⟩
      · simpa only [hi, if_false] using hw.segment_ne_zero (hc s i).2 hx hx hS
          ⟨le_rfl, zero_le_one⟩
    · by_cases hi : i = j
      · subst hi
        simpa [c, hj] using (hF01 x ⟨hx, hxx⟩).1
      · simp only [hi, if_false]
    · by_cases hi : i = j
      · subst hi
        simpa [c] using (hF01 x ⟨hx, hxx⟩).2
      · simp only [hi, if_false, hne i hi]

/-- **The opposite of a gluing** is glued from the opposite fields. -/
theorem IsWall.homologous_glue_neg [Nonempty ι] (hw : IsWall R S C B V)
    (ha : ∀ i, IsRelativeOn (C i) (R i) (a i)) (hb : ∀ i, IsRelativeOn (C i) (R i) (b i))
    (hab : ∀ i, IsOppositeOn (C i) (R i) (a i) (b i)) (hg : IsCut R S a (V 0) g)
    (hg' : IsCut R S b (V 0) g') :
    Homologous (𝓡 3) (glue R g' b (V 0)) fun x => -glue R g a (V 0) x := by
  have hneg : (fun x => -glue R g a (V 0) x) = glue R g (fun i x => -a i x) (V 1) := by
    funext x
    obtain ⟨i, hi⟩ := hw.exists_mem x
    have hS : ∀ x ∈ S, g x = 1 := fun x hx => (hg.eq_one_iff x).2 hx
    rw [glue_apply hw.toIsPieces hS _ _ hi, glue_apply hw.toIsPieces hS _ _ hi, hw.turn_one,
      smul_neg, smul_neg, neg_add]
  have hg₁ : IsCut R S (fun i x => -a i x) (V 1) g :=
    ⟨hg.continuous, hg.mem_Icc, hg.eq_one_iff, fun {i x} hx h0 β hβ => by
      rw [hw.turn_one, smul_neg, smul_neg, ← neg_add]
      exact neg_ne_zero.2 (hg.segment_ne_zero hx h0 hβ)⟩
  have hnega : IsPieceField R fun i x => -a i x := fun i =>
    ⟨Manifold.continuousOn_tangent_neg (ha i).1, fun x hx => neg_ne_zero.2 ((ha i).2.1 x hx)⟩
  obtain ⟨x₀, -, hx₀⟩ := hw.nonempty (Classical.arbitrary ι)
  rw [hneg]
  refine ChargeChern.homologous_glue hw.toIsPieces hx₀
    (F := fun t i => turned (B i) (b i) (a i) t) (V := V) (fun i => ?_) hw.continuous_turn
    (fun t ht i x hx _ => hw.turned_ne_zero (ha i).2.1 (hab i) ht hx)
    (fun t ht i x hx hS β hβ => hw.turned_segment_ne_zero (hab i) ht hβ hx hS)
    (fun i x _ _ => by simp [turned]) (fun i x _ _ => by simp [turned])
    (isPieceField_of_isRelativeOn hb) hnega hg' hg₁
  have hm : MapsTo (Prod.snd : ℝ × M → M) (Icc 0 1 ×ˢ (R i ∩ {x₀}ᶜ)) (R i) := fun p hp => hp.2.1
  have h2 := Manifold.continuousOn_tangent_smul_add_smul (a := fun p : ℝ × M => 1 - p.1)
    (b := fun p => -p.1) ((hb i).1.comp continuousOn_snd hm)
    ((ha i).1.comp continuousOn_snd hm) (by fun_prop) (by fun_prop)
  exact Manifold.continuousOn_tangent_smul_add_smul (a := fun _ : ℝ × M => (1 : ℝ))
    (b := fun p => p.1 * (1 - p.1)) h2
    ((hw.continuous_side i).comp continuous_snd).continuousOn (by fun_prop) (by fun_prop)

variable {l : ι → Knot.Link (𝓡 3) M 1} {T : ∀ i, Knot.Tube (l i)}
  {γ : ι → C(stdSimplex ℝ (Fin 2), M)}
  {κ : ι → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

open Classical in
/-- Fields twisted along knots inside the pieces give a gluing on which the sum of the classes of
the knots acts. -/
theorem IsWall.homologyAction_twist [Fintype ι] (hw : IsWall R S C B V)
    (ha : ∀ i, IsRelativeOn (C i) (R i) (a i)) (hb : ∀ i, IsRelativeOn (C i) (R i) (b i))
    (hab : ∀ i, IsTwistOn (R i) (T i) (a i) (b i))
    (hγ : ∀ i x, γ i x = l i 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (hκ : ∀ i, cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (γ i)) = κ i)
    (hg : IsCut R S a (V 0) g) (hg' : IsCut R S b (V 0) g')
    (hG : IsRelativeVectorField (𝓡 3) (glue R g a (V 0)))
    (hG' : IsRelativeVectorField (𝓡 3) (glue R g' b (V 0))) :
    HomologyAction (∑ i, κ i) (SmoothEulerStructure.mk _ hG)
      (SmoothEulerStructure.mk _ hG') := by
  have hV : Continuous fun x => (⟨x, V 0 x⟩ : TangentBundle (𝓡 3) M) :=
    hw.continuous_turn.comp (Continuous.prodMk_right 0)
  let c : Finset ι → ι → ∀ x : M, TangentSpace (𝓡 3) x := fun s i => if i ∈ s then b i else a i
  have hc : ∀ s i, IsRelativeOn (C i) (R i) (c s i) := fun s i => by
    by_cases hi : i ∈ s
    · simpa only [c, hi, if_true] using hb i
    · simpa only [c, hi, if_false] using ha i
  have hrel : ∀ s k, IsCut R S (c s) (V 0) k →
      IsRelativeVectorField (𝓡 3) (glue R k (c s) (V 0)) := fun s k hk =>
    isRelativeVectorField_glue hw.toIsPieces hk (isPieceField_of_isRelativeOn (hc s)) hV
  suffices H : ∀ s : Finset ι, ∀ k (hk : IsCut R S (c s) (V 0) k),
      HomologyAction (∑ i ∈ s, κ i) (SmoothEulerStructure.mk _ hG)
        (SmoothEulerStructure.mk _ (hrel s k hk)) by
    have h1 : c Finset.univ = b := by
      funext i
      simp [c]
    have h2 := H Finset.univ g'
    simp only [h1] at h2
    exact h2 hg'
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    have h1 : c ∅ = a := by
      funext i
      simp [c]
    have h2 : SmoothEulerStructure.mk _ hG = SmoothEulerStructure.mk _ (hrel ∅ k hk) := by
      refine Quotient.sound (show Homologous (𝓡 3) _ _ from ?_)
      have := homologous_glue_of_isCut hw.toIsPieces hg (h1 ▸ hk) (isPieceField_of_isRelativeOn ha)
        hV
      simpa only [h1] using this
    rw [Finset.sum_empty, ← h2]
    exact .zero _
  | @insert j s hj ih =>
    intro k hk
    have : Nonempty ι := ⟨j⟩
    have hne : ∀ i, i ≠ j → c (insert j s) i = c s i := fun i hi => by
      simp [c, Finset.mem_insert, hi]
    have hsub : (T j).closedTube ⊆ interior (R j) := (hab j).1
    obtain ⟨k₁, hk₁, hk₁0⟩ := hw.exists_isCut (hc s) (T j).isClosed_closedTube.isOpen_compl
      fun x hx hT => hw.notMem_wall (hsub hT) hx
    have hk₂ : IsCut R S (c s) (V 0) fun x => k₁ x * k x :=
      hk₁.mul hk.continuous hk.mem_Icc fun x hx => (hk.eq_one_iff x).2 hx
    have hk₃ : IsCut R S (c (insert j s)) (V 0) fun x => k x * k₁ x :=
      hk.mul hk₁.continuous hk₁.mem_Icc fun x hx => (hk₁.eq_one_iff x).2 hx
    simp only [mul_comm (k _)] at hk₃
    have hS : ∀ x ∈ S, k₁ x * k x = 1 := fun x hx => (hk₂.eq_one_iff x).2 hx
    have h0 : ∀ x ∈ (T j).closedTube, k₁ x * k x = 0 := fun x hx => by
      rw [hk₁0 x fun h => h hx, zero_mul]
    have htw : IsTwistOn univ (T j) (glue R (fun x => k₁ x * k x) (c s) (V 0))
        (glue R (fun x => k₁ x * k x) (c (insert j s)) (V 0)) := by
      refine ⟨by simp, fun t w hw1 => ?_, fun x _ hx => ?_⟩
      · have hx : T j 0 (t, w) ∈ (T j).closedTube := (T j).apply_mem_closedTube_iff.2 hw1
        have hxR : T j 0 (t, w) ∈ R j := interior_subset (hsub hx)
        rw [glue_apply hw.toIsPieces hS _ _ hxR, glue_apply hw.toIsPieces hS _ _ hxR, h0 _ hx,
          sub_zero, one_smul, one_smul, zero_smul, add_zero, add_zero]
        simpa [c, hj] using (hab j).2.1 t w hw1
      · obtain ⟨i, hi⟩ := hw.exists_mem x
        rw [glue_apply hw.toIsPieces hS _ _ hi, glue_apply hw.toIsPieces hS _ _ hi]
        by_cases hij : i = j
        · subst hij
          have h1 : b i x = a i x := (hab i).2.2 x hi hx
          simp [c, hj, h1]
        · rw [hne i hij]
    have h1 := ih _ hk₂
    have h2 := HomologyAction.of_isTwistOn (T j) (hrel s _ hk₂) (hrel _ _ hk₃) (hγ j) (hκ j) htw
    have h3 : SmoothEulerStructure.mk _ (hrel _ _ hk₃) = SmoothEulerStructure.mk _ (hrel _ k hk) :=
      Quotient.sound (homologous_glue_of_isCut hw.toIsPieces hk₃ hk
        (isPieceField_of_isRelativeOn (hc _)) hV)
    rw [Finset.sum_insert hj, add_comm, ← h3]
    exact h1.trans h2

/-- **The Chern class of a gluing.**  If the relative field `u i` on the piece `R i` has the Chern
class of the knot `l i`, the sum of the classes of these knots carries the structure opposite to the
gluing to the structure of the gluing. -/
theorem IsWall.homologyAction_glue [Fintype ι] [Nonempty ι] (hw : IsWall R S C B V)
    (ha : ∀ i, HasChernClassOn (C i) (R i) (T i) (a i))
    (hγ : ∀ i x, γ i x = l i 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (hκ : ∀ i, cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (γ i)) = κ i) (hg : IsCut R S a (V 0) g)
    (hG : IsRelativeVectorField (𝓡 3) (glue R g a (V 0))) :
    HomologyAction (∑ i, κ i) (SmoothEulerStructure.mk (fun x => -glue R g a (V 0) x) hG.neg)
      (SmoothEulerStructure.mk _ hG) := by
  have hV : Continuous fun x => (⟨x, V 0 x⟩ : TangentBundle (𝓡 3) M) :=
    hw.continuous_turn.comp (Continuous.prodMk_right 0)
  choose ū hū c d hc hcd hd using ha
  choose u hu hopp using hū
  have hur := fun i => (hu i).2.1
  have hcr := fun i => (hc i).2.1
  have hūr := fun i => (hc i).1
  have hdr := fun i => (hd i).1
  have hrel : ∀ {f : ι → ∀ x : M, TangentSpace (𝓡 3) x} {k : M → ℝ},
      (∀ i, IsRelativeOn (C i) (R i) (f i)) → IsCut R S f (V 0) k →
      IsRelativeVectorField (𝓡 3) (glue R k f (V 0)) := fun hf hk =>
    isRelativeVectorField_glue hw.toIsPieces hk (isPieceField_of_isRelativeOn hf) hV
  obtain ⟨g₁, hg₁, -⟩ := hw.exists_isCut hur isOpen_univ (subset_univ S)
  obtain ⟨g₂, hg₂, -⟩ := hw.exists_isCut hūr isOpen_univ (subset_univ S)
  obtain ⟨g₃, hg₃, -⟩ := hw.exists_isCut hcr isOpen_univ (subset_univ S)
  obtain ⟨g₄, hg₄, -⟩ := hw.exists_isCut hdr isOpen_univ (subset_univ S)
  have h1 := hw.homologous_glue_neg hur hūr hopp hg₁ hg₂
  have h2 : SmoothEulerStructure.mk (fun x => -glue R g a (V 0) x) hG.neg =
      SmoothEulerStructure.mk _ (hrel hcr hg₃) := Quotient.sound
    (((hw.homologous_glue hu hg hg₁).neg.trans h1.symm).trans (hw.homologous_glue hc hg₂ hg₃))
  have h3 : SmoothEulerStructure.mk _ (hrel hdr hg₄) = SmoothEulerStructure.mk _ hG :=
    Quotient.sound (hw.homologous_glue hd hg₄ hg)
  rw [h2, ← h3]
  exact hw.homologyAction_twist hcr hdr hcd hγ hκ hg₃ hg₄ _ _

end FurtherTheory.ChargeChern
