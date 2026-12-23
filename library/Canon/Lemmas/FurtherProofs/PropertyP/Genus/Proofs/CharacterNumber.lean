/-
The numbers of unions with the products of a torus and coverings of the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.CharacterSymmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.DividedNumbers
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.EmptySystem
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.QuietTori
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusSystem
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LengthChange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StripData

/-!
# Unions with products of a torus and coverings of the plane

Let a half with characters be united with the products of a torus and different coverings of the
plane.  Then the numbers of solutions with insertions off the wall are proportional.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.HasCharacters.exists_number_eq_mul`: the numbers are
  products if every surface lies in one component off the wall.
* `FurtherProofs.PropertyP.TwistedHalf.HasCharacters.exists_forall_number_eq`: the numbers of two
  unions are proportional.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {k : ℕ} [NeZero k] {m : Fin 2 → ℤ}
  {L : TwistedHalf (slicesFrame k) (slicesTurn m) fun _ => unitI} {U W : Set L.toPiece} {b : ℝ≥0}
  {C : rootsOfUnity k ℂ → TorusColumn (𝓡 3) (HalfTori k) (Fin 2 → ℤˣ)}

/-- A later start of the neck does not change that it meets all components. -/
theorem TwistedHalf.exists_later_neck_mem {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    {L : TwistedHalf f A c} (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y) (b : ℝ≥0)
    (y : L.toPiece) : ∃ z, (L.later b).neck (1, z) ∈ connectedComponent y := by
  obtain ⟨z, hz⟩ := hL y
  refine ⟨z, ?_⟩
  rw [later_neck, connectedComponent_eq hz]
  exact L.neck_mem_connectedComponent one_pos (by positivity) mem_connectedComponent

/-- The numbers of long unions with products of a torus and coverings of the plane. -/
theorem TwistedHalf.HasCharacters.exists_forall_number_eq_mul (hL : L.HasCharacters U W b C)
    (hLc : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y) {ι₁ ι₂ : Type*} [Finite ι₁] [Nonempty ι₁]
    [Finite ι₂] (Z : ι₂ → PuncturedPlane k)
    (hRc : ∀ j y, ∃ z, (torusHalf (Z j) m).neck (1, z) ∈ connectedComponent y)
    {l : ι₁ → List (Place L.toPiece)} (hl : ∀ i, IsSeparated (l i))
    (hlW : ∀ i, ∀ p ∈ l i, ∃ z, p.zeros ⊆ connectedComponentIn W z ∧
      (L.later b).HasStrip (connectedComponentIn W z)) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : ι₂ → TwistedSpace)
      (φ : ∀ j, OpenPartialHomeomorph L.toPiece (X j))
      (ψ : ∀ j, OpenPartialHomeomorph (torusHalf (Z j) m).toPiece (X j)),
      (∀ j, L.IsUnion (torusHalf (Z j) m) (X j) (φ j) (ψ j) T ∧ (X j).IsConnected) →
      ∃ (s : ι₁ → ℤ) (s' : ι₂ → ℤ), (∀ j, s' j ≠ 0) ∧ ∀ i j (n : List (Place (X j).toPiece)),
        List.Forall₂ (Place.IsImage (φ j)) (l i) n → IsSeparated n →
          number (X j) n = s' j * s i := by
  classical
  let _ : MeasurableSpace (HalfTori k) := borel _
  have : BorelSpace (HalfTori k) := ⟨rfl⟩
  let _ : MeasurableSpace L.toPiece := borel _
  have : BorelSpace L.toPiece := ⟨rfl⟩
  have hp := isHalfTorusUnion_halfTori (k := k)
  obtain ⟨o, ⟨e, he, he'⟩, hff⟩ := exists_orientedFrame (isLocalFrameOn_slicesFrame k)
  obtain rfl : e = slicesFrame k := hff
  obtain ⟨x, hx, hxs, hx1, hxu, hxe⟩ := exists_isQuietSystem_halfTori k
  obtain ⟨δ, a, hS, hδ, hker, hm⟩ := hp.exists_isNeckSystem (f := ⟨_, he, he'⟩) hx hxs hxe
  obtain ⟨n, P₁, C₁, F, b₁, hF⟩ := TwistedHalf.exists_forall_isRegularData_liesIn (L := L.later b)
    hδ hS hker hm hL.isColumnSystem (TwistedHalf.exists_later_neck_mem hLc b) hL.isOpen hL.smul_mem
    hL.neck_mem hl hlW
  -- the other halves
  have hf' := isLocalFrameOn_neg_fun he
  have hR' := fun j (V : Set (torusHalf (Z j) m).toPiece) (hV : IsClopen V) hV0 =>
    TwistedHalf.exists_one_lt_endTime_later (L := (torusHalf (Z j) m).later 0)
      (TwistedHalf.exists_later_neck_mem (hRc j) 0) 0 hV hV0
  have hi (j) : ((L.later b).later b₁).HasUnionIndex (((torusHalf (Z j) m).later 0).later 0)
      (-(L.later b).degree δ) (-a) := by
    let _ : MeasurableSpace (torusHalf (Z j) m).toPiece := borel _
    have : BorelSpace (torusHalf (Z j) m).toPiece := ⟨rfl⟩
    have h1 : (((torusHalf (Z j) m).later 0).degree (-δ) : ℝ) = a := hp.degree_neg_eq
      (f := ⟨_, he, he'⟩) ((torusHalf (Z j) m).later 0) (fun D hD => index_torusHalf (Z j) m hD) hδ
        (hx.isCritical 1) (hm 1)
    rw [← h1]
    exact (L.later b).hasUnionIndex_later ((torusHalf (Z j) m).later 0) hδ b₁ 0
  obtain ⟨R, hR⟩ : ∃ R : ι₂ → TwistedHalf (fun i y => -slicesFrame k i y)
      (fun y => -slicesTurn m y) fun _ => unitI, ∀ j, R j = ((torusHalf (Z j) m).later 0).later 0 :=
    ⟨_, fun _ => rfl⟩
  simp only [← hR] at hi
  replace hR' : ∀ j, ∀ V : Set (R j).toPiece, IsClopen V → V.Nonempty →
      ∃ y ∈ V, 1 < (R j).endTime y := fun j => by
    rw [hR j]
    exact hR' j
  let _ : ∀ j, MeasurableSpace (R j).toPiece := fun _ => borel _
  have : ∀ j, BorelSpace (R j).toPiece := fun _ => ⟨rfl⟩
  have : ∀ j, IsEmpty (Fin ([] : List (Place (R j).toPiece)).length) :=
    fun _ => inferInstanceAs (IsEmpty (Fin 0))
  let C₂ (j) : Insertions (R j).toPiece.frame (Fin 2 → ℤˣ)
      (Fin ([] : List (Place (R j).toPiece)).length) (Fin n) ℂ :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  choose G hG h0 hG0 hGK using fun j => exists_isSolutionSystem_torusHalf (hR j) (hf' := hf') (C₂ j)
    hS hx1 hxu (hR' j)
  choose u hu using hxu
  choose θ hθ hθu hθx using fun ε => hp.exists_isSignedField fun ζ => (hu ε ζ).1
  let _ := Fintype.ofFinite (rootsOfUnity k ℂ → ℤˣ)
  have hθ' := fun ε ζ y => hθu ε ζ (-y)
  obtain ⟨T₀, h⟩ := TwistedHalf.exists_forall_number_eq_mul
    (L := fun _ : ι₁ => (L.later b).later b₁) (R := R) (l := l) (l' := fun _ => []) (C₂ := C₂) hS
    hp.isTwist (fun i => (hF i).2.1) (fun j => isRegularData_later_later_torusHalf (hR j)
      (hf' := hf') (C₂ j) (fun ε => -x ε) (-a))
    (fun _ _ hV hV0 => TwistedHalf.exists_one_lt_endTime_later (L := L.later b)
      (TwistedHalf.exists_later_neck_mem hLc b) b₁ hV hV0) hR' (fun _ j => hi j)
    (fun i => (hF i).2.2) hG (k₀ := 1) hx1 (K := {ε | ∏ᶠ ζ, ε ζ = 1}) (θ := θ) (fun _ _ => rfl)
    (fun ε _ => ⟨hθ ε, hθx ε _ fun ζ i y => (hu ε ζ).2 i y⟩)
    (fun i ε hε => hL.exists_isSymmetry (hF i).1.1 (fun j =>
      ⟨(hF i).2.1.isCountData.isAdmissible.isOpen_region j, (hF i).1.2 j⟩) hε
        (fun ζ => (hu ε ζ).1.neg) (hθ ε) (hθ' ε)) h0 hG0 fun j ε z hz hze => by
      obtain ⟨h1, w, hw, hwv, h2⟩ := hGK j ε z hz hze
      exact ⟨h1, w, hw, fun B _ i y => by
        show (0 : ℍ[ℝ]) = _ * 0 * _
        rw [mul_zero, zero_mul],
          isHalfTorusUnion_slicePoint.hasNeckTurn (fun ζ => (hu ε ζ).1.neg) (hθ' ε) hwv, h2⟩
  refine ⟨max T₀ 1 + 4 + (b + b₁) / 2, fun T hT X φ ψ hX => ?_⟩
  have hT' : max T₀ 1 ≤ T - 4 - (b + b₁) / 2 := by linarith
  have h1 (j) : ∃ (φ' : OpenPartialHomeomorph L.toPiece (X j))
      (ψ' : OpenPartialHomeomorph (R j).toPiece (X j)),
      ((L.later b).later b₁).IsUnion (R j) (X j) φ' ψ' (T - 4 - (b + b₁) / 2) ∧
        ∀ x, φ' x = φ j x := by
    have hT1 := (le_max_right T₀ 1).trans hT'
    obtain ⟨φ₁, ψ₁, h1, ⟨-, h2⟩, -⟩ := (hX j).1.exists_later (b := b) (b' := 0)
      (T' := T - 2 - b / 2) (by linarith [b₁.2]) (by simp; ring)
    obtain ⟨φ₂, ψ₂, h3, ⟨-, h4⟩, -⟩ := h1.exists_later (b := b₁) (b' := 0) hT1 (by simp; ring)
    rw [hR j]
    exact ⟨φ₂, ψ₂, h3, fun x => (h4 x).trans (h2 x)⟩
  choose φ' ψ' h1 h2 using h1
  obtain ⟨s, s', d, hs', hd, h⟩ := h _ ((le_max_left T₀ 1).trans hT') (fun _ => X) (fun _ => φ')
    (fun _ => ψ') fun _ j => ⟨h1 j, (hX j).2⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) (HalfTori k)
  have := finite_signFunctions (HalfTori k)
  have h3 (i j) := (Nat.mul_pos two_pos (Nat.card_pos (α := signFunctions (HalfTori k)))).trans_eq
    (hd i j).symm
  let i₀ : ι₁ := Classical.arbitrary ι₁
  refine ⟨s, fun j => d i₀ j * s' j, fun j => mul_ne_zero ?_ (hs' j), fun i j n hn hns => ?_⟩
  · exact Nat.cast_ne_zero.2 fun h0 => (h3 i₀ j).ne' (by rw [h0, zero_mul, zero_mul])
  · have h4 : d i j = d i₀ j := by
      have h5 := (hd i j).trans (hd i₀ j).symm
      rw [mul_assoc, mul_assoc] at h5
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (mul_assoc (d i j) _ _ ▸ h3 i j)) h5
    have h5 := h i j n [] (hn.imp fun p p' hp => by
      rwa [show (φ' j : L.toPiece → X j) = φ j from funext (h2 j)]) .nil (by rwa [List.append_nil])
    rw [List.append_nil] at h5
    rw [h5, h4, mul_assoc, mul_comm (s i)]

/-- The numbers of unions with products of a torus and coverings of the plane are products. -/
theorem TwistedHalf.HasCharacters.exists_number_eq_mul (hL : L.HasCharacters U W b C)
    {ι₁ ι₂ : Type*} [Finite ι₁] [Nonempty ι₁] [Finite ι₂] [Nonempty ι₂] {Z : ι₂ → PuncturedPlane k}
    {X : ι₂ → TwistedSpace} {φ : ∀ j, OpenPartialHomeomorph L.toPiece (X j)}
    {ψ : ∀ j, OpenPartialHomeomorph (torusHalf (Z j) m).toPiece (X j)} {T : ι₂ → ℝ}
    (hX : ∀ j, L.IsUnion (torusHalf (Z j) m) (X j) (φ j) (ψ j) (T j) ∧ (X j).IsConnected)
    {l : ι₁ → List (Place L.toPiece)} (hl : ∀ i, IsSeparated (l i))
    (hl1 : ∀ i, ∀ p ∈ l i, p.region ⊆ {x | L.neckTime x < 1})
    (hlW : ∀ i, ∀ p ∈ l i, ∃ z, p.zeros ⊆ connectedComponentIn W z ∧
      (L.later b).HasStrip (connectedComponentIn W z)) :
    ∃ (s : ι₁ → ℤ) (s' : ι₂ → ℤ), (∀ j, s' j ≠ 0) ∧ ∀ i j (n : List (Place (X j).toPiece)),
      List.Forall₂ (Place.IsImage (φ j)) (l i) n → number (X j) n = s' j * s i := by
  obtain ⟨j₀⟩ := ‹Nonempty ι₂›
  obtain ⟨T₀, h⟩ := hL.exists_forall_number_eq_mul ((hX j₀).1.exists_neck_mem (hX j₀).2) Z
    (fun j => (hX j).1.symm.exists_neck_mem (hX j).2) hl hlW
  choose X' φ' ψ' hX' using fun j => L.exists_isUnion (torusHalf (Z j) m) (le_max_right T₀ 1)
  obtain ⟨s, s', hs', h⟩ := h _ (le_max_left T₀ 1) X' φ' ψ' fun j =>
    ⟨hX' j, (hX j).1.isConnected (hX' j) (hX j).2⟩
  choose ε hε using fun j => (hX' j).exists_forall_number_eq isInvariant_number
    ((hX j).1.isConnected (hX' j) (hX j).2) (hX j).1
  have hz : ∀ i, ∀ p ∈ l i, p.zeros ⊆ {x | L.neckTime x < 1} := fun i p hp x hx => hl1 i p hp hx.1
  refine ⟨s, fun j => ε j * s' j, fun j => mul_ne_zero (ε j).ne_zero (hs' j), fun i j n hn => ?_⟩
  obtain ⟨n', -, hn', -⟩ := (hX' j).exists_places (hl1 i) (m := []) (by simp)
  have h1 := ((hX' j).isSeparated_append_iff (hz i) (m := []) (by simp) hn' .nil).2 ⟨hl i, .nil⟩
  have h2 := hε j (l i) [] n' [] n [] (hz i) (by simp) hn' .nil hn .nil h1
  rw [List.append_nil] at h1 h2
  rw [List.append_nil] at h2
  rw [h2, h i j n' hn' h1, mul_assoc]

/-- **The numbers of the unions** of a half with two products of a torus and a covering of the plane
are proportional, for insertions off the wall. -/
theorem TwistedHalf.HasCharacters.exists_forall_number_eq (hL : L.HasCharacters U W b C)
    {Z Z' : PuncturedPlane k} {X X' : TwistedSpace} {i j i' j'} {T T' : ℝ}
    (h : L.IsUnion (torusHalf Z m) X i j T) (h' : L.IsUnion (torusHalf Z' m) X' i' j' T')
    (hX : X.IsConnected) (hX' : X'.IsConnected) :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ (p : List (Place L.toPiece)) p₁ p₂, IsSeparated p →
      (∀ q ∈ p, q.region ⊆ U) → List.Forall₂ (Place.IsImage (Y := X.toPiece) i) p p₁ →
      List.Forall₂ (Place.IsImage (Y := X'.toPiece) i') p p₂ →
      (number X' p₂ : ℚ) = r * number X p₁ := by
  let 𝒢 : Set (Set L.toPiece) :=
    {V | ∃ z, V = connectedComponentIn W z ∧ (L.later b).HasStrip V}
  let P (l : List (Place L.toPiece)) (l₁ : List (Place X.toPiece)) (l₂ : List (Place X'.toPiece)) :
      Prop := IsSeparated l ∧ (∀ p ∈ l, p.region ⊆ {x | L.neckTime x < 1} ∧ ∃ V ∈ 𝒢, p.zeros ⊆ V) ∧
    List.Forall₂ (Place.IsImage i) l l₁ ∧ List.Forall₂ (Place.IsImage i') l l₂
  have key {ι : Type} [Finite ι] [Nonempty ι] {l : ι → List (Place L.toPiece)}
      {l₁ : ι → List (Place X.toPiece)} {l₂ : ι → List (Place X'.toPiece)}
      (hl : ∀ a, P (l a) (l₁ a) (l₂ a)) : ∃ (s : ι → ℤ) (c c' : ℤ), c ≠ 0 ∧ c' ≠ 0 ∧
        ∀ a, number X (l₁ a) = c * s a ∧ number X' (l₂ a) = c' * s a := by
    let X₀ (a : Bool) : TwistedSpace := cond a X' X
    let Z₀ (a : Bool) : PuncturedPlane k := cond a Z' Z
    let φ : ∀ a, OpenPartialHomeomorph L.toPiece (X₀ a) := fun | false => i | true => i'
    let ψ : ∀ a, OpenPartialHomeomorph (torusHalf (Z₀ a) m).toPiece (X₀ a) :=
      fun | false => j | true => j'
    let T₀ (a : Bool) : ℝ := cond a T' T
    obtain ⟨s, s', hs', h1⟩ := hL.exists_number_eq_mul (X := X₀) (φ := φ) (ψ := ψ) (T := T₀)
      (fun a => a.rec ⟨h, hX⟩ ⟨h', hX'⟩) (fun a => (hl a).1)
      (fun a p hp => ((hl a).2.1 p hp).1) fun a p hp => by
        obtain ⟨-, _, ⟨z, rfl, hz⟩, hpz⟩ := (hl a).2.1 p hp
        exact ⟨z, hpz, hz⟩
    exact ⟨s, s' false, s' true, hs' _, hs' _, fun a =>
      ⟨h1 a false (l₁ a) (hl a).2.2.1, h1 a true (l₂ a) (hl a).2.2.2⟩⟩
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℚ, r ≠ 0 ∧ ∀ l l₁ l₂, P l l₁ l₂ →
      (number X' l₂ : ℚ) = r * number X l₁ := by
    by_cases h0 : ∃ l l₁ l₂, P l l₁ l₂ ∧ number X l₁ ≠ 0
    · obtain ⟨l, l₁, l₂, hl, h0⟩ := h0
      refine ⟨number X' l₂ / number X l₁, ?_, fun n n₁ n₂ hn => ?_⟩
      · obtain ⟨s, c, c', hc, hc', h1⟩ := key (ι := Unit) fun _ => hl
        rw [(h1 ()).1] at h0
        refine div_ne_zero (Int.cast_ne_zero.2 ?_) (Int.cast_ne_zero.2 ((h1 ()).1 ▸ h0))
        rw [(h1 ()).2]
        exact mul_ne_zero hc' (right_ne_zero_of_mul h0)
      · obtain ⟨s, c, c', hc, hc', h1⟩ := key (ι := Bool) (l := fun a => a.rec l n)
          (l₁ := fun a => a.rec l₁ n₁) (l₂ := fun a => a.rec l₂ n₂) fun a => a.rec hl hn
        obtain ⟨h2, h3⟩ := h1 false
        obtain ⟨h4, h5⟩ := h1 true
        rw [div_mul_eq_mul_div, eq_div_iff (Int.cast_ne_zero.2 h0)]
        norm_cast
        rw [h2, h3, h4, h5]
        ring
    · push Not at h0
      refine ⟨1, one_ne_zero, fun l l₁ l₂ hl => ?_⟩
      obtain ⟨s, c, c', hc, hc', h1⟩ := key (ι := Unit) fun _ => hl
      have h2 := h0 _ _ _ hl
      rw [(h1 ()).1, mul_eq_zero] at h2
      rw [h0 _ _ _ hl, (h1 ()).2, h2.resolve_left hc, mul_zero, Int.cast_zero, mul_zero]
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) L.toPiece
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  obtain ⟨σ', hσ'⟩ := h'.exists_isLongNeck
  have hf := IsLongNeck.isPartOn (L := L.toPiece) (X := X.toPiece) (b := 2 * T - 1) hσ
    (by linarith [h.one_le])
  have hf' := IsLongNeck.isPartOn (L := L.toPiece) (X := X'.toPiece) (b := 2 * T' - 1) hσ'
    (by linarith [h'.one_le])
  rw [sub_sub_cancel] at hf hf'
  refine ⟨r, hr, fun p p₁ p₂ hp hpU h₁ h₂ => isInvariant_number.number_eq_mul hX hX' hf hf'
    (𝒢 := 𝒢) ?_ ?_ (fun l l₁ l₂ hl hlG hl₁ hl₂ => hr' l l₁ l₂ ⟨hl, hlG, hl₁, hl₂⟩) hp
      (fun q hq => ⟨fun x hx => (hL.neckTime_lt x (hpU q hq hx)).trans one_pos, fun x hx => ?_⟩)
      h₁ h₂⟩
  · rintro _ ⟨z, rfl, hz⟩
    exact ⟨hL.isOpen.connectedComponentIn, fun g x hx => hz.smul_mem hL.smul_mem g hx⟩
  · rintro _ ⟨z, rfl, -⟩ _ ⟨z', rfl, -⟩ hzz'
    exact disjoint_left.2 fun x hx hx' =>
      hzz' ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm)
  · obtain ⟨h1, h2⟩ := hL.hasStrip x (hpU q hq hx.1)
    exact ⟨_, ⟨x, rfl, h2⟩, mem_connectedComponentIn h1⟩

end FurtherProofs.PropertyP
