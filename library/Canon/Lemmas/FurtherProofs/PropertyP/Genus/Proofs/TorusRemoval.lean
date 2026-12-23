/-
Holes in the plane do not matter for the product of a torus and the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.OneSheet
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.BandedCover
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusHole
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusInsertion

/-!
# Holes in the product of a torus and the plane

On the product of a torus and a plane with holes there is one flat connection with trivial torus
ends, up to gauge transformations, and its limit on the neck is trivial.  So the numbers of unions
with this product do not depend on the holes, up to one sign.

## Main results

* `FurtherProofs.PropertyP.exists_forall_number_torusHalf_eq`: the numbers.
* `FurtherProofs.PropertyP.hasHoles_number`: odd tori in necks may be removed.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- There are two signs on a connected space. -/
theorem card_signFunctions (M : Type*) [TopologicalSpace M] [MulAction (Fin 2 → ℤˣ) M]
    [PreconnectedSpace M] (x : M) : Nat.card (signFunctions M) = 2 := by
  have h : Bijective fun ε : ℤˣ => (⟨fun _ => ε, continuous_const, fun _ _ => rfl⟩ :
      signFunctions M) := ⟨fun ε ε' h => congrFun (congrArg Subtype.val h) x, fun γ =>
    ⟨γ.1 x, Subtype.ext (funext fun y => PreconnectedSpace.constant ‹_› γ.2.1)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- **Representatives of the solutions**, if the data are in general position on the half with a
later start of the neck. -/
theorem TwistedHalf.exists_isSolutionSystem_of_later {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
    [BorelSpace N] [T2Space N] [CompactSpace N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    {hf : IsLocalFrameOn J E' ∞ f univ} {κ : Type*} [Finite κ] {ϑ : Type} [Fintype ϑ]
    {S : SliceTerm hf pairTwist} {V : Set N} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a : ℝ}
    {l : List (Place L.toPiece)} {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {b : ℝ≥0}
    (h : (L.later b).IsRegularData S V x m a l P C) (hS : S.IsNeckSystem V x m)
    (ht : IsTwist f pairTwist) (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y) :
    ∃ F : κ → Finset ((Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)),
      L.IsSolutionSystem hf x m a P C F := by
  obtain ⟨F, hF⟩ := h.exists_finset_insertionsToward hS ht fun _ hU =>
    exists_one_lt_endTime_later hL b hU
  exact ⟨F, isSolutionSystem_later.1 fun k d hd => hF k d (by rwa [Fintype.card_fin] at hd)⟩

variable {m : Fin 2 → ℤ} {L : TwistedHalf (slicesFrame 1) (slicesTurn m) fun _ => unitI}

/-- The numbers of unions along long necks do not depend on the holes, up to a sign. -/
theorem exists_forall_number_torusHalf {ι : Type*} [Finite ι] {Z : Bool → PuncturedPlane 1}
    {X₀ : Bool → TwistedSpace} {i₀ : ∀ j, OpenPartialHomeomorph L.toPiece (X₀ j)}
    {k₀ : ∀ j, OpenPartialHomeomorph (torusHalf (Z j) m).toPiece (X₀ j)} {r : ℝ}
    (hX₀ : ∀ j, L.IsUnion (torusHalf (Z j) m) (X₀ j) (i₀ j) (k₀ j) r)
    (hX₀c : ∀ j, (X₀ j).IsConnected) {l : ι → List (Place L.toPiece)}
    (hl : ∀ a, IsSeparated (l a)) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : Bool → TwistedSpace) (i : ∀ j, OpenPartialHomeomorph L.toPiece (X j))
      (k : ∀ j, OpenPartialHomeomorph (torusHalf (Z j) m).toPiece (X j)),
      (∀ j, L.IsUnion (torusHalf (Z j) m) (X j) (i j) (k j) T) → ∃ ε : ℤˣ, ∀ a n n',
        List.Forall₂ (Place.IsImage (Y := (X false).toPiece) (i false)) (l a) n →
        List.Forall₂ (Place.IsImage (Y := (X true).toPiece) (i true)) (l a) n' →
        IsSeparated n → IsSeparated n' → number (X true) n' = ε * number (X false) n := by
  classical
  let _ : MeasurableSpace (HalfTori 1) := borel _
  have : BorelSpace (HalfTori 1) := ⟨rfl⟩
  let _ : MeasurableSpace L.toPiece := borel _
  have : BorelSpace L.toPiece := ⟨rfl⟩
  let i₁ (j) : MeasurableSpace (torusHalf (Z j) m).toPiece := borel _
  have i₂ (j) : BorelSpace (torusHalf (Z j) m).toPiece := ⟨rfl⟩
  have hp := isHalfTorusUnion_halfTori (k := 1)
  obtain ⟨o, ⟨e, he, he'⟩, hff⟩ := exists_orientedFrame (isLocalFrameOn_slicesFrame 1)
  obtain rfl : e = slicesFrame 1 := hff
  obtain ⟨x, hx, hxs, hx1, hxu, hxe⟩ := exists_isQuietSystem_halfTori 1
  obtain ⟨δ, a, hS, hδ, hker, hm⟩ := hp.exists_isNeckSystem (f := ⟨_, he, he'⟩) hx hxs hxe
  obtain ⟨Ψ, hΨ, -⟩ :=
    isTorusUnion_slicePoint.exists_isColumnSystem smul_slicePoint one_pos (zero_add 1).ge
  have hL := (hX₀ true).exists_neck_mem (hX₀c true)
  have hR := fun j => (hX₀ j).symm.exists_neck_mem (hX₀c j)
  have hL1 := (hX₀ true).preconnectedSpace (hX₀c true)
  have hR1 := fun j => (hX₀ j).symm.preconnectedSpace (hX₀c j)
  obtain ⟨n₁, h₁⟩ := TwistedHalf.exists_forall_isRegularData (L := fun _ : ι => L) hδ hS .zero
    hker hm hΨ isOpen_univ (fun _ _ _ => trivial) (fun _ => hL) (l := l) hl
    (fun _ _ _ _ _ _ => trivial) fun _ q _ => ⟨L.neck (1, slicePoint 1 0), fun _ _ => by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩
  obtain ⟨P₁, C₁, F, b, h₁⟩ := h₁ n₁ le_rfl
  have h0 (j) : IsEmpty (Fin ([] : List (Place (torusHalf (Z j) m).toPiece)).length) :=
    inferInstanceAs (IsEmpty (Fin 0))
  let C (j) : Insertions (torusHalf (Z j) m).toPiece.frame (Fin 2 → ℤˣ)
      (Fin ([] : List (Place (torusHalf (Z j) m).toPiece)).length) (Fin n₁) ℂ :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hf' := isLocalFrameOn_neg_fun he
  have hC (j) := isRegularData_later_torusHalf (hf' := hf') (Z j) m (fun k => -x k) (-a) (C j) 0
  have hS' := hS.neg (SliceTerm.reverse_toFun_neg (hf' := hf'))
  choose G hG using fun j => TwistedHalf.exists_isSolutionSystem_of_later (hC j) hS'
    hp.isTwist.neg (hR j)
  have hi (j) : (L.later b).HasUnionIndex ((torusHalf (Z j) m).later 0) (-L.degree δ) (-a) := by
    rw [← hp.degree_neg_eq (f := ⟨_, he, he'⟩) (torusHalf (Z j) m)
      (fun D hD => index_torusHalf (Z j) m (D := D) hD) hδ (hx.isCritical 1) (hm 1)]
    exact L.hasUnionIndex_later (torusHalf (Z j) m) hδ b 0
  let _ := Fintype.ofFinite (rootsOfUnity 1 ℂ → ℤˣ)
  obtain ⟨T₀, h⟩ := TwistedHalf.exists_forall_number_eq_of_later (P₂ := fun _ => 0) (C₂ := C) hS
    hp.isTwist (fun i => (h₁ i).1 b le_rfl) hC (fun _ => hL) hR (fun _ => hi) (fun i => (h₁ i).2) hG
  refine ⟨T₀, fun T hT X i k hU => ?_⟩
  obtain ⟨s, s', d, -, hs', hd, h⟩ := h T hT (fun _ => X) (fun _ => i) (fun _ => k)
    fun _ j => ⟨hU j, (hX₀ j).isConnected (hU j) (hX₀c j)⟩
  choose w hw using fun j => exists_filter_hasTrivialEnds_eq hx1 hxu (hG j)
  have h3 (j k) : ∑ z ∈ G j k with HasTrivialEnds (torusHalf (Z j) m).toPiece.frame pairTwist
      (torusHalf (Z j) m).time z.1, s' j k z = if k = 1 then s' j 1 (w j) else 0 := by
    rw [hw]
    split_ifs with hk
    exacts [hk ▸ Finset.sum_singleton _ _, Finset.sum_empty]
  have h4 (a) : d a true = d a false := by
    have h4 (j) := card_signFunctions (torusHalf (Z j) m).toPiece
      ((torusHalf (Z j) m).neck (1, slicePoint 1 0))
    have h5 := (hd a true).trans (hd a false).symm
    have h6 := card_signFunctions L.toPiece (L.neck (1, slicePoint 1 0))
    rw [h4, h4, h6] at h5
    exact Nat.mul_right_cancel two_pos (Nat.mul_right_cancel two_pos h5)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, s' true 1 (w true) = ε * s' false 1 (w false) := by
    rcases hs' true 1 (w true) with h5 | h5 <;> rcases hs' false 1 (w false) with h6 | h6
    exacts [⟨1, by simp [h5, h6]⟩, ⟨-1, by simp [h5, h6]⟩, ⟨-1, by simp [h5, h6]⟩,
      ⟨1, by simp [h5, h6]⟩]
  refine ⟨ε, fun a n n' hn hn' hns hns' => ?_⟩
  have h5 := h a false n [] hn .nil (by rwa [List.append_nil])
  have h6 := h a true n' [] hn' .nil (by rwa [List.append_nil])
  simp only [h3, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    List.append_nil] at h5 h6
  rw [h5, h6, h4, hε]
  ring

/-- **Holes do not matter**: the numbers of the unions with the products of a torus and two planes
with holes agree up to one sign. -/
theorem exists_forall_number_torusHalf_eq {Z Z' : PuncturedPlane 1} {X Y : TwistedSpace}
    {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph (torusHalf Z m).toPiece X}
    {i' : OpenPartialHomeomorph L.toPiece Y} {k' : OpenPartialHomeomorph (torusHalf Z' m).toPiece Y}
    (hX : L.IsUnion (torusHalf Z m) X i k 1) (hY : L.IsUnion (torusHalf Z' m) Y i' k' 1)
    (hXc : X.IsConnected) (hYc : Y.IsConnected) :
    ∃ ε : ℤˣ, ∀ (b : List (Place L.toPiece)) b₁ b₂, (∀ p ∈ b, p.region ⊆ {x | L.neckTime x < 0}) →
      List.Forall₂ (Place.IsImage (Y := X.toPiece) i) b b₁ →
      List.Forall₂ (Place.IsImage (Y := Y.toPiece) i') b b₂ → IsSeparated b₁ →
      number Y b₂ = ε * number X b₁ := by
  have hr {b : List (Place L.toPiece)} (hb : ∀ p ∈ b, p.region ⊆ {x | L.neckTime x < 0}) :
      ∀ p ∈ b, p.region ⊆ {x | L.neckTime x < 1} := fun p hp x hx => by
    have h1 : L.neckTime x < 0 := hb p hp hx
    exact h1.trans one_pos
  have hz {b : List (Place L.toPiece)} (hb : ∀ p ∈ b, p.region ⊆ {x | L.neckTime x < 0}) :
      ∀ p ∈ b, p.zeros ⊆ {x | L.neckTime x < 1} := fun p hp x hx => hr hb p hp hx.1
  have hn {R : TwistedHalf (fun i y => -slicesFrame 1 i y) (fun y => -slicesTurn m y) fun _ =>
      unitI} : ∀ p ∈ ([] : List (Place R.toPiece)), p.zeros ⊆ {x | R.neckTime x < 1} := by simp
  -- two lists
  have key (l : Bool → List (Place L.toPiece))
      (hl : ∀ a, ∀ p ∈ l a, p.region ⊆ {x | L.neckTime x < 0}) (hs : ∀ a, IsSeparated (l a)) :
      ∃ ε : ℤˣ, ∀ a b₁ b₂, List.Forall₂ (Place.IsImage (Y := X.toPiece) i) (l a) b₁ →
        List.Forall₂ (Place.IsImage (Y := Y.toPiece) i') (l a) b₂ →
          number Y b₂ = ε * number X b₁ := by
    obtain ⟨T₀, h⟩ := exists_forall_number_torusHalf (Z := fun j => cond j Z' Z)
      (X₀ := fun j => cond j Y X) (i₀ := fun | true => i' | false => i)
      (k₀ := fun | true => k' | false => k) (Bool.forall_bool.2 ⟨hX, hY⟩)
      (Bool.forall_bool.2 ⟨hXc, hYc⟩) hs
    have hT := le_max_right T₀ 1
    obtain ⟨X', j, q, hX'⟩ := L.exists_isUnion (torusHalf Z m) hT
    obtain ⟨Y', j', q', hY'⟩ := L.exists_isUnion (torusHalf Z' m) hT
    obtain ⟨ε, hε⟩ := h _ (le_max_left T₀ 1) (fun j => cond j Y' X')
      (fun | true => j' | false => j) (fun | true => q' | false => q)
      (Bool.forall_bool.2 ⟨hX', hY'⟩)
    obtain ⟨ε₁, h₁⟩ := hX'.exists_forall_number_eq isInvariant_number (hX.isConnected hX' hXc) hX
    obtain ⟨ε₂, h₂⟩ := hY'.exists_forall_number_eq isInvariant_number (hY.isConnected hY' hYc) hY
    refine ⟨ε₂ * ε * ε₁, fun a b₁ b₂ hb₁ hb₂ => ?_⟩
    obtain ⟨c₁, n₁, hc₁, hn₁⟩ := hX'.exists_places (m := []) (hr (hl a)) (by simp)
    obtain ⟨c₂, n₂, hc₂, hn₂⟩ := hY'.exists_places (m := []) (hr (hl a)) (by simp)
    obtain rfl := List.forall₂_nil_left_iff.1 hn₁
    obtain rfl := List.forall₂_nil_left_iff.1 hn₂
    have hs₁ := (hX'.isSeparated_append_iff (hz (hl a)) hn hc₁ .nil).2 ⟨hs a, List.Pairwise.nil⟩
    have hs₂ := (hY'.isSeparated_append_iff (hz (hl a)) hn hc₂ .nil).2 ⟨hs a, List.Pairwise.nil⟩
    have h3 := h₁ (l a) [] c₁ [] b₁ [] (hz (hl a)) hn hc₁ .nil hb₁ .nil hs₁
    have h4 := h₂ (l a) [] c₂ [] b₂ [] (hz (hl a)) hn hc₂ .nil hb₂ .nil hs₂
    rw [List.append_nil] at hs₁ hs₂
    simp only [List.append_nil] at h3 h4
    have h5 : number Y' c₂ = ε * number X' c₁ := hε a c₁ c₂ hc₁ hc₂ hs₁ hs₂
    rw [h3, h4, h5]
    push_cast
    have h6 : (ε₁ : ℤ) * ε₁ = 1 := Int.units_coe_mul_self ε₁
    linear_combination (-(ε₂ : ℤ) * ε * number X' c₁) * h6
  have hsep {b : List (Place L.toPiece)} {b₁ : List (Place X.toPiece)}
      (hb : ∀ p ∈ b, p.region ⊆ {x | L.neckTime x < 0})
      (h : List.Forall₂ (Place.IsImage (Y := X.toPiece) i) b b₁) (hs : IsSeparated b₁) :
      IsSeparated b :=
    ((hX.isSeparated_append_iff (m := []) (hz hb) hn h .nil).1 (by rwa [List.append_nil])).1
  by_cases h0 : ∃ (b : List (Place L.toPiece)) (b₁ : List (Place X.toPiece))
    (b₂ : List (Place Y.toPiece)), (∀ p ∈ b, p.region ⊆ {x | L.neckTime x < 0}) ∧
      List.Forall₂ (Place.IsImage (Y := X.toPiece) i) b b₁ ∧
      List.Forall₂ (Place.IsImage (Y := Y.toPiece) i') b b₂ ∧ IsSeparated b₁ ∧ number X b₁ ≠ 0
  · obtain ⟨b, b₁, b₂, hb, hb₁, hb₂, hs, h0⟩ := h0
    obtain ⟨ε, hε⟩ := key (fun _ => b) (fun _ => hb) fun _ => hsep hb hb₁ hs
    refine ⟨ε, fun c c₁ c₂ hc hc₁ hc₂ hcs => ?_⟩
    obtain ⟨ε', hε'⟩ := key (fun a => cond a b c) (Bool.forall_bool.2 ⟨hc, hb⟩)
      (Bool.forall_bool.2 ⟨hsep hc hc₁ hcs, hsep hb hb₁ hs⟩)
    have h1 := mul_right_cancel₀ h0 ((hε' true b₁ b₂ hb₁ hb₂).symm.trans (hε true b₁ b₂ hb₁ hb₂))
    rw [← h1]
    exact hε' false c₁ c₂ hc₁ hc₂
  · push Not at h0
    refine ⟨1, fun b b₁ b₂ hb hb₁ hb₂ hs => ?_⟩
    obtain ⟨ε, hε⟩ := key (fun _ => b) (fun _ => hb) fun _ => hsep hb hb₁ hs
    rw [hε true b₁ b₂ hb₁ hb₂, h0 b b₁ b₂ hb hb₁ hb₂ hs, mul_zero, mul_zero]

/-- **Odd tori over one circle are removed from necks.** -/
theorem hasBandHoles_number : HasBandHoles number :=
  hasBandHoles isInvariant_number fun _ _ _ _ _ _ _ _ hX hY hXc hYc =>
    exists_forall_number_torusHalf_eq hX hY hXc hYc

/-- **Odd tori in necks may be removed.** -/
theorem hasHoles_number : HasHoles number := fun K X k hk hX => by
  obtain ⟨o, u, m, hu, hu1, hm, hp⟩ := K.exists_odd
  obtain ⟨e, d, -, he, hd, hed, -⟩ :=
    exists_band_hasDegree_odd o hu hu1 K.contMDiff_right K.norm_right hm hp
  obtain ⟨Y, U, hU, h, hY, hh, -⟩ := hasBandHoles_number hk hX he hd hed
  exact ⟨Y, U, hU, h, hY, hh⟩

end FurtherProofs.PropertyP
