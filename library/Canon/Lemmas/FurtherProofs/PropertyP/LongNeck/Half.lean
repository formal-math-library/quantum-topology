/-
Halves of twisted spaces with a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Space
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ProductNeck

/-!
# Twisted spaces with a neck

A half of a twisted space has torus ends and one more end, which is a half cylinder over a closed
three-manifold.  Two halves with opposite ends are joined along a neck of any length, and the union
is a twisted space.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.map`: torus ends are carried along by identifications.
* `FurtherProofs.PropertyP.TwistedHalf f A c`: halves whose further end has the frame `f`, up to
  the rotations `A`, and the complex structure `c`.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isNeckFamily`: the unions.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Identification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : N) → TangentSpace I x}
  {j : OpenPartialHomeomorph N M}

/-- The commutator with the complex structure is the same under an identification. -/
theorem leftCommutator_comp [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ N]
    {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
    (hj : IsFrameIdentification e' e j) {s : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    {s' : N → ℍ[ℝ]} (h : ∀ x ∈ j.source, s (j x) = s' x) {x : N} (hx : x ∈ j.source) :
    leftCommutator he s (j x) = leftCommutator he' s' x := by
  have h1 := frameDeriv_eq_of_identification hj j.open_source subset_rfl hs
    (fun y hy => (h y hy).symm) hx
  simp only [leftCommutator, ← h1, h x hx,
    deformationPotential_comp (he := he) (he' := he') (A := 0) (B := 0) hj hx fun _ => rfl]

variable {G : Type*} [Group G] [MulAction G M] [MulAction G N]

/-- A torus end is carried along by an identification. -/
def TorusEnd.map (Φ : TorusEnd e' G) (hj : IsFrameIdentification e' e j)
    (hsmul : ∀ (g : G), ∀ x ∈ j.source, j (g • x) = g • j x)
    (hΦ : ∀ t x, 0 < t → Φ.toFun (t, x) ∈ j.source) : TorusEnd e G where
  toFun p := j (Φ.toFun p)
  length := Φ.length
  turn := Φ.turn
  shift := Φ.shift
  length_pos := Φ.length_pos
  contDiff_turn := Φ.contDiff_turn
  turn_mem := Φ.turn_mem
  contMDiffOn_toFun := hj.contMDiffOn.comp Φ.contMDiffOn_toFun fun p hp => hΦ p.1 p.2 hp
  mfderiv_toFun t x i ht := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t, x) :=
      (Φ.contMDiffOn_toFun.contMDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
        ht)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_apply (t, x) (hj.mdifferentiableAt (hΦ t x ht)) h1 (endBasis i)
    refine h2.trans ?_
    rw [Φ.mfderiv_toFun t x i ht, map_smul, map_sum]
    simp only [map_smul, hj.mfderiv_eq _ (hΦ t x ht)]
  toFun_eq_iff t t' x y ht ht' := by
    rw [← Φ.toFun_eq_iff t t' x y ht ht']
    exact j.injOn.eq_iff (hΦ t x ht) (hΦ t' y ht')
  smul_toFun g t x ht := by rw [← hsmul g _ (hΦ t x ht), Φ.smul_toFun g t x ht]

end Identification

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]

/-- A half of a twisted space: the ends are torus ends and one half cylinder over `N`. -/
structure TwistedHalf (f : Fin 3 → (y : N) → TangentSpace J y) (A : N → Matrix (Fin 4) (Fin 4) ℝ)
    (c : N → ℍ[ℝ]) where
  /-- The framed manifold. -/
  toPiece : Piece (Fin 2 → ℤˣ) pairTwist
  /-- The time on the torus ends. -/
  time : toPiece → ℝ
  /-- The number of torus ends. -/
  card : ℕ
  /-- The torus ends. -/
  ends : Fin card → TorusEnd toPiece.frame (Fin 2 → ℤˣ)
  /-- The time on the neck. -/
  neckTime : toPiece → ℝ
  /-- The coordinates of the neck. -/
  neck : OpenPartialHomeomorph (ℝ × N) toPiece
  /-- The complex structure. -/
  complexField : toPiece → ℍ[ℝ]
  isProductEnd : IsProductEnd (Fin 2 → ℤˣ) f toPiece.frame neckTime A neck
  isNeckTimeFunction : IsNeckTimeFunction (Fin 2 → ℤˣ) toPiece.frame neckTime
  contMDiff_time : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ time
  time_smul (g : Fin 2 → ℤˣ) (x : toPiece) : time (g • x) = time x
  time_toFun (k : Fin card) (t : ℝ) (x : Fin 3 → ℝ) : 0 < t → time ((ends k).toFun (t, x)) = t
  exists_toFun_eq (x : toPiece) : 0 < time x → ∃ k y, (ends k).toFun (time x, y) = x
  eq_of_toFun_eq (k l : Fin card) (t : ℝ) (x y : Fin 3 → ℝ) : 0 < t →
    (ends k).toFun (t, x) = (ends l).toFun (t, y) → k = l
  time_eq_of_neckTime (x : toPiece) : 0 < neckTime x → time x = -1
  neckTime_eq_of_time (x : toPiece) : 0 < time x → neckTime x = -1
  isCompact_le (r : ℝ) : IsCompact {x | time x ≤ r ∧ neckTime x ≤ r}
  contMDiff_complexField : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ complexField
  complexField_mul_self (x : toPiece) : complexField x * complexField x = -1
  complexField_smul (g : Fin 2 → ℤˣ) (x : toPiece) : complexField (g • x) = complexField x
  complexField_neck (t : ℝ) (y : N) : 0 < t → complexField (neck (t, y)) = c y
  exists_bound : ∃ C, ∀ i x, ‖frameDeriv toPiece.frame i complexField x‖ ≤ C
  exists_leftCommutator_eq_zero : ∃ r, ∀ x, r < time x →
    leftCommutator toPiece.isLocalFrameOn complexField x = 0

/-- A piece with torus ends and a complex structure on its forms is a twisted space. -/
def Piece.toTwistedSpace (X : Piece (Fin 2 → ℤˣ) pairTwist) {τ : X → ℝ} {n : ℕ}
    {Φ : Fin n → TorusEnd X.frame (Fin 2 → ℤˣ)} (h : IsEndSystem τ Φ) {c : X → ℍ[ℝ]}
    (hc : IsComplexField X.isLocalFrameOn (Fin 2 → ℤˣ) c) : TwistedSpace where
  carrier := X
  frame := X.frame
  isLocalFrameOn := X.isLocalFrameOn
  isTwist := X.isTwist
  time := τ
  card := n
  ends := Φ
  isEndSystem := h
  complexField := c
  isComplexField := hc

namespace TwistedHalf

variable {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The torus ends do not meet the neck. -/
theorem neckTime_toFun (L : TwistedHalf f A c) (m : Fin L.card) {t : ℝ} (ht : 0 < t)
    (x : Fin 3 → ℝ) : L.neckTime ((L.ends m).toFun (t, x)) = -1 :=
  L.neckTime_eq_of_time _ (by rwa [L.time_toFun m t x ht])

section Union

variable {f' : Fin 3 → (y : N) → TangentSpace J y} {A' : N → Matrix (Fin 4) (Fin 4) ℝ}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : Piece (Fin 2 → ℤˣ) pairTwist}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
  {T : ℝ}
  (h : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime R.neckTime
    σ T)
  (hik : ∀ t y, 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y)))
  {V : Type*} {a : L.toPiece → V} {b : R.toPiece → V} {v : N → V}
  (ha : ∀ t y, 0 < t → a (L.neck (t, y)) = v y) (hb : ∀ t y, 0 < t → b (R.neck (t, y)) = v y)
include h hik ha hb

/-- Functions on both halves which do not depend on the time of the neck agree on the neck. -/
theorem eq_symm_of_abs_lt {z : X} (hz : |σ z| < T) : a (i.symm z) = b (k.symm z) := by
  obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
  have h1 : z ∈ i.target := by
    rw [h.left.target_eq]
    exact hz2
  have h2 : L.neckTime (i.symm z) < 2 * T := by
    have h3 := i.map_target h1
    rwa [h.left.source_eq] at h3
  have h3 := h.left.apply_eq _ h2
  rw [i.right_inv h1] at h3
  have h4 : 0 < L.neckTime (i.symm z) := by linarith
  obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq _ h4
  have h5 := hik _ y h4 h2
  rw [hy, i.right_inv h1] at h5
  have h6 : 0 < 2 * T - L.neckTime (i.symm z) := by linarith
  have h7 : R.neck (2 * T - L.neckTime (i.symm z), y) ∈ k.source := by
    rw [h.right.source_eq]
    exact (R.isProductEnd.height _ h6).trans_lt (by linarith)
  rw [← hy, ha _ _ h4, h5, k.left_inv h7, hb _ _ h6]

/-- The glued function on the left half. -/
theorem neckGlue_left {x : L.toPiece} (hx : x ∈ i.source) : neckGlue i k σ a b (i x) = a x := by
  rw [neckGlue]
  split_ifs with h1
  · rw [i.left_inv hx]
  · have h2 : i x ∈ i.target := i.map_source hx
    rw [h.left.target_eq] at h2
    have h3 : σ (i x) < T := h2
    rw [← eq_symm_of_abs_lt h hik ha hb (abs_lt.2 ⟨by linarith, h3⟩), i.left_inv hx]

/-- The glued function on the right half. -/
theorem neckGlue_right {x : R.toPiece} (hx : x ∈ k.source) : neckGlue i k σ a b (k x) = b x := by
  rw [neckGlue]
  split_ifs with h1
  · have h2 : k x ∈ k.target := k.map_source hx
    rw [h.right.target_eq] at h2
    have h3 : -σ (k x) < T := h2
    rw [eq_symm_of_abs_lt h hik ha hb (abs_lt.2 ⟨by linarith, by linarith⟩), k.left_inv hx]
  · rw [k.left_inv hx]

end Union

/-- **The union of two halves** has torus ends and a complex structure. -/
theorem exists_union {f' : Fin 3 → (y : N) → TangentSpace J y} {A' : N → Matrix (Fin 4) (Fin 4) ℝ}
    {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : Piece (Fin 2 → ℤˣ) pairTwist}
    {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
    {T : ℝ} (h : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime
      R.neckTime σ T) (hT : 1 ≤ T)
    (hik : ∀ t y, 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y))) :
    ∃ (τ : X → ℝ) (Φ : Fin (L.card + R.card) → TorusEnd X.frame (Fin 2 → ℤˣ)) (v : X → ℍ[ℝ]),
      IsEndSystem τ Φ ∧ IsComplexField X.isLocalFrameOn (Fin 2 → ℤˣ) v ∧
      (∀ x ∈ i.source, τ (i x) = L.time x ∧ v (i x) = L.complexField x) ∧
      ∀ x ∈ k.source, τ (k x) = R.time x ∧ v (k x) = R.complexField x := by
  have hLt : ∀ t y, 0 < t → L.time (L.neck (t, y)) = (fun _ : N => (-1 : ℝ)) y := fun t y ht =>
    L.time_eq_of_neckTime _ (by rwa [L.isProductEnd.height (t, y) ht])
  have hRt : ∀ t y, 0 < t → R.time (R.neck (t, y)) = (fun _ : N => (-1 : ℝ)) y := fun t y ht =>
    R.time_eq_of_neckTime _ (by rwa [R.isProductEnd.height (t, y) ht])
  set τ : X → ℝ := neckGlue i k σ L.time R.time
  set v : X → ℍ[ℝ] := neckGlue i k σ L.complexField R.complexField
  have hτL : ∀ x ∈ i.source, τ (i x) = L.time x := fun x hx => neckGlue_left h hik hLt hRt hx
  have hτR : ∀ x ∈ k.source, τ (k x) = R.time x := fun x hx => neckGlue_right h hik hLt hRt hx
  have hvL : ∀ x ∈ i.source, v (i x) = L.complexField x := fun x hx =>
    neckGlue_left h hik L.complexField_neck R.complexField_neck hx
  have hvR : ∀ x ∈ k.source, v (k x) = R.complexField x := fun x hx =>
    neckGlue_right h hik L.complexField_neck R.complexField_neck hx
  have hiS : ∀ x, x ∈ i.source ↔ L.neckTime x < 2 * T := fun x => by
    rw [h.left.source_eq]
    rfl
  have hkS : ∀ x, x ∈ k.source ↔ R.neckTime x < 2 * T := fun x => by
    rw [h.right.source_eq]
    rfl
  have hX : ∀ z, (∃ x ∈ i.source, L.neckTime x ≤ T ∧ i x = z) ∨
      ∃ x ∈ k.source, R.neckTime x ≤ T ∧ k x = z := fun z => by
    rcases le_or_gt (σ z) 0 with hz | hz
    · have h1 : z ∈ i.target := by
        rw [h.left.target_eq]
        exact hz.trans_lt (by linarith)
      have h2 := i.map_target h1
      have h3 := h.left.apply_eq _ ((hiS _).1 h2)
      rw [i.right_inv h1] at h3
      exact Or.inl ⟨_, h2, by linarith, i.right_inv h1⟩
    · have h1 : z ∈ k.target := by
        rw [h.right.target_eq]
        show -σ z < T
        linarith
      have h2 := k.map_target h1
      have h3 := h.right.apply_eq _ ((hkS _).1 h2)
      rw [k.right_inv h1] at h3
      exact Or.inr ⟨_, h2, by linarith, k.right_inv h1⟩
  have hiG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ i.source, i (g • x) = g • i x := fun g x hx =>
    h.left.map_smul g x ((hiS x).1 hx)
  have hkG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ k.source, k (g • x) = g • k x := fun g x hx =>
    h.right.map_smul g x ((hkS x).1 hx)
  have hiG' : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ i.source, g • x ∈ i.source := fun g x hx => by
    rwa [hiS, L.isNeckTimeFunction.smul, ← hiS]
  have hkG' : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ k.source, g • x ∈ k.source := fun g x hx => by
    rwa [hkS, R.isNeckTimeFunction.smul, ← hkS]
  have hLm : ∀ m t x, 0 < t → (L.ends m).toFun (t, x) ∈ i.source := fun m t x ht => by
    rw [hiS, L.neckTime_toFun m ht]
    linarith
  have hRm : ∀ m t x, 0 < t → (R.ends m).toFun (t, x) ∈ k.source := fun m t x ht => by
    rw [hkS, R.neckTime_toFun m ht]
    linarith
  let Ψ : Fin L.card ⊕ Fin R.card → TorusEnd X.frame (Fin 2 → ℤˣ) := Sum.elim
    (fun m => (L.ends m).map h.left.identification hiG (hLm m))
    fun m => (R.ends m).map h.right.identification hkG (hRm m)
  have hτc : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ τ := h.contMDiff_neckGlue hT
    (fun z hz => eq_symm_of_abs_lt h hik hLt hRt (hz.trans_le hT)) L.contMDiff_time R.contMDiff_time
  have hvc : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v := h.contMDiff_neckGlue hT
    (fun z hz => eq_symm_of_abs_lt h hik L.complexField_neck R.complexField_neck (hz.trans_le hT))
    L.contMDiff_complexField R.contMDiff_complexField
  have hcomp : ∀ r, IsCompact {z | τ z ≤ r} := fun r => by
    have h1 : IsCompact (i '' {x | L.time x ≤ r ∧ L.neckTime x ≤ T}) := by
      refine ((L.isCompact_le (max r T)).of_isClosed_subset ?_ fun x hx =>
        ⟨hx.1.trans (le_max_left _ _), hx.2.trans (le_max_right _ _)⟩).image_of_continuousOn
        (i.continuousOn.mono fun x hx => (hiS x).2 (hx.2.trans_lt (by linarith)))
      exact (isClosed_le L.contMDiff_time.continuous continuous_const).inter
        (isClosed_le L.isNeckTimeFunction.contMDiff.continuous continuous_const)
    have h2 : IsCompact (k '' {x | R.time x ≤ r ∧ R.neckTime x ≤ T}) := by
      refine ((R.isCompact_le (max r T)).of_isClosed_subset ?_ fun x hx =>
        ⟨hx.1.trans (le_max_left _ _), hx.2.trans (le_max_right _ _)⟩).image_of_continuousOn
        (k.continuousOn.mono fun x hx => (hkS x).2 (hx.2.trans_lt (by linarith)))
      exact (isClosed_le R.contMDiff_time.continuous continuous_const).inter
        (isClosed_le R.isNeckTimeFunction.contMDiff.continuous continuous_const)
    refine (h1.union h2).of_isClosed_subset (isClosed_le hτc.continuous continuous_const)
      fun z hz => ?_
    rcases hX z with ⟨x, hx, hx', rfl⟩ | ⟨x, hx, hx', rfl⟩
    · exact Or.inl ⟨x, ⟨(hτL x hx).symm.trans_le hz, hx'⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨(hτR x hx).symm.trans_le hz, hx'⟩, rfl⟩
  have hΨ : IsEndSystem τ Ψ := by
    refine ⟨⟨hτc, fun g z => ?_, ?_, fun z hz => ?_, ?_⟩, hcomp⟩
    · rcases hX z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
      · rw [← hiG g x hx, hτL _ (hiG' g x hx), hτL x hx, L.time_smul]
      · rw [← hkG g x hx, hτR _ (hkG' g x hx), hτR x hx, R.time_smul]
    · rintro (m | m) t x ht
      · exact (hτL _ (hLm m t x ht)).trans (L.time_toFun m t x ht)
      · exact (hτR _ (hRm m t x ht)).trans (R.time_toFun m t x ht)
    · rcases hX z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
      · rw [hτL x hx] at hz ⊢
        obtain ⟨m, y, hy⟩ := L.exists_toFun_eq x hz
        exact ⟨Sum.inl m, y, congrArg i hy⟩
      · rw [hτR x hx] at hz ⊢
        obtain ⟨m, y, hy⟩ := R.exists_toFun_eq x hz
        exact ⟨Sum.inr m, y, congrArg k hy⟩
    · have key : ∀ m n t x y, 0 < t →
          i ((L.ends m).toFun (t, x)) ≠ k ((R.ends n).toFun (t, y)) := fun m n t x y ht h1 => by
        have h2 := h.left.apply_eq _ ((hiS _).1 (hLm m t x ht))
        have h3 := h.right.apply_eq _ ((hkS _).1 (hRm n t y ht))
        rw [L.neckTime_toFun m ht, h1] at h2
        rw [R.neckTime_toFun n ht] at h3
        linarith
      rintro (m | m) (n | n) t x y ht h1
      · exact congrArg _ (L.eq_of_toFun_eq m n t x y ht (i.injOn (hLm m t x ht) (hLm n t y ht) h1))
      · exact absurd h1 (key m n t x y ht)
      · exact absurd h1.symm (key n m t y x ht)
      · exact congrArg _ (R.eq_of_toFun_eq m n t x y ht (k.injOn (hRm m t x ht) (hRm n t y ht) h1))
  refine ⟨τ, Ψ ∘ finSumFinEquiv.symm, v, ⟨⟨hτc, hΨ.smul, fun m => hΨ.height _, fun z hz => ?_,
    fun m n t x y ht h1 => finSumFinEquiv.symm.injective (hΨ.disjoint _ _ t x y ht h1)⟩, hcomp⟩,
    ⟨hvc, fun z => ?_, fun g z => ?_, ?_, ?_⟩, fun x hx => ⟨hτL x hx, hvL x hx⟩,
    fun x hx => ⟨hτR x hx, hvR x hx⟩⟩
  · obtain ⟨m, y, hy⟩ := hΨ.exists_eq z hz
    exact ⟨finSumFinEquiv m, y, by simpa using hy⟩
  · rcases hX z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
    · rw [hvL x hx, L.complexField_mul_self]
    · rw [hvR x hx, R.complexField_mul_self]
  · rcases hX z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
    · rw [← hiG g x hx, hvL _ (hiG' g x hx), hvL x hx, L.complexField_smul]
    · rw [← hkG g x hx, hvR _ (hkG' g x hx), hvR x hx, R.complexField_smul]
  · obtain ⟨C, hC⟩ := L.exists_bound
    obtain ⟨C', hC'⟩ := R.exists_bound
    refine ⟨max C C', fun m z => ?_⟩
    rcases hX z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
    · rw [← frameDeriv_eq_of_identification h.left.identification i.open_source subset_rfl hvc
        (fun y hy => (hvL y hy).symm) hx]
      exact (hC m x).trans (le_max_left _ _)
    · rw [← frameDeriv_eq_of_identification h.right.identification k.open_source subset_rfl hvc
        (fun y hy => (hvR y hy).symm) hx]
      exact (hC' m x).trans (le_max_right _ _)
  · obtain ⟨r, hr⟩ := L.exists_leftCommutator_eq_zero
    obtain ⟨r', hr'⟩ := R.exists_leftCommutator_eq_zero
    refine HasCompactSupport.intro (hcomp (max r r')) fun z hz => ?_
    have hz' : max r r' < τ z := not_le.1 hz
    rcases hX z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
    · rw [leftCommutator_comp h.left.identification hvc hvL hx]
      exact hr x ((le_max_left _ _).trans_lt (hz'.trans_eq (hτL x hx)))
    · rw [leftCommutator_comp h.right.identification hvc hvR hx]
      exact hr' x ((le_max_right _ _).trans_lt (hz'.trans_eq (hτR x hx)))

/-- **The unions along a neck** of left halves `L a` and right halves `R b` with opposite ends are
twisted spaces. -/
theorem exists_isNeckFamily [Nonempty N] {κ κ' : Type*} (L : κ → TwistedHalf f A c)
    (R : κ' → TwistedHalf (fun i y => -f i y) (fun y => -A y) c) {T : ℝ} (hT : 1 ≤ T) :
    ∃ (X : κ → κ' → TwistedSpace) (i : ∀ a b, OpenPartialHomeomorph (L a).toPiece (X a b))
      (k : ∀ a b, OpenPartialHomeomorph (R b).toPiece (X a b)) (σ : ∀ a b, X a b → ℝ),
      IsNeckFamily (Fin 2 → ℤˣ) (fun a => (L a).toPiece.frame) (fun b => (R b).toPiece.frame)
        (fun a b => (X a b).frame) i k (fun a => (L a).neckTime) (fun b => (R b).neckTime) σ
        (fun a => (L a).neck) (fun b => (R b).neck) T ∧
      (∀ a b, ∀ x ∈ (i a b).source, (X a b).time (i a b x) = (L a).time x ∧
        (X a b).complexField (i a b x) = (L a).complexField x) ∧
      ∀ a b, ∀ x ∈ (k a b).source, (X a b).time (k a b x) = (R b).time x ∧
        (X a b).complexField (k a b x) = (R b).complexField x := by
  obtain ⟨X, i, k, σ, h⟩ := Piece.exists_isNeckFamily (fun a => (L a).isProductEnd)
    (fun b => (R b).isProductEnd) (fun a => (L a).isNeckTimeFunction)
    (fun b => (R b).isNeckTimeFunction) (one_pos.trans_le hT)
  choose τ Φ v h1 h2 h3 h4 using fun a b => exists_union (h.isLongNeck a b) hT (h.apply_eq a b)
  exact ⟨fun a b => (X a b).toTwistedSpace (h1 a b) (h2 a b), i, k, σ, h, h3, h4⟩

end TwistedHalf

end FurtherProofs.PropertyP
