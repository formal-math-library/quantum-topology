/-
The number of solutions on spaces with words of letters in their necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ChainFormula
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordNet

/-!
# Numbers as sums over words

The ends of finitely many halves of twisted spaces are joined by plain tubes.  If there are surfaces
in these tubes, then they are cut into letters with one surface each and tubes between them, and the
number of solutions is the sum of signs over all words of solutions on the letters.

## Main result

* `FurtherProofs.PropertyP.exists_number_eq_wordSum`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Filter Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The ends of the halves of a net and of the letters in its necks. -/
private def WordEnd {R : Type} (E : R → Type) (α : Type) : R ⊕ α → Type
  | .inl r => E r
  | .inr _ => ℤˣ

private instance {R α : Type} {E : R → Type} [∀ r, Fintype (E r)] : ∀ x, Fintype (WordEnd E α x)
  | .inl r => inferInstanceAs (Fintype (E r))
  | .inr _ => inferInstanceAs (Fintype ℤˣ)

private instance {R α : Type} {E : R → Type} [∀ r, DecidableEq (E r)] :
    ∀ x, DecidableEq (WordEnd E α x)
  | .inl r => inferInstanceAs (DecidableEq (E r))
  | .inr _ => inferInstanceAs (DecidableEq ℤˣ)

/-- The tubes at the ends of the halves and of the letters. -/
private def wordJoint {ι R : Type} {E : R → Type} (η : (Σ r, E r) ≃ ι × ℤˣ) (m : ι → ℕ) :
    (Σ x, WordEnd E (Σ i, Fin (m i)) x) ≃ (Σ i, Fin (m i + 1)) × ℤˣ :=
  .trans
    { toFun := fun
        | ⟨.inl r, e⟩ => ⟨none, (⟨r, e⟩ : Σ r, E r)⟩
        | ⟨.inr x, s⟩ => ⟨some x, s⟩
      invFun := fun
        | ⟨none, x⟩ => ⟨.inl x.1, x.2⟩
        | ⟨some x, s⟩ => ⟨.inr x, s⟩
      left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
      right_inv := by rintro ⟨_ | _, _⟩ <;> rfl }
    (chainJoint η m)

/-- A family as a sum. -/
private theorem univ_map_eq_sum {α X : Type*} [Fintype α] (f : α → X) :
    Finset.univ.val.map f = ∑ a, ({f a} : Multiset X) := by
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map f), Multiset.map_map]
  rfl

/-- Letters in a neck which are numbered. -/
private theorem inNeck_ofFn {ϑ ι : Type} {N : ι → Type} {i : ι} {c : ℤ} {n : ℕ}
    (g : Fin n → MarkedHalf ϑ (fun _ : ℤˣ => N i) (𝓡 3)) :
    MarkedHalf.inNeck (N := N) i c (List.ofFn g) = ∑ k : Fin n, {MarkedHalf.atEnds (N := N)
      (fun _ => i) (fun s => c + 2 * (k : ℕ) + if s = 1 then 0 else 1) (g k)} := by
  rw [MarkedHalf.inNeck, ← univ_map_eq_sum, Fin.univ_val_map]
  exact congrArg _ (List.ext_getElem (by simp) fun i h h' => by simp)

variable {ϑ K ι R : Type} {N : ι → Type} {E : R → Type} {η : (Σ r, E r) ≃ ι × ℤˣ}

/-- The halves of a net and the letters in its necks. -/
private def wordPiece (p : ∀ r, MixedPiece ϑ (fun e : E r => N (η ⟨r, e⟩).1) K)
    (a : ∀ i, NetPiece ϑ (N i) ℤˣ K) (m : ι → ℕ) : ∀ x : R ⊕ Σ i, Fin (m i),
      MixedPiece ϑ (fun e : WordEnd E _ x => N (wordJoint η m ⟨x, e⟩).1.1) K
  | .inl r => p r
  | .inr x => a x.1

/-- Solutions on all these halves. -/
private def wordSolutions (p : ∀ r, MixedPiece ϑ (fun e : E r => N (η ⟨r, e⟩).1) K)
    (a : ∀ i, NetPiece ϑ (N i) ℤˣ K) (m : ι → ℕ) :
    (∀ r, (p r).solutions) × (∀ x : Σ i, Fin (m i), (a x.1).solutions) ≃
      ∀ x, (wordPiece p a m x).solutions :=
  (Equiv.sumPiEquivProdPi fun x => (wordPiece p a m x).solutions).symm

variable {p : ∀ r, MixedPiece ϑ (fun e : E r => N (η ⟨r, e⟩).1) K}
  {a t : ∀ i, NetPiece ϑ (N i) ℤˣ K} {m : ι → ℕ} (y : ∀ r, (p r).solutions)
  (z : ∀ x : Σ i, Fin (m i), (a x.1).solutions)

/-- The limits in the tubes of a net. -/
private def tubePoint (b : Σ i, Fin (m i + 1)) : K :=
  Fin.cases ((p _).point (y (η.symm (b.1, 1)).1) (η.symm (b.1, 1)).2)
    (fun k => (a b.1).point (z ⟨b.1, k⟩) (-1)) b.2

/-- The limits at both ends of all tubes are the same if and only if the words lead from end to
end. -/
private theorem forall_point_iff {k : (Σ i, Fin (m i + 1)) → K} :
    (∀ x e, (wordPiece p a m x).point (wordSolutions p a m (y, z) x) e =
      k (wordJoint η m ⟨x, e⟩).1) ↔
    IsWordNet η p a y (fun i => List.ofFn fun k => z ⟨i, k⟩) ∧ k = tubePoint y z := by
  have hs : (-1 : ℤˣ) ≠ 1 := by decide
  constructor
  · intro h
    have h1 (i : ι × ℤˣ) : k (outerTube m i).1 = (p _).point (y (η.symm i).1) (η.symm i).2 :=
      (congrArg (fun i => k (outerTube m i).1) (η.apply_symm_apply i)).symm.trans
        (h (.inl (η.symm i).1) (η.symm i).2).symm
    have h2 (x : Σ i, Fin (m i)) (s : ℤˣ) : (a x.1).point (z x) s =
        k ⟨x.1, if s = 1 then x.2.castSucc else x.2.succ⟩ := h (.inr x) s
    have h3 (i : ι) := h1 (i, -1)
    have h4 (x : Σ i, Fin (m i)) := h2 x (-1)
    simp only [outerTube, hs, if_false] at h3 h4
    exact ⟨fun i => isWalk_ofFn.2 ⟨fun j => k ⟨i, j⟩, h1 (i, 1), h3 i, fun j => ⟨h2 ⟨i, j⟩ 1,
      h4 ⟨i, j⟩⟩⟩, funext fun ⟨i, j⟩ => Fin.cases (h1 (i, 1)) (fun j => (h4 ⟨i, j⟩).symm) j⟩
  · rintro ⟨h, rfl⟩
    choose P h1 h2 h3 using fun i => isWalk_ofFn.1 (h i)
    obtain h4 : tubePoint y z = fun b => P b.1 b.2 := funext fun ⟨i, j⟩ =>
      Fin.cases (h1 i).symm (fun j => (h3 i j).2) j
    have h5 (i : ι × ℤˣ) : (p _).point (y (η.symm i).1) (η.symm i).2 =
        P (outerTube m i).1.1 (outerTube m i).1.2 := by
      obtain ⟨i, s⟩ := i
      rcases Int.units_eq_one_or s with rfl | rfl
      exacts [(h1 i).symm, (h2 i).symm]
    rw [h4]
    rintro (r | x) e
    · have h6 := h5 (η ⟨r, e⟩)
      rw [η.symm_apply_apply] at h6
      exact h6
    · rcases Int.units_eq_one_or e with rfl | rfl
      exacts [(h3 _ _).1, (h3 _ _).2]

section Signs

open MarkedHalf

/-- The number of an end of a tube in its neck. -/
private abbrev tubePlace {m : ι → ℕ} (l : (Σ i, Fin (m i + 1)) × ℤˣ) : ι × ℤ :=
  (l.1.1, 2 * (l.1.2 : ℕ) + if l.2 = 1 then 0 else 1)

/-- Different ends have different numbers. -/
private theorem injective_tubePlace {m : ι → ℕ} :
    Injective (tubePlace : (Σ i, Fin (m i + 1)) × ℤˣ → ι × ℤ) := by
  have hs : (-1 : ℤˣ) ≠ 1 := by decide
  rintro ⟨⟨i, n⟩, s⟩ ⟨⟨i', n'⟩, s'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain rfl : i = i' := h1
  have h3 : n = n' ∧ s = s' := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl <;>
      simp only [hs, if_true, if_false] at h2
    · exact ⟨Fin.ext (by omega), rfl⟩
    · omega
    · omega
    · exact ⟨Fin.ext (by omega), rfl⟩
  rw [h3.1, h3.2]

variable [Fintype ϑ] [Fintype ι]

/-- The tubes of a net. -/
private theorem right_eq (s : ℝ≥0) {τ : ∀ i, K ≃ (t i).solutions} :
    (Finset.univ.val.map fun b : Σ i, Fin (m i + 1) => map (N' := fun l => N (tubePlace l).1)
      (Prod.mk b) ((t b.1).marked s (τ b.1 (tubePoint y z b)))).map
        (map (N' := fun l => N l.1) tubePlace) =
      wordRight η p a t τ s y fun i => List.ofFn fun k => z ⟨i, k⟩ := by
  rw [Multiset.map_map, univ_map_eq_sum, wordRight, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (p _).point (y (η.symm (i, 1)).1) (η.symm (i, 1)).2 ::
      (List.ofFn fun k => z ⟨i, k⟩).map (fun c => (a i).point c (-1)) =
      List.ofFn fun n => tubePoint y z ⟨i, n⟩ := by
    rw [List.map_ofFn, List.ofFn_succ]
    rfl
  rw [h1, List.map_ofFn, inNeck_ofFn]
  refine Finset.sum_congr rfl fun n _ => congrArg (fun P : ℤˣ → ℤ => {atEnds (N := N)
    (fun _ => i) P ((t i).marked s (τ i (tubePoint y z ⟨i, n⟩)))})
      (a₁ := fun s : ℤˣ => (tubePlace (⟨i, n⟩, s)).2) (funext fun s => ?_)
  rw [zero_add]

variable [Fintype R] [∀ r, Fintype (E r)]

/-- The left halves of a net. -/
private theorem left_eq (s : ℝ≥0) :
    (Finset.univ.val.map fun x => map (N' := fun l => N (tubePlace l).1)
      (fun e => wordJoint η m ⟨x, e⟩) ((wordPiece p a m x).marked s
        (wordSolutions p a m (y, z) x))).map (map (N' := fun l => N l.1) tubePlace) =
      wordLeft η p a s y fun i => List.ofFn fun k => z ⟨i, k⟩ := by
  rw [Multiset.map_map, univ_map_eq_sum, Fintype.sum_sum_type, wordLeft, Fintype.sum_sigma]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · refine congrArg (fun P => {atEnds (N := N) (fun e => (η ⟨r, e⟩).1) P ((p r).marked s (y r))})
      (funext fun e => ?_)
    change 2 * (((if (η ⟨r, e⟩).2 = 1 then 0 else Fin.last _ : Fin (m _ + 1)) : ℕ) : ℤ) +
      (if (η ⟨r, e⟩).2 = 1 then 0 else 1) = _
    split_ifs <;> simp
  · rw [List.map_ofFn, inNeck_ofFn]
    refine Finset.sum_congr rfl fun k _ => congrArg (fun P : ℤˣ → ℤ => {atEnds (N := N)
      (fun _ => i) P ((a i).marked s (z ⟨i, k⟩))})
        (a₁ := fun s : ℤˣ => (tubePlace (wordJoint η m ⟨.inr ⟨i, k⟩, s⟩)).2) (funext fun s => ?_)
    change 2 * (((if s = 1 then k.castSucc else k.succ : Fin (m _ + 1)) : ℕ) : ℤ) +
      (if -s = 1 then 0 else 1) = _
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [add_comm]
    · simp
      ring

end Signs

/-- A half of a twisted space with its slices. -/
private structure SlicedHalf where
  /-- The slices. -/
  slices : Type
  [topologicalSpace : TopologicalSpace slices]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) slices]
  [mulAction : MulAction (Fin 2 → ℤˣ) slices]
  /-- The frame of the slices. -/
  {frame : Fin 3 → (y : slices) → TangentSpace (𝓡 3) y}
  /-- The rotation of the frame on the neck. -/
  {turn : slices → Matrix (Fin 4) (Fin 4) ℝ}
  /-- The complex structure on the neck. -/
  {field : slices → ℍ[ℝ]}
  /-- The half. -/
  half : TwistedHalf frame turn field

private instance (q : SlicedHalf) : TopologicalSpace q.slices := q.topologicalSpace

private instance (q : SlicedHalf) : ChartedSpace (EuclideanSpace ℝ (Fin 3)) q.slices :=
  q.chartedSpace

private instance (q : SlicedHalf) : MulAction (Fin 2 → ℤˣ) q.slices := q.mulAction

section Group

variable {R α S S₀ : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [MulAction (Fin 2 → ℤˣ) S] [TopologicalSpace S₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S₀]
  [MulAction (Fin 2 → ℤˣ) S₀] {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y}
  {B : S → Matrix (Fin 4) (Fin 4) ℝ} {b : S → ℍ[ℝ]} {L : TwistedHalf F B b}
  {F₀ : Fin 3 → (y : S₀) → TangentSpace (𝓡 3) y} {B₀ : S₀ → Matrix (Fin 4) (Fin 4) ℝ}
  {b₀ : S₀ → ℍ[ℝ]} {O : TwistedHalf F₀ B₀ b₀} {q : R ⊕ α → SlicedHalf}

/-- The half `O` instead of the first parts. -/
private def grouped (O : TwistedHalf F₀ B₀ b₀) (q : R ⊕ α → SlicedHalf) : Option α → SlicedHalf
  | none => ⟨S₀, O⟩
  | some x => q (.inr x)

/-- Some parts of a disjoint union are taken together. -/
private theorem exists_isSum_grouped {φ : ∀ x, (q x).slices → S}
    {j : ∀ x, (q x).half.toPiece → L.toPiece} (hL : L.IsSum (fun x => (q x).half) φ j)
    {φ₀ : ∀ r, (q (.inl r)).slices → S₀} {j₀ : ∀ r, (q (.inl r)).half.toPiece → O.toPiece}
    (hO : O.IsSum (fun r => (q (.inl r)).half) φ₀ j₀) :
    ∃ (ψ : ∀ x, (grouped O q x).slices → S) (l : ∀ x, (grouped O q x).half.toPiece → L.toPiece),
      L.IsSum (fun x => (grouped O q x).half) ψ l ∧ (∀ r y, ψ none (φ₀ r y) = φ (.inl r) y) ∧
        (∀ x y, ψ (some x) y = φ (.inr x) y) ∧ ∀ x z, l (some x) z = j (.inr x) z := by
  obtain ⟨ψ, hψ, hψφ⟩ := exists_isFrameEmbedding_of_sigma hO.isFrameEmbedding hO.bijective_slices
    (fun r => hL.isFrameEmbedding (.inl r)) (by
      rintro ⟨r, y⟩ ⟨r', y'⟩ h
      cases hL.bijective_slices.1 (a₁ := ⟨.inl r, y⟩) (a₂ := ⟨.inl r', y'⟩) h
      rfl)
  let γ : Option α → Type := fun | none => R | some _ => Unit
  let θ : ∀ x, γ x → R ⊕ α := fun | none => .inl | some x => fun _ => .inr x
  let φ' : ∀ x c, (q (θ x c)).slices → (grouped O q x).slices := fun
    | none => φ₀
    | some x => fun _ => id
  let j' : ∀ x c, (q (θ x c)).half.toPiece → (grouped O q x).half.toPiece := fun
    | none => j₀
    | some x => fun _ => id
  have h1 : Bijective fun p : Σ x, γ x => θ p.1 p.2 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | a, b⟩ ⟨_ | a', b'⟩ hab
      · exact congrArg (Sigma.mk none) (Sum.inl_injective hab)
      · exact (Sum.inl_ne_inr hab).elim
      · exact (Sum.inr_ne_inl hab).elim
      · obtain rfl : a = a' := Sum.inr_injective hab
        rfl
    · rintro (b | a)
      · exact ⟨⟨none, b⟩, rfl⟩
      · exact ⟨⟨some a, ()⟩, rfl⟩
  have h2 : ∀ x, (grouped O q x).half.IsSum (fun c => (q (θ x c)).half) (φ' x) (j' x)
    | none => hO
    | some x => ⟨fun _ => ⟨(Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph, injective_id,
      fun _ _ => rfl, fun i y => congrArg (fun B => B ((q (.inr x)).frame i y))
        (mfderiv_id (M := (q (.inr x)).slices))⟩, fun _ => .id,
      (Equiv.uniqueSigma fun _ : Unit => (q (.inr x)).half.toPiece).bijective, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  let ψ' : ∀ x, (grouped O q x).slices → S := fun
    | none => ψ
    | some x => φ (.inr x)
  obtain ⟨l, hl, h⟩ := hL.exists_group h1 h2 (ψ := ψ') (fun
    | none => hψ
    | some x => hL.isFrameEmbedding (.inr x)) fun
      | none => hψφ
      | some x => fun _ _ => rfl
  exact ⟨ψ', l, h, hψφ, fun _ _ => rfl, fun x => hl (some x) ()⟩

end Group

/-- The image of a surface in the middle of a tube, if the tube is a part of a longer one. -/
private theorem exists_isLetter {N : Type} {Y Z X : Piece (Fin 2 → ℤˣ) pairTwist} {W : Set Y}
    {g : Y → Z} (hg : Piece.IsPartOn g W) {H : Z → X} (hH : Piece.IsPart H) {w : ℝ × N → Y}
    {Φ : ℝ × N → X} {l : Place Y} {h : ℝ × N → ℂ} {κ C : ℝ} (hκ : 0 < κ) (hC : κ * (|C| + 1) < 2)
    (hlW : l.region ⊆ W) (hlr : l.region = w '' {z | z.1 ∈ Ioo (-1) 1})
    (hlw : ∀ z, l.toFun (w z) = h z)
    (hw : ∀ t y, |t| < 1 → H (g (w (t, y))) = Φ (κ * (C + t), y)) :
    ∃ P : Place Z, l.IsImage g P ∧ (P.map hH).IsLetter Φ h := by
  obtain ⟨P, hP⟩ := Place.exists_isImage hg hlW
  have h1 := Place.isImage_map hH P
  have h2 (z : ℝ × N) (hz : |z.1 - κ * C| < κ) : |(z.1 - κ * C) / κ| < 1 := by
    rwa [abs_div, abs_of_pos hκ, div_lt_one hκ]
  have h3 (z : ℝ × N) (hz : |z.1 - κ * C| < κ) :
      H (g (w ((z.1 - κ * C) / κ, z.2))) = Φ z := by
    rw [hw _ _ (h2 z hz), mul_add, mul_div_cancel₀ _ hκ.ne', add_sub_cancel]
  have h4 (z : ℝ × N) (hz : |z.1 - κ * C| < κ) : w ((z.1 - κ * C) / κ, z.2) ∈ l.region :=
    hlr.superset ⟨_, abs_lt.1 (h2 z hz), rfl⟩
  refine ⟨P, hP, κ * C, κ, hκ, ?_, ?_, fun z hz => ?_⟩
  · rw [abs_mul, abs_of_pos hκ]
    linarith
  · rw [h1.region_eq, hP.region_eq, hlr]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(κ * (C + z.1), z.2), ?_, (hw z.1 z.2 (abs_lt.2 hz)).symm⟩
      rw [mem_ofPred_eq, mul_add, add_sub_cancel_left, abs_mul, abs_of_pos hκ]
      exact (mul_lt_mul_of_pos_left (abs_lt.2 hz) hκ).trans_eq (mul_one κ)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, ⟨_, ⟨_, abs_lt.1 (h2 z hz), rfl⟩, rfl⟩, h3 z hz⟩
  · rw [← h3 z hz, h1.apply_eq _ (hP.region_eq.superset ⟨_, h4 z hz, rfl⟩),
      hP.apply_eq _ (h4 z hz), hlw]

/-- There are finitely many functions with values `1` and `-1`. -/
private theorem card_signFunctions_pos (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N] [CompactSpace N] :
    0 < Nat.card (signFunctions N) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := finite_signFunctions N
  exact Nat.card_pos

section Number

variable {ϑ K ι R : Type} [Fintype ϑ] [Fintype ι] [Fintype R] {N : ι → Type} {E : R → Type}
  [∀ r, Fintype (E r)] [∀ i, TopologicalSpace (N i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N i)]
  [∀ i, MulAction (Fin 2 → ℤˣ) (N i)] [∀ i, IsManifold (𝓡 3) ∞ (N i)]
  [∀ i, MeasurableSpace (N i)] [∀ i, BorelSpace (N i)] [∀ i, CompactSpace (N i)]
  [∀ i, T2Space (N i)] [Fintype K] [DecidableEq ι] [DecidableEq R] [∀ r, DecidableEq (E r)]
  {o : ∀ i, Manifold.Orientation (𝓡 3) (N i)} {f : ∀ i, OrientedFrame (o i)}
  {ht : ∀ i, IsTwist (f i).toFun pairTwist} {V : ∀ i, Set (N i)} {T : ∀ i, NeckTerm (f i).isFrame K}
  {δ : ℝ} {η : (Σ r, E r) ≃ ι × ℤˣ} {p : ∀ r, MixedPiece ϑ (fun e : E r => N (η ⟨r, e⟩).1) K}
  {a t : ∀ i, NetPiece ϑ (N i) ℤˣ K} {τ : ∀ i, K ≃ (t i).solutions} {h : ∀ i, ℝ × N i → ℂ}
  {s : ℝ≥0} {U : Ultrafilter ℝ} {Q S₀ : Type} [TopologicalSpace Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace (𝓡 3) y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {π : ∀ i, N i → Q} [TopologicalSpace S₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S₀]
  [MulAction (Fin 2 → ℤˣ) S₀] {F : Fin 3 → (y : S₀) → TangentSpace (𝓡 3) y}
  {B : S₀ → Matrix (Fin 4) (Fin 4) ℝ} {b : S₀ → ℍ[ℝ]} {O : TwistedHalf F B b}
  {φ : ∀ r, (p r).slices → S₀} {j : ∀ r, (p r).half.toPiece → O.toPiece}
  {R₁ : TwistedHalf (fun i y => -F i y) (fun y => -B y) b} {φ₁ : ℤˣ → Q → S₀}
  {τ₁ : R₁.toPiece → ℝ} {j₁ : OpenPartialHomeomorph (ℝ × Q) R₁.toPiece} {X : TwistedSpace}
  {i₁ : OpenPartialHomeomorph O.toPiece X} {k₁ : OpenPartialHomeomorph R₁.toPiece X} {T₁ : ℝ}
  -- the space `X`: the ends of the halves are joined by plain tubes
  (hO : O.IsSum (fun r => (p r).half) φ j) (hR : R₁.IsTube f₁ A c φ₁ τ₁ j₁)
  (hπ : ∀ i, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) (f i).toFun f₁ (π i))
  (hπb : Bijective fun z : Σ i, N i => π z.1 z.2)
  (hφ : ∀ r e y, φ r ((p r).copy e y) = φ₁ (η ⟨r, e⟩).2 (π (η ⟨r, e⟩).1 y))
  (hX : O.IsUnion R₁ X i₁ k₁ T₁) (hXc : X.IsConnected)
  -- the halves, the letters and the tubes between them
  (hpl : ∀ r, (p r).places = [])
  (hpe : ∀ r, (p r).HasEnds (fun e => (f (η ⟨r, e⟩).1).toFun) (fun e => (η ⟨r, e⟩).2)
    (fun _ y => A (π _ y)) fun _ y => c (π _ y))
  (ha : ∀ i, (a i).IsTube (f i).toFun (fun y => A (π i y)) (fun y => c (π i y)) [h i])
  (hq : ∀ i, (t i).IsTube (f i).toFun (fun y => A (π i y)) (fun y => c (π i y)) [])
  -- the data
  (hδ : ∀ i, ∀ e : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
    (f i).isFrame) (sliceOperator (ht i) (f i).isFrame)
      ((((e : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _))) (G : ι → ℤˣ → ℝ)
  (hpr : ∀ r, (p r).IsRegular s (fun e => (η ⟨r, e⟩).2) (fun e => T (η ⟨r, e⟩).1)
    (fun e => V (η ⟨r, e⟩).1) (∑ e, G (η ⟨r, e⟩).1 (η ⟨r, e⟩).2 - (p r).half.degree δ))
  (har : ∀ i, (a i).IsRegular s (fun e => -e) (fun _ => T i) (V i)
    (∑ e, G i (-e) - (a i).half.degree δ))
  (hqr : ∀ i, (t i).IsRegular s (fun e => -e) (fun _ => T i) (V i)
    (-∑ e, G i e - (t i).half.degree (-δ)))
  (hτ : ∀ i k, (t i).point (τ i k) = fun _ => k) (hU : (U : Filter ℝ) ≤ atTop)

include hO hR hπ hπb hφ hX hXc hpl hpe ha hq hδ hpr har hqr hτ hU

open scoped Classical in
/-- The number of solutions with `m i` surfaces in each tube `i`. -/
private theorem exists_number_eq_sum (m : ι → ℕ) :
    ∃ (S : (∀ r, (p r).solutions) → (∀ x : Σ i, Fin (m i), (a x.1).solutions) → ℤ) (d : ℕ),
      d * ∏ r, Nat.card (signFunctions (p r).half.toPiece) =
        2 * ∏ i, Nat.card (signFunctions (N i)) ∧
      (∀ y z, IsWordNet η p a y (fun i => List.ofFn fun k => z ⟨i, k⟩) →
        (S y z = 1 ∨ S y z = -1) ∧
        MarkedHalf.HasNetSign U (wordLeft η p a s y fun i => List.ofFn fun k => z ⟨i, k⟩)
          (wordRight η p a t τ s y fun i => List.ofFn fun k => z ⟨i, k⟩) (S y z)) ∧
      ∃ l : List (Place X.toPiece), HasLetters (fun i z => k₁ (j₁ (z.1, π i z.2))) h m l ∧
        number X l = d * ∑ y with ∀ r, HasTrivialEnds (p r).half.toPiece.frame pairTwist
          (p r).half.time ((p r).value (y r)).1, ∑ z, if IsWordNet η p a y (fun i =>
            List.ofFn fun k => z ⟨i, k⟩) then S y z else 0 := by
  have hs : (-1 : ℤˣ) ≠ 1 := by decide
  obtain ⟨r₀⟩ : Nonempty R := by
    rcases hX.exists_eq_or ((X.ends ⟨0, hXc.1⟩).toFun 0) with ⟨z, -⟩ | ⟨z, -⟩
    · exact ⟨(hO.bijective.2 z).choose.1⟩
    · exact ⟨(hO.bijective_slices.2 (φ₁ 1 (j₁.symm z).2)).choose.1⟩
  have : Nonempty R := ⟨r₀⟩
  have : Nonempty (Σ i, Fin (m i + 1)) :=
    ⟨⟨(η ⟨r₀, ((hpe r₀).bijective.2 (Classical.arbitrary _)).choose.1⟩).1, 0⟩⟩
  have hpe' : ∀ x, (wordPiece p a m x).HasEnds (fun e => (f (wordJoint η m ⟨x, e⟩).1.1).toFun)
      (fun e => (wordJoint η m ⟨x, e⟩).2) (fun e y => A (π (wordJoint η m ⟨x, e⟩).1.1 y))
      fun e y => c (π (wordJoint η m ⟨x, e⟩).1.1 y)
    | .inl r => hpe r
    | .inr x => (ha x.1).hasEnds.mixed
  obtain ⟨S, _, _, _, _, _, _, _, _, _, F', hF, hFt, D, v, L, R', ψ, ψ', jL, jR, hL, hR', hψ⟩ :=
    MixedPiece.exists_isSum (N := fun b : Σ i, Fin (m i + 1) => N b.1) (μ := wordJoint η m)
      (p := wordPiece p a m) (q := fun b => t b.1) (A := fun b y => A (π b.1 y))
      (c := fun b y => c (π b.1 y)) (fun b => ht b.1) hpe' fun b => (hq b.1).hasEnds.mixed
  let q (x : R ⊕ Σ i, Fin (m i)) : SlicedHalf :=
    ⟨(wordPiece p a m x).slices, (wordPiece p a m x).half⟩
  obtain ⟨ψ₀, l₀, hO', hψ₀, hψ₀', hl₀⟩ := exists_isSum_grouped (q := q) hL hO
  have : Nonempty (grouped O q none).slices := ⟨φ r₀ (Classical.arbitrary _)⟩
  choose τ₂ w hw hwl using fun i => (ha i).exists_isTube
  choose τ₃ w' hw' hwl' using fun i => (hq i).exists_isTube
  obtain ⟨Z, i, k, hZ⟩ := L.exists_isUnion R' (le_refl (1 : ℝ))
  have h1 (x : ι × ℤˣ) (y : N x.1) : ψ' (outerTube m x).1 ((t x.1).copy x.2 y) =
      ψ₀ none (φ₁ x.2 (π x.1 y)) := by
    obtain ⟨⟨r, e⟩, rfl⟩ := η.surjective x
    rw [← hφ]
    exact (hψ (.inl r) e y).symm.trans (hψ₀ r _).symm
  have h2 (x : Σ i, Fin (m i)) (e : ℤˣ) (y : N x.1) :
      ψ' ⟨x.1, if e = 1 then x.2.castSucc else x.2.succ⟩ ((t x.1).copy (-e) y) =
        ψ₀ (some x) ((a x.1).copy e y) := (hψ (.inr x) e y).symm.trans (hψ₀' x _).symm
  obtain ⟨H, hH, hHs, hHn, hH1, hHw⟩ := hO'.exists_number_chain (m := m) hR' hπ hπb
    (fun x => hw x.1) (fun b => hw' b.1) hR (fun i => h1 (i, 1)) (fun i y =>
      (congrArg (fun n => ψ' ⟨i, n⟩ ((t i).copy (-1) y)) (if_neg hs)).symm.trans (h1 (i, -1) y))
    (fun i n => h2 ⟨i, n⟩ 1) (fun i n y =>
      (congrArg (fun n => ψ' ⟨i, n⟩ ((t i).copy 1 y)) (if_neg hs)).symm.trans (h2 ⟨i, n⟩ (-1) y))
    hX hZ
  have hZc : Z.IsConnected := (hH.isConnected_iff hHs).2 hXc
  have hi := MixedPiece.hasUnionIndex (N := fun b : Σ i, Fin (m i + 1) => N b.1)
    (μ := wordJoint η m) (A := fun b y => A (π b.1 y)) (c := fun b y => c (π b.1 y)) hL hR' hpe'
    (fun b => (hq b.1).hasEnds.mixed) hF (fun b => hδ b.1) (fun b => G b.1) s s
  have hpr' : ∀ x, (wordPiece p a m x).IsRegular s (fun e => (wordJoint η m ⟨x, e⟩).2)
      (fun e => T (wordJoint η m ⟨x, e⟩).1.1) (fun e => V (wordJoint η m ⟨x, e⟩).1.1)
      (∑ e, G (wordJoint η m ⟨x, e⟩).1.1 (wordJoint η m ⟨x, e⟩).2 -
        (wordPiece p a m x).half.degree δ)
    | .inl r => hpr r
    | .inr x => har x.1
  have hql (i : ι) : (t i).places = [] := List.forall₂_nil_left_iff.1 (hwl' i)
  have hpl' (i : ι) : ∃ l, (a i).places = [l] ∧ l.region = w i '' {z | z.1 ∈ Ioo (-1) 1} ∧
      ∀ z, l.toFun (w i z) = h i z := by
    obtain ⟨l, l', hl, hl', hll'⟩ := List.forall₂_cons_left_iff.1 (hwl i)
    exact ⟨l, hll'.trans (congrArg _ (List.forall₂_nil_left_iff.1 hl')), hl⟩
  choose l hl hlr hlw using hpl'
  have hlm (x : Σ i, Fin (m i)) : l x.1 ∈ (wordPiece p a m (.inr x)).places :=
    (hl x.1).symm.subst (motive := (l x.1 ∈ ·)) List.mem_cons_self
  have hN : ∀ x, ∀ l ∈ (wordPiece p a m x).places,
      l.region ⊆ {z | (wordPiece p a m x).half.neckTime z < 1 / 2}
    | .inl r => fun l' hl' => (List.not_mem_nil ((hpl r).subst (motive := (l' ∈ ·)) hl')).elim
    | .inr x => fun l' hl' => by
      obtain rfl : l' = l x.1 := List.mem_singleton.1 ((hl x.1).subst (motive := (l' ∈ ·)) hl')
      rw [hlr]
      rintro _ ⟨z, hz, rfl⟩
      have h3 := abs_lt.2 hz
      refine ((hw x.1).neckTime_coord _ _).trans_lt ?_
      rw [lineEndTime_lt_iff (by norm_num)]
      linarith
  obtain ⟨σ, d, h3, h4, hd, h5⟩ := MixedPiece.exists_forall_number_eq (μ := wordJoint η m)
    (N := fun b : Σ i, Fin (m i + 1) => N b.1) (T := fun b => T b.1) (V := fun b => V b.1) hL hR'
    (fun b => (hq b.1).hasEnds.bijective) hψ (fun _ _ => rfl) hpr' (fun b => hqr b.1) hF
    hFt hZ hZc hi (fun x l hl z hz => lt_trans (b := (1 / 2 : ℝ)) (hN x l hl hz) (by norm_num))
    (fun b l hl => by simp [hql] at hl) hU
  refine ⟨fun y z => σ (wordSolutions p a m (y, z)) fun b => τ b.1 (tubePoint y z b), d, ?_,
    fun y z hyz => ?_, ?_⟩
  · have h6 (i : ι) : Nat.card (signFunctions (t i).slices) =
        Nat.card (signFunctions (N i)) ^ 2 := by
      have h7 := fun s => ((hq i).hasEnds.isFrameEmbedding s)
      rw [card_signFunctions_sigma (M := fun _ : ℤˣ => N i) (j := (t i).copy) (fun s =>
        .of_continuous_injective_isOpenMap (h7 s).isLocalDiffeomorph.contMDiff.continuous
          (h7 s).injective (h7 s).isLocalDiffeomorph.isOpenMap)
        ((hq i).hasEnds.bijective.comp (Equiv.sigmaEquivProd _ _).bijective)
        fun s g y => (h7 s).map_smul g y]
      simp
    have h8 := fun a => (hw a).card_signFunctions
    have h9 := fun r => (hw' r).card_signFunctions
    simp only [hR'.card_signFunctions_slice, Fintype.prod_sum_type] at hd
    change d * ((∏ r, Nat.card (signFunctions (p r).half.toPiece)) *
      ∏ x : Σ i, Fin (m i), Nat.card (signFunctions (a x.1).half.toPiece)) *
        (∏ b : Σ i, Fin (m i + 1), Nat.card (signFunctions (t b.1).half.toPiece)) =
      2 * ∏ b : Σ i, Fin (m i + 1), Nat.card (signFunctions (t b.1).slices) at hd
    have h10 (n : ι → ℕ) : ∏ b : Σ i, Fin (n i), Nat.card (signFunctions (N b.1)) =
        ∏ i, Nat.card (signFunctions (N i)) ^ n i := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun i _ => Fin.prod_const _ (Nat.card (signFunctions (N i)))
    simp only [h6, h8, h9, h10, Finset.prod_pow, pow_succ, Finset.prod_mul_distrib] at hd
    have h11 : 0 < ∏ i, Nat.card (signFunctions (N i)) ^ m i :=
      Finset.prod_pos fun i _ => pow_pos (card_signFunctions_pos (N i)) _
    have h12 : 0 < ∏ i, Nat.card (signFunctions (N i)) :=
      Finset.prod_pos fun i _ => card_signFunctions_pos (N i)
    refine Nat.eq_of_mul_eq_mul_right (mul_pos (mul_pos h11 h11) h12)
      (Eq.trans ?_ (hd.trans ?_)) <;> ring
  · obtain ⟨h6, L', R'', j', g, j'', g', hL', hR'', h7⟩ := h3 (wordSolutions p a m (y, z))
      (fun b => τ b.1 (tubePoint y z b)) fun x e =>
        ((forall_point_iff y z).2 ⟨hyz, rfl⟩ x e).trans (congrFun (hτ _ _) _).symm
    refine ⟨h6, ?_⟩
    rw [← left_eq y z s, ← right_eq y z s, MarkedHalf.hasNetSign_map_iff injective_tubePlace]
    refine ⟨S, _, _, _, ‹_›, _, ‹_›, ‹_›, F', D, v, L', R'', fun l y => ψ' l.1 ((t _).copy l.2 y),
      ⟨_, _, _, ψ, j', g, rfl, ?_, ?_⟩, ⟨_, _, _, ψ', j'', g', rfl, ?_, fun _ _ _ => rfl⟩, h7⟩
    exacts [hL', hψ, hR'']
  · obtain ⟨ζ, hζ⟩ := hZ.exists_isLongNeck
    have hI (x : R ⊕ Σ i, Fin (m i)) : Piece.IsPartOn (X := (wordPiece p a m x).half.toPiece)
        (Y := Z.toPiece) (fun z => i (jL x z))
        {z | (wordPiece p a m x).half.neckTime z < 1 / 2} :=
      (IsLongNeck.isPartOn (L := L.toPiece) (X := Z.toPiece) hζ (le_refl 0)).comp
        ((Piece.isPartOn_univ.2 (hL.isEmbedding x).isPart).mono
          (isOpen_lt (wordPiece p a m x).half.isNeckTimeFunction.contMDiff.continuous
            continuous_const) (fun g z hz =>
              ((wordPiece p a m x).half.isNeckTimeFunction.smul g z).trans_lt hz)
          fun _ _ => trivial)
        fun z (hz : (wordPiece p a m x).half.neckTime z < 1 / 2) =>
          show L.neckTime (jL x z) < 2 * 1 - 0 by
            rw [hL.neckTime_eq]
            linarith
    have h6 (x : Σ i, Fin (m i)) : ∃ P : Place Z.toPiece,
        Place.IsImage (fun z => i (jL (.inr x) z)) (l x.1) P ∧
          (P.map hH).IsLetter (fun z => k₁ (j₁ (z.1, π x.1 z.2))) (h x.1) := by
      refine exists_isLetter (hI (.inr x)) hH (κ := 2 / (2 * m x.1 * (1 + 2) + 1))
        (C := chainTime (m x.1) (1 + 2) (2 * x.2 + 1)) (by positivity) ?_
        (hN (.inr x) (l x.1) (hlm x)) (hlr x.1) (hlw x.1) fun t y ht =>
          (congrArg (fun z => H (i z)) (hl₀ x (w x.1 (t, y)))).symm.trans (hHw x t y (by linarith))
      have h7 := (abs_le.1 (abs_chainTime_odd_add_le x.2 (le_refl 1) (t := 1) (by norm_num))).2
      have h8 := (abs_le.1 (abs_chainTime_odd_add_le x.2 (le_refl 1) (t := -1) (by norm_num))).1
      have h9 : |chainTime (m x.1) (1 + 2) (2 * x.2 + 1)| ≤ 2 * m x.1 * (1 + 2) - 1 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    choose P hP hPl using h6
    have hW (x x' : Σ i, Fin (m i)) (hx : x ≠ x') : Disjoint (P x).zeros (P x').zeros := by
      have h7 {x : Σ i, Fin (m i)} {z : (a x.1).half.toPiece} (hz : z ∈ (l x.1).zeros) :
          jL (.inr x) z ∈ i.source := hζ.left.source_eq.superset (by
        refine (hL.neckTime_eq (.inr x) z).trans_lt (lt_trans (b := (1 / 2 : ℝ)) ?_ (by norm_num))
        exact hN (.inr x) (l x.1) (hlm x) hz.1)
      rw [(hP x).zeros_eq, (hP x').zeros_eq]
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
      exact hx (Sum.inr_injective (congrArg Sigma.fst (hL.bijective.1 (a₁ := ⟨.inr x, z⟩)
        (a₂ := ⟨.inr x', z'⟩) (i.injOn (h7 hz) (h7 hz') hzz.symm))))
    have h7 : IsSeparated (Finset.univ.toList.map P) := List.pairwise_map.2
      ((Finset.nodup_toList _).imp fun h => hW _ _ h)
    have h8 : List.Forall₂ (Place.IsImage H) (Finset.univ.toList.map P)
        ((Finset.univ.toList.map P).map (Place.map hH)) :=
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => Place.isImage_map hH p)
    refine ⟨_, ⟨(IsSeparated.of_isImage hH h8).1 h7, fun x => (P x).map hH, ?_, hPl⟩, ?_⟩
    · rw [List.map_map, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hHn hZc _ _ h7 h8, h5 Z i k 1 hZ (fun | .inl _ => [] | .inr x => [P x]) (fun _ => []) _
      ?_ ?_ ?_ h7]
    · have h9 (y : ∀ r, (p r).solutions) (z : ∀ x : Σ i, Fin (m i), (a x.1).solutions)
          (v' : ∀ b : Σ i, Fin (m i + 1), (t b.1).solutions)
          (hv : σ (wordSolutions p a m (y, z)) v' ≠ 0) :
          IsWordNet η p a y (fun i => List.ofFn fun k => z ⟨i, k⟩) ∧
            v' = fun b => τ b.1 (tubePoint y z b) := by
        have h10 (x : R ⊕ Σ i, Fin (m i)) (e : WordEnd E _ x) :
            (wordPiece p a m x).point (wordSolutions p a m (y, z) x) e =
              (t _).point (v' (wordJoint η m ⟨x, e⟩).1) (wordJoint η m ⟨x, e⟩).2 :=
          by_contra fun h => hv (h4 _ _ ⟨x, e, h⟩)
        have h11 (b : Σ i, Fin (m i + 1)) (e : ℤˣ) :
            (t b.1).point (v' b) e = (τ b.1).symm (v' b) := by
          obtain ⟨k, hk⟩ := (τ b.1).surjective (v' b)
          rw [← hk, hτ, Equiv.symm_apply_apply]
        obtain ⟨h12, h13⟩ := (forall_point_iff y z (k := fun b => (τ b.1).symm (v' b))).1
          fun x e => (h10 x e).trans (h11 _ _)
        exact ⟨h12, funext fun b => ((τ b.1).symm_apply_eq).1 (congrFun h13 b)⟩
      refine congrArg _ ?_
      rw [Finset.sum_filter, Finset.sum_filter, ← (wordSolutions p a m).sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h10 (z : ∀ x : Σ i, Fin (m i), (a x.1).solutions) : (∀ x, HasTrivialEnds
          (wordPiece p a m x).half.toPiece.frame pairTwist (wordPiece p a m x).half.time
            ((wordPiece p a m x).value (wordSolutions p a m (y, z) x)).1) ↔
          ∀ r, HasTrivialEnds (p r).half.toPiece.frame pairTwist (p r).half.time
            ((p r).value (y r)).1 := ⟨fun h r => h (.inl r), fun h => Sum.rec h fun x =>
        TwistedHalf.hasTrivialEnds_of_card_eq_zero (hw x.1).card_eq _⟩
      simp only [h10]
      split_ifs with hy
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.filter_true_of_mem fun v' _ (b : Σ i, Fin (m i + 1)) =>
          TwistedHalf.hasTrivialEnds_of_card_eq_zero (hw' b.1).card_eq _]
        split_ifs with hyz
        · exact Finset.sum_eq_single _ (fun v' _ hv =>
            by_contra fun h0 => hv (h9 y z v' h0).2) (by simp)
        · exact Finset.sum_eq_zero fun v' _ => by_contra fun h0 => hyz (h9 y z v' h0).1
      · exact Finset.sum_const_zero
    · rintro (r | x)
      · exact (hpl r).symm.subst (motive := (List.Forall₂ _ · [])) .nil
      · exact (hl x.1).symm.subst (motive := (List.Forall₂ _ · [P x])) (.cons (hP x) .nil)
    · exact fun b => (hql b.1).symm.subst (motive := (List.Forall₂ _ · [])) .nil
    · rw [← Multiset.map_coe, Finset.coe_toList, univ_map_eq_sum, Fintype.sum_sum_type]
      simp

/-- **The number of solutions as a sum over words**: the ends of the halves `p r` are joined by
plain tubes `i` with `m i` surfaces each, and `S` is the sign of the glued solutions. -/
theorem exists_number_eq_wordSum :
    ∃ (S : (∀ r, (p r).solutions) → (∀ i, List (a i).solutions) → ℤ) (d : ℕ), d ≠ 0 ∧
      HasWordSigns η p a t τ s U S ∧ ∀ m : ι → ℕ, ∃ l : List (Place X.toPiece),
        HasLetters (fun i z => k₁ (j₁ (z.1, π i z.2))) h m l ∧
          number X l = d * wordSum η p a S m := by
  choose S d hd hS l hl hn using
    exists_number_eq_sum hO hR hπ hπb hφ hX hXc hpl hpe ha hq hδ G hpr har hqr hτ hU
  have h1 (m : ι → ℕ) : d m * ∏ r, Nat.card (signFunctions (p r).half.toPiece) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
      (card_signFunctions_pos (N i)).ne')
  have h2 (m : ι → ℕ) : d m = d 0 :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (right_ne_zero_of_mul (h1 0)))
      ((hd m).trans (hd 0).symm)
  let S' (y : ∀ r, (p r).solutions) (q : ∀ i, Σ n, Fin n → (a i).solutions) : ℤ :=
    S (fun i => (q i).1) y fun x => (q x.1).2 x.2
  refine ⟨fun y w => S' y fun i => List.equivSigmaTuple (w i), d 0, left_ne_zero_of_mul (h1 0),
    fun y w hw => ?_, fun m => ⟨l m, hl m, ?_⟩⟩
  · have h3 := hS (fun i => (w i).length) y fun x => (w x.1).get x.2
    simp only [List.ofFn_get] at h3
    exact h3 hw
  · have h3 (y : ∀ r, (p r).solutions) (z : ∀ x : Σ i, Fin (m i), (a x.1).solutions) :
        S' y (fun i => List.equivSigmaTuple (List.ofFn fun k => z ⟨i, k⟩)) = S m y z := by
      have h4 (i : ι) := List.equivSigmaTuple.apply_symm_apply
        (⟨m i, fun k => z ⟨i, k⟩⟩ : Σ n, Fin n → (a i).solutions)
      exact congrArg (S' y) (funext h4)
    rw [hn, h2, wordSum]
    simp only [h3]
    convert rfl

end Number

end FurtherProofs.PropertyP
