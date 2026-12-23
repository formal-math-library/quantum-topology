/-
The numbers of twisted spaces with a replaced half, over the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.ProportionalHalves

/-!
# Replaced halves of genus two

A half of genus two in a twisted space is replaced by two other halves.  If all numbers of one of
the new spaces are zero, then those of the other one are proportional to those of the old space.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsReplacement`: a space with another half.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_forall_number_eq_mul_of_isReplacement`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (OrientedFrame)

section Place

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Z : Piece G q} {e : Z → X}

/-- **Lists of places are lifted** to a part, and all their images are images of the lift, up to the
regions. -/
private theorem exists_forall_forall₂_map (he : Piece.IsPart e) {l : List (Place X)}
    (hl : ∀ p ∈ l, p.zeros ⊆ range e) :
    ∃ l₀ : List (Place Z), (∀ P : X → Prop, (∀ p ∈ l, ∀ x ∈ p.zeros, P x) →
      ∀ p ∈ l₀, ∀ z ∈ p.zeros, P (e z)) ∧ ∀ {Y : Piece G q} {b : Z → Y} (hb : Piece.IsPart b)
        {f : X → Y} (l' : List (Place Y)), (∀ z, f (e z) = b z) →
        List.Forall₂ (Place.IsImage f) l l' →
        List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l' (l₀.map (Place.map hb)) := by
  induction l with
  | nil =>
    refine ⟨[], by simp, fun hb f l' _ h => ?_⟩
    obtain rfl := List.forall₂_nil_left_iff.1 h
    exact .nil
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨l₀, h1, h2⟩ := ih hl
    refine ⟨p.comap he hp :: l₀, fun P hP => ?_, fun {Y b} hb f l' h h' => ?_⟩
    · obtain ⟨hP1, hP2⟩ := List.forall_mem_cons.1 hP
      exact List.forall_mem_cons.2 ⟨fun x hx => hP1 _ hx, h1 P hP2⟩
    obtain ⟨p', m, hp', hm, rfl⟩ := List.forall₂_cons_left_iff.1 h'
    have h3 : p'.zeros = ((p.comap he hp).map hb).zeros := by
      rw [(Place.isImage_map hb _).zeros_eq, hp'.zeros_eq, ← image_preimage_eq_of_subset hp,
        image_image]
      exact image_congr fun z _ => h z
    refine .cons ⟨h3, Place.isMove_of_eqOn ((p.comap he hp).map hb).isOpen_region
      (fun g x => ((p.comap he hp).map hb).smul_mem g) (subset_inter ?_ subset_rfl)
      (union_subset (h3 ▸ fun x hx => hx.1) fun x hx => hx.1) ?_⟩ (h2 hb m h hm)
    · rintro _ ⟨z, hz, rfl⟩
      exact hp'.region_eq.superset ⟨e z, hz, h z⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ((congrArg p'.toFun (h z)).symm.trans (hp'.apply_eq _ hz)).trans
        (hb.injective.extend_apply (fun z => p.toFun (e z)) 0 z).symm

/-- Lists with the same surfaces are separated or not. -/
private theorem isSeparated_congr {l l' : List (Place X)}
    (h : List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l') :
    IsSeparated l ↔ IsSeparated l' := by
  have h1 : l.map Place.zeros = l'.map Place.zeros := by
    rw [← List.forall₂_eq_eq_eq]
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun _ _ h => h.1))
  have h2 : ∀ l : List (Place X), IsSeparated l ↔ (l.map Place.zeros).Pairwise Disjoint :=
    fun l => List.pairwise_map.symm
  rw [h2, h2, h1]

end Place

section Replacement

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The half `L` is a part of `X`.  The twisted space `Y` is the union of `L` and the half `R`, up
to the frame and the complex structure, and `ι` is the identity of `L` off the set `W`. -/
def TwistedHalf.IsReplacement (L : TwistedHalf f A c) (R : TwistedHalf f' A' c) {X Y : TwistedSpace}
    (l : L.toPiece → X.toPiece) (W : Set X.toPiece) (ι : X.toPiece → Y.toPiece) : Prop :=
  ∃ (X' : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X')
    (k : OpenPartialHomeomorph R.toPiece X') (T : ℝ) (g : X'.toPiece → Y.toPiece),
    L.IsUnion R X' i k T ∧ Piece.IsPart g ∧ Function.Surjective g ∧
      (∀ x, l x ∉ W → ι (l x) = g (i x)) ∧ ∃ K, IsCompact K ∧ ∀ x ∉ K,
        ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
          mfderiv (𝓡 4) (𝓡 4) g x (X'.toPiece.frame i x) = ∑ j, A i j • Y.toPiece.frame j (g x)

/-- The numbers of a space with another half are those of the union, up to one sign. -/
private theorem exists_forall_number_eq {L : TwistedHalf f A c} {R : TwistedHalf f' A' c}
    {X Y : TwistedSpace} {l : L.toPiece → X.toPiece} {W : Set X.toPiece} {ι : X.toPiece → Y.toPiece}
    {n : Counting} (hn : IsInvariant n) (h : L.IsReplacement R l W ι) (hY : Y.IsConnected)
    {U : Opens L.toPiece} (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U)
    (hUW : ∀ x ∈ U, l x ∉ W ∧ L.neckTime x < 1 / 2) :
    ∃ X' i k T, L.IsUnion R X' i k T ∧ X'.IsConnected ∧
      ∃ (hi : Piece.IsPart (X := L.toPiece.restrict U hU) (Y := X'.toPiece) fun x : U => i x)
        (ε : ℤˣ), ∀ (l₀ : List (Place (L.toPiece.restrict U hU))) (l' : List (Place Y.toPiece)),
        IsSeparated l₀ → (∀ {b : L.toPiece.restrict U hU → Y.toPiece} (hb : Piece.IsPart b),
          (∀ x : U, ι (l x) = b x) → List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l'
            (l₀.map (Place.map hb))) → n Y l' = ε * n X' (l₀.map (Place.map hi)) := by
  obtain ⟨X', i, k, T, g, h1, hg, hgs, hι, hK⟩ := h
  have hX' := (hg.isConnected_iff hgs).2 hY
  obtain ⟨σ, hσ⟩ := h1.exists_isLongNeck
  have hT := h1.one_le
  have hi : Piece.IsPart (X := L.toPiece.restrict U hU) (Y := X'.toPiece) fun x : U => i x :=
    Piece.isPartOn_iff_isPart_restrict.1 ((IsLongNeck.isPartOn (L := L.toPiece) (X := X'.toPiece) hσ
      le_rfl).mono U.2 hU fun x hx => (hUW x hx).2.trans (by linarith))
  obtain ⟨ε, hε⟩ := hn.part hX' hg hgs hK
  refine ⟨X', i, k, T, h1, hX', hi, ε, fun l₀ l' hl₀ H => ?_⟩
  have H := H (hg.comp hi) fun x => hι x (hUW x x.2).1
  obtain ⟨h2, h3⟩ := hn.append_congr (m := []) hY H ((isSeparated_congr H).2 <|
    (IsSeparated.of_isImage (hg.comp hi) (List.forall₂_map_right_iff.2 (List.forall₂_same.2
      fun p _ => Place.isImage_map (hg.comp hi) p))).1 hl₀)
  have h4 : List.Forall₂ (Place.IsImage g) (l₀.map (Place.map hi))
      (l₀.map (Place.map (hg.comp hi))) := List.forall₂_map_left_iff.2 <|
    List.forall₂_map_right_iff.2 <| List.forall₂_same.2 fun p _ =>
      (Place.isImage_map (hg.comp hi) p).of_comp hi
  exact h3.trans (hε _ _ ((IsSeparated.of_isImage hg h4).2 h2) h4)

end Replacement

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **Replaced halves of genus two**: if all numbers of the space with the half `R''` are zero, then
those of the space with `R'` are proportional to those of the old space. -/
theorem IsFramedNeck.exists_forall_number_eq_mul_of_isReplacement
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) {L M M' : TwistedHalf f.toFun A c}
    {R R' R'' : TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c} (hM : 0 < M.card)
    (h₁ : ∃ n ≠ 0, M.HasNumber R' n) (h₂ : ∃ n ≠ 0, M.HasNumber R'' n)
    (h₃ : ∃ n ≠ 0, M'.HasNumber R n) (h₄ : ∃ n ≠ 0, M'.HasNumber R' n) (h₅ : M'.HasNumber R'' 0)
    {X Y Y' : TwistedSpace} (hX : X.IsConnected) (hY : Y.IsConnected) (hY' : Y'.IsConnected)
    {l : L.toPiece → X.toPiece}
    {φ : R.toPiece → X.toPiece} (hφ : Piece.IsPart φ) (hL : L.IsComplement l φ)
    {ι : X.toPiece → Y.toPiece} {ι' : X.toPiece → Y'.toPiece}
    (hι : L.IsReplacement R' l (range φ) ι) (hι' : L.IsReplacement R'' l (range φ) ι')
    {K : Set X.toPiece} (hK : closure (range φ) ⊆ K)
    (h0 : ∀ l : List (Place Y'.toPiece), IsSeparated l → (∀ p ∈ l, p.zeros ⊆ ι' '' Kᶜ) →
      number Y' l = 0) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ l l', IsSeparated l → (∀ p ∈ l, Disjoint p.zeros K) →
      List.Forall₂ (Place.IsImage ι) l l' → (number Y l' : ℚ) = c * number X l := by
  have : Nonempty N := ⟨up 0⟩
  -- the part of `L` away from the half which is replaced
  let U : Opens L.toPiece := ⟨l ⁻¹' (closure (range φ))ᶜ,
    isClosed_closure.isOpen_compl.preimage hL.isPart.contMDiff.continuous⟩
  have hU (g : Fin 2 → ℤˣ) : ∀ x ∈ U, g • x ∈ U := fun x hx h => hx (by
    rw [hL.isPart.map_smul] at h
    have h2 := map_mem_closure (t := range φ) (X.toPiece.isTwist.contMDiff_smul g⁻¹).continuous h
      (by
        rintro _ ⟨y, rfl⟩
        exact ⟨g⁻¹ • y, hφ.map_smul _ _⟩)
    rwa [inv_smul_smul] at h2)
  have hUφ (x) (hx : x ∈ U) : l x ∉ range φ ∧ L.neckTime x < 1 / 2 := by
    have h : l x ∉ range φ := fun h => hx (subset_closure h)
    exact ⟨h, by rw [hL.neckTime_eq x h]; norm_num⟩
  have hv := (Piece.isEmbedding_val U hU).isPart
  have he := hL.isPart.comp hv
  -- the unions
  obtain ⟨X₀, i₀, k₀, T₀, hX₀, hX₀c, hi₀, ε₀, hε₀⟩ := exists_forall_number_eq isInvariant_number
    (ι := id) (W := range φ) (R := R) (l := l) (by
      obtain ⟨X', F, i, k, h, ⟨hF, hFs, -, C, hC, hCF⟩, hi, -⟩ := hL.exists_isUnion 1 le_rfl
      exact ⟨X', i, k, 1, F, h, hF, hFs, fun x hx => (hi x hx).symm, C, hC, fun x hx =>
        ⟨1, one_mem _, fun i => (hCF x hx i).trans (by simp [Matrix.one_apply]; rfl)⟩⟩) hX hU hUφ
  obtain ⟨X₁, i₁, k₁, T₁, hX₁, hX₁c, hi₁, ε₁, hε₁⟩ :=
    exists_forall_number_eq isInvariant_number hι hY hU hUφ
  obtain ⟨X₂, i₂, k₂, T₂, g₂, hX₂, hg₂, hgs₂, hι₂, hK₂⟩ := hι'
  have hX₂c := (hg₂.isConnected_iff hgs₂).2 hY'
  obtain ⟨ε₂, hε₂⟩ := isInvariant_number.part hX₂c hg₂ hgs₂ hK₂
  obtain ⟨r, hr, H⟩ := hN.exists_forall_number_eq_mul hM h₁ h₂ h₃ h₄ h₅ hX₀ hX₁ hX₂ hX₀c hX₁c hX₂c
    (P := {p | p.region ⊆ U ∧ ∀ x ∈ p.zeros, l x ∉ K}) (fun p hp x hx => (hUφ x (hp.1 hx)).2)
    fun a b ha haP hab => by
      have h1 : List.Forall₂ (Place.IsImage g₂) b (b.map (Place.map hg₂)) :=
        List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => Place.isImage_map hg₂ p)
      have h2 := (hX₂.isSeparated_append_iff (m := []) (fun p hp x hx =>
        lt_trans (α := ℝ) (hUφ x ((haP p hp).1 hx.1)).2 (by norm_num)) (by simp) hab .nil).2
          ⟨ha, List.Pairwise.nil⟩
      rw [List.append_nil] at h2
      have h3 := hε₂ _ _ h2 h1
      rw [h0 _ ((IsSeparated.of_isImage hg₂ h1).1 h2) <|
        (Place.forall_zeros_iff h1 (P := (· ∈ ι' '' Kᶜ))).2 <|
          (Place.forall_zeros_iff hab (P := fun y => g₂ y ∈ ι' '' Kᶜ)).2 fun p hp x hx =>
            ⟨l x, (haP p hp).2 x hx, hι₂ x (hUφ x ((haP p hp).1 hx.1)).1⟩, zero_eq_mul] at h3
      exact h3.resolve_left (Units.ne_zero _)
  refine ⟨ε₁ * ε₀ * r, mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _))
    (Int.cast_ne_zero.2 (Units.ne_zero _))) hr, fun a a' ha haK haa => ?_⟩
  obtain ⟨a₀, h1, h2⟩ := exists_forall_forall₂_map he (l := a) fun p hp x hx => by
    have h1 : x ∉ closure (range φ) := fun h => disjoint_left.1 (haK p hp) hx (hK h)
    obtain ⟨y, rfl⟩ := hL.compl_subset fun h => h1 (subset_closure h)
    exact ⟨⟨y, h1⟩, rfl⟩
  have him {Y : Piece (Fin 2 → ℤˣ) pairTwist} {b : L.toPiece.restrict U hU → Y}
      (hb : Piece.IsPart b) : List.Forall₂ (Place.IsImage b) a₀ (a₀.map (Place.map hb)) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => Place.isImage_map hb p)
  have hid : List.Forall₂ (Place.IsImage id) a a :=
    List.forall₂_same.2 fun p _ => ⟨(image_id _).symm, fun _ _ => rfl⟩
  have h3 : IsSeparated a₀ := (IsSeparated.of_isImage he (him he)).2
    ((isSeparated_congr (h2 he a (fun _ => rfl) hid)).1 ha)
  have h4 : ∀ p ∈ a₀.map (Place.map hv), p.region ⊆ U ∧ ∀ x ∈ p.zeros, l x ∉ K := by
    intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.1 hp
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · rw [(Place.isImage_map hv p₀).zeros_eq]
      rintro _ ⟨x, hx, rfl⟩
      exact h1 (· ∉ K) (fun p hp x hx => disjoint_left.1 (haK p hp) hx) p₀ hp₀ x hx
  have h5 : (ε₀ : ℚ) * ε₀ = 1 := by
    rcases Int.units_eq_one_or ε₀ with h | h <;> simp [h]
  rw [hε₀ a₀ a h3 fun hb h => h2 hb a h hid, hε₁ a₀ a' h3 fun hb h => h2 hb a' h haa]
  push_cast
  rw [H (a₀.map (Place.map hv)) (a₀.map (Place.map hi₀)) (a₀.map (Place.map hi₁))
    ((IsSeparated.of_isImage hv (him hv)).1 h3) h4
    (List.forall₂_map_left_iff.2 <| (him hi₀).imp fun p p' h => h.of_comp hv)
    (List.forall₂_map_left_iff.2 <| (him hi₁).imp fun p p' h => h.of_comp hv)]
  linear_combination -(ε₁ * r * number X₀ (a₀.map (Place.map hi₀)) : ℚ) * h5

end FurtherProofs.PropertyP
