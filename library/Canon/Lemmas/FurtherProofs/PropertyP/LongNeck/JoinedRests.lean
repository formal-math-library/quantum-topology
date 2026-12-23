/-
Two twisted spaces with a common part, without their necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Outlets
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.JoinedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckCut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRest

/-!
# Joined necks are taken out

A part of a twisted space is bounded by the middles of necks, and another space is made from it by
joining its ends in another way.  The necks of both spaces are taken out.  The rest of the second
space is a half, and the rest of the first one is the disjoint union of the same half and another
one.

## Main results

* `FurtherProofs.PropertyP.Piece.IsJoin.exists_isRest`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {M : Set X} {τ : X → ℝ}

/-- One comes from every point of a side to late times, if all sides go out that far. -/
theorem IsSide.exists_joinedIn (h : ∀ D, IsSide M D → D.Nonempty → ∀ t, ∃ x ∈ D, t < τ x)
    (hτ : ∀ (g : G) x, τ (g • x) = τ x) {V : Set X} (hV : IsSide M V) {x : X} (hx : x ∈ V) (t : ℝ) :
    ∃ y, t < τ y ∧ JoinedIn V x y := by
  let U : Opens X := ⟨V, hV.isOpen⟩
  have hU : IsSide M (U : Set X) := hV
  have h1 : HasEnds (V := X.restrict U hU.smul_mem) fun x : U => τ x.1 := fun D hD hDG hD0 t => by
    obtain ⟨_, ⟨y, hy, rfl⟩, hyt⟩ := h _ (hU.image hD hDG) (hD0.image _) t
    exact ⟨y, hy, hyt⟩
  obtain ⟨y, hy, hxy⟩ := h1.exists_joined (fun g x => hτ g x.1) t (⟨x, hx⟩ : U)
  exact ⟨y.1, hy, (joinedIn_iff_joined hx y.2).2 hxy⟩

end Piece

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y} [IsManifold J ∞ N] [FiniteDimensional ℝ E']
  [J.Boundaryless] [CompactSpace N] [T2Space N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]

/-- **The necks of two spaces with a common part are taken out.**  The necks `e` of `X` are joined
to the necks `c` of `Y`, and the common part `V` is the half `M o`.  It is the rest of `Y`, and the
rest of `X` is the disjoint union `L` of the halves `M a`. -/
theorem Piece.IsJoin.exists_isRest {P : Piece (Fin 2 → ℤˣ) pairTwist} {Φ : ℝ × N → P}
    (hΦ : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Φ) (hΦs : Surjective Φ)
    (hpos : ∀ p, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p) = ∑ j, A i j • P.frame j (Φ p))
    {τ : P → ℝ} (hτ : ∀ p, τ (Φ p) = p.1) {X Y : TwistedSpace} {I K : Type} [Finite I] [Nonempty I]
    [Finite K] {e : K → P → X.toPiece} {π : I × Bool → K} {c : I → P → Y.toPiece}
    {V : Opens X.toPiece} {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V}
    {ι : X.toPiece.restrict V hV → Y.toPiece} (h : IsJoin τ e π c ι) (hX : X.IsConnected)
    (hY : Y.IsConnected) (hD : ∀ D, IsSide {x | ∀ j y, τ y = 0 → e j y ≠ x} D → D.Nonempty →
      ∀ t, ∃ x ∈ D, t < X.time x)
    (hι : ∃ C, IsCompact C ∧ ∀ x : V, ι x ∉ C → IsRotationAt ι x) (hE : Module.finrank ℝ E' = 3)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    {A : K → N → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ a i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A a y i k)
    (hA' : ∀ a y, A a y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ a (g : Fin 2 → ℤˣ) y, A a (g • y) = A a y) {b : K → N → ℍ[ℝ]}
    (hb : ∀ a, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) (hb' : ∀ a y, b a y * b a y = -1)
    (hbg : ∀ a (g : Fin 2 → ℤˣ) y, b a (g • y) = b a y)
    (hπA : ∀ i, A (π (i, false)) = A (π (i, true))) (hπb : ∀ i, b (π (i, false)) = b (π (i, true)))
    (hΦA : ∀ a ⦃R : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : R → ℝ⦄ ⦃k : OpenPartialHomeomorph (ℝ × N) R⦄,
      IsProductPart (Fin 2 → ℤˣ) f R.frame univ τ (A a) k →
        Piece.IsPart (fun x => e a (Φ (k.symm x))) ∧
        Piece.CarriesField (fun x => e a (Φ (k.symm x))) (fun x => b a (k.symm x).2)
          X.complexField) :
    ∃ (α : Type) (_ : Finite α) (o : α) (T : α → Type) (_ : ∀ a, Finite (T a))
      (_ : ∀ a, Nonempty (T a)) (g : ∀ a, T a → K × ℤˣ) (u : I × Bool ≃ T o)
      (L : TwistedHalf (sheetsFrame Prod.snd f) (turnAtEnd Prod.snd fun k : K × ℤˣ => A k.1)
        fun y => b (Sheets.index y).1 (Sheets.proj y))
      (M : ∀ a, TwistedHalf (sheetsFrame (fun l => (g a l).2) f)
        (turnAtEnd (fun l => (g a l).2) fun l => A (g a l).1)
        fun y => b (g a (Sheets.index y)).1 (Sheets.proj y)) (m : ∀ a, (M a).toPiece → L.toPiece)
      (p : L.toPiece → X.toPiece) (p' : (M o).toPiece → Y.toPiece) (ε ε' : ℤˣ),
      (∀ l, g o (u l) = (π l, tubeEnd.symm l.2)) ∧ L.IsSum M (fun a => Sheets.map (g a) id) m ∧
      L.IsRest (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.index y) (Sheets.proj y))
        (fun y => b (Sheets.index y) (Sheets.proj y)) (fun s => Sheets.map (fun a => (a, s)) id) X
        (fun q => e (Sheets.index q.2) (Φ (q.1, Sheets.proj q.2))) p ε ∧
      (M o).IsRest (sheetsFrame (fun _ => 1) f)
        (fun y => A (π (Sheets.index y, false)) (Sheets.proj y))
        (fun y => b (π (Sheets.index y, false)) (Sheets.proj y))
        (fun s => Sheets.map (fun i => u (i, tubeEnd s)) id) Y
        (fun q => c (Sheets.index q.2) (Φ (q.1, Sheets.proj q.2))) p' ε' ∧
      (∀ x, (M o).neckTime x < 7 / 4 → ∃ hx : p (m o x) ∈ V, p' x = ι ⟨_, hx⟩) ∧
      (∀ a ≠ o, ∀ x, (M a).neckTime x < 7 / 4 → p (m a x) ∉ V) ∧ ∀ a ≠ o, ∀ b ≠ o, a = b := by
  classical
  have : Nonempty K := ⟨π (Classical.arbitrary I, false)⟩
  let S : Set X.toPiece := {x | ∀ j y, τ y = 0 → e j y ≠ x}
  let W : Set X.toPiece := {y | y ∉ V ∧ ∀ j x, τ x = 0 → e j x ≠ y}
  have hτg : ∀ (g : Fin 2 → ℤˣ) x, τ (g • x) = τ x := fun g x => by
    obtain ⟨p, rfl⟩ := hΦs x
    rw [← hΦ.smul g p.1 p.2 trivial, hτ, hτ]
  have hSg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ S, g • x ∈ S := fun g x hx j y hy hyx =>
    hx j (g⁻¹ • y) ((hτg _ y).trans hy) (by rw [(h.isPart_old j).map_smul, hyx, inv_smul_smul])
  have hVS : (V : Set X.toPiece) ⊆ S := fun x hx j y hy hyx => by
    obtain ⟨k, -, hk⟩ := (h.mem_iff j y).1 (hyx ▸ hx)
    exact ne_zero_of_mem_half hk hy
  have hSW : S \ V = W := by
    ext x
    exact and_comm
  have hV' : IsSide S V := ⟨hVS, V.isOpen, hSW ▸ h.isOpen_rest, hV⟩
  have hW' : IsSide S W := hSW ▸ hV'.diff hSg
  let E := {k : K × ℤˣ // ∀ l : I × Bool, (π l, tubeEnd.symm l.2) ≠ k}
  have he : ∀ {j j' x x'}, e j x = e j' x' → j = j' ∧ x = x' := fun {j j' x x'} hx => by
    obtain rfl : j = j' := by
      by_contra h1
      exact disjoint_left.1 (h.disjoint_old h1) ⟨x, rfl⟩ ⟨x', hx.symm⟩
    exact ⟨rfl, (h.isPart_old j).injective hx⟩
  have hk : ∀ (k : K × ℤˣ) x, x ∈ half τ (tubeEnd k.2) →
      (e k.1 x ∈ V ↔ ∃ l, (π l, tubeEnd.symm l.2) = k) := fun k x hx => by
    refine (h.mem_iff _ _).trans (exists_congr fun l => ?_)
    rw [Prod.ext_iff, Equiv.symm_apply_eq]
    exact and_congr_right fun _ => ⟨fun hl => eq_of_mem_half hl hx, fun hl => hl ▸ hx⟩
  have hEW : IsEmpty E → W = ∅ := fun hE0 => by
    have h1 : Wᶜ = (V : Set X.toPiece) ∪ ⋃ j, range (e j) := by
      ext x
      refine ⟨fun hx => or_iff_not_imp_left.2 fun hxV => ?_, ?_⟩
      · by_contra h1
        exact hx ⟨hxV, fun j y _ hy => h1 (mem_iUnion_of_mem j ⟨y, hy⟩)⟩
      · rintro (hx | hx) hxW
        · exact hxW.1 hx
        · obtain ⟨j, y, rfl⟩ := mem_iUnion.1 hx
          obtain ⟨b, hb⟩ := exists_mem_half (τ := τ) (x := y) fun hy => hxW.2 j y hy rfl
          refine hxW.1 ((hk (j, tubeEnd.symm b) y (by simpa using hb)).2 ?_)
          by_contra! h2
          exact hE0.false ⟨_, h2⟩
    refine not_nonempty_iff_eq_empty.1 fun h2 => ?_
    have h3 := hX.2 W ⟨isOpen_compl_iff.1 (h1 ▸ V.isOpen.union (isOpen_iUnion fun j =>
      (h.isPart_old j).isOpenEmbedding.isOpen_range)), hW'.isOpen⟩ hW'.smul_mem h2
    have h4 : e (π (Classical.arbitrary I, false)) (Φ (0, Classical.arbitrary N)) ∈ W :=
      h3 ▸ mem_univ _
    exact h4.2 _ _ (hτ _) rfl
  let α := Option {_u : Unit // Nonempty E}
  let T : α → Type := fun a => a.elim (I × Bool) fun _ => E
  let g : ∀ a, T a → K × ℤˣ := fun a => match a with
    | none => fun l => (π l, tubeEnd.symm l.2)
    | some _ => Subtype.val
  let U : α → Set X.toPiece := fun a => a.elim V fun _ => W
  have hT : ∀ a, Nonempty (T a)
    | none => inferInstanceAs (Nonempty (I × Bool))
    | some a => a.2
  have hU : ∀ a, IsSide S (U a)
    | none => hV'
    | some _ => hW'
  have hUd : ∀ a a' x, x ∈ U a → x ∈ U a' → a = a' := by
    rintro (_ | a) (_ | a') x hx hx'
    exacts [rfl, (hx'.1 hx).elim, (hx.1 hx').elim, congrArg some (Subsingleton.elim _ _)]
  obtain ⟨R, σ, j, L, M, m, X', F, i, k, hR, hM, hX', ⟨hF, hFs, hFK⟩, hFk, hMU, hL⟩ :=
    X.exists_isUnion_cut hE hf ht hA hA' hAg hb hb' hbg (Φ := fun j p => e j (Φ p))
      (fun j => (h.isPart_old j).isCylinderMap_comp hΦ isOpen_univ)
      (fun a a' p p' hp => (he hp).1) hΦA (g := g) (V := U) (by
        rintro (_ | a)
        · rintro ⟨i, b⟩ ⟨i', b'⟩ hl
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hl
          obtain rfl : b = b' := tubeEnd.symm.injective h2
          rw [h.injective b h1]
        · exact Subtype.val_injective) (fun k => by
        by_cases h1 : ∃ l, (π l, tubeEnd.symm l.2) = k
        · obtain ⟨l, hl⟩ := h1
          exact ⟨none, l, hl⟩
        · push Not at h1
          exact ⟨some ⟨(), ⟨k, h1⟩⟩, ⟨k, h1⟩, rfl⟩) (fun a => (hU a).isOpen)
      (fun a => (hU a).smul_mem) hUd (fun x => by
        constructor
        · intro hx
          have h1 : x ∉ W := fun h1 => by
            rcases isEmpty_or_nonempty E with h2 | h2
            · exact (hEW h2).subset h1
            · exact hx (some ⟨(), h2⟩) h1
          by_contra! h2
          refine h1 ⟨hx none, fun j y hy => ?_⟩
          obtain ⟨⟨t, y⟩, rfl⟩ := hΦs y
          obtain rfl : t = 0 := (hτ _).symm.trans hy
          exact h2 j y
        · rintro ⟨j, y, rfl⟩ (_ | a) hx
          exacts [hVS hx j _ (hτ _) rfl, hx.2 j _ (hτ _) rfl])
      (fun a x hx t => (hU a).exists_joinedIn hD X.isEndSystem.smul hx t) (by
        rintro (_ | a) l t ht y
        · exact h.mem l (mem_half_iff.2 ⟨t, ht, hτ _⟩)
        · have h1 : Φ (-((l.1.2 : ℤ) : ℝ) * t, y) ∈ half τ (tubeEnd l.1.2) :=
            mem_half_iff.2 ⟨t, ht, by rw [hτ, Equiv.symm_apply_apply]⟩
          refine ⟨fun h2 => ?_, fun j z hz hzy => ?_⟩
          · obtain ⟨l', hl'⟩ := (hk l.1 _ h1).1 h2
            exact l.2 l' hl'
          · obtain ⟨-, rfl⟩ := he hzy
            exact ne_zero_of_mem_half h1 hz)
  have hFp : ∀ {Z Z' : TwistedSpace} {F : Z'.toPiece → Z.toPiece}, Z.IsConnected → IsPart F →
      Surjective F → (∃ K, IsCompact K ∧ ∀ x ∉ K, IsRotationAt F x) → ∃ ε : ℤˣ, IsPart F ∧
        Surjective F ∧ ∀ l l', IsSeparated l → List.Forall₂ (Place.IsImage F) l l' →
          number Z l' = ε * number Z' l := fun {Z Z' F} hZ hF hFs hFK => by
    obtain ⟨ε, h1⟩ := isInvariant_number.part ((hF.isConnected_iff hFs).2 hZ) hF hFs hFK
    exact ⟨ε, hF, hFs, h1⟩
  obtain ⟨ε, hε⟩ := hFp hX hF hFs hFK
  have hM0 : (M none).IsCutOut (V : Set X.toPiece)
      (fun l p => e (π l) (Φ (-((tubeEnd.symm l.2 : ℤ) : ℝ) * p.1, p.2)))
      fun x => F (i (m none x)) := hMU none
  have hπ : ∀ {β : Type} {B : K → β}, (∀ i, B (π (i, false)) = B (π (i, true))) →
      ∀ l, B (π l) = B (π (l.1, false)) := fun {β B} h l => by
    obtain ⟨i, _ | _⟩ := l
    exacts [rfl, (h i).symm]
  obtain ⟨R', σ', j', Y', F', i', k', hR', hY', ⟨hF', hFs', hFK'⟩, hFk', hFi'⟩ :=
    h.exists_isUnion hΦ hΦs hpos hτ hι hE hf ht (fun i => hA (π (i, false))) (fun i => hA' _)
      (fun i => hAg _) (fun i => hb (π (i, false))) (fun i => hb' _) (fun i => hbg _)
      (B := fun l => A (π l)) (hπ hπA) (b' := fun l => b (π l)) (hπ hπb) (M := M none) hM0
  obtain ⟨ε', hε'⟩ := hFp hY hF' hFs' hFK'
  have hT' : ∀ a, Finite (T a)
    | none => inferInstanceAs (Finite (I × Bool))
    | some _ => inferInstanceAs (Finite E)
  refine ⟨α, inferInstance, none, T, hT', hT, g, Equiv.refl _, L, M, m, fun x => F (i x),
    fun x => F' (i' x), ε, ε', fun l => rfl, hM,
    ⟨R, σ, j, X', i, k, F, hR, hX', hε, ?_, fun x _ => rfl, fun t y ht => hFk t y (by linarith)⟩,
    ⟨R', σ', j', Y', i', k', F', hR', hY', hε', ?_, fun x _ => rfl,
      fun t y ht => hFk' t y (by linarith)⟩,
    fun x hx => ⟨hM0.mem x hx, hFi' x hx⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hL x fun h1 => by
      obtain ⟨j, ⟨t, y⟩, hy⟩ := mem_iUnion.1 h1
      exact hx ⟨(t, Sheets.mk j y), hy⟩
    exact ⟨z, hz.trans_lt (by norm_num), hzx⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := (h.mem_range_iff y).2 fun i z _ hzy => by
      obtain ⟨⟨t, w⟩, rfl⟩ := hΦs z
      exact hy ⟨(t, Sheets.mk i w), hzy⟩
    obtain ⟨z, hz, hzx⟩ := hL x.1 fun h1 => by
      obtain ⟨j, ⟨t, w⟩, hw : e j (Φ (t, w)) = x.1⟩ := mem_iUnion.1 h1
      obtain ⟨l, rfl, hl⟩ := (h.mem_iff j (Φ (t, w))).1 (hw ▸ x.2)
      exact hy ⟨(t, Sheets.mk l.1 w), ((h.apply_eq_iff x l.1 (Φ (t, w))).2 ⟨l.2, hl, hw⟩).symm⟩
    obtain ⟨⟨a, z⟩, rfl⟩ := hM.bijective.2 z
    have hz' : (M a).neckTime z < 7 / 4 :=
      ((hM.neckTime_eq a z).symm.trans hz).trans_lt (by norm_num)
    obtain rfl : a = none := hUd _ _ _ ((hMU a).mem z hz') (hzx ▸ x.2)
    refine ⟨z, ((hM.neckTime_eq _ z).symm.trans hz).trans_lt (by norm_num), (hFi' z hz').trans ?_⟩
    exact congrArg ι (Subtype.ext hzx)
  · exact fun a ha x hx hxV => ha (hUd _ _ _ ((hMU a).mem x hx) hxV)
  · rintro (_ | a) ha (_ | b) hb
    exacts [(ha rfl).elim, (ha rfl).elim, (hb rfl).elim, congrArg some (Subsingleton.elim _ _)]

end FurtherProofs.PropertyP
