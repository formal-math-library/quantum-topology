/-
A twisted space which consists of several other ones, without its necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.JoinedRests

/-!
# Rests which consist of other rests

A twisted space is cut at several necks into parts, and each part is another twisted space without
necks.  Then the rest of the first space without its necks is the disjoint union of the rests of the
other spaces.

## Main result

* `FurtherProofs.PropertyP.Piece.exists_isRest_of_forall_isJoin`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y} [IsManifold J ∞ N] [FiniteDimensional ℝ E']
  [J.Boundaryless] [CompactSpace N] [T2Space N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]

/-- **The necks of a space are taken out, and its rest consists of the rests of other spaces.**  The
space `X` is cut at the necks `e`, and the parts `V a` are the spaces `Y a` without the necks
`c a`. -/
theorem Piece.exists_isRest_of_forall_isJoin {P : Piece (Fin 2 → ℤˣ) pairTwist} {Φ : ℝ × N → P}
    (hΦ : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Φ) (hΦs : Surjective Φ)
    (hpos : ∀ p, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p) = ∑ j, A i j • P.frame j (Φ p))
    {τ : P → ℝ} (hτ : ∀ p, τ (Φ p) = p.1) {α K : Type} [Finite K] [Nonempty K] {I : α → Type}
    [∀ a, Finite (I a)] [∀ a, Nonempty (I a)] {X : TwistedSpace} {Y : α → TwistedSpace}
    {e : K → P → X.toPiece} {π : ∀ a, I a × Bool → K} {c : ∀ a, I a → P → (Y a).toPiece}
    {V : α → Opens X.toPiece} {hV : ∀ a (g : Fin 2 → ℤˣ), ∀ x ∈ V a, g • x ∈ V a}
    {ι : ∀ a, X.toPiece.restrict (V a) (hV a) → (Y a).toPiece}
    (h : ∀ a, IsJoin τ e (π a) (c a) (ι a)) (hX : X.IsConnected) (hY : ∀ a, (Y a).IsConnected)
    (hπ : ∀ k : K × Bool, ∃ a l, (π a l, l.2) = k)
    (hVd : ∀ a a' x, x ∈ V a → x ∈ V a' → a = a')
    (hVe : ∀ x, (∀ a, x ∉ V a) → ∃ j y, τ y = 0 ∧ e j y = x)
    (hD : ∀ D, IsSide {x | ∀ j y, τ y = 0 → e j y ≠ x} D → D.Nonempty →
      ∀ t, ∃ x ∈ D, t < X.time x)
    (hι : ∀ a, ∃ C, IsCompact C ∧ ∀ x : V a, ι a x ∉ C → IsRotationAt (ι a) x)
    (hE : Module.finrank ℝ E' = 3) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    {A : K → N → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ a i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A a y i k)
    (hA' : ∀ a y, A a y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ a (g : Fin 2 → ℤˣ) y, A a (g • y) = A a y) {b : K → N → ℍ[ℝ]}
    (hb : ∀ a, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) (hb' : ∀ a y, b a y * b a y = -1)
    (hbg : ∀ a (g : Fin 2 → ℤˣ) y, b a (g • y) = b a y)
    (hπA : ∀ a i, A (π a (i, false)) = A (π a (i, true)))
    (hπb : ∀ a i, b (π a (i, false)) = b (π a (i, true)))
    (hΦA : ∀ a ⦃R : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : R → ℝ⦄ ⦃k : OpenPartialHomeomorph (ℝ × N) R⦄,
      IsProductPart (Fin 2 → ℤˣ) f R.frame univ τ (A a) k →
        Piece.IsPart (fun x => e a (Φ (k.symm x))) ∧
        Piece.CarriesField (fun x => e a (Φ (k.symm x))) (fun x => b a (k.symm x).2)
          X.complexField) :
    ∃ (L : TwistedHalf (sheetsFrame Prod.snd f) (turnAtEnd Prod.snd fun k : K × ℤˣ => A k.1)
        fun y => b (Sheets.index y).1 (Sheets.proj y))
      (M : ∀ a, TwistedHalf (sheetsFrame (fun l : I a × Bool => tubeEnd.symm l.2) f)
        (turnAtEnd (fun l : I a × Bool => tubeEnd.symm l.2) fun l => A (π a l))
        fun y => b (π a (Sheets.index y)) (Sheets.proj y)) (m : ∀ a, (M a).toPiece → L.toPiece)
      (p : L.toPiece → X.toPiece) (p' : ∀ a, (M a).toPiece → (Y a).toPiece) (ε : ℤˣ) (ε' : α → ℤˣ),
      L.IsSum M (fun a => Sheets.map (fun l => (π a l, tubeEnd.symm l.2)) id) m ∧
      L.IsRest (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.index y) (Sheets.proj y))
        (fun y => b (Sheets.index y) (Sheets.proj y)) (fun s => Sheets.map (fun a => (a, s)) id) X
        (fun q => e (Sheets.index q.2) (Φ (q.1, Sheets.proj q.2))) p ε ∧
      ∀ a, (M a).IsRest (sheetsFrame (fun _ => 1) f)
        (fun y => A (π a (Sheets.index y, false)) (Sheets.proj y))
        (fun y => b (π a (Sheets.index y, false)) (Sheets.proj y))
        (fun s => Sheets.map (fun i => (i, tubeEnd s)) id) (Y a)
        (fun q => c a (Sheets.index q.2) (Φ (q.1, Sheets.proj q.2))) (p' a) (ε' a) ∧
        ∀ x, (M a).neckTime x < 7 / 4 → ∃ hx : p (m a x) ∈ V a, p' a x = ι a ⟨_, hx⟩ := by
  let S : Set X.toPiece := {x | ∀ j y, τ y = 0 → e j y ≠ x}
  have he : ∀ {j j' x x'}, e j x = e j' x' → j = j' ∧ x = x' := fun {j j' x x'} hx => by
    obtain ⟨a, -⟩ := hπ (j, false)
    obtain rfl : j = j' := by
      by_contra h1
      exact disjoint_left.1 ((h a).disjoint_old h1) ⟨x, rfl⟩ ⟨x', hx.symm⟩
    exact ⟨rfl, ((h a).isPart_old j).injective hx⟩
  have hVS : ∀ a, (V a : Set X.toPiece) ⊆ S := fun a x hx j y hy hyx => by
    obtain ⟨k, -, hk⟩ := ((h a).mem_iff j y).1 (hyx ▸ hx)
    exact ne_zero_of_mem_half hk hy
  have hU : ∀ a, IsSide S (V a) := fun a => ⟨hVS a, (V a).isOpen, by
    have h1 : S \ V a = {y | y ∉ V a ∧ ∀ j x, τ x = 0 → e j x ≠ y} := by
      ext x
      exact and_comm
    exact h1 ▸ (h a).isOpen_rest, hV a⟩
  obtain ⟨R, σ, j, L, M, m, X', F, i, k, hR, hM, hX', ⟨hF, hFs, hFK⟩, hFk, hMU, hL⟩ :=
    X.exists_isUnion_cut hE hf ht hA hA' hAg hb hb' hbg (Φ := fun j p => e j (Φ p))
      (fun j => ((h (hπ (j, false)).choose).isPart_old j).isCylinderMap_comp hΦ isOpen_univ)
      (fun a a' p p' hp => (he hp).1) hΦA
      (g := fun a (l : I a × Bool) => (π a l, tubeEnd.symm l.2))
      (V := fun a => (V a : Set X.toPiece)) (by
        rintro a ⟨i, b⟩ ⟨i', b'⟩ hl
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hl
        obtain rfl : b = b' := tubeEnd.symm.injective h2
        rw [(h a).injective b h1])
      (fun k => by
        obtain ⟨a, l, hl⟩ := hπ (k.1, tubeEnd k.2)
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hl
        exact ⟨a, l, Prod.ext h1 ((congrArg tubeEnd.symm h2).trans (tubeEnd.symm_apply_apply _))⟩)
      (fun a => (V a).isOpen) hV hVd (fun x => by
        constructor
        · intro hx
          obtain ⟨j, y, hy, rfl⟩ := hVe x hx
          obtain ⟨⟨t, y⟩, rfl⟩ := hΦs y
          obtain rfl : t = 0 := (hτ _).symm.trans hy
          exact ⟨j, y, rfl⟩
        · rintro ⟨j, y, rfl⟩ a hx
          exact hVS a hx j _ (hτ _) rfl)
      (fun a x hx t => (hU a).exists_joinedIn hD X.isEndSystem.smul hx t)
      fun a l t ht y => (h a).mem l (mem_half_iff.2 ⟨t, ht, hτ _⟩)
  have hFp : ∀ {Z Z' : TwistedSpace} {F : Z'.toPiece → Z.toPiece}, Z.IsConnected → IsPart F →
      Surjective F → (∃ K, IsCompact K ∧ ∀ x ∉ K, IsRotationAt F x) → ∃ ε : ℤˣ, IsPart F ∧
        Surjective F ∧ ∀ l l', IsSeparated l → List.Forall₂ (Place.IsImage F) l l' →
          number Z l' = ε * number Z' l := fun {Z Z' F} hZ hF hFs hFK => by
    obtain ⟨ε, h1⟩ := isInvariant_number.part ((hF.isConnected_iff hFs).2 hZ) hF hFs hFK
    exact ⟨ε, hF, hFs, h1⟩
  obtain ⟨ε, hε⟩ := hFp hX hF hFs hFK
  have hπ' : ∀ {β : Type} {B : K → β} {a}, (∀ i, B (π a (i, false)) = B (π a (i, true))) →
      ∀ l, B (π a l) = B (π a (l.1, false)) := fun {β B a} h l => by
    obtain ⟨i, _ | _⟩ := l
    exacts [rfl, (h i).symm]
  choose R' σ' j' Y' F' i' k' hR' hY' hF' hFk' hFi' using fun a =>
    (h a).exists_isUnion hΦ hΦs hpos hτ (hι a) hE hf ht (fun i => hA (π a (i, false)))
      (fun i => hA' _) (fun i => hAg _) (fun i => hb (π a (i, false))) (fun i => hb' _)
      (fun i => hbg _) (B := fun l => A (π a l)) (hπ' (hπA a)) (b' := fun l => b (π a l))
      (hπ' (hπb a)) (M := M a) (hMU a)
  choose ε' hε' using fun a => hFp (hY a) (hF' a).1 (hF' a).2.1 (hF' a).2.2
  refine ⟨L, M, m, fun x => F (i x), fun a x => F' a (i' a x), ε, ε', hM,
    ⟨R, σ, j, X', i, k, F, hR, hX', hε, ?_, fun x _ => rfl, fun t y ht => hFk t y (by linarith)⟩,
    fun a => ⟨⟨R' a, σ' a, j' a, Y' a, i' a, k' a, F' a, hR' a, hY' a, hε' a, ?_, fun x _ => rfl,
      fun t y ht => hFk' a t y (by linarith)⟩, fun x hx => ⟨(hMU a).mem x hx, hFi' a x hx⟩⟩⟩
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hL x fun h1 => by
      obtain ⟨j, ⟨t, y⟩, hy⟩ := mem_iUnion.1 h1
      exact hx ⟨(t, Sheets.mk j y), hy⟩
    exact ⟨z, hz.trans_lt (by norm_num), hzx⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := ((h a).mem_range_iff y).2 fun i z _ hzy => by
      obtain ⟨⟨t, w⟩, rfl⟩ := hΦs z
      exact hy ⟨(t, Sheets.mk i w), hzy⟩
    obtain ⟨z, hz, hzx⟩ := hL x.1 fun h1 => by
      obtain ⟨j, ⟨t, w⟩, hw : e j (Φ (t, w)) = x.1⟩ := mem_iUnion.1 h1
      obtain ⟨l, rfl, hl⟩ := ((h a).mem_iff j (Φ (t, w))).1 (hw ▸ x.2)
      exact hy ⟨(t, Sheets.mk l.1 w), (((h a).apply_eq_iff x l.1 (Φ (t, w))).2
        ⟨l.2, hl, hw⟩).symm⟩
    obtain ⟨⟨a', z⟩, rfl⟩ := hM.bijective.2 z
    have hz' : (M a').neckTime z < 7 / 4 :=
      ((hM.neckTime_eq a' z).symm.trans hz).trans_lt (by norm_num)
    obtain rfl : a' = a := hVd _ _ _ ((hMU a').mem z hz') (hzx ▸ x.2)
    refine ⟨z, ((hM.neckTime_eq _ z).symm.trans hz).trans_lt (by norm_num),
      (hFi' _ z hz').trans ?_⟩
    exact congrArg (ι _) (Subtype.ext hzx)

end FurtherProofs.PropertyP
