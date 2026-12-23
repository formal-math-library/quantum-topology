/-
Halves without an odd torus in twisted spaces, and the whole halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.FilledTorus
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TurnedEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenField

/-!
# Halves in which the torus is filled in again

A twisted space contains some halves, up to a time on their necks, and each of them is another half
without an odd torus.  We fill these torus ends.  The new twisted space contains the whole halves,
the old space is the part of it off the tori, and the numbers agree up to one sign.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsInside M B κ`: the half `M` is in a twisted space, up to
  the time `B`.
* `FurtherProofs.PropertyP.TwistedHalf.IsWithoutTorus R M b γ`: the half `M` is the half `R`
  without an odd torus.
* `FurtherProofs.PropertyP.IsFilledIn`: a twisted space with some of its torus ends filled.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.isInside`: the halves of a union are in it.
* `FurtherProofs.PropertyP.TwistedHalf.IsTurned.isWithoutTorus`: the halves with a hole and a
  turned neck are halves without a torus.
* `FurtherProofs.PropertyP.TwistedSpace.exists_isFilledIn`: the torus ends of finitely many halves
  are filled.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isFilledIn`: the same for the members of one
  half of a union.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E H N E' H' N' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N'] [ChartedSpace H' N'] [MulAction (Fin 2 → ℤˣ) N']
  {f' : Fin 3 → (y : N') → TangentSpace J' y} {A' : N' → Matrix (Fin 4) (Fin 4) ℝ}
  {c' : N' → ℍ[ℝ]} {M : TwistedHalf f' A' c'} {R L : TwistedHalf f A c} {X Y : TwistedSpace} {B : ℝ}

/-- **A half in a twisted space**: up to the time `B` on the neck, the half `M` with its torus ends
is a part of the space.  Far out on the torus ends the metric is kept. -/
structure IsInside (M : TwistedHalf f' A' c') (B : ℝ) (κ : M.toPiece → X.toPiece) : Prop where
  isPartOn : Piece.IsPartOn κ {x | M.neckTime x < B}
  carriesField (O : Opens M.toPiece) (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O) :
    (∀ x ∈ O, M.neckTime x < B) → Piece.CarriesField (X := M.toPiece.restrict O hO)
      (fun x : O => κ x) (fun x : O => M.complexField x) X.complexField
  exists_isRotationAt : ∃ r, ∀ x, r < M.time x → Piece.IsRotationAt κ x
  exists_notMem {P : Set X.toPiece} : IsCompact P → ∃ r, ∀ x, r < M.time x → κ x ∉ P

/-- **The halves of unions.** -/
theorem IsUnion.isInside {g : Fin 3 → (y : N) → TangentSpace J y} {D : N → Matrix (Fin 4) (Fin 4) ℝ}
    {R : TwistedHalf g D c} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ} (h : L.IsUnion R X i k T) :
    L.IsInside (X := X) (2 * T) i := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have hLc := L.isNeckTimeFunction.contMDiff.continuous
  have hs {x : L.toPiece} (hx : L.neckTime x < 2 * T) : x ∈ i.source :=
    hσ.left.source_eq.superset hx
  have h0 {r : ℝ} (hr : 0 ≤ r) {x : L.toPiece} (hx : r < L.time x) : L.neckTime x < 2 * T := by
    rw [L.neckTime_eq_of_time x (hr.trans_lt hx)]
    linarith
  refine ⟨Piece.isPartOn_of_identification (Y := X.toPiece) hσ.left.identification
    (isOpen_lt hLc continuous_const) (fun x hx => hs hx)
    (fun a x hx => (L.isNeckTimeFunction.smul a x).trans_lt hx) hσ.left.map_smul,
    fun O hO hOT => ?_, ⟨0, fun x hx => ?_⟩, fun {P} hP => ?_⟩
  · exact (Piece.isEmbedding_of_identification (R := X.toPiece) (W := O) (hW := hO)
      hσ.left.identification (fun x hx => hs (hOT x hx)) fun a x hx =>
        hσ.left.map_smul a x (hOT x hx)).carriesField fun x =>
          h.complexField_left _ (hs (hOT _ x.2))
  · exact Piece.isRotationAt_of_eventuallyEq (Y := X.toPiece) (.refl _ _)
      (hσ.left.identification.mfderiv_eq x (hs (h0 le_rfl hx)))
  · have h1 : IsCompact (i.symm '' (P ∩ {y | σ y ≤ -T})) :=
      IsCompact.image_of_continuousOn
        (hP.inter_right (isClosed_le hσ.time.contMDiff.continuous continuous_const))
        (i.continuousOn_symm.mono fun y hy => hσ.left.target_eq.superset (show σ y < T by
          linarith [show σ y ≤ -T from hy.2]))
    obtain ⟨b, hb⟩ := (h1.image L.contMDiff_time.continuous).bddAbove
    refine ⟨max b 0, fun x hx hxP => ((le_max_left b 0).trans_lt hx).not_ge (hb ?_)⟩
    have h2 := h0 (le_max_right b 0) hx
    refine ⟨x, ⟨i x, ⟨hxP, ?_⟩, i.left_inv (hs h2)⟩, rfl⟩
    show σ (i x) ≤ -T
    rw [hσ.left.apply_eq x h2, L.neckTime_eq_of_time x ((le_max_right b 0).trans_lt hx)]
    linarith

/-- **The half `M` is the half `R` without an odd torus**, up to its frame.  The neck of `M` starts
later by the time `b`, and its torus end has the metric of a product. -/
structure IsWithoutTorus (R : TwistedHalf f A c) (M : TwistedHalf f' A' c') (b : ℝ)
    (γ : M.toPiece → R.toPiece) : Prop where
  card_eq : R.card = 0
  isPart : Piece.IsPart γ
  carriesField : Piece.CarriesField γ M.complexField R.complexField
  neckTime_lt_iff (x : M.toPiece) {r : ℝ} : 0 < r → (R.neckTime (γ x) < r + b ↔ M.neckTime x < r)
  exists_torus : ∃ (m : Fin 2 → ℤ) (φ : (torusHalf (.whole 1) m).toPiece → R.toPiece)
    (Z : PuncturedPlane 1) (ψ : (torusHalf Z m).toPiece → M.toPiece), Piece.IsPart φ ∧
      Piece.CarriesField φ (fun _ => unitI) R.complexField ∧ (∀ x, R.neckTime (φ x) = -1) ∧
      range γ = (φ '' (range (torusFill Z m))ᶜ)ᶜ ∧ Piece.IsPart ψ ∧
      (∀ x, γ (ψ x) = φ (torusFill Z m x)) ∧
      (∃ r, ∀ x, r < (torusHalf Z m).time x → Piece.IsRotationAt ψ x) ∧
      ∀ r, ∃ r', ∀ x, r' < (torusHalf Z m).time x → r < M.time (ψ x)

/-- **Halves with a hole and a turned neck.** -/
theorem IsTurned.isWithoutTorus (hR : R.card = 0) {m : Fin 2 → ℤ} {Z : PuncturedPlane 1}
    {φ : (torusHalf (.whole 1) m).toPiece → R.toPiece} (hφ : Piece.IsPart φ)
    (hφR : Piece.CarriesField φ (fun _ => unitI) R.complexField)
    (hφt : ∀ x, R.neckTime (φ x) = -1) {j : L.toPiece → R.toPiece}
    {ψ : (torusHalf Z m).toPiece → L.toPiece} (hL : IsHoled R (torusFill Z m) φ L j ψ)
    [Nonempty N] {ρ : N' → N} {b : ℝ≥0} {ι : M.toPiece → L.toPiece} (hM : L.IsTurned M ρ b ι)
    (hρ : Surjective ρ) : R.IsWithoutTorus M (b + 2) (j ∘ ι) := by
  have : Nonempty M.toPiece := (hM.surjective (L.neck (1, Classical.arbitrary N))).nonempty
  obtain ⟨v, hv, hvι⟩ := (Piece.isPartOn_univ.2 hM.isPart).exists_inverse
  rw [image_univ, hM.surjective.range_eq, Piece.isPartOn_univ] at hv
  have hιv (x) : ι (v x) = x := by
    obtain ⟨x, rfl⟩ := hM.surjective x
    rw [hvι x trivial]
  obtain ⟨r₀, hr₀, htime, -⟩ := hM.exists_time_eq
  have hpt (s : ℝ) : ∃ r, 0 ≤ r ∧ ∀ x, r < (torusHalf Z m).time x → s < M.time (v (ψ x)) := by
    refine ⟨r₀ + |s| + 2, by positivity, fun x hx => ?_⟩
    rw [htime, hιv, hL.time_end, lateTime_of_ge (by linarith [abs_nonneg s])]
    linarith [le_abs_self s]
  refine ⟨hR, hL.isPart.comp hM.isPart, hL.carriesField.comp hM.carriesField hL.isPart hM.isPart,
    fun x r hr => ?_, m, φ, Z, v ∘ ψ, hφ, hφR, hφt, ?_, hv.comp hL.isPart_end, fun x => ?_, ?_,
    fun s => ?_⟩
  · refine Iff.trans ?_ (neckTime_lt_iff_of_neck (L' := L.later b) hM.isPart.injective hρ
      hM.apply_neck hr)
    refine Iff.trans ?_ (lateTime_lt_iff hr).symm
    rw [hL.neckTime_eq]
    constructor <;> intro <;> simp only [comp_apply] at * <;> linarith
  · rw [hM.surjective.range_comp, hL.range_eq]
  · exact (congrArg j (hιv _)).trans (hL.apply_end x)
  · obtain ⟨r, hr⟩ := hM.isIsometricFar
    obtain ⟨s, hs, hps⟩ := hpt r
    refine ⟨s, fun x hx => ?_⟩
    have h3 : Piece.IsRotationAt ψ x := Piece.isRotationAt_of_eventuallyEq (.refl _ _)
      fun i => hL.mfderiv_frame_end i x (by
        rw [(torusHalf Z m).neckTime_eq_of_time x (hs.trans_lt hx)]
        norm_num)
    refine Piece.IsRotationAt.of_comp_left hM.isPart (hv.comp hL.isPart_end) ?_ (hr _ (hps x hx))
    rwa [show ι ∘ v ∘ ψ = ψ from funext fun x => hιv _]
  · obtain ⟨r, -, hr⟩ := hpt s
    exact ⟨r, hr⟩

variable {κ : M.toPiece → X.toPiece} (hκ : M.IsInside B κ) (hB : 0 < B)
include hκ hB

/-- Halves in a part of a twisted space which keeps the metric far out. -/
theorem IsInside.comp {F : X.toPiece → Y.toPiece} (hF : Piece.IsPart F)
    (hFX : Piece.CarriesField F X.complexField Y.complexField) {S : Set X.toPiece}
    (hFS : ∀ r, ∃ r', ∀ x : X.toPiece, r' < X.time x → x ∈ S ∨
      r < Y.time (F x) ∧ Piece.IsRotationAt F x) (hκS : ∀ x, M.neckTime x < B → κ x ∉ S) :
    M.IsInside B fun x => F (κ x) := by
  have key (r : ℝ) : ∃ r', ∀ x, r' < M.time x →
      r < Y.time (F (κ x)) ∧ Piece.IsRotationAt F (κ x) ∧ M.neckTime x < B := by
    obtain ⟨r', hr'⟩ := hFS r
    obtain ⟨r₀, h₀⟩ := hκ.exists_notMem (X.isEndSystem.isCompact_le r')
    refine ⟨max r₀ 0, fun x hx => ?_⟩
    have h1 : M.neckTime x < B := by
      rw [M.neckTime_eq_of_time x ((le_max_right _ _).trans_lt hx)]
      linarith
    have h2 := (hr' _ (not_le.1 (h₀ x ((le_max_left _ _).trans_lt hx)))).resolve_left (hκS x h1)
    exact ⟨h2.1, h2.2, h1⟩
  refine ⟨(Piece.isPartOn_univ.2 hF).comp hκ.isPartOn (mapsTo_univ _ _), fun O hO hOB =>
    hFX.comp (hκ.carriesField O hO hOB) hF (Piece.isPartOn_iff_isPart_restrict.1
      (hκ.isPartOn.mono O.2 hO hOB)), ?_, fun {P} hP => ?_⟩
  · obtain ⟨r, hr⟩ := hκ.exists_isRotationAt
    obtain ⟨r', hr'⟩ := key 0
    refine ⟨max r r', fun x hx => ?_⟩
    obtain ⟨-, h1, h2⟩ := hr' x ((le_max_right _ _).trans_lt hx)
    exact Piece.IsRotationAt.comp_of_mdifferentiableAt
      ((hF.contMDiff _).mdifferentiableAt (by simp))
      ((hκ.isPartOn.contMDiffAt h2).mdifferentiableAt (by simp)) h1
      (hr x ((le_max_left _ _).trans_lt hx))
  · obtain ⟨b, hb⟩ := (hP.image Y.isEndSystem.contMDiff.continuous).bddAbove
    obtain ⟨r, hr⟩ := key b
    exact ⟨r, fun x hx h => (hr x hx).1.not_ge (hb ⟨_, h, rfl⟩)⟩

/-- The members of a sum. -/
theorem IsInside.sum {α : Type} {K : α → Type} [∀ a, TopologicalSpace (K a)]
    [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)]
    {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J' y} {D : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ}
    {b : ∀ a, K a → ℍ[ℝ]} {P : ∀ a, TwistedHalf (e a) (D a) (b a)} {φ : ∀ a, K a → N'}
    {j : ∀ a, (P a).toPiece → M.toPiece} (hM : M.IsSum P φ j) (a : α) :
    (P a).IsInside B fun x => κ (j a x) := by
  have hj := hM.isEmbedding a
  have hjt := hM.neckTime_eq a
  refine ⟨hκ.isPartOn.comp ((Piece.isPartOn_univ.2 hj.isPart).mono
    (isOpen_lt (P a).isNeckTimeFunction.contMDiff.continuous continuous_const)
    (fun g x hx => ((P a).isNeckTimeFunction.smul g x).trans_lt hx) (subset_univ _))
      fun x hx => (hjt x).trans_lt hx, fun O hO hOB => ?_, ?_, fun {Q} hQ => ?_⟩
  · let O' : Opens M.toPiece := ⟨j a '' O, hj.isPart.isOpenEmbedding.isOpenMap _ O.2⟩
    have hO' (g : Fin 2 → ℤˣ) : ∀ x ∈ O', g • x ∈ O' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨g • x, hO g x hx, hj.map_smul g x⟩
    have hOB' : ∀ x ∈ O', M.neckTime x < B := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hjt x).trans_lt (hOB x hx)
    have h1 := Piece.isEmbedding_codRestrict (hj.comp (Piece.isEmbedding_val O hO)) O' hO'
      fun x => ⟨x.1, x.2, rfl⟩
    exact (hκ.carriesField O' hO' hOB').comp (h1.carriesField fun x => hM.complexField_eq a x.1)
      (Piece.isPartOn_iff_isPart_restrict.1 (hκ.isPartOn.mono O'.2 hO' hOB')) h1.isPart
  · obtain ⟨r, hr⟩ := hκ.exists_isRotationAt
    refine ⟨max r 0, fun x hx => ?_⟩
    have h1 : r < M.time (j a x) := ((le_max_left r 0).trans_lt hx).trans_eq (hM.time_eq a x).symm
    have h2 : M.neckTime (j a x) < B := by
      rw [hjt, (P a).neckTime_eq_of_time x ((le_max_right r 0).trans_lt hx)]
      linarith
    exact (Piece.isRotationAt_comp_iff ((hκ.isPartOn.contMDiffAt h2).mdifferentiableAt (by simp))
      ((hj.contMDiff x).mdifferentiableAt (by simp)) fun i => hj.mfderiv_frame i x).2 (hr _ h1)
  · obtain ⟨r, hr⟩ := hκ.exists_notMem hQ
    exact ⟨r, fun x hx => hr _ (hx.trans_eq (hM.time_eq a x).symm)⟩

omit hB in
/-- Halves without torus ends in a part of a twisted space. -/
theorem IsInside.comp_of_card_eq_zero (hM : M.card = 0) {F : X.toPiece → Y.toPiece}
    (hF : Piece.IsPart F) (hFX : Piece.CarriesField F X.complexField Y.complexField) :
    M.IsInside B fun x => F (κ x) := by
  have h0 (x : M.toPiece) : ¬0 < M.time x := fun hx => by
    obtain ⟨k, -⟩ := M.exists_toFun_eq x hx
    exact (Fin.cast hM k).elim0
  exact ⟨(Piece.isPartOn_univ.2 hF).comp hκ.isPartOn (mapsTo_univ _ _), fun O hO hOB =>
    hFX.comp (hκ.carriesField O hO hOB) hF (Piece.isPartOn_iff_isPart_restrict.1
      (hκ.isPartOn.mono O.2 hO hOB)), ⟨0, fun x hx => (h0 x hx).elim⟩, fun _ =>
        ⟨0, fun x hx => (h0 x hx).elim⟩⟩

/-- **A torus end is filled**, if the space has other ends.  The half `M` in the space is the half
`R` without an odd torus.  Then the whole half `R` is in the new space. -/
theorem IsInside.exists_filledTorus (hX : X.IsConnected) {b : ℝ} (hb : 0 ≤ b)
    {γ : M.toPiece → R.toPiece} (hM : R.IsWithoutTorus M b γ)
    (hend : ∀ r, ∃ x, r < X.time x ∧ ∀ p, M.neckTime p < B → κ p ≠ x) :
    ∃ (Y : TwistedSpace) (F : X.toPiece → Y.toPiece) (e : R.toPiece → Y.toPiece),
      Y.IsConnected ∧ Piece.IsPart F ∧ Piece.CarriesField F X.complexField Y.complexField ∧
      R.IsInside (B + b) e ∧ (∀ p, M.neckTime p < B → F (κ p) = e (γ p)) ∧
      range F = (e '' (range γ)ᶜ)ᶜ ∧
      (∀ r, ∃ r', ∀ x : X.toPiece, r' < X.time x → (∃ p, M.neckTime p < B ∧ κ p = x) ∨
        r < Y.time (F x) ∧ Piece.IsRotationAt F x) ∧
      ∃ ε : ℤˣ, ∀ (a : List (Place X.toPiece)) a', IsSeparated a →
        List.Forall₂ (Place.IsImage F) a a' →
        (∀ p ∈ a', Disjoint p.zeros (e '' {x | R.neckTime x ≤ -1})) →
        number X a = ε * number Y a' := by
  obtain ⟨m, φ, Z, ψ, hφ, hφR, hφt, hγr, hψ, hγψ, hψr, hψt⟩ := hM.exists_torus
  have hγ := hM.isPart
  have hRc := R.isNeckTimeFunction.contMDiff.continuous
  have hBb : (-1 : ℝ) < B + b := by linarith
  set g := torusFill Z m
  -- the half `R` up to the end of the neck
  let V : Opens R.toPiece := ⟨{x | R.neckTime x < B + b}, isOpen_lt hRc continuous_const⟩
  have hV (a : Fin 2 → ℤˣ) : ∀ x ∈ V, a • x ∈ V := fun x hx =>
    (R.isNeckTimeFunction.smul a x).trans_lt hx
  have hφV (x) : φ x ∈ V := by
    show R.neckTime (φ x) < B + b
    rwa [hφt]
  obtain ⟨hφ', hφw⟩ := hφ.codRestrict hφR V hV hφV
  have hVK : Subtype.val '' {x : V | R.neckTime x ≤ -1} = {x | R.neckTime x ≤ -1} := by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, lt_of_le_of_lt hx hBb⟩, hx, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact hx
  have hK : IsCompact {x : V | R.neckTime x ≤ -1} :=
    Topology.IsInducing.subtypeVal.isCompact_iff.2 (hVK ▸ R.isCompact_neckTime_le hM.card_eq (-1))
  have hφK : (range fun x => (⟨φ x, hφV x⟩ : V)) ⊆ {x : V | R.neckTime x ≤ -1} := by
    rintro _ ⟨x, rfl⟩
    exact (hφt x).le
  -- the half `M` as a part of it
  let O : Opens R.toPiece := ⟨V ∩ range γ, V.2.inter hγ.isOpenEmbedding.isOpen_range⟩
  have hO (a : Fin 2 → ℤˣ) : ∀ x ∈ O, a • x ∈ O := by
    rintro _ ⟨hx, p, rfl⟩
    exact ⟨hV a _ hx, a • p, hγ.map_smul a p⟩
  obtain ⟨v, hvγ, hv, hvc⟩ := hγ.exists_inverse hM.carriesField O hO inter_subset_right
  have hvB (y : O) : M.neckTime (v y) < B :=
    (hM.neckTime_lt_iff _ hB).1 ((congrArg R.neckTime (hvγ y)).trans_lt y.2.1)
  let V' : Opens M.toPiece := ⟨{x | M.neckTime x < B}, hκ.isPartOn.isOpen⟩
  have hV' (a : Fin 2 → ℤˣ) : ∀ x ∈ V', a • x ∈ V' := fun x hx => hκ.isPartOn.smul_mem a hx
  obtain ⟨hv', hvc'⟩ := hv.codRestrict hvc V' hV' hvB
  -- the rest of the half `R` as a part of the space
  let U : Opens (R.toPiece.restrict V hV) :=
    ⟨{x : V | x.1 ∈ range γ}, hγ.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val⟩
  have hU (a : Fin 2 → ℤˣ) : ∀ x ∈ U, a • x ∈ U := fun x hx => (hO a x.1 ⟨x.2, hx⟩).2
  have h1 := Piece.isEmbedding_codRestrict ((Piece.isEmbedding_val V hV).comp
    (Piece.isEmbedding_val U hU)) O hO fun x => ⟨x.1.2, x.2⟩
  have hκ' := Piece.isPartOn_iff_isPart_restrict (hU := hV') |>.1 hκ.isPartOn
  have hσ := hκ'.comp (hv'.comp h1.isPart)
  have hσc := (hκ.carriesField V' hV' fun x hx => hx).comp (hvc'.comp (h1.carriesField
    (s := fun x : U => R.complexField x.1.1) fun x => rfl) hv' h1.isPart) hκ'
      (hv'.comp h1.isPart)
  -- the torus end
  have hφO (x) : φ (g x) ∈ O := ⟨hφV _, ψ x, hγψ x⟩
  have hvψ (x) : v ⟨φ (g x), hφO x⟩ = ψ x := hγ.injective ((hvγ _).trans (hγψ x).symm)
  have hψB (x) : M.neckTime (ψ x) < B := (congrArg M.neckTime (hvψ x)).symm.trans_lt (hvB _)
  have hκψ : IsTorusExit (X := X) fun x => κ (ψ x) := by
    refine ⟨hκ'.comp (hψ.isPart_codRestrict V' hV' hψB), ?_, fun {P} hP => ?_⟩
    · obtain ⟨r, hr⟩ := hκ.exists_isRotationAt
      obtain ⟨r', hr'⟩ := hψr
      obtain ⟨s, hs⟩ := hψt r
      exact ⟨max r' s, fun x hx => Piece.IsRotationAt.comp_of_mdifferentiableAt
        ((hκ.isPartOn.contMDiffAt (hψB x)).mdifferentiableAt (by simp))
        ((hψ.contMDiff x).mdifferentiableAt (by simp))
        (hr _ (hs x ((le_max_right _ _).trans_lt hx))) (hr' x ((le_max_left _ _).trans_lt hx))⟩
    · obtain ⟨r, hr⟩ := hκ.exists_notMem hP
      obtain ⟨s, hs⟩ := hψt r
      exact ⟨s, fun x hx => hr _ (hs x hx)⟩
  have hw : Piece.IsField (X := R.toPiece.restrict V hV) fun x : V => R.complexField x :=
    ⟨R.contMDiff_complexField.comp contMDiff_subtype_val, fun x => R.complexField_mul_self _,
      fun a x => R.complexField_smul a _⟩
  have hUφ : (U : Set (R.toPiece.restrict V hV)) =
      ((fun x => (⟨φ x, hφV x⟩ : V)) '' (range g)ᶜ)ᶜ := Set.ext fun x =>
    ⟨fun hx ⟨w, hw, hwx⟩ => hγr.subset hx ⟨w, hw, congrArg Subtype.val hwx⟩, fun hx =>
      hγr.superset fun ⟨w, hw, hwx⟩ => hx ⟨w, hw, Subtype.ext hwx⟩⟩
  have hend' (r : ℝ) : ∃ x ∉ range ((fun x : V' => κ x) ∘ (fun x => (⟨v x, hvB x⟩ : V')) ∘
      fun x : U => (⟨x.1.1, x.1.2, x.2⟩ : O)), r < X.time x := by
    obtain ⟨x, hx, h⟩ := hend r
    exact ⟨x, fun ⟨y, hy⟩ => h _ (hvB _) hy, hx⟩
  have hφK' := hK.of_isClosed_subset isClosed_closure (closure_minimal hφK
    (isClosed_le (hRc.comp continuous_subtype_val) continuous_const))
  obtain ⟨Y, F, s, hY, hF, hFX, hs, hsw, hFs, hFr, hfar, ε, hε⟩ := TwistedSpace.exists_filledTorus
    hX hw hφ' hφw hφK' hκψ (hU := hU) hUφ hσ hσc (fun x h => congrArg κ (hvψ x)) hend'
  -- the half `R` as a part of the new space
  classical
  have : Nonempty Y.toPiece := ⟨F (hend 0).choose⟩
  let e (x : R.toPiece) : Y.toPiece := if h : x ∈ V then s ⟨x, h⟩ else Classical.arbitrary _
  have he (x : V) : e x = s x := dif_pos x.2
  have he' : (fun x : V => e x) = s := funext he
  have hκe (p) (hp : M.neckTime p < B) : F (κ p) = e (γ p) := by
    have h2 : γ p ∈ V := (hM.neckTime_lt_iff p hB).2 hp
    have h3 : v ⟨γ p, h2, p, rfl⟩ = p := hγ.injective (hvγ _)
    exact (congrArg (fun q => F (κ q)) h3.symm).trans
      ((hFs ⟨γ p, h2⟩ ⟨p, rfl⟩).trans (he ⟨_, h2⟩).symm)
  have hR0 (x : R.toPiece) : ¬0 < R.time x := fun hx => by
    obtain ⟨k, -⟩ := R.exists_toFun_eq x hx
    exact (Fin.cast hM.card_eq k).elim0
  refine ⟨Y, F, e, hY, hF, hFX, ⟨?_, fun Q hQ hQB => ?_, ⟨0, fun x hx => (hR0 x hx).elim⟩,
    fun _ => ⟨0, fun x hx => (hR0 x hx).elim⟩⟩, hκe, ?_, fun r => ?_, ε, fun a a' ha haa had =>
      hε a a' ha haa fun p hp => (had p hp).mono_right ?_⟩
  · exact Piece.isPartOn_iff_isPart_restrict.2 (he' ▸ hs)
  · exact Piece.CarriesField.mono (U := V) (hU := hV) (he' ▸ hsw) (he' ▸ hs) hQ hQB
  · refine hFr.trans (congrArg compl (Subset.antisymm ?_ ?_))
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, he x⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, -, rfl⟩ : x ∈ φ '' (range g)ᶜ := by_contra fun h => hx (hγr.superset h)
      exact ⟨⟨φ w, hφV w⟩, hx, (he _).symm⟩
  · obtain ⟨r', hr'⟩ := hfar r
    refine ⟨r', fun x hx => (hr' x hx).imp_left ?_⟩
    rintro ⟨w, hw⟩
    obtain ⟨p, hp⟩ : φ w ∈ range γ := by
      by_contra h
      exact hFr.subset ⟨x, rfl⟩ ⟨_, h, hw⟩
    have hpB : M.neckTime p < B := (hM.neckTime_lt_iff p hB).1 (hp ▸ hφV w)
    exact ⟨p, hpB, hF.injective ((hκe p hpB).trans (hp ▸ (he ⟨_, hφV w⟩).trans hw))⟩
  · have h2 : s '' {x : V | R.neckTime x ≤ -1} = e '' {x | R.neckTime x ≤ -1} := by
      rw [← hVK, image_image]
      exact image_congr fun x _ => (he x).symm
    rw [← h2]
    refine closure_minimal ?_ (hK.image hs.contMDiff.continuous).isClosed
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hφK ⟨x, rfl⟩, rfl⟩

end FurtherProofs.PropertyP.TwistedHalf

namespace FurtherProofs.PropertyP

variable {β : Type} {E H E' H' : Type} {N N' : β → Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [∀ b, TopologicalSpace (N b)]
  [∀ b, ChartedSpace H (N b)] [∀ b, MulAction (Fin 2 → ℤˣ) (N b)]
  {f : ∀ b, Fin 3 → (y : N b) → TangentSpace J y} {A : ∀ b, N b → Matrix (Fin 4) (Fin 4) ℝ}
  {c : ∀ b, N b → ℍ[ℝ]} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} [∀ b, TopologicalSpace (N' b)] [∀ b, ChartedSpace H' (N' b)]
  [∀ b, MulAction (Fin 2 → ℤˣ) (N' b)] {f' : ∀ b, Fin 3 → (y : N' b) → TangentSpace J' y}
  {A' : ∀ b, N' b → Matrix (Fin 4) (Fin 4) ℝ} {c' : ∀ b, N' b → ℍ[ℝ]}
  {M : ∀ b, TwistedHalf (f' b) (A' b) (c' b)} {R : ∀ b, TwistedHalf (f b) (A b) (c b)}
  {X Y : TwistedSpace} {B : ℝ} {d : β → ℝ} {κ : ∀ b, (M b).toPiece → X.toPiece}
  {γ : ∀ b, (M b).toPiece → (R b).toPiece}

variable (B d κ γ) in
/-- **The twisted space `Y` is the space `X` with filled torus ends.**  The halves `M b` in `X` are
the halves `R b` without odd tori, and for `b` in `S` the whole half `R b` is in `Y`. -/
structure IsFilledIn (S : Set β) (F : X.toPiece → Y.toPiece) (e : ∀ b, (R b).toPiece → Y.toPiece) :
    Prop where
  isPart : Piece.IsPart F
  carriesField : Piece.CarriesField F X.complexField Y.complexField
  isInside (b : β) : b ∈ S → (R b).IsInside (B + d b) (e b)
  apply_eq (b : β) (p : (M b).toPiece) : b ∈ S → (M b).neckTime p < B → F (κ b p) = e b (γ b p)
  range_eq : range F = (⋃ b ∈ S, e b '' (range (γ b))ᶜ)ᶜ
  pairwiseDisjoint : S.PairwiseDisjoint fun b => e b '' (range (γ b))ᶜ
  exists_time (r : ℝ) : ∃ r', ∀ x : X.toPiece, r' < X.time x →
    (∃ b ∈ S, ∃ p, (M b).neckTime p < B ∧ κ b p = x) ∨ r < Y.time (F x) ∧ Piece.IsRotationAt F x
  exists_number : ∃ ε : ℤˣ, ∀ (a : List (Place X.toPiece)) a', IsSeparated a →
    List.Forall₂ (Place.IsImage F) a a' →
    (∀ p ∈ a', ∀ b ∈ S, Disjoint p.zeros (e b '' {x | (R b).neckTime x ≤ -1})) →
    number X a = ε * number Y a'

/-- **Several torus ends are filled**, if the space has other ends. -/
theorem TwistedSpace.exists_isFilledIn [Finite β] (hX : X.IsConnected) (hB : 0 < B)
    (hd : ∀ b, 0 ≤ d b) (hκ : ∀ b, (M b).IsInside B (κ b))
    (hκd : ∀ b b' p p', (M b).neckTime p < B → (M b').neckTime p' < B → κ b p = κ b' p' → b = b')
    (hM : ∀ b, (R b).IsWithoutTorus (M b) (d b) (γ b))
    (hend : ∀ r, ∃ x, r < X.time x ∧ ∀ b p, (M b).neckTime p < B → κ b p ≠ x) :
    ∃ (Y : TwistedSpace) (F : X.toPiece → Y.toPiece) (e : ∀ b, (R b).toPiece → Y.toPiece),
      Y.IsConnected ∧ IsFilledIn B d κ γ univ F e := by
  classical
  have _ := Fintype.ofFinite β
  suffices key : ∀ S : Finset β, ∃ (Y : TwistedSpace) (F : X.toPiece → Y.toPiece)
      (e : ∀ b, (R b).toPiece → Y.toPiece), Y.IsConnected ∧ IsFilledIn B d κ γ S F e by
    simpa using key Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨ε, hε⟩ := isInvariant_number.part hX .id surjective_id
      ⟨∅, isCompact_empty, fun x _ => Piece.IsEmbedding.id.isRotationAt x⟩
    refine ⟨X, id, fun _ _ => (hend 0).choose, hX, .id,
      Piece.IsEmbedding.id.carriesField fun _ => rfl, by simp, by simp, by simp, by simp,
      fun r => ⟨r, fun x hx => .inr ⟨hx, Piece.IsEmbedding.id.isRotationAt x⟩⟩,
      ε, fun a a' ha haa _ => ?_⟩
    rw [hε a a' ha haa, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  | insert b₀ S hb₀ ih =>
    obtain ⟨Y, F, e, hY, h⟩ := ih
    have h1 : (M b₀).IsInside B fun p => F (κ b₀ p) := by
      refine (hκ b₀).comp hB h.isPart h.carriesField h.exists_time ?_
      rintro x hx ⟨b, hb, p, hp, hpx⟩
      exact hb₀ (hκd b b₀ p x hp hx hpx ▸ hb)
    obtain ⟨Y', F', e', hY', hF', hFc, he', hκe, hFr, hfar, ε', hε'⟩ := h1.exists_filledTorus hB hY
      (hd b₀) (hM b₀) fun r => by
        obtain ⟨r', hr'⟩ := h.exists_time r
        obtain ⟨x, hx, hxκ⟩ := hend r'
        exact ⟨F x, ((hr' x hx).resolve_left fun ⟨b, _, p, hp, hpx⟩ => hxκ b p hp hpx).1,
          fun p hp hpx => hxκ b₀ p hp (h.isPart.injective hpx)⟩
    let e'' : ∀ b, (R b).toPiece → Y'.toPiece := update (fun b x => F' (e b x)) b₀ e'
    have h2 : e'' b₀ = e' := update_self ..
    have h3 (b) (hb : b ∈ S) : e'' b = fun x => F' (e b x) :=
      update_of_ne (fun h4 : b = b₀ => hb₀ (h4 ▸ hb)) ..
    refine ⟨Y', F' ∘ F, e'', hY', hF'.comp h.isPart, hFc.comp h.carriesField hF' h.isPart,
      fun b hb => ?_, fun b p hb hp => ?_, ?_, ?_, fun r => ?_, ?_⟩
    · obtain rfl | hb := Finset.mem_insert.1 hb
      · rwa [h2]
      · rw [h3 b hb]
        exact (h.isInside b hb).comp_of_card_eq_zero (hM b).card_eq hF' hFc
    · obtain rfl | hb := Finset.mem_insert.1 hb
      · rw [h2]
        exact hκe p hp
      · rw [h3 b hb]
        exact congrArg F' (h.apply_eq b p hb hp)
    · have h4 : ⋃ b ∈ (S : Set β), e'' b '' (range (γ b))ᶜ =
          F' '' ⋃ b ∈ (S : Set β), e b '' (range (γ b))ᶜ := by
        rw [image_iUnion₂]
        exact iUnion₂_congr fun b hb => by rw [h3 b hb, image_image]
      rw [range_comp, h.range_eq, image_compl_eq_range_sdiff_image hF'.injective, hFr,
        Finset.coe_insert, biUnion_insert, h2, h4, compl_union]
      rfl
    · rw [Finset.coe_insert]
      have h4 (b) (hb : b ∈ S) : e'' b '' (range (γ b))ᶜ = F' '' (e b '' (range (γ b))ᶜ) := by
        rw [h3 b hb, image_image]
      refine PairwiseDisjoint.insert (fun b hb b' hb' hbb => ?_) fun b hb _ => ?_
      · show Disjoint (e'' b '' _) (e'' b' '' _)
        rw [h4 b hb, h4 b' hb']
        exact (disjoint_image_iff hF'.injective).2 (h.pairwiseDisjoint hb hb' hbb)
      · rw [h2, h4 b hb]
        exact subset_compl_iff_disjoint_left.1 ((image_subset_range _ _).trans hFr.subset)
    · obtain ⟨r', hr'⟩ := hfar r
      obtain ⟨s, hs⟩ := h.exists_time r'
      refine ⟨s, fun x hx => ?_⟩
      obtain ⟨b, hb, p, hp, hpx⟩ | ⟨h4, h5⟩ := hs x hx
      · exact .inl ⟨b, Finset.mem_insert_of_mem hb, p, hp, hpx⟩
      obtain ⟨p, hp, hpx⟩ | ⟨h6, h7⟩ := hr' _ h4
      · exact .inl ⟨b₀, Finset.mem_insert_self .., p, hp, h.isPart.injective hpx⟩
      · exact .inr ⟨h6, h7.comp hF' h.isPart h5⟩
    · obtain ⟨ε, hε⟩ := h.exists_number
      refine ⟨ε * ε', fun a a' ha haa had => ?_⟩
      have h4 : List.Forall₂ (Place.IsImage F) a (a.map (Place.map h.isPart)) :=
        List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => Place.isImage_map h.isPart p)
      have h5 : List.Forall₂ (Place.IsImage F') (a.map (Place.map h.isPart)) a' :=
        List.forall₂_map_left_iff.2 (haa.imp fun _ _ hp => Place.IsImage.of_comp h.isPart hp)
      rw [hε a _ ha h4 fun p hp b hb => ?_, hε' _ a' ((IsSeparated.of_isImage h.isPart h4).1 ha) h5
        fun p hp => h2 ▸ had p hp b₀ (Finset.mem_insert_self ..), Units.val_mul, mul_assoc]
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
      have h6 := h5.get i.2 (h5.length_eq ▸ i.2)
      refine (disjoint_image_iff hF'.injective).1 ?_
      rw [image_image, ← h3 b hb, ← h6.zeros_eq]
      exact had _ (List.get_mem ..) b (Finset.mem_insert_of_mem hb)

/-- **Torus ends of unions are filled**: some of the members of the left half are halves without an
odd torus, and another member has a torus end. -/
theorem TwistedHalf.IsUnion.exists_isFilledIn [Finite β] {α N₀ : Type} {K : α → Type}
    [TopologicalSpace N₀] [ChartedSpace H' N₀] [MulAction (Fin 2 → ℤˣ) N₀]
    {f₀ : Fin 3 → (y : N₀) → TangentSpace J' y} {A₀ : N₀ → Matrix (Fin 4) (Fin 4) ℝ}
    {c₀ : N₀ → ℍ[ℝ]} {L : TwistedHalf f₀ A₀ c₀} {g₀ : Fin 3 → (y : N₀) → TangentSpace J' y}
    {D₀ : N₀ → Matrix (Fin 4) (Fin 4) ℝ} {L' : TwistedHalf g₀ D₀ c₀}
    {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph L'.toPiece X} {T : ℝ}
    (h : L.IsUnion L' X i k T) (hX : X.IsConnected) [∀ a, TopologicalSpace (K a)]
    [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)]
    {g : ∀ a, Fin 3 → (y : K a) → TangentSpace J' y} {D : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ}
    {v : ∀ a, K a → ℍ[ℝ]} {P : ∀ a, TwistedHalf (g a) (D a) (v a)} {φ : ∀ a, K a → N₀}
    {j : ∀ a, (P a).toPiece → L.toPiece} (hL : L.IsSum P φ j) {m : β → α} (hm : Injective m)
    (hd : ∀ b, 0 ≤ d b) {γ : ∀ b, (P (m b)).toPiece → (R b).toPiece}
    (hP : ∀ b, (R b).IsWithoutTorus (P (m b)) (d b) (γ b)) {a : α} (ha : a ∉ range m)
    (hPa : 0 < (P a).card) :
    ∃ (Y : TwistedSpace) (F : X.toPiece → Y.toPiece) (e : ∀ b, (R b).toPiece → Y.toPiece),
      Y.IsConnected ∧ IsFilledIn (2 * T) d (fun b x => i (j (m b) x)) γ univ F e := by
  have hT : 0 < 2 * T := by linarith [h.one_le]
  have h1 (a) := h.isInside.sum hT hL a
  have h2 {a a'} {p : (P a).toPiece} {p' : (P a').toPiece} (hp : (P a).neckTime p < 2 * T)
      (hp' : (P a').neckTime p' < 2 * T) (hpp : i (j a p) = i (j a' p')) : a = a' :=
    congrArg Sigma.fst (hL.bijective.injective (a₁ := ⟨a, p⟩) (a₂ := ⟨a', p'⟩)
      (h.isInside.isPartOn.injOn ((hL.neckTime_eq a p).trans_lt hp)
        ((hL.neckTime_eq a' p').trans_lt hp') hpp))
  refine TwistedSpace.exists_isFilledIn hX hT hd (fun b => h1 (m b))
    (fun b b' p p' hp hp' hpp => hm (h2 hp hp' hpp)) hP fun r => ?_
  obtain ⟨s, hs⟩ := (h1 a).exists_notMem (X.isEndSystem.isCompact_le r)
  have h3 : 0 < max s 0 + 1 := by positivity
  set x := ((P a).ends ⟨0, hPa⟩).toFun (max s 0 + 1, 0)
  have h4 : (P a).time x = max s 0 + 1 := (P a).time_toFun _ _ _ h3
  have h5 : (P a).neckTime x < 2 * T := ((P a).neckTime_toFun _ h3 _).trans_lt (by linarith)
  exact ⟨i (j a x), not_le.1 (hs x (by linarith [le_max_left s 0])), fun b p hp hpx =>
    ha ⟨b, h2 hp h5 hpx⟩⟩

end FurtherProofs.PropertyP
