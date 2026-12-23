/-
A half in a piece is replaced in a part of the piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Refill
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Glue
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedCover

/-!
# Halves in a low part of a piece

Let the piece `P` contain the piece `P₀`, and let a half in `P₀` be replaced by another one, so that
nothing is changed above some height.  Then the half is replaced in `P`, too.  If the new piece over
`P₀` contains `P₁`, and the piece `Q` is the same as `P` but for `P₁` in the place of `P₀`, then the
new piece over `P` contains `Q`.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsLowPart`: a part with a height.
* `FurtherProofs.PropertyP.TwistedHalf.IsLowRefill`: another half below the height `4`.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsLowRefill.exists_part`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {P₀ P₁ P Q W : Piece (Fin 2 → ℤˣ) pairTwist}

/-- The piece `P` contains the piece `P₀` with the height `h`.  Up to the height `7` the frame and
the complex structure are preserved. -/
structure Piece.IsLowPart (h : P₀ → ℝ) (s : P → ℍ[ℝ]) (k : P₀ → P) : Prop where
  isPart : Piece.IsPart k
  mfderiv_frame {x : P₀} (i : Fin 4) : h x < 7 →
    mfderiv (𝓡 4) (𝓡 4) k x (P₀.frame i x) = P.frame i (k x)
  field_eq {x : P₀} : h x < 7 → s (k x) = unitI
  isClosed {r : ℝ} : r < 7 → IsClosed (k '' {x | h x ≤ r})

/-- The piece `W` is the piece `P₀` with the height `h₀` and the half `R'` in the place of the half
`R`, and it contains the piece `P₁` with the height `h₁`.  Above the height `4` nothing is
changed. -/
structure TwistedHalf.IsLowRefill {R R' : TwistedHalf f A c} (h₀ : P₀ → ℝ) (h₁ : P₁ → ℝ)
    (w : W → ℍ[ℝ]) (τ : R.toPiece → P₀) (τ' : R'.toPiece → W) (μ : W → P₀) (l : P₁ → W) :
    Prop extends IsRefill (fun _ => unitI) w τ τ' μ where
  isField : Piece.IsField w
  le_four (x : R.toPiece) : h₀ (τ x) ≤ 4
  continuous_old : Continuous h₀
  continuous_new : Continuous h₁
  smul_old (g : Fin 2 → ℤˣ) (x : P₀) : h₀ (g • x) = h₀ x
  smul_new (g : Fin 2 → ℤˣ) (x : P₁) : h₁ (g • x) = h₁ x
  isPart : Piece.IsPart l
  exists_turn_old : ∃ T : SpinTurn (W.restrict ⟨(τ' '' R'.core)ᶜ, isPartOn.isOpen⟩
      fun g _ => isPartOn.smul_mem g),
    T.IsTurn (Y := P₀) (fun x : (⟨(τ' '' R'.core)ᶜ, isPartOn.isOpen⟩ : Opens W) => μ x) ∧
    (∀ x : (⟨(τ' '' R'.core)ᶜ, isPartOn.isOpen⟩ : Opens W),
      unitI = star (T.left x) * w x * T.left x) ∧
    ∀ x : (⟨(τ' '' R'.core)ᶜ, isPartOn.isOpen⟩ : Opens W), 4 < h₀ (μ x) → T.IsReflAt x
  exists_turn_new : ∃ T : SpinTurn P₁, T.IsTurn l ∧
    (∀ x, w (l x) = star (T.left x) * unitI * T.left x) ∧ ∀ x, 4 < h₁ x → T.IsReflAt x
  notMem {x : P₁} : 4 < h₁ x → l x ∉ τ' '' R'.core
  height_eq {x : P₁} : 4 < h₁ x → h₀ (μ (l x)) = h₁ x
  exists_eq {z : P₀} : 4 < h₀ z → ∃ x, 4 < h₁ x ∧ μ (l x) = z

namespace TwistedHalf.IsLowRefill

variable {R R' : TwistedHalf f A c} {h₀ : P₀ → ℝ} {h₁ : P₁ → ℝ} {w : W → ℍ[ℝ]} {τ : R.toPiece → P₀}
  {τ' : R'.toPiece → W} {μ : W → P₀} {l : P₁ → W} (H : IsLowRefill h₀ h₁ w τ τ' μ l)
include H

/-- Above the height `4` a point of the new piece comes from `P₁`. -/
theorem exists_apply_eq {y : W} (hy : y ∉ τ' '' R'.core) (h4 : 4 < h₀ (μ y)) :
    ∃ x, 4 < h₁ x ∧ l x = y := by
  obtain ⟨x, hx, hxy⟩ := H.exists_eq h4
  exact ⟨x, hx, H.isPartOn.injOn (H.notMem hx) hy hxy⟩

/-- The part above a height is closed. -/
theorem isClosed_high {r : ℝ} (hr : 4 < r) : IsClosed {y | y ∉ τ' '' R'.core ∧ r ≤ h₀ (μ y)} := by
  have h1 : IsOpen (τ' '' {x | R'.neckTime x < 1 / 2}) := H.isPart_new.isOpenEmbedding.isOpenMap _
    (isOpen_lt R'.isNeckTimeFunction.contMDiff.continuous continuous_const)
  have h2 : IsOpen {y | y ∉ τ' '' R'.core ∧ h₀ (μ y) < r} :=
    (H.continuous_old.comp_continuousOn H.isPartOn.contMDiffOn.continuousOn).isOpen_inter_preimage
      H.isPartOn.isOpen isOpen_Iio
  refine isOpen_compl_iff.1 ?_
  convert h1.union h2 using 1
  ext y
  simp only [mem_compl_iff, mem_ofPred_eq, not_and, not_le, mem_union]
  constructor
  · intro h
    by_cases hy : y ∈ τ' '' R'.core
    · obtain ⟨x, hx, rfl⟩ := hy
      exact .inl ⟨x, lt_of_le_of_lt (show R'.neckTime x ≤ 1 / 4 from hx) (by norm_num), rfl⟩
    · exact .inr ⟨hy, h hy⟩
  · rintro (⟨x, hx, rfl⟩ | h) hy
    · have h3 : 1 / 4 < R'.neckTime x := not_le.1 fun h => hy ⟨x, h, rfl⟩
      obtain ⟨y, hy⟩ := R'.isProductEnd.isNeckEnd.exists_eq x (show 0 < R'.neckTime x by linarith)
      rw [← hy, H.apply_neck _ _ h3]
      exact (H.le_four _).trans_lt hr
    · exact h.2

/-- Above the height `4` the frame is preserved. -/
theorem mfderiv_frame {y : W} (hy : y ∉ τ' '' R'.core) (h4 : 4 < h₀ (μ y)) (i : Fin 4) :
    mfderiv (𝓡 4) (𝓡 4) μ y (W.frame i y) = P₀.frame i (μ y) := by
  obtain ⟨T, hT, -, hT4⟩ := H.exists_turn_old
  have h1 := hT i ⟨y, hy⟩
  rw [(hT4 ⟨y, hy⟩ h4).matrix_eq_one] at h1
  have h2 := congrArg (fun B => B (W.frame i y)) (Piece.mfderiv_restrict
    (U := ⟨(τ' '' R'.core)ᶜ, H.isPartOn.isOpen⟩) (x := ⟨y, hy⟩)
    ((H.isPartOn.contMDiffAt hy).mdifferentiableAt (by simp)))
  exact h2.symm.trans (h1.trans (by simp [Matrix.one_apply]))

/-- Below the height `r` a point of `P₁` does not come above it. -/
theorem height_lt {x : P₁} {r : ℝ} (hr : 4 < r) (hx : h₁ x < r) (hxτ : l x ∉ τ' '' R'.core) :
    h₀ (μ (l x)) < r := by
  by_contra h
  obtain ⟨y, hy, hyx⟩ := H.exists_apply_eq hxτ (hr.trans_le (not_lt.1 h))
  obtain rfl := H.isPart.injective hyx
  exact h ((H.height_eq hy).trans_lt hx)

variable {s : P → ℍ[ℝ]} {k₀ : P₀ → P} (hk : Piece.IsLowPart h₀ s k₀)
include hk

/-- The new piece is glued to the part of `P` off the low part of `P₀`. -/
private theorem exists_glue : ∃ (V : Piece (Fin 2 → ℤˣ) pairTwist) (O : Opens P)
    (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O) (U : Opens W)
    (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) (i : P.restrict O hO → V)
    (j : W.restrict U hU → V), (∀ x, x ∈ O ↔ x ∉ k₀ '' {x | h₀ x ≤ 4}) ∧
      (∀ y, y ∈ U ↔ (y ∉ τ' '' R'.core → h₀ (μ y) < 6)) ∧ Piece.IsEmbedding i ∧
      Piece.IsEmbedding j ∧ (∀ (x : O) (y : U), i x = j y ↔
        (y : W) ∉ τ' '' R'.core ∧ 4 < h₀ (μ y) ∧ k₀ (μ y) = x) ∧
      ∀ v, v ∈ range i ∨ v ∈ range j := by
  have hcl := hk.isClosed (r := 4) (by norm_num)
  let O : Opens P := ⟨(k₀ '' {x | h₀ x ≤ 4})ᶜ, hcl.isOpen_compl⟩
  have hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O := by
    rintro g x hx ⟨z, hz, hzx⟩
    refine hx ⟨g⁻¹ • z, ?_, ?_⟩
    · exact (H.smul_old _ _).trans_le hz
    · rw [hk.isPart.map_smul, hzx, inv_smul_smul]
  have h6 := H.isClosed_high (r := 6) (by norm_num)
  let U : Opens W := ⟨{y | y ∉ τ' '' R'.core → h₀ (μ y) < 6}, by
    convert h6.isOpen_compl using 1
    ext y
    simp⟩
  have hμ (g : Fin 2 → ℤˣ) {y : W} (hy : y ∉ τ' '' R'.core) : h₀ (μ (g • y)) = h₀ (μ y) := by
    rw [H.isPartOn.map_smul g hy, H.smul_old]
  have hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U := fun g x hx hgx => by
    have h1 := H.isPartOn.smul_mem g⁻¹ hgx
    rw [inv_smul_smul] at h1
    exact (hμ g h1).trans_lt (hx h1)
  let S : Opens W := ⟨{y | y ∉ τ' '' R'.core ∧ h₀ (μ y) ∈ Ioo (4 : ℝ) 6},
    (H.continuous_old.comp_continuousOn H.isPartOn.contMDiffOn.continuousOn).isOpen_inter_preimage
      H.isPartOn.isOpen isOpen_Ioo⟩
  have hS : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ S, g • x ∈ S := fun g x hx =>
    ⟨H.isPartOn.smul_mem g hx.1, (hμ g hx.1).symm ▸ hx.2⟩
  have h1 : Piece.IsPartOn (fun y => k₀ (μ y)) S := (Piece.isPartOn_univ.2 hk.isPart).comp
    (H.isPartOn.mono S.2 hS fun y hy => hy.1) (mapsTo_univ _ _)
  have hkO {z : P₀} (hz : 4 < h₀ z) : k₀ z ∈ O := fun ⟨x, hx, hxz⟩ =>
    not_lt.2 hx (hk.isPart.injective hxz ▸ hz)
  have hj := Piece.isEmbedding_codRestrict (h1.isEmbedding hS fun y hy i => by
    refine (mfderiv_comp_apply y ((hk.isPart.contMDiff _).mdifferentiableAt (by simp))
      ((H.isPartOn.contMDiffAt hy.1).mdifferentiableAt (by simp)) _).trans ?_
    rw [H.mfderiv_frame hy.1 hy.2.1]
    exact hk.mfderiv_frame i (hy.2.2.trans (by norm_num))) O hO fun y => hkO y.2.2.1
  have hj' := Piece.isEmbedding_codRestrict (Piece.isEmbedding_val S hS) U hU fun y _ => y.2.2.2
  obtain ⟨V, i, j, hi, hj, h2, h3, h4⟩ := Piece.exists_glue hj hj'
    (t := fun y : S => 5 - h₀ (μ y)) (by
      refine (congrArg IsClosed (Set.ext fun x : O => ?_)).mpr ((hk.isClosed (r := 5)
        (by norm_num)).preimage (continuous_subtype_val (p := (· ∈ O))))
      constructor
      · rintro ⟨(y : S), hy : 0 ≤ 5 - h₀ (μ y), rfl⟩
        exact ⟨μ y, show h₀ (μ y) ≤ 5 from sub_nonneg.1 hy, rfl⟩
      · rintro ⟨z, hz : h₀ z ≤ 5, hzx⟩
        have h5 : 4 < h₀ z := not_le.1 fun h => x.2 ⟨z, h, hzx⟩
        obtain ⟨x', hx', rfl⟩ := H.exists_eq h5
        exact ⟨(⟨l x', H.notMem hx', h5, hz.trans_lt (by norm_num)⟩ : S), sub_nonneg.2 hz,
          Subtype.ext hzx⟩) (by
      refine (congrArg IsClosed (Set.ext fun x : U => ?_)).mpr ((H.isClosed_high (r := 5)
        (by norm_num)).preimage (continuous_subtype_val (p := (· ∈ U))))
      constructor
      · rintro ⟨(y : S), hy, rfl⟩
        exact ⟨y.2.1, sub_nonpos.1 hy⟩
      · rintro ⟨h5, h6⟩
        exact ⟨(⟨x, h5, (show (4 : ℝ) < 5 by norm_num).trans_le h6, x.2 h5⟩ : S),
          sub_nonpos.2 h6, rfl⟩)
  refine ⟨V, O, hO, U, hU, i, j, fun _ => .rfl, fun _ => .rfl, hi, hj,
    fun x y => ⟨fun h => ?_, fun h => ?_⟩, h4⟩
  · obtain ⟨p, rfl, rfl⟩ := h3 x y h
    exact ⟨p.2.1, p.2.2.1, rfl⟩
  · exact (congrArg i (Subtype.ext h.2.2.symm)).trans (h2 ⟨y, h.1, h.2.1, y.2 h.1⟩)

/-- The complex structure and the map to the old piece. -/
private theorem exists_isRefill [Nonempty N] (hs : Piece.IsField s) :
    ∃ (V : Piece (Fin 2 → ℤˣ) pairTwist) (O : Opens P)
      (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O) (U : Opens W)
      (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) (i : P.restrict O hO → V)
      (j : W.restrict U hU → V) (w' : V → ℍ[ℝ]) (τ₁ : R'.toPiece → V) (μ' : V → P),
      (∀ x, x ∈ O ↔ x ∉ k₀ '' {x | h₀ x ≤ 4}) ∧
      (∀ y, y ∈ U ↔ (y ∉ τ' '' R'.core → h₀ (μ y) < 6)) ∧
      Piece.IsEmbedding i ∧ Piece.IsEmbedding j ∧ (∀ (x : O) (y : U), i x = j y ↔
        (y : W) ∉ τ' '' R'.core ∧ 4 < h₀ (μ y) ∧ k₀ (μ y) = x) ∧ (∀ x : O, w' (i x) = s x) ∧
      (∀ y : U, w' (j y) = w y) ∧ (∀ x (h : τ' x ∈ U), j ⟨τ' x, h⟩ = τ₁ x) ∧
      (∀ x : O, μ' (i x) = x) ∧ (∀ y : U, (y : W) ∉ τ' '' R'.core → μ' (j y) = k₀ (μ y)) ∧
      Piece.IsField w' ∧ IsRefill s w' (k₀ ∘ τ) τ₁ μ' := by
  obtain ⟨V, O, hO, U, hU, i, j, hOk, hUμ, hi, hj, hij, hV⟩ := H.exists_glue hk
  -- the complex structure
  have hwI {y : W} (hy : y ∉ τ' '' R'.core) (h4 : 4 < h₀ (μ y)) : w y = unitI := by
    obtain ⟨T, -, hT, hT4⟩ := H.exists_turn_old
    have h1 := hT ⟨y, hy⟩
    rw [(hT4 ⟨y, hy⟩ h4).1] at h1
    simpa using h1.symm
  obtain ⟨w', hwi, hwj, hw'⟩ := Piece.exists_function (J := 𝓘(ℝ, ℍ[ℝ])) hi.injective
    hi.isLocalDiffeomorph hj.injective hj.isLocalDiffeomorph hV (f := fun x : O => s x)
    (g := fun y : U => w y) (fun (x : O) (y : U) hxy => by
      obtain ⟨h1, h2, h3⟩ := (hij x y).1 hxy
      rw [← h3, hwI h1 h2, hk.field_eq (((hUμ y).1 y.2 h1).trans (by norm_num))])
    (hs.contMDiff.comp contMDiff_subtype_val)
    (H.isField.contMDiff.comp contMDiff_subtype_val)
  have hwf : Piece.IsField w' := by
    refine ⟨hw', fun v => ?_, fun g v => ?_⟩
    · rcases hV v with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [hwi, hs.mul_self]
      · rw [hwj, H.isField.mul_self]
    · rcases hV v with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [← hi.map_smul, hwi, hwi]
        exact hs.smul g x.1
      · rw [← hj.map_smul, hwj, hwj]
        exact H.isField.smul g y.1
  -- the new half
  have hτU (x) : τ' x ∈ U := (hUμ _).2 fun hx => by
    have h1 : 1 / 4 < R'.neckTime x := not_le.1 fun h => hx ⟨x, h, rfl⟩
    obtain ⟨y, hy⟩ := R'.isProductEnd.isNeckEnd.exists_eq x (show 0 < R'.neckTime x by linarith)
    rw [← hy, H.apply_neck _ _ h1]
    exact (H.le_four _).trans_lt (by norm_num)
  let τ₁ : R'.toPiece → V := fun x => j ⟨τ' x, hτU x⟩
  obtain ⟨h1, h2⟩ := H.isPart_new.codRestrict H.carriesField_new U hU hτU
  have hτ₁ : Piece.IsPart τ₁ := hj.isPart.comp h1
  have hτ₁s : Piece.CarriesField τ₁ R'.complexField w' :=
    (hj.carriesField (s := fun y : U => w y) hwj).comp h2 hj.isPart h1
  have hτ₁j (y : U) : j y ∈ τ₁ '' R'.core ↔ (y : W) ∈ τ' '' R'.core :=
    ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, congrArg Subtype.val (hj.injective hxy)⟩,
      fun ⟨x, hx, hxy⟩ => ⟨x, hx, congrArg j (Subtype.ext hxy)⟩⟩
  have hτ₁i (x : O) : i x ∉ τ₁ '' R'.core := fun ⟨y, hy, hyx⟩ =>
    ((hij x ⟨τ' y, hτU y⟩).1 hyx.symm).1 ⟨y, hy, rfl⟩
  -- the map to the old piece
  have h0 : ∀ v, ∃ p : P, (∀ x : O, i x = v → (x : P) = p) ∧
      ∀ y : U, j y = v → (y : W) ∉ τ' '' R'.core → k₀ (μ y) = p := fun v => by
    rcases hV v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Subtype.val (p := (· ∈ O)) x, fun x' h => congrArg Subtype.val (hi.injective h),
        fun y h hy => ((hij x y).1 h.symm).2.2⟩
    · exact ⟨k₀ (μ (Subtype.val (p := (· ∈ U)) y)), fun x h => ((hij x y).1 h).2.2.symm,
        fun y' h _ => by rw [hj.injective h]⟩
  choose μ' hμ1 hμ2 using h0
  have hμi (x : O) : μ' (i x) = x := (hμ1 _ x rfl).symm
  have hμj (y : U) (hy : (y : W) ∉ τ' '' R'.core) : μ' (j y) = k₀ (μ y) := (hμ2 _ y rfl hy).symm
  refine ⟨V, O, hO, U, hU, i, j, w', τ₁, μ', hOk, hUμ, hi, hj, hij, hwi, hwj, fun _ _ => rfl, hμi,
    hμj, hwf, ?_⟩
  -- the part of `W` off the new half
  let B : Opens W := ⟨{y | y ∈ U ∧ y ∉ τ' '' R'.core}, U.2.inter H.isPartOn.isOpen⟩
  have hB : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ B, g • x ∈ B := fun g x hx =>
    ⟨hU g x hx.1, H.isPartOn.smul_mem g hx.2⟩
  have hBU := Piece.isEmbedding_codRestrict (Piece.isEmbedding_val B hB) U hU fun y => y.2.1
  let r : W.restrict B hB → V := fun y : B => j ⟨y, y.2.1⟩
  have hr : Piece.IsEmbedding r := hj.comp hBU
  have hcov : (τ₁ '' R'.core)ᶜ = range i ∪ range r := by
    refine Subset.antisymm (fun v hv => ?_) (union_subset ?_ ?_)
    · rcases hV v with h | ⟨(y : U), rfl⟩
      · exact .inl h
      · exact .inr ⟨(⟨y, y.2, (hτ₁j y).not.1 hv⟩ : B), rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact hτ₁i x
    · rintro _ ⟨(y : B), rfl⟩
      exact (hτ₁j ⟨y, y.2.1⟩).not.2 y.2.2
  have hμ'i : Piece.IsPart (μ' ∘ i) := by
    rw [show μ' ∘ i = Subtype.val from funext hμi]
    exact (Piece.isEmbedding_val O hO).isPart
  have hμ'r : Piece.IsPart (μ' ∘ r) := by
    rw [show μ' ∘ r = fun y : B => k₀ (μ y) from funext fun y : B => hμj ⟨y, y.2.1⟩ y.2.2]
    exact Piece.isPartOn_iff_isPart_restrict.1 ((Piece.isPartOn_univ.2 hk.isPart).comp
      (H.isPartOn.mono B.2 hB fun y hy => hy.2) (mapsTo_univ _ _))
  have h3 : Piece.IsPartOn μ' (τ₁ '' R'.core)ᶜ := by
    rw [hcov]
    refine (Piece.isPartOn_range hi.isPart hμ'i).union (Piece.isPartOn_range hr.isPart hμ'r) ?_
    have h4 (x : O) (y : B) (h : μ' (i x) = μ' (r y)) : i x = r y := by
      rw [hμi, show μ' (r y) = k₀ (μ y) from hμj ⟨y, y.2.1⟩ y.2.2] at h
      exact (hij x ⟨y, y.2.1⟩).2 ⟨y.2.2, not_le.1 fun h5 => (hOk x).1 x.2 ⟨_, h5, h.symm⟩, h.symm⟩
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) _ (⟨y, rfl⟩ | ⟨y, rfl⟩) h
    · exact congrArg i (hμ'i.injective h)
    · exact h4 x y h
    · exact (h4 y x h.symm).symm
    · exact congrArg r (hμ'r.injective h)
  have hneck (t : ℝ) (y : N) (ht : 1 / 4 < t) : τ' (R'.neck (t, y)) ∉ τ' '' R'.core := by
    rw [H.isPart_new.injective.mem_set_image]
    exact not_le.2 (ht.trans_eq (R'.isProductEnd.height (t, y) (show 0 < t by linarith)).symm)
  refine ⟨hk.isPart.comp H.isPart_old, hτ₁, hτ₁s, h3, ?_, fun t y ht => ?_, ?_, ?_⟩
  · rw [hcov]
    rintro _ (⟨(x : O), rfl⟩ | ⟨(y : B), rfl⟩) ⟨z, hz, hzx⟩
    · rw [hμi] at hzx
      exact (hOk x).1 x.2 ⟨τ z, H.le_four z, hzx⟩
    · rw [show μ' (r y) = k₀ (μ y) from hμj ⟨y, y.2.1⟩ y.2.2] at hzx
      exact H.mapsTo y.2.2 ⟨z, hz, hk.isPart.injective hzx⟩
  · exact (hμj ⟨τ' (R'.neck (t, y)), hτU _⟩ (hneck t y ht)).trans
      (congrArg k₀ (H.apply_neck t y ht))
  · obtain ⟨T, hT, hTw, hT4⟩ := H.exists_turn_old
    obtain ⟨S, hS, hSr, hST⟩ := Piece.IsEmbedding.exists_comp (Y := P₀)
      (Piece.isEmbedding_codRestrict (Piece.isEmbedding_val B hB)
        ⟨(τ' '' R'.core)ᶜ, H.isPartOn.isOpen⟩ (fun g _ => H.isPartOn.smul_mem g) fun y => y.2.2) T
    have hST := hST H.isPartOn.isPart_restrict.contMDiff hT
    have hμr (y : B) : μ' (r y) = k₀ (μ y) := hμj ⟨y, y.2.1⟩ y.2.2
    let D : Opens V := ⟨(τ₁ '' R'.core)ᶜ, h3.isOpen⟩
    have hD : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ D, g • x ∈ D := fun g _ => h3.smul_mem g
    refine Piece.carriesField_of_cover (X := V.restrict D hD) (F := fun x : D => μ' x)
      (Piece.isEmbedding_codRestrict hi D hD hτ₁i) (Piece.isEmbedding_codRestrict hr D hD
        fun y : B => (hτ₁j ⟨y, y.2.1⟩).not.2 y.2.2) (fun x => (hcov.subset x.2).imp
          (fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩) fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩)
      h3.isPart_restrict.contMDiff (fun n x => ?_) (T := S) (fun n y => ?_) ?_ (fun x => ?_)
      fun y : B => ?_
    · have h4 (F : O → P) (hF : F = Subtype.val) : (mfderiv (𝓡 4) (𝓡 4) F x
          ((P.restrict O hO).frame n x) : EuclideanSpace ℝ (Fin 4)) = P.frame n (F x) := by
        subst hF
        exact (Piece.isEmbedding_val O hO).mfderiv_frame n x
      exact h4 _ (funext hμi)
    · have h4 (F : B → P) (hF : F = k₀ ∘ fun y : B => μ y) : (mfderiv (𝓡 4) (𝓡 4) F y
          ((W.restrict B hB).frame n y) : EuclideanSpace ℝ (Fin 4)) =
            ∑ k, S.matrix y n k • P.frame k (F y) := by
        subst hF
        have h5 : h₀ (μ (Subtype.val (p := (· ∈ B)) y)) < 7 :=
          ((hUμ _).1 (Subtype.prop (p := (· ∈ B)) y).1 (Subtype.prop (p := (· ∈ B)) y).2).trans
            (by norm_num)
        refine (mfderiv_comp_apply (I' := 𝓡 4) y ((hk.isPart.contMDiff _).mdifferentiableAt
          (by simp)) ((H.isPartOn.mono B.2 hB fun y hy => hy.2).isPart_restrict.contMDiff
            y |>.mdifferentiableAt (by simp)) _).trans ?_
        refine (congrArg _ (hST n y)).trans ((map_sum _ _ _).trans ?_)
        exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans
          (congrArg (S.matrix y n k • ·) (hk.mfderiv_frame k h5))
      exact h4 _ (funext hμr)
    · rintro (y : B) ⟨x, hx⟩
      exact hSr y (hT4 _ ((hij x ⟨y, y.2.1⟩).1 (congrArg Subtype.val hx)).2.1)
    · exact (congrArg s (hμi x)).trans (hwi x).symm
    · have h4 : unitI = star (S.left y) * w y * S.left y := (hTw ⟨y, y.2.2⟩).trans
        (congrArg (fun u => star u * w y * u) (hS y).symm)
      exact (congrArg s (hμr y)).trans ((hk.field_eq (((hUμ y).1 y.2.1 y.2.2).trans
        (by norm_num))).trans (h4.trans (congrArg (fun a => star (S.left y) * a * S.left y)
          (hwj ⟨y, y.2.1⟩).symm)))
  · obtain ⟨M, hM, hM1⟩ := H.exists_isCompact
    have h4 : closure (range (k₀ ∘ τ)) ⊆ k₀ '' {x | h₀ x ≤ 4} :=
      closure_minimal (range_subset_iff.2 fun x => ⟨τ x, H.le_four x, rfl⟩)
        (hk.isClosed (by norm_num))
    have h5 : IsCompact (M \ {y | y ∉ τ' '' R'.core ∧ 5 < h₀ (μ y)}) := hM.diff
      ((H.continuous_old.comp_continuousOn
        H.isPartOn.contMDiffOn.continuousOn).isOpen_inter_preimage H.isPartOn.isOpen isOpen_Ioi)
    refine ⟨j '' (Subtype.val (p := (· ∈ U)) ⁻¹' (M \ {y | y ∉ τ' '' R'.core ∧ 5 < h₀ (μ y)})),
      ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 h5).image
        hj.contMDiff.continuous, fun v hv => ?_⟩
    · rw [Subtype.range_coe]
      exact fun y hy => (hUμ y).2 fun h => (not_lt.1 fun h' => hy.2 ⟨h, h'⟩).trans_lt (by norm_num)
    rcases hV v with ⟨(x : O), rfl⟩ | ⟨(y : U), rfl⟩
    · exact .inr ⟨hτ₁i x, fun h => (hOk x).1 x.2 (h4 (hμi x ▸ h))⟩
    by_cases hy : (y : W) ∈ M
    · obtain ⟨h6, h7⟩ : (y : W) ∉ τ' '' R'.core ∧ 5 < h₀ (μ y) := by
        by_contra h
        exact hv ⟨y, ⟨hy, h⟩, rfl⟩
      refine .inr ⟨(hτ₁j y).not.2 h6, fun h => ?_⟩
      rw [hμj y h6] at h
      obtain ⟨z, hz : h₀ z ≤ 4, hzy⟩ := h4 h
      rw [hk.isPart.injective hzy] at hz
      linarith
    · rcases hM1 y hy with ⟨z, hz, hzy⟩ | ⟨h6, h7⟩
      · exact .inl ⟨z, hz, congrArg j (Subtype.ext hzy)⟩
      · refine .inr ⟨(hτ₁j y).not.2 h6, fun h => h7 ?_⟩
        rw [hμj y h6, range_comp] at h
        rwa [hk.isPart.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]

variable {s' : Q → ℍ[ℝ]} {k : P₁ → Q} (hk' : Piece.IsLowPart h₁ s' k) {ι : Q → P}
  (hι : Piece.IsPartOn ι (k '' {x | h₁ x ≤ 4})ᶜ)
  (hιf : ∀ y ∉ k '' {x | h₁ x ≤ 4}, ∀ i, mfderiv (𝓡 4) (𝓡 4) ι y (Q.frame i y) = P.frame i (ι y))
  (hιs : ∀ y ∉ k '' {x | h₁ x ≤ 4}, s (ι y) = s' y)
  (hιk₀ : MapsTo ι (k '' {x | h₁ x ≤ 4})ᶜ (k₀ '' {x | h₀ x ≤ 4})ᶜ)
  (hιk : ∀ x, 4 < h₁ x → ι (k x) = k₀ (μ (l x)))
include hk' hι hιf hιs hιk₀ hιk

/-- **A half in a piece is replaced in its low part.** -/
theorem exists_part [Nonempty N] (hs : Piece.IsField s) :
    ∃ (V : Piece (Fin 2 → ℤˣ) pairTwist) (w' : V → ℍ[ℝ]) (τ₁ : R'.toPiece → V) (μ' : V → P)
      (l' : Q → V), IsRefill s w' (k₀ ∘ τ) τ₁ μ' ∧ Piece.IsField w' ∧ Piece.IsPart l' ∧
      Piece.CarriesField l' s' w' ∧
      (∀ y ∉ k '' {x | h₁ x ≤ 4}, l' y ∉ τ₁ '' R'.core ∧ μ' (l' y) = ι y) ∧
      ∀ x, h₁ x ≤ 4 → l' (k x) ∉ τ₁ '' R'.core → ∃ z, h₀ z ≤ 4 ∧ μ' (l' (k x)) = k₀ z := by
  obtain ⟨V, O, hO, U, hU, i, j, w', τ₁, μ', hOk, hUμ, hi, hj, hij, hwi, hwj, hτ₁, hμi, hμj, hwf,
    h⟩ := H.exists_isRefill hk hs
  let A : Opens Q := ⟨(k '' {x | h₁ x ≤ 4})ᶜ, hι.isOpen⟩
  have hA : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ A, g • x ∈ A := fun g _ => hι.smul_mem g
  let B : Opens P₁ := ⟨{x | h₁ x < 6}, isOpen_lt H.continuous_new continuous_const⟩
  have hB : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ B, g • x ∈ B := fun g x hx => (H.smul_new g x).trans_lt hx
  have hvA := Piece.isEmbedding_val A hA
  have hkB : Piece.IsEmbedding (X := P₁.restrict B hB) (Y := Q) fun x : B => k x :=
    ((Piece.isPartOn_univ.2 hk'.isPart).mono B.2 hB (subset_univ _)).isEmbedding hB fun x hx i =>
      hk'.mfderiv_frame i ((show h₁ x < 6 from hx).trans (by norm_num))
  have hkA (x : P₁) : k x ∈ A ↔ 4 < h₁ x := by
    refine (hk'.isPart.injective.mem_set_image (s := {x | h₁ x ≤ 4})).not.trans ?_
    rw [mem_ofPred_eq, not_le]
  -- the map on both parts
  have h1 : Piece.IsEmbedding (X := Q.restrict A hA) (Y := V)
      fun y : A => i ⟨ι y, (hOk _).2 (hιk₀ y.2)⟩ :=
    hi.comp (Piece.isEmbedding_codRestrict (hι.isEmbedding hA hιf) O hO _)
  have hlU : ∀ x : B, l x ∈ U := fun x => (hUμ _).2 fun h => H.height_lt (by norm_num) x.2 h
  have hlB : Piece.IsPart (X := P₁.restrict B hB) (Y := W) fun x : B => l x :=
    H.isPart.comp (Piece.isEmbedding_val B hB).isPart
  have h2 : Piece.IsPart (X := P₁.restrict B hB) (Y := V) fun x : B => j ⟨l x, hlU x⟩ :=
    hj.isPart.comp (hlB.isPart_codRestrict U hU hlU)
  have h12 (a : A) (b : B) : i ⟨ι a, (hOk _).2 (hιk₀ a.2)⟩ = j ⟨l b, hlU b⟩ ↔ (a : Q) = k b := by
    rw [hij]
    constructor
    · rintro ⟨h3, h4, h5⟩
      obtain ⟨x, hx, hxb⟩ := H.exists_apply_eq h3 h4
      obtain rfl := H.isPart.injective hxb
      exact (hι.injOn ((hkA _).2 hx) a.2 ((hιk _ hx).trans h5)).symm
    · intro hab
      have h3 : 4 < h₁ b := (hkA b).1 (hab ▸ a.2)
      exact ⟨H.notMem h3, (H.height_eq h3).symm ▸ h3, ((hιk b h3).symm.trans (congrArg ι hab.symm))⟩
  have h0 : ∀ y, ∃ v, (∀ a : A, (a : Q) = y → i ⟨ι a, (hOk _).2 (hιk₀ a.2)⟩ = v) ∧
      ∀ b : B, k b = y → j ⟨l b, hlU b⟩ = v := fun y => by
    by_cases hy : y ∈ A
    · exact ⟨i ⟨ι y, (hOk _).2 (hιk₀ hy)⟩, fun a ha => by subst ha; rfl, fun b hb =>
        ((h12 ⟨y, hy⟩ b).2 hb.symm).symm⟩
    · obtain ⟨x, hx : h₁ x ≤ 4, hxy⟩ := not_not.1 hy
      have hx6 : x ∈ B := hx.trans_lt (by norm_num)
      exact ⟨j ⟨l x, hlU ⟨x, hx6⟩⟩, fun a ha => (hy (ha ▸ a.2)).elim, fun b hb => by
        obtain rfl := hk'.isPart.injective (hb.trans hxy.symm)
        rfl⟩
  choose l' hl1 hl2 using h0
  have hlA (a : A) : l' a = i ⟨ι a, (hOk _).2 (hιk₀ a.2)⟩ := (hl1 _ a rfl).symm
  have hlB' (b : B) : l' (k b) = j ⟨l b, hlU b⟩ := (hl2 _ b rfl).symm
  have hAB (y : Q) : y ∈ range (Subtype.val (p := (· ∈ A))) ∨ y ∈ range fun x : B => k x := by
    by_cases hy : y ∈ A
    · exact .inl ⟨⟨y, hy⟩, rfl⟩
    · obtain ⟨x, hx : h₁ x ≤ 4, hxy⟩ := not_not.1 hy
      exact .inr ⟨⟨x, hx.trans_lt (by norm_num)⟩, hxy⟩
  have hlA' : l' ∘ Subtype.val = fun a : A => i ⟨ι a, (hOk _).2 (hιk₀ a.2)⟩ := funext hlA
  have hlB'' : (l' ∘ fun b : B => k b) = j ∘ fun b : B => (⟨l b, hlU b⟩ : U) := funext hlB'
  have h3 : Piece.IsPart l' := by
    have h4 : range (Subtype.val (p := (· ∈ A))) ∪ range (fun x : B => k x) = univ :=
      eq_univ_of_forall hAB
    refine Piece.isPartOn_univ.1 (h4 ▸ (Piece.isPartOn_range hvA.isPart (F := l')
      (hlA' ▸ h1.isPart)).union (Piece.isPartOn_range hkB.isPart (hlB'' ▸ h2)) ?_)
    have h5 (a : A) (b : B) (h : l' a = l' (k b)) : (a : Q) = k b :=
      (h12 a b).1 ((hlA a).symm.trans (h.trans (hlB' b)))
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) _ (⟨y, rfl⟩ | ⟨y, rfl⟩) h
    · exact congrArg Subtype.val (h1.injective ((hlA x).symm.trans (h.trans (hlA y))))
    · exact h5 x y h
    · exact (h5 y x h.symm).symm
    · exact congrArg (fun b : B => k b) (h2.injective ((hlB' x).symm.trans (h.trans (hlB' y))))
  refine ⟨V, w', τ₁, μ', l', h, hwf, h3, ?_, fun y hy => ⟨?_, ?_⟩, fun x hx hxτ => ?_⟩
  · obtain ⟨T, hT, hTw, hT4⟩ := H.exists_turn_new
    obtain ⟨S, hS, hSr, hST⟩ := (Piece.isEmbedding_val B hB).exists_comp (Y := W) T
    have hT' := hj.isTurn_comp (hlB.isPart_codRestrict U hU hlU).contMDiff
      (Piece.isTurn_codRestrict hlB.contMDiff (hST H.isPart.contMDiff hT) U hU hlU)
    refine Piece.carriesField_of_cover hvA hkB hAB h3.contMDiff (fun n a => ?_) (T := S)
      (hlB'' ▸ hT') ?_ (fun a : A => ?_) fun b : B => ?_
    · have h4 (F : A → V) (hF : F = fun a : A => i ⟨ι a, (hOk _).2 (hιk₀ a.2)⟩) :
          (mfderiv (𝓡 4) (𝓡 4) F a ((Q.restrict A hA).frame n a) : EuclideanSpace ℝ (Fin 4)) =
            V.frame n (F a) := by
        subst hF
        exact h1.mfderiv_frame n a
      exact h4 _ hlA'
    · rintro (b : B) ⟨(a : A), ha⟩
      exact hSr b (hT4 b ((hkA b).1 (ha ▸ a.2)))
    · exact (congrArg w' (hlA a)).trans ((hwi _).trans (hιs a a.2))
    · refine (congrArg w' (hlB' b)).trans ((hwj _).trans ((hTw b).trans ?_))
      rw [hk'.field_eq ((show h₁ b < 6 from b.2).trans (by norm_num))]
      exact congrArg (fun u => star u * unitI * u) (hS b).symm
  · rintro ⟨z, hz, hzy⟩
    have hzU : τ' z ∈ U := (hUμ _).2 fun h => (h ⟨z, hz, rfl⟩).elim
    exact ((hij ⟨ι y, (hOk _).2 (hιk₀ hy)⟩ ⟨τ' z, hzU⟩).1 ((hlA ⟨y, hy⟩).symm.trans
      (hzy.symm.trans (hτ₁ z hzU).symm))).1 ⟨z, hz, rfl⟩
  · exact (congrArg μ' (hlA ⟨y, hy⟩)).trans (hμi _)
  · have hx6 : x ∈ B := hx.trans_lt (by norm_num)
    have h4 : l x ∉ τ' '' R'.core := fun ⟨z, hz, hzx⟩ => hxτ ⟨z, hz, by
      rw [← hτ₁ z (hzx ▸ hlU ⟨x, hx6⟩), hlB' ⟨x, hx6⟩]
      exact congrArg j (Subtype.ext hzx)⟩
    refine ⟨μ (l x), not_lt.1 fun h5 => ?_, (congrArg μ' (hlB' ⟨x, hx6⟩)).trans (hμj _ h4)⟩
    obtain ⟨y, hy, hyx⟩ := H.exists_apply_eq h4 h5
    rw [H.isPart.injective hyx] at hy
    exact hy.not_ge hx

end TwistedHalf.IsLowRefill

end FurtherProofs.PropertyP
