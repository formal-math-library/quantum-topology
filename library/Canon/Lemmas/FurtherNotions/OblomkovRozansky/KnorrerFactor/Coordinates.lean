import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerContraction
import Canon.OblomkovRozansky.Convolution

/-!
# Coordinates on the points of three copies

On `𝒳_3` the entries of `Y₂ - Ad_{g₂⁻¹ g₃} Y₃` above the diagonal are coordinates, along which only
`Y₂` moves, and so are the entries of `Ad_{g₁}⁻¹ X` below the diagonal, along which only `X` moves.

## Main definitions

* `FurtherNotions.OblomkovRozansky.moveMiddle`, `FurtherNotions.OblomkovRozansky.moveFirst`: the
  translations.

## Main results

* `FurtherNotions.OblomkovRozansky.isWeightedTranslation_moveMiddle`,
  `FurtherNotions.OblomkovRozansky.isWeightedTranslation_moveFirst`: these are coordinates.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky FurtherTheory

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- The point with `t` added to the entry of `Y₂` at `a`. -/
def moveMiddle (a : Root n 1) (z : ConfigPoint n 3) (t : ℂ) : ConfigPoint n 3 where
  X := z.X
  g := z.g
  Y k := if k = 1 then z.Y 1 + Matrix.single a.row a.col t else z.Y k
  Y_strict k i j h := by
    split_ifs
    · rw [Matrix.add_apply, z.Y_strict 1 i j h, zero_add, Matrix.single_apply_of_ne]
      rintro ⟨rfl, rfl⟩
      exact absurd a.row_lt_col h.not_gt
    · exact z.Y_strict k i j h

/-- The projection to the last two copies turns the translations of `Y₂` into those of `Y₁` on
`𝒳_2`. -/
theorem proj23_moveMiddle (a : Root n 1) (z : ConfigPoint n 3) (t : ℂ) :
    (proj23 n).toFun (moveMiddle a z t) = moveDual a ((proj23 n).toFun z) t :=
  ConfigPoint.ext rfl rfl (funext fun k => by fin_cases k <;> rfl)

/-- An entry of `Y₂ - Ad_{g₂⁻¹ g₃} Y₃` above the diagonal grows at unit speed along the translations
of `Y₂`. -/
theorem isTranslation_moveMiddle (a : Root n 1) : IsTranslation (configRing n 3)
    (fun z => dualEntry a ((proj23 n).toFun z)) (moveMiddle a) where
  mem := (proj23 n).regular _ (isTranslation_dualEntry a).mem
  zero z := ConfigPoint.ext rfl rfl (funext fun k => by
    show (if k = 1 then z.Y 1 + Matrix.single a.row a.col 0 else z.Y k) = z.Y k
    split_ifs with h
    · rw [h, Matrix.single_zero, add_zero]
    · rfl)
  add z t := (congrArg (dualEntry a) (proj23_moveMiddle a z t)).trans
    ((isTranslation_dualEntry a).add _ t)
  affine := by
    refine Algebra.adjoin_mono fun g hg => ⟨Algebra.subset_adjoin hg, ?_⟩
    rcases hg with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
    · exact ⟨0, fun z t => by rw [mul_zero, add_zero]; rfl⟩
    · exact ⟨0, fun z t => by rw [mul_zero, add_zero]; rfl⟩
    · exact ⟨0, fun z t => by rw [mul_zero, add_zero]; rfl⟩
    · refine ⟨if k = 1 then Matrix.single a.row a.col 1 i j else 0, fun z t => ?_⟩
      show (if k = 1 then z.Y 1 + Matrix.single a.row a.col t else z.Y k) i j = _
      split_ifs with h
      · rw [h, Matrix.add_apply, ← smul_eq_mul t, ← Matrix.smul_apply, Matrix.smul_single,
          smul_eq_mul, mul_one]
      · rw [mul_zero, add_zero]

/-- The entries of `Y₂ - Ad_{g₂⁻¹ g₃} Y₃` above the diagonal are coordinates with their
translations, which the torus multiplies by weights. -/
theorem isWeightedTranslation_moveMiddle (a : Root n 1) :
    IsWeightedTranslation (configurationSpace n 3) (fun z => dualEntry a ((proj23 n).toFun z))
      (moveMiddle a)
      fun s => s.2.2.2 ^ 2 * (entryWeight a (restrictStrong _ n (proj23 n).copies s))⁻¹ where
  isTranslation := isTranslation_moveMiddle a
  coordinate_smul s z := by
    rw [(proj23 n).map_smul]
    exact (isWeightedTranslation_dualEntry a).coordinate_smul (restrictStrong _ n _ s) _
  translate_smul s z t := by
    have h := (isWeightedTranslation_dualEntry a).translate_smul
      (restrictStrong _ n (proj23 n).copies s) ((proj23 n).toFun z) t
    refine ConfigPoint.ext rfl rfl (funext fun k => ?_)
    fin_cases k
    · rfl
    · exact congrArg (fun w : ConfigPoint n 2 => w.Y 0) h
    · rfl

/-- The point with `t` added to the entry of `Ad_{g₁}⁻¹ X` opposite to `a`. -/
def moveFirst (a : Root n 1) (z : ConfigPoint n 3) (t : ℂ) : ConfigPoint n 3 :=
  { z with X := (moveEntry a ((proj12 n).toFun z) t).X }

/-- An entry of `Ad_{g₁}⁻¹ X` below the diagonal grows at unit speed along the translations of `X`.
-/
theorem isTranslation_moveFirst (a : Root n 1) : IsTranslation (configRing n 3)
    (fun z => slicedEntry a ((proj12 n).toFun z)) (moveFirst a) where
  mem := (proj12 n).regular _ (slicedMatrix_mem a.col a.row)
  zero z := by
    have h := congrArg (fun w : ConfigPoint n 2 => w.X) (moveEntry_zero a ((proj12 n).toFun z))
    exact ConfigPoint.ext h rfl rfl
  add z t := slicedEntry_moveEntry_self a ((proj12 n).toFun z) t
  affine := by
    set R := Algebra.adjoin ℂ {g | g ∈ configRing n 3 ∧
      ∃ c : ℂ, ∀ z t, g (moveFirst a z t) = g z + t * c}
    have hfix {g : ConfigPoint n 3 → ℂ} (hg : g ∈ configRing n 3)
        (h : ∀ z t, g (moveFirst a z t) = g z) : g ∈ R :=
      Algebra.subset_adjoin ⟨hg, 0, fun z t => by rw [h, mul_zero, add_zero]⟩
    have hpull (b : ConfigPoint n 2 → ℂ) (hb : b ∈ configRing n 2) :
        (fun z : ConfigPoint n 3 => b ((proj12 n).toFun z)) ∈ R := by
      replace hb := configRing_le_affine a hb
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨hx, c, hc⟩ := hx
        exact Algebra.subset_adjoin ⟨(proj12 n).regular x hx, c, fun z => hc _⟩
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    refine Algebra.adjoin_le ?_
    rintro _ (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩)
    · exact hpull _ (X_mem_configRing p.1 p.2)
    · exact hfix (g_mem_configRing p.1 p.2.1 p.2.2) fun _ _ => rfl
    · exact hfix (detInv_mem_configRing k) fun _ _ => rfl
    · exact hfix (Y_mem_configRing p.1 p.2.1 p.2.2) fun _ _ => rfl

/-- The entries of `Ad_{g₁}⁻¹ X` below the diagonal are coordinates with their translations, which
the torus multiplies by weights. -/
theorem isWeightedTranslation_moveFirst (a : Root n 1) :
    IsWeightedTranslation (configurationSpace n 3) (fun z => slicedEntry a ((proj12 n).toFun z))
      (moveFirst a) fun s => entryWeight a (restrictStrong _ n (proj12 n).copies s) where
  isTranslation := isTranslation_moveFirst a
  coordinate_smul s z := by
    rw [(proj12 n).map_smul]
    exact (isWeightedTranslation_slicedEntry a).coordinate_smul (restrictStrong _ n _ s) _
  translate_smul s z t := by
    have h := congrArg (fun w : ConfigPoint n 2 => w.X) (moveEntry_smul a
      (restrictStrong _ n (proj12 n).copies s) ((proj12 n).toFun z) t)
    exact ConfigPoint.ext h rfl rfl

/-! ### The common zeros -/

/-- The point with `Y₂` replaced by the part of `Ad_{g₂⁻¹ g₃} Y₃` above the diagonal. -/
def clearMiddle (z : ConfigPoint n 3) : ConfigPoint n 3 where
  X := z.X
  g := z.g
  Y k := if k = 1 then Matrix.of fun i j => if i < j then
    (((z.g 1)⁻¹ * z.g 2).val * z.Y 2 * (((z.g 1)⁻¹ * z.g 2)⁻¹).val) i j else 0 else z.Y k
  Y_strict k i j h := by
    split_ifs
    · exact if_neg h.not_gt
    · exact z.Y_strict k i j h

/-- A point where `Y₂ - Ad_{g₂⁻¹ g₃} Y₃` vanishes above the diagonal stays the same when `Y₂` is
replaced. -/
theorem clearMiddle_eq_self {z : ConfigPoint n 3}
    (h : ∀ a, dualEntry a ((proj23 n).toFun z) = 0) : clearMiddle z = z := by
  refine ConfigPoint.ext rfl rfl (funext fun k => ?_)
  show (if k = 1 then _ else z.Y k) = z.Y k
  split_ifs with hk
  · subst hk
    ext i j
    show (if i < j then _ else 0) = z.Y 1 i j
    split_ifs with hij
    · exact (sub_eq_zero.1 (h ⟨0, i, j, hij⟩)).symm
    · exact (z.Y_strict 1 i j (not_lt.1 hij)).symm
  · rfl

/-- The point with `X` replaced by the matrix for which `Ad_{g₁}⁻¹ X` loses the entries below the
diagonal. -/
def clearFirst (z : ConfigPoint n 3) : ConfigPoint n 3 :=
  { z with X := (z.g 0).val * (reducedPart ((proj12 n).toFun z)).X * ((z.g 0)⁻¹).val }

/-- A point where `Ad_{g₁}⁻¹ X` vanishes below the diagonal stays the same when `X` is replaced. -/
theorem clearFirst_eq_self {z : ConfigPoint n 3}
    (h : ∀ a, slicedEntry a ((proj12 n).toFun z) = 0) : clearFirst z = z := by
  refine ConfigPoint.ext ?_ rfl rfl
  have e : (reducedPart ((proj12 n).toFun z)).X = slicedMatrix ((proj12 n).toFun z) := by
    ext i j
    show (if j < i then 0 else _) = _
    split_ifs with hij
    · exact (h ⟨0, j, i, hij⟩).symm
    · rfl
  show (z.g 0).val * (reducedPart ((proj12 n).toFun z)).X * ((z.g 0)⁻¹).val = z.X
  rw [e]
  show (z.g 0).val * (((z.g 0)⁻¹).val * z.X * (z.g 0).val) * ((z.g 0)⁻¹).val = z.X
  simp [Matrix.mul_assoc]

end FurtherNotions.OblomkovRozansky
