/-
Bigraded complexes with commuting square-zero endomorphisms.
-/
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Diagonals of a complex with a square-zero endomorphism

Let a bigraded module carry a differential `d` of bidegree `(1, 0)` and an endomorphism `Y` of
bidegree `(0, -2)` that commutes with `d`, squares to zero and has no kernel beyond its image.
The model is the Khovanov bracket of a diagram, with `Y` the multiplication by `x` at a marked
arc; the kernel of `Y` is then a copy of the reduced complex.  If the complex is exact off the
diagonals `A` and `A + 2` of `j - 2 * i`, its subcomplex `ker Y` is exact off `A`, and conversely.

The second half treats a complex that is the cone of a map from a part `C` to a subcomplex `B`,
with a second such endomorphism `Z`.  In the model the map is the saddle at a crossing at which
either every edge of the cube merges or every edge splits, and the kernel of `Y` is then exact
wherever that of one of the two parts is.

## Main results

* `Khovanov.SquareZero.exact_ker_of_exact`, `Khovanov.SquareZero.exact_of_exact_ker`;
* `Khovanov.SquareZero.exact_ker_of_merge`, `Khovanov.SquareZero.exact_ker_of_split`.
-/

namespace Khovanov.SquareZero

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : ℤ → ℤ → Submodule R M} {d Y : M →ₗ[R] M}

/-- The part below the diagonal: an obstruction class in the kernel of a square-zero
endomorphism would give one of the same diagonal one height lower. -/
theorem exact_ker_of_exact_of_lt (hd : ∀ i j, ∀ x ∈ P i j, d x ∈ P (i + 1) j)
    (hdd : ∀ i j, ∀ x ∈ P i j, d (d x) = 0)
    (hY : ∀ i j, ∀ x ∈ P i j, Y x ∈ P i (j - 2)) (hYd : ∀ i j, ∀ x ∈ P i j, d (Y x) = Y (d x))
    (hYY : ∀ i j, ∀ x ∈ P i j, Y (Y x) = 0)
    (hker : ∀ i j, ∀ x ∈ P i j, Y x = 0 → ∃ e ∈ P i (j + 2), Y e = x)
    (hlow : ∀ i j, i < 0 → P i j = ⊥) {A : ℤ}
    (hex : ∀ i j : ℤ, j - 2 * i ≠ A → j - 2 * i ≠ A + 2 →
      ∀ x ∈ P i j, d x = 0 → ∃ y ∈ P (i - 1) j, d y = x) :
    ∀ (n : ℕ) (i j : ℤ), i < n → j - 2 * i < A → ∀ x ∈ P i j, Y x = 0 → d x = 0 →
      ∃ y ∈ P (i - 1) j, Y y = 0 ∧ d y = x := by
  intro n
  induction n with
  | zero =>
    intro i j hi _ x hx _ _
    rw [hlow i j (by omega), Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, map_zero _, by rw [map_zero, hx]⟩
  | succ n ih =>
    intro i j hi hlt x hx hYx hdx
    obtain ⟨y, hy, hy'⟩ := hex i j (by omega) (by omega) x hx hdx
    obtain ⟨z, hz, hYz, hdz⟩ := ih (i - 1) (j - 2) (by push_cast at hi; omega) (by omega) (Y y)
      (hY _ _ y hy) (hYY _ _ y hy) (by rw [hYd _ _ y hy, hy', hYx])
    obtain ⟨e, he, he'⟩ := hker _ _ z hz hYz
    rw [sub_add_cancel] at he
    refine ⟨y - d e, sub_mem hy ?_, ?_, ?_⟩
    · simpa using hd _ _ e he
    · rw [map_sub, ← hYd _ _ e he, he', hdz, sub_self]
    · rw [map_sub, hy', hdd _ _ e he, sub_zero]

/-- The part above the diagonal: an obstruction class in the kernel of a square-zero
endomorphism would give one of the same diagonal one height higher. -/
theorem exact_ker_of_exact_of_gt (hd : ∀ i j, ∀ x ∈ P i j, d x ∈ P (i + 1) j)
    (hdd : ∀ i j, ∀ x ∈ P i j, d (d x) = 0)
    (hY : ∀ i j, ∀ x ∈ P i j, Y x ∈ P i (j - 2)) (hYd : ∀ i j, ∀ x ∈ P i j, d (Y x) = Y (d x))
    (hYY : ∀ i j, ∀ x ∈ P i j, Y (Y x) = 0)
    (hker : ∀ i j, ∀ x ∈ P i j, Y x = 0 → ∃ e ∈ P i (j + 2), Y e = x)
    {N : ℤ} (hhigh : ∀ i j, N < i → P i j = ⊥) {A : ℤ}
    (hex : ∀ i j : ℤ, j - 2 * i ≠ A → j - 2 * i ≠ A + 2 →
      ∀ x ∈ P i j, d x = 0 → ∃ y ∈ P (i - 1) j, d y = x) :
    ∀ (n : ℕ) (i j : ℤ), N < i + n → A < j - 2 * i → ∀ x ∈ P i j, Y x = 0 → d x = 0 →
      ∃ y ∈ P (i - 1) j, Y y = 0 ∧ d y = x := by
  intro n
  induction n with
  | zero =>
    intro i j hi _ x hx _ _
    rw [hhigh i j (by omega), Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, map_zero _, by rw [map_zero, hx]⟩
  | succ n ih =>
    intro i j hi hgt x hx hYx hdx
    obtain ⟨e, he, he'⟩ := hker _ _ x hx hYx
    obtain ⟨k, hk, hYk, hdk⟩ := ih (i + 1) (j + 2) (by push_cast at hi; omega) (by omega) (d e)
      (hd _ _ e he) (by rw [← hYd _ _ e he, he', hdx]) (hdd _ _ e he)
    rw [add_sub_cancel_right] at hk
    obtain ⟨y, hy, hy'⟩ := hex i (j + 2) (by omega) (by omega) (e - k) (sub_mem he hk)
      (by rw [map_sub, hdk, sub_self])
    refine ⟨Y y, ?_, hYY _ _ y hy, ?_⟩
    · simpa using hY _ _ y hy
    · rw [hYd _ _ y hy, hy', map_sub, hYk, sub_zero, he']

/-- **One diagonal in the kernel.**  A bounded bigraded complex that is exact off the diagonals
`A` and `A + 2` has the kernel of a square-zero endomorphism, with no kernel beyond its image,
exact off the diagonal `A`. -/
theorem exact_ker_of_exact (hd : ∀ i j, ∀ x ∈ P i j, d x ∈ P (i + 1) j)
    (hdd : ∀ i j, ∀ x ∈ P i j, d (d x) = 0)
    (hY : ∀ i j, ∀ x ∈ P i j, Y x ∈ P i (j - 2)) (hYd : ∀ i j, ∀ x ∈ P i j, d (Y x) = Y (d x))
    (hYY : ∀ i j, ∀ x ∈ P i j, Y (Y x) = 0)
    (hker : ∀ i j, ∀ x ∈ P i j, Y x = 0 → ∃ e ∈ P i (j + 2), Y e = x)
    (hlow : ∀ i j, i < 0 → P i j = ⊥) {N : ℤ} (hhigh : ∀ i j, N < i → P i j = ⊥) {A : ℤ}
    (hex : ∀ i j : ℤ, j - 2 * i ≠ A → j - 2 * i ≠ A + 2 →
      ∀ x ∈ P i j, d x = 0 → ∃ y ∈ P (i - 1) j, d y = x)
    (i j : ℤ) (hij : j - 2 * i ≠ A) (x : M) (hx : x ∈ P i j) (hYx : Y x = 0) (hdx : d x = 0) :
    ∃ y ∈ P (i - 1) j, Y y = 0 ∧ d y = x := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact exact_ker_of_exact_of_lt hd hdd hY hYd hYY hker hlow hex (i.toNat + 1) i j (by omega) h
      x hx hYx hdx
  · exact exact_ker_of_exact_of_gt hd hdd hY hYd hYY hker hhigh hex (N - i + 1).toNat i j
      (by omega) h x hx hYx hdx

/-- **Two diagonals from one.**  If the kernel of a square-zero endomorphism, with no kernel
beyond its image, is exact off the diagonal `A`, the whole complex is exact off `A` and
`A + 2`. -/
theorem exact_of_exact_ker (hd : ∀ i j, ∀ x ∈ P i j, d x ∈ P (i + 1) j)
    (hdd : ∀ i j, ∀ x ∈ P i j, d (d x) = 0)
    (hY : ∀ i j, ∀ x ∈ P i j, Y x ∈ P i (j - 2)) (hYd : ∀ i j, ∀ x ∈ P i j, d (Y x) = Y (d x))
    (hYY : ∀ i j, ∀ x ∈ P i j, Y (Y x) = 0)
    (hker : ∀ i j, ∀ x ∈ P i j, Y x = 0 → ∃ e ∈ P i (j + 2), Y e = x) {A : ℤ}
    (hex : ∀ i j : ℤ, j - 2 * i ≠ A → ∀ x ∈ P i j, Y x = 0 → d x = 0 →
      ∃ y ∈ P (i - 1) j, Y y = 0 ∧ d y = x)
    (i j : ℤ) (h₁ : j - 2 * i ≠ A) (h₂ : j - 2 * i ≠ A + 2) (x : M) (hx : x ∈ P i j)
    (hdx : d x = 0) : ∃ y ∈ P (i - 1) j, d y = x := by
  obtain ⟨z, hz, hYz, hdz⟩ := hex i (j - 2) (by omega) (Y x) (hY _ _ x hx) (hYY _ _ x hx)
    (by rw [hYd _ _ x hx, hdx, map_zero])
  obtain ⟨e, he, he'⟩ := hker _ _ z hz hYz
  rw [sub_add_cancel] at he
  have hde : d e ∈ P i j := by simpa using hd _ _ e he
  obtain ⟨w, hw, -, hdw⟩ := hex i j h₁ (x - d e) (sub_mem hx hde)
    (by rw [map_sub, ← hYd _ _ e he, he', hdz, sub_self])
    (by rw [map_sub, hdx, hdd _ _ e he, sub_zero])
  exact ⟨w + e, add_mem hw he, by rw [map_add, hdw, sub_add_cancel]⟩

section Cone

/-- If two projections add up to the identity and the first commutes with a linear map, so does
the second. -/
theorem comm_of_add_eq {π₀ π₁ F : M →ₗ[R] M} (hsum : ∀ x, π₀ x + π₁ x = x)
    (hF : ∀ x, π₀ (F x) = F (π₀ x)) (x : M) : π₁ (F x) = F (π₁ x) := by
  have h : π₀ (F x) + π₁ (F x) = π₀ (F x) + F (π₁ x) := by
    rw [hsum (F x), hF, ← map_add, hsum x]
  exact add_left_cancel h

variable {C B : Submodule R M} {π₀ π₁ Z : M →ₗ[R] M}

/-- **The cone of a merge.**  The complex is `C` followed by its subcomplex `B`; on `B` the two
endomorphisms agree, and on the kernel of `Y` the part of `d` from `C` to `B` is onto, with
kernel the image of `Z`.  Then the kernel of `Y` is exact in the bidegree `(i, j)` as soon as the
kernel of `Y` on `B` is exact in `(i + 1, j + 2)`. -/
theorem exact_ker_of_merge (hd : ∀ i j, ∀ x ∈ P i j, d x ∈ P (i + 1) j)
    (hdd : ∀ i j, ∀ x ∈ P i j, d (d x) = 0)
    (hsum : ∀ x, π₀ x + π₁ x = x) (h₀ : ∀ x, π₀ x ∈ C) (h₁ : ∀ x, π₁ x ∈ B)
    (hB₀ : ∀ x ∈ B, π₀ x = 0) (hdB : ∀ x ∈ B, d x ∈ B)
    (hπ : ∀ i j, ∀ x ∈ P i j, π₀ x ∈ P i j)
    (hYd : ∀ i j, ∀ x ∈ P i j, d (Y x) = Y (d x))
    (hYπ : ∀ x, π₀ (Y x) = Y (π₀ x))
    (hZ : ∀ i j, ∀ x ∈ P i j, Z x ∈ P i (j - 2)) (hZd : ∀ i j, ∀ x ∈ P i j, d (Z x) = Z (d x))
    (hZπ : ∀ x, π₀ (Z x) = Z (π₀ x)) (hYZ : ∀ x, Y (Z x) = Z (Y x))
    (hB : ∀ x ∈ B, Z x = Y x)
    (hsurj : ∀ i j, ∀ b ∈ B, b ∈ P (i + 1) j → Y b = 0 →
      ∃ z ∈ C, z ∈ P i j ∧ Y z = 0 ∧ π₁ (d z) = b)
    (hkerσ : ∀ i j, ∀ u ∈ C, u ∈ P i j → Y u = 0 → π₁ (d u) = 0 →
      ∃ g ∈ C, g ∈ P i (j + 2) ∧ Y g = 0 ∧ Z g = u)
    (hZZ : ∀ i j, ∀ x ∈ P i j, Z (Z x) = 0)
    (hσ : ∀ i j, ∀ u ∈ C, u ∈ P i j → Y u = 0 → Z u = 0 → π₁ (d u) = 0)
    {i j : ℤ}
    (hex : ∀ b ∈ B, b ∈ P (i + 1) (j + 2) → Y b = 0 → d b = 0 →
      ∃ y ∈ B, y ∈ P i (j + 2) ∧ Y y = 0 ∧ d y = b)
    {f : M} (hf : f ∈ P i j) (hYf : Y f = 0) (hdf : d f = 0) :
    ∃ y ∈ P (i - 1) j, Y y = 0 ∧ d y = f := by
  -- kill the part in `B`
  have hπ₁ : ∀ i j, ∀ x ∈ P i j, π₁ x ∈ P i j := fun i j x hx => by
    have := sub_mem hx (hπ i j x hx)
    rwa [sub_eq_of_eq_add' (hsum x).symm] at this
  have hπ₁Y : ∀ x, π₁ (Y x) = Y (π₁ x) := comm_of_add_eq hsum hYπ
  have hπ₁Z : ∀ x, π₁ (Z x) = Z (π₁ x) := comm_of_add_eq hsum hZπ
  obtain ⟨z, hzC, hz, hYz, hdz⟩ := hsurj (i - 1) j (π₁ f) (h₁ f)
    (by simpa using hπ₁ _ _ f hf) (by rw [← hπ₁Y, hYf, map_zero])
  set u := f - d z with hu_def
  have hu : u ∈ P i j := sub_mem hf (by simpa using hd _ _ z hz)
  have hu₁ : π₁ u = 0 := by rw [hu_def, map_sub, hdz, sub_self]
  have huC : u ∈ C := by
    have := h₀ u
    rwa [show π₀ u = u by simpa [hu₁] using hsum u] at this
  have hYu : Y u = 0 := by rw [hu_def, map_sub, hYf, ← hYd _ _ z hz, hYz, map_zero, sub_self]
  have hdu : d u = 0 := by rw [hu_def, map_sub, hdf, hdd _ _ z hz, sub_self]
  -- what is left is the image of `Z`
  obtain ⟨g, hgC, hg, hYg, hZg⟩ := hkerσ i j u huC hu hYu (by rw [hdu, map_zero])
  have hdg := hd _ _ g hg
  set k := π₀ (d g) with hk_def
  set b := π₁ (d g) with hb_def
  have hYk : Y k = 0 := by rw [hk_def, ← hYπ, ← hYd _ _ g hg, hYg, map_zero, map_zero]
  have hZk : Z k = 0 := by rw [hk_def, ← hZπ, ← hZd _ _ g hg, hZg, hdu, map_zero]
  have hYb : Y b = 0 := by rw [hb_def, ← hπ₁Y, ← hYd _ _ g hg, hYg, map_zero, map_zero]
  have hdb : d b = 0 := by
    have hk0 : π₁ (d k) = 0 := hσ _ _ k (h₀ _) (hπ _ _ _ hdg) hYk hZk
    have h2 := congrArg π₁ (hdd _ _ g hg)
    rw [← hsum (d g), map_add, map_add, map_zero, ← hk_def, ← hb_def, hk0, zero_add] at h2
    rwa [show π₁ (d b) = d b by
      simpa [hB₀ _ (hdB b (h₁ _))] using hsum (d b)] at h2
  obtain ⟨y, hyB, hy, hYy, hdy⟩ := hex b (h₁ _) (hπ₁ _ _ _ hdg) hYb hdb
  obtain ⟨w, hwC, hw, hYw, hdw⟩ := hsurj (i - 1) (j + 2) y hyB (by simpa using hy) hYy
  set w' := π₀ (d w) with hw'_def
  have hdw' : d w = w' + y := by rw [← hdw, hw'_def, hsum]
  have hdwP : d w ∈ P i (j + 2) := by simpa using hd _ _ w hw
  have hw'P : w' ∈ P i (j + 2) := hπ _ _ _ hdwP
  have hYw' : Y w' = 0 := by rw [hw'_def, ← hYπ, ← hYd _ _ w hw, hYw, map_zero, map_zero]
  have hsum' : π₁ (d (w' + g)) = 0 := by
    have h2 := congrArg π₁ (hdd _ _ w hw)
    rw [hdw', map_add, map_add, map_zero, hdy,
      show π₁ b = b by simpa [hB₀ b (h₁ _)] using hsum b] at h2
    rw [map_add, map_add, ← hb_def]
    exact h2
  obtain ⟨g', -, hg', -, hZg'⟩ := hkerσ i (j + 2) (w' + g) (add_mem (h₀ _) hgC)
    (add_mem hw'P hg) (by rw [map_add, hYw', hYg, add_zero]) hsum'
  have hZ0 : Z w' + Z g = 0 := by rw [← map_add, ← hZg', hZZ _ _ g' hg']
  have hkey : d (Z w) = -u := by
    rw [hZd _ _ w hw, hdw', map_add, hB y hyB, hYy, add_zero, ← hZg, eq_neg_iff_add_eq_zero, hZ0]
  refine ⟨z - Z w, sub_mem hz ?_, ?_, ?_⟩
  · simpa using hZ _ _ w hw
  · rw [map_sub, hYz, hYZ, hYw, map_zero, sub_self]
  · rw [map_sub, hkey, sub_neg_eq_add, hu_def, add_sub_cancel]

/-- **The cone of a split.**  The complex is `C` followed by its subcomplex `B`; on `C` the two
endomorphisms agree, and on the kernel of `Y` the part of `d` from `C` to `B` is one-to-one, with
image the kernel of `Z`, which is the image of `Z`.  Then the kernel of `Y` is exact in the
bidegree `(i, j)` as soon as the kernel of `Y` on `C`, with the part of `d` from `C` to itself,
is exact in `(i - 1, j - 2)`. -/
theorem exact_ker_of_split (hd : ∀ i j, ∀ x ∈ P i j, d x ∈ P (i + 1) j)
    (hdd : ∀ i j, ∀ x ∈ P i j, d (d x) = 0)
    (hsum : ∀ x, π₀ x + π₁ x = x) (h₀ : ∀ x, π₀ x ∈ C) (h₁ : ∀ x, π₁ x ∈ B)
    (hB₀ : ∀ x ∈ B, π₀ x = 0) (hdB : ∀ x ∈ B, d x ∈ B)
    (hπ : ∀ i j, ∀ x ∈ P i j, π₀ x ∈ P i j)
    (hYd : ∀ i j, ∀ x ∈ P i j, d (Y x) = Y (d x))
    (hYπ : ∀ x, π₀ (Y x) = Y (π₀ x))
    (hZ : ∀ i j, ∀ x ∈ P i j, Z x ∈ P i (j - 2)) (hZd : ∀ i j, ∀ x ∈ P i j, d (Z x) = Z (d x))
    (hZπ : ∀ x, π₀ (Z x) = Z (π₀ x)) (hYZ : ∀ x, Y (Z x) = Z (Y x))
    (hC : ∀ x ∈ C, Z x = Y x) (hZZ : ∀ i j, ∀ x ∈ P i j, Z (Z x) = 0)
    (hinj : ∀ i j, ∀ u ∈ C, u ∈ P i j → Y u = 0 → π₁ (d u) = 0 → u = 0)
    (hsurj : ∀ i j, ∀ b ∈ B, b ∈ P (i + 1) j → Y b = 0 → Z b = 0 →
      ∃ z ∈ C, z ∈ P i j ∧ Y z = 0 ∧ π₁ (d z) = b)
    (hlift : ∀ i j, ∀ u ∈ C, u ∈ P i j → Y u = 0 →
      ∃ e ∈ B, e ∈ P (i + 1) (j + 2) ∧ Y e = 0 ∧ Z e = π₁ (d u))
    {i j : ℤ}
    (hex : ∀ h ∈ C, h ∈ P (i - 1) (j - 2) → Y h = 0 → π₀ (d h) = 0 →
      ∃ g ∈ C, g ∈ P (i - 1 - 1) (j - 2) ∧ Y g = 0 ∧ π₀ (d g) = h)
    {f : M} (hf : f ∈ P i j) (hYf : Y f = 0) (hdf : d f = 0) :
    ∃ y ∈ P (i - 1) j, Y y = 0 ∧ d y = f := by
  have hπ₁ : ∀ i j, ∀ x ∈ P i j, π₁ x ∈ P i j := fun i j x hx => by
    have := sub_mem hx (hπ i j x hx)
    rwa [sub_eq_of_eq_add' (hsum x).symm] at this
  have hπ₁Y : ∀ x, π₁ (Y x) = Y (π₁ x) := comm_of_add_eq hsum hYπ
  have hπ₁Z : ∀ x, π₁ (Z x) = Z (π₁ x) := comm_of_add_eq hsum hZπ
  have hπ₁B : ∀ x ∈ B, π₁ x = x := fun x hx => by simpa [hB₀ x hx] using hsum x
  -- `Z f` comes from a cycle of `C`
  have hZf₀ : π₀ (Z f) = 0 := by rw [hZπ, hC _ (h₀ f), ← hYπ, hYf, map_zero]
  have hZf₁ : π₁ (Z f) = Z f := by simpa [hZf₀] using hsum (Z f)
  have hYZf : Y (Z f) = 0 := by rw [hYZ, hYf, map_zero]
  obtain ⟨h, hhC, hh, hYh, hdh⟩ := hsurj (i - 1) (j - 2) (Z f) (hZf₁ ▸ h₁ _)
    (by simpa using hZ _ _ f hf) hYZf (hZZ _ _ f hf)
  have hdh₀ : π₀ (d h) = 0 := by
    refine hinj _ _ _ (h₀ _) (hπ _ _ _ (hd _ _ h hh)) ?_ ?_
    · rw [← hYπ, ← hYd _ _ h hh, hYh, map_zero, map_zero]
    · have h2 := congrArg π₁ (hdd _ _ h hh)
      rw [← hsum (d h), map_add, map_add, map_zero, hdh, hZd _ _ f hf, hdf] at h2
      simpa using h2
  obtain ⟨g, hgC, hg, hYg, hdg⟩ := hex h hhC hh hYh hdh₀
  obtain ⟨e, heB, he, hYe, hZe⟩ := hlift (i - 1 - 1) (j - 2) g hgC hg hYg
  rw [sub_add_cancel, sub_add_cancel] at he
  have hZde : Z (d e) = -Z f := by
    rw [← hZd _ _ e he, hZe, eq_neg_iff_add_eq_zero]
    have h2 := congrArg π₁ (hdd _ _ g hg)
    rw [← hsum (d g), map_add, map_add, map_zero, hdg, hdh,
      hπ₁B _ (hdB _ (h₁ _))] at h2
    rwa [add_comm] at h2
  -- a cycle with no component outside the image of the saddle
  set f' := f + d e with hf'_def
  have hde : d e ∈ P i j := by simpa using hd _ _ e he
  have hf' : f' ∈ P i j := add_mem hf hde
  have hYf' : Y f' = 0 := by rw [hf'_def, map_add, hYf, ← hYd _ _ e he, hYe, map_zero, add_zero]
  have hZf' : Z f' = 0 := by rw [hf'_def, map_add, hZde, add_neg_cancel]
  obtain ⟨g', hg'C, hg', hYg', hdg'⟩ := hsurj (i - 1) j (π₁ f') (h₁ _)
    (by simpa using hπ₁ _ _ f' hf') (by rw [← hπ₁Y, hYf', map_zero])
    (by rw [← hπ₁Z, hZf', map_zero])
  set u := f' - d g' with hu_def
  have hu : u ∈ P i j := sub_mem hf' (by simpa using hd _ _ g' hg')
  have hu₁ : π₁ u = 0 := by rw [hu_def, map_sub, hdg', sub_self]
  have huC : u ∈ C := by
    have := h₀ u
    rwa [show π₀ u = u by simpa [hu₁] using hsum u] at this
  have hdu : d u = 0 := by
    rw [hu_def, hf'_def, map_sub, map_add, hdf, hdd _ _ e he, hdd _ _ g' hg', add_zero, sub_zero]
  have hu0 : u = 0 := hinj i j u huC hu
    (by rw [hu_def, map_sub, hYf', ← hYd _ _ g' hg', hYg', map_zero, sub_zero])
    (by rw [hdu, map_zero])
  refine ⟨g' - e, sub_mem hg' he, by rw [map_sub, hYg', hYe, sub_zero], ?_⟩
  rw [map_sub, ← sub_eq_zero.1 hu0, hf'_def, add_sub_cancel_right]

end Cone

end Khovanov.SquareZero
