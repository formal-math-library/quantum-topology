/-
Maps which are given on disjoint open parts of a piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SigmaField

/-!
# Maps of disjoint parts

## Main results

* `FurtherProofs.PropertyP.Piece.exists_map_of_disjoint`: maps of disjoint open parts are put
  together.
* `FurtherProofs.PropertyP.Piece.exists_map_of_levels`: the parts of a piece without two levels.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {W Y : Piece G q} {A : Type*} {O : A → Opens W}
  {hO : ∀ a (g : G), ∀ x ∈ O a, g • x ∈ O a} {φ : ∀ a, W.restrict (O a) (hO a) → Y}
  {s : W → ℍ[ℝ]} {s' : Y → ℍ[ℝ]}

/-- **Maps of disjoint open parts** are put together. -/
theorem exists_map_of_disjoint (hOd : ∀ a b x, x ∈ O a → x ∈ O b → a = b) {U : Opens W}
    (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hUO : ∀ x, x ∈ U ↔ ∃ a, x ∈ O a)
    (hφ : ∀ a, IsPart (φ a)) (hφd : ∀ a b x y, φ a x = φ b y → a = b)
    (hs : ∀ a, CarriesField (φ a) (fun x : O a => s x) s') :
    ∃ m : W.restrict U hU → Y, IsPart m ∧ CarriesField m (fun x : U => s x) s' ∧
      ∀ a x (h : x ∈ O a) (h' : x ∈ U), m ⟨x, h'⟩ = φ a ⟨x, h⟩ := by
  let j (a : A) (x : W.restrict (O a) (hO a)) : W.restrict U hU := ⟨x.1, (hUO _).2 ⟨a, x.2⟩⟩
  have hj : ∀ a, IsEmbedding (j a) := fun a =>
    isEmbedding_codRestrict (isEmbedding_val (O a) (hO a)) U hU fun x => (hUO _).2 ⟨a, x.2⟩
  have hb : Bijective fun p : Σ a, W.restrict (O a) (hO a) => j p.1 p.2 := by
    refine ⟨?_, fun ⟨x, hx⟩ => ?_⟩
    · rintro ⟨a, x, hx⟩ ⟨b, y, hy⟩ h
      obtain rfl : x = y := congrArg Subtype.val h
      obtain rfl := hOd a b x hx hy
      rfl
    · obtain ⟨a, ha⟩ := (hUO x).1 hx
      exact ⟨⟨a, x, ha⟩, rfl⟩
  have h1 : ∀ a x, sigmaElim hb φ (j a x) = φ a x := sigmaElim_apply hb φ
  have h2 : ∀ a, (fun x => sigmaElim hb φ (j a x)) = φ a := fun a => funext (h1 a)
  refine ⟨sigmaElim hb φ, isPart_of_sigma hj hb ?_ fun a => by rw [h2]; exact hφ a,
    carriesField_of_sigma hj hb (fun a => by rw [h2]; exact hφ a) fun a => by
      rw [h2]; exact hs a, fun a x h h' => h1 a ⟨x, h⟩⟩
  intro x y hxy
  obtain ⟨⟨a, x⟩, rfl⟩ := hb.2 x
  obtain ⟨⟨b, y⟩, rfl⟩ := hb.2 y
  have h3 := (h1 a x).symm.trans (hxy.trans (h1 b y))
  obtain rfl := hφd a b x y h3
  rw [(hφ a).injective h3]

/-- **Maps of the parts before, between and after two times** are put together. -/
theorem exists_map_of_levels {t : W → ℝ} {α β : ℝ} {O₀ O₁ O₂ U : Opens W}
    {h₀ : ∀ (g : G), ∀ x ∈ O₀, g • x ∈ O₀} {h₁ : ∀ (g : G), ∀ x ∈ O₁, g • x ∈ O₁}
    {h₂ : ∀ (g : G), ∀ x ∈ O₂, g • x ∈ O₂} (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hαβ : α < β)
    (hO₀ : ∀ x, x ∈ O₀ ↔ t x < α) (hO₁ : ∀ x, x ∈ O₁ ↔ α < t x ∧ t x < β)
    (hO₂ : ∀ x, x ∈ O₂ ↔ β < t x) (hOU : ∀ x, x ∈ U ↔ t x ≠ α ∧ t x ≠ β)
    {φ₀ : W.restrict O₀ h₀ → Y} {φ₁ : W.restrict O₁ h₁ → Y} {φ₂ : W.restrict O₂ h₂ → Y}
    (hφ₀ : IsPart φ₀) (hφ₁ : IsPart φ₁) (hφ₂ : IsPart φ₂)
    (h01 : ∀ x y, φ₀ x ≠ φ₁ y) (h02 : ∀ x y, φ₀ x ≠ φ₂ y) (h12 : ∀ x y, φ₁ x ≠ φ₂ y)
    (hs₀ : CarriesField φ₀ (fun x : O₀ => s x) s') (hs₁ : CarriesField φ₁ (fun x : O₁ => s x) s')
    (hs₂ : CarriesField φ₂ (fun x : O₂ => s x) s') :
    ∃ m : W.restrict U hU → Y, IsPart m ∧ CarriesField m (fun x : U => s x) s' ∧
      (∀ x (h : x ∈ O₀) (h' : x ∈ U), m ⟨x, h'⟩ = φ₀ ⟨x, h⟩) ∧
      (∀ x (h : x ∈ O₁) (h' : x ∈ U), m ⟨x, h'⟩ = φ₁ ⟨x, h⟩) ∧
      ∀ x (h : x ∈ O₂) (h' : x ∈ U), m ⟨x, h'⟩ = φ₂ ⟨x, h⟩ := by
  let O : Fin 3 → Opens W
    | 0 => O₀
    | 1 => O₁
    | 2 => O₂
  have hO : ∀ a (g : G), ∀ x ∈ O a, g • x ∈ O a
    | 0 => h₀
    | 1 => h₁
    | 2 => h₂
  let φ : ∀ a, W.restrict (O a) (hO a) → Y
    | 0 => φ₀
    | 1 => φ₁
    | 2 => φ₂
  have hOd : ∀ a b x, x ∈ O a → x ∈ O b → a = b := fun a b x ha hb => by
    have h1 : ∀ a, x ∈ O a → a = if t x < α then 0 else if t x < β then 1 else 2 := by
      intro a ha
      match a, ha with
      | 0, ha => exact (if_pos ((hO₀ x).1 ha)).symm
      | 1, ha => rw [if_neg (not_lt.2 ((hO₁ x).1 ha).1.le), if_pos ((hO₁ x).1 ha).2]
      | 2, ha =>
        have h1 := (hO₂ x).1 ha
        rw [if_neg (by linarith), if_neg (by linarith)]
    exact (h1 a ha).trans (h1 b hb).symm
  have hUO : ∀ x, x ∈ U ↔ ∃ a, x ∈ O a := fun x => by
    rw [hOU]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h1 with h3 | h3
      · exact ⟨0, (hO₀ x).2 h3⟩
      rcases lt_or_gt_of_ne h2 with h4 | h4
      exacts [⟨1, (hO₁ x).2 ⟨h3, h4⟩⟩, ⟨2, (hO₂ x).2 h4⟩]
    · rintro ⟨a, ha⟩
      match a, ha with
      | 0, ha =>
        have h1 := (hO₀ x).1 ha
        exact ⟨h1.ne, (h1.trans hαβ).ne⟩
      | 1, ha => exact ⟨((hO₁ x).1 ha).1.ne', ((hO₁ x).1 ha).2.ne⟩
      | 2, ha =>
        have h1 := (hO₂ x).1 ha
        exact ⟨(hαβ.trans h1).ne', h1.ne'⟩
  have hφ : ∀ a, IsPart (φ a)
    | 0 => hφ₀
    | 1 => hφ₁
    | 2 => hφ₂
  have hs : ∀ a, CarriesField (φ a) (fun x : O a => s x) s'
    | 0 => hs₀
    | 1 => hs₁
    | 2 => hs₂
  have hφd : ∀ a b x y, φ a x = φ b y → a = b
    | 0, 0, _, _, _ | 1, 1, _, _, _ | 2, 2, _, _, _ => rfl
    | 0, 1, x, y, h => (h01 x y h).elim
    | 1, 0, x, y, h => (h01 y x h.symm).elim
    | 0, 2, x, y, h => (h02 x y h).elim
    | 2, 0, x, y, h => (h02 y x h.symm).elim
    | 1, 2, x, y, h => (h12 x y h).elim
    | 2, 1, x, y, h => (h12 y x h.symm).elim
  obtain ⟨m, hm, hms, h⟩ := exists_map_of_disjoint hOd hU hUO hφ hφd hs
  exact ⟨m, hm, hms, h 0, h 1, h 2⟩

end FurtherProofs.PropertyP.Piece
