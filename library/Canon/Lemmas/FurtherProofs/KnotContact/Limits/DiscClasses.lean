/-
The classes of the discs of a sequence and of a limit.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Maps

/-!
# The classes of discs in a limit

The discs of a sequence of classes have the word and the exponent of these, and the discs of the
limit are, after a scaling, discs that are counted, with their word and exponent.

## Main results

* `KnotContact.DiscKind.HasDiscs.exists_hasClasses`: the discs of a sequence.
* `KnotContact.DiscKind.IsRealised.exists_disc_hasArcs`: the discs of a limit.
-/

open Set Filter Topology UpperHalfPlane
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact.DiscKind

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X} {w : ChordWord Y} {m : ℤ}
  {v : ℕ → 𝒟.Moduli a w m} {k : ℕ}

/-- **The discs of a sequence of classes** have their word and exponent. -/
theorem HasDiscs.exists_hasClasses {b : ℕ → Fin k → ℝ} {e : Fin k → Y} {u : ℕ → ℂ → Phase}
    (hv : 𝒟.HasDiscs T L R V x y v b e u) (h : IsFramedSetting 𝒯 L R V F)
    (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) : ∃ B : ℕ → Fin (k + 1) → Fin 3 → ℤ, ∀ n,
      S.HasClasses (u n) (b n) (fun j => F (y (e j))) (F (x a)) (B n) ∧
        w = alternatingWord (fun j => ofAdd (B n j 0, B n j 1)) e ∧ m = κ (∑ j, B n j 2) := by
  suffices ∀ n, ∃ B : Fin (k + 1) → Fin 3 → ℤ,
      S.HasClasses (u n) (b n) (fun j => F (y (e j))) (F (x a)) B ∧
        w = alternatingWord (fun j => ofAdd (B j 0, B j 1)) e ∧ m = κ (∑ j, B j 2) by
    choose B hB using this
    exact ⟨B, hB⟩
  intro n
  obtain ⟨⟨U, hU⟩, -, hUu⟩ := hv.exists_eq n
  obtain ⟨k', β, c, hw⟩ : ∃ (k' : ℕ) (β : Fin (k' + 1) → Multiplicative (ℤ × ℤ)) (c : Fin k' → Y),
      w = alternatingWord β c := by
    obtain ⟨D, β, -, -, hw, -⟩ := hU
    exact ⟨_, β, _, hw⟩
  rw [hw] at hU
  obtain ⟨b', u', A, hb', hu', hUu', hA, rfl, rfl⟩ := h𝒟.mem_maps_iff.1 hU
  have huu' (z : ℍ) : u' z = u n z := (hUu' z).symm.trans (hUu z)
  obtain ⟨-, h1⟩ := hu'.unique h.toIsSetting (.refl T) hb' (hv.strictMono n) (hv.isEndDisc n) huu'
  obtain rfl : k = k' := congrArg Sigma.fst h1
  obtain ⟨rfl, h2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h1).2)
  obtain rfl : e = c := h𝒟.injective.2.comp_left h2
  exact ⟨A, hA.congr fun z => hu'.eq_of_eq (hv.isEndDisc n) huu', hw, rfl⟩

/-- **Discs for a scaled target** are discs of the kind after a scaling, with the same word and
exponent. -/
theorem IsRealised.exists_disc_hasArcs {back : HalfMap → HalfMap}
    (h𝒟 : 𝒟.IsRealised back T L R V F κ x y) (h : IsSetting 𝒯 L R V) {T' : Target} (hT' : T' ∈ 𝒯)
    {r : ℝ} (hr : 0 < r) (hT : T'.IsSame (T.scale r)) {b : Fin k → ℝ} (hb : StrictMono b)
    {c : Fin k → Y} {w : ℂ → Phase} (hw : IsEndDisc T' L R V b (x a) (fun i => y (c i)) w)
    {A : Fin (k + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses w b (fun i => F (y (c i))) (F (x a)) A) :
    ∃ D, 𝒟.top D = a ∧
      (⟨𝒟.arity D, 𝒟.puncture D, 𝒟.chord D⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩ ∧
        (∀ z : ℍ, back (𝒟.map D) z = scaleFibre r (w z)) ∧
          ∃ β, 𝒟.HasArcs D β (κ (∑ j, A j 2)) ∧ alternatingWord β (𝒟.chord D) =
            alternatingWord (fun j => ofAdd (A j 0, A j 1)) c := by
  obtain ⟨D, rfl, hD, hmap⟩ := h𝒟.exists_disc_of_isSame h hT' hr hT hb hw
  refine ⟨D, rfl, hD, hmap, ?_⟩
  obtain ⟨-, u, hu, hu', harcs⟩ := h𝒟.exists_isEndDisc D
  have h1 := (S.hasClasses_affine (s := 0) one_pos hr).2 hA
  have h2 := hw.comp_affine h hT' one_pos 0 hr
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_add, sub_zero, div_one] at h1 h2
  have key {k' : ℕ} {b' : Fin k' → ℝ} {c' : Fin k' → Y}
      (h : (⟨k', b', c'⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩)
      (hu' : IsEndDisc T L R V b' (x (𝒟.top D)) (fun i => y (c' i)) u) :
      ∃ A' : Fin (k' + 1) → Fin 3 → ℤ,
        S.HasClasses u b' (fun j => F (y (c' j))) (F (x (𝒟.top D))) A' ∧
          κ (∑ j, A j 2) = κ (∑ j, A' j 2) ∧
          alternatingWord (fun j => ofAdd (A' j 0, A' j 1)) c' =
            alternatingWord (fun j => ofAdd (A j 0, A j 1)) c := by
    cases h
    exact ⟨A, h1.congr fun z hz hb => h2.eq_of_eq hu' (fun z => (hmap z).symm.trans (hu z)) hz hb,
      rfl, rfl⟩
  obtain ⟨A', hA', hm, hw'⟩ := key hD hu'
  exact ⟨_, (harcs _ _).2 ⟨A', hA', rfl, hm⟩, hw'⟩

end KnotContact.DiscKind
