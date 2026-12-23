/-
The classes of discs with two positive ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ScaledDiscs

/-!
# The classes of discs with two positive ends

Discs of a setting with two positive ends whose classes have one word have arcs with this word.

## Main result

* `KnotContact.DiscKind.HasDoubleDiscs.exists_hasClasses`
-/

open Set UpperHalfPlane
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {X Y : Type} {x : X → ι} {y : Y → ι}

/-- Lists with a last member that agree have the same length, members and last member. -/
theorem snoc_list_injective {k k' : ℕ} {b : Fin k → ℝ} {b' : Fin k' → ℝ} {d d' : ℝ} {c : Fin k → Y}
    {c' : Fin k' → Y} {f f' : ι} (hy : Function.Injective y)
    (h : (⟨k' + 1, Fin.snoc b' d', Fin.snoc (fun i => y (c' i)) f'⟩ :
      Σ k, (Fin k → ℝ) × (Fin k → ι)) = ⟨k + 1, Fin.snoc b d, Fin.snoc (fun i => y (c i)) f⟩) :
    d' = d ∧ f' = f ∧ (⟨k', b', c'⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩ := by
  obtain rfl : k' = k := Nat.succ_injective (congrArg Sigma.fst h)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
  obtain ⟨rfl, rfl⟩ := Fin.snoc_injective2 h1
  obtain ⟨h3, rfl⟩ := Fin.snoc_injective2 h2
  obtain rfl : c' = c := funext fun i => hy (congrFun h3 i)
  exact ⟨rfl, rfl, rfl⟩

/-- **Discs whose classes have one word** have arcs with this word, and the exponent is zero. -/
theorem DiscKind.HasDoubleDiscs.exists_hasClasses {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ}
    {a : X × X} {w : ChordWord Y} {m : ℤ} {v : ℕ → 𝒟.Moduli a w m} {k : ℕ} {b : ℕ → Fin k → ℝ}
    {b' : ℕ → ℝ} {e : Fin k → Y} {u : ℕ → ℂ → Phase}
    (hv : 𝒟.HasDoubleDiscs K p T L R V flip x y v b b' e u) (h : IsFramedSetting 𝒯 L R V F)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) :
    m = 0 ∧ ∀ n, ∃ A : Fin (k + 1 + 1) → Fin 3 → ℤ,
      S.HasClasses (u n) (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)
        (fun i => F ((Fin.snoc (fun i => y (e i)) (flip (x a.2)) : Fin (k + 1) → ι) i))
        (F (x a.1)) A ∧
          w = alternatingWord (fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)) e := by
  have key (n : ℕ) : m = 0 ∧ ∃ A : Fin (k + 1 + 1) → Fin 3 → ℤ,
      S.HasClasses (u n) (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)
        (fun i => F ((Fin.snoc (fun i => y (e i)) (flip (x a.2)) : Fin (k + 1) → ι) i))
        (F (x a.1)) A ∧
          w = alternatingWord (fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)) e := by
    obtain ⟨U, -, hU⟩ := hv.exists_eq n
    obtain ⟨D, β, rfl, hD, rfl, hDU⟩ := U.2
    obtain ⟨w, hw, ⟨hb, hend, -⟩, harcs⟩ := h𝒟.exists_isDoubleDisc D
    obtain ⟨A, hA, rfl, hm⟩ := (harcs _ _).1 hD
    refine ⟨hm, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hv.isDoubleDisc n
    have hwu (z : ℍ) : u n z = w z := by rw [← hU, ← hDU, ← hw]; rfl
    obtain ⟨h4, -, h5⟩ := snoc_list_injective h𝒟.injective.2
      (IsEndDisc.unique h.toIsSetting (.refl T) h1 hb h2 hend hwu).2
    have h6 {N : ℕ} {q : Fin N → ℝ} {q' : ℝ} {c : Fin N → Y} {A : Fin (N + 1 + 1) → Fin 3 → ℤ}
        (hA : S.HasClasses w (Fin.snoc q q' : Fin (N + 1) → ℝ) (fun i => F ((Fin.snoc
          (fun i => y (c i)) (flip (x (𝒟.top D).2)) : Fin (N + 1) → ι) i)) (F (x (𝒟.top D).1)) A)
        (hw : IsEndDisc T L R V (Fin.snoc q q' : Fin (N + 1) → ℝ) (x (𝒟.top D).1) (Fin.snoc
          (fun i => y (c i)) (flip (x (𝒟.top D).2)) : Fin (N + 1) → ι) w) (hq : q' = b' n)
        (hc : (⟨N, q, c⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b n, e⟩) :
        ∃ A' : Fin (k + 1 + 1) → Fin 3 → ℤ, S.HasClasses (u n) (Fin.snoc (b n) (b' n) :
          Fin (k + 1) → ℝ) (fun i => F ((Fin.snoc (fun i => y (e i)) (flip (x (𝒟.top D).2)) :
            Fin (k + 1) → ι) i)) (F (x (𝒟.top D).1)) A' ∧
              alternatingWord (fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)) c =
                alternatingWord (fun j => ofAdd (A' j.castSucc 0, A' j.castSucc 1)) e := by
      subst hq
      cases hc
      exact ⟨A, hA.congr fun z hz hz' => (h2.eq_of_eq hw hwu hz hz').symm, rfl⟩
    exact h6 hA hend h4 h5
  exact ⟨(key 0).1, fun n => (key n).2⟩

end KnotContact

end
