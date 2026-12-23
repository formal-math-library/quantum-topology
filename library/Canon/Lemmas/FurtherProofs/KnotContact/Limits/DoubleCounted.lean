/-
The counted discs of the discs of a limit with two positive ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Counted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleScaled

/-!
# Counted discs with two positive ends

The discs of a limit are discs for limits of scaled targets.  Where such a limit is a scaling of the
target of a kind of discs, a rigid disc with two positive ends is, up to a symmetry and a scaling,
in every count, with its letters and classes.

## Main result

* `KnotContact.DiscKind.IsRealisedDouble.exists_index`: the counted disc.
-/

open UpperHalfPlane
open scoped MatrixGroups
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact.DiscKind.IsRealisedDouble

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T T' : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {X Y : Type} {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ} {back : HalfMap → HalfMap} {x : X → ι}
  {y : Y → ι} {a : X × X} {k : ℕ} {b : Fin k → ℝ} {b' : ℝ} {c : Fin k → Y} {w : ℂ → Phase}

private theorem boundaryList_eq {k k' : ℕ} {b : Fin k → ℝ} {b' : Fin k' → ℝ} {c : Fin k → Y}
    {c' : Fin k' → Y} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {β' : Fin (k' + 1) → Multiplicative (ℤ × ℤ)}
    (h : (⟨k, b, c⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k', b', c'⟩)
    (h' : alternatingWord β c = alternatingWord β' c') :
    (⟨k, b, c, β⟩ : BoundaryList Y) = ⟨k', b', c', β'⟩ := by
  cases h
  cases alternatingWord_injective h'
  rfl

/-- **The counted disc** of a rigid disc for a scaled target: it differs by an affine map and a
scaling, and has the same letters and classes. -/
theorem exists_index (h𝒟 : 𝒟.IsRealisedDouble second back T L R V F flip x y)
    (hf : IsFlip V F flip) (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (C : 𝒟.Count)
    (hT' : T' ∈ 𝒯) {r : ℝ} (hr : 0 < r) (hTT' : T'.IsSame (T.scale r))
    (hw : IsDoubleDisc K p T' L R V b b' (x a.1) (fun i => y (c i)) (flip (x a.2)) w)
    {A : Fin (k + 1 + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses w (Fin.snoc b b' : Fin (k + 1) → ℝ)
      (fun i => F ((Fin.snoc (fun i => y (c i)) (flip (x a.2)) : Fin (k + 1) → ι) i)) (F (x a.1)) A)
    (hrigid : ∀ D, 𝒟.top D = a →
      (⟨𝒟.arity D, 𝒟.chord D⟩ : Σ k, Fin k → Y) = ⟨k, c⟩ → 𝒟.IsRigid D) :
    ∃ (i : C.index a) (g : SL(2, ℝ)) (s : ℝˣ), s ∈ 𝒟.scalings ∧ g 1 0 = 0 ∧ C.fibre i = 0 ∧
      second (C.disc i) = (b' - g 0 0 * g 0 1) / g 0 0 ^ 2 ∧
      (⟨𝒟.arity (C.disc i), 𝒟.puncture (C.disc i), 𝒟.chord (C.disc i), C.arc i⟩ :
        BoundaryList Y) = ⟨k, fun j => (b j - g 0 0 * g 0 1) / g 0 0 ^ 2, c,
          fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)⟩ ∧
        ∀ z : ℍ, back (𝒟.map (C.disc i)) z = scaleFibre (s * r) (w (g • z : ℍ)) := by
  obtain ⟨D, rfl, hD, rfl, hDw, β, hβ, hβw⟩ :=
    h𝒟.exists_disc_hasArcs h.toIsSetting hT' hr hTT' hw hA
  obtain ⟨rfl, hD⟩ := Sigma.mk.inj hD.symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hD)
  obtain ⟨i, hi⟩ := C.exists_isSame D (hrigid D rfl rfl)
  obtain ⟨-, hword, g, s, hs, hg, hgs, hsec, hE⟩ := h𝒟.exists_of_isSame hf h hT
    ((HalfMap.isMoved_equivalence _).symm hi)
  obtain ⟨hw1, hw2⟩ := hword _ _ _ _ hβ (C.hasArcs i)
  refine ⟨i, g, s, hs, hg, hw2.symm, hsec, boundaryList_eq hE (hw1.symm.trans hβw), fun z => ?_⟩
  rw [hgs, ← scaleFibre_scaleFibre]
  exact congrArg (scaleFibre s) (hDw (g • z))

end KnotContact.DiscKind.IsRealisedDouble

end
