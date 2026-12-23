/-
The counted discs of the discs of a limit.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DiscClasses

/-!
# The counted disc of a disc of a limit

The discs of a limit are, after scalings, discs of a kind.  A rigid one is, up to the symmetries, in
every count, with its letters, classes and exponent.

## Main definition

* `KnotContact.BoundaryList Y`: the punctures of a disc with their letters and classes.

## Main results

* `KnotContact.Compactness.Target.HasScalings.exists_tendsto`: symmetries near the scalings of a
  sequence.
* `KnotContact.DiscKind.IsRealised.exists_index`: the counted disc.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness

/-- The punctures of a disc, their letters, and the classes of the arcs. -/
abbrev BoundaryList (Y : Type) : Type :=
  Σ k, (Fin k → ℝ) × (Fin k → Y) × (Fin (k + 1) → Multiplicative (ℤ × ℤ))

/-- If the targets scaled by `(c n)⁻¹` tend to a scaling of the target, the factors `c n` can be
replaced by symmetries. -/
theorem Compactness.Target.HasScalings.exists_tendsto {T T' : Target} {G : Subgroup ℝˣ}
    (hT : T.HasScalings G) {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (h : TendstoTarget (fun n => T.scale (c n)⁻¹) T') {r : ℝ} (hr : 0 < r)
    (hT' : T'.IsSame (T.scale r)) {s : ℝˣ} (hs : s ∈ G) :
    ∃ f : ℕ → ℝˣ, (∀ n, f n ∈ G) ∧ Tendsto (fun n => f n / c n) atTop (𝓝 (s * r)) := by
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := id hT
  · refine ⟨fun n => s * Units.mk0 r hr.ne' * Units.mk0 (c n) (hc n).ne', fun n => ?_, ?_⟩
    · simpa [hr, hc n] using hs
    · simp [(hc _).ne']
  · obtain rfl := Subgroup.mem_bot.1 hs
    refine ⟨fun _ => 1, fun _ => Subgroup.mem_bot.2 rfl, ?_⟩
    simpa using hT.tendsto (fun n => inv_pos.2 (hc n)) h hr hT'

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X} {k : ℕ}

namespace DiscKind.IsRealised

/-- **The counted disc** of a rigid disc for a scaled target: it differs by an affine map and a
scaling, and has the same letters, classes and exponent. -/
theorem exists_index {back : HalfMap → HalfMap} (h𝒟 : 𝒟.IsRealised back T L R V F κ x y)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) {degX : X → ℤ} {deg : Y → ℤ} {d : ℤ}
    (hd : ∀ D, 𝒟.IsRigid D ↔ degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + d) (C : 𝒟.Count)
    {T' : Target} (hT' : T' ∈ 𝒯) {r : ℝ} (hr : 0 < r) (hTT' : T'.IsSame (T.scale r))
    {b : Fin k → ℝ} (hb : StrictMono b) {c : Fin k → Y} (hdeg : degX a = ∑ j, deg (c j) + d)
    {w : ℂ → Phase} (hw : IsEndDisc T' L R V b (x a) (fun i => y (c i)) w)
    {A : Fin (k + 1) → Fin 3 → ℤ} (hA : S.HasClasses w b (fun i => F (y (c i))) (F (x a)) A) :
    ∃ (i : C.index a) (g : SL(2, ℝ)) (s : ℝˣ), s ∈ 𝒟.scalings ∧ g 1 0 = 0 ∧
      C.fibre i = κ (∑ j, A j 2) ∧
      (⟨𝒟.arity (C.disc i), 𝒟.puncture (C.disc i), 𝒟.chord (C.disc i), C.arc i⟩ : BoundaryList Y) =
          ⟨k, fun j => (b j - g 0 0 * g 0 1) / g 0 0 ^ 2, c, fun j => ofAdd (A j 0, A j 1)⟩ ∧
        ∀ z : ℍ, back (𝒟.map (C.disc i)) z = scaleFibre (s * r) (w (g • z : ℍ)) := by
  obtain ⟨D, rfl, hD, hz, β, hβ, hβw⟩ := h𝒟.exists_disc_hasArcs h.toIsSetting hT' hr hTT' hb hw hA
  have hrig : 𝒟.IsRigid D := by
    have key {k' : ℕ} {b' : Fin k' → ℝ} {c' : Fin k' → Y}
        (h1 : (⟨k', b', c'⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩) :
        ∑ j, deg (c' j) = ∑ j, deg (c j) := by
      cases h1
      rfl
    rw [hd, key hD, hdeg]
  obtain ⟨i, hi⟩ := C.exists_isSame D hrig
  obtain ⟨-, h1, g, s, hs, hg, h2, h3⟩ := h𝒟.exists_of_isSame h hT
    ((HalfMap.isMoved_equivalence 𝒟.scalings).symm hi)
  obtain ⟨h4, h5⟩ := h1 _ _ _ _ hβ (C.hasArcs i)
  refine ⟨i, g, s, hs, hg, h5.symm, ?_, fun z => ?_⟩
  · have key {k₁ k₂ : ℕ} {b₁ : Fin k₁ → ℝ} {c₁ : Fin k₁ → Y} {b₂ : Fin k₂ → ℝ} {c₂ : Fin k₂ → Y}
        {β₂ : Fin (k₂ + 1) → Multiplicative (ℤ × ℤ)}
        (h1 : (⟨k₁, b₁, c₁⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩)
        (h2 : (⟨k₂, b₂, c₂⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) =
          ⟨k₁, fun j => (b₁ j - g 0 0 * g 0 1) / g 0 0 ^ 2, c₁⟩)
        (h3 : alternatingWord (fun j => ofAdd (A j 0, A j 1)) c = alternatingWord β₂ c₂) :
        (⟨k₂, b₂, c₂, β₂⟩ : BoundaryList Y) =
          ⟨k, fun j => (b j - g 0 0 * g 0 1) / g 0 0 ^ 2, c, fun j => ofAdd (A j 0, A j 1)⟩ := by
      cases h1
      cases h2
      cases alternatingWord_injective h3
      rfl
    exact key hD h3 (hβw.symm.trans h4)
  · rw [h2]
    change scaleFibre s (back (𝒟.map D) (g • z)) = _
    rw [hz, scaleFibre_scaleFibre]

end DiscKind.IsRealised

end KnotContact
