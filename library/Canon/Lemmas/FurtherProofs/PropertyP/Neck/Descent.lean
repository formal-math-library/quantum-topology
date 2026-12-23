/-
Sections on the product of a circle and a surface of genus two from sections on the two sheets.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Extension

/-!
# Sections from the two sheets

The group of the covering acts on the values of functions by linear maps.  Two functions on the
sheets, on which the translations act like the elements of the group to which they belong, and which
agree on the ring, are a function on the whole manifold on which the group acts in this way.

## Main definitions

* `FurtherProofs.PropertyP.IsSheetSection ρ d F`: functions on a sheet.

## Main results

* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_section`: the function on the manifold.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {G : Type*} [Group G] [MulAction G N]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : G →* (V ≃L[ℝ] V)}
  {d d' : Fin 3 → G} {up low p : ℝ × ℂ → N} {F F' : ℝ × ℂ → V}

variable (ρ d F) in
/-- The translations of the sheet act on the values of the function `F` like the elements `d` of the
group. -/
structure IsSheetSection : Prop where
  add_time (x : ℝ × ℂ) : x ∈ sheet → F (x + (1, 0)) = ρ (d 0) (F x)
  add_one (x : ℝ × ℂ) : x ∈ sheet → F (x + (0, 1)) = ρ (d 1) (F x)
  add_I (x : ℝ × ℂ) : x ∈ sheet → F (x + (0, Complex.I)) = ρ (d 2) (F x)

/-- The element of the group which belongs to a translation of a sheet. -/
def deckElement (d : Fin 3 → G) (m n k : ℤ) : G := d 0 ^ m * (d 1 ^ n * d 2 ^ k)

theorem IsSheet.add_latticeVector (hp : IsSheet I d p) {x : ℝ × ℂ} (hx : x ∈ sheet) (m n k : ℤ) :
    p (x + latticeVector m n k) = deckElement d m n k • p x := by
  rw [apply_add_latticeVector (σ := fun i => MulAction.toPermHom G N (d i)) hp.add_time hp.add_one
    hp.add_I hx, ← map_zpow, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul]
  rfl

theorem IsSheetSection.add_latticeVector (hF : IsSheetSection ρ d F) {x : ℝ × ℂ} (hx : x ∈ sheet)
    (m n k : ℤ) : F (x + latticeVector m n k) = ρ (deckElement d m n k) (F x) := by
  rw [apply_add_latticeVector (σ := fun i => equivPerm (ρ (d i))) hF.add_time hF.add_one
    hF.add_I hx, ← map_zpow, ← map_zpow, ← map_zpow, ← map_zpow, ← map_zpow, ← map_zpow, ← map_mul,
    ← map_mul, ← map_mul, ← map_mul]
  rfl

omit [TopologicalSpace N] in
/-- Elements of a group which acts freely and which agree at a point. -/
theorem group_eq_of_smul_eq (hG : ∀ (g : G) (x : N), g • x = x → g = 1) {g h : G} {x : N}
    (hx : g • x = h • x) : g = h := by
  have h1 := hG (h⁻¹ * g) x (by rw [mul_smul, hx, inv_smul_smul])
  rwa [inv_mul_eq_one, eq_comm] at h1

theorem IsSheetSection.eq_of_smul_eq (hG : ∀ (g : G) (x : N), g • x = x → g = 1)
    (hp : IsSheet I d p) (hF : IsSheetSection ρ d F) {x y : ℝ × ℂ} (hx : x ∈ sheet)
    (hy : y ∈ sheet) {g h : G} (h1 : g • p x = h • p y) : ρ g (F x) = ρ h (F y) := by
  obtain ⟨m, n, k, rfl⟩ := hp.exists_eq_add (h⁻¹ * g) x y hx hy
    (by rw [mul_smul, h1, inv_smul_smul])
  rw [hp.add_latticeVector hx, smul_smul] at h1
  rw [hF.add_latticeVector hx, group_eq_of_smul_eq hG h1, map_mul]
  rfl

theorem IsGenusTwoNeck.eq_of_smul_eq (hG : ∀ (g : G) (x : N), g • x = x → g = 1)
    (hN : IsGenusTwoNeck I d d' up low) (hF : IsSheetSection ρ d F) (hF' : IsSheetSection ρ d' F')
    (hring : ∀ t, ∀ z ∈ gluingRing, F (t, z) = F' (t, ringInversion z)) {x y : ℝ × ℂ}
    (hx : x ∈ sheet) (hy : y ∈ sheet) {g h : G} (h1 : g • up x = h • low y) :
    ρ g (F x) = ρ h (F' y) := by
  obtain ⟨t, z, hz, m, n, k, m', n', k', rfl, rfl⟩ := hN.exists_mem_ring (h⁻¹ * g) x y hx hy
    (by rw [mul_smul, h1, inv_smul_smul])
  rw [add_latticeVector_mem_sheet_iff] at hx hy
  rw [hN.isSheet_up.add_latticeVector hx, hN.isSheet_low.add_latticeVector hy, hN.up_eq t z hz,
    smul_smul, smul_smul] at h1
  rw [hF.add_latticeVector hx, hF'.add_latticeVector hy, hring t z hz]
  have h2 := DFunLike.congr_fun (congrArg ρ (group_eq_of_smul_eq hG h1))
    (F' (t, ringInversion z))
  rwa [map_mul, map_mul] at h2

/-- **Functions on the manifold from functions on the two sheets.** -/
theorem IsGenusTwoNeck.exists_section (hG : ∀ (g : G) (x : N), g • x = x → g = 1)
    (hN : IsGenusTwoNeck I d d' up low) (hF : IsSheetSection ρ d F) (hF' : IsSheetSection ρ d' F')
    (hring : ∀ t, ∀ z ∈ gluingRing, F (t, z) = F' (t, ringInversion z)) :
    ∃ u : N → V, (∀ g x, u (g • x) = ρ g (u x)) ∧ (∀ x ∈ sheet, u (up x) = F x) ∧
      ∀ x ∈ sheet, u (low x) = F' x := by
  classical
  choose g x hx h using hN.exists_eq
  let u : N → V := fun p => if g p • up (x p) = p then ρ (g p) (F (x p)) else ρ (g p) (F' (x p))
  have hu : ∀ γ, ∀ y ∈ sheet, u (γ • up y) = ρ γ (F y) := fun γ y hy => by
    by_cases hc : g (γ • up y) • up (x (γ • up y)) = γ • up y
    · rw [show u (γ • up y) = _ from if_pos hc]
      exact hF.eq_of_smul_eq hG hN.isSheet_up (hx _) hy hc
    · rw [show u (γ • up y) = _ from if_neg hc]
      exact (hN.eq_of_smul_eq hG hF hF' hring hy (hx _) ((h _).resolve_left hc).symm).symm
  have hl : ∀ γ, ∀ y ∈ sheet, u (γ • low y) = ρ γ (F' y) := fun γ y hy => by
    by_cases hc : g (γ • low y) • up (x (γ • low y)) = γ • low y
    · rw [show u (γ • low y) = _ from if_pos hc]
      exact hN.eq_of_smul_eq hG hF hF' hring (hx _) hy hc
    · rw [show u (γ • low y) = _ from if_neg hc]
      exact hF'.eq_of_smul_eq hG hN.isSheet_low (hx _) hy ((h _).resolve_left hc)
  refine ⟨u, fun γ p => ?_, fun y hy => ?_, fun y hy => ?_⟩
  rotate_left
  · have h1 := hu 1 y hy
    rwa [one_smul, map_one] at h1
  · have h1 := hl 1 y hy
    rwa [one_smul, map_one] at h1
  obtain ⟨δ, y, hy, rfl | rfl⟩ := hN.exists_eq p
  · rw [smul_smul, hu _ y hy, hu _ y hy, map_mul]
    rfl
  · rw [smul_smul, hl _ y hy, hl _ y hy, map_mul]
    rfl

/-- A function on the manifold is smooth if it is so in the coordinates of the sheets. -/
theorem IsGenusTwoNeck.contMDiff_of_sheets (hs : ∀ g : G, ContMDiff I I ∞ fun x : N => g • x)
    (hN : IsGenusTwoNeck I d d' up low) {u : N → V} (hu : ∀ g x, u (g • x) = ρ g (u x))
    (h1 : ContDiffOn ℝ ∞ (u ∘ up) sheet) (h2 : ContDiffOn ℝ ∞ (u ∘ low) sheet) :
    ContMDiff I 𝓘(ℝ, V) ∞ u := by
  have key : ∀ (g : G) (x : N), ContMDiffAt I 𝓘(ℝ, V) ∞ u x → ContMDiffAt I 𝓘(ℝ, V) ∞ u (g • x) :=
    fun g x hx => by
      have h3 : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => u (g⁻¹ • y)) (g • x) := by
        refine ContMDiffAt.comp (g • x) ?_ (hs g⁻¹).contMDiffAt
        rwa [inv_smul_smul]
      have h4 : u = fun y => ρ g (u (g⁻¹ • y)) := funext fun y => by rw [← hu, smul_inv_smul]
      rw [h4]
      exact (ρ g).contDiff.contMDiff.contMDiffAt.comp (g • x) h3
  intro p
  obtain ⟨g, x, hx, rfl | rfl⟩ := hN.exists_eq p
  · exact key g _ ((hN.isSheet_up.isLocalDiffeomorphAt x hx).contMDiffAt_comp_iff.1
      (h1.contDiffAt (isOpen_sheet.mem_nhds hx)).contMDiffAt)
  · exact key g _ ((hN.isSheet_low.isLocalDiffeomorphAt x hx).contMDiffAt_comp_iff.1
      (h2.contDiffAt (isOpen_sheet.mem_nhds hx)).contMDiffAt)

end FurtherProofs.PropertyP
