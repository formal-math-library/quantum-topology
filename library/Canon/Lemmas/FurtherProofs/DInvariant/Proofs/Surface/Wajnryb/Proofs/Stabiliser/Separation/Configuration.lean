import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GroupTheory.FreeGroup.PeakReduction
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.Generators
import Canon.Surface.Wajnryb.Proofs.Words

/-!
# Markings by the configuration

In the standard surface the odd curves of the chain are the rims of the holes, the even ones the
circles over the gaps after them and `c 0` is the circle of the upper sheet round the first two
holes.  A marking of a homomorphism on twists reads them as these automorphisms of the surface
group, the inner ones being trivial.

## Main definitions

* `FurtherProofs.DInvariant.Surface.Wajnryb.configCircle`: the circles.
* `FurtherProofs.DInvariant.Surface.Wajnryb.outerTwist`: their twists modulo inner automorphisms.
* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking`: markings.
* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking.lifts`: the compatible triples over the
  elements of the group. -/

open Canon.CharacterVariety.HandlebodyDensity

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

/-- The circle of the label `i`. -/
def configCircle : ℕ → Circle
  | 0 => .upper 0 2
  | i + 1 => if i % 2 = 0 then .rim (i / 2) else .gap (i / 2)

/-- The circles of genus `g` lie on the surface. -/
theorem configCircle_valid {g i : ℕ} (hg : 2 ≤ g) (hi : i ≤ 2 * g) :
    (configCircle i).Valid g := by
  cases i with
  | zero => exact ⟨Nat.zero_le _, hg⟩
  | succ i => simp only [configCircle]; split_ifs <;> show i / 2 < g <;> omega

/-- None is a circle of the lower sheet. -/
theorem configCircle_ne_lower (i j : ℕ) : configCircle i ≠ .lower j := by
  cases i with
  | zero => simp [configCircle]
  | succ i => simp only [configCircle]; split_ifs <;> simp

/-- Shifted circles: the lantern circle and the circles two labels further. -/
theorem configCircle_shift (i : ℕ) :
    (configCircle i).shift = if i = 0 then .upper 1 3 else configCircle (i + 2) := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [if_neg (Nat.succ_ne_zero i), show i + 1 + 2 = i + 2 + 1 by rfl]
    simp only [configCircle]
    split_ifs with h1 h2 h2 <;> first | omega | simp [Circle.shift]

/-- The automorphisms of the surface group modulo inner ones. -/
@[reducible] def SurfaceOuter (g : ℕ) : Type :=
  MulAut (SurfaceGroup g) ⧸ (MulAut.conj (G := SurfaceGroup g)).range

/-- The twist of the label `i` modulo inner automorphisms. -/
noncomputable def outerTwist (g i : ℕ) : SurfaceOuter g :=
  open Classical in if h : (configCircle i).Valid g then QuotientGroup.mk (Circle.surfaceAut h 1) else 1

variable {G M : Type*} [Group G] [Group M]

/-- A marking of `φ`: realised automorphisms of the surface group map to `M` with the inner ones as
kernel, those of the configuration to the values of `φ` on the family. -/
structure TwistMarking (g : ℕ) (x : ℕ → G) (φ : G →* M) where
  /-- The realised automorphisms. -/
  Γ : Subgroup (MulAut (SurfaceGroup g))
  /-- Their classes. -/
  Ψ : Γ →* M
  /-- The inner automorphisms are the kernel. -/
  map_eq_one_iff : ∀ f : Γ, Ψ f = 1 ↔
    (f : MulAut (SurfaceGroup g)) ∈ (MulAut.conj (G := SurfaceGroup g)).range
  /-- The family is the configuration. -/
  twist : ∀ (i : ℕ) (hv : (configCircle i).Valid g), i ≤ 2 * g →
    ∃ h : Circle.surfaceAut hv 1 ∈ Γ, Ψ ⟨_, h⟩ = φ (x i)
  /-- The lantern circle round the second and third holes. -/
  lantern : ∀ hv : (Circle.upper 1 3).Valid g,
    ∃ h : Circle.surfaceAut hv 1 ∈ Γ, Ψ ⟨_, h⟩ = φ (lanternWord x 0)
  /-- The other circle of the first three curves. -/
  other : ∀ hv : (Circle.lower 2).Valid g,
    ∃ h : Circle.surfaceAut hv 1 ∈ Γ, Ψ ⟨_, h⟩ = φ (otherWord x)

namespace TwistMarking

variable {h : ℕ} {x : ℕ → G} {φ : G →* M} (Mk : TwistMarking (h + 1) x φ)

/-- The sided triples over the elements of the group, up to inner automorphisms. -/
def lifts : Subgroup (G × CutTriple h) where
  carrier := {p | p.2 ∈ sided h ∧
    ∃ (γ : Mk.Γ) (c : SurfaceGroup (h + 1)), Mk.Ψ γ = φ p.1 ∧ p.2.1 = MulAut.conj c * γ}
  one_mem' := ⟨one_mem _, 1, 1, by simp, by simp⟩
  mul_mem' := by
    rintro p q ⟨hp, γ, c, e, f⟩ ⟨hq, γ', c', e', f'⟩
    refine ⟨mul_mem hp hq, γ * γ', c * (γ : MulAut _) c', by simp [e, e'], MulEquiv.ext fun v => ?_⟩
    simp [f, f', MulAut.mul_apply, mul_assoc]
  inv_mem' := by
    rintro p ⟨hp, γ, c, e, f⟩
    refine ⟨inv_mem hp, γ⁻¹, (γ : MulAut _)⁻¹ c⁻¹, by simp [e], MulEquiv.ext fun v => ?_⟩
    simp [f, MulAut.mul_apply, MulAut.inv_def, mul_assoc]

/-- A conjugation lifts the identity. -/
theorem one_conjTriple_mem (v : CutGroup h) : ((1 : G), conjTriple v) ∈ Mk.lifts :=
  ⟨conjTriple_mem_sided v, 1, cutHom h v, by simp, by simp [conjTriple]⟩

/-- A realised sided triple lifts. -/
theorem mem_lifts {u : G} {t : CutTriple h} (ht : t ∈ sided h)
    (hu : ∃ m : t.1 ∈ Mk.Γ, Mk.Ψ ⟨t.1, m⟩ = φ u) : (u, t) ∈ Mk.lifts :=
  ⟨ht, ⟨t.1, hu.1⟩, 1, hu.2, by simp⟩

/-- A lift of an element that goes to `1` is a conjugation. -/
theorem exists_eq_conj {u : G} {t : CutTriple h} (ht : (u, t) ∈ Mk.lifts) (hu : φ u = 1) :
    ∃ q, t.1 = MulAut.conj q := by
  obtain ⟨-, γ, c, e, f⟩ := ht
  obtain ⟨q, hq⟩ := (Mk.map_eq_one_iff γ).1 (e.trans hu)
  exact ⟨c * q, by rw [f, ← hq, map_mul]⟩

end TwistMarking

end FurtherProofs.DInvariant.Surface.Wajnryb
