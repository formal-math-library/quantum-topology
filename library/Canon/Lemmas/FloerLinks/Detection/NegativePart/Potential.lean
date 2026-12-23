import Canon.Lemmas.Port.Topology.LocalCocycle
import Mathlib.Topology.Homotopy.Path

/-!
# Potentials relative to a part that carries the loops

Let a cocycle be given on small open sets of a space `Y`, let `X` be a path connected space mapped
to `Y`, and let the cocycle be the change of `φ` along small paths of a path connected space `N`
mapped to `X`.  If every loop of `X` is homotopic in `Y` to the image of a loop of `N`, the
cocycle is the change of a function on `X` that is `φ` on `N`.  The homotopies may leave `X`: they
use only that the cocycle is defined on `Y`.

## Main results

* `FloerLinks.Detection.exists_potential_of_loops`: the potential.
-/

open Set Path.Homotopic.Quotient
open Path.Homotopic (Quotient)
open Port (IsPathCharacter)

namespace FloerLinks.Detection

variable {X Y N G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N] [Group G]
  {U : Y → Set Y}

/-- A multiplicative value of paths is trivial on constant paths. -/
theorem isPathCharacter_refl {Φ : ∀ {a b : X}, Quotient a b → G} (hΦ : IsPathCharacter Φ)
    (a : X) : Φ (mk (Path.refl a)) = 1 := by
  have h := hΦ (mk (Path.refl a)) (mk (Path.refl a))
  rw [← mk_trans, Path.refl_trans_refl] at h
  exact left_eq_mul.1 h

/-- **A potential from a part that carries the loops.** -/
theorem exists_potential_of_loops [PathConnectedSpace X] [PathConnectedSpace N]
    (hU : ∀ z, IsOpen (U z)) (hmem : ∀ z, z ∈ U z) (τ : Y → Y → G)
    (hτ : ∀ z, ∀ a ∈ U z, ∀ b ∈ U z, ∀ c ∈ U z, τ a b * τ b c = τ a c)
    (g : C(X, Y)) (f : C(N, X)) (φ : N → G)
    (hφ : ∀ c a b : N, g (f a) ∈ U (g (f c)) → g (f b) ∈ U (g (f c)) →
      φ a * τ (g (f a)) (g (f b)) = φ b)
    (hloop : ∃ o : N, ∀ p : Path (f o) (f o), ∃ q : Path o o,
      (p.map g.continuous).Homotopic (q.map (g.comp f).continuous)) :
    ∃ ψ : X → G,
      (∀ z a b (p : Path a b), (∀ t, g (p t) ∈ U z) → ψ a * τ (g a) (g b) = ψ b) ∧
        ∀ a : N, ψ (f a) = φ a := by
  obtain ⟨Φ, hΦ, hsmall⟩ := Port.exists_isPathCharacter_of_localCocycle hU hmem τ hτ
  obtain ⟨o, ho⟩ := hloop
  have hmul : ∀ {a b c : Y} (p : Quotient a b) (q : Quotient b c), Φ (p.trans q) = Φ p * Φ q := hΦ
  have hrefl : ∀ a : Y, Φ (mk (Path.refl a)) = 1 := isPathCharacter_refl hΦ
  let Ψ : ∀ {a b : X}, Path a b → G := fun p => Φ (mk (p.map g.continuous))
  -- along `N` the value of a path is the change of `φ`
  have hN : ∀ {a b : N} (q : Quotient a b), Φ (q.map (g.comp f)) = (φ a)⁻¹ * φ b := fun {a b} q => by
    refine IsPathCharacter.ext (U := fun c => g.comp f ⁻¹' U (g (f c)))
      (fun c => (hU _).preimage (g.comp f).continuous)
      (fun c => hmem _) (Φ := fun {u v} r => Φ (r.map (g.comp f)))
      (Ψ := fun {u v} _ => (φ u)⁻¹ * φ v) ?_ (fun _ _ => by simp [mul_assoc]) ?_ q
    · intro u v w r r'
      induction r using Path.Homotopic.Quotient.ind with | mk r =>
      induction r' using Path.Homotopic.Quotient.ind with | mk r' =>
      simp only [← mk_trans, ← mk_map, Path.map_trans]
      rw [mk_trans, hmul]
    · intro c u v r hr
      show Φ (Path.Homotopic.Quotient.map (mk r) (g.comp f)) = _
      rw [← mk_map, hsmall (g (f c)) _ (by rintro _ ⟨t, rfl⟩; exact hr ⟨t, rfl⟩),
        eq_inv_mul_iff_mul_eq]
      exact hφ c u v (hr ⟨0, r.source⟩) (hr ⟨1, r.target⟩)
  -- so the value of a path from `f o` depends only on its end
  have htrans : ∀ {a b c : X} (p : Path a b) (q : Path b c), Ψ (p.trans q) = Ψ p * Ψ q :=
    fun p q => by simp only [Ψ, Path.map_trans, mk_trans, hmul]
  have hinv : ∀ {a b : X} (p : Path a b), Ψ p * Ψ p.symm = 1 := fun p => by
    rw [← htrans]
    show Φ (mk ((p.trans p.symm).map g.continuous)) = 1
    rw [Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map ⟨(Path.Homotopy.reflTransSymm p).symm⟩ g),
      show (Path.refl _).map g.continuous = Path.refl _ from Path.ext rfl, hrefl]
  have hsame : ∀ {x : X} (p q : Path (f o) x), Ψ p = Ψ q := fun p q => by
    obtain ⟨r, hr⟩ := ho (p.trans q.symm)
    have h : Ψ p * Ψ q.symm = 1 := by
      rw [← htrans]
      show Φ (mk ((p.trans q.symm).map g.continuous)) = 1
      rw [Path.Homotopic.Quotient.eq.2 hr, mk_map, hN, inv_mul_cancel]
    exact mul_right_cancel (h.trans (hinv q).symm)
  refine ⟨fun x => φ o * Ψ (PathConnectedSpace.somePath (f o) x), fun z a b p hp => ?_,
    fun a => ?_⟩
  · have h : Ψ p = τ (g a) (g b) := hsmall z _ (by rintro _ ⟨t, rfl⟩; exact hp t)
    rw [mul_assoc, ← h, ← htrans, hsame _ (PathConnectedSpace.somePath (f o) b)]
  · show φ o * Ψ (PathConnectedSpace.somePath (f o) (f a)) = φ a
    rw [hsame _ ((PathConnectedSpace.somePath o a).map f.continuous)]
    show φ o * Φ (mk (((PathConnectedSpace.somePath o a).map f.continuous).map g.continuous)) = φ a
    rw [Path.map_map]
    have h := hN (mk (PathConnectedSpace.somePath o a))
    rw [← mk_map] at h
    exact (congrArg (φ o * ·) h).trans (mul_inv_cancel_left _ _)

end FloerLinks.Detection
