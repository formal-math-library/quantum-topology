/-
Path transports of homomorphisms which kill loops.
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FundamentalGroup.KillsLoop

/-!
# The path transport of a homomorphism

A homomorphism from the fundamental group at a point extends, after a choice of paths from the
point, to a path transport on the whole space, trivial on the paths outside the path component of
the point.  It is trivial on the closed curves which the homomorphism kills, and trivial on a loop
at the point only if the homomorphism is trivial on its class.

## Main result

* `FundamentalGroup.exists_pathTransport_killsLoop`: the transport.
-/

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- **The transport of a homomorphism.**  A homomorphism `φ` from the fundamental group at `x₀`
gives a path transport which is trivial on the closed curves killed by `φ`, and on a loop at `x₀`
only if `φ` is trivial on its class. -/
theorem exists_pathTransport_killsLoop {x₀ : X} (φ : FundamentalGroup X x₀ →* G) :
    ∃ τ : PathTransport X G,
      (∀ γ : C(Circle, X), KillsLoop φ γ → τ.toFun (circleLoop γ) = 1) ∧
      ∀ l : Path x₀ x₀, τ.toFun l = 1 → φ (fromPath (Path.Homotopic.Quotient.mk l)) = 1 := by
  classical
  let c : ∀ a, Joined x₀ a → Path.Homotopic.Quotient x₀ a := fun a h =>
      Path.Homotopic.Quotient.mk h.somePath
  let V : Path.Homotopic.Quotient x₀ x₀ → G := fun q => (φ (fromPath q))⁻¹
  have hV : ∀ q q', V (q.trans q') = V q * V q' := fun q q' => by
    have h : fromPath (q.trans q') = fromPath q' * fromPath q := rfl
    simp only [V, h, map_mul, mul_inv_rev]
  let T : ∀ {a b : X}, Path.Homotopic.Quotient a b → G := fun {a b} q =>
    if h : Joined x₀ a ∧ Joined x₀ b then V ((c a h.1).trans (q.trans (c b h.2).symm)) else 1
  let τ : PathTransport X G :=
    { toFun := fun p => T (Path.Homotopic.Quotient.mk p)
      map_trans := fun {a b d} p q => by
        by_cases ha : Joined x₀ a
        · have hb : Joined x₀ b := ha.trans ⟨p⟩
          have hd : Joined x₀ d := hb.trans ⟨q⟩
          simp only [T, dif_pos (And.intro ha hb), dif_pos (And.intro hb hd),
            dif_pos (And.intro ha hd), ← hV]
          congr 1
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
          rw [← Path.Homotopic.Quotient.trans_assoc (c b hb).symm,
              Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        · have hb : ¬Joined x₀ b := fun h => ha (h.trans (Joined.symm ⟨p⟩))
          simp [T, ha, hb]
      map_homotopic := fun h => by rw [Path.Homotopic.Quotient.eq.2 h] }
  refine ⟨τ, fun γ hγ => ?_, fun l hl => ?_⟩
  · show T (Path.Homotopic.Quotient.mk (circleLoop γ)) = 1
    by_cases ha : Joined x₀ (γ 1)
    · simp only [T, dif_pos (And.intro ha ha), V, inv_eq_one]
      refine hγ _ ⟨ha.somePath, ?_⟩
      show (((c (γ 1) ha).symm).trans (((c (γ 1) ha).trans ((Path.Homotopic.Quotient.mk
          (circleLoop γ)).trans
        (c (γ 1) ha).symm)).trans (c (γ 1) ha))) = Path.Homotopic.Quotient.mk (circleLoop γ)
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
    · simp [T, ha]
  · have hl' : T (Path.Homotopic.Quotient.mk l) = 1 := hl
    simp only [T, dif_pos (And.intro (Joined.refl x₀) (Joined.refl x₀))] at hl'
    rw [hV, hV, ← mul_assoc, mul_eq_one_iff_eq_inv] at hl'
    have h1 : V (c x₀ (Joined.refl x₀)) * V (c x₀ (Joined.refl x₀)).symm = 1 := by
      rw [← hV, Path.Homotopic.Quotient.trans_symm]
      show (φ 1)⁻¹ = 1
      rw [map_one, inv_one]
    rw [eq_inv_of_mul_eq_one_right h1, inv_inv, mul_eq_left] at hl'
    exact inv_eq_one.1 hl'

end FundamentalGroup
