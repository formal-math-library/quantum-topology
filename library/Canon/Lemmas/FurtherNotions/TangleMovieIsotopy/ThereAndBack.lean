/-
A link that moves and comes back, beside a link at rest.
-/
import Canon.Lemmas.FloerLinks.Ball.TrackInverse
import Canon.Lemmas.Knot.Beside.Support
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.SphereLevels
import Canon.FurtherNotions.TangleMovieIsotopy

/-!
# There and back beside a link at rest

A link moves over a disc and comes back the same way, beside a link at rest.  An isotopy that moves
nothing outside this disc carries the surface to the one in which nothing moves.

## Main results

* `FurtherNotions.apply_sphereTime`: the time there and back runs smoothly if it stops at both ends.
* `FurtherNotions.exists_isotopicOver_there_back`: the isotopy.
-/

open Diagram Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-- The time there and back, in a function that is constant before `0` and after `1`. -/
theorem apply_sphereTime {θ : ℝ → ℝ} (h0 : ∀ t ≤ 0, θ t = 0) (h1 : ∀ t, 1 ≤ t → θ t = 1) (t : ℝ) :
    θ (sphereTime t) = θ (128 * t - 5) * θ (6 - 16 * t) := by
  have k : ∀ a b c : ℝ, a ≤ 0 ∧ min b c ≤ 0 ∨ 1 ≤ c ∧ (a = b ∨ 1 ≤ a ∧ 1 ≤ b) ∨ 1 ≤ b ∧ a = c →
      θ a = θ b * θ c := by
    rintro a b c (⟨h, h'⟩ | ⟨h, rfl | ⟨h', h''⟩⟩ | ⟨h, rfl⟩)
    · rcases min_le_iff.1 h' with h' | h' <;> simp [h0 _ h, h0 _ h']
    · rw [h1 c h, mul_one]
    · rw [h1 _ h', h1 _ h'', h1 _ h, mul_one]
    · rw [h1 b h, one_mul]
  simp only [sphereTime, inTurn, id]
  split_ifs <;> refine k _ _ _ ?_ <;> first
    | exact .inl ⟨by linarith, min_le_iff.2 (.inl (by linarith))⟩
    | exact .inl ⟨by linarith, min_le_iff.2 (.inr (by linarith))⟩
    | exact .inr (.inl ⟨by linarith, .inl (by linarith)⟩)
    | exact .inr (.inl ⟨by linarith, .inr ⟨by linarith, by linarith⟩⟩)
    | exact .inr (.inr ⟨by linarith, by linarith⟩)

variable {n₀ n₁ p : ℕ} {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p}

/-- **There and back beside a link at rest.**  The surface `S` shows the track `E` of an isotopy
there and back, and `S'` only its first link, both beside the link `C` outside a large disc `D`.
Then they are isotopic over `D`. -/
theorem exists_isotopicOver_there_back {E : LinkCobordism K K'} {f : Link.Isotopy L L'}
    (h : E.IsTrackOf f) : ∃ B : Set (EuclideanSpace ℝ (Fin 3)), IsCompact B ∧
      ∀ {m m₀ m₁ : ℕ} {C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
        {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
        {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
        {D : Set (EuclideanSpace ℝ (Fin 2))} {S S' : LinkCobordism L₀ L₁}, B ⊆ vertCylinder D →
        (∀ x ∈ C.carrier, x ∉ vertCylinder D) →
        (∀ x t, (x, t) ∈ S.carrier ↔ (x, sphereTime t) ∈ E.carrier ∨ x ∈ C.carrier) →
        (∀ x t, (x, t) ∈ S'.carrier ↔ (x, 0) ∈ E.carrier ∨ x ∈ C.carrier) →
        IsotopicOver D S S' := by
  obtain ⟨ε, θ, hε, -, hθ, hθ0, hθ1, hθf⟩ := FloerLinks.Ball.exists_stopped f
  -- a smooth time there and back
  let β : ℝ → ℝ := fun t => θ (128 * t - 5) * θ (6 - 16 * t)
  have hβ : ContDiff ℝ ∞ β := (hθ.comp (by fun_prop)).mul (hθ.comp (by fun_prop))
  have hβf : ∀ t, f.toFun (β t) = f.toFun (sphereTime t) := fun t => by
    rw [← hθf (sphereTime t), apply_sphereTime (fun t ht => hθ0 t (by linarith))
      (fun t ht => hθ1 t (by linarith))]
  have hβ0 : ∀ t, t < 1 / 32 ∨ 1 - 1 / 32 < t → β t = 0 := fun t ht => by
    rcases ht with ht | ht
    · exact mul_eq_zero_of_left (hθ0 _ (by linarith)) _
    · exact mul_eq_zero_of_right _ (hθ0 _ (by linarith))
  obtain ⟨ψ, hψ, hψ0, -, hψfix, hψ1⟩ := exists_diffeomorph_family_timePreserving
    (F := fun r t i s => f.toFun (r * β t) i s)
    (FloerLinks.Ball.contDiff_toFun_comp f (contDiff_fst.mul (hβ.comp contDiff_snd)))
    (fun r t i => (f.toFun _).periodic i) (fun r t i s => (f.toFun _).deriv_ne_zero i s)
    (fun r t _ _ _ _ h => (f.toFun _).injective h) (ε := 1 / 32) (by norm_num)
    (fun r r' t ht => by simp only [hβ0 t ht, mul_zero]) 1 0
  simp only [one_mul, zero_mul, hβf] at hψ1
  -- cut off outside a compact set
  obtain ⟨A, hA, hEA⟩ := E.exists_isCompact_levels
  obtain ⟨ψ', hψ', h0', hfix', ⟨B, hB, hout⟩, heq⟩ := exists_family_eq_on_prod ψ hψ hψ0 hψfix hA
  refine ⟨A ∪ B, hA.union hB, fun {m m₀ m₁ C L₀ L₁ D S S'} hD hC hS hS' => ?_⟩
  have hE : ∀ t i s, (f.toFun t i s, t) ∈ E.carrier := fun t i s =>
    (h.2 t _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
  have k : ∀ t i s, ψ' 1 (f.toFun (sphereTime t) i s, t) = (f.toFun 0 i s, t) := fun t i s =>
    (heq (_, t) (hEA (_, sphereTime t) (hE _ i s))).trans (hψ1 t i s)
  have k' : ∀ x ∈ C.carrier, ∀ t, ψ' 1 (x, t) = (x, t) := fun x hx t =>
    hout 1 _ fun hb => hC x hx (hD (.inr hb))
  have himg : ψ' 1 '' S.carrier = S'.carrier := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, u⟩, hy, e⟩
      rw [← e]
      rcases (hS y u).1 hy with hy | hy
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((h.2 _ _).1 hy)
        rw [k]
        exact (hS' _ _).2 (.inl (hE 0 i s))
      · rw [k' y hy]
        exact (hS' _ _).2 (.inr hy)
    · intro hx
      rcases (hS' x t).1 hx with hx | hx
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((h.2 _ _).1 hx)
        exact ⟨_, (hS _ _).2 (.inl (hE _ i s)), k t i s⟩
      · exact ⟨_, (hS _ _).2 (.inr hx), k' x hx t⟩
  refine ⟨fun x hx t => ?_, ψ', hψ', h0', fun u p hp => ?_, himg, fun V φ hφ =>
    S.isPositiveChart_comp_of_image_eq S' (ψ' 1) (hfix' 1) himg ?_ hφ⟩
  · have hx' : ∀ t, (x, t) ∉ E.carrier := fun t h => hx (hD (.inl (hEA _ h)))
    rw [hS, or_iff_right (hx' _), ← S.mem_carrier_zero, hS, or_iff_right (hx' _)]
  · by_cases h : p.1 ∈ vertCylinder D
    · refine hfix' u p (or_iff_not_imp_left.2 fun h0 => not_lt.1 fun h1 => hp ⟨h, not_le.1 h0, h1⟩)
    · exact hout u p fun hb => h (hD (.inr hb))
  · rintro ⟨x, t⟩ hp
    rcases (hS x t).1 hp with hx | hx
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((h.2 _ _).1 hx)
      rw [← hβf]
      exact S.exists_plane_of_family (Φ := fun t => f.toFun (β t))
        ((f.contDiff_apply i).comp ((hβ.comp contDiff_fst).prodMk contDiff_snd))
        (fun t s => (hS _ _).2 (.inl (hβf t ▸ hE _ i s))) t s
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      exact S.exists_plane_of_family (Φ := fun _ => C) ((C.contDiff i).comp contDiff_snd)
        (fun t s => (hS _ _).2 (.inr (mem_iUnion.2 ⟨i, s, rfl⟩))) t s

end FurtherNotions
