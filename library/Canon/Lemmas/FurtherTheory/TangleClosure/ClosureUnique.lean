/-
The oriented closure of a tangle is unique up to annular isotopy.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.FlatClosure

/-!
# The oriented closure is unique

Two oriented closures of a tangle with matched ends are isotopic in the thickened annulus, through
links of the thickened annulus and with their directions: both are isotopic to the flattened
closure, which depends on the tangle alone.

## Main results

* `FurtherTheory.TangleClosure.card_eq_of_isOrientedClosure`: the number of components.
* `FurtherTheory.TangleClosure.annularIsotopic_of_isOrientedClosure`: the annular isotopy.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi.Seam

variable {n c m m' : ℕ}

/-- Curves of the same direction in `D × ℝ` have the same direction in the solid torus. -/
theorem sameRay_closureMap {a b : ℝ → ℂ × ℝ} {s t : ℝ} (ha : DifferentiableAt ℝ a s)
    (hb : DifferentiableAt ℝ b t) {k : ℤ} (h : a s = ((b t).1, (b t).2 + k))
    (hray : SameRay ℝ (deriv a s) (deriv b t)) :
    SameRay ℝ (deriv (fun x => closureMap (a x)) s) (deriv (fun x => closureMap (b x)) t) := by
  have hC := contDiff_closureMap.differentiable (by simp)
  have h1 := ((hC (a s)).hasFDerivAt.comp_hasDerivAt s ha.hasDerivAt).deriv
  have h2 := ((hC (b t)).hasFDerivAt.comp_hasDerivAt t hb.hasDerivAt).deriv
  rw [h, fderiv_closureMap_add_int] at h1
  rw [show (fun x => closureMap (a x)) = closureMap ∘ a from rfl,
    show (fun x => closureMap (b x)) = closureMap ∘ b from rfl, h1, h2]
  exact SameRay.map (fderiv ℝ closureMap (b t) : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hray

/-- Curves that have the same direction after a flattening of the height have the same direction,
away from the whole heights. -/
theorem sameRay_of_flattened {δ : ℝ} {θ : ℝ → ℝ} (hθ : IsFlattening δ θ) {a b : ℝ → ℂ × ℝ}
    {s t : ℝ} (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b t) {k : ℤ}
    (h : a s = ((b t).1, (b t).2 + k)) (hne : ∀ l : ℤ, (b t).2 ≠ l)
    (hray : SameRay ℝ (deriv (fun x => ((a x).1, θ (a x).2)) s)
      (deriv (fun x => ((b x).1, θ (b x).2)) t)) : SameRay ℝ (deriv a s) (deriv b t) := by
  have hd : ∀ {f : ℝ → ℂ × ℝ} {x : ℝ}, DifferentiableAt ℝ f x →
      deriv (fun x => ((f x).1, θ (f x).2)) x =
        ((deriv f x).1, deriv θ (f x).2 * (deriv f x).2) := fun {f x} hf => by
    have h1 : HasDerivAt (fun x => (f x).1) (deriv f x).1 x :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
    have h2 : HasDerivAt (fun x => (f x).2) (deriv f x).2 x :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
    exact (h1.prodMk ((hθ.contDiff.differentiable (by simp) _).hasDerivAt.comp x h2)).deriv
  have hper : deriv θ (a s).2 = deriv θ (b t).2 := by
    rw [h, ← deriv_comp_add_const, show (fun x => θ (x + k)) = fun x => θ x + k from
      funext fun x => hθ.add_int x k, deriv_add_const]
  have hpos := hθ.deriv_pos _ hne
  rw [hd ha, hd hb, hper] at hray
  have := SameRay.map (LinearMap.prodMap LinearMap.id
    ((deriv θ (b t).2)⁻¹ • LinearMap.id) : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) hray
  simpa [hpos.ne'] using this

variable {T : BalancedTangle n c} {L N : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' N' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {δ : ℝ} {θ : ℝ → ℝ}
  {q : Fin m → ℝ → ℂ × ℝ} {q' : Fin m' → ℝ → ℂ × ℝ}

/-- Curves with the same points of the tangle meet, up to a whole height. -/
theorem eq_add_int (hθ : IsFlattening δ θ) {a b p : ℂ × ℝ} {k l : ℤ}
    (ha : (a.1, θ a.2) = (p.1, p.2 + k)) (hb : (b.1, θ b.2) = (p.1, p.2 + l)) :
    a = (b.1, b.2 + (k - l : ℤ)) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ha
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hb
  refine Prod.ext (h1.trans h3.symm) (hθ.strictMono.injective ?_)
  simp only [hθ.add_int] at h2 h4 ⊢
  push_cast
  linarith

/-- The flattened closures of a tangle have the same points. -/
theorem carrier_subset (hθ : IsFlattening δ θ) (hN : IsTubeLift N q) (hN' : IsTubeLift N' q')
    (hq : IsFlatLift T θ q) (hq' : IsFlatLift T θ q') : N.carrier ⊆ N'.carrier := fun x hx => by
  obtain ⟨j, t, rfl⟩ := Link.mem_carrier.1 hx
  obtain ⟨p, hp, k, hk⟩ := hq.mem j t
  obtain ⟨i, s, l, hl⟩ := hq'.exists_eq p hp
  refine Link.mem_carrier.2 ⟨i, s, ?_⟩
  rw [hN.apply_eq, hN'.apply_eq, eq_add_int hθ hk hl, closureMap_add_int]

/-- The flattened closures of a tangle have the same directions. -/
theorem exists_sameRay (hθ : IsFlattening δ θ) (hN : IsTubeLift N q) (hN' : IsTubeLift N' q')
    (hq : IsFlatLift T θ q) (hq' : IsFlatLift T θ q') (i : Fin m') :
    ∃ j s t, N' i s = N j t ∧ SameRay ℝ (deriv (N' i) s) (deriv (N j) t) := by
  obtain ⟨s, hs⟩ := hq'.exists_ne_int i
  obtain ⟨p, hp, l, hl⟩ := hq'.mem i s
  obtain ⟨j, t, k, hk⟩ := hq.exists_eq p hp
  have heq := eq_add_int hθ hl hk
  have hne : ∀ r : ℤ, (q j t).2 ≠ r := fun r hr =>
    hs (r + (l - k)) (by rw [heq, hr, Int.cast_add])
  refine ⟨j, s, t, by rw [hN.apply_eq, hN'.apply_eq, heq, closureMap_add_int], ?_⟩
  rw [show N' i = fun x => closureMap (q' i x) from funext (hN'.apply_eq i),
    show N j = fun x => closureMap (q j x) from funext (hN.apply_eq j)]
  have ha := (hN'.contDiff i).differentiable (by simp) s
  have hb := (hN.contDiff j).differentiable (by simp) t
  refine sameRay_closureMap ha hb heq (sameRay_of_flattened hθ ha hb heq hne ?_)
  rcases (carrier_spec T hp).2.2 with ⟨i', r, hr, rfl⟩ | ⟨i', r, rfl⟩ | ⟨-, -, -, -, hint⟩
  · exact (hq'.arc i' r hr i s l hl).trans (hq.arc i' r hr j t k hk).symm
      fun h0 => absurd h0 (T.arc_deriv_ne_zero i' r (Ioo_subset_Icc_self hr))
  · exact (hq'.circle i' r i s l hl).trans (hq.circle i' r j t k hk).symm
      fun h0 => absurd h0 (T.circle_deriv_ne_zero i' r)
  · obtain ⟨r, hr⟩ : ∃ r : ℤ, p.2 = r := by
      rcases hint with h | h
      exacts [⟨0, by simpa using h⟩, ⟨1, by simpa using h⟩]
    refine absurd (hθ.strictMono.injective ?_) (hne (r + k))
    rw [show θ (q j t).2 = p.2 + k from (Prod.ext_iff.1 hk).2, hθ.apply_int, hr, Int.cast_add]

/-- Oriented closures of a tangle are annularly isotopic to links with the same points and
directions. -/
theorem exists_flattened_pair (h : T.IsOrientedClosure L) (h' : T.IsOrientedClosure L') :
    ∃ (N : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (N' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'),
      L.AnnularIsotopic N ∧ L'.AnnularIsotopic N' ∧ N.IsAnnular ∧ N.carrier = N'.carrier ∧
        ∀ i, ∃ j s t, N' i s = N j t ∧ SameRay ℝ (deriv (N' i) s) (deriv (N j) t) := by
  obtain ⟨δ₁, hδ₁, hF⟩ := exists_isFlatLift h
  obtain ⟨δ₂, hδ₂, hF'⟩ := exists_isFlatLift h'
  obtain ⟨δ, hδ, hlt⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂) one_half_pos)
  obtain ⟨θ, hθ⟩ := exists_isFlattening hδ (hlt.trans_le (min_le_right _ _))
  have hlt' := lt_min_iff.1 (hlt.trans_le (min_le_left _ _))
  obtain ⟨N, q, hN, hLN, hq⟩ := hF δ θ hθ hlt'.1
  obtain ⟨N', q', hN', hLN', hq'⟩ := hF' δ θ hθ hlt'.2
  exact ⟨N, N', hLN, hLN', hN.isAnnular, (carrier_subset hθ hN hN' hq hq').antisymm
    (carrier_subset hθ hN' hN hq' hq), exists_sameRay hθ hN hN' hq hq'⟩

/-- **Oriented closures of a tangle have equally many components.** -/
theorem card_eq_of_isOrientedClosure (h : T.IsOrientedClosure L) (h' : T.IsOrientedClosure L') :
    m = m' := by
  obtain ⟨N, N', -, -, -, hcar, -⟩ := exists_flattened_pair h h'
  exact card_eq_of_carrier_eq hcar

/-- **The oriented closure of a tangle is unique** up to isotopies of oriented links in the
thickened annulus. -/
theorem annularIsotopic_of_isOrientedClosure {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : T.IsOrientedClosure L) (h' : T.IsOrientedClosure L') : L.AnnularIsotopic L' := by
  obtain ⟨N, N', hLN, hLN', hann, hcar, hdir⟩ := exists_flattened_pair h h'
  exact (hLN.trans (annularIsotopic_of_carrier_eq hann hcar hdir)).trans hLN'.symm

end TangleClosure

end FurtherTheory

end
