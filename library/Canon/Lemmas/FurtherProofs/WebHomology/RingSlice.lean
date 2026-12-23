/-
The product of the two-sphere with three cone points and the circle as a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.ExistsRing
import Canon.Lemmas.FurtherProofs.Orbifold.Join.RingTurn
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.KeptSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detecting
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalPoints
import Canon.Lemmas.FurtherProofs.WebHomology.RingFlat

/-!
# The ring round a vertex

The product of the circle and the two-sphere with three cone points of order two has regular data
modulo two which the automorphism dual to the sphere keeps.  There are two generators, which the
automorphism exchanges.

## Main result

* `FurtherProofs.WebHomology.Turnover.exists_isRing`
-/

open scoped Manifold ContDiff Quaternion Real
open Set

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open Orbifold Orbifold.OrbifoldSpace Orbifold.Join TightWeb

/-- Permutations which exchange two elements. -/
private theorem ne_iff_eq_perm {α : Type*} {σ : Equiv.Perm α} {a : α} (h : σ a ≠ a)
    (h' : ∀ s, s = a ∨ s = σ a) (s t : α) : t ≠ s ↔ t = σ s := by
  have h1 : σ (σ a) = a := (h' _).resolve_right fun e => h (σ.injective e)
  obtain rfl | rfl := h' s <;> obtain rfl | rfl := h' t
  · exact iff_of_false (fun h => h rfl) h.symm
  · exact iff_of_true h rfl
  · exact iff_of_true h.symm h1.symm
  · exact iff_of_false (fun h => h rfl) (h1.symm ▸ h)

private theorem connectedSpace : ConnectedSpace Turnover := Subtype.connectedSpace
  (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _
    zero_le_one)

/-- The upper half of the ring is connected. -/
private theorem isConnected_half : IsConnected {p : Turnover × Circle | 0 < (p.2 : ℂ).im} := by
  have h1 : {p : Turnover × Circle | 0 < (p.2 : ℂ).im} = univ ×ˢ (Circle.exp '' Ioo 0 π) := by
    refine Set.ext fun p => ⟨fun h => ⟨mem_univ _, (p.2 : ℂ).arg, ⟨?_, ?_⟩, Circle.exp_arg _⟩, ?_⟩
    · exact (Complex.arg_nonneg_iff.2 h.le).lt_of_ne' fun h0 =>
        h.ne' (Complex.arg_eq_zero_iff.1 h0).2
    · exact Complex.arg_lt_pi_iff.2 (.inr h.ne')
    · rintro ⟨-, t, ht, h⟩
      rw [mem_ofPred_eq, ← h, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_mem_Ioo ht
  have := connectedSpace
  exact h1 ▸ isConnected_univ.prod
    ((isConnected_Ioo Real.pi_pos).image _ Circle.exp.continuous.continuousOn)

/-- The points of the ring lie in the images of parts of the cylinder. -/
private theorem exists_isPositive [OrbifoldSpace (𝓡 3) (Turnover × Circle)]
    {TS : MetricFrame (𝓡 2) Turnover 2} {G : QuaternionBundle TS}
    {T : MetricFrame (𝓡 3) (Turnover × Circle) 3} {F : QuaternionBundle T}
    (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p) (x : Turnover × Circle) :
    ∃ j : OpenPartialHomeomorph (ℝ × Turnover) (Turnover × Circle),
      x ∈ j.target ∧ TS.cylinder.IsPositive T j := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective x.2
  obtain ⟨e, he, he', hGF⟩ := hF (-t / (2 * π), x.1)
  have h1 : e (-t / (2 * π), x.1) = x := he'.eq_of_nhds.trans (Prod.ext rfl (by
    rw [← ht, mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg]))
  exact ⟨e, h1 ▸ e.map_source he, hGF.isPositive⟩

/-- **The ring is a slice** with two generators. -/
theorem exists_isRing {TS : MetricFrame (𝓡 2) Turnover 2} {G : QuaternionBundle TS}
    (hG : ∀ z : ℝ × Turnover, (lift z.2 : Cover (𝓡 2) Turnover) ∉ regular →
      G.cylinder.IsTwistedAt z) {ξ : Turnover → ℍ[ℝ]} (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) :
    ∃ (K : ModTwoSlice) (k : K.datum.Slice → Turnover × Circle)
      (n : K.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (u : K.datum.Symmetries Unit),
      IsRing (fun _ : Unit => K) G (fun _ => k) (fun _ => n) ∧
      (∀ x q, n x (u.turn () x q) = ringRotor ξ (k x) * n x q * (ringRotor ξ (k x))⁻¹) ∧
      u.Detects ∧ Nonempty K.Generator ∧ ∀ s t : K.Generator, t ≠ s ↔ t = u.perm () s := by
  have := connectedSpace
  obtain ⟨_, T, F, hF⟩ := exists_ring (by simp) G
  have hr := exists_isPositive hF
  let _ := action
  have : IsNearlyDouble (𝓡 3) (Turnover × Circle) :=
    isLocallyDouble.prod.isNearlyDouble hr isFiniteQuotient_map.isSharp.prod
  have hsl := isSlight_compl_regular.compl_regular hr (by simp) (by simp)
  let _ : MeasurableSpace (Turnover × Circle) := borel _
  have : BorelSpace (Turnover × Circle) := ⟨rfl⟩
  let N : SliceDatum (𝓡 3) := { Slice := Turnover × Circle, frame := T, bundle := F, term := 0 }
  obtain ⟨U, b, hU, hUξ, v, hv, hUv⟩ := exists_isTurn_ring hF hξ h1
  obtain ⟨h2, h3, a, ha, h4⟩ := exists_isCritical_ring hG hξ h1 hF
  have h5 := h4 hU hUξ
  obtain ⟨S, h6, -, h7, h8⟩ := N.exists_isRegularModTwo hsl
    (R := {p : Turnover × Circle | 0 < (p.2 : ℂ).im}) (isOpen_lt continuous_const (by fun_prop))
    isConnected_half.isPreconnected isConnected_half.nonempty h3 (Γ := Unit) (fun _ => hU)
    (fun _ x hx => by
      ext1 q
      rw [hUξ, ringRotor, if_neg (not_lt.2 (le_of_lt hx))]
      simp)
  let K := h6.slice
  let u : K.datum.Symmetries Unit := ⟨fun _ => U, fun _ => b, fun _ => hU, h7⟩
  have hu : ∀ x q, u.turn () x q = ringRotor ξ x * q * (ringRotor ξ x)⁻¹ := hUξ
  refine ⟨K, id, fun _ => .refl ℝ ℍ[ℝ], u, IsRing.of_isDivision ⟨fun _ x => ?_, fun _ _ _ _ => rfl,
    fun p q h => Sigma.ext rfl (heq_of_eq h), fun x => ⟨⟨(), x⟩, rfl⟩⟩ hF, hu, ?_, ?_, ?_⟩
  · exact ((MetricBundle.AgreesAlong.refl F.toMetricBundle).agreesAt (mem_univ x)).isCoveredAt
  · exact u.detects_of_areClosed hsl fun _ _ => ⟨v, hv, .inl hUv⟩
  · exact ⟨⟦⟨a, (h8 h2 a).2 ha⟩⟧⟩
  · refine ne_iff_eq_perm (a := ⟦⟨a, (h8 h2 a).2 ha⟩⟧) (fun e => h5.1 (Quotient.exact e)) ?_
    rintro ⟨a', ha'⟩
    exact (h5.2 a' ((h8 h2 a').1 ha')).imp (fun h => Quotient.sound h) fun h => Quotient.sound h

end FurtherProofs.WebHomology.Turnover
