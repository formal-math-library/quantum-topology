/-
The flat twisted connections on an odd covering of the closed manifold of a knot.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Equivalence
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnitPair

/-!
# Uniqueness of the flat connections

On an odd covering of the closed manifold of a knot two flat twisted connections whose holonomy
round the meridian is `1`, or `-1` for both, are equivalent under a twisted gauge transformation:
the holonomies over the exterior are `1` or `-1`, and the holonomies along the two circles of the
torus part anticommute.

## Main results

* `FurtherProofs.PropertyP.IsCoordinates.mul_eq_neg`: the holonomies along the two circles.
* `FurtherProofs.PropertyP.isGaugeEquivalent_of_isFlat`: uniqueness.
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

/-- Anticommuting unit quaternions are square roots of minus one. -/
theorem isUnitPair_of_mul_eq_neg {a b : unitary ℍ[ℝ]} (h : a * b = -(b * a)) :
    IsUnitPair ![(a : ℍ[ℝ]), b] := by
  have key : ∀ {x y : unitary ℍ[ℝ]}, x * y = -(y * x) → (x : ℍ[ℝ]) * x = -1 := fun {x y} h => by
    have h1 : (x : ℍ[ℝ]) = -((y * x * y⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
      rw [← Unitary.coe_neg, ← neg_mul, ← h, mul_inv_cancel_right]
    have h2 : ((y * x * y⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re = (x : ℍ[ℝ]).re := by
      have h3 : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by
        simp only [Quaternion.re_mul]
        ring
      rw [Submonoid.coe_mul, h3, ← Submonoid.coe_mul, inv_mul_cancel_left]
    have h4 : (x : ℍ[ℝ]).re = 0 := by
      have h5 := congrArg (fun z : ℍ[ℝ] => z.re) h1
      simp only [Quaternion.re_neg, h2] at h5
      linarith
    have h6 : star (x : ℍ[ℝ]) = -x := Quaternion.star_eq_neg.2 h4
    have h7 := (Unitary.mem_iff.1 x.2).1
    rw [h6, neg_mul] at h7
    exact neg_eq_iff_eq_neg.1 h7
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact key h
    · exact key (x := b) (y := a) (by rw [h, neg_neg])
  · exact congrArg Subtype.val h

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {A B : Form N}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {π : N → Closed T} {g h : G}
  {K₁ K₂ : C(ℝ × ℝ, N)} {φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N)} {R : C(K.complement, N)}
  {w₁ w₂ : ℝ × ℝ → unitary ℍ[ℝ]} {u : G → unitary ℍ[ℝ]}

/-- **The holonomies along the two circles anticommute**, if the connection is flat and the holonomy
round the meridian is central. -/
theorem IsCoordinates.mul_eq_neg (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
    (hq : q g * q h = -(q h * q g)) (ht : IsTwist e.toFun q) (hu : ∀ g, (u g : ℍ[ℝ]) = q g)
    (hA : IsConnection (𝓡 3) q A) (hflat : ∀ x a, starCurvature e A a x = 0)
    (hw₁ : IsTransportPotential e A K₁ w₁) (hw₂ : IsTransportPotential e A K₂ w₂)
    (h10 : w₁ (0, -1) = 1) (h20 : w₂ (0, -1) = 1)
    (hm : w₁ (2 * Real.pi, -1) ∈ Subgroup.center (unitary ℍ[ℝ])) :
    w₁ (0, 3) * u g * (w₂ (0, 1) * u h) = -(w₂ (0, 1) * u h * (w₁ (0, 3) * u g)) := by
  have hA' : InstantonFloer.Closed.IsConnection A := fun a => ⟨(hA a).1, (hA a).2.1⟩
  have hall : ∀ x, x ∈ flatPart e A := fun x => Eventually.of_forall fun y => hflat y
  obtain ⟨w, hw, h0⟩ := exists_isTransportPotential hA'
    (R.continuous.comp (peripheral T).continuous) (fun z => hall _) (0, -(3 * Real.pi / 4))
  obtain ⟨σ, hσ⟩ := exists_isFlatTransport_of_flat hA' R.continuous fun x => hall (R x)
  have h1 := (hco.holonomyHom_eq hA' (fun z => hall _) (fun x => hall _) hw₁ hw h10 h0 hσ).2
  rw [eq_one_of_mem_center (hco.holonomyHom_mem_center hA' hflat hw₁ h10 hm hσ) hT, eq_comm,
    mul_assoc, inv_mul_eq_one, right_eq_mul, inv_eq_one,
    hco.longitude_eq ht hu hA hflat hw₁ hw₂ hw h10 h20 h0] at h1
  have h2 : (u h)⁻¹ * (u g)⁻¹ * u h * u g = -1 := by
    have h3 : u h * u g = -(u g * u h) := Subtype.ext (by
      simp only [Unitary.coe_neg, Submonoid.coe_mul, hu, hq, neg_neg])
    rw [mul_assoc ((u h)⁻¹ * _), h3, ← mul_inv_rev, mul_neg, inv_mul_cancel]
  rw [h2, mul_neg_one, neg_mul, neg_mul, neg_eq_iff_eq_neg, mul_inv_eq_iff_eq_mul,
    mul_inv_eq_iff_eq_mul] at h1
  rw [h1, neg_one_mul, neg_mul]

/-- **Uniqueness of the flat connections.**  Flat twisted connections on an odd covering with the
same central holonomy round the meridian are equivalent. -/
theorem isGaugeEquivalent_of_isFlat (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hp : IsQuotientCoveringMap π G)
    (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
    (hq : q g * q h = -(q h * q g)) (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A)
    (hB : IsConnection (𝓡 3) q B) (hflat : ∀ x a, starCurvature e A a x = 0)
    (hflat' : ∀ x a, starCurvature e B a x = 0)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) {ε : unitary ℍ[ℝ]}
    (hε : ε ∈ Subgroup.center (unitary ℍ[ℝ]))
    (hm : layerHolonomy e φ A (0, !₂[0, -(1 / 2)]) = ε)
    (hm' : layerHolonomy e φ B (0, !₂[0, -(1 / 2)]) = ε) : IsGaugeEquivalent e.toFun q A B := by
  obtain ⟨u, hu⟩ := exists_unitary_eq (M := G) ht.norm_eq_one
  have key : ∀ {C : Form N}, IsConnection (𝓡 3) q C → (∀ x a, starCurvature e C a x = 0) →
      layerHolonomy e φ C (0, !₂[0, -(1 / 2)]) = ε → ∃ w₁ w₂ : ℝ × ℝ → unitary ℍ[ℝ],
        IsTransportPotential e C K₁ w₁ ∧ IsTransportPotential e C K₂ w₂ ∧ w₁ (0, -1) = 1 ∧
        w₂ (0, -1) = 1 ∧ w₁ (2 * Real.pi, -1) = ε⁻¹ ∧
        w₁ (0, 3) * u g * (w₂ (0, 1) * u h) = -(w₂ (0, 1) * u h * (w₁ (0, 3) * u g)) ∧
        ∀ σ : PathTransport K.complement (unitary ℍ[ℝ]), IsFlatTransport e C R σ →
          ∀ x y, Commute (σ.holonomyHom (T.basePoint 0) x) (σ.holonomyHom (T.basePoint 0) y) :=
    fun {C} hC hflat hm => by
      have hC' : InstantonFloer.Closed.IsConnection C := fun a => ⟨(hC a).1, (hC a).2.1⟩
      have hall : ∀ x, x ∈ flatPart e C := fun x => Eventually.of_forall fun y => hflat y
      obtain ⟨w₁, hw₁, h10⟩ := exists_isTransportPotential hC' K₁.continuous (fun z => hall _)
        (0, -1)
      obtain ⟨w₂, hw₂, h20⟩ := exists_isTransportPotential hC' K₂.continuous (fun z => hall _)
        (0, -1)
      have h1 : (w₁ (0, 1))⁻¹ * (w₁ (2 * Real.pi, -1))⁻¹ * w₁ (0, 1) = ε :=
        Subtype.ext ((hco.layerHolonomy_eq hC' (fun z => hall _) hw₁ h10 hs 0).symm.trans hm)
      rw [mul_assoc, inv_mul_eq_iff_eq_mul, Subgroup.mem_center_iff.1 hε, mul_left_inj,
        inv_eq_iff_eq_inv] at h1
      have h2 : w₁ (2 * Real.pi, -1) ∈ Subgroup.center (unitary ℍ[ℝ]) := h1 ▸ inv_mem hε
      exact ⟨w₁, w₂, hw₁, hw₂, h10, h20, h1, hco.mul_eq_neg hT hq ht hu hC hflat hw₁ hw₂ h10 h20 h2,
        fun σ hσ x y =>
          Subgroup.mem_center_iff.1 (hco.holonomyHom_mem_center hC' hflat hw₁ h10 h2 hσ y) _⟩
  obtain ⟨w₁, w₂, hw₁, hw₂, w10, w20, em, ea, hab⟩ := key hA hflat hm
  obtain ⟨v₁, v₂, hv₁, hv₂, v10, v20, em', eb, hab'⟩ := key hB hflat' hm'
  obtain ⟨p, hp1, hp'⟩ := (isUnitPair_of_mul_eq_neg ea).exists_conj_eq (isUnitPair_of_mul_eq_neg eb)
  exact hco.isGaugeEquivalent hp ht hu hA hB hflat hflat' hw₁ hw₂ hv₁ hv₂ w10 w20 v10 v20
    (c := ⟨p, mem_unitary_of_norm hp1⟩) (by rw [em, em', Subgroup.mem_center_iff.1 (inv_mem hε)])
    (Subtype.ext (hp' 0)) (Subtype.ext (hp' 1)) hab hab'

end FurtherProofs.PropertyP

end
