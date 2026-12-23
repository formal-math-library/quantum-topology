/-
The number of solutions on a twisted space on which the group acts through an automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.IsometryLaw
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Count

/-!
# The number of solutions with other labels

If the group acts on a twisted space through an automorphism, then the number of solutions with
insertions stays.  So it only depends on the span of the two classes modulo two which give the
covering.

## Main definitions

* `FurtherProofs.PropertyP.Slicing.relabel S σ`: the necks with the action through `σ`.

## Main results

* `FurtherProofs.PropertyP.IsCountData.relabel`: the data from which the number is computed.
* `FurtherProofs.PropertyP.number_relabel`: the number.
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {w : ℍ[ℝ]} {ε : (Fin 2 → ℤˣ) → ℝ}

/-- The necks of the space on which the group acts through an automorphism. -/
def Slicing.relabel {r : ℝ} (S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r)
    (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)) :
    Slicing (Fin 2 → ℤˣ) (X.relabel σ).isLocalFrameOn (X.relabel σ).time r :=
  { S with
    isNeckSystem :=
      { S.isNeckSystem with
        smul_mem := fun g => S.isNeckSystem.smul_mem (σ g)
        smul_mem_neck := fun k g => S.isNeckSystem.smul_mem_neck k (σ g)
        isPreconnected := fun k O hO hO' hT => by
          have h1 : Continuous (Quotient.map (sa := MulAction.orbitRel (Fin 2 → ℤˣ) X)
              (sb := MulAction.orbitRel (Fin 2 → ℤˣ) (X.relabel σ)) id (by
                rintro _ y ⟨g, rfl⟩
                exact ⟨σ.symm g, congrArg (· • y) (σ.apply_symm_apply g)⟩)) :=
            continuous_id.quotient_map' _
          have h2 := (S.isNeckSystem.isPreconnected k O hO hO' hT).image _ h1.continuousOn
          rwa [image_image] at h2 }
    time_smul := fun l g => S.time_smul l (σ g) }

theorem Perturbation.IsSlicedBy.relabel {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {r : ℝ}
    {S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r} (hP : P.IsSlicedBy S)
    (h : IsLabelTurn σ w ε) : (P.relabel h).IsSlicedBy (S.relabel σ) := by
  have h1 : ∀ B : Fin 4 → X → ℍ[ℝ], ∃ A, turned w A = B := fun B =>
    ⟨turned w⁻¹ B, turned_turned_inv h.ne_zero B⟩
  refine ⟨⟨fun {A a} hA ha h0 => ?_, fun {A a} {φ : X → ℝ} hA ha hφ => ?_⟩,
    hP.le_of_mem⟩
  · obtain ⟨A, rfl⟩ := h1 A
    obtain ⟨a, rfl⟩ := h1 a
    have h2 : P.deriv A a = 0 := hP.isSliced.deriv_eq_zero (h.isConnection_iff.1 hA)
      (h.isConnection_iff.1 ha) fun i x hx => by simpa [turned, h.ne_zero] using h0 i x hx
    refine funext fun i => funext fun x => (P.relabel_deriv h A a i x).trans ?_
    rw [h2]
    exact (congrArg (· * w⁻¹) (mul_zero w)).trans (zero_mul _)
  · obtain ⟨A, rfl⟩ := h1 A
    obtain ⟨a, rfl⟩ := h1 a
    have h2 : IsSliceFunction (𝓡 4) (Fin 2 → ℤˣ) S.time S.neck φ :=
      ⟨hφ.contMDiff, fun g x => (congrArg (fun g => φ (g • x)) (σ.apply_symm_apply g).symm).trans
        (hφ.smul (σ.symm g) x), hφ.eq_of_mem⟩
    have h3 : (fun i x => φ x • turned w a i x) = turned w fun i x => φ x • a i x := by
      funext i x
      simp [turned]
    have h4 (i : Fin 3) (x : X) : w * P.deriv A (fun i x => φ x • a i x) i x * w⁻¹ =
        φ x • (w * P.deriv A a i x * w⁻¹) := by
      rw [hP.isSliced.deriv_smul (h.isConnection_iff.1 hA) (h.isConnection_iff.1 ha) h2,
        mul_smul_comm, smul_mul_assoc]
    exact funext fun i => funext fun x =>
      ((congrArg (fun b => (P.relabel h).deriv (turned w A) b i x) h3).trans
        (P.relabel_deriv h A _ i x)).trans ((h4 i x).trans
          (congrArg (φ x • ·) (P.relabel_deriv h A a i x)).symm)

theorem IsFreePart.relabel {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {W : Set X}
    (hW : IsFreePart X P W) (h : IsLabelTurn σ w ε) : IsFreePart (X.relabel σ) (P.relabel h) W :=
  { hW with smul_mem := fun g => hW.smul_mem (σ g) }

theorem IsTrivialFarOut.relabel {A : Fin 4 → X → ℍ[ℝ]} (hA : IsTrivialFarOut X A)
    (h : IsLabelTurn σ w ε) : IsTrivialFarOut (X.relabel σ) (turned w A) where
  isConnection := h.isConnection_iff.2 hA.isConnection
  exists_norm_le := hA.exists_norm_le.imp fun K hK i x =>
    (norm_turned (M := X) h.ne_zero A i x).trans_le (hK i x)
  exists_gaugeTransform := by
    obtain ⟨u, R, hu⟩ := hA.exists_gaugeTransform
    refine ⟨fun x : X => w * u x * w⁻¹, R, fun (x : X) hx => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu x hx
    refine ⟨(ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] w w⁻¹).contMDiff.contMDiffAt.comp x h1, ?_,
      fun g => ?_, fun i => ?_⟩
    · show ‖w * u x * w⁻¹‖ = 1
      simp [h.norm_eq_one, h2]
    · refine (eq_mul_inv_iff_mul_eq₀ (X.isTwist.ne_zero g)).1 (Eq.trans ?_ (h.conj_eq g (u x)))
      rw [← h3, mul_inv_cancel_right₀ (X.isTwist.ne_zero _)]
      rfl
    · refine (gaugeTransform_turned_apply (e := X.frame) h.ne_zero (h1.mdifferentiableAt (by simp))
        A i).trans ?_
      rw [turned, h4, mul_zero, zero_mul]

section Places

variable {l : List (Place X.toPiece)} {κ : Type}
  {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ} (h : IsLabelTurn σ w ε)

include h

/-- **Insertions at places** with other labels. -/
theorem Insertions.IsAt.relabel (hC : C.IsAt l) :
    ((C.relabel h).reindex (finCongr (List.length_map (Place.relabel σ)))).IsAt
      (l.map (Place.relabel σ)) := by
  set e := finCongr (l.length_map (Place.relabel σ))
  have h1 : ∀ i, (l.map (Place.relabel σ)).get i = (l.get (e i)).relabel σ := fun i => by
    simp [e]
  exact
  { smul_mem_region := fun i g => hC.smul_mem_region (e i) (σ g)
    smul_mem_domain := fun i g => hC.smul_mem_domain (e i) (σ g)
    domain_subset := fun i => by
      rw [h1]
      exact hC.domain_subset (e i)
    zeros_subset := fun i => by
      rw [h1]
      exact hC.zeros_subset (e i)
    apply_smul := fun i g => hC.apply_smul (e i) (σ g)
    isCompact := fun i => by
      rw [h1]
      exact hC.isCompact (e i)
    disjoint_domain := fun hij => hC.disjoint_domain (e.injective.ne hij)
    disjoint_region := fun hij => hC.disjoint_region (e.injective.ne hij) }

variable [Fintype κ] {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {A₀ : Fin 4 → X → ℍ[ℝ]}

/-- **Data for the number of solutions** with other labels. -/
theorem IsCountData.relabel (hC : IsCountData X l P C A₀) :
    IsCountData (X.relabel σ) (l.map (Place.relabel σ)) (P.relabel h)
      ((C.relabel h).reindex (finCongr (List.length_map (Place.relabel σ)))) (turned w A₀) := by
  obtain ⟨r, S, hS⟩ := hC.exists_isSlicedBy
  obtain ⟨W, hW, hCW⟩ := hC.exists_isFreePart
  obtain ⟨D, hD, hD'⟩ := hC.exists_index_eq
  exact
  { hasCompactDomain := hC.hasCompactDomain
    exists_isSlicedBy := ⟨r, S.relabel σ, hS.relabel h⟩
    isAdmissible := (hC.isAdmissible.relabel h).reindex _
    isAt := hC.isAt.relabel h
    exists_isFreePart := ⟨W, hW.relabel h, fun i => hCW _⟩
    isInGeneralPosition := (h.isInGeneralPosition hC.isAdmissible hC.isInGeneralPosition).reindex _
    isTrivialFarOut := hC.isTrivialFarOut.relabel h
    exists_index_eq := by
      obtain ⟨T, hT⟩ := h.exists_turnJets (X := X)
      obtain ⟨S, hS⟩ := h.exists_turnLp (X := X)
      refine ⟨S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap, fun J a ha =>
        ((h.isLinearization_iff hT hS).2 hD J a ha).trans (.of_forall fun x =>
          congrArg (_ + ·) (congrFun (congrArg selfDualForm (funext₂ fun i y => ?_)) x)), ?_⟩
      · exact (congrArg (· * w⁻¹) (mul_zero w)).trans (zero_mul _)
      · exact (index_equiv_comp_equiv D.toLinearMap T.symm.toLinearEquiv S.toLinearEquiv).trans
          (hD'.trans (congrArg (fun n : ℕ => 2 * (n : ℤ)) (List.length_map _).symm)) }

end Places

/-- **The number of solutions does not depend on the labels.** -/
theorem number_relabel (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)) (hX : X.IsConnected)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) :
    number (X.relabel σ) (l.map (Place.relabel σ)) = number X l := by
  have h1 : ∀ {X : TwistedSpace} {l : List (Place X.toPiece)} (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)),
      (∃ N, IsCount X l N) → ∃ N, IsCount (X.relabel σ) (l.map (Place.relabel σ)) N := by
    rintro X l σ ⟨N, κ, _, P, C, A₀, hC, -⟩
    obtain ⟨w, ε, h⟩ := exists_isLabelTurn σ
    exact ⟨_, κ, _, _, _, _, hC.relabel h, rfl⟩
  have h2 : ∀ τ, τ = .refl _ → (∃ N, IsCount (X.relabel τ) (l.map (Place.relabel τ)) N) →
      ∃ N, IsCount X l N := by
    rintro _ rfl h
    have h3 : l.map (Place.relabel (.refl _)) = l := List.map_id l
    exact h3 ▸ h
  by_cases h3 : ∃ N, IsCount X l N
  · obtain ⟨N, κ, _, P, C, A₀, hC, -⟩ := h3
    obtain ⟨w, ε, h⟩ := exists_isLabelTurn σ
    rw [← hC.insertionCount_eq hX hl]
    exact ((hC.relabel h).number_eq (hC.isAdmissible.relabel h) (hX.relabel σ)
      (hl.relabel σ)).trans (h.insertionCount_eq hC.isAdmissible hC.hasCompactDomain
        hC.isTrivialFarOut.exists_norm_le)
  · have h4 : number X l = 0 := dif_neg h3
    have h5 : (l.map (Place.relabel σ)).map (Place.relabel σ.symm) =
        l.map (Place.relabel (σ.symm.trans σ)) := List.map_map
    exact (dif_neg fun h6 => h3 (h2 _ σ.symm_trans_self (h5 ▸ h1 σ.symm h6))).trans h4.symm

end FurtherProofs.PropertyP
