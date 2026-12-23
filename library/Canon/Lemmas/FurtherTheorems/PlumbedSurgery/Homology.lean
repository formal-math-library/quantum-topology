import Canon.GukovManolescu.PlumbedComplement
import Canon.Knot.Framing
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Linking
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Lemmas.Manifold3.RationalSurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryKnotGroup
import Canon.Manifold3.HomologySphere

/-!
# Plumbed knots of homology spheres

A plumbing tree with a distinguished vertex presents a knot of the plumbed manifold of its other
vertices.  If this manifold is an integral homology sphere, the linking matrix of these vertices
has determinant `±1`.  The parallel of the tube is homologous to `k` times the meridian for the
number `k` that the linking matrix of the whole tree prescribes.

## Main results

* `FurtherTheorems.PlumbedSurgery.isUnit_det_linkingMatrix`: the determinant.
* `FurtherTheorems.PlumbedSurgery.framing_eq`: the framing of the fibre over a vertex.
-/

open Metric Knot Matrix FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.PlumbedSurgery

variable {s : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Link (𝓡 3) M 1} {U : Tube K}

/-- The linking matrix of the vertices of a plumbing tree other than the distinguished one has
determinant `±1` if their plumbed manifold is an integral homology sphere. -/
theorem isUnit_det_submatrix {G : Plumbing.Graph (s + 1)} {v₀ : Fin (s + 1)}
    (h : FurtherTheory.IsPlumbedKnotComplement G v₀ o U)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    IsUnit (G.linkingMatrix.submatrix v₀.succAbove v₀.succAbove).det := by
  obtain ⟨L, T, φ, hL, -, hφ, -⟩ := h
  obtain ⟨ε, hε, hB⟩ := FurtherTheory.exists_signs_of_isPlumbingLink hL
  have := hM.2.2.2.2.2
  have h1 := hφ.isOrientedDehnSurgery.firstHomologyOrder_eq_natAbs_det
  rw [show Manifold3.firstHomologyOrder M = 1 from Nat.card_unique] at h1
  have h2 : Manifold3.surgeryRelationMatrix (T.sublink (Fin.succAboveEmb v₀)) 0 1 =
      diagonal (fun i => ε (v₀.succAbove i)) *
        G.linkingMatrix.submatrix v₀.succAbove v₀.succAbove *
          diagonal (fun i => ε (v₀.succAbove i)) := by
    ext i j
    rw [Manifold3.surgeryRelationMatrix_apply, mul_diagonal, diagonal_mul, submatrix_apply]
    have h3 := hB (v₀.succAbove i) (v₀.succAbove j)
    rw [mul_right_comm, ← h3]
    simp only [Link.linkingMatrix, of_apply, Pi.zero_apply, Pi.one_apply, ite_self, zero_add,
      one_mul, (Fin.succAbove_right_injective (p := v₀)).eq_iff, Link.sphereLinkingNumber_sublink]
    rfl
  rw [h2, det_mul, det_mul, mul_right_comm, ← det_mul, diagonal_mul_diagonal] at h1
  simp only [hε] at h1
  rw [diagonal_one, det_one, one_mul] at h1
  exact Int.isUnit_iff_natAbs_eq.2 h1.symm

/-- **The framing of a plumbed knot.**  If the parallel of the tube is homologous to `k` times the
meridian in the complement of the knot, then `k` times the last entry of a vector is the last entry
of its image under the linking matrix of the tree, if the other entries of the image vanish. -/
theorem eq_mul_of_hasFraming {G : Plumbing.Graph (s + 1)}
    (h : FurtherTheory.IsPlumbedKnotComplement G (Fin.last s) o U) {k : ℤ} (hk : U.HasFraming 0 k)
    {β : Fin (s + 1) → ℤ} {c : ℤ} (hβ : G.linkingMatrix *ᵥ β = Pi.single (Fin.last s) c) :
    c = k * β (Fin.last s) := by
  obtain ⟨L, T, φ, hL, hT, hφ, hU⟩ := h
  obtain ⟨ε, hε, hB⟩ := FurtherTheory.exists_signs_of_isPlumbingLink hL
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube T) : PathConnectedSpace L.complement)
  have := hφ.1
  rw [show Fin.succAboveEmb (Fin.last s) = Fin.castSuccEmb from
    DFunLike.ext _ _ fun i => Fin.succAbove_last_apply i] at hφ
  obtain ⟨K', U', -, hU'⟩ := hφ.exists_pushedTube hT Fin.castSucc_ne_last
  obtain ⟨f, hf, hfb⟩ := hφ.exists_map_complement (T := T) (fun _ _ => rfl) (fun x => hU' 0 x)
  let b : L.complement := T.basePoint (Fin.last s)
  let P : ∀ i, Path (T.basePoint i) b := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨hsurj, hker⟩ := hfb b
  -- the homomorphism given by the vector
  obtain ⟨ξ, hξm, hξp⟩ := T.exists_monoidHom_linkingMatrix hT P
    fun i => ε (Fin.last s) * (ε i * β i)
  have hval : ∀ j, ξ (fundamentalGroupMulEquivOfPath (P j)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop j 0 1)))) =
        Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) (Fin.last s) c j) := by
    intro j
    rw [hξp]
    congr 1
    calc _ = ε (Fin.last s) * ε j * (G.linkingMatrix *ᵥ β) j := by
          rw [mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hB, smul_eq_mul]
          linear_combination ε (Fin.last s) * ε j * G.linkingMatrix j i * β i * hε i
      _ = _ := by
          rw [hβ]
          rcases eq_or_ne j (Fin.last s) with rfl | hj
          · rw [hε, one_mul]
          · rw [Pi.single_eq_of_ne hj, mul_zero]
  have hle : (FundamentalGroup.map f b).ker ≤ ξ.ker := by
    have : ξ.ker.Normal := inferInstance
    rw [hker fun i => P i.castSucc]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact (hval i.castSucc).trans (by simp [Fin.castSucc_ne_last])
  let ψ : FundamentalGroup K'.complement (f b) →* Multiplicative ℤ :=
    (FundamentalGroup.map f b).liftOfSurjective hsurj ⟨ξ, hle⟩
  have hψ : ∀ x, ψ (FundamentalGroup.map f b x) = ξ x := fun x =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hsurj) ⟨ξ, hle⟩ x
  -- the complement of the knot
  have hKK : ∀ t, K 0 t = K' 0 t := fun t => by
    rw [← U.core, ← U'.core, hU t 0 (by simp), hU']
  have hmem : ∀ x : ↥(Set.range (K 0))ᶜ, (x : M) ∈ K'.complement := fun x => by
    rw [Link.mem_complement]
    intro i t e
    rw [Subsingleton.elim i 0, ← hKK] at e
    exact x.2 ⟨t, e⟩
  let ι : C(↥(Set.range (K 0))ᶜ, K'.complement) :=
    ⟨fun x => ⟨x, hmem x⟩, continuous_subtype_val.subtype_mk hmem⟩
  have hbase : f b = ι (U.framingBase 0) := Subtype.ext <| by
    rw [hf]
    exact (hU 0 1 (by simp)).symm
  let χ : FundamentalGroup ↥(Set.range (K 0))ᶜ (U.framingBase 0) →* Multiplicative ℤ :=
    ψ.comp <|
      (fundamentalGroupMulEquivOfPath ((Path.refl (f b)).cast hbase.symm rfl)).toMonoidHom.comp
        (FundamentalGroup.map ι _)
  -- the values on the curves of the boundary torus
  have hcurve : ∀ (a c : ℤ) (γ : Path (U.framingBase 0) (U.framingBase 0)),
      (∀ t : unitInterval, (γ t : M) = φ (T.torusLoop (Fin.last s) a c t)) →
      χ (fromPath (Path.Homotopic.Quotient.mk γ)) = ξ (fundamentalGroupMulEquivOfPath (P _)
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop (Fin.last s) a c)))) := by
    intro a c γ hγ
    obtain ⟨ℓ, hℓ⟩ := exists_circleMap (T.torusLoop (Fin.last s) a c)
    obtain ⟨κ, hκ⟩ := exists_circleMap γ
    rw [← hψ]
    refine RepresentsLoop.map_eq ψ (ℓ := f.comp ℓ) ?_
      (((representsLoop_mulEquivOfPath_iff (P _)).2 (representsLoop_fromPath _ ℓ hℓ)).map f)
    rw [show f.comp ℓ = ι.comp κ from ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      refine Subtype.ext ((hf _).trans ?_)
      rw [hℓ, ← hγ]
      exact congrArg Subtype.val (hκ t).symm]
    exact (representsLoop_mulEquivOfPath_iff _).2 ((representsLoop_fromPath _ κ hκ).map ι)
  have hm := hcurve 1 0 (U.meridianLoop 0) fun t => by
    rw [T.coe_torusLoop]
    refine (hU _ _ (le_of_eq ?_)).trans ?_
    · rw [show (2 * Real.pi * (t : ℝ) * Complex.I : ℂ) = ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) *
        Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    · simp
  have hp := hcurve 0 1 (U.parallelLoop 0) fun t => by
    rw [T.coe_torusLoop]
    refine (hU _ _ (by simp)).trans ?_
    simp
  have h1 := congrArg (Abelianization.lift χ) hk
  rw [map_zpow, Tube.parallelHomology, Tube.meridianHomology, Abelianization.lift_apply_of,
    Abelianization.lift_apply_of, hm, hp, hval, hξm, Pi.single_eq_same, ← ofAdd_zsmul] at h1
  have h2 := Multiplicative.ofAdd.injective h1
  rw [h2, smul_eq_mul]
  linear_combination k * β (Fin.last s) * hε (Fin.last s)

variable {Γ : Plumbing.Graph s} {v : Fin s} {m : ℤ}

/-- The linking matrix of a plumbing tree has determinant `±1` if the fibre over a vertex is a
plumbed knot of an integral homology sphere. -/
theorem isUnit_det_linkingMatrix
    (h : FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s) o U)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) : IsUnit Γ.linkingMatrix.det := by
  convert isUnit_det_submatrix h hM using 2
  ext i j
  simp only [submatrix_apply, Fin.succAbove_last, Plumbing.Graph.linkingMatrix, of_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    exact (Plumbing.Graph.weight_attachChain_castAdd ..).symm
  · rw [if_neg hij, if_neg (fun e => hij (Fin.castSucc_injective _ e))]
    classical
    exact if_congr (Plumbing.Graph.adj_attachChain_castAdd_castAdd ..).symm rfl rfl

/-- **The framing of a fibre.**  The parallel given by a leaf of weight `m` at the vertex `v` of a
plumbing tree with linking matrix `M` is homologous to `m - (M⁻¹)_{vv}` times the meridian. -/
theorem framing_eq
    (h : FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s) o U)
    (hdet : Γ.linkingMatrix.det ≠ 0) {k : ℤ} (hk : U.HasFraming 0 k) :
    (k : ℚ) = m - (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v := by
  set D := Γ.linkingMatrix.det with hD
  set x : Fin s → ℤ := -(Γ.linkingMatrix.adjugate *ᵥ Pi.single v 1) with hx
  have hMx : Γ.linkingMatrix *ᵥ x = -Pi.single v D := by
    rw [hx, mulVec_neg, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, ← Pi.single_smul,
      smul_eq_mul, mul_one]
  have hid : ∀ {n : ℕ} (G : Plumbing.Graph n), G.linkingMatrix.map (Int.cast : ℤ → ℤ) =
      G.linkingMatrix := fun G => by ext; simp
  have hβ : (Γ.attachChain v ![m]).linkingMatrix *ᵥ (Fin.append x ![D] : Fin (s + 1) → ℤ) =
      Pi.single (Fin.last s) (m * D + x v) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have h1 := Γ.linkingMatrix_attachChain_mulVec_castAdd v ![m] x ![D] i
      rw [hid, hid, hMx] at h1
      rw [h1, Pi.neg_apply, Pi.single_apply,
        Pi.single_eq_of_ne (show Fin.castAdd 1 i ≠ Fin.last s from (Fin.castSucc_lt_last i).ne)]
      exact neg_add_cancel _
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      have h1 := Γ.linkingMatrix_attachChain_mulVec_natAdd v ![m] x ![D] 0
      rw [hid] at h1
      rw [h1, show Fin.natAdd s (0 : Fin 1) = Fin.last s from rfl, Pi.single_eq_same]
      simp [Plumbing.chainRow, Fin.snoc]
  have h1 := eq_mul_of_hasFraming h hk hβ
  rw [show Fin.last s = Fin.natAdd s (0 : Fin 1) from rfl, Fin.append_right] at h1
  have hDQ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.2 hdet
  have hinv : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v = -(x v : ℚ) / D := by
    have h2 : Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) =
      (Int.castRingHom ℚ).mapMatrix Γ.linkingMatrix := rfl
    rw [h2, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Ring.inverse_eq_inv']
    simp [hx, hD, div_eq_inv_mul]
  rw [hinv]
  have h3 : (m : ℚ) * D + x v = k * D := by exact_mod_cast h1
  field_simp
  linarith

end FurtherTheorems.PlumbedSurgery

end
