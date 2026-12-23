/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Finiteness
import Canon.Lemmas.Cluster.Scattering.PrincipalWall
import Canon.Lemmas.FurtherTheorems.ThetaBases.ChamberHull
import Canon.Lemmas.FurtherTheorems.ThetaBases.IntegralPoints
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.ClusterMonomials
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.PrincipalMatrix
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.PrincipalRun

/-!
# The set `Θ` and the chambers of the cluster complex

The inside of a chamber of the cluster complex lies in the open cone of the vectors of its seed.  So
an exponent is in the set `Θ` exactly if finitely many broken lines for it end at a general point
inside a chamber, whatever point and chamber are taken.

## Main statements

* `FurtherTheorems.ThetaBases.exists_isChamberVectors_interior`;
* `FurtherTheorems.ThetaBases.mem_thetaIndexSet_iff_finite`: Proposition 7.1 of Gross, Hacking, Keel
  and Kontsevich.
-/

namespace FurtherTheorems.ThetaBases

open Cluster Matrix FockGoncharov

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ι → ℕ+} {ε : Matrix ι ι ℤ}
  {F : Type*} [Field F] {P : Set F} {y : ι ⊕ ι → F}

/-- The inside of a cluster chamber lies in the open cone of the vectors of its seed. -/
theorem exists_isChamberVectors_interior
    (hε : ∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (hrank : IsScaledFullRank (Sum.elim d d)
      ((fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val :
        Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ))
    (hP : IsPositivePart P) (hy : ∀ t, y t ∈ P) (ks : List ex) :
    ∃ T w, IsChamberVectors T y ((fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val :
        Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ) w ∧
      ∀ Q : ι ⊕ ι → ℝ, Q ∘ Sum.inl ∈ interior (fockGoncharovChamber ε ks) →
        Q ∈ chamberCone (ex.map Function.Embedding.inl) (Sum.elim d d) w := by
  obtain ⟨w, hw, hsum⟩ := exists_isChamberVectors_principalARun hP (ks.map firstIndex) hrank hy
  refine ⟨_, w, hw, fun Q hQ => mem_chamberCone_of_mem_interior
    (fun i => hw.apply_of_notMem (by simp)) ?_ (interior_fockGoncharovChamber_subset hε ks hQ)⟩
  rintro _ ⟨g, hg, rfl⟩
  have hrun := tropicalXRun_fromBlocks_inl ε ks (Sum.elim g 0)
  refine ⟨g, _, rfl, fun i hi => (hrun i).symm ▸ hg i hi, hsum _ fun t ht => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ht
  exact (hrun i).symm ▸ hg i hi

/-- Finitely many broken lines end at a general point in the open cone of the vectors of a seed
exactly if this is so at a general point of the positive chamber. -/
theorem finite_multiplierBrokenLine_iff {κ : Type*} [Fintype κ] [DecidableEq κ] {ex : Finset κ}
    {D : κ → ℕ+} {A B : Matrix κ ex ℤ} {k : Type*} [Field k] [CharZero k]
    {𝔇 : ScatteringDiagram A k} (h : 𝔇.IsClusterDiagram D) (hA : A = scaledMatrix D B)
    (hB : IsScaledFullRank D B) {T x : κ → F} {v : κ → κ → ℤ} (hv : IsChamberVectors T x B v)
    (g : κ → ℤ) {z : κ → ℝ} (hz : IsGenericOn 0 z) (hzv : z ∈ chamberCone ex D v) {Q : κ → ℝ}
    (hQ : IsGenericOn 0 Q) (hQpos : ∀ i ∈ ex, 0 < Q i) :
    Finite (MultiplierBrokenLine 𝔇 D (dualBasisPoint D g) z) ↔
      Finite (MultiplierBrokenLine 𝔇 D (dualBasisPoint D g) Q) := by
  subst hA
  obtain ⟨𝔇₀, h₀⟩ := hB.exists_isClusterDiagram
  have hm := isMultiplierExponent_dualBasisPoint D g
  have hinj := injective_wallExponent_scaledMatrix hB
  have hs : ∀ {y}, IsGenericOn 0 y →
      Function.support ((𝔇.rescale D).lineSum 1 (dualBasisPoint D g) y) =
        Function.support ((𝔇₀.rescale D).lineSum 1 (dualBasisPoint D g) y) := fun hy => by
    ext ν
    rw [Function.mem_support, Function.mem_support, ← algebraMap_lineSum h₀ h ν _
      (hy.isArrivalPoint _), map_ne_zero]
  rw [h.finite_iff_finite_support_lineSum hinj hz hm,
    h.finite_iff_finite_support_lineSum hinj hQ hm, hs hz, hs hQ,
    hv.finite_support_lineSum_iff hB h₀ g hz hzv hQ hQpos]

/-- **The set `Θ` and the chambers** (Proposition 7.1 of the source): a point is in `Θ` exactly if
finitely many broken lines for it end at a given general point inside a chamber. -/
theorem mem_thetaIndexSet_iff_finite {k : Type*} [Field k] [CharZero k]
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (hε : ∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (hrank : IsScaledFullRank (Sum.elim d d)
      ((fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val :
        Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ))
    (ks : List ex) {Q : ι ⊕ ι → ℝ} (hQ : LinearIndependent ℚ Q)
    (hQks : Q ∘ Sum.inl ∈ interior (fockGoncharovChamber ε ks)) (p : ι ⊕ ι → ℤ) :
    dualBasisPoint (Sum.elim d d) p ∈ 𝔇.thetaIndexSet h ↔
      Finite (MultiplierBrokenLine 𝔇 (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p) Q) := by
  have hpos : IsPositivePart {x : ℚ | 0 < x} := by
    constructor <;> simp +contextual [add_pos]
  obtain ⟨T, w, hw, hcone⟩ := exists_isChamberVectors_interior hε hrank hpos
    (y := fun _ => 1) (by simp) ks
  have hiff : ∀ z ∈ interior (positiveChamber (ex.map Function.Embedding.inl)),
      LinearIndependent ℚ z →
        (Finite (MultiplierBrokenLine 𝔇 (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p) Q) ↔
          Finite (MultiplierBrokenLine 𝔇 (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p) z)) :=
    fun z hz hli => finite_multiplierBrokenLine_iff h (scaledMatrix_fromBlocks ex d ε).symm hrank hw
      p (.of_linearIndependent hQ) (hcone Q hQks) (.of_linearIndependent hli) fun i =>
        pos_of_mem_interior_positiveChamber hz hli
  obtain ⟨z, hz, hli⟩ := exists_mem_interior_positiveChamber
    (ex.map Function.Embedding.inl : Finset (ι ⊕ ι))
  exact ⟨fun hp => (hiff z hz hli).2 (hp.2 z hz hli), fun hfin =>
    ⟨isMultiplierExponent_dualBasisPoint _ p, fun z hz hli => (hiff z hz hli).1 hfin⟩⟩

end FurtherTheorems.ThetaBases
