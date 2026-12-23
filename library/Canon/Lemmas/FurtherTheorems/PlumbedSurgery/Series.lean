import Canon.ChernSimons.UnitaryPlumbing
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Framing
import Canon.Lemmas.GukovManolescu.PlumbingSeries

/-!
# The lattice sum of a plumbed knot

The series of a plumbed knot is a sum over the relative spinᶜ labels of the tree with the leaf of
the knot.  For a unimodular tree these are the labels of the tree without the leaf, with one more
edge.

## Main results

* `FurtherTheorems.PlumbedSurgery.eq_seifertCoefficient`: the surgery coefficient of a chain.
* `FurtherTheorems.PlumbedSurgery.finsum_knotWeight_eq`: the two forms of the lattice sum.
-/

open Matrix Plumbing

namespace FurtherTheorems.PlumbedSurgery

variable {s : ℕ} {Γ : Plumbing.Graph s} {v : Fin s} {m : ℤ}

/-- If the weight `m` of a leaf gives the Seifert framing, a chain that expands `p / r + m` has the
surgery coefficient `p / r`. -/
theorem eq_seifertCoefficient (hdet : Γ.linkingMatrix.det ≠ 0)
    (hm : (m : ℚ) = (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v) {p : ℤ} {r : ℕ} (hr : 0 < r)
    {n : ℕ} {w : Fin (n + 1) → ℤ}
    (hw : (p + r * m) * (chainPair (List.ofFn w)).2 = r * (chainPair (List.ofFn w)).1) :
    (((p : ℚ) / r : ℚ) : WithTop ℚ) = Γ.seifertCoefficient v w := by
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hQ : (chainPair (List.ofFn w)).2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at hw
    exact FurtherTheory.chainPair_ne_zero _ h0 (hw.resolve_left hr')
  rw [Γ.seifertCoefficient_eq_of_det_ne_zero hdet, if_neg hQ, WithTop.coe_inj, chainFraction, ← hm]
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hQ' : ((chainPair (List.ofFn w)).2 : ℚ) ≠ 0 := by exact_mod_cast hQ
  have hw' : ((p : ℚ) + r * m) * (chainPair (List.ofFn w)).2 = r * (chainPair (List.ofFn w)).1 := by
    exact_mod_cast hw
  field_simp
  linarith

/-- The rows of the tree with a leaf, at a vector that vanishes on the leaf. -/
theorem mulVec_snoc_zero (z : Fin s → ℤ) :
    (Γ.attachChain v ![m]).linkingMatrix *ᵥ (Fin.snoc z 0 : Fin (s + 1) → ℤ) =
      Fin.snoc (Γ.linkingMatrix *ᵥ z) (z v) := by
  have hid : ∀ {n : ℕ} (G : Plumbing.Graph n), G.linkingMatrix.map (Int.cast : ℤ → ℤ) =
      G.linkingMatrix := fun G => by ext; simp
  have hz : (Fin.snoc z 0 : Fin (s + 1) → ℤ) = Fin.append z ![0] := funext fun i => by
    induction i using Fin.lastCases with
    | last => simp [Fin.append, Fin.addCases]
    | cast i =>
      exact (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ _).trans (Fin.append_left z ![0] i).symm
  rw [hz]
  funext i
  induction i using Fin.lastCases with
  | last =>
    have h := Γ.linkingMatrix_attachChain_mulVec_natAdd v ![m] z ![0] 0
    rw [hid] at h
    rw [Fin.snoc_last]
    refine h.trans ?_
    simp [chainRow, Fin.snoc]
  | cast i =>
    have h := Γ.linkingMatrix_attachChain_mulVec_castAdd v ![m] z ![0] i
    rw [hid, hid] at h
    rw [Fin.snoc_castSucc]
    exact h.trans (by simp)

/-- The relative labels that vanish on the leaf. -/
theorem isSpinCLabel_iff (hdet : IsUnit Γ.linkingMatrix.det) (z : Fin s → ℤ) :
    (Γ.attachChain v ![m]).IsSpinCLabel
        ((Γ.attachChain v ![m]).linkingMatrix *ᵥ (Fin.snoc z 0 : Fin (s + 1) → ℤ)) ↔
      Γ.IsKnotLabel v (Γ.linkingMatrix *ᵥ z) := by
  have hc : ∀ i : Fin s, (Γ.attachChain v ![m]).degree i.castSucc = Γ.knotDegree v i :=
    fun i => Graph.degree_attachChain_castAdd Γ v ![m] i
  have hl : (Γ.attachChain v ![m]).degree (Fin.last s) = 1 :=
    (Graph.degree_attachChain_natAdd Γ v ![m] 0).trans (if_pos rfl)
  rw [mulVec_snoc_zero]
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · have := h i.castSucc
    rwa [Fin.snoc_castSucc, hc] at this
  · induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, hl]
      have := Graph.odd_knotPower hdet h
      rw [Graph.knotPower, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at this
      exact Int.odd_iff.1 this
    | cast i =>
      rw [Fin.snoc_castSucc, hc]
      exact h i

/-- **The two forms of the lattice sum.**  The relative spinᶜ labels of the tree with a leaf that
come from a vector `y` with `0` on the leaf are the labels of the tree with one more edge. -/
theorem finsum_knotWeight_eq (hdet : IsUnit Γ.linkingMatrix.det) (k : ℤ) (d e : ℚ) :
    ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧ Γ.knotPower v l = k ∧ Γ.knotExponent l + d = e},
        Γ.knotWeight v l =
      ∑ᶠ y ∈ {y : Fin (s + 1) → ℤ | y (Fin.last s) = 0 ∧
          (Γ.attachChain v ![m]).IsSpinCLabel ((Γ.attachChain v ![m]).linkingMatrix *ᵥ y) ∧
          ((Γ.attachChain v ![m]).linkingMatrix *ᵥ y) (Fin.last s) = k ∧
          d - ((y ⬝ᵥ (Γ.attachChain v ![m]).linkingMatrix *ᵥ y : ℤ) : ℚ) / 4 = e},
        ∏ i : Fin s, vertexCoeff ((Γ.attachChain v ![m]).degree i.castSucc)
          (((Γ.attachChain v ![m]).linkingMatrix *ᵥ y) i.castSucc) := by
  have hinv : ∀ l, Γ.linkingMatrix *ᵥ (Γ.linkingMatrix⁻¹ *ᵥ l) = l := fun l => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hinv' : ∀ z, Γ.linkingMatrix⁻¹ *ᵥ (Γ.linkingMatrix *ᵥ z) = z := fun z => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hdot : ∀ z : Fin s → ℤ, d - (((Fin.snoc z 0 : Fin (s + 1) → ℤ) ⬝ᵥ
      (Γ.attachChain v ![m]).linkingMatrix *ᵥ (Fin.snoc z 0 : Fin (s + 1) → ℤ) : ℤ) : ℚ) / 4 =
      Γ.knotExponent (Γ.linkingMatrix *ᵥ z) + d := fun z => by
    rw [mulVec_snoc_zero, Graph.knotExponent, hinv', dotProduct_comm _ z,
      show (Fin.snoc z 0 : Fin (s + 1) → ℤ) ⬝ᵥ Fin.snoc (Γ.linkingMatrix *ᵥ z) (z v) =
        z ⬝ᵥ Γ.linkingMatrix *ᵥ z by simp [dotProduct, Fin.sum_univ_castSucc]]
    ring
  refine finsum_mem_eq_of_bijOn (fun l => Fin.snoc (Γ.linkingMatrix⁻¹ *ᵥ l) 0) ⟨?_, ?_, ?_⟩ ?_
  · rintro l ⟨h1, h2, h3⟩
    refine ⟨Fin.snoc_last _ _, (isSpinCLabel_iff hdet _).2 ((hinv l).symm ▸ h1), ?_, ?_⟩
    · rw [mulVec_snoc_zero, Fin.snoc_last]
      exact h2
    · rw [hdot, hinv, h3]
  · intro l _ l' _ h
    rw [← hinv l, ← hinv l', (Fin.snoc_injective2 h).1]
  · rintro y ⟨h0, h1, h2, h3⟩
    obtain ⟨z, rfl⟩ : ∃ z : Fin s → ℤ, y = Fin.snoc z 0 :=
      ⟨Fin.init y, by rw [← h0, Fin.snoc_init_self]⟩
    refine ⟨Γ.linkingMatrix *ᵥ z, ⟨(isSpinCLabel_iff hdet _).1 h1, ?_, (hdot z).symm.trans h3⟩, ?_⟩
    · rw [mulVec_snoc_zero, Fin.snoc_last] at h2
      rw [Graph.knotPower, hinv', h2]
    · simp only [hinv']
  · rintro l -
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mulVec_snoc_zero, Fin.snoc_castSucc, hinv,
      show (Γ.attachChain v ![m]).degree i.castSucc = Γ.knotDegree v i from
        Graph.degree_attachChain_castAdd Γ v ![m] i]

end FurtherTheorems.PlumbedSurgery
