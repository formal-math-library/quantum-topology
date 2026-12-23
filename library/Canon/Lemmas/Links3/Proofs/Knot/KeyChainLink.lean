/-
The key chain with two keys in the 3-sphere and the official key-chain link.
-/
import Canon.Lemmas.Knot.KeyChainSphere
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChain

/-!
# The key chain with two keys

The link `Manifold3.KeyChain.link` consists of the great circle `z₂ = 0` of the 3-sphere and the
circles `z₁ = 0` and `z₁ = 3/16`.  Its points form a set that is ambient isotopic to the official
key-chain link with two keys, `Knot.keyChainLink 2`.

## Main results

* `Published3.Links.KeyChain.ambientIsotopic_link_keyChainLink`: the agreement.
-/

open Set Metric

noncomputable section

namespace Published3.Links.KeyChain

open Knot Manifold3.KeyChain

/-- The three circles of the key chain, in the coordinates of the sphere. -/
theorem coe_link (i : Fin 3) (t : ℝ) : (link i t : EuclideanSpace ℝ (Fin 4)) =
    ![Manifold.swapPairs (coordFun (t, 0)), coordFun (t, 0),
      coordFun (t, ((3 / 4 : ℝ) : ℂ))] i := by
  have h := norm_discPoint_lt i (t, 0)
  change (tubeFun i (t, 0)).1 = _
  fin_cases i <;> simp only [tubeFun, discPoint, centre, squash_zero, add_zero, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at h ⊢
  exacts [coe_coSphereCoord h, coe_sphereCoord h, coe_sphereCoord h]

/-- The points of the key chain. -/
theorem mem_iUnion_range_link {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ ⋃ i, range (link i) ↔
      (x.1 2 = 0 ∧ x.1 3 = 0) ∨ (x.1 0 = 0 ∧ x.1 1 = 0) ∨ (x.1 0 = 3 / 16 ∧ x.1 1 = 0) := by
  constructor
  · rw [mem_iUnion]
    rintro ⟨i, t, rfl⟩
    rw [coe_link]
    fin_cases i
    · exact Or.inl (by simp [coordFun, Manifold.swapPairs_apply])
    · exact Or.inr (Or.inl (by simp [coordFun]))
    · exact Or.inr (Or.inr (by simp [coordFun]; norm_num))
  · intro hx
    rcases exists_sphereCoord_eq x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, h⟩
    · exfalso
      have h4 : ‖((φ, z) : ℝ × ℂ).2‖ < 4 := mem_ball_zero_iff.1 hz.1
      have hr := (Real.sqrt_pos.2 (radicand_pos h4)).ne'
      rw [coe_sphereCoord h4] at hx
      simp only [coordFun, Matrix.cons_val, mul_eq_zero, hr, false_or] at hx
      rcases hx with hx | hx | hx
      · have := Real.cos_sq_add_sin_sq φ
        simp [hx.1, hx.2] at this
      · exact hz.2 (Or.inl (Complex.ext (by simpa using hx.1) (by simpa using hx.2)))
      · exact hz.2 (Or.inr (Complex.ext (by simp; linarith [hx.1]) (by simpa using hx.2)))
    · exact mem_iUnion.2 ⟨i, t, h⟩

/-- **The key chain with two keys is the official key-chain link**, up to an ambient isotopy. -/
theorem ambientIsotopic_link_keyChainLink :
    AmbientIsotopic (⋃ i, range (link i)) (keyChainLink 2) := by
  have h : ⋃ i, range (link i) =
      {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | p.1 2 = 0 ∧ p.1 3 = 0} ∪
        {p | ∃ j, (⟨p.1 0, p.1 1⟩ : ℂ) = ![0, 3 / 16] j} := by
    ext x
    rw [mem_iUnion_range_link]
    simp [Complex.ext_iff, Fin.exists_fin_two]
  rw [h]
  refine (ambientIsotopic_ringKeys_exchange _).trans
    (ambientIsotopic_ringKeys_keyChainLink (fun i j => ?_) (Fin.forall_fin_two.2 ?_))
  · revert i j
    norm_num [Fin.forall_fin_two]
  · norm_num

end Published3.Links.KeyChain
