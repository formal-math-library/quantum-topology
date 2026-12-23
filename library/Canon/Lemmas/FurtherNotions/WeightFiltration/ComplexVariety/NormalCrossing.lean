/-
The local form of normal crossings divisors.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.Variety
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Transverse

/-!
# Normal crossings near a point

A set of points of a nonsingular variety is a normal crossings divisor when near each pair of
coframes it is the zero set of a product of functions, those of which that vanish there have
independent differentials.

## Main results

* `FurtherNotions.isNormalCrossing_of_isCrossingAt`
-/

open Filter Module Module.Grassmannian Set Topology

namespace FurtherNotions

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- A set of points is a normal crossings divisor when its coframes are one near each coframe. -/
theorem isNormalCrossing_of_isCrossingAt {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} {D : Set S}
    (h : ∀ A ∈ coframeSpace S,
      IsCrossingAt (coframeSpace S) (coframeSpace (Subtype.val '' D)) A) : IsNormalCrossing D := by
  intro A hA
  obtain ⟨m, f, hf, ⟨r, g, hg, hgS, hs⟩, hD⟩ := h A hA
  -- the functions that vanish at `A`
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin {k // f k A = 0}
  let G (B : Fin a ⊕ Fin b → Fin n → ℂ) : (Fin r → ℂ) × (Fin s → ℂ) :=
    (g B, fun j => f (e.symm j) B)
  have hG : ContDiffAt ℂ 1 G A := hg.prodMk (contDiffAt_pi.2 fun j => hf _)
  have hsurj : Function.Surjective (fderiv ℂ G A) := fun ⟨u, v⟩ => by
    classical
    obtain ⟨w, hw, hwv⟩ := hs u fun k => if hk : f k A = 0 then v (e ⟨k, hk⟩) else 0
    have hd : HasFDerivAt G ((fderiv ℂ g A).prod
        (ContinuousLinearMap.pi fun j => fderiv ℂ (f (e.symm j)) A)) A :=
      (hg.differentiableAt one_ne_zero).hasFDerivAt.prodMk
        (hasFDerivAt_pi.2 fun j => ((hf _).differentiableAt one_ne_zero).hasFDerivAt)
    refine ⟨w, ?_⟩
    rw [hd.fderiv]
    refine Prod.ext hw (funext fun j => ?_)
    have := hwv (e.symm j) (e.symm j).2
    rw [dif_pos (e.symm j).2] at this
    simpa using this
  have hne : ∀ᶠ B in 𝓝 A, ∀ k, f k A ≠ 0 → f k B ≠ 0 := eventually_all.2 fun k => by
    by_cases hk : f k A = 0
    · exact Eventually.of_forall fun B hB => absurd hk hB
    · exact ((hf k).continuousAt.eventually_ne hk).mono fun B hB _ => hB
  obtain ⟨U, hU, hUo, hAU⟩ := eventually_nhds_iff.1 ((hG.eventually (by simp)).and
    ((((hG.fderiv_right (m := 0) (by simp)).continuousAt).eventually
      (isOpen_setOf_surjective.mem_nhds hsurj)).and (hgS.and (hD.and hne))))
  refine ⟨U, r, s, G, hUo, hAU, fun B hB => (hU B hB).1.contDiffWithinAt,
    fun B hB => (hU B hB).2.1, ?_, ?_⟩
  · ext B
    exact ⟨fun hB => ⟨hB.2, (hU B hB.2).2.2.1.1 hB.1⟩, fun hB => ⟨(hU B hB.1).2.2.1.2 hB.2, hB.1⟩⟩
  · ext B
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, G]
    constructor
    · rintro ⟨hB, hBU⟩
      obtain ⟨-, -, hBS, hBD, hne⟩ := hU B hBU
      have hBS' : B ∈ coframeSpace S := hB.imp fun W h => ⟨Subtype.coe_image_subset S D h.1, h.2⟩
      obtain ⟨k, hk⟩ := (hBD hBS').1 hB
      exact ⟨hBU, hBS.1 hBS', e ⟨k, not_imp_not.1 (hne k) hk⟩, by simpa using hk⟩
    · rintro ⟨hBU, hB, j, hj⟩
      obtain ⟨-, -, hBS, hBD, -⟩ := hU B hBU
      exact ⟨(hBD (hBS.2 hB)).2 ⟨_, hj⟩, hBU⟩

end FurtherNotions
