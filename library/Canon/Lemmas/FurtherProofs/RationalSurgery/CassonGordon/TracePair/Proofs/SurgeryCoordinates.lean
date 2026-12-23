/-
The pieces of a surgery on a knot of the 3-sphere, read on the circle.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.RadialDiffeo
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery

/-!
# A surgery on a knot read on the circle

The complement of the knot embeds into the surgered manifold by a local diffeomorphism, the new
solid torus is a tube, and the gluing of the two is given by monomials in points of the circle.

## Main results

* `Knot.CassonGordon.exists_surgeryCoordinates`.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q : ℤ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- A point of the plane with given radius and direction, as an exponential. -/
theorem mul_circleExp_eq_exp {m : ℝ} (hm : 0 < m) (θ : ℝ) :
    (m : ℂ) * (Circle.exp θ : ℂ) = Complex.exp ((Real.log m : ℂ) + (θ : ℂ) * Complex.I) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hm, Circle.coe_exp]

/-- An integral power of an exponential point of the circle. -/
theorem circleExp_zpow (t : ℝ) (k : ℤ) : Circle.exp t ^ k = Circle.exp (k * t) := by
  apply Circle.coe_injective
  rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- **The coordinates of a surgery.** -/
theorem exists_surgeryCoordinates
    (h : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM) :
    ∃ (e : ↥K.complement → M) (H : ℂ × Circle → M) (r s : ℤ), s * p - q * r = 1 ∧
      IsOpenEmbedding e ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧
      (∃ oU : Manifold.Orientation (𝓡 3) ↥K.complement,
        oU.Preserves (Manifold.sphereOrientation 3) Subtype.val ∧ oU.Preserves oM e) ∧
      IsOpenEmbedding H ∧ IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ H ∧
      (∀ u, H (0, u) ∉ range e) ∧ (range e ∪ range fun u => H (0, u)) = univ ∧
      ∀ (m : ℝ) (hm : 0 < m) (b δ : Circle),
        e ⟨discTube T 0 ((m : ℂ) * ((b ^ r * δ ^ p : Circle) : ℂ), b ^ s * δ ^ q),
            discTube_mem_complement T 0 (mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne')
              (Circle.coe_ne_zero _)) _⟩ = H ((m : ℂ) * (δ : ℂ), b) := by
  obtain ⟨hT2, -, e, g, r, s, he, hes, heo, hgs, hgo, hcov, hdet, hglue⟩ := h
  have hbg := fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)
  obtain ⟨K', T', hT'⟩ :=
    Manifold3.SurgeryData.exists_tube he.isEmbedding hgs hbg hdet hglue
  obtain ⟨oU, hoU, hoe⟩ := heo
  have : Nonempty ↥K.complement := ⟨⟨_, T.mem_complement 0 0 one_ne_zero⟩⟩
  have : BoundarylessManifold (𝓡 3) M := inferInstance
  have hed : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := fun y =>
    Port.isLocalDiffeomorphAt_of_injOn isOpen_univ hes.contMDiffOn he.injective.injOn
      (fun z _ => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hoe z)) (mem_univ y)
  have hcore : ∀ (u : Circle), discTube T' 0 (0, u) ∉ range e := fun u => by
    show T' 0 (Complex.arg u, 0) ∉ range e
    rw [hT']
    exact Manifold3.SurgeryData.core_notMem_range he.isInducing (fun i => (hgs i).continuous)
      hglue 0 _
  refine ⟨e, discTube T' 0, r 0, s 0, hdet 0, he, hed, ⟨oU, hoU, hoe⟩,
    isOpenEmbedding_discTube T' 0, isLocalDiffeomorph_discTube T' 0, hcore, ?_,
    fun m hm b δ => ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases hcov.ge (mem_univ x) with hx | hx
    · exact Or.inl hx
    obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    by_cases hw : w = 0
    · refine Or.inr ⟨Circle.exp t, ?_⟩
      show discTube T' 0 (0, Circle.exp t) = g 0 (t, w)
      rw [discTube_exp, hT', hw]
    · exact Or.inl (Manifold3.SurgeryData.apply_mem_range hglue 0 t hw)
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective b
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective δ
    rw [mul_circleExp_eq_exp hm θ, discTube_exp, hT']
    refine hglue 0 _ t (Real.log m) θ ?_
    show discTube T 0 _ = _
    rw [circleExp_zpow, circleExp_zpow, circleExp_zpow, circleExp_zpow, ← Circle.exp_add,
      ← Circle.exp_add, mul_circleExp_eq_exp hm, discTube_exp,
      add_comm ((r 0 : ℝ) * t), add_comm ((s 0 : ℝ) * t)]

end FurtherProofs.RationalSurgery.Knot.CassonGordon
