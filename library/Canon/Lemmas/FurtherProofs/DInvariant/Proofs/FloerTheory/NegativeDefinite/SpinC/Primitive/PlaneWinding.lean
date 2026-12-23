import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.PrismCochain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.OpenCochains.SectionClass
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Cones over loops in the punctured plane

A relative cocycle of the class of the origin of `ℂ` is the coboundary of a cochain `α` of `ℂ`,
which off the origin is a cocycle.  Pulled back by the exponential it is the coboundary of a
function that grows by one over a step of `2πi`, as the square round the origin shows.  So the
prism of `(s, z) ↦ s² z` over a loop has as value the winding number of the loop.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.linearCombination_coneSq_eq_winding`: the
  value. -/

open CategoryTheory Simplicial Opposite AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology Set OpenCochains
  FurtherProofs.DInvariant.OpenCochains

open scoped Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- The contraction `(s, z) ↦ s² z` of the plane to the origin. -/
def coneSq : C(unitInterval × ℂ, ℂ) := ⟨fun p => ((p.1 : ℝ) : ℂ) ^ 2 * p.2, by fun_prop⟩

/-- The prism of a loop: the values of a cochain of the plane on its two ends and on the side. -/
theorem linearCombination_boundary_coneSq (α : singularCochain ℂ ℤ 1) {z : ℂ} (γ : Path z z) :
    Finsupp.linearCombination ℤ α (singularChainBoundary ℂ (1 + 1)
        (prismOperator coneSq 1 (Finsupp.single (SingularSimplex.ofPath γ) 1))) =
      α (SingularSimplex.ofPath γ) - α (SingularSimplex.ofPath (Path.refl (0 : ℂ))) := by
  have e1 : singularSimplexMap 1 (homotopySlice coneSq 1) (SingularSimplex.ofPath γ) =
      SingularSimplex.ofPath γ := by
    refine SingularSimplex.ext_toMap fun w => ?_
    rw [singularSimplexMap_eq_ofMap, SingularSimplex.toMap_ofMap]
    simp [homotopySlice, coneSq]
  have e0 : singularSimplexMap 1 (homotopySlice coneSq 0) (SingularSimplex.ofPath γ) =
      SingularSimplex.ofPath (Path.refl (0 : ℂ)) := by
    refine SingularSimplex.ext_toMap fun w => ?_
    rw [singularSimplexMap_eq_ofMap, SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofPath]
    simp [homotopySlice, coneSq]
  rw [singularChainBoundary_prismOperator_succ, singularChainPush_single, singularChainPush_single,
    e1, e0, singularChainBoundary_single_succ, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
    SingularSimplex.δ_one_ofPath]
  simp

/-- The square round the origin, read in `ℂ`. -/
def squareMap : C(ℝ × ℝ, ℂ) := ⟨fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I, by fun_prop⟩

/-- The square read in `ℂ` has its boundary off the origin. -/
theorem singularChainBoundary_squareChain_squareMap_mem :
    singularChainBoundary ℂ (1 + 1) (squareChain squareMap) ∈
      singularChainsIn ℂ ({0}ᶜ : Set ℂ) (1 + 1 - 1) := by
  have h := singularChainBoundary_squareChain_mem squareMap (S := ({0}ᶜ : Set ℂ))
    (T := ({0}ᶜ : Set ℂ)) (fun p hp h0 => hp (by simpa [squareMap] using congrArg Complex.re h0))
    (fun p hp h0 => hp (by simpa [squareMap] using congrArg Complex.im h0))
  rwa [sup_idem] at h

/-- The class of the origin has value one on the square. -/
theorem linearCombination_squareChain_eq_one (ε : relativeCocycles ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2)
    (hε : Submodule.Quotient.mk ε = complexClass ℤ) :
    Finsupp.linearCombination ℤ ε.1 (squareChain squareMap) = 1 := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _
    (-relativeCohomology.euclideanGenerator ℤ 2)
  have h := congrArg Neg.neg (relativeCohomology.evalChain_euclideanGenerator_two (R := ℤ))
  rw [← map_neg, neg_neg, ← hη, relativeCohomology.evalChain_mk] at h
  rw [complexClass_eq_neg_euclideanGenerator, ← hη, relativeCohomology.map_mk] at hε
  have e := congrArg (relativeCohomology.evalChain ℤ ℤ (squareChain squareMap)
    singularChainBoundary_squareChain_squareMap_mem) hε
  rw [relativeCohomology.evalChain_mk, relativeCohomology.evalChain_mk] at e
  rw [e]
  change Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ (1 + 1) complexCoords η.1)
    (squareChain squareMap) = 1
  rw [linearCombination_singularCochainMap_squareChain]
  convert h using 3
  refine ContinuousMap.ext fun p => funext fun i => ?_
  fin_cases i <;> simp [complexCoords, squareMap, planeToEuclidean]

/-- A cocycle of the origin is a coboundary in `ℂ`. -/
theorem exists_primitive (ε : relativeCocycles ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2) :
    ∃ α : singularCochain ℂ ℤ 1, singularCoboundary ℤ ℂ ℤ 1 α = ε.1 := by
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ ℂ ℤ (n := 1 + 1) (by norm_num)
  have h := @Subsingleton.elim (singularCohomologyB ℤ ℂ ℤ (1 + 1)) this
    (Submodule.Quotient.mk ⟨ε.1, ε.2.2⟩) 0
  exact (Submodule.Quotient.mk_eq_zero _).1 h

/-- Off the origin such a primitive is the logarithmic function of period one. -/
theorem exists_height (ε : relativeCocycles ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2)
    (α : singularCochain ℂ ℤ 1) (hα : singularCoboundary ℤ ℂ ℤ 1 α = ε.1) :
    ∃ p : ℂ → ℤ, ∀ (a b : ℂ) (L : Path a b),
      α (SingularSimplex.ofPath (L.map Complex.continuous_exp)) = p b - p a := by
  let e : C(ℂ, ℂ) := ⟨Complex.exp, Complex.continuous_exp⟩
  have hq : singularCoboundary ℤ ℂ ℤ 1 (singularCochainMap ℤ ℤ 1 e α) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hα]
    refine funext fun σ => ?_
    rw [singularCochainMap_apply]
    exact mem_relativeCochains_iff_forall.1 ε.2.1 _ fun s => Complex.exp_ne_zero _
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ ℂ ℤ (n := 0 + 1) (by norm_num)
  have h := @Subsingleton.elim (singularCohomologyB ℤ ℂ ℤ (0 + 1)) this
    (Submodule.Quotient.mk ⟨singularCochainMap ℤ ℤ 1 e α, mem_singularCocycles_iff.2 hq⟩) 0
  obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  refine ⟨fun z => p (SingularSimplex.vertexAt z), fun a b L => ?_⟩
  have := congrFun hp (SingularSimplex.ofPath L)
  simp only [Submodule.coe_subtype] at this
  rw [singularCoboundary_zero_ofPath, singularCochainMap_apply,
    SingularSimplex.toSSet_map_ofPath] at this
  exact this.symm

/-- The height along a segment read through the exponential of `L`. -/
theorem apply_seg_eq {α : singularCochain ℂ ℤ 1} {p : ℂ → ℤ}
    (hp : ∀ (a b : ℂ) (L : Path a b),
      α (SingularSimplex.ofPath (L.map Complex.continuous_exp)) = p b - p a)
    (P Q : ℝ × ℝ) (L : unitInterval → ℂ) (hL : Continuous L)
    (he : ∀ t : unitInterval, squareMap ((1 - (t : ℝ)) • P + (t : ℝ) • Q) = Complex.exp (L t)) :
    α (SingularSimplex.seg squareMap P Q) = p (L 1) - p (L 0) := by
  rw [SingularSimplex.seg_eq_ofPath squareMap P Q
    ((⟨⟨L, hL⟩, rfl, rfl⟩ : Path (L 0) (L 1)).map Complex.continuous_exp) (fun t => (he t))]
  exact hp _ _ _

/-- **The height grows by one over one step.** -/
theorem height_add_two_pi_I {ε : relativeCocycles ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2}
    (hε : Submodule.Quotient.mk ε = complexClass ℤ) {α : singularCochain ℂ ℤ 1}
    (hα : singularCoboundary ℤ ℂ ℤ 1 α = ε.1) {p : ℂ → ℤ}
    (hp : ∀ (a b : ℂ) (L : Path a b),
      α (SingularSimplex.ofPath (L.map Complex.continuous_exp)) = p b - p a) (z : ℂ) :
    p (z + 2 * π * Complex.I) = p z + 1 := by
  -- the step does not depend on the point
  have hstep : ∀ a b : ℂ, p (b + 2 * π * Complex.I) - p (a + 2 * π * Complex.I) = p b - p a := by
    intro a b
    let L : Path a b := ⟨⟨fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b, by fun_prop⟩,
      by simp, by simp⟩
    let L' : Path (a + 2 * π * Complex.I) (b + 2 * π * Complex.I) :=
      L.map (f := fun w => w + 2 * π * Complex.I) (by fun_prop)
    rw [← hp _ _ L', ← hp _ _ L]
    refine congrArg α (SingularSimplex.ext_toMap fun w => ?_)
    rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    simp [L', Path.map_coe, Complex.exp_add]
  -- the four sides of the square
  have hone : Finsupp.linearCombination ℤ ε.1 (squareChain squareMap) = 1 :=
    linearCombination_squareChain_eq_one ε hε
  have hsm : ∀ P Q : ℝ × ℝ, ∀ t : unitInterval,
      (squareMap ((1 - (t : ℝ)) • P + (t : ℝ) • Q)).re = (1 - (t : ℝ)) * P.1 + t * Q.1 ∧
      (squareMap ((1 - (t : ℝ)) • P + (t : ℝ) • Q)).im = (1 - (t : ℝ)) * P.2 + t * Q.2 := by
    intro P Q t
    constructor <;> simp [squareMap]
  have hlog : ∀ P Q : ℝ × ℝ, (∀ t : unitInterval,
      squareMap ((1 - (t : ℝ)) • P + (t : ℝ) • Q) ∈ Complex.slitPlane) →
      α (SingularSimplex.seg squareMap P Q) =
        p (Complex.log (squareMap Q)) - p (Complex.log (squareMap P)) := by
    intro P Q h
    rw [apply_seg_eq hp P Q
      (fun t => Complex.log (squareMap ((1 - (t : ℝ)) • P + (t : ℝ) • Q)))
      ((by fun_prop : Continuous fun t : unitInterval =>
        squareMap ((1 - (t : ℝ)) • P + (t : ℝ) • Q)).clog h)
      (fun t => (Complex.exp_log (Complex.slitPlane_ne_zero (h t))).symm)]
    simp
  have hbot := hlog (-1, -1) (1, -1) fun t => Or.inr <| by
    rw [(hsm (-1, -1) (1, -1) t).2]; intro h; linarith
  have hright := hlog (1, -1) (1, 1) fun t => Or.inl <| by
    rw [(hsm (1, -1) (1, 1) t).1]; linarith
  have htop := hlog (-1, 1) (1, 1) fun t => Or.inr <| by
    rw [(hsm (-1, 1) (1, 1) t).2]; intro h; linarith
  have hslit : ∀ t : unitInterval,
      -squareMap ((1 - (t : ℝ)) • ((-1, -1) : ℝ × ℝ) + (t : ℝ) • ((-1, 1) : ℝ × ℝ)) ∈
        Complex.slitPlane := fun t => Or.inl <| by
    rw [Complex.neg_re, (hsm (-1, -1) (-1, 1) t).1]; linarith
  have hleft := apply_seg_eq hp (-1, -1) (-1, 1)
    (fun t => Complex.log (-squareMap ((1 - (t : ℝ)) • ((-1, -1) : ℝ × ℝ) +
      (t : ℝ) • ((-1, 1) : ℝ × ℝ))) + π * Complex.I)
    (((by fun_prop : Continuous fun t : unitInterval =>
      -squareMap ((1 - (t : ℝ)) • ((-1, -1) : ℝ × ℝ) + (t : ℝ) • ((-1, 1) : ℝ × ℝ))).clog
        hslit).add continuous_const)
    (fun t => by
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t)),
        Complex.exp_pi_mul_I]
      simp)
  -- the logarithms of opposite corners
  have hneg : ∀ w : ℂ, w.im < 0 → Complex.log (-w) = Complex.log w + π * Complex.I := fun w hw => by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]
  have h1 := hneg (squareMap (-1, -1)) (by simp [squareMap])
  have h2 := hneg (squareMap (1, -1)) (by simp [squareMap])
  have e1 : -squareMap (-1, -1) = squareMap (1, 1) := by simp [squareMap]; ring
  have e2 : -squareMap (1, -1) = squareMap (-1, 1) := by simp [squareMap]; ring
  rw [e1] at h1
  rw [e2] at h2
  have e3 : -squareMap (-1, 1) = squareMap (1, -1) := by simp [squareMap]; ring
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, sub_self, zero_smul, one_smul, zero_add,
    sub_zero, add_zero, e1, e3] at hleft
  rw [← h2, h1, add_assoc, show (π : ℂ) * Complex.I + π * Complex.I = 2 * π * Complex.I by ring]
    at hleft
  -- the boundary of the square
  rw [← hα, linearCombination_singularCoboundary, squareChain, map_sub,
    singularChainBoundary_single_tri, singularChainBoundary_single_tri] at hone
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul] at hone
  have hd := hstep (Complex.log (squareMap (-1, -1))) z
  linarith

/-- **The cone over a loop takes the winding number.** -/
theorem linearCombination_coneSq_eq_winding {ε : relativeCocycles ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2}
    (hε : Submodule.Quotient.mk ε = complexClass ℤ) {z : ℂ} (γ : Path z z)
    (L : C(unitInterval, ℂ)) (hL : ∀ t, Complex.exp (L t) = γ t) (k : ℤ)
    (hk : L 1 = L 0 + k * (2 * π * Complex.I)) :
    Finsupp.linearCombination ℤ ε.1
        (prismOperator coneSq 1 (Finsupp.single (SingularSimplex.ofPath γ) 1)) -
      Finsupp.linearCombination ℤ ε.1
        (prismOperator coneSq 1 (Finsupp.single (SingularSimplex.ofPath (Path.refl (1 : ℂ))) 1)) =
      k := by
  obtain ⟨α, hα⟩ := exists_primitive ε
  obtain ⟨p, hp⟩ := exists_height ε α hα
  have hper : ∀ (n : ℤ) (w : ℂ), p (w + n * (2 * π * Complex.I)) = p w + n := by
    intro n w
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
        height_add_two_pi_I hε hα hp, ih, add_assoc]
    | pred n ih =>
      have h := height_add_two_pi_I hε hα hp (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * π * Complex.I))
      rw [show w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * π * Complex.I) + 2 * π * Complex.I =
        w + ((-(n : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring, ih] at h
      linarith
  have hval : ∀ (x : ℂ) (δ : Path x x), Finsupp.linearCombination ℤ ε.1
      (prismOperator coneSq 1 (Finsupp.single (SingularSimplex.ofPath δ) 1)) =
      α (SingularSimplex.ofPath δ) - α (SingularSimplex.ofPath (Path.refl (0 : ℂ))) := fun x δ => by
    rw [← hα, linearCombination_singularCoboundary, linearCombination_boundary_coneSq]
  have hγ : SingularSimplex.ofPath γ =
      SingularSimplex.ofPath ((⟨L, rfl, rfl⟩ : Path (L 0) (L 1)).map Complex.continuous_exp) :=
    SingularSimplex.ext_toMap fun w => by
      rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
      exact (hL _).symm
  have h1 : SingularSimplex.ofPath (Path.refl (1 : ℂ)) =
      SingularSimplex.ofPath ((Path.refl (0 : ℂ)).map Complex.continuous_exp) :=
    SingularSimplex.ext_toMap fun w => by
      rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
      simp
  rw [hval, hval, hγ, h1, hp, hp, hk, hper]
  ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
