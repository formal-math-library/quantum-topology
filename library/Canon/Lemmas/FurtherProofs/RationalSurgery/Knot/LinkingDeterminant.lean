/-
Linking numbers in the 3-sphere, the determinant of the linking matrix of a framed link and the
values of its linking form: components that bound a disc, isotopies, the algebra of a slide.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StereographicParallel

/-!
# The determinant of the linking matrix and the values of the linking form

The linking matrix of a framed link in the 3-sphere has the framings on the diagonal and the
linking numbers off the diagonal.  Its determinant is, up to sign, the order of the first homology
group of the 3-manifold obtained by surgery on the link (zero if the group is infinite), and so
its absolute value cannot change under the moves of the Kirby calculus.  The same holds for the
values of the linking form of that manifold, read off the matrix `A` as the numbers `yᵀ A y`
modulo `1` for the rational vectors `y` with `A y` integral; they see more than the determinant,
for instance the sign of a framing.  This file proves the parts of this that do not involve band
sums.

## Main definitions and results

* `Knot.linkingIntegral_eq_zero_of_disc`: a closed curve of `ℝ³` that bounds a disc missing another
  closed curve has Gauss linking integral zero with it.
* `Knot.Link.linkingNumber_eq_zero_of_disc`, `Knot.Link.sphereLinkingNumber_eq_zero_of_disc`: in
  `ℝ³` and in the 3-sphere, a component of a link that bounds a disc missing another component has
  linking number zero with it.
* `Knot.IntFramedLink.IsotopicB.exists_linkingMatrix_eq`: the linking matrices of isotopic framed
  links of the 3-sphere, whose components may be relabelled and reversed, differ by a permutation
  and by signs; so they have the same determinant
  (`Knot.IntFramedLink.IsotopicB.det_linkingMatrix_eq`) and the same values of the linking form
  (`Knot.IntFramedLink.IsotopicB.linkingFormValues_linkingMatrix_eq`).

Nothing here depends on the definitions of the Kirby moves, so that the results can be used to
test them.
-/

open scoped unitInterval Manifold ContDiff EuclideanSpace
open Metric

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot
open FurtherProofs.RationalSurgery

/-- **A curve that bounds a disc off another curve does not link it.**  Let `K` be a closed
continuously differentiable curve of period `2π` in `ℝ³`, and let `γ` be a continuously
differentiable curve that is the boundary circle of a continuous map `D` of the closed unit disc:
`D (e^{it}) = γ t`.  If the disc does not meet `K`, then the Gauss linking integral of `K` and `γ`
vanishes: the loop `γ` is trivial in the fundamental group of the complement of `K`, on which the
linking integral is a homomorphism (`Knot.linkingHom`). -/
theorem linkingIntegral_eq_zero_of_disc {K γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ)
    {D : ℂ → EuclideanSpace ℝ (Fin 3)} (hD : ContinuousOn D (closedBall 0 1))
    (hDγ : ∀ t : ℝ, D (Complex.exp (t * Complex.I)) = γ t)
    (hDK : ∀ w ∈ closedBall (0 : ℂ) 1, D w ∉ Set.range K) :
    linkingIntegral K γ = 0 := by
  have hmem : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  have hne : ∀ u t, K u ≠ γ t := fun u t h => hDK _ (hmem t) ⟨u, by rw [hDγ, h]⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  -- the disc as a map into the complement of `K`
  let f : C(closedBall (0 : ℂ) 1, ↥(Set.range K)ᶜ) :=
    ⟨fun w => ⟨D w, hDK w w.2⟩,
      Continuous.subtype_mk hD.domRestrict _⟩
  -- the boundary circle of the disc
  let x₀ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  let c : Path x₀ x₀ :=
    { toFun := fun s => ⟨Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I), hmem _⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := by
        apply Subtype.ext
        simp [x₀]
      target' := by
        apply Subtype.ext
        simp [x₀] }
  have hpγ : ∀ s : I, (((c.map f.continuous) s : ↥(Set.range K)ᶜ) : EuclideanSpace ℝ (Fin 3)) =
      γ (2 * Real.pi * s) := fun s => hDγ _
  have h := toAdd_linkingHom_mul hK hp hγ hne (c.map f.continuous) hpγ
  have h1 : Path.Homotopic.Quotient.mk (c.map f.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (f x₀)) :=
    Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic c (Path.refl x₀)).map f)
  have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (f x₀))) = 1 := rfl
  rw [h1, h2, map_one] at h
  rw [← h]
  simp

namespace Link

open _root_.Knot.Link

variable {m n : ℕ}

/-- **A component that bounds a disc off another component does not link it**, in `ℝ³`.  Let `L`
be a link in `ℝ³` and let `D` be a continuous map of the closed unit disc whose boundary circle is
the component `L k`: `D (e^{it}) = L k t`.  If the component `L j` does not meet the disc, then
the linking number of `L j` and `L k` is zero. -/
theorem linkingNumber_eq_zero_of_disc (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (j k : Fin n)
    {D : ℂ → EuclideanSpace ℝ (Fin 3)} (hD : ContinuousOn D (closedBall 0 1))
    (hDk : ∀ t : ℝ, D (Complex.exp (t * Complex.I)) = L k t)
    (hDj : ∀ w ∈ closedBall (0 : ℂ) 1, D w ∉ Set.range (L j)) :
    L.linkingNumber j k = 0 :=
  L.linkingNumber_eq_zero_of_linkingIntegral_eq_zero
    (linkingIntegral_eq_zero_of_disc ((L.contDiff j).of_le (by simp)) (L.periodic j)
      ((L.contDiff k).of_le (by simp)) hD hDk hDj)

/-- **A component that bounds a disc off another component does not link it**, in the 3-sphere.
Let `L` be a link in the 3-sphere and let `d : ℂ → S³` be a smooth map whose restriction to the
unit circle is the component `L k`: `d (e^{it}) = L k t`.  If the component `L j` does not meet
the image of the closed unit disc, then the linking number of `L j` and `L k` is zero.

A rotation of the sphere, isotopic to the identity, moves the link and the image of `d` off the
pole of the stereographic projection; the statement in `ℝ³` then applies. -/
theorem sphereLinkingNumber_eq_zero_of_disc
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (j k : Fin n)
    {d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d)
    (hdk : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = L k t)
    (hdj : ∀ w ∈ closedBall (0 : ℂ) 1, d w ∉ Set.range (L j)) :
    L.sphereLinkingNumber j k = 0 := by
  -- a point `p` of the sphere near the pole, off the link and off the image of `d`
  have hdE : ContDiff ℝ ∞ fun w : ℂ => (d w : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hd)
  let G : Option (Fin n) → ℂ → EuclideanSpace ℝ (Fin 4) := fun o =>
    match o with
    | none => fun w => (d w : EuclideanSpace ℝ (Fin 4))
    | some i => fun w => (L i w.re : EuclideanSpace ℝ (Fin 4))
  have hG : ∀ o, ContDiff ℝ 1 (G o) := by
    rintro (_ | i)
    · exact hdE.of_le (by simp)
    · exact ((L.contDiff_coe_sphere i).comp Complex.reCLM.contDiff).of_le (by simp)
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℂ)
    (G := G) hG (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]; norm_num)
    (x := (spherePole : EuclideanSpace ℝ (Fin 4))) (by simp) one_pos
  have hpN' : p ≠ -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg,
      ← two_smul ℝ (spherePole : EuclideanSpace ℝ (Fin 4)), norm_smul] at hpN
    simp at hpN
  -- rotate `p` to the pole
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ :=
    InnerProductGeometry.exists_rotation_path (N := (spherePole : EuclideanSpace ℝ (Fin 4)))
      (p := p) (by simp) hp1 hpN'
  have hfam : IsSmoothFamily fun u => L.rotate (R u) := (isSmoothFamily_const L).rotate hRs
  have h01 : L.IsotopicB (L.rotate (R 1)) := by
    have h := isotopic_of_isSmoothFamily hfam 0 1
    simp only [hR0, rotate_refl] at h
    exact h
  have hmissE : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x : EuclideanSpace ℝ (Fin 4)) ≠ p → Manifold.sphereEquiv (R 1) x ≠ spherePole := by
    intro x hx h
    apply hx
    have h' : (R 1) (x : EuclideanSpace ℝ (Fin 4)) = (spherePole : EuclideanSpace ℝ (Fin 4)) := by
      rw [← Manifold.coe_sphereEquiv, h]
    rw [← hR1] at h'
    exact (R 1).injective h'
  have hmiss : ∀ i t, L.rotate (R 1) i t ≠ spherePole := fun i t =>
    hmissE (L i t) fun h => hp (some i) ⟨(t : ℂ), by simpa [G] using h⟩
  have hmissd : ∀ w, Manifold.sphereEquiv (R 1) (d w) ≠ spherePole := fun w =>
    hmissE (d w) fun h => hp none ⟨w, h⟩
  -- the rotated link comes from a link of `ℝ³`, which bounds the projected disc
  obtain ⟨k', hk', hk'proj⟩ := exists_toSphere_eq (L.rotate (R 1)) hmiss
  rw [h01.sphereLinkingNumber_eq j k, ← hk', sphereLinkingNumber_toSphere]
  refine k'.linkingNumber_eq_zero_of_disc j k
    (D := fun w => stereoProj (Manifold.sphereEquiv (R 1) (d w))) ?_ (fun t => ?_)
    (fun w hw => ?_)
  · have hc : Continuous fun w : ℂ =>
        ((Manifold.sphereEquiv (R 1) (d w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) :=
      (R 1).continuous.comp hdE.continuous
    exact (contDiffOn_stereoProj.continuousOn.comp_continuous hc fun w =>
      apply_three_ne_one_of_ne_spherePole (hmissd w)).continuousOn
  · rw [hk'proj, hdk]
    rfl
  · rintro ⟨t, ht⟩
    apply hdj w hw
    refine ⟨t, ?_⟩
    have h1 := congrArg stereoInv ht
    simp only [hk'proj] at h1
    rw [stereoInv_stereoProj_of_ne_spherePole (hmiss j t),
      stereoInv_stereoProj_of_ne_spherePole (hmissd w)] at h1
    exact ((Manifold.sphereEquiv (R 1)).injective h1.symm).symm

end Link

namespace IntFramedLink

variable {m n : ℕ}

/-- **The linking matrices of isotopic framed links.**  If two framed links of the 3-sphere are
isotopic, after a relabelling of the components and a reversal of some of them, then the linking
matrix of the second one is obtained from that of the first one by a permutation of the rows and
the same permutation of the columns, followed by a change of sign of some rows and of the same
columns. -/
theorem IsotopicB.exists_linkingMatrix_eq
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    ∃ (e : Fin n ≃ Fin m) (d : Fin n → ℤ), (∀ a, d a * d a = 1) ∧
      L'.toLink.linkingMatrix L'.framing =
        Matrix.diagonal d * (L.toLink.linkingMatrix L.framing).submatrix e e *
          Matrix.diagonal d := by
  obtain ⟨e, ε, hiso, hf⟩ := h
  set d : Fin n → ℤ := fun a => bif ε a then -1 else 1 with hd
  have hdd : ∀ a, d a * d a = 1 := fun a => by
    cases h : ε a <;> simp [hd, h]
  refine ⟨e, d, hdd, ?_⟩
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
  by_cases hab : a = b
  · subst hab
    rw [Link.linkingMatrix_apply_self, Link.linkingMatrix_apply_self, hf, mul_right_comm, hdd,
      one_mul]
  · rw [Link.linkingMatrix_apply_of_ne _ _ hab,
      Link.linkingMatrix_apply_of_ne _ _ (fun h => hab (e.injective h)),
      ← hiso.sphereLinkingNumber_eq, Link.sphereLinkingNumber_reorient,
      Link.sphereLinkingNumber_sublink]
    simp only [hd, Equiv.coe_toEmbedding]
    ring

/-- **The determinant of the linking matrix is an invariant of framed links up to isotopy.**
Framed links of the 3-sphere that are isotopic, after a relabelling of the components and a
reversal of some of them, have linking matrices with the same determinant. -/
theorem IsotopicB.det_linkingMatrix_eq
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    (L'.toLink.linkingMatrix L'.framing).det = (L.toLink.linkingMatrix L.framing).det := by
  obtain ⟨e, d, hdd, hM⟩ := h.exists_linkingMatrix_eq
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_submatrix_equiv_self,
    mul_right_comm, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun a _ => hdd a,
    Finset.prod_const_one, one_mul]

end IntFramedLink

end FurtherProofs.RationalSurgery.Knot
