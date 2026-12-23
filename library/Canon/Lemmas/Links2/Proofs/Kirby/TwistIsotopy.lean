/-
Isotopies that move a link into position for a twist in a cylinder.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Kirby.TwistPosition
import Canon.Lemmas.Manifold.CarriedIsotopy
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# Isotopies into position for a twist

An isotopy of the 3-sphere that fixes a great circle moves the other components of a link off the
pole and close to the axis of the circle. Full twists about the circle carry this isotopy to another
one, which moves the twisted link.

## Main results

* `Kirby.exists_isotopy_twistPosition`: the two isotopies.
* `Kirby.exists_isotopicB_twistPosition`: a link and its twist moved into position.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real Manifold3.UnknotSurgery Knot.SphereTube

namespace Kirby

variable {m n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {k : Fin m}

/-- **An isotopy into position for a twist.** Let the component `k` of a link of the 3-sphere be the
great circle `t ↦ (cos t, sin t, 0, 0)`. An isotopy `φ` of the sphere that fixes this circle moves
the other components off the pole and to points whose second coordinate has a squared modulus above
`5 / 9`. The `a` full twists about the circle carry `φ` to an isotopy `χ` of the sphere. -/
theorem exists_isotopy_twistPosition
    (hk : ∀ t, (M k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) (a : ℤ) :
    ∃ φ χ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) φ ∧
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) χ ∧ (∀ u t, φ u (M k t) = M k t) ∧
      (∀ u, ∀ x ∈ greatCircle.complement,
        χ u (fullTwistSphere a x) = fullTwistSphere a (φ u x)) ∧
      ∀ j ≠ k, ∀ t, φ 1 (M j t) ≠ Knot.spherePole ∧
        5 / 9 < ‖wCoord (φ 1 (M j t) : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  obtain ⟨l, c, d, hls, hcs, hds, hl, hd, h0, h1⟩ := exists_shearPush_path hk
  have hS (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 x.2
  have hS0 (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
    norm_ne_zero_iff.1 ((hS x).trans_ne one_ne_zero)
  -- the path of maps of the sphere
  let F : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => ⟨shearPush (l p.1) (c p.1) (d p.1) p.2,
      mem_sphere_zero_iff_norm.2 (norm_shearPush (hl _) _ (hd _) (hS0 _))⟩
  have hg (q : ℝ × EuclideanSpace ℝ (Fin 4)) (hq : q.2 ≠ 0) :
      ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
        shearPush (l q.1) (c q.1) (d q.1) q.2) q :=
    contDiffAt_shearPush (hls.comp contDiff_fst).contDiffAt (hcs.comp contDiff_fst).contDiffAt
      (hds.comp contDiff_fst).contDiffAt contDiffAt_snd (hl _) (hd _) hq
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (p.1, (p.2 : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F :=
    ContMDiff.codRestrict_sphere (fun p => (hg _ (hS0 p.2)).contMDiffAt.comp p (hi p))
      fun p => (F p).2
  have hFi (u : ℝ) : Function.Injective fun x => F (u, x) := fun x y h => Subtype.ext <| by
    rw [← shearPush_shearPush (hl u) (c u) (hd u) (hS x),
      ← shearPush_shearPush (hl u) (c u) (hd u) (hS y)]
    exact congrArg _ (congrArg Subtype.val h)
  have hFd (u : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun x => F (u, x)) x) := by
    let G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4) := fun y =>
      shearPush (l u)⁻¹ (-((l u : ℂ) * c u) / d u) (d u)⁻¹ y
    have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G (F (u, x)) :=
      ((contDiffAt_shearPush (y := fun y => y) contDiffAt_const contDiffAt_const contDiffAt_const
        contDiffAt_id (inv_ne_zero (hl u)) (inv_ne_zero (hd u)) (hS0 _)).contMDiffAt.comp _
          contMDiff_coe_sphere.contMDiffAt).mdifferentiableAt (by simp)
    have hFx : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x => F (u, x)) x :=
      (hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) x
    have h : Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x) :=
      injective_mvfderiv_subtypeVal_sphere x
    rw [show ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) =
        G ∘ fun x => F (u, x) from
      funext fun x => (shearPush_shearPush (hl u) (c u) (hd u) (hS x)).symm,
      mfderiv_comp x hG hFx] at h
    exact fun v w hvw =>
      h (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G (F (u, x))) hvw)
  have hK : IsCompact (⋃ j ∈ ({k}ᶜ : Set (Fin m)), Set.range (M j)) :=
    (Set.toFinite _).isCompact_biUnion fun j _ => M.isCompact_range_component j
  obtain ⟨φ, σ, hφ, -, hφ0, ⟨C, hC, hCW, hfix⟩, -, -, hσ, -, hφF⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family (E := EuclideanSpace ℝ (Fin 3)) (I' := 𝓡 3)
      isOpen_univ hF.contMDiffOn hK (Set.subset_univ _) (fun t _ => (hFi t).injOn)
      (fun t _ x _ => hFd t x) greatCircle.complement.isOpen fun t _ x hx => by
        obtain ⟨j, hj, s, rfl⟩ := Set.mem_iUnion₂.1 hx
        refine (mem_complement_greatCircle _).2 ?_
        rw [wCoord_shearPush]
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2
          (shearMap_ne_zero (hl t) _ (hd t) (hS0 _))))) (mul_ne_zero (hd t)
            (wCoord_component_ne_zero hk hj s))
  have hφ' : Manifold.IsCompactlySupportedIsotopy (𝓡 3) φ :=
    ⟨hφ, Diffeomorph.ext hφ0, C, hC, hfix⟩
  obtain ⟨χ, hχ, hχφ, -⟩ := hφ'.exists_carried (q := fullTwistSphere a)
    greatCircle.complement.isOpen
    (fun x hx => (preservesAt_fullTwistSphere a (Manifold.sphereOrientation 3)
      hx).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint (Filter.eventually_of_mem
        (greatCircle.complement.isOpen.mem_nhds hx) fun y hy => contMDiffAt_fullTwistSphere a hy))
    (fullTwistSphere_injective a).injOn hC.isClosed hCW hfix
  refine ⟨φ, χ, hφ', hχ, fun u t => hfix u _ fun h => ?_, hχφ, fun j hj t => ?_⟩
  · refine (mem_complement_greatCircle _).1 (hCW h) ?_
    rw [hk]
    apply Complex.ext <;> simp [wCoord]
  · have h := hφF 1 (M j t) (Set.mem_biUnion (show j ∈ ({k}ᶜ : Set (Fin m)) from hj) ⟨t, rfl⟩)
    rw [show F (0, M j t) = M j t from Subtype.ext (h0 _ (hS _)), hσ] at h
    rw [h]
    exact ⟨fun h' => (h1 j hj t).1 (congrArg Subtype.val h'), (h1 j hj t).2⟩

/-- **Position for a twist.** Let the component `k` of a link of the 3-sphere be the great circle
`t ↦ (cos t, sin t, 0, 0)` and let `N` consist of other components after `a` full twists about it.
Then the link is isotopic to one with the same component `k`, which misses the pole, whose other
components have second coordinate of squared modulus above `5 / 9`, and whose twisted components
form a link isotopic to `N`. -/
theorem exists_isotopicB_twistPosition
    (hk : ∀ t, (M k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    {N : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {ι : Fin n → Fin m} (hι : ∀ i, ι i ≠ k) {a : ℤ}
    (hN : ∀ i t, (N i t : EuclideanSpace ℝ (Fin 4)) = fullTwist a (M (ι i) t)) :
    ∃ M' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m, M.IsotopicB M' ∧
      (∀ t, (M' k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) ∧
      (∀ j t, M' j t ≠ Knot.spherePole) ∧
      (∀ j ≠ k, ∀ t, 5 / 9 < ‖wCoord (M' j t)‖ ^ 2) ∧
      ∀ N' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
        (∀ i t, (N' i t : EuclideanSpace ℝ (Fin 4)) = fullTwist a (M' (ι i) t)) → N.IsotopicB N' :=
        by
  obtain ⟨φ, χ, hφ, hχ, hφk, hχφ, hpos⟩ := exists_isotopy_twistPosition hk a
  have hiso {p : ℕ} {ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p) :
      L.IsotopicB (L.mapDiffeo (ψ 1)) := by
    have h := Knot.Link.isotopic_of_isSmoothFamily (F := fun u => L.mapDiffeo (ψ u))
      (fun i => hψ.1.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd))) 0 1
    rwa [show L.mapDiffeo (ψ 0) = L from
      Knot.Link.ext fun i t => congrArg (fun f => f (L i t)) hψ.2.1] at h
  refine ⟨M.mapDiffeo (φ 1), hiso hφ M, fun t => ?_, fun j t => ?_, fun j hj t => (hpos j hj t).2,
    fun N' hN' => ?_⟩
  · exact (congrArg Subtype.val (hφk 1 t)).trans (hk t)
  · by_cases hj : j = k
    · subst hj
      intro h
      have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) ((hk t).symm.trans
        (congrArg Subtype.val ((hφk 1 t).symm.trans h)))
      simp [Knot.spherePole] at h3
    · exact (hpos j hj t).1
  · rw [show N' = N.mapDiffeo (χ 1) from Knot.Link.ext fun i t => ?_]
    · exact hiso hχ N
    · have hm : M (ι i) t ∈ greatCircle.complement :=
        (mem_complement_greatCircle _).2 (wCoord_component_ne_zero hk (hι i) t)
      refine Eq.trans (Subtype.ext (hN' i t)) ((hχφ 1 _ hm).symm.trans (congrArg (χ 1) ?_))
      exact (Subtype.ext (hN i t)).symm

end Kirby
