/-
Surgery on links of the 3-sphere: the gluings of the proofs and the official relation.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Result
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SpatialTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeChange

/-!
# Surgery on links of the three-sphere in the two forms

The proofs describe surgery on a link of the 3-sphere by `Canon.Link.IsSurgeryGluing`: the link lies
in `ℝ³` and has open tubes `τ i : ℝ × ℂ → ℝ³` of period `1`, the result `M` has a map `ψ` of the
complement of the link and new open solid tori `σ i : ℝ × ℂ → M` of period `1`.  The official
relation `Clasper.IsFramedSurgery` has solid tori on the closed unit disc, with an angle as first
coordinate and preserving orientation.  Here the tubes `τ i` are read in the sphere with an angle as
first coordinate.  Those that reverse orientation are turned over: their discs are conjugated, which
keeps the framing.  Then the two relations are compared for all data.

## Main results

* `Published2.Links.FramedSurgery.isSurgeryGluing_iff`: the comparison of the data.
* `Published2.Links.FramedSurgery.exists_isSurgeryGluing_iff`: the same maps of the complement
  present results.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff Real
open Canon.Link (discFlip angleFlip onSolidTorus tubeCover)
open Canon.Link.IsOpenTubeFamily (sphereTube)

namespace Published2.Links.FramedSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Canon.Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Open tubes about the components of a link remain so when some of them are turned over. -/
theorem isOpenTubeFamily_flip (hτ : L.IsOpenTubeFamily τ) (b : Fin L.numComponents → Bool) :
    L.IsOpenTubeFamily fun i p => τ i (p.1, discFlip (b i) p.2) := by
  simpa only [Canon.Link.discFlip_apply] using hτ.conjDiscs b

/-- The tubes of a surgery gluing may be turned over, if the new solid tori are run backwards. -/
theorem isSurgeryGluing_flip {o : Canon.ManifoldOrientation (𝓡 3) M}
    (g : L.IsSurgeryGluing o τ ψ σ) (b : Fin L.numComponents → Bool) :
    L.IsSurgeryGluing o (fun i p => τ i (p.1, discFlip (b i) p.2)) ψ
      (fun i p => σ i (angleFlip (b i) p.1, p.2)) where
  tubes := isOpenTubeFamily_flip g.tubes b
  exterior_localDiffeomorph := g.exterior_localDiffeomorph
  exterior_injective := g.exterior_injective
  exterior_oriented := g.exterior_oriented
  solid_localDiffeomorph i p :=
    (((angleFlip (b i)).prodCongr (.refl ℝ ℂ)).toDiffeomorph.isLocalDiffeomorph p).comp _ _
      (g.solid_localDiffeomorph i _)
  solid_periodic i t z := Canon.Link.periodic_angleFlip (f := fun t => σ i (t, z))
    (fun t => g.solid_periodic i t z) (b i) t
  gluing i t u r hr := by rw [g.gluing i _ u r hr, Canon.Link.discFlip_polar]
  core_eq_imp i j s t e := by
    obtain ⟨rfl, k, hk⟩ := g.core_eq_imp i j _ _ e
    refine ⟨rfl, ?_⟩
    simp only [Canon.Link.angleFlip_apply] at hk
    split_ifs at hk
    · exact ⟨-k, by push_cast; linarith⟩
    · exact ⟨k, hk⟩
  core_notMem i t := g.core_notMem i _
  cover x := (g.cover x).imp id fun ⟨i, t, ht⟩ => ⟨i, (angleFlip (b i)).symm t, by
    rw [ContinuousLinearEquiv.apply_symm_apply, ht]⟩

/-- Open tubes about the components of a link are a framed link in the sphere as soon as the
official condition on their orientation holds on the open unit tubes. -/
theorem isFramedLinkTubes_sphereTube (hτ : L.IsOpenTubeFamily τ)
    (h : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
        (Manifold.sphereOrientation 3) (Canon.solidTorusCover (sphereTube τ i)) q) :
    Canon.IsFramedLinkTubes (Manifold.sphereOrientation 3).toOther (sphereTube τ) := by
  refine ⟨fun i => ⟨hτ.isOpenEmbedding_sphereTube i, hτ.isLocalDiffeomorph_sphereTube i, rfl,
    fun v => (exists_isPositiveFrame_iff (hτ.isLocalDiffeomorph_sphereTube i) v).2 ?_⟩,
    fun i j hij => disjoint_left.2 ?_, inferInstance⟩
  · exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => isLocalDiffeomorphAt_solidTorusCover_iff.2 (hτ.isLocalDiffeomorph_sphereTube i _))
      (mem_univ ((0 : ℝ), (0 : ℂ))) (h i _ ⟨mem_univ _, mem_ball_self one_pos⟩) (mem_univ _)
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (hτ.sphereTube_eq hq).1.symm

/-- Turning over some of them makes open tubes a framed link in the sphere. -/
theorem exists_isFramedLinkTubes_flip (hτ : L.IsOpenTubeFamily τ) :
    ∃ b : Fin L.numComponents → Bool, Canon.IsFramedLinkTubes (Manifold.sphereOrientation 3).toOther
      (sphereTube fun i p => τ i (p.1, discFlip (b i) p.2)) := by
  have h : ∀ i, ∃ b, Canon.IsOrientedTube (Manifold.sphereOrientation 3).toOther
      (Canon.coreCircle (sphereTube τ i))
      (Canon.toSphereThree ∘ onSolidTorus fun p => τ i (p.1, discFlip b p.2)) := fun i =>
    (Canon.isOrientedTube_or_discConj (hτ.isOpenEmbedding_sphereTube i)
      (hτ.isLocalDiffeomorph_sphereTube i) rfl).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  choose b hb using h
  refine ⟨b, fun i => { hb i with range_core := rfl }, fun i j hij => disjoint_left.2 ?_,
    inferInstance⟩
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact hij ((isOpenTubeFamily_flip hτ b).sphereTube_eq hq).1.symm

/-- A map of period `1` read on the solid torus, at the point with a given angle. -/
theorem onSolidTorus_exp {X : Type*} {f : ℝ × ℂ → X} (hf : ∀ t z, f (t + 1, z) = f (t, z)) (t : ℝ)
    (z : ℂ) : onSolidTorus f (Circle.exp t, z) = f (t / (2 * π), z) := by
  rw [← Canon.Link.onSolidTorus_tubeCover hf, tubeCover, mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- Open tubes, some of them turned over, read in the sphere with an angle as first coordinate. -/
theorem solidTorusCover_sphereTube_flip (hτ : L.IsOpenTubeFamily τ)
    (b : Fin L.numComponents → Bool) :
    (fun i => Canon.solidTorusCover
        (sphereTube (L := L) (fun i p => τ i (p.1, discFlip (b i) p.2)) i)) =
      fun i q => Canon.toSphereThree (τ i (q.1 / (2 * π), discFlip (b i) q.2)) := by
  funext i q
  exact congrArg Canon.toSphereThree (onSolidTorus_exp
    (f := fun p => τ i (p.1, discFlip (b i) p.2)) (fun t z => hτ.periodic i t _) q.1 q.2)

/-- **Surgery on a link of the three-sphere: the two relations agree.**  The gluings
`Canon.Link.IsSurgeryGluing` of the proofs and the official `Clasper.IsFramedSurgery` are compared
for every link in `ℝ³` and all maps `τ`, `ψ`, `σ`.  The maps are a gluing exactly when

* the `τ i` are open tubes about the components, and the `σ i` have period `1`;
* the gluing formula, which the official relation states for radii `0 < r < 1`, holds for `1 ≤ r`
  too;
* when the tubes that reverse orientation are turned over, `ψ` and the `σ i`, run backwards, present
  `M` as the result of the official surgery on the 3-sphere along the `τ i`, both with an angle as
  first coordinate. -/
theorem isSurgeryGluing_iff (o : Manifold.Orientation (𝓡 3) M) :
    L.IsSurgeryGluing o.toOther τ ψ σ ↔
      L.IsOpenTubeFamily τ ∧ (∀ i t z, σ i (t + 1, z) = σ i (t, z)) ∧
      (∀ i t u, ∀ r : ℝ, 1 ≤ r → σ i (t, r * Canon.unitPoint u) =
        ψ (Canon.toSphereThree (τ i (u, r * Canon.unitPoint t)))) ∧
      ∃ b : Fin L.numComponents → Bool, Clasper.IsFramedSurgery (Manifold.sphereOrientation 3)
        (fun i q => Canon.toSphereThree (τ i (q.1 / (2 * π), discFlip (b i) q.2))) o ψ
        fun i q => σ i (angleFlip (b i) (-q.1 / (2 * π)), q.2) := by
  have hcov : ∀ b : Fin L.numComponents → Bool, (∀ i t z, σ i (t + 1, z) = σ i (t, z)) →
      (fun i => Manifold3.reversedCover (onSolidTorus fun p => σ i (angleFlip (b i) p.1, p.2))) =
        fun i q => σ i (angleFlip (b i) (-q.1 / (2 * π)), q.2) := fun b hσ => by
    funext i q
    exact onSolidTorus_exp (f := fun p => σ i (angleFlip (b i) p.1, p.2))
      (fun t z => Canon.Link.periodic_angleFlip (f := fun t => σ i (t, z))
        (fun t => hσ i t z) (b i) t) (-q.1) q.2
  constructor
  · intro g
    obtain ⟨b, hb⟩ := exists_isFramedLinkTubes_flip g.tubes
    refine ⟨g.tubes, g.solid_periodic, fun i t u r hr => g.gluing i t u r (by linarith), b, ?_⟩
    rw [← solidTorusCover_sphereTube_flip g.tubes, ← hcov b g.solid_periodic]
    refine isFramedSurgery ?_
    rw [Manifold.toOther_sphereOrientation] at hb ⊢
    exact (isSurgeryGluing_flip g b).isFramedSurgeryGluing hb
  · rintro ⟨hτ, hσ, hout, b, h⟩
    have hτ' := isOpenTubeFamily_flip hτ b
    rw [← solidTorusCover_sphereTube_flip hτ, ← hcov b hσ] at h
    have g := isFramedSurgeryGluing (isFramedLinkTubes_sphereTube hτ' h.1.2.2.1) h ?_
      fun p _ hp => absurd hp (Canon.not_isBoundaryPoint _)
    · rw [Manifold.toOther_sphereOrientation] at g
      have g' := isSurgeryGluing_flip (hτ'.isSurgeryGluing_of_isFramedSurgeryGluing g) b
      have h2 : ∀ b t, angleFlip b (angleFlip b t) = t := fun b t => by
        cases b <;> simp [Canon.Link.angleFlip_apply]
      have h3 : ∀ i p, onSolidTorus (fun p => σ i (angleFlip (b i) p.1, p.2)) (tubeCover p) =
          σ i (angleFlip (b i) p.1, p.2) := fun i p => Canon.Link.onSolidTorus_tubeCover
        (f := fun p => σ i (angleFlip (b i) p.1, p.2)) (fun t z =>
          Canon.Link.periodic_angleFlip (f := fun t => σ i (t, z)) (fun t => hσ i t z) _ t) p
      simpa only [Function.comp_def, h3, Canon.Link.discFlip_discFlip, h2, Prod.mk.eta] using g'
    · rintro i ⟨z, x⟩ (hx : 1 ≤ ‖x‖)
      have h1 := hout i (angleFlip (b i) (Complex.arg (Circle.exp x.arg) / (2 * π)))
        (Complex.arg z / (2 * π)) ‖x‖ hx
      rw [← Canon.Link.discFlip_polar, Canon.Link.unitPoint_arg, Canon.Link.unitPoint_arg,
        Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at h1
      exact h1.symm

/-- **One map presents results in both forms.**  Let `τ i` be open tubes about the components of a
link in `ℝ³`.  Some new solid tori make a map `ψ` a surgery gluing of the proofs exactly when some
new solid tori make it an official surgery along the `τ i`, those that reverse orientation turned
over. -/
theorem exists_isSurgeryGluing_iff (hτ : L.IsOpenTubeFamily τ) (o : Manifold.Orientation (𝓡 3) M)
    (ψ : Canon.SphereThree → M) :
    (∃ σ, L.IsSurgeryGluing o.toOther τ ψ σ) ↔
      ∃ (b : Fin L.numComponents → Bool) (ν : Fin L.numComponents → ℝ × ℂ → M),
        Clasper.IsFramedSurgery (Manifold.sphereOrientation 3)
          (fun i q => Canon.toSphereThree (τ i (q.1 / (2 * π), discFlip (b i) q.2))) o ψ ν := by
  constructor
  · rintro ⟨σ, g⟩
    obtain ⟨-, -, -, b, h⟩ := (isSurgeryGluing_iff o).1 g
    exact ⟨b, _, h⟩
  · rintro ⟨b, ν, h⟩
    have hτ' := isOpenTubeFamily_flip hτ b
    rw [← solidTorusCover_sphereTube_flip hτ] at h
    obtain ⟨σ, g⟩ := (exists_isFramedSurgeryGluing_iff
      (isFramedLinkTubes_sphereTube hτ' h.1.2.2.1) o ψ).2 ⟨ν, h⟩
    rw [Manifold.toOther_sphereOrientation] at g
    have g' := isSurgeryGluing_flip (hτ'.isSurgeryGluing_of_isFramedSurgeryGluing g) b
    simp only [Canon.Link.discFlip_discFlip, Prod.mk.eta] at g'
    exact ⟨_, g'⟩

end Published2.Links.FramedSurgery
