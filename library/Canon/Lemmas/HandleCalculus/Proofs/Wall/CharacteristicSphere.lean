/-
The classes off the sphere of an exchange with a manifold of even form.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SmallExchange
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SweepTransvection
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.NotTwist

/-!
# A characteristic sphere

The surgery on a circle in a simply connected manifold is a sum, so it has spherical classes only
if the manifold has.  A circle tube may be moved to a small one, whose parallel bounds off it.
When the manifold has even form its sweeps bring the tube back untwisted, so all classes off the
sphere of an exchange with it have even square.

## Main results

* `HandleCalculus.Wall.IsExchange.spherical_source`: spherical classes.
* `HandleCalculus.Wall.IsExchange.exists_disc`: an exchange with a disc off the circle.
* `HandleCalculus.Wall.IsExchange.even_of_mem_classesOff`: even squares.
-/

open Set Function Filter Topology Metric AlgebraicTopology SingularHomology Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector)
open BordismB (IsSphereProductSum IsInteriorSum)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- The second homology of the two-sphere has a generator. -/
theorem exists_sphereGenerator : ∃ γ : H₂ S2, ∀ y, ∃ n : ℤ, y = n • γ := by
  obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
  let ε : H₂ S2 ≃ₗ[ℤ] ℤ := f.trans ULift.moduleEquiv
  exact ⟨ε.symm 1, fun y => ⟨ε y, ε.injective (by simp)⟩⟩

/-- The surgery on a circle in a simply connected manifold is a sum with it. -/
theorem IsExchange.exists_interiorSum [SimplyConnectedSpace Z.carrier] (e : IsExchange Z M T F h) :
    ∃ S, IsInteriorSum S Z M := by
  obtain ⟨x, hx⟩ := exists_isInteriorPoint Z
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum Z hx
  obtain ⟨B, Q, Q₂, -, -, hQ⟩ := exists_planesModel
  obtain ⟨T₀, F₀, h₀, W', F₀', h₀', e₀, hW', e'⟩ := exists_smallTube hW hQ
  obtain ⟨S, ψ, hψ, hs⟩ := hW
  obtain ⟨Φ, ε, hΦ, hε, hcase⟩ := e₀.circleTube.exists_isotopy_pair e.circleTube
  rcases hcase with heq | heq
  · obtain ⟨G, k, hk⟩ := e.exists_of_eq_near (Φ 1) (hΦ.preserves 1) hε heq
    exact ⟨S, hs.of_equiv_right ((e₀.thin hε).equiv_target hk)⟩
  · obtain ⟨G, k, hk⟩ := e.exists_of_eq_near (Φ 1) (hΦ.preserves 1) hε heq
    exact ⟨B, hW'.of_equiv_right ((e'.thin hε).equiv_target hk)⟩

/-- If every class of the surgery is spherical, so is every class of the manifold. -/
theorem IsExchange.spherical_source [SimplyConnectedSpace Z.carrier] (e : IsExchange Z M T F h)
    {γ : H₂ S2} (hsph : ∀ y, ∃ g : C(S2, M.carrier), push₂ g γ = y) (y : H₂ Z.carrier) :
    ∃ g : C(S2, Z.carrier), push₂ g γ = y := by
  obtain ⟨S, hs⟩ := e.exists_interiorSum
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  obtain ⟨c₁, c₂, hbij, -⟩ := (isNeck_of_sumData hd).exists_sumCollapses
  obtain ⟨z, hz⟩ := hbij.2 (y, 0)
  obtain ⟨g, hg⟩ := hsph z
  exact ⟨c₁.comp g, by rw [← push₂_comp, hg]; exact congrArg Prod.fst hz⟩

/-- A disc of a parallel gives one of every nearer parallel, for either tube. -/
theorem IsCircleTube.exists_thinDisc {U : CircleModel → Z.carrier} (hT : IsCircleTube Z T)
    (hU : U = T ∨ U = linearTube T axialTwist) {D : C(R2, Z.carrier)}
    (hD : ∀ v, D v ∉ circleCore T) (hDb : ∀ θ, D (circleVector θ) = T (twistPole, θ))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ D' : C(R2, Z.carrier), (∀ v, D' v ∉ circleCore (thinCircle r U)) ∧
      ∀ θ, D' (circleVector θ) = thinCircle r U (twistPole, θ) := by
  obtain ⟨A, hA, hA'⟩ := hT.exists_collarDiscs hD hDb
  have hpole : ‖twistPole‖ = 1 := by simp [twistPole]
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ squash r twistPole = c • twistPole := by
    refine ⟨r / √2, div_pos hr (by positivity),
      (div_le_one (by positivity)).2 (hr1.trans Real.one_lt_sqrt_two.le), ?_⟩
    simp [squash, hpole]
    norm_num
  refine ⟨A.comp ⟨fun v => (⟨c, hc0.le, hc1⟩, v), by fun_prop⟩, fun v => ?_, fun θ => ?_⟩
  · rcases hU with rfl | rfl
    · rw [circleCore_thinCircle _ hr]
      exact hA' _ hc0.ne' v
    · rw [circleCore_thinCircle _ hr, circleCore_twist]
      exact hA' _ hc0.ne' v
  · show A (_, circleVector θ) = U (squash r twistPole, θ)
    rw [hA, hc]
    rcases hU with rfl | rfl
    · rfl
    · exact congrArg (fun a => T (a, θ)) (axialTwist_twistPole θ c).symm

/-- **An exchange with a disc off the circle**: a thinner sphere tube is exchanged along a circle
with a parallel bounding off it. -/
theorem IsExchange.exists_disc [SimplyConnectedSpace Z.carrier] (e : IsExchange Z M T F h) :
    ∃ (r : ℝ) (T' : CircleModel → Z.carrier) (h' : Z.carrier → M.carrier) (D : C(R2, Z.carrier)),
      0 < r ∧ IsExchange Z M T' (thinSphere r F) h' ∧ (∀ v, D v ∉ circleCore T') ∧
        ∀ θ, D (circleVector θ) = T' (twistPole, θ) := by
  obtain ⟨x, hx⟩ := exists_isInteriorPoint Z
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum Z hx
  have := simplyConnectedSpace_sphereProductSum hW
  obtain ⟨S, ψ, hψ, hs⟩ := hW
  obtain ⟨γ, hγ⟩ : ∃ γ : H₂ S2, ∀ y, ∃ n : ℤ, y = n • γ := exists_sphereGenerator
  obtain ⟨Q, hQ, -⟩ := existsUnique_form Z.orientation
  obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
  obtain ⟨Q', hQ', -⟩ := existsUnique_form W.orientation
  obtain ⟨o, i₁, i₂, j₁, j₂, hd, Φ', T₀, F₀, h₀, e₀, D, u, -, -, -, -, hD, hDb, -⟩ :=
    exists_planeExchange ψ hψ hs hγ hQ hP hQ'
  obtain ⟨Φ, ε, hΦ, hε, hcase⟩ := e₀.circleTube.exists_isotopy_pair e.circleTube
  let r := min ε 1
  have hr : 0 < r := lt_min hε one_pos
  have mk : ∀ U, (∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (T p) = U p) →
      (U = T₀ ∨ U = linearTube T₀ axialTwist) → ∃ (T' : CircleModel → Z.carrier)
        (h' : Z.carrier → M.carrier) (D : C(R2, Z.carrier)),
        IsExchange Z M T' (thinSphere r F) h' ∧ (∀ v, D v ∉ circleCore T') ∧
          ∀ θ, D (circleVector θ) = T' (twistPole, θ) := by
    intro U hU hU'
    have he : Φ 1 ∘ thinCircle r T = thinCircle r U := funext fun p =>
      hU (squash r p.1, p.2) ((norm_squash_lt hr p.1).le.trans (min_le_left _ _))
    obtain ⟨D', hD', hDb'⟩ :=
      e₀.circleTube.exists_thinDisc hU' hD hDb hr (min_le_right _ _)
    exact ⟨_, _, D', he ▸ (e.thin hr).map_source (Φ 1) (hΦ.preserves 1), hD', hDb'⟩
  rcases hcase with heq | heq
  · obtain ⟨T', h', D', he⟩ := mk _ heq (Or.inl rfl)
    exact ⟨r, T', h', D', hr, he⟩
  · obtain ⟨T', h', D', he⟩ := mk _ heq (Or.inr rfl)
    exact ⟨r, T', h', D', hr, he⟩

/-- **The sphere is characteristic**: in an exchange with a manifold of even form all classes off
the sphere have even square. -/
theorem IsExchange.even_of_mem_classesOff [SimplyConnectedSpace Z.carrier]
    [SimplyConnectedSpace M.carrier] (hev : HasEvenForm Z) (e : IsExchange Z M T F h) {γ : H₂ S2}
    (hγ : ∀ x, ∃ n : ℤ, x = n • γ) (hsph : ∀ y, ∃ g : C(S2, M.carrier), push₂ g γ = y)
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {x : H₂ M.carrier} (hx : x ∈ classesOff (sphereCore F)) : Even (Q x x) := by
  obtain ⟨r, T', h', D, hr, e', hD, hDb⟩ := e.exists_disc
  rw [← sphereCore_thinSphere F hr] at hx
  obtain ⟨x', rfl⟩ := hx
  have hH := e'.subsingleton_homologyOne_compl
  obtain ⟨f, hf, -, -, hsurj⟩ := e'.sphereTube.exists_dualClass hQ
  obtain ⟨z, hz⟩ := hsurj hH 1
  obtain ⟨A, hA, hA'⟩ := e'.circleTube.exists_collarDiscs hD hDb
  obtain ⟨r₀, -, hr₀, v₀, hv₀, hker⟩ := e'.exists_homology
  let A₀ : C(R2, Z.carrier) := A.comp ⟨fun v => (0, v), by fun_prop⟩
  have hA₀ : ∀ θ, A₀ (circleVector θ) = T' (0, θ) := fun θ => by
    show A (0, circleVector θ) = _
    simp [hA]
  obtain ⟨g, hg⟩ := e.spherical_source hsph (push₂ r₀ x')
  obtain ⟨G, s, hs, hG, hGi, ⟨hGD, hGc⟩, hGT⟩ := e'.circleTube.exists_return hA₀ g
  rcases hGT with hfix | htw
  · obtain ⟨k, _, -, hk, -⟩ := e'.exists_eichler_of_fixed hH hQ hγ hf hz hA hA' hr₀ hv₀ hker
      G hG hGi hs hfix hGD (x' := x') (by rw [hGc, hg])
    exact ⟨k, by rw [hk, two_mul]⟩
  · exfalso
    have he : G ∘ thinCircle s T' = linearTube (thinCircle s T') axialTwist := by
      rw [← thinCircle_twist]
      exact funext fun p => htw (squash s p.1, p.2) (norm_squash_lt hs p.1)
    exact not_twist_of_hasEvenForm hev (e'.thin hs) (he ▸ (e'.thin hs).map_source G hG)

end HandleCalculus.Wall
