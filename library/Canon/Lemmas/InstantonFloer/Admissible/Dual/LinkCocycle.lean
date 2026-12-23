/-
A cocycle modulo two that is dual to a link and counts the crossings with surfaces.
-/
import Canon.Lemmas.InstantonFloer.Admissible.Dual.FundamentalChain
import Canon.Lemmas.Knot.TubeCollapse
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.TopManifold.ModTwoFundamental.Degree
import Canon.Lemmas.TopManifold.ModTwoFundamental.SolidTorus
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The dual cocycle of a link

Let `L` be a link in a closed oriented 3-manifold.  The disc coordinate of a tube of `L` extends to
a map to the Riemann sphere, and the pull-back of a local cocycle modulo two at the origin is dual
to `L`.  Its value on a closed surface that crosses `L` transversely is the number of crossing
points modulo two.

## Main results

* `InstantonFloer.Admissible.exists_dualCocycle`
-/

open AlgebraicTopology Set Topology
open StableMappingClass.Moduli (crossChain)
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {n : ℕ}
  {L : Knot.Link (𝓡 3) Y n}

/-- The `k`-th open solid torus of a tube. -/
private def solidTorus (T : Knot.Tube L) (k : Fin n) :
    C(Circle × ℂ, Y) :=
  ⟨fun x => T.circleMap k (AddCircle.homeomorphCircle'.symm x.1, x.2),
    (T.continuous_circleMap k).comp (by fun_prop)⟩

private theorem solidTorus_exp (T : Knot.Tube L) (k : Fin n) (t : ℝ) (w : ℂ) :
    solidTorus T k (Circle.exp t, w) = T k (t, w) := by
  have ht : AddCircle.homeomorphCircle'.symm (Circle.exp t) = t :=
    (Homeomorph.symm_apply_eq _).2 (AddCircle.homeomorphCircle'_apply_mk t).symm
  exact congrArg (fun a => T.circleMap k (a, w)) ht

private theorem isOpenEmbedding_solidTorus (T : Knot.Tube L) (k : Fin n) :
    IsOpenEmbedding (solidTorus T k) :=
  (T.isOpenEmbedding_circleMap k).comp
    (AddCircle.homeomorphCircle'.symm.prodCongr (Homeomorph.refl ℂ)).isOpenEmbedding

/-- The value on the fundamental class of a cocycle of degree three that vanishes away from the link
is the sum of its values on the chains of the solid tori. -/
private theorem linearCombination_eq_sum_solidTorus [CompactSpace Y] [T2Space Y]
    (T : Knot.Tube L) {χ : singularCochain Y (ZMod 2) 3}
    (hχ : χ ∈ relativeCocycles (ZMod 2) Y (ZMod 2) L.carrierᶜ 3) {μ : singularChain Y 3}
    (hμ : IsModTwoFundamentalChain μ) {C : singularChain (Circle × ℂ) 3}
    (hC : IsModTwoCycle (Prod.snd ⁻¹' {0}ᶜ : Set (Circle × ℂ)) C)
    (hC' : ∀ a : Circle, modTwoClass ({(a, 0)}ᶜ : Set (Circle × ℂ)) 3 C ≠ 0) :
    Finsupp.linearCombination ℤ χ μ =
      ∑ k, Finsupp.linearCombination ℤ χ (singularChainPush 3 (solidTorus T k) C) := by
  have hY : TopManifold.IsTopologicalManifold 3 Y :=
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
    .of_chartedSpace_euclideanSpace
  have hYb : ∀ y : Y, y ∉ TopManifold.boundary 3 Y := fun y => by
    rw [TopManifold.boundary_eq_empty_of_chartedSpace]
    exact notMem_empty y
  have hL (j k) (x) (t) (h : solidTorus T j x = L k t) : j = k ∧ x.2 = 0 := by
    obtain ⟨s, hs⟩ := Circle.exp_surjective x.1
    rw [← Prod.mk.eta (p := x), ← hs, solidTorus_exp, ← T.core] at h
    exact ⟨(T.injective h).1, (T.injective h).2.1⟩
  have hc (k) : IsModTwoCycle L.carrierᶜ (singularChainPush 3 (solidTorus T k) C) :=
    hC.push (solidTorus T k) fun x hx hxK => by
      obtain ⟨j, t, ht⟩ := by simpa [Knot.Link.carrier] using hxK
      exact hx (hL k j x t ht.symm).2
  have hK : IsCompact L.carrier := isCompact_iUnion fun k =>
    (L.periodic k).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff k).continuous
  rw [← map_sum]
  refine TopManifold.linearCombination_eq_of_forall_modTwoClass_ne_zero (n := 2) hY hK
    (fun y _ => hYb y) hχ (hμ.1.mono (compl_subset_compl.2 (subset_univ _))) (.sum _ hc)
    (fun y _ => hμ.2 y) fun y hy => ?_
  have hs : L.carrierᶜ ⊆ ({y}ᶜ : Set Y) := compl_subset_compl.2 (singleton_subset_iff.2 hy)
  obtain ⟨k, t, rfl⟩ := by simpa [Knot.Link.carrier] using hy
  have h1 := TopManifold.modTwoClass_push_ne_zero (n := 2) (solidTorus T k)
    (isOpenEmbedding_solidTorus T k) (Circle.exp t, 0) (hC.mono (by rintro x hx rfl; exact hx rfl))
    (hC' (Circle.exp t))
  rw [solidTorus_exp, T.core] at h1
  have h2 := modTwoClass_sum_eq (n := 2) (S := ({L k t}ᶜ : Set Y))
    (c := fun k => singularChainPush 3 (solidTorus T k) C) k ((hc k).mono hs) fun j hj =>
      singularChainPush_mem_singularChainsIn_of_forall 3 (solidTorus T j) (T := {L k t}ᶜ)
        (fun x hx => hj (hL j k x t hx).1) _
  exact fun h0 => h1 (h2.symm.trans h0)

/-- The value of a product on the chain of a solid torus is the value of the first factor on the
core, if the second factor is a local cocycle of the disc. -/
private theorem linearCombination_cochainCup_solidTorus (T : Knot.Tube L) (k : Fin n)
    {φ : singularCochain Y (ZMod 2) 1} (hφ : φ ∈ singularCocyclesB (ZMod 2) Y (ZMod 2) 1)
    {τ : singularCochain Y (ZMod 2) 2} {β : singularCochain ℂ (ZMod 2) 2}
    (hτ : singularCochainMap (ZMod 2) (ZMod 2) 2 (solidTorus T k) τ =
      singularCochainMap (ZMod 2) (ZMod 2) 2 (⟨Prod.snd, continuous_snd⟩ : C(Circle × ℂ, ℂ)) β)
    (hβ : β ∈ relativeCocycles (ZMod 2) ℂ (ZMod 2) {0}ᶜ 2) {z : singularChain ℂ 2}
    (hz : singularChainBoundary ℂ 2 z ∈ singularChainsIn ℂ {0}ᶜ 1)
    (hβz : Finsupp.linearCombination ℤ β z = 1) {ℓ : Path (L k 0) (L k 0)}
    (hℓ : ∀ t, ℓ t = L k (2 * Real.pi * t)) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 φ τ)
        (singularChainPush 3 (solidTorus T k) (crossChain 3 TopManifold.circleLoopChain z)) =
      φ (SingularSimplex.ofPath ℓ) := by
  rw [linearCombination_singularChainPush]
  have h1 := singularCochainMap_cochainCup (solidTorus T k) (LinearMap.mul (ZMod 2) (ZMod 2))
    1 2 φ τ
  rw [hτ] at h1
  have h2 := TopManifold.linearCombination_cochainCup_crossChain_circle hz hβ hβz
    (singularCocycleMap (ZMod 2) (ZMod 2) 1 (solidTorus T k) ⟨φ, hφ⟩).2
  refine (congrArg (fun χ => Finsupp.linearCombination ℤ χ _) h1).trans (h2.trans ?_)
  refine congrArg φ (SingularSimplex.ext_toMap fun s => ?_)
  rw [SingularSimplex.toMap_ofPath, hℓ]
  change solidTorus T k (SingularSimplex.toMap (SingularSimplex.ofPath (Circle.loop 0 1)) s, 0) = _
  rw [SingularSimplex.toMap_ofPath]
  change solidTorus T k (Circle.exp (0 + ((1 : ℤ) : ℝ) * (s 1 : ℝ) * (2 * Real.pi)), 0) = _
  rw [solidTorus_exp, T.core]
  congr 1
  push_cast
  ring

/-- The value of a product on the fundamental class is the value of the first factor on the link, if
the second factor vanishes away from the link and is a local cocycle of the disc on each solid
torus. -/
private theorem linearCombination_cochainCup_eq_sum [CompactSpace Y] [T2Space Y] (T : Knot.Tube L)
    {τ : singularCochain Y (ZMod 2) 2} {β : singularCochain ℂ (ZMod 2) 2}
    (hτ : τ ∈ relativeCocycles (ZMod 2) Y (ZMod 2) L.carrierᶜ 2)
    (hτβ : ∀ k, singularCochainMap (ZMod 2) (ZMod 2) 2 (solidTorus T k) τ =
      singularCochainMap (ZMod 2) (ZMod 2) 2 (⟨Prod.snd, continuous_snd⟩ : C(Circle × ℂ, ℂ)) β)
    (hβ : β ∈ relativeCocycles (ZMod 2) ℂ (ZMod 2) {0}ᶜ 2) {z : singularChain ℂ 2}
    (hz : singularChainBoundary ℂ 2 z ∈ singularChainsIn ℂ {0}ᶜ 1)
    (hβz : Finsupp.linearCombination ℤ β z = 1) {μ : singularChain Y 3}
    (hμ : IsModTwoFundamentalChain μ) {φ : singularCochain Y (ZMod 2) 1}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) Y (ZMod 2) 1) {ℓ : ∀ k, Path (L k 0) (L k 0)}
    (hℓ : ∀ k t, ℓ k t = L k (2 * Real.pi * t)) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 φ τ) μ =
      ∑ k, φ (SingularSimplex.ofPath (ℓ k)) := by
  have hC (a) := TopManifold.modTwoClass_crossChain_ne_zero hz hβ hβz a
  have h1 : cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 φ τ ∈
      relativeCocycles (ZMod 2) Y (ZMod 2) L.carrierᶜ (1 + 2) :=
    ⟨cochainCup_mem_relativeCochains_right _ 1 φ hτ.1, cochainCup_mem_singularCocycles _ hφ hτ.2⟩
  have h2 : IsModTwoCycle (Prod.snd ⁻¹' {0}ᶜ : Set (Circle × ℂ))
      (crossChain 3 TopManifold.circleLoopChain z) := .of_boundary_mem (hC 1).1
  exact (linearCombination_eq_sum_solidTorus T h1 hμ h2 fun a => (hC a).2).trans
    (Finset.sum_congr rfl fun k _ =>
      linearCombination_cochainCup_solidTorus T k hφ (hτβ k) hβ hz hβz (hℓ k))

/-- **The dual cocycle of a link.**  A link `L` in a closed oriented 3-manifold has a cocycle `τ`
modulo two with the following properties.  The value of `φ ∪ τ` on the fundamental class is the
value of `φ` on the link, for every cocycle `φ` of degree one.  The value of `τ` on a closed surface
which is transverse to the link is the number of the crossing points. -/
theorem exists_dualCocycle [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    (o : Manifold.Orientation (𝓡 3) Y) (L : Knot.Link (𝓡 3) Y n) :
    ∃ τ ∈ singularCocyclesB (ZMod 2) Y (ZMod 2) 2,
      (∀ μ : singularChain Y 3, IsModTwoFundamentalChain μ →
        ∀ ℓ : ∀ k, Path (L k 0) (L k 0), (∀ k t, ℓ k t = L k (2 * Real.pi * t)) →
          ∀ φ ∈ singularCocyclesB (ZMod 2) Y (ZMod 2) 1,
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 φ τ) μ =
              ∑ k, φ (SingularSimplex.ofPath (ℓ k))) ∧
      ∀ (F : Type) [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
        [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F] (b : singularChain F 2) (f : C(F, Y)),
        IsModTwoFundamentalChain b → ContMDiff (𝓡 2) (𝓡 3) ∞ f →
          (∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (L k)) →
            Finsupp.linearCombination ℤ τ (singularChainPush 2 f b) =
              ((f ⁻¹' L.carrier).ncard : ZMod 2) := by
  obtain ⟨T⟩ := L.nonempty_tube_of_compactSpace o
  obtain ⟨P, hP, hP'⟩ := T.exists_collapse
  -- the Riemann sphere as a manifold
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let h : C(ℂ, S) := ⟨fun w => e w, e.continuous.comp OnePoint.continuous_coe⟩
  have hh : IsOpenEmbedding h := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  let Q : C(Y, S) := ⟨fun y => e (P y), e.continuous.comp P.continuous⟩
  have hQ (k t w) : Q (T k (t, w)) = h w := congrArg e (hP k t w)
  have hQL (y) : Q y = h 0 ↔ ∃ k t, L k t = y := by
    refine ⟨fun hy => ?_, ?_⟩
    · have hy : P y = ((0 : ℂ) : OnePoint ℂ) := e.injective hy
      by_cases hT : ∃ k p, T k p = y
      · obtain ⟨k, ⟨t, w⟩, rfl⟩ := hT
        rw [hP, OnePoint.coe_eq_coe] at hy
        exact ⟨k, t, by rw [hy, T.core]⟩
      · push Not at hT
        rw [hP' y hT] at hy
        exact absurd hy (OnePoint.infty_ne_coe 0)
    · rintro ⟨k, t, rfl⟩
      rw [← T.core, hQ]
  have hS : TopManifold.IsTopologicalManifold 2 S := .of_chartedSpace_euclideanSpace
  have hSb : ∀ p : S, p ∉ TopManifold.boundary 2 S := fun p => by
    rw [TopManifold.boundary_eq_empty_of_chartedSpace]
    exact notMem_empty p
  obtain ⟨θ, hθ, hθn⟩ := TopManifold.exists_notMem_relativeCoboundaries_modTwo hS (hSb (h 0))
  have hτ := (relativeCocycleMap (ZMod 2) (ZMod 2) 2 Q (S := L.carrierᶜ) (T := {h 0}ᶜ)
    (fun y hy hy' => hy (by simpa [Knot.Link.carrier] using (hQL y).1 hy')) ⟨θ, hθ⟩).2
  refine ⟨singularCochainMap (ZMod 2) (ZMod 2) 2 Q θ, hτ.2, fun μ hμ ℓ hℓ φ hφ => ?_,
    fun F _ _ _ _ _ b f hb hf hL => ?_⟩
  · obtain ⟨z, hz, β, hβ, hβz⟩ := TopManifold.exists_planeChain
    have hzc : IsModTwoCycle ({0}ᶜ : Set ℂ) z := .of_boundary_mem hz
    have hm : MapsTo h ({0}ᶜ : Set ℂ) ({h 0}ᶜ : Set S) := fun w hw hw' => hw (hh.injective hw')
    have hθ' := (relativeCocycleMap (ZMod 2) (ZMod 2) 2 h hm ⟨θ, hθ⟩).2
    have hθz := TopManifold.linearCombination_eq_one_of_modTwoClass_ne_zero hS (hSb (h 0)) hθ hθn
      (hzc.push h hm) (TopManifold.modTwoClass_push_ne_zero h hh 0 hzc fun h0 => zero_ne_one
        ((linearCombination_eq_zero_of_modTwoClass_eq_zero hzc h0 hβ).symm.trans hβz))
    rw [linearCombination_singularChainPush] at hθz
    refine linearCombination_cochainCup_eq_sum T hτ (fun k => ?_) hθ' hz hθz hμ hφ hℓ
    refine funext fun σ => congrArg θ (SingularSimplex.ext_toMap fun s => ?_)
    have hQE (x) : Q (solidTorus T k x) = h x.2 := by
      obtain ⟨t, ht⟩ := Circle.exp_surjective x.1
      rw [← Prod.mk.eta (p := x), ← ht, solidTorus_exp, hQ]
    exact hQE (SingularSimplex.toMap σ s)
  · have hF : TopManifold.IsTopologicalManifold 2 F :=
      have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
      .of_chartedSpace_euclideanSpace
    have hFb : ∀ x : F, x ∉ TopManifold.boundary 2 F := fun x => by
      rw [TopManifold.boundary_eq_empty_of_chartedSpace]
      exact notMem_empty x
    have h1 := TopManifold.linearCombination_push_eq_ncard hF hFb hS (hSb (h 0)) hθ hθn hb.1 hb.2
      (Q.comp f) fun x hx => by
        obtain ⟨k, t, ht⟩ := (hQL (f x)).1 hx
        exact T.exists_isOpenEmbedding_of_transverse hf (hL k) hh (hQ k) ht.symm
    rw [singularChainPush_comp, linearCombination_singularChainPush] at h1
    refine h1.trans ?_
    congr 2
    ext x
    exact (hQL (f x)).trans (by simp [Knot.Link.carrier])

end InstantonFloer.Admissible
