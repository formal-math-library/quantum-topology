/-
Classes with compact support dual to knots in an open part of space inside a 3-manifold.
-/
import Canon.Lemmas.Duality.OrientationSign
import Canon.Lemmas.Duality.Oriented.CompactExtension
import Canon.Lemmas.Knot.HalfSolvable.LinkingCocycle
import Canon.Lemmas.Knot.HalfSolvable.TubeModel
import Canon.Lemmas.Knot.HalfSolvable.TubeOrientation
import Canon.Lemmas.Knot.MeridianLinking
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The class dual to a knot

Let a connected open part `U` of `ℝ³` be embedded openly in an oriented 3-manifold `M`.  A knot in
`U` has a cocycle of `M` with compact support near the knot whose cup pairing with a cocycle is a
fixed multiple of the value on the knot and whose value on a chain of `U` is the linking cochain
on its boundary.

## Main results

* `Knot.HalfSolvable.exists_curveClass`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot.HalfSolvable

/-- The open solid torus shrunk into the tube of radius one. -/
def shrink : C(Circle × ℂ, Circle × ℂ) :=
  ⟨fun p => (p.1, (Homeomorph.unitBall p.2 : ℂ)), by fun_prop⟩

/-- Shrinking is an open embedding. -/
theorem isOpenEmbedding_shrink : IsOpenEmbedding shrink :=
  IsOpenEmbedding.id.prodMap
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)

/-- Shrinking keeps the discs inside the unit disc. -/
theorem norm_shrink_lt (p : Circle × ℂ) : ‖(shrink p).2‖ < 1 :=
  mem_ball_zero_iff.1 (Homeomorph.unitBall p.2).2

/-- Shrinking keeps the core and only the core. -/
theorem shrink_snd_eq_zero_iff (p : Circle × ℂ) : (shrink p).2 = 0 ↔ p.2 = 0 := by
  constructor
  · intro h
    have h0 : Homeomorph.unitBall p.2 = Homeomorph.unitBall 0 := Subtype.ext (by
      rw [Homeomorph.coe_unitBall_apply_zero]; exact h)
    exact Homeomorph.unitBall.injective h0
  · intro h
    simp [shrink, h]

/-- A cocycle has one value on two closed curves of a homotopy. -/
theorem linearCombination_loopChain_eq {X : Type} [TopologicalSpace X] {N : Set X}
    {φ : singularCochain X ℤ 1} (hφ : IsVanishingOn (singularCoboundary ℤ X ℤ 1 φ) N)
    (G : C(unitInterval × Circle, X)) (hG : ∀ q, G q ∈ N) (c₀ c₁ : C(Circle, X))
    (h₀ : ∀ z, G (0, z) = c₀ z) (h₁ : ∀ z, G (1, z) = c₁ z) :
    Finsupp.linearCombination ℤ φ (loopChain c₀) =
      Finsupp.linearCombination ℤ φ (loopChain c₁) := by
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 1 φ (annulusChain G)
  rw [singularChainBoundary_annulusChain G c₀ c₁ h₀ h₁, map_sub,
    hφ.linearCombination_eq_zero ?_] at h
  · exact (sub_eq_zero.1 h.symm).symm
  · exact Submodule.sub_mem _
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => hG _) 1)
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => hG _) 1)

/-- A rational cocycle on a set has one value on two closed curves of a homotopy in it. -/
theorem linearCombination_loopChain_eq_rat {X : Type} [TopologicalSpace X] {N : Set X}
    {ψ : singularCochain X ℚ 1} (hψ : ψ ∈ cocyclesOn N 1)
    (G : C(unitInterval × Circle, X)) (hG : ∀ q, G q ∈ N) (c₀ c₁ : C(Circle, X))
    (h₀ : ∀ z, G (0, z) = c₀ z) (h₁ : ∀ z, G (1, z) = c₁ z) :
    Finsupp.linearCombination ℤ ψ (loopChain c₀) =
      Finsupp.linearCombination ℤ ψ (loopChain c₁) := by
  have h := linearCombination_singularCoboundary_eq (R := ℚ) 1 ψ (annulusChain G)
  rw [singularChainBoundary_annulusChain G c₀ c₁ h₀ h₁, map_sub,
    (mem_cocyclesOn.1 hψ).linearCombination_eq_zero ?_] at h
  · exact (sub_eq_zero.1 h.symm).symm
  · exact Submodule.sub_mem _
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => hG _) 1)
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => hG _) 1)

/-- The linking cochain of a knot of space is one on the meridians of its positive tubes, shrunk
into the unit tube. -/
theorem linkingCocycle_meridian {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K)
    (hT : 0 < T.coreFrameDet 0) {μ : singularCochain (EuclideanSpace ℝ (Fin 3)) ℤ 1}
    (hμ : IsVanishingOn (singularCoboundary ℤ _ ℤ 1 μ) (range (K 0))ᶜ)
    (hμv : ∀ c : C(Circle, EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 (fun t => c (Circle.exp t)) →
      (∀ w, c w ∉ range (K 0)) →
        Finsupp.linearCombination ℤ μ (loopChain c) =
          curveLinkingNumber (K 0) fun t => c (Circle.exp t)) :
    singularCochainMap ℤ ℤ 1 (T.circleTubeMap.comp shrink) μ
      (ofPath ((Circle.loop 0 1).map meridianMap.continuous)) = 1 := by
  let c : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    T.circleTubeMap.comp ⟨fun z => (1, (z : ℂ)), by fun_prop⟩
  have hcT : ∀ t, c (Circle.exp t) = T.meridian 0 0 t := fun t => by
    show T.circleTubeMap (1, (Circle.exp t : ℂ)) = T 0 (0, Complex.exp (t * Complex.I))
    rw [← Circle.exp_zero, T.circleTubeMap_exp, Circle.coe_exp]
  have hmiss : ∀ p : Circle × ℂ, p.2 ≠ 0 → T.circleTubeMap p ∉ range (K 0) := fun p hp => by
    have h := (T.circleTubeMap_notMem_carrier_iff p).2 hp
    exact fun ⟨t, ht⟩ => h (mem_iUnion.2 ⟨0, t, ht⟩)
  have hc1 : ContDiff ℝ 1 fun t => c (Circle.exp t) := by
    rw [funext hcT]
    exact ((T.meridian 0).contDiff 0).of_le ENat.LEInfty.out
  have hlk := hμv c hc1 fun w => hmiss _ (Circle.coe_ne_zero w)
  have hone : curveLinkingNumber (K 0) (fun t => c (Circle.exp t)) = 1 := by
    rw [funext hcT, curveLinkingNumber, T.linkingIntegral_meridian 0, Real.sign_of_pos hT, mul_one,
      div_self (by positivity), round_one]
  rw [hone] at hlk
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  have hs := loopChain_eq_single_ofPath ((T.circleTubeMap.comp shrink).comp meridianMap)
  have hval : Finsupp.linearCombination ℤ μ
      (loopChain ((T.circleTubeMap.comp shrink).comp meridianMap)) = 1 := by
    let G : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) := T.circleTubeMap.comp
      ⟨fun q => (1, ((q.1 : ℝ) : ℂ) * (Homeomorph.unitBall (q.2 : ℂ) : ℂ) +
        ((1 - (q.1 : ℝ) : ℝ) : ℂ) * (q.2 : ℂ)), by fun_prop⟩
    rw [← linearCombination_loopChain_eq hμ G (fun q => hmiss _ ?_) c _ (fun z => by simp [G, c])
      (fun z => by simp [G, shrink, meridianMap]), hlk]
    -- a positive multiple of a unit complex number
    have hu : (Homeomorph.unitBall (q.2 : ℂ) : ℂ) = ((√2 : ℝ)⁻¹ : ℝ) * (q.2 : ℂ) := by
      rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, Circle.norm_coe,
        one_pow, Complex.real_smul]
      norm_num
    show ((q.1 : ℝ) : ℂ) * (Homeomorph.unitBall (q.2 : ℂ) : ℂ) +
        ((1 - (q.1 : ℝ) : ℝ) : ℂ) * (q.2 : ℂ) ≠ 0
    rw [hu, ← mul_assoc, ← Complex.ofReal_mul, ← add_mul, ← Complex.ofReal_add]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) (Circle.coe_ne_zero _)
    rcases q.1.2.1.eq_or_lt with h | h
    · rw [← h]; simp
    · exact add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.2 q.1.2.2)
  rw [hs, Finsupp.linearCombination_single, one_smul] at hval
  exact hval

/-- The core circle of the solid torus as a map. -/
def coreMap : C(Circle, Circle × ℂ) := ⟨fun z => (z, 0), by fun_prop⟩

/-- A global cocycle of the solid torus has one value on the core and on the longitude. -/
theorem apply_longitude_eq_core {ψ : singularCochain (Circle × ℂ) ℚ 1}
    (hψ : ψ ∈ singularCocyclesB ℚ (Circle × ℂ) ℚ 1) :
    ψ (ofPath ((Circle.loop 0 1).map longitudeMap.continuous)) =
      Finsupp.linearCombination ℤ ψ (loopChain coreMap) := by
  let G : C(unitInterval × Circle, Circle × ℂ) := ⟨fun q => (q.2, ((q.1 : ℝ) : ℂ)), by fun_prop⟩
  have hψ' : ψ ∈ cocyclesOn (univ : Set (Circle × ℂ)) 1 := by rw [cocyclesOn_univ]; exact hψ
  rw [linearCombination_loopChain_eq_rat hψ' G (fun _ => mem_univ _) coreMap longitudeMap
      (fun z => by simp [G, coreMap]) (fun z => by simp [G, longitudeMap]),
    loopChain_eq_single_ofPath, Finsupp.linearCombination_single, one_smul]

/-- **The class dual to a knot.**  For a connected open part `U` of space, embedded openly by `e`
in an oriented 3-manifold, there is a sign `k` such that every knot `K` in `U` whose
image lies in the open set `B` has a cocycle `u` with compact support in `B` which pairs with a
cocycle `x` of `B` to `k` times the value of `x` on the knot, and whose value on a chain `A` of
`U`, with boundary off the knot, is the linking cochain of `K` on the boundary. -/
theorem exists_curveClass {M : Type} [TopologicalSpace M] [T2Space M]
    {O : singularChain M 3 → M → Prop} (hO : IsOrientation O)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hUc : IsPreconnected U) (e : C(U, M))
    (he : IsOpenEmbedding e) :
    ∃ k : ℚ, (k = 1 ∨ k = -1) ∧
      ∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (c : C(Circle, U)),
      (∀ t, (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = K 0 t) →
      ∀ μ : singularCochain (EuclideanSpace ℝ (Fin 3)) ℤ 1,
        IsVanishingOn (singularCoboundary ℤ _ ℤ 1 μ) (range (K 0))ᶜ →
        (∀ a : C(Circle, EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 (fun t => a (Circle.exp t)) →
          (∀ w, a w ∉ range (K 0)) →
            Finsupp.linearCombination ℤ μ (loopChain a) =
              curveLinkingNumber (K 0) fun t => a (Circle.exp t)) →
        ∀ B : Set M, IsOpen B → (∀ w, e (c w) ∈ B) →
          ∃ u ∈ compactSupportCocycles B 2,
            (∀ x ∈ cocyclesOn B 1, Oriented.cupPairing O B x u =
              k * Finsupp.linearCombination ℤ x (loopChain (e.comp c))) ∧
            ∀ A : singularChain U 2, singularChainBoundary U 2 A ∈
                singularChainsIn U (range c)ᶜ 1 →
              Finsupp.linearCombination ℤ u (singularChainPush 2 e A) =
                (Finsupp.linearCombination ℤ μ (singularChainPush 1
                  ⟨Subtype.val, continuous_subtype_val⟩ (singularChainBoundary U 2 A)) : ℚ) := by
  classical
  set incl : C(U, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩ with hincl
  have : PreconnectedSpace U := Subtype.preconnectedSpace hUc
  have hval : IsOpenEmbedding incl := hU.isOpenEmbedding_subtypeVal
  have hOU : IsOrientation (pullbackOrientation e O) := hO.pullback he.isLocalHomeomorph
  have hOE : IsOrientation (pullbackOrientation incl spaceOrientation) :=
    isOrientation_spaceOrientation.pullback hval.isLocalHomeomorph
  -- one sign on the connected open set
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ,
      pullbackOrientation e O =
        signedOrientation ε (pullbackOrientation incl spaceOrientation) := by
    rcases hOU.eq_or_eq_reverse three_ne_zero hOE with h | h
    · exact ⟨1, funext fun z => funext fun x => propext (by
        rw [signedOrientation, one_smul]; exact h z x)⟩
    · exact ⟨-1, funext fun z => funext fun x => propext (by
        rw [signedOrientation, Units.neg_smul, one_smul]; exact h z x)⟩
  by_cases hex : ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Tube K),
      0 < T.coreFrameDet 0
  swap
  · refine ⟨1, .inl rfl, fun K => ?_⟩
    obtain ⟨T, -, hT⟩ := Tube.exists_positive_closedTube_subset K isOpen_univ (subset_univ _)
    exact absurd ⟨K, T, hT⟩ hex
  obtain ⟨K₀, T₀, hT₀⟩ := hex
  set O₂ := pullbackOrientation shrink (pullbackOrientation T₀.circleTubeMap spaceOrientation)
    with hO₂def
  have hO₁ := isOrientation_spaceOrientation.pullback
    T₀.isOpenEmbedding_circleTubeMap.isLocalHomeomorph
  have hO₂ : IsOrientation O₂ := hO₁.pullback isOpenEmbedding_shrink.isLocalHomeomorph
  have hO₃ : IsOrientation (signedOrientation ε O₂) := hO₂.signed three_ne_zero ε
  obtain ⟨k, hk, hkey⟩ := exists_cupPairing_coboundary_eq hO₃
  refine ⟨k, hk, fun K c hc μ hμ hμv B hB hcB => ?_⟩
  -- a thin positive tube
  set W : Set (EuclideanSpace ℝ (Fin 3)) := incl '' (e ⁻¹' B) with hW
  have hWo : IsOpen W := hval.isOpenMap _ (hB.preimage e.continuous)
  obtain ⟨T, hTW, hT⟩ := Tube.exists_positive_closedTube_subset K hWo fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [Subsingleton.elim i 0]
    exact ⟨c (Circle.exp t), hcB _, hc t⟩
  have hmem : ∀ p, T.circleTubeMap (shrink p) ∈ W := by
    intro p
    apply hTW
    obtain ⟨t, ht⟩ : ∃ t : ℝ, Circle.exp t = p.1 := ⟨_, Circle.exp_arg p.1⟩
    refine mem_iUnion.2 ⟨0, (t, (shrink p).2),
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_shrink_lt p).le⟩, ?_⟩
    rw [← T.circleTubeMap_exp]
    congr 1
    exact Prod.ext ht rfl
  have hWU : W ⊆ U := by rintro _ ⟨x, -, rfl⟩; exact x.2
  let τ : C(Circle × ℂ, U) :=
    ⟨fun p => ⟨T.circleTubeMap (shrink p), hWU (hmem p)⟩, by fun_prop⟩
  have hincl_τ : incl.comp τ = T.circleTubeMap.comp shrink := rfl
  have hτ : IsOpenEmbedding τ := IsOpenEmbedding.of_comp _ hval
    (T.isOpenEmbedding_circleTubeMap.comp isOpenEmbedding_shrink)
  have hτB : ∀ p, e (τ p) ∈ B := fun p => by
    obtain ⟨x, hx, hxe⟩ := hmem p
    rwa [show τ p = x from Subtype.ext hxe.symm]
  -- orientations
  have hτor : MapsOrientation τ O₂ (pullbackOrientation incl spaceOrientation) := by
    intro z x hz
    have h1 := mapsOrientation_pullbackOrientation_self hO₁ isOpenEmbedding_shrink.injective z x hz
    rw [pullbackOrientation_circleTubeMap_eq T₀ T hT₀ hT] at h1
    have h2 := mapsOrientation_pullbackOrientation_self isOrientation_spaceOrientation
      T.isOpenEmbedding_circleTubeMap.injective _ _ h1
    refine pullbackOrientation_of_push Subtype.val_injective ?_
    rw [← singularChainPush_comp, hincl_τ, singularChainPush_comp]
    exact h2
  have hι : IsOpenEmbedding (e.comp τ) := he.comp hτ
  have hιor : MapsOrientation (e.comp τ) (signedOrientation ε O₂) O := by
    intro z x hz
    have h1 := hτor.signed ε z x hz
    rw [← hε] at h1
    rw [singularChainPush_comp]
    exact mapsOrientation_pullbackOrientation_self hO he.injective _ _ h1
  -- the knot in the tube
  have hcore : ∀ w, τ (coreMap w) = c w := fun w => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = w := ⟨_, Circle.exp_arg w⟩
    refine Subtype.ext ?_
    show T.circleTubeMap (shrink (Circle.exp t, 0)) = _
    rw [hc, show shrink (Circle.exp t, 0) = (Circle.exp t, 0) from
      Prod.ext rfl ((shrink_snd_eq_zero_iff (Circle.exp t, 0)).2 rfl), T.circleTubeMap_exp, T.core]
  have hrange : incl '' range c = range (K 0) := by
    ext x
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = w := ⟨_, Circle.exp_arg w⟩
      exact ⟨t, (hc t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, mem_range_self _, hc t⟩
  have hcK : ∀ x : U, x ∉ range c → (x : EuclideanSpace ℝ (Fin 3)) ∉ range (K 0) := fun x hx h => by
    rw [← hrange] at h
    obtain ⟨y, hy, hyx⟩ := h
    exact hx (Subtype.ext hyx ▸ hy)
  -- the class, pulled back to space
  set ν := singularCochainMap ℚ ℚ 1 incl (ratCochain μ) with hνdef
  have hKc : IsCompact (range c) := isCompact_range c.continuous
  have hν : IsVanishingOn (singularCoboundary ℚ U ℚ 1 ν) (range c)ᶜ := by
    intro s hs
    rw [hνdef, ← singularCochainMap_singularCoboundary, ← ratCochain_singularCoboundary,
      singularCochainMap_apply]
    exact hμ.ratCochain _ fun t => by rw [toMap_toSSet_map]; exact hcK _ (hs t)
  obtain ⟨u, huK, hu, η, hη, hue⟩ := exists_isVanishingOn_compl_image_extension he hKc hν
    (singularCoboundary_singularCoboundary 1 ν)
  have hrangeι : e '' range c ⊆ range (e.comp τ) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨coreMap w, congrArg e (hcore w)⟩
  have huι : u ∈ compactSupportCocycles (range (e.comp τ)) 2 :=
    mem_compactSupportCocycles.2 ⟨⟨_, hKc.image e.continuous, hrangeι, huK⟩, hu⟩
  have hιB : range (e.comp τ) ⊆ B := range_subset_iff.2 hτB
  refine ⟨u, mem_compactSupportCocycles.2
    ⟨⟨_, hKc.image e.continuous, hrangeι.trans hιB, huK⟩, hu⟩, fun x hx => ?_, fun A hA => ?_⟩
  · rw [Oriented.cupPairing_pullback hι hO₃ hO hιor hB hιB (rfl : 1 + 2 = 3) hx huι,
      singularCochainMap_comp ℚ ℚ 2, LinearMap.comp_apply, hue, map_add,
      singularCochainMap_singularCoboundary, singularCochainMap_singularCoboundary]
    set ψ := singularCochainMap ℚ ℚ 1 (e.comp τ) x with hψdef
    have hψ : ψ ∈ singularCocyclesB ℚ (Circle × ℂ) ℚ 1 := by
      rw [← cocyclesOn_univ, show (univ : Set (Circle × ℂ)) = e.comp τ ⁻¹' B from
        (eq_univ_of_forall (s := e.comp τ ⁻¹' B) fun p => hτB p).symm]
      exact singularCochainMap_mem_cocyclesOn _ hx
    have hψ' : ψ ∈ cocyclesOn (univ : Set (Circle × ℂ)) 1 := by rw [cocyclesOn_univ]; exact hψ
    have hoff : ∀ p : Circle × ℂ, p.2 ≠ 0 → τ p ∉ range c := by
      rintro p hp ⟨w, hw⟩
      rw [← hcore] at hw
      exact hp (congrArg Prod.snd (hτ.injective hw)).symm
    have hη' : singularCochainMap ℚ ℚ 1 τ η ∈
        compactSupportCochains (univ : Set (Circle × ℂ)) 1 :=
      ⟨core, isCompact_core, subset_univ _, fun s hs => by
        rw [singularCochainMap_apply]
        exact hη _ fun t => by
          rw [toMap_toSSet_map]
          exact hoff _ (by have := hs t; rwa [compl_core] at this)⟩
    have hrat : singularCochainMap ℚ ℚ 1 τ ν =
        ratCochain (singularCochainMap ℤ ℤ 1 (T.circleTubeMap.comp shrink) μ) := by
      rw [hνdef, ← LinearMap.comp_apply, ← singularCochainMap_comp, hincl_τ,
        ratCochain_singularCochainMap]
    have hμ₂ : IsVanishingOn (singularCoboundary ℤ (Circle × ℂ) ℤ 1
        (singularCochainMap ℤ ℤ 1 (T.circleTubeMap.comp shrink) μ)) offCore := by
      intro s hs
      rw [← singularCochainMap_singularCoboundary, singularCochainMap_apply]
      refine hμ _ fun t => ?_
      rw [toMap_toSSet_map]
      exact hcK (τ (toMap s t)) (hoff _ (hs t))
    have hcs := compactSupportCoboundaries_le_compactSupportCocycles _ _
      (mem_compactSupportCoboundaries_succ.2 ⟨_, hη', rfl⟩)
    have hfirst : singularCoboundary ℚ (Circle × ℂ) ℚ 1 (singularCochainMap ℚ ℚ 1 τ ν) ∈
        compactSupportCocycles (univ : Set (Circle × ℂ)) 2 :=
      mem_compactSupportCocycles.2 ⟨⟨core, isCompact_core, subset_univ _, by
        rw [compl_core, hrat, ← ratCochain_singularCoboundary]
        exact hμ₂.ratCochain⟩, singularCoboundary_singularCoboundary 1 _⟩
    rw [Oriented.cupPairing_add_right hO₃ isOpen_univ rfl hψ' hfirst hcs,
      Oriented.cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO₃ isOpen_univ rfl hψ'
        (mem_compactSupportCoboundaries_succ.2 ⟨_, hη', rfl⟩), add_zero, hrat,
      hkey _ hμ₂ (linkingCocycle_meridian T hT hμ hμv) ψ hψ, apply_longitude_eq_core hψ, hψdef,
      linearCombination_singularCochainMap_eq (R := ℚ)]
    congr 2
    rw [singularChainPush, lmapDomain_loopChain]
    congr 1
    exact ContinuousMap.ext fun w => congrArg e (hcore w)
  · rw [← linearCombination_singularCochainMap_eq (R := ℚ), hue,
      ← map_add (singularCoboundary ℚ U ℚ 1), linearCombination_singularCoboundary_eq (R := ℚ),
      linearCombination_add_cochain, hη.linearCombination_eq_zero hA, add_zero, hνdef,
      linearCombination_singularCochainMap_eq (R := ℚ), linearCombination_ratCochain]

end Knot.HalfSolvable
