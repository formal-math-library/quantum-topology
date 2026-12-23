import Canon.Bridge.Proofs.Export.Surgery.CycleLinking
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Export.Surgery.CycleLinking
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceCircleMap
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingGauss
import Canon.Lemmas.FloerLinks.Greene.Recognition.ZeroFraming

/-!
# Linking read by maps to the circle

The proofs on lens space surgeries read how often a closed curve of the three-sphere links a knot
from maps of the complement to the circle.  For knots and closed curves of space this is the
official linking number of the curve as a singular cycle.

## Main results

* `Published3.Links.eq_of_hasLinking`: the number is unique.
* `Published3.Links.hasLinking_iff_isCycleLinkingNumber`
-/

open AlgebraicTopology CategoryTheory Export FloerLinks.Greene Set Simplicial Opposite
open scoped Manifold unitInterval

noncomputable section

namespace Published3.Links

/-- A closed curve off a knot in the three-sphere links it a unique number of times. -/
theorem eq_of_hasLinking
    {k : Knot.Link (𝓡 3) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {γ : ℝ → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hγ : ∀ t, γ t ∈ k.complement)
    {d e : ℤ} (hd : HasLinking k γ d) (he : HasLinking k γ e) : d = e := by
  obtain ⟨T, hz, ho, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere k isOpen_univ
    (subset_univ _)
  obtain ⟨u, hu⟩ := FloerAnalysis.Surgery.exists_circleMap_degree_tube k T ho hz
  let μ : C(Circle, k.complement) := ⟨fun v => ⟨T 0 (0, (v : ℂ)),
    T.mem_complement 0 0 v.coe_ne_zero⟩, ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  have hμ : Circle.degree (u.comp μ) = 1 :=
    hu μ (fun _ => 0) (fun t => t) (fun _ => 1) 1 0 continuous_const continuous_id
      continuous_const (fun _ => one_pos) (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
      fun s => by simp [μ, Circle.coe_exp]
  have hw : ∀ μ' : ℝ → k.complement, (∀ t, (μ' t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp ((t : ℂ) * Complex.I))) → HasWinding (fun t => u (μ' t)) 1 :=
    fun μ' hμ' => hμ ▸ hasWinding_degree (u.comp μ) fun t =>
      congrArg u (Subtype.ext ((hμ' t).trans (by simp [μ, Circle.coe_exp])))
  exact (hd T ho u hw (fun t => ⟨γ t, hγ t⟩) fun _ => rfl).unique
    (he T ho u hw (fun t => ⟨γ t, hγ t⟩) fun _ => rfl)

/-- A map to the circle as a cochain: its value on a closed curve is the winding. -/
theorem circleCochain_circleLoop {X : Type} [TopologicalSpace X] (Θ : C(X, Circle))
    (f : C(Circle, X)) {d : ℤ} (h : HasWinding (fun t => Θ (f (Circle.exp t))) d) :
    circleCochain ℤ (1 : ℤ) (singularSimplexMap 1 Θ
      (SingularSimplex.ofPath (FundamentalGroup.circleLoop f))) = d := by
  unfold singularSimplexMap
  rw [SingularSimplex.toSSet_map_ofPath, circleCochain_ofPath, smul_eq_mul, mul_one]
  exact congrArg Multiplicative.toAdd ((hasWinding_iff_fundamentalGroupEquiv (by fun_prop)
    ((FundamentalGroup.circleLoop f).map Θ.continuous) (fun s => rfl) d).1 h)

/-- Homologous multiples of closed curves have equal windings under a map to the circle. -/
theorem winding_eq_mul_of_boundary_eq {X : Type} [TopologicalSpace X] (Θ : C(X, Circle))
    {f g : C(Circle, X)} {a b m : ℤ} (ha : HasWinding (fun t => Θ (f (Circle.exp t))) a)
    (hb : HasWinding (fun t => Θ (g (Circle.exp t))) b) {w : singularChain X 2}
    (hw : singularChainBoundary X 2 w =
      Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop f)) 1 -
        Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop g)) m) :
    a = m * b := by
  have hc : circleCochain ℤ (1 : ℤ) ∈ singularCocyclesB ℤ Circle ℤ 1 := by
    rw [singularCocycles_one_eq]
    exact circleCochain_mem_oneCocycles ℤ 1
  let ψ := singularCocycleMap ℤ ℤ 1 Θ ⟨_, hc⟩
  have h0 : Finsupp.linearCombination ℤ (ψ : singularCochain _ ℤ 1)
      (singularChainBoundary X 2 w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ), mem_singularCocycles_iff.1 ψ.2]
    simp
  have e1 : (ψ : singularCochain _ ℤ 1)
    (SingularSimplex.ofPath (FundamentalGroup.circleLoop f)) = a := circleCochain_circleLoop Θ f ha
  have e2 : (ψ : singularCochain _ ℤ 1)
    (SingularSimplex.ofPath (FundamentalGroup.circleLoop g)) = b := circleCochain_circleLoop Θ g hb
  rw [hw, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, e1, e2] at h0
  simpa [sub_eq_zero] using h0

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The official linking number of a closed curve of space is the number read by maps to the
circle. -/
theorem hasLinking_of_isCycleLinkingNumber {ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))}
    (hℓ : ∀ z, ℓ z ∉ range (K 0)) {m : ℤ} (h : IsCycleLinkingNumber K
      (Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop ℓ)) 1) m) :
    HasLinking K.toSphere (fun t => Knot.stereoInv (ℓ (Circle.exp t))) m := by
  obtain ⟨P, l, Z, hP, hlk, hl, ⟨w, hw⟩, hZ⟩ := h
  intro U hU Θ hΘ γ' hγ'
  have hcK : ContDiff ℝ 1 (K 0) := (K.contDiff 0).of_le (by simp)
  have hcP : ContDiff ℝ 1 (P 1) := (P.contDiff 1).of_le (by simp)
  let j : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    Knot.curveLoop (P 1) hcP.continuous (P.periodic 1)
  have hje : ∀ t, j (Circle.exp t) = P 1 t := Knot.curveLoop_exp _ _ _
  have hj : ∀ z, j z ∉ range (K 0) := by
    rintro z ⟨u, hu⟩
    rw [← Circle.exp_arg z, hje] at hu
    exact P.apply_ne_of_ne (by decide : (0 : Fin 2) ≠ 1) u _ ((hP u).trans hu)
  have h1 : Knot.linkingWith hcK (K.periodic 0) j hj = 1 := by
    rw [← Knot.curveLinkingNumber_eq_linkingWith hcK (K.periodic 0) hcP j hj hje, ← hlk,
      Knot.Link.linkingNumber, if_neg (by decide), funext hP]
  let Θ' := Θ.comp (complementToSphere K)
  let f : C(Circle, ↥(range (K 0))ᶜ) := ⟨fun z => ⟨ℓ z, hℓ z⟩, ℓ.continuous.subtype_mk _⟩
  let g : C(Circle, ↥(range (K 0))ᶜ) := ⟨fun z => ⟨j z, hj z⟩, j.continuous.subtype_mk _⟩
  have hg : HasWinding (fun t => Θ' (g (Circle.exp t))) 1 := h1 ▸ hasLinking_linkingWith j hj U hU Θ
    hΘ (fun t => complementToSphere K (g (Circle.exp t))) fun t => rfl
  obtain ⟨a, ha⟩ := exists_hasWinding (f := fun t => Θ' (f (Circle.exp t))) (by fun_prop) (by simp)
  have hw' : singularChainBoundary _ 2 w =
      Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop f)) 1 -
        Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop g)) m := by
    let i : C(↥(range (K 0))ᶜ, EuclideanSpace ℝ (Fin 3)) := (ContinuousMap.id _).restrict _
    have hi : Function.Injective (singularChainPush 1 i) :=
      Finsupp.mapDomain_injective (singularSimplexMap_injective 1 Subtype.val_injective)
    have hZ' : singularChainPush 2 i w = Z := hw
    have hl' : singularSimplexMap 1 i
        (SingularSimplex.ofPath (FundamentalGroup.circleLoop g)) = l :=
      SingularSimplex.ext_toMap fun s => by
        rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, SingularSimplex.toMap_ofPath]
        exact (hje _).trans (hl s).symm
    refine hi ((singularChainBoundary_singularChainPush 2 i w).symm.trans ?_)
    rw [hZ', hZ, map_sub, singularChainPush_single, singularChainPush_single, hl']
    congr 2
  have key := winding_eq_mul_of_boundary_eq Θ' ha hg hw'
  rw [show (fun t => Θ (γ' t)) = fun t => Θ' (f (Circle.exp t)) from
    funext fun t => congrArg Θ (Subtype.ext (hγ' t)), ← mul_one m, ← key]
  exact ha

/-- Every closed curve of space off a knot has an official linking number with it. -/
theorem exists_isCycleLinkingNumber {ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))}
    (hℓ : ∀ z, ℓ z ∉ range (K 0)) : ∃ m, IsCycleLinkingNumber K
      (Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop ℓ)) 1) m := by
  have hmem : ∀ s, FundamentalGroup.circleLoop ℓ s ∈ K.toPeriodOne.complement := fun s h => by
    rw [Knot.Link.image_toPeriodOne] at h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hℓ _ (Subsingleton.elim i 0 ▸ hi)
  let c : C(I, ↥K.toPeriodOne.complement) :=
    ⟨fun s => ⟨_, hmem s⟩, (FundamentalGroup.circleLoop ℓ).continuous.subtype_mk _⟩
  have hc : Canon.singularBoundary _ 0 (Canon.pathSimplex c).toChain = 0 := by
    rw [Canon.singularBoundary_pathSimplex, sub_eq_zero]
    exact congrArg (fun x => Canon.SingularSimplex.toChain (ContinuousMap.const _ x :
      Canon.SingularSimplex _ 0)) (Subtype.ext (by simp [c]))
  obtain ⟨P, hP, h1⟩ := CycleLinking.exists_link_linkingNumber_eq_one K 0
  obtain ⟨T, hT, hb⟩ := CycleLinking.exists_boundary_eq K 0 hP h1 hc
  refine ⟨Canon.evalChain (K.toPeriodOne.linkingCocycle (0 : Fin 1))
    (Canon.pushChain K.toPeriodOne.complementMap 1 (Canon.pathSimplex c).toChain), P,
    SingularSimplex.ofMap (CycleLinking.secondLoop P), (otherChainEquiv _ 2).symm T, hP, h1,
    fun s => congrFun (congrArg DFunLike.coe (SingularSimplex.toMap_ofMap _)) s,
    (otherChainEquiv_symm_mem_iff T).2 hT, (otherChainEquiv _ 1).injective ?_⟩
  rw [otherChainEquiv_boundary, AddEquiv.apply_symm_apply, hb, map_sub,
    otherChainEquiv_single_ofMap]
  have e : SingularSimplex.ofPath (FundamentalGroup.circleLoop ℓ) = SingularSimplex.ofMap
      ((Canon.subtypeInclusion K.toPeriodOne.complement).comp (Canon.pathSimplex c)) :=
    SingularSimplex.ext_toMap fun s => by
      rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofMap]
      rfl
  rw [e, otherChainEquiv_single_ofMap, one_zsmul, Canon.pushChain_toChain]

/-- **Linking read by maps to the circle.**  For a knot and a closed curve of space it is the
official linking number of the closed curve, as a singular cycle, with the knot. -/
theorem hasLinking_iff_isCycleLinkingNumber {ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))}
    (hℓ : ∀ z, ℓ z ∉ range (K 0)) (d : ℤ) :
    HasLinking K.toSphere (fun t => Knot.stereoInv (ℓ (Circle.exp t))) d ↔ IsCycleLinkingNumber K
      (Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop ℓ)) 1) d := by
  refine ⟨fun h => ?_, hasLinking_of_isCycleLinkingNumber hℓ⟩
  obtain ⟨m, hm⟩ := exists_isCycleLinkingNumber hℓ
  rwa [eq_of_hasLinking (fun t => (complementToSphere K ⟨_, hℓ (Circle.exp t)⟩).2) h
    (hasLinking_of_isCycleLinkingNumber hℓ hm)]

end Published3.Links
