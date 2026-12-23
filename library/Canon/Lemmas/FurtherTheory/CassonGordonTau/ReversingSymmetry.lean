/-
A surgery with an orientation reversing symmetry of its character has vanishing `τ`.
-/
import Canon.Knot.CassonGordonTau
import Canon.Lemmas.CassonGordon.Obstruction.SignatureExists
import Canon.Lemmas.CassonGordon.Acyclicity.LoopHomotopy
import Canon.Lemmas.Knot.CharacterPair

/-!
# An orientation reversing symmetry makes `τ` vanish

If the zero surgery `N` of the lift has an orientation reversing diffeomorphism which keeps the
character and the degree, the cylinder over `N` is a bounding pair of two copies.  When a loop of
maps on a finite cover of `N` has a nonzero value of the cocycle, as a flow along a circle direction
has, its twisted intersection matrix is empty; its signature is zero as it retracts into its
boundary.  So `τ` is zero, without any other bounding pair being known.

## Main results

* `FurtherTheory.CassonGordonTau.hasZero_of_reversing_symmetry`.
* `FurtherTheory.CassonGordonTau.isCocycleCover_prod`: the cover of a product with an interval.
-/

open scoped Manifold ContDiff LaurentPolynomial Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set
open Knot (IsLiftMeridian HasZeroCassonGordonTau IsSmoothCyclicBranchedCover Link)
open Knot.CassonGordon (IsCocycleCover)
open Knot.IsTwistedIntersectionMatrix (trackSimplex)
open Knot.IsZeroSurgeryOfLift (chainImage)

noncomputable section

namespace FurtherTheory.CassonGordonTau

variable {W X E G : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace E]
  [AddCommGroup G] {J : Type} [TopologicalSpace J]

/-- The cover of a space that is a product with `J`, from a cover of the other factor. -/
def prodProj (Φ : W ≃ₜ J × X) (p : C(E, X)) : C(J × E, W) :=
  (Φ.symm : C(J × X, W)).comp ((ContinuousMap.id J).prodMap p)

/-- The projection of such a product onto the other factor. -/
def prodSnd (Φ : W ≃ₜ J × X) : C(W, X) :=
  (ContinuousMap.snd : C(J × X, X)).comp (Φ : C(W, J × X))

theorem prodSnd_prodProj (Φ : W ≃ₜ J × X) (p : C(E, X)) (x : J × E) :
    prodSnd Φ (prodProj Φ p x) = p x.2 := by simp [prodSnd, prodProj]

/-- A cover of a cocycle gives one of its pull-back to the product. -/
theorem isCocycleCover_prod {c : singularCochain X G 1} {p : C(E, X)} {b : E → G}
    (hp : IsCocycleCover c p b) (Φ : W ≃ₜ J × X) :
    IsCocycleCover (fun σ => c (singularSimplexMap 1 (prodSnd Φ) σ)) (prodProj Φ p)
      fun x => b x.2 where
  edge τ := by
    have h := hp.edge (singularSimplexMap 1 (ContinuousMap.snd : C(J × E, E)) τ)
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply] at h
    refine Eq.trans (congrArg (b _ + c ·) (SingularSimplex.ext_toMap fun t => ?_)) h
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, prodSnd_prodProj]
    rfl
  lift k σ g := by
    obtain ⟨τ, ⟨hτ, hτg⟩, hu⟩ := hp.lift k (singularSimplexMap k (prodSnd Φ) σ) g
    have hval : ∀ s, p (SingularSimplex.toMap τ s) = prodSnd Φ (SingularSimplex.toMap σ s) :=
      fun s => by
        have h := DFunLike.congr_fun (congrArg SingularSimplex.toMap hτ) s
        rwa [toMap_singularSimplexMap, toMap_singularSimplexMap] at h
    let ρ : (TopCat.toSSet.obj (TopCat.of (J × E))) _⦋k⦌ := SingularSimplex.ofMap
      (((ContinuousMap.fst : C(J × X, J)).comp
        ((Φ : C(W, J × X)).comp (SingularSimplex.toMap σ))).prodMk (SingularSimplex.toMap τ))
    refine ⟨ρ, ⟨SingularSimplex.ext_toMap fun s => Φ.injective ?_, ?_⟩, fun ρ' hρ' => ?_⟩
    · simp only [toMap_singularSimplexMap, ρ, SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply]
      simp only [prodProj, ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
        ContinuousMap.prod_eval]
      exact (Φ.apply_symm_apply _).trans (Prod.ext rfl (hval s))
    · simp only [ρ, SingularSimplex.toMap_ofMap]
      exact hτg
    · have h2 := hu (singularSimplexMap k (ContinuousMap.snd : C(J × E, E)) ρ')
        ⟨SingularSimplex.ext_toMap fun s => ?_, by
          rw [toMap_singularSimplexMap]; exact hρ'.2⟩
      · refine SingularSimplex.ext_toMap fun s => Prod.ext ?_ ?_
        · have h1 := congrArg (fun w => (Φ w).1)
            (DFunLike.congr_fun (congrArg SingularSimplex.toMap hρ'.1) s)
          simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply] at h1
          simp only [ρ, SingularSimplex.toMap_ofMap]
          refine Eq.trans ?_ h1
          simp [prodProj]
        · simp only [ρ, SingularSimplex.toMap_ofMap]
          have h1 := DFunLike.congr_fun (congrArg SingularSimplex.toMap h2) s
          rwa [toMap_singularSimplexMap] at h1
      · conv_rhs => rw [← hρ'.1]
        simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, prodSnd_prodProj]
        rfl

section Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {n m : ℕ} {χ : SingularHomology.integralH1 M →+ ZMod m}

/-- **An orientation reversing symmetry of the surgery that keeps the character and the degree
makes `τ` zero**, a loop of maps on a finite cover having a nonzero value of the cocycle. -/
theorem hasZero_of_reversing_symmetry (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p) (N : BordismB.ClosedOrientedManifold 3)
    {f : C(↥((p ⁻¹' K.carrier)ᶜ), N.carrier)} {μ : SingularHomology.integralH1 N.carrier}
    (hN : IsLiftMeridian K o p N.orientation f μ)
    (T : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier)
    (hT : N.orientation.Preserves (-N.orientation) T)
    {a : singularCochain N.carrier (ZMod m × ℤ) 1}
    (ha : a ∈ singularCocyclesB ℤ N.carrier (ZMod m × ℤ) 1)
    {d : SingularHomology.integralH1 N.carrier →+ ℤ} (hd : d μ = 1)
    (hres : Knot.IsCassonGordonBoundingPair.IsRestriction χ d
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((p ⁻¹' K.carrier)ᶜ), M)) f
      (ContinuousMap.id N.carrier) a)
    (hTa : ∀ c : singularChain N.carrier 1, singularChainBoundary N.carrier 1 c = 0 →
      Finsupp.linearCombination ℤ a (singularChainPush 1 ⟨T, T.continuous⟩ c) =
        Finsupp.linearCombination ℤ a c)
    {G : Type} [AddCommGroup G] [Fintype G] {E : Type} [TopologicalSpace E]
    {c : singularCochain N.carrier G 1} {q : C(E, N.carrier)} {b : E → G}
    (hq : IsCocycleCover c q b) (H : C(unitInterval × E, E)) (h0 : ∀ e, H (0, e) = e)
    (h1 : ∀ e, q (H (1, e)) = q e) {g₀ : ZMod m × ℤ} (hg₀ : g₀ ≠ 0)
    (hw : ∀ e, a (singularSimplexMap 1 q (trackSimplex H e)) = g₀) :
    HasZeroCassonGordonTau K o p χ := by
  have : NeZero m := ⟨hm.ne_zero⟩
  let W := BordismB.cylinder N
  obtain ⟨zN, hzN⟩ := N.exists_isFundamentalCycle
  let R : C(N.carrier, N.carrier) := ⟨T, T.continuous⟩
  have hy : Manifold.IsFundamentalCycle N.orientation (-singularChainPush 3 R zN) := by
    have h := (hzN.push_diffeomorph T hT).neg_orientation
    rwa [Manifold.Orientation.neg_neg] at h
  obtain ⟨z, hz, hdz⟩ := BordismB.exists_isFundamentalCycle_boundary_eq W hy hzN
  let g : Fin 2 → C(N.carrier, W.carrier) := ![W.outEnd, W.inEnd.comp R]
  let Φ : W.carrier ≃ₜ Icc (0 : ℝ) 1 × N.carrier :=
    (BordismB.cylinderDiffeomorph N).toHomeomorph
  have hinj : Function.Injective (fun x : Fin 2 × N.carrier => g x.1 x.2) := by
    have hdisj : ∀ x y, W.outEnd x ≠ W.inEnd y := fun x y h =>
      Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨(Manifold.halfLineMk 0, x), h⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    fin_cases i <;> fin_cases j
    · exact Prod.ext rfl ((Prod.ext_iff.1 (W.injective_outCollar h)).2 :)
    · exact absurd h (hdisj x (R y))
    · exact absurd h.symm (hdisj y (R x))
    · exact Prod.ext rfl (T.injective ((Prod.ext_iff.1 (W.injective_inCollar h)).2 :))
  have hbd : (𝓡∂ 4).boundary W.carrier = range W.inEnd ∪ range W.outEnd := by
    rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
    rfl
  have hran : range (fun x : Fin 2 × N.carrier => g x.1 x.2) = (𝓡∂ 4).boundary W.carrier := by
    rw [hbd]
    ext w
    constructor
    · rintro ⟨⟨j, x⟩, rfl⟩
      fin_cases j
      · exact Or.inr ⟨x, rfl⟩
      · exact Or.inl ⟨R x, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨(1, T.symm x), congrArg W.inEnd (T.apply_symm_apply x)⟩
      · exact ⟨(0, x), rfl⟩
  have hsm : ∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j) ∧
      ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) x) := fun j => by
    fin_cases j
    · exact ⟨BordismB.contMDiff_outEnd W, BordismB.injective_mfderiv_outEnd W⟩
    · refine ⟨(BordismB.contMDiff_inEnd W).comp T.contMDiff, fun x => ?_⟩
      change Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) (W.inEnd ∘ T) x)
      rw [mfderiv_comp x ((BordismB.contMDiff_inEnd W).mdifferentiable (by simp) (T x))
        (T.mdifferentiable (by simp) x)]
      refine (BordismB.injective_mfderiv_inEnd W (T x)).comp ?_
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe T (by simp)]
      exact ContinuousLinearEquiv.injective _
  have hsum : singularChainBoundary W.carrier 4 z = ∑ j, chainImage (g j) zN := by
    rw [hdz, Fin.sum_univ_two, map_neg, sub_neg_eq_add, ← singularChainPush_comp]
    rfl
  let aW : singularCochain W.carrier (ZMod m × ℤ) 1 := fun σ =>
    a (singularSimplexMap 1 (prodSnd Φ) σ)
  have haW : aW ∈ singularCocyclesB ℤ W.carrier (ZMod m × ℤ) 1 :=
    (singularCocycleMap ℤ (ZMod m × ℤ) 1 (prodSnd Φ) ⟨a, ha⟩).2
  have hrestr : ∀ j, Knot.IsCassonGordonBoundingPair.IsRestriction χ d
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((p ⁻¹' K.carrier)ᶜ), M)) f (g j) aW :=
    fun j c' hc' => by
      have hfc : singularChainBoundary N.carrier 1 (singularChainPush 1 f c') = 0 := by
        rw [singularChainBoundary_singularChainPush, hc', map_zero]
      refine Eq.trans ?_ (hres c' hc')
      change Finsupp.linearCombination ℤ aW (singularChainPush 1 ((g j).comp f) c') =
        Finsupp.linearCombination ℤ a (singularChainPush 1 ((ContinuousMap.id N.carrier).comp f) c')
      rw [linearCombination_singularChainPush]
      fin_cases j
      · rw [linearCombination_singularChainPush]
        refine congrArg (Finsupp.linearCombination ℤ · c') (funext fun σ => congrArg a ?_)
        exact SingularSimplex.ext_toMap fun _ => rfl
      · rw [ContinuousMap.id_comp, ← hTa _ hfc, linearCombination_singularChainPush,
          linearCombination_singularChainPush]
        refine congrArg (Finsupp.linearCombination ℤ · c') (funext fun σ => congrArg a ?_)
        exact SingularSimplex.ext_toMap fun _ => rfl
  have hqW := isCocycleCover_prod hq Φ
  let H' : C(unitInterval × (Icc (0 : ℝ) 1 × E), Icc (0 : ℝ) 1 × E) :=
    ⟨fun x => (x.2.1, H (x.1, x.2.2)), by fun_prop⟩
  have hbasis : Knot.IsTwistedIntersectionMatrix.IsBasisMatrix ((𝓡∂ 4).boundary W.carrier) aW z
      (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) := by
    refine Knot.CassonGordon.isBasisMatrix_empty_of_loopHomotopy hqW H'
      (fun e => Prod.ext rfl (h0 e.2)) (fun e => congrArg Φ.symm (Prod.ext rfl (h1 e.2)))
      (fun t e he => ?_) hg₀ (fun e => ?_) haW z
    · rw [hbd] at he ⊢
      have key : ∀ (y : N.carrier) (w : W.carrier), w ∈ range W.inEnd ∪ range W.outEnd →
          Φ.symm ((Φ w).1, y) ∈ range W.inEnd ∪ range W.outEnd := by
        rintro y _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
        · exact Or.inl ⟨y, rfl⟩
        · exact Or.inr ⟨y, rfl⟩
      have h' := key (q (H (t, e.2))) _ he
      simp only [prodProj, ContinuousMap.comp_apply] at h'
      simpa [prodProj, H'] using h'
    · refine Eq.trans (congrArg a ?_) (hw e.2)
      refine SingularSimplex.ext_toMap fun s => ?_
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, prodSnd_prodProj,
        trackSimplex, SingularSimplex.toMap_ofMap]
      rfl
  have hsig : Manifold.IsSignature 1 W.orientation 0 := by
    obtain ⟨s, hs⟩ := Manifold.exists_isSignature_of_isFundamentalCycle (k := 1) hz
    let r : C(W.carrier, W.carrier) := W.outEnd.comp (prodSnd Φ)
    have hr : ∀ w, r w ∈ (𝓡∂ 4).boundary W.carrier := fun w => by
      rw [hbd]; exact Or.inr ⟨_, rfl⟩
    let F : (ContinuousMap.id W.carrier).Homotopy r :=
      { toFun := fun x => Φ.symm (Set.projIcc 0 1 zero_le_one
          ((1 - (x.1 : ℝ)) * ((Φ x.2).1 : ℝ) + x.1), (Φ x.2).2)
        continuous_toFun := by fun_prop
        map_zero_left := fun w => by simp
        map_one_left := fun w => by
          change Φ.symm _ = Φ.symm _
          refine congrArg Φ.symm (Prod.ext (Subtype.ext ?_) rfl)
          simp [BordismB.collarProfile, Manifold.halfLineCoord, Manifold.halfLineMk] }
    rwa [← hs.eq_zero_of_homotopy r hr F]
  have : IsEmpty (Fin 1 × (Fin 0 ⊕ Fin (Int.natAbs 0))) :=
    ⟨fun x => x.2.elim Fin.elim0 fun i => Fin.elim0 (by simpa using i)⟩
  exact ⟨⟨n, hn, hc⟩, hm, W.carrier, inferInstance, inferInstance, inferInstance,
    W.orientation, 2, z, aW, 0, 0, 0, 1,
    ⟨hm.pos, two_pos, inferInstance, inferInstance, haW, N.carrier, inferInstance, inferInstance,
      inferInstance, N.orientation, f, μ, d, g, zN, 0, hN, hd, hinj, hran, hsm, hz, hzN,
      zero_mem _, by rw [hsum, map_zero, add_zero], hrestr⟩,
    ⟨inferInstance, inferInstance, hz, hbasis⟩, hsig, one_pos,
    by rw [Matrix.det_isEmpty]; exact one_ne_zero,
    0, fun i => i.elim0, by simp, linearIndependent_empty_type, fun i => i.elim0⟩

end Cylinder

end FurtherTheory.CassonGordonTau
