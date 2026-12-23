/-
Paths on the symmetric product of a connected sum that are built from an interpolation.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.TupleCharts
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.JoinedPath
import Canon.Lemmas.FloerAnalysis.IND.Sections

/-!
# Joined paths

A path on the symmetric product of a connected sum that is built from an interpolation is a product
where one point is in the second summand and the others are in the first, all off the discs of
radius `√ε`, also at the tuples with a repeated point.  It is the complex structure off the core of
this region, where the interpolation is not, so it is nearly symmetric.  Maps between sums with
different parameters that are the identity of the summands carry the paths to each other.

## Main definitions

* `FurtherProofs.FloerNaturality.joinedCore`: the core of the product region.

## Main results

* `FurtherProofs.FloerNaturality.joinedPath_apply`: the path on the product region.
* `FurtherProofs.FloerNaturality.joinedPath_apply_of_notMem`: the path off the core.
* `FurtherProofs.FloerNaturality.isNearlySymmetricPathFor_of_isJoinedPath`: they are nearly
  symmetric.
* `FurtherProofs.FloerNaturality.mfderiv_map_joinedPath`: maps between two sums.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis SymmetricProductSpace FloerTheory.StageEdges
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

section Dense

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 1 X] [TopologicalSpace Y] [T2Space Y]

/-- Continuous maps of the tangent vectors over an open set are equal if they are equal over the
points of a dense set. -/
theorem eqOn_tangentBundle_of_dense {A O : Set X} (hA : Dense A) (hO : IsOpen O)
    {F G : TangentBundle 𝓘(ℝ, E) X → Y} (hF : ContinuousOn F {v | v.1 ∈ O})
    (hG : ContinuousOn G {v | v.1 ∈ O}) (h : ∀ x ∈ O ∩ A, ∀ v : E, F ⟨x, v⟩ = G ⟨x, v⟩) :
    EqOn F G {v | v.1 ∈ O} := by
  have hπ : Continuous fun v : TangentBundle 𝓘(ℝ, E) X => v.1 :=
    FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) : X → Type _)
  have hπo : IsOpenMap fun v : TangentBundle 𝓘(ℝ, E) X => v.1 :=
    FiberBundle.isOpenMap_proj E (TangentSpace 𝓘(ℝ, E) : X → Type _)
  exact EqOn.of_subset_closure (fun v hv => h v.1 hv v.2) hF hG inter_subset_left
    ((hA.preimage hπo).open_subset_closure_inter (hO.preimage hπ))

end Dense

variable {S T S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {ε : ℝ}
  {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph T S'}
  (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hw : closedBall (0 : ℂ) 1 ⊆ w.target)
  (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h : IsPlumbing z w ε e₁ e₂)
  {interp : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}

/-- The path on the product region, at a tuple without a repeated point. -/
theorem joinedPath_apply_of_injective (hJ : IsJoinedPath z w ε interp e₁ e₂ J) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin d → S} (hp : Function.Injective p)
    (hp' : ∀ k, p k ∉ z.symm '' closedBall 0 (Real.sqrt ε)) {y : T}
    (hy : y ∉ w.symm '' closedBall 0 (Real.sqrt ε)) (ξ : Fin d → ℂ) (τ : ℂ) :
    J s (Stab.splitChart (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (SymmetricProductSpace.mk p, e₂ y))
      (Stab.splitDeriv (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (SymmetricProductSpace.mk p, e₂ y) (ξ, τ)) =
      Stab.splitDeriv (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (SymmetricProductSpace.mk p, e₂ y)
        (interp (neckRadius w y) s (SymmetricProductSpace.mk p) ξ, Complex.I * τ) := by
  set f := outerPart e₁ hz hε
  have hf := contMDiffOn_outerPart hz hε h
  set Φ := Stab.splitChart (d := d) f (isOpen_torusSide hw hε h)
    (disjoint_outerPart_torusSide hz hε h)
  set σ : Fin (d + 1) ≃ Option (Fin d) := finSuccEquiv d
  -- the map of the product is the splitting after the quotient map and the map of the summand
  have hmap : (fun a : (Fin d → S) × T =>
      (SymmetricProductSpace.mk (joinTuple e₁ e₂ σ a) : SymmetricProductSpace S' (d + 1))) =
      Φ ∘ Prod.map (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) e₂ := by
    funext a
    show _ = appendPoint (SymmetricProductSpace.map f (SymmetricProductSpace.mk a.1), e₂ a.2)
    rw [map_mk, appendPoint_mk]
    refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  have hys : y ∈ e₂.source := (mem_source_of_notMem hε h).2 hy
  have hsrc : ((SymmetricProductSpace.mk p, e₂ y) : SymmetricProductSpace S d × S') ∈
      Φ.source := (Stab.mem_splitChart_source f _ _).2 ⟨fun x hx => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    rw [outerPart_source hz hε h]
    exact hp' k, mem_image_of_mem _ hy⟩
  have he₂ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₂ y :=
    h.2.2.2.1.mdifferentiableAt (e₂.open_source.mem_nhds hys)
  have hΦ : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ
      (SymmetricProductSpace.mk p, e₂ y) (Stab.splitDeriv f (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (SymmetricProductSpace.mk p, e₂ y)) :=
    (((Stab.contMDiffOn_splitChart f _ _ hf.1 hf.2).mdifferentiableOn
      (by simp)).mdifferentiableAt (Φ.open_source.mem_nhds hsrc)).hasMFDerivAt
  have he₂r : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y :=
    ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e₂.open_source
      h.2.2.2.1).contMDiffAt (e₂.open_source.mem_nhds hys)).mdifferentiableAt (by simp)
  have hin : HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      (Prod.map (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) e₂) (p, y)
      ((mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p).prodMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y)) :=
    HasMFDerivAt.prodMap (p := (p, y))
      ((SymmetricProductSpace.contMDiff_mk_real p).mdifferentiableAt (by simp)).hasMFDerivAt
      he₂r.hasMFDerivAt
  have hd : HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin (d + 1) → ℂ)
      (fun a => SymmetricProductSpace.mk (joinTuple e₁ e₂ σ a)) (p, y) _ :=
    hmap.symm ▸ HasMFDerivAt.comp (p, y) hΦ hin
  obtain ⟨v, rfl⟩ := (bijective_mkDeriv hp).2 ξ
  obtain ⟨v₂, hv₂⟩ := (bijective_mkDeriv hp).2
    (interp (neckRadius w y) s (SymmetricProductSpace.mk p) (mkDeriv p v))
  obtain ⟨u, rfl⟩ := (Stab.bijective_mfderiv e₂ (contMDiffOn_omega_and_symm h.2.2.2.1).1
    (contMDiffOn_omega_and_symm h.2.2.2.1).2 hys).2 τ
  have key := (hJ.2 s hs).1 p y σ hp' hy v v₂ u hv₂
  rw [hd.mfderiv, congrFun hmap (p, y)] at key
  refine key.symm.trans ?_
  exact congrArg (Stab.splitDeriv f _ _ (SymmetricProductSpace.mk p, e₂ y))
    (Prod.ext hv₂ (ModuliTransport.mfderiv_real_smul_I he₂ u))

/-- An almost complex structure is a continuous map of the tangent vectors. -/
theorem continuous_of_isAlmostComplexPath {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {K : EndomorphismPath 𝓘(ℝ, E) X} (hK : IsAlmostComplexPath 𝓘(ℝ, E) K) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Continuous fun v : TangentBundle 𝓘(ℝ, E) X =>
      (⟨v.1, K s v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  hK.2.continuousOn.comp_continuous (f := fun v : TangentBundle 𝓘(ℝ, E) X => (s, v))
    (continuous_const.prodMk continuous_id) fun _ => ⟨hs, mem_univ _⟩

/-- **The path on the product region.** -/
theorem joinedPath_apply (hJ : IsJoinedPath z w ε interp e₁ e₂ J)
    (hi : ∀ r, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (interp r)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace S d}
    (hx : ∀ a ∈ points x, a ∉ z.symm '' closedBall 0 (Real.sqrt ε)) {y : T}
    (hy : y ∉ w.symm '' closedBall 0 (Real.sqrt ε)) (ξ : Fin d → ℂ) (τ : ℂ) :
    J s (Stab.splitChart (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (x, e₂ y))
      (Stab.splitDeriv (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (x, e₂ y) (ξ, τ)) =
      Stab.splitDeriv (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (x, e₂ y)
        (interp (neckRadius w y) s x ξ, Complex.I * τ) := by
  set f := outerPart e₁ hz hε with hfd
  have hf := contMDiffOn_outerPart hz hε h
  set Φ := Stab.splitChart (d := d) f (isOpen_torusSide hw hε h)
    (disjoint_outerPart_torusSide hz hε h) with hΦ
  set O : Set (SymmetricProductSpace S d) := {x | ∀ a ∈ points x, a ∈ f.source} with hO
  have hsrc : ∀ x ∈ O, (x, e₂ y) ∈ Φ.source := fun x hx =>
    (Stab.mem_splitChart_source f _ _).2 ⟨hx, mem_image_of_mem _ hy⟩
  let IP := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)
  have hT : T2Space (TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))) :=
    FurtherTheory.VectorBundleCharts.t2Space_totalSpace (Fin (d + 1) → ℂ)
      (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) : SymmetricProductSpace S' (d + 1) → Type _)
  -- the derivative of the splitting in the direction of a vector of the second summand
  have hD : ∀ u : ℂ, ContinuousOn
      (fun v : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨Φ (v.1, e₂ y), Stab.splitDeriv f (isOpen_torusSide hw hε h)
          (disjoint_outerPart_torusSide hz hε h) (v.1, e₂ y) (v.2, u)⟩ :
          TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))))
      {v | v.1 ∈ O} := fun u => by
    have h1 := ((Stab.contMDiffOn_splitChart f (isOpen_torusSide hw hε h)
      (disjoint_outerPart_torusSide hz hε h) hf.1 hf.2).contMDiffOn_tangentMapWithin (m := ∞)
        le_rfl Φ.open_source.uniqueMDiffOn).continuousOn
    have h2 : Continuous fun v : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (equivTangentBundleProd 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) 𝓘(ℝ, ℂ) S').symm
          (v, (⟨e₂ y, u⟩ : TangentBundle 𝓘(ℝ, ℂ) S')) :=
      (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, Fin d → ℂ))
        (M := SymmetricProductSpace S d) (I' := 𝓘(ℝ, ℂ)) (M' := S') (n := 0)).continuous.comp
          (continuous_id.prodMk continuous_const)
    refine (h1.comp h2.continuousOn fun v hv => hsrc v.1 hv).congr fun v hv => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact (DFunLike.congr_fun (mfderivWithin_of_isOpen Φ.open_source (hsrc v.1 hv)) _).symm
  have hA : Dense (SymmetricProductSpace.mk '' {p : Fin d → S | Function.Injective p}) :=
    mk_surjective.denseRange.dense_image SymmetricProductSpace.mk.continuous IND.dense_injective
  have hOo : IsOpen O := isOpen_setOf_forall_mem f.open_source
  have key := eqOn_tangentBundle_of_dense hA hOo
    ((continuous_of_isAlmostComplexPath hJ.1 hs).comp_continuousOn (hD τ))
    ((hD (Complex.I * τ)).comp (continuous_of_isAlmostComplexPath (hi (neckRadius w y))
      hs).continuousOn fun v hv => hv) ?_
  · have hxO : x ∈ O := fun a ha => by
      rw [hfd, outerPart_source hz hε h]
      exact hx a ha
    exact Bundle.TotalSpace.mk_inj.1 (key (x := ⟨x, ξ⟩) hxO)
  · rintro _ ⟨hx', p, hp, rfl⟩ v
    refine Bundle.TotalSpace.mk_inj.2 (joinedPath_apply_of_injective hz hw hε h hJ hs hp
      (fun k => ?_) hy v τ)
    have := hx' (p k) (mem_points_mk.2 ⟨k, rfl⟩)
    rwa [hfd, outerPart_source hz hε h] at this

/-- The core of the product region: one point in the second summand off the open half disc, and the
others a tuple of the first summand off `V`. -/
def joinedCore {S T S' : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace S']
    (w : OpenPartialHomeomorph T ℂ) (e₁ : S → S') (e₂ : T → S') {d : ℕ}
    (V : Set (SymmetricProductSpace S d)) : Set (SymmetricProductSpace S' (d + 1)) :=
  (fun a : SymmetricProductSpace S d × T =>
    appendPoint (SymmetricProductSpace.map e₁ a.1, e₂ a.2)) '' (Vᶜ ×ˢ (w.symm '' ball 0 (1 / 2))ᶜ)

variable {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : IsJoinedPath z w ε interp e₁ e₂ J)
  (hi : ∀ r, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (interp r))
  (hi' : ∀ r ≤ 1 / 2, ∀ s ∈ Icc (0 : ℝ) 1,
    interp r s = complexStructure (SymmetricProductSpace S d))

include hz hw hε h hJ hi hi' in
/-- **Off the core of the product region** the path is the complex structure. -/
theorem joinedPath_apply_of_notMem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : SymmetricProductSpace S' (d + 1)} (hq : q ∉ joinedCore w e₁ e₂ V) (v : Fin (d + 1) → ℂ) :
    J s q v = Complex.I • v := by
  set f := outerPart e₁ hz hε with hfd
  have hf := contMDiffOn_outerPart hz hε h
  set Φ := Stab.splitChart (d := d) f (isOpen_torusSide hw hε h)
    (disjoint_outerPart_torusSide hz hε h) with hΦ
  by_cases ht : q ∈ Φ.target
  · obtain ⟨⟨x, e⟩, hp, rfl⟩ : ∃ p ∈ Φ.source, Φ p = q :=
      ⟨Φ.symm q, Φ.map_target ht, Φ.right_inv ht⟩
    obtain ⟨hx, y, hy, rfl⟩ := (Stab.mem_splitChart_source f _ _).1 hp
    have hx' : ∀ a ∈ points x, a ∉ z.symm '' closedBall 0 (Real.sqrt ε) := fun a ha => by
      have := hx a ha
      rwa [hfd, outerPart_source hz hε h] at this
    have hI : ∀ ξ : Fin d → ℂ, interp (neckRadius w y) s x ξ = Complex.I • ξ := by
      by_cases hV : x ∈ V
      · exact (hi _).2.1 s hs x hV
      · have he : y ∈ w.symm '' ball 0 (1 / 2) :=
          by_contra fun hn => hq (mem_image_of_mem _ (mk_mem_prod hV hn))
        rw [hi' _ ?_ s hs]
        · exact fun ξ => rfl
        · rw [neckRadius, if_pos (image_mono (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (by norm_num))) he)]
          exact norm_le_of_mem_image hw (by norm_num) (image_mono ball_subset_closedBall he)
    obtain ⟨⟨ξ, τ⟩, rfl⟩ : ∃ u, Stab.splitDeriv f (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (x, e₂ y) u = v :=
      ⟨_, (Stab.splitDeriv_inverse f _ _ hf.1 hf.2 hp).2 v⟩
    refine (joinedPath_apply hz hw hε h hJ (fun r => (hi r).1) hs hx' hy ξ τ).trans ?_
    rw [hI]
    exact Stab.mfderiv_splitChart_smul_I f _ _ hf.1 hf.2 hp ξ τ
  · refine (hJ.2 s hs).2 q (fun ⟨r, y, σ, hr, hy, hq'⟩ => ht ?_) v
    have hp : ((SymmetricProductSpace.mk r, e₂ y) : SymmetricProductSpace S d × S') ∈ Φ.source := by
      refine (Stab.mem_splitChart_source f _ _).2 ⟨fun x hx => ?_, mem_image_of_mem _ hy⟩
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
      rw [hfd, outerPart_source hz hε h]
      exact hr k
    have h1 : Φ (SymmetricProductSpace.mk r, e₂ y) = q := by
      rw [← hq', hΦ, Stab.splitChart_apply, map_mk, appendPoint_mk]
      refine (mk_eq_mk_iff _ _).2 ⟨σ.trans (finSuccEquiv d).symm, funext fun i => ?_⟩
      simp only [Function.comp_apply, Equiv.trans_apply, joinTuple]
      cases σ i <;> rfl
    exact h1 ▸ Φ.map_source hp

variable {V' : Set (SymmetricProductSpace S' (d + 1))}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (hVK : ∀ x : SymmetricProductSpace S d,
    (∃ a ∈ points x, a ∈ z.symm '' closedBall 0 1) → x ∈ V)

include hz hw hε h hJ hi hi' hVK in
/-- **The path is nearly symmetric** for every neighbourhood of the diagonal off the core and every
metric with the area form of the first summand off the disc. -/
theorem isNearlySymmetricPathFor_of_isJoinedPath
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin (d + 1) → S' | ¬ Function.Injective p} ⊆ V')
    (hV' : Disjoint V' (joinedCore w e₁ e₂ V))
    (hg : ∀ x ∉ z.symm '' closedBall 0 1, ∀ v u : ℂ,
      g'.inner (e₁ x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ x u) = g.inner x (Complex.I * v) u) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J := by
  refine ⟨hJ.1, fun s hs q hq v =>
    joinedPath_apply_of_notMem hz hw hε h hJ hi hi' hs (disjoint_left.1 hV' hq) v,
    fun s hs p hp v u hv hu => ?_⟩
  set f := outerPart e₁ hz hε with hfd
  have hf := contMDiffOn_outerPart hz hε h
  set Φ := Stab.splitChart (d := d) f (isOpen_torusSide hw hε h)
    (disjoint_outerPart_torusSide hz hε h) with hΦ
  by_cases hcore : SymmetricProductSpace.mk p ∈ joinedCore w e₁ e₂ V
  swap
  · exact (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag g').2.2 s hs p hp v u hv
      (hu.trans (joinedPath_apply_of_notMem hz hw hε h hJ hi hi' hs hcore _))
  obtain ⟨⟨x, y⟩, ⟨hxV, hyw⟩, hxe⟩ := hcore
  have hy : y ∉ w.symm '' closedBall 0 (Real.sqrt ε) :=
    fun hn => hyw (image_mono (closedBall_subset_ball (sqrt_lt_half hε)) hn)
  obtain ⟨r, rfl⟩ := mk_surjective x
  have hrinj : Function.Injective r := by
    by_contra h
    exact hxV (hV ⟨r, h, rfl⟩)
  have hrz : ∀ k, r k ∉ z.symm '' closedBall 0 1 := fun k hk =>
    hxV (hVK _ ⟨r k, mem_points_mk.2 ⟨k, rfl⟩, hk⟩)
  have hrf : ∀ k, r k ∈ f.source := fun k => by
    rw [hfd, outerPart_source hz hε h]
    exact fun hn => hrz k (image_mono
      (closedBall_subset_closedBall (by linarith [sqrt_lt_half hε])) hn)
  have hsrc : (SymmetricProductSpace.mk r, e₂ y) ∈ Φ.source :=
    (Stab.mem_splitChart_source f _ _).2 ⟨fun a ha => by
      obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
      exact hrf k, mem_image_of_mem _ hy⟩
  have hxe' : Φ (SymmetricProductSpace.mk r, e₂ y) = SymmetricProductSpace.mk p := hxe
  set p' : Fin (d + 1) → S' := Fin.cons (e₂ y) (fun k => f (r k)) with hp'
  have hpp : SymmetricProductSpace.mk p' = (SymmetricProductSpace.mk p :
      SymmetricProductSpace S' (d + 1)) := by
    rw [← hxe', hΦ, Stab.splitChart_apply, map_mk, appendPoint_mk]
    rfl
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p' p).1 hpp
  let df : Fin d → (ℂ →L[ℝ] ℂ) := fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (r k)
  have hbij : ∀ k, Function.Bijective (df k) := fun k =>
    Stab.bijective_mfderiv f hf.1 hf.2 (hrf k)
  have hdec : ∀ z : Fin (d + 1) → ℂ, ∃ (a : Fin d → ℂ) (τ : ℂ),
      z = (Fin.cons τ (fun k => df k (a k)) : Fin (d + 1) → ℂ) ∘ σ := by
    intro z
    choose a ha using fun k : Fin d => (hbij k).2 (z (σ.symm k.succ))
    refine ⟨a, z (σ.symm 0), funext fun i => ?_⟩
    obtain ⟨i, rfl⟩ := σ.symm.surjective i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp [ha]
  obtain ⟨a, τ, rfl⟩ := hdec v
  obtain ⟨b, τ', rfl⟩ := hdec u
  have hw' : mkDeriv p' (Fin.cons τ' (fun k => df k (b k))) =
      J s (Φ (SymmetricProductSpace.mk r, e₂ y))
        (mkDeriv p' (Fin.cons τ (fun k => df k (a k)))) := by
    rw [← mkDeriv_comp_perm σ p', ← mkDeriv_comp_perm σ p', hxe']
    exact hu
  rw [show mkDeriv p' (Fin.cons τ (fun k => df k (a k))) = _ from
      Stab.mkDeriv_cons f _ _ hf.1 hf.2 hsrc a τ,
    show mkDeriv p' (Fin.cons τ' (fun k => df k (b k))) = _ from
      Stab.mkDeriv_cons f _ _ hf.1 hf.2 hsrc b τ'] at hw'
  have hval := joinedPath_apply hz hw hε h hJ (fun r => (hi r).1) hs
    (x := SymmetricProductSpace.mk r) (fun a ha => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    have := hrf k
    rwa [hfd, outerPart_source hz hε h] at this) hy (mkDeriv r a) τ
  have hpair : ((mkDeriv r b, τ') : (Fin d → ℂ) × ℂ) =
      (interp (neckRadius w y) s (SymmetricProductSpace.mk r) (mkDeriv r a), Complex.I * τ) := by
    have h1 := (Stab.splitDeriv_inverse f (isOpen_torusSide hw hε h)
      (disjoint_outerPart_torusSide hz hε h) hf.1 hf.2 hsrc).1
    exact (h1 _).symm.trans ((congrArg _ (hw'.trans hval)).trans (h1 _))
  obtain ⟨hb, hτ⟩ := Prod.mk.inj hpair
  have hsum : (∑ k, g'.inner ((p' ∘ σ) k)
      (Complex.I * ((Fin.cons τ (fun k => df k (a k)) : Fin (d + 1) → ℂ) ∘ σ) k : ℂ)
      (((Fin.cons τ' (fun k => df k (b k)) : Fin (d + 1) → ℂ) ∘ σ) k) : ℝ) =
      g'.inner (e₂ y) (Complex.I * τ : ℂ) (Complex.I * τ : ℂ) + factorArea g r a b := by
    rw [← hτ]
    refine (factorArea_comp_perm g' σ p' (Fin.cons τ (fun k => df k (a k)))
      (Fin.cons τ' (fun k => df k (b k)))).trans ?_
    rw [factorArea, Fin.sum_univ_succ, factorArea]
    refine congrArg₂ (· + ·) (by simp only [hτ, Fin.cons_zero]; rfl)
      (Finset.sum_congr rfl fun k _ => ?_)
    simp only [Fin.cons_succ]
    exact hg (r k) (hrz k) (a k) (b k)
  rw [hsum]
  have hnn : ∀ c : ℂ, 0 ≤ g'.inner (e₂ y) c c := fun c => by
    by_cases hc : c = 0
    · subst hc
      exact le_of_eq (map_zero (g'.inner (e₂ y) (0 : ℂ))).symm
    · exact (g'.pos (e₂ y) c hc).le
  by_cases ha : a = 0
  · subst ha
    have hτne : τ ≠ 0 := by
      rintro rfl
      refine hv (funext fun i => ?_)
      obtain ⟨i, rfl⟩ := σ.symm.surjective i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · simp
    have h1 : factorArea g r (0 : Fin d → ℂ) b = 0 := Finset.sum_eq_zero fun k _ =>
      (congrArg (fun c : ℂ => g.inner (r k) c (b k)) (mul_zero Complex.I)).trans
        (DFunLike.congr_fun (map_zero (g.inner (r k))) (b k))
    have h2 : Complex.I * τ ≠ 0 := mul_ne_zero Complex.I_ne_zero hτne
    exact (g'.pos (e₂ y) _ h2).trans_eq (by rw [h1, add_zero])
  · exact add_pos_of_nonneg_of_pos (hnn _) ((hi _).2.2 s hs r hxV a b ha hb)

omit [RiemannSurface S] [Nonempty S] [RiemannSurface T] [Nonempty S'] in
include hw hε h hVK in
/-- The core is closed. -/
theorem isClosed_joinedCore [CompactSpace S] [CompactSpace T] (hV : IsOpen V) :
    IsClosed (joinedCore w e₁ e₂ V) := by
  have hK : IsCompact (w.symm '' ball 0 (1 / 2))ᶜ :=
    (w.isOpen_image_symm_of_subset_target isOpen_ball ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))).trans hw)).isClosed_compl.isCompact
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  refine ((hV.isClosed_compl.isCompact.prod hK).image_of_continuousOn
    (continuous_appendPoint.comp_continuousOn (ContinuousOn.prodMk ?_ ?_))).isClosed
  · refine (Stab.mapPoints d e₁).continuousOn.comp continuous_fst.continuousOn fun a ha b hb => ?_
    exact (mem_source_of_notMem hε h).1 fun hn => ha.1 (hVK _ ⟨b, hb, image_mono
      (closedBall_subset_closedBall (by linarith [sqrt_lt_half hε])) hn⟩)
  · refine e₂.continuousOn.comp continuous_snd.continuousOn fun a ha => ?_
    exact (mem_source_of_notMem hε h).2 fun hn =>
      ha.2 (image_mono (closedBall_subset_ball (sqrt_lt_half hε)) hn)

variable {S'' : Type} [TopologicalSpace S''] [ChartedSpace ℂ S''] [RiemannSurface S'']
  [Nonempty S''] {ε' : ℝ} {e₁' : OpenPartialHomeomorph S S''} {e₂' : OpenPartialHomeomorph T S''}
  (hε' : ε' ∈ Ioo (0 : ℝ) (1 / 4)) (h' : IsPlumbing z w ε' e₁' e₂')
  {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S'' (d + 1))}

include hz hw hε h hε' h' in
/-- **Maps between two sums carry the paths to each other** at the tuples in the product regions
near which they are the identity of the summands. -/
theorem mfderiv_map_joinedPath (hJ : IsJoinedPath z w ε interp e₁ e₂ J)
    (hJ' : IsJoinedPath z w ε' interp e₁' e₂' J')
    (hi : ∀ r, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (interp r)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (G : S' ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'') {x : SymmetricProductSpace S d} {y : T}
    (hx : ∀ a ∈ points x, a ∉ z.symm '' closedBall 0 (Real.sqrt ε) ∧
      a ∉ z.symm '' closedBall 0 (Real.sqrt ε'))
    (hy : y ∉ w.symm '' closedBall 0 (Real.sqrt ε) ∧ y ∉ w.symm '' closedBall 0 (Real.sqrt ε'))
    (hGx : ∀ a ∈ points x, ∀ᶠ a' in 𝓝 a, G (e₁ a') = e₁' a')
    (hGy : ∀ᶠ y' in 𝓝 y, G (e₂ y') = e₂' y')
    (hq : appendPoint (SymmetricProductSpace.map e₁ x, e₂ y) ∉
      repeatedTuples S' (d + 1)) (v : Fin (d + 1) → ℂ) :
    (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (SymmetricProductSpace.map G) (appendPoint (SymmetricProductSpace.map e₁ x, e₂ y))
        (J s (appendPoint (SymmetricProductSpace.map e₁ x, e₂ y)) v)) =
      J' s (appendPoint (SymmetricProductSpace.map e₁' x, e₂' y))
        (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace.map G)
          (appendPoint (SymmetricProductSpace.map e₁ x, e₂ y)) v) := by
  set f := outerPart e₁ hz hε with hfd
  set f' := outerPart e₁' hz hε' with hfd'
  have hf := contMDiffOn_outerPart hz hε h
  have hf' := contMDiffOn_outerPart hz hε' h'
  set Φ := Stab.splitChart (d := d) f (isOpen_torusSide hw hε h)
    (disjoint_outerPart_torusSide hz hε h) with hΦ
  set Φ' := Stab.splitChart (d := d) f' (isOpen_torusSide hw hε' h')
    (disjoint_outerPart_torusSide hz hε' h') with hΦ'
  have hp : (x, e₂ y) ∈ Φ.source := (Stab.mem_splitChart_source f _ _).2
    ⟨fun a ha => by rw [hfd, outerPart_source hz hε h]; exact (hx a ha).1,
      mem_image_of_mem _ hy.1⟩
  have hp' : (x, e₂' y) ∈ Φ'.source := (Stab.mem_splitChart_source f' _ _).2
    ⟨fun a ha => by rw [hfd', outerPart_source hz hε' h']; exact (hx a ha).2,
      mem_image_of_mem _ hy.2⟩
  have hev : SymmetricProductSpace.map G ∘ Φ =ᶠ[𝓝 (x, e₂ y)] Φ' ∘ Prod.map id G := by
    have hU : {x' : SymmetricProductSpace S d | ∀ a ∈ points x',
        a ∈ interior {a | G (e₁ a) = e₁' a}} ∈ 𝓝 x :=
      (isOpen_setOf_forall_mem isOpen_interior).mem_nhds fun a ha =>
        mem_interior_iff_mem_nhds.2 (hGx a ha)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU] with ⟨x', c⟩ hx'
    obtain ⟨r, rfl⟩ := mk_surjective x'
    show SymmetricProductSpace.map G (appendPoint
        (SymmetricProductSpace.map f (SymmetricProductSpace.mk r), c)) =
      appendPoint (SymmetricProductSpace.map f' (SymmetricProductSpace.mk r), G c)
    rw [map_mk, map_mk, appendPoint_mk, appendPoint_mk, map_mk]
    refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
    refine Fin.cases rfl (fun k => ?_) i
    exact interior_subset (s := {a | G (e₁ a) = e₁' a}) (hx' (r k) (mem_points_mk.2 ⟨k, rfl⟩))
  have hΦd : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ (x, e₂ y)
      (Stab.splitDeriv f (isOpen_torusSide hw hε h) (disjoint_outerPart_torusSide hz hε h)
        (x, e₂ y)) :=
    (((Stab.contMDiffOn_splitChart f _ _ hf.1 hf.2).mdifferentiableOn
      (by simp)).mdifferentiableAt (Φ.open_source.mem_nhds hp)).hasMFDerivAt
  have hΦd' : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ'
      (Prod.map id G (x, e₂ y)) (Stab.splitDeriv f' (isOpen_torusSide hw hε' h')
        (disjoint_outerPart_torusSide hz hε' h') (x, e₂' y)) := by
    have h1 : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ' (x, e₂' y)
        (Stab.splitDeriv f' (isOpen_torusSide hw hε' h') (disjoint_outerPart_torusSide hz hε' h')
          (x, e₂' y)) := (((Stab.contMDiffOn_splitChart f' _ _ hf'.1 hf'.2).mdifferentiableOn
      (by simp)).mdifferentiableAt (Φ'.open_source.mem_nhds hp')).hasMFDerivAt
    rwa [show Prod.map id G (x, e₂ y) = (x, e₂' y) from Prod.ext rfl hGy.self_of_nhds]
  have hGd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (e₂ y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (e₂ y)) :=
    (G.mdifferentiable (by simp) _).hasMFDerivAt
  have hGm := ((FurtherTheory.FloerNaturality.isLocalDiffeomorphAt_map G hq).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hD : ∀ (ξ : Fin d → ℂ) (τ : ℂ),
      (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (SymmetricProductSpace.map G) (appendPoint (SymmetricProductSpace.map e₁ x, e₂ y))
        (Stab.splitDeriv f (isOpen_torusSide hw hε h) (disjoint_outerPart_torusSide hz hε h)
          (x, e₂ y) (ξ, τ))) =
      Stab.splitDeriv f' (isOpen_torusSide hw hε' h') (disjoint_outerPart_torusSide hz hε' h')
        (x, e₂' y) (ξ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (e₂ y) τ) := fun ξ τ => by
    have h1 := HasMFDerivAt.comp (x, e₂ y) hGm hΦd
    have h2 := HasMFDerivAt.comp (x, e₂ y) hΦd' ((HasMFDerivAt.prodMap (p := (x, e₂ y))
      (hasMFDerivAt_id x) hGd).congr_mfderiv (f₁' := (ContinuousLinearMap.id ℝ (Fin d → ℂ)).prodMap
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (e₂ y))) (by rw [mfderiv_id]; rfl))
    exact DFunLike.congr_fun (hasMFDerivAt_unique (h1.congr_of_eventuallyEq hev.symm) h2)
      ((ξ, τ) : (Fin d → ℂ) × ℂ)
  -- the map of the second summand is holomorphic
  have hy₂ : y ∈ e₂.source ∧ y ∈ e₂'.source :=
    ⟨(mem_source_of_notMem hε h).2 hy.1, (mem_source_of_notMem hε' h').2 hy.2⟩
  have he₂ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₂ y :=
    h.2.2.2.1.mdifferentiableAt (e₂.open_source.mem_nhds hy₂.1)
  have he₂' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₂' y :=
    h'.2.2.2.1.mdifferentiableAt (e₂'.open_source.mem_nhds hy₂.2)
  have he₂r : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y :=
    ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e₂.open_source
      h.2.2.2.1).contMDiffAt (e₂.open_source.mem_nhds hy₂.1)).mdifferentiableAt (by simp)
  have hGe : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (e₂ y)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y u)) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂' y u := fun u => by
    have h1 := mfderiv_comp y hGd.mdifferentiableAt he₂r
    rw [(show G ∘ e₂ =ᶠ[𝓝 y] e₂' from hGy).mfderiv_eq] at h1
    exact (DFunLike.congr_fun h1 u).symm
  obtain ⟨⟨ξ, τ⟩, rfl⟩ : ∃ u, Stab.splitDeriv f (isOpen_torusSide hw hε h)
      (disjoint_outerPart_torusSide hz hε h) (x, e₂ y) u = v :=
    ⟨_, (Stab.splitDeriv_inverse f _ _ hf.1 hf.2 hp).2 v⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y : ℂ →L[ℝ] ℂ) u = τ :=
    (Stab.bijective_mfderiv e₂ (contMDiffOn_omega_and_symm h.2.2.2.1).1
      (contMDiffOn_omega_and_symm h.2.2.2.1).2 hy₂.1).2 τ
  have h1 := joinedPath_apply hz hw hε h hJ hi hs (fun a ha => (hx a ha).1) hy.1 ξ
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y u)
  have h2 := joinedPath_apply hz hw hε' h' hJ' hi hs (fun a ha => (hx a ha).2) hy.2 ξ
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂' y u)
  have hc : ∀ (L : (Fin d → ℂ) × ℂ →L[ℝ] (Fin (d + 1) → ℂ)) (η : Fin d → ℂ) {c c' : ℂ},
      c = c' → L (η, c) = L (η, c') := by
    rintro L η c _ rfl
    rfl
  have h3 := (hD ξ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y u)).trans (hc _ ξ (hGe u))
  refine (congrArg (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
    (SymmetricProductSpace.map G) (appendPoint (SymmetricProductSpace.map e₁ x, e₂ y))) h1).trans ?_
  refine Eq.trans ?_ (h2.symm.trans (congrArg (J' s _) h3.symm))
  refine (hD _ _).trans (hc _ _ ?_)
  have h4 := (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (e₂ y))
    (ModuliTransport.mfderiv_real_smul_I he₂ u)).symm.trans (hGe (Complex.I * u))
  exact h4.trans (ModuliTransport.mfderiv_real_smul_I he₂' u)

end FurtherProofs.FloerNaturality
