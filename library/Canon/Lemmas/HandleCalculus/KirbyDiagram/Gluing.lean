/-
Homeomorphisms of glued spaces, and the signature under homeomorphisms.
-/
import Canon.Lemmas.Manifold.LinkingFormHomeomorph
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Kirby.Trace

/-!
# Homeomorphisms of glued spaces, and the signature under homeomorphisms

* `HandleCalculus.exists_homeomorph_of_union`: homeomorphisms of two pieces that respect the
  identifications glue to a homeomorphism of compact Hausdorff spaces.
* `HandleCalculus.exists_traceHomeomorph`: a homeomorphism of the ball that carries attaching maps
  to attaching maps, the handle coordinates moved, extends to the traces.
* `HandleCalculus.isSignature_map_homeomorph`: a homeomorphism that preserves orientation at one
  point keeps the signature of a closed manifold.
-/

open Set Metric Module AlgebraicTopology Topology
open scoped Manifold

noncomputable section

namespace HandleCalculus

/-- Homeomorphisms of two pieces that respect the identifications glue to a homeomorphism. -/
theorem exists_homeomorph_of_union {A A' B B' X Y : Type*} [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : A → X} {g : B → X}
    {f' : A' → Y} {g' : B' → Y} (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g)
    (hf' : IsClosedEmbedding f') (hg' : IsClosedEmbedding g') (hu : range f ∪ range g = univ)
    (hu' : range f' ∪ range g' = univ) (F : A ≃ₜ A') (G : B ≃ₜ B')
    (h : ∀ a b, f a = g b ↔ f' (F a) = g' (G b)) :
    ∃ e : X ≃ₜ Y, (∀ a, e (f a) = f' (F a)) ∧ ∀ b, e (g b) = g' (G b) := by
  let q : A ⊕ B → X := Sum.elim f g
  let q' : A ⊕ B → Y := Sum.elim (f' ∘ F) (g' ∘ G)
  have hq : Function.Surjective q := fun x => by
    rcases hu.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr b, rfl⟩]
  have hker : ∀ u v, q u = q v ↔ q' u = q' v := by
    rintro (a | a) (b | b)
    · exact ⟨fun e => congrArg (f' ∘ F) (hf.injective e),
        fun e => congrArg f (F.injective (hf'.injective e))⟩
    · exact h a b
    · exact eq_comm.trans ((h b a).trans eq_comm)
    · exact ⟨fun e => congrArg (g' ∘ G) (hg.injective e),
        fun e => congrArg g (G.injective (hg'.injective e))⟩
  let e₀ : X → Y := fun x => q' (Function.surjInv hq x)
  have he : ∀ u, e₀ (q u) = q' u := fun u => (hker _ u).1 (Function.surjInv_eq hq _)
  have hbij : Function.Bijective e₀ := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · rw [← Function.surjInv_eq hq x, ← Function.surjInv_eq hq y]
      exact (hker _ _).2 hxy
    · rcases hu'.ge (mem_univ y) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨q (Sum.inl (F.symm a)), (he _).trans (congrArg f' (F.apply_symm_apply a))⟩
      · exact ⟨q (Sum.inr (G.symm b)), (he _).trans (congrArg g' (G.apply_symm_apply b))⟩
  have hcont : Continuous e₀ := by
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hf.isClosed_range hg.isClosed_range
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hf.isEmbedding.toHomeomorph.comp_continuous_iff').1 ?_
      refine (hf'.continuous.comp F.continuous).congr fun a => (he (Sum.inl a)).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hg.isEmbedding.toHomeomorph.comp_continuous_iff').1 ?_
      refine (hg'.continuous.comp G.continuous).congr fun a => (he (Sum.inr a)).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ hbij) hcont,
    fun a => he (Sum.inl a), fun b => he (Sum.inr b)⟩

/-- A homeomorphism of the ball that carries the attaching maps `t` to the maps `t'`, with a
homeomorphism `d i` of each handle that moves the circle coordinate by `c i` and the disc
coordinate by `r i`, gives one of the traces. -/
theorem exists_traceHomeomorph {m : ℕ}
    {t t' : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (d r : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) (c : Circle ≃ Circle)
    (hd : ∀ a : Circle, d ⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩ =
      ⟨c a, mem_closedBall_zero_iff.2 (c a).norm_coe.le⟩)
    (he : ∀ i a b, e ⟨t i (a, b), sphere_subset_closedBall (t i (a, b)).2⟩ =
      ⟨t' i (c a, r b), sphere_subset_closedBall (t' i (c a, r b)).2⟩) :
    ∃ φ : Kirby.Trace t ≃ₜ Kirby.Trace t',
      (∀ p, φ (Kirby.Trace.ball t p) = Kirby.Trace.ball t' (e p)) ∧
      ∀ i q, φ (Kirby.Trace.handle t i q) = Kirby.Trace.handle t' i (d q.1, r q.2) := by
  let E := e.sumCongr ((Homeomorph.refl (Fin m)).prodCongr (d.prodCongr r))
  have h1 : ∀ x y, Kirby.traceRel t x y → Kirby.traceRel t' (E x) (E y) := by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    exact ⟨i, c a, r b, congrArg Sum.inl (he i a b),
      congrArg (fun z => Sum.inr (i, z, r b)) (hd a)⟩
  have h2 : ∀ x y, Kirby.traceRel t' x y → Kirby.traceRel t (E.symm x) (E.symm y) := by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    refine ⟨i, c.symm a, r.symm b, ?_, ?_⟩
    · refine congrArg Sum.inl (e.injective ((e.apply_symm_apply _).trans ?_))
      exact ((he i (c.symm a) (r.symm b)).trans
        (Subtype.ext (by rw [c.apply_symm_apply, r.apply_symm_apply]))).symm
    · refine congrArg (fun z => Sum.inr (i, z, r.symm b))
        (d.injective ((d.apply_symm_apply _).trans ?_))
      exact ((hd (c.symm a)).trans (Subtype.ext (by rw [c.apply_symm_apply]))).symm
  refine ⟨{ toFun := Quot.map E h1
            invFun := Quot.map E.symm h2
            left_inv := fun x => Quot.inductionOn x fun y =>
              congrArg (Quot.mk _) (E.symm_apply_apply y)
            right_inv := fun x => Quot.inductionOn x fun y =>
              congrArg (Quot.mk _) (E.apply_symm_apply y)
            continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp E.continuous)
            continuous_invFun :=
              continuous_quot_lift _ (continuous_quot_mk.comp E.symm.continuous) },
    fun p => rfl, fun i q => rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [BoundarylessManifold I M'] [T2Space M'] [PreconnectedSpace M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}

/-- A homeomorphism that preserves orientation at one point keeps the signature of a closed
manifold. -/
theorem isSignature_map_homeomorph {k : ℕ} {s : ℤ} (h : Manifold.IsSignature k o s) (ψ : M ≃ₜ M')
    {x₀ : M} (hd : MDifferentiableAt I I ψ x₀) (ho : o.PreservesAt o' ψ x₀) :
    Manifold.IsSignature k o' s := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  have hM : I.boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have hM' : I.boundary M' = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  let f : C(M, M') := ⟨ψ, ψ.continuous⟩
  let g : C(M', M) := ⟨ψ.symm, ψ.symm.continuous⟩
  have hf : Set.MapsTo f (I.boundary M) (I.boundary M') := by rw [hM]; exact mapsTo_empty _ _
  have hg : Set.MapsTo g (I.boundary M') (I.boundary M) := by rw [hM']; exact mapsTo_empty _ _
  have hz' := hz.push_homeomorph ψ hd ho
  have hgf' : Set.MapsTo (g.comp f) (I.boundary M) (I.boundary M) := hg.comp hf
  have hfg' : Set.MapsTo (f.comp g) (I.boundary M') (I.boundary M') := hf.comp hg
  let F := relativeCohomology.map ℝ ℝ (2 * k) f hf
  let G := relativeCohomology.map ℝ ℝ (2 * k) g hg
  have hgf : g.comp f = ContinuousMap.id M := ContinuousMap.ext ψ.symm_apply_apply
  have hfg : f.comp g = ContinuousMap.id M' := ContinuousMap.ext ψ.apply_symm_apply
  have hidM : Set.MapsTo (ContinuousMap.id M) (I.boundary M) (I.boundary M) := fun _ hx => hx
  have hidM' : Set.MapsTo (ContinuousMap.id M') (I.boundary M') (I.boundary M') :=
    fun _ hx => hx
  have hFG : ∀ c, F (G c) = c := fun c => by
    show relativeCohomology.map ℝ ℝ (2 * k) f hf (relativeCohomology.map ℝ ℝ (2 * k) g hg c) = c
    rw [relativeCohomology.map_map ℝ ℝ (2 * k) g f hg hf c hgf',
      relativeCohomology.map_congr ℝ ℝ (2 * k) hgf' hidM hgf, relativeCohomology.map_id,
      LinearMap.id_apply]
  have hGF : ∀ c, G (F c) = c := fun c => by
    show relativeCohomology.map ℝ ℝ (2 * k) g hg (relativeCohomology.map ℝ ℝ (2 * k) f hf c) = c
    rw [relativeCohomology.map_map ℝ ℝ (2 * k) f g hf hg c hfg',
      relativeCohomology.map_congr ℝ ℝ (2 * k) hfg' hidM' hfg, relativeCohomology.map_id,
      LinearMap.id_apply]
  let e : relativeCohomology ℝ M' ℝ (I.boundary M') (2 * k) ≃ₗ[ℝ]
      relativeCohomology ℝ M ℝ (I.boundary M) (2 * k) :=
    LinearEquiv.ofLinearMap F G (LinearMap.ext hFG) (LinearMap.ext hGF)
  let iso : QuadraticMap.IsometryEquiv (Q.comp e.toLinearMap) Q :=
    { e with map_app' := fun x => rfl }
  refine Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2
    ⟨singularChainPush (2 * k + 2 * k) f z, Q.comp e.toLinearMap, hz', fun φ => ?_, ?_⟩
  · show Q (F (Submodule.Quotient.mk φ)) = _
    rw [relativeCohomology.map_mk, hQ, linearCombination_singularChainPush]
    refine congrArg (fun θ => Finsupp.linearCombination ℤ θ z) (funext fun σ => ?_)
    exact cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f)) (LinearMap.mul ℝ ℝ) _ _
      φ.1 φ.1 σ
  · have hneg : QuadraticMap.Equivalent (-(Q.comp e.toLinearMap)) (-Q) :=
      ⟨{ e with map_app' := fun x => rfl }⟩
    rw [QuadraticMap.Equivalent.sigPos_eq ⟨iso⟩, ← sigPos_neg (Q := Q.comp e.toLinearMap),
      hneg.sigPos_eq, sigPos_neg]

end HandleCalculus
