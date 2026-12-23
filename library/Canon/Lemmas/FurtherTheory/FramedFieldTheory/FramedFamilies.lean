/-
Families of framed bordisms carry a closed framed manifold from one vertex to another.
-/
import Canon.Lemmas.Bordism.Higher.FramedMappingFamily
import Canon.Lemmas.Bordism.Higher.MappingLoopClass
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.Trivialisation

/-!
# Closed framed manifolds along families of framed bordisms

A family of framed bordisms over the extended simplex is a trivial family of manifolds, and its
framings vary continuously. So when one of its vertices is a closed manifold `M` with a framing
homotopic to `F`, every other vertex is.

## Main definitions and results

* `FurtherTheory.FramedMarking.IsUpToHomotopy F G`: the graph `G` of a framed bordism is that of
  an embedding of the closed manifold with a framing homotopic to `F`.
* `FurtherTheory.FramedMarking.IsUpToHomotopy.spatial`: this holds at every vertex of a family as
  soon as it holds at one.
-/

open Bundle Set Function CategoryTheory Opposite Simplicial HigherBord Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FramedMarking

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- The graph `G` of a framed bordism is that of an embedding `j` of the manifold `M` with a
framing homotopic to `F`: a homotopy `a` of automorphisms of `ℝⁿ` ends at the identity, and the
bordism sends the image under the differential of `j` of `F x (a (0, x) v)` to `v`. -/
def IsUpToHomotopy (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0)) : Prop :=
  ∃ (a : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ))
    (r : ℕ) (j : M → (Fin r → ℝ) × (Fin n → ℝ)),
    (∀ x, a (1, x) = 1) ∧ ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧
      Injective j ∧
      (∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) G =
        range (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)) ∧
      ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)),
        (((Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0),
          extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x
            (F x ((a (0, x)).val v)))), ⟨PUnit.unit, v⟩) :
          GraphInf (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) ∈ G

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The differential of a map with values in a subset of a vector space, near a point, takes its
values in the tangent space of the subset there. -/
theorem mfderiv_mem_tangentSpace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Set V} {φ : M → V} (hφ : ContMDiff (𝓡∂ n) 𝓘(ℝ, V) ∞ φ)
    (hA : ∀ y, φ y ∈ A) (x : M) (v : TangentSpace (𝓡∂ n) x) :
    (mfderiv (𝓡∂ n) 𝓘(ℝ, V) φ x v : V) ∈ tangentSpace A (φ x) := by
  refine (mem_tangentSpace_iff (E := V)).2 fun c f hf => ?_
  obtain ⟨U, hU, hxU, hAU⟩ := hf.2.2
  have h0 : (f ∘ φ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hφ.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy
    have h : φ y ∈ A ∩ U := ⟨hA y, hy⟩
    rw [hAU] at h
    exact h.1
  have h1 := ((hf.1.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp x
    (hφ.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [h0.mfderiv_eq, mfderiv_const] at h1
  exact (congrArg (fun T => T v) h1).symm

variable {r l : ℕ} {k : Fin n → ℕ}

/-- The point at time `t` of the line from `s₀` to `s₁` in the extended simplex. -/
def linePoint (s₀ s₁ : ExtSimplex l) (t : ℝ) : ExtSimplex l :=
  ⟨s₀.1 + t • (s₁.1 - s₀.1), by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, s₀.2, s₁.2]⟩

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- An embedding of `M` onto a fibre of a family of bordisms moves through embeddings onto the
fibres over a line. -/
theorem exists_isotopy_fibres (σ : PBordSimplex r n n k l) (s₀ s₁ : ExtSimplex l)
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Injective j)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x))
    (hM : ∀ u : (Fin r → ℝ) × (Fin n → ℝ),
      ((u.1, u.2, s₀) : Total r n l) ∈ σ.M ↔ u ∈ range j) :
    ∃ J : ℝ → M → (Fin r → ℝ) × (Fin n → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
        (fun q : ℝ × M => J q.1 q.2) ∧ J 0 = j ∧ (∀ t, Injective (J t)) ∧
      (∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x)) ∧
      ∀ t (u : (Fin r → ℝ) × (Fin n → ℝ)),
        ((u.1, u.2, linePoint s₀ s₁ t) : Total r n l) ∈ σ.M ↔ u ∈ range (J t) := by
  obtain ⟨Θ, Ψ, h⟩ := σ.exists_trivialization s₀
  obtain ⟨hΘ, hΨ, ⟨hΨΘ, hΘΨ⟩, hΘs, hΨs⟩ := h
  let V := (Fin r → ℝ) × (Fin n → ℝ)
  let pr : Ambient r n l →L[ℝ] V := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let em : V × (Fin (l + 1) → ℝ) →L[ℝ] Ambient r n l :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _))
  have hA : ∀ (u : V) (s : ExtSimplex l), ((u.1, u.2, s) : Total r n l) ∈ σ.M →
      em (u, s.1) ∈ Total.toAmbient '' σ.M := fun u s h => ⟨_, h, rfl⟩
  have hP : ∀ (u : V) (s : ExtSimplex l), ((u.1, u.2, s₀) : Total r n l) ∈ σ.M →
      em (u, s.1) ∈ Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r n l) ∈ σ.M} :=
    fun u s h => ⟨(u.1, u.2, s), h, rfl⟩
  -- the trivialisation as maps from the fibre over `s` to that over `s₀` and back
  let T : ExtSimplex l → V → V := fun s u => pr (Θ (em (u, s.1)))
  let B : ExtSimplex l → V → V := fun s u => pr (Ψ (em (u, s.1)))
  have hem : ∀ (e : Ambient r n l) (s : ExtSimplex l), e.2.2 = s.1 → em (pr e, s.1) = e :=
    fun e s h => Prod.ext rfl (Prod.ext rfl h.symm)
  have hT : ∀ (s : ExtSimplex l) (u : V), ((u.1, u.2, s) : Total r n l) ∈ σ.M →
      (((T s u).1, (T s u).2, s₀) : Total r n l) ∈ σ.M ∧ B s (T s u) = u := fun s u hu => by
    have e := hem _ s (hΘs _ (hA u s hu)).2
    obtain ⟨y, hy, hye⟩ := hΘ (hA u s hu)
    refine ⟨?_, ?_⟩
    · have e1 : y.1 = (T s u).1 := congrArg (fun e => e.1) hye
      have e2 : y.2.1 = (T s u).2 := congrArg (fun e => e.2.1) hye
      rw [← e1, ← e2]
      exact hy
    · change pr (Ψ (em (pr (Θ (em (u, s.1))), s.1))) = u
      rw [e, hΨΘ (hA u s hu)]
      rfl
  have hB : ∀ (s : ExtSimplex l) (u : V), ((u.1, u.2, s₀) : Total r n l) ∈ σ.M →
      (((B s u).1, (B s u).2, s) : Total r n l) ∈ σ.M ∧ T s (B s u) = u := fun s u hu => by
    have e := hem _ s (hΨs _ (hP u s hu)).2
    obtain ⟨y, hy, hye⟩ := hΨ (hP u s hu)
    refine ⟨?_, ?_⟩
    · have e1 : y.1 = (B s u).1 := congrArg (fun e => e.1) hye
      have e2 : y.2.1 = (B s u).2 := congrArg (fun e => e.2.1) hye
      have e3 : y.2.2 = s := Subtype.ext ((congrArg (fun e => e.2.2) hye).trans
        (hΨs _ (hP u s hu)).2)
      rw [← e1, ← e2, ← e3]
      exact hy
    · change pr (Θ (em (pr (Ψ (em (u, s.1))), s.1))) = u
      rw [e, hΘΨ (hP u s hu)]
      rfl
  have hjM : ∀ x, (((j x).1, (j x).2, s₀) : Total r n l) ∈ σ.M := fun x => (hM _).2 ⟨x, rfl⟩
  have hline : linePoint s₀ s₁ 0 = s₀ := Subtype.ext (by simp [linePoint])
  -- the maps move back to the embedding
  have hback : ∀ t x, B s₀ (T (linePoint s₀ s₁ t) (B (linePoint s₀ s₁ t) (T s₀ (j x)))) = j x :=
    fun t x => by rw [(hB _ _ (hT s₀ _ (hjM x)).1).2, (hT s₀ _ (hjM x)).2]
  have hTs : ∀ (s : ExtSimplex l) (u : V), ((u.1, u.2, s) : Total r n l) ∈ σ.M →
      ContDiffAt ℝ ∞ (T s) u := fun s u hu =>
    pr.contDiff.contDiffAt.comp u ((hΘs _ (hA u s hu)).1.comp u
      (em.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)
  have hBs : ∀ (s : ExtSimplex l) (u : V), ((u.1, u.2, s₀) : Total r n l) ∈ σ.M →
      ContDiffAt ℝ ∞ (fun q => pr (Ψ (em q))) (u, s.1) := fun s u hu =>
    pr.contDiff.contDiffAt.comp _ ((hΨs _ (hP u s hu)).1.comp _ em.contDiff.contDiffAt)
  have hJs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, V) ∞
      (fun q : ℝ × M => B (linePoint s₀ s₁ q.1) (T s₀ (j q.2))) := fun q => by
    have h1 : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, V) ∞ (fun x => T s₀ (j x)) q.2 :=
      (hTs s₀ _ (hjM q.2)).contMDiffAt.comp q.2 hj.contMDiffAt
    have h2 : ContDiff ℝ ∞ fun t : ℝ => (linePoint s₀ s₁ t).1 :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h3 := (h1.comp q contMDiffAt_snd).prodMk_space
      (h2.contMDiff.contMDiffAt.comp q contMDiffAt_fst)
    exact ContMDiffAt.comp (g := fun p => pr (Ψ (em p))) q
      (hBs (linePoint s₀ s₁ q.1) _ (hT s₀ _ (hjM q.2)).1).contMDiffAt h3
  refine ⟨fun t x => B (linePoint s₀ s₁ t) (T s₀ (j x)), hJs, ?_, fun t x y h => ?_, fun t x => ?_,
    fun t u => ⟨fun hu => ?_, ?_⟩⟩
  · funext x
    change B (linePoint s₀ s₁ 0) _ = _
    rw [hline, (hT s₀ _ (hjM x)).2]
  · exact hinj ((hback t x).symm.trans ((congrArg (fun u => B s₀ (T _ u)) h).trans (hback t y)))
  · have hx := (hB (linePoint s₀ s₁ t) _ (hT s₀ _ (hjM x)).1).1
    have h1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun u => B s₀ (T (linePoint s₀ s₁ t) u))
        (B (linePoint s₀ s₁ t) (T s₀ (j x))) :=
      ((ContDiffAt.comp (g := fun p => pr (Ψ (em p)))
        (f := fun u => (T (linePoint s₀ s₁ t) u, s₀.1)) _ (hBs s₀ _ (hT _ _ hx).1)
        ((hTs _ _ hx).prodMk contDiffAt_const)).differentiableAt (by simp)).mdifferentiableAt
    have h2 : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, V)
        (fun y => B (linePoint s₀ s₁ t) (T s₀ (j y))) x :=
      (hJs.comp (contMDiff_const.prodMk contMDiff_id) :
        ContMDiff (𝓡∂ n) 𝓘(ℝ, V) ∞ _).mdifferentiableAt (by simp)
    have e := mfderiv_comp x h1 h2
    have e' : (fun u => B s₀ (T (linePoint s₀ s₁ t) u)) ∘
        (fun y => B (linePoint s₀ s₁ t) (T s₀ (j y))) = j := funext (hback t)
    rw [e'] at e
    intro v w hvw
    refine hd x ?_
    rw [e]
    exact congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun u => B s₀ (T (linePoint s₀ s₁ t) u)) _) hvw
  · obtain ⟨x, hx⟩ := (hM _).1 (hB s₀ _ (hT _ u hu).1).1
    refine ⟨x, ?_⟩
    change B _ (T s₀ (j x)) = u
    rw [hx]
    rw [(hB s₀ _ (hT _ u hu).1).2, (hT _ u hu).2]
  · rintro ⟨x, rfl⟩
    exact (hB _ _ (hT s₀ _ (hjM x)).1).1

/-- The differentials of a smooth family of maps take a framing of `M` to vectors that depend
continuously on the time and the point. -/
theorem continuous_mfderiv_frame {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℝ → M → V}
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, V) ∞ (fun q : ℝ × M => J q.1 q.2))
    (hF : Manifold.IsTangentFraming F) (v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun q : ℝ × M => (mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J q.1) q.2 (F q.2 v) : V) := by
  have h1 := hJ.continuous_tangentMap (by simp)
  have h2 := (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, ℝ))
    (M := ℝ) (I' := 𝓡∂ n) (M' := M)).continuous
  have h3 : Continuous fun q : ℝ × M => (⟨q.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_fst.prodMk continuous_const)
  have h4 : Continuous fun q : ℝ × M => (⟨q.2, F q.2 v⟩ : TangentBundle (𝓡∂ n) M) :=
    hF.1.comp (continuous_snd.prodMk continuous_const)
  have h5 := continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.comp
    (h1.comp (h2.comp (h3.prodMk h4))))
  refine h5.congr fun q => ?_
  refine (mfderiv_prod_eq_add_apply (f := fun q : ℝ × M => J q.1 q.2) (p := q)
    (hJ.mdifferentiableAt (by simp))).trans ?_
  exact (congrArg₂ (· + ·) (map_zero _) rfl).trans (zero_add _)

/-- A family of framed bordisms, read along an isotopy of embeddings of `M` onto its fibres, gives
a continuous family of matrices in a framing of `M`. -/
theorem exists_matrix_of_isotopy
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n n k l) {S : ℝ → ExtSimplex l} (hS : Continuous S) {J : ℝ → M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : ℝ × M => J q.1 q.2))
    (hd : ∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (hM : ∀ t x, (((J t x).1, (J t x).2, S t) : Total r n l) ∈ σ.M)
    (hF : Manifold.IsTangentFraming F) :
    ∃ b : C(ℝ × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ), ∀ t x v,
      (((Total.toInf ((J t x).1, (J t x).2, S t),
        extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x (F x v))),
          ⟨PUnit.unit, (b (t, x)).val v⟩) : GraphInf (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) ∈ σ.graphInf := by
  let E := EuclideanSpace ℝ (Fin n)
  have hJt : ∀ t, ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (J t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  let D : ∀ (t : ℝ) (x : M), E →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun t x =>
    (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x).toLinearMap ∘ₗ (F x).toLinearMap
  have hD : ∀ t x v, D t x v ∈ verticalSpace σ.M ((J t x).1, (J t x).2, S t) := fun t x v => by
    let L : (Fin r → ℝ) × (Fin n → ℝ) →L[ℝ] Ambient r n l :=
      (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0)
    let A : (Fin r → ℝ) × (Fin n → ℝ) → Ambient r n l := fun u => L u + (0, 0, (S t).1)
    have hA : ∀ u, HasFDerivAt A L u := fun u => L.hasFDerivAt.add_const _
    have hAs : ContDiff ℝ ∞ A := L.contDiff.add contDiff_const
    have e : ∀ y, A (J t y) = Total.toAmbient ((J t y).1, (J t y).2, S t) := fun y =>
      Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))
    have h := mfderiv_mem_tangentSpace (A := Total.toAmbient '' σ.M) (φ := A ∘ J t)
      (hAs.contMDiff.comp (hJt t)) (fun y => ⟨_, hM t y, (e y).symm⟩) x (F x v)
    rw [((hA _).hasMFDerivAt.comp x ((hJt t).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv,
      Function.comp_apply, e] at h
    exact h
  -- the matrix at a time and a point
  let B : ∀ (t : ℝ) (x : M), E →ₗ[ℝ] E := fun t x =>
    (σ.triv ⟨_, hM t x⟩).toLinearMap ∘ₗ (D t x).codRestrict _ (hD t x)
  have hB : ∀ t x, Injective (B t x) := fun t x v w h =>
    (F x).injective (hd t x (congrArg Subtype.val ((σ.triv ⟨_, hM t x⟩).injective h)))
  let b : ℝ × M → (E →L[ℝ] E)ˣ := fun q => ContinuousLinearEquiv.toUnit
    (LinearEquiv.ofInjectiveEndo (B q.1 q.2) (hB q.1 q.2)).toContinuousLinearEquiv
  have hb : Continuous b := by
    refine (Units.isOpenEmbedding_val (R := E →L[ℝ] E)).isEmbedding.continuous_iff.2 ?_
    refine continuous_clm_apply.2 fun v => ?_
    have hq : Continuous fun q : ℝ × M => (⟨(((J q.1 q.2).1, (J q.1 q.2).2, S q.1), D q.1 q.2 v),
        hM q.1 q.2, hD q.1 q.2 v⟩ : verticalBundle σ.M) :=
      ((hJ.continuous.fst.prodMk (hJ.continuous.snd.prodMk (hS.comp continuous_fst))).prodMk
        (continuous_mfderiv_frame hJ hF v)).subtype_mk _
    exact ((Bundle.Trivial.isInducing_toProd PUnit.{1} E).continuous.comp
      (σ.continuous_triv.comp hq)).snd
  refine ⟨⟨b, hb⟩, fun t x v => ?_⟩
  exact ⟨⟨(((J t x).1, (J t x).2, S t), D t x v), hM t x, hD t x v⟩, rfl⟩

/-- When one vertex of a family of framed bordisms is the closed manifold `M` with a framing
homotopic to `F`, every vertex is. -/
theorem IsUpToHomotopy.spatial (hF : Manifold.IsTangentFraming F) {m : ℕ}
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n m k l) (β : Fin m)
    (f f' : Fin (0 + 1) → Fin (l + 1)) (h : IsUpToHomotopy F ((StableStrTuple.spatial f p).1.2 β)) :
    IsUpToHomotopy F ((StableStrTuple.spatial f' p).1.2 β) := by
  obtain ⟨a, r₀, j₀, ha, hj₀, hinj₀, hd₀, hsupp, hfr⟩ := h
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hG⟩ := hr β
  let s₀ := ExtSimplex.map f (ExtSimplex.vertex 0)
  let s₁ := ExtSimplex.map f' (ExtSimplex.vertex 0)
  let V := (Fin r → ℝ) × (Fin n → ℝ)
  let j : M → V := fun x => padProd r₀ r n (j₀ x)
  -- the points over a vertex
  have hS : ∀ g : Fin (0 + 1) → Fin (l + 1), GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) ((StableStrTuple.spatial g p).1.2 β) =
        Total.toInf '' (Total.map g ⁻¹' σ.M) := fun g => by
    change _ '' (GraphInf.map g ⁻¹' p.1.2 β) = _
    rw [← hG, ← σ.graphInf_spatial g]
    exact (σ.spatial g).image_graphInf
  have hjx : ∀ x, (((j x).1, (j x).2, s₀) : Total r n l) ∈ σ.M ∧
      extendZeroProd r n (j x) = extendZeroProd r₀ n (j₀ x) := fun x => by
    obtain ⟨y, hy, e⟩ := (hS f).subset (hsupp.symm.subset (mem_range_self x))
    obtain ⟨u, t, s⟩ := y
    obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    have hu : ((u, t) : V) = j x := eq_padProd_of_toInf_eq e
    refine ⟨hu ▸ hy, hu ▸ ?_⟩
    exact Prod.ext (congrArg (fun e : TotalInf n 0 => e.1) e)
      (congrArg (fun e : TotalInf n 0 => e.2.1) e)
  have hjM : ∀ u : V, ((u.1, u.2, s₀) : Total r n l) ∈ σ.M ↔ u ∈ range j := fun u => by
    refine ⟨fun hu => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hsupp.subset ((hS f).symm.subset
        ⟨((u.1, u.2, ExtSimplex.vertex 0) : Total r n 0), hu, rfl⟩)
      exact ⟨x, (eq_padProd_of_toInf_eq hx.symm).symm⟩
    · rintro ⟨x, rfl⟩
      exact (hjx x).1
  have hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, V) ∞ j := (padProd r₀ r n).contMDiff.comp hj₀
  have hdj : ∀ x w, extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, V) j x w) = extendZeroProd r₀ n
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r₀ → ℝ) × (Fin n → ℝ)) j₀ x w) := fun x w =>
    extendZeroProd_mfderiv_eq (hj.mdifferentiableAt (by simp)) (hj₀.mdifferentiableAt (by simp))
      (fun y => (hjx y).2) w
  obtain ⟨J, hJ, hJ0, hJinj, hJd, hJM⟩ := exists_isotopy_fibres σ.toPBordSimplex s₀ s₁ hj
    (fun x y e => hinj₀ (extendZeroProd_injective r₀ n ((hjx x).2.symm.trans
      ((congrArg (extendZeroProd r n) e).trans (hjx y).2))))
    (fun x v w e => hd₀ x (extendZeroProd_injective r₀ n ((hdj x v).symm.trans
      ((congrArg (extendZeroProd r n) e).trans (hdj x w))))) hjM
  have hline : Continuous (linePoint s₀ s₁) :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  obtain ⟨b, hb⟩ := exists_matrix_of_isotopy σ hline hJ hJd (fun t x => (hJM t _).2 ⟨x, rfl⟩) hF
  have hl0 : linePoint s₀ s₁ 0 = s₀ := Subtype.ext (by simp [linePoint])
  have hl1 : linePoint s₀ s₁ 1 = s₁ := Subtype.ext (by simp [linePoint])
  -- at the beginning the matrix is inverse to that of the homotopy
  have hb0 : ∀ x, b (0, x) * a (0, x) = 1 := fun x => by
    have hab : a (0, x) * b (0, x) = 1 := by
      refine Units.ext (ContinuousLinearMap.ext fun v => ?_)
      have h1 : ∀ w, GraphInf.map f _ ∈ p.1.2 β := fun w => hfr x w
      have h2 := hb 0 x v
      rw [hG, hl0, hJ0] at h2
      have e : Total.toInf (((j x).1, (j x).2, s₀) : Total r n l) =
          TotalInf.map f (Total.toInf ((j₀ x).1, (j₀ x).2, ExtSimplex.vertex 0)) :=
        Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.1) (hjx x).2)
          (Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.2) (hjx x).2) rfl)
      rw [e] at h2
      have h3 := StableStrTuple.eq_of_mem_graph p β (w := fun w => extendZeroProd r₀ n
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r₀ → ℝ) × (Fin n → ℝ)) j₀ x (F x ((a (0, x)).val w)))) h1 h2
      exact ((F x).injective (hd₀ x (extendZeroProd_injective r₀ n
        ((hdj x _).symm.trans h3)))).symm
    rw [mul_eq_one_iff_eq_inv.1 hab, mul_inv_cancel]
  let a' : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ) :=
    ⟨fun q => (b (1 - q.1, q.2))⁻¹ * (b (0, q.2) * a q), by
      have h1 : Continuous fun q : unitInterval × M => b (1 - (q.1 : ℝ), q.2) :=
        b.continuous.comp ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      have h2 : Continuous fun q : unitInterval × M => b (0, q.2) :=
        b.continuous.comp (continuous_const.prodMk continuous_snd)
      exact h1.inv.mul (h2.mul a.continuous)⟩
  have ha'0 : ∀ x, b (1, x) * a' (0, x) = 1 := fun x => by
    change b (1, x) * ((b (1 - ((0 : unitInterval) : ℝ), x))⁻¹ * (b (0, x) * a (0, x))) = 1
    rw [hb0, mul_one, Set.Icc.coe_zero, sub_zero, mul_inv_cancel]
  refine ⟨a', r, J 1, fun x => ?_, (hJ.comp (contMDiff_const.prodMk contMDiff_id) :), hJinj 1,
    hJd 1, ?_, fun x v => ?_⟩
  · change (b (1 - ((1 : unitInterval) : ℝ), x))⁻¹ * (b (0, x) * a (1, x)) = 1
    rw [ha, mul_one, Set.Icc.coe_one, sub_self, inv_mul_cancel]
  · rw [hS]
    ext y
    constructor
    · rintro ⟨⟨u, t, s⟩, hy, rfl⟩
      obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
      obtain ⟨x, hx⟩ := (hJM 1 (u, t)).1 (hl1.symm ▸ hy)
      exact ⟨x, congrArg (fun u : V => Total.toInf (u.1, u.2, ExtSimplex.vertex 0)) hx⟩
    · rintro ⟨x, rfl⟩
      have h := (hJM 1 (J 1 x)).2 ⟨x, rfl⟩
      rw [hl1] at h
      exact ⟨((J 1 x).1, (J 1 x).2, ExtSimplex.vertex 0), h, rfl⟩
  · have h := hb 1 x ((a' (0, x)).val v)
    have e : (b (1, x)).val ((a' (0, x)).val v) = v :=
      congrArg (fun u : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ => u.val v)
        (ha'0 x)
    rw [e, hG, hl1] at h
    exact h

end FurtherTheory.FramedMarking
