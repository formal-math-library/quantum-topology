import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.TimePoint
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.FurtherNotions.FilledBordism.HeightFamily
import Canon.Lemmas.FurtherNotions.FilledBordism.NeatFamily
import Canon.Lemmas.FurtherNotions.FilledBordism.StableFrames
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Two places of a manifold with boundary times an interval

## Main definitions and results

* `FurtherNotions.heightGraph`: the graph of an embedded manifold with boundary times an interval.
* `FurtherNotions.exists_edge_heightGraph`: two such graphs for one oriented manifold are joined by an
  edge of bordisms with coloured boundary.
-/

open Bundle Module Set Function Topology HigherBord FusionFieldTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Intervals

/-- At its ends a mixture of intervals is either tuple. -/
theorem mixIntervals_spatial {k : ℕ} (I I' : IntSimplex k 0) (b : Fin 2) :
    (mixIntervals I I').spatial (fun _ : Fin (0 + 1) => b) = ![I, I'] b := by
  refine IntSimplex.ext (funext fun i => funext fun s => ?_)
    (funext fun i => funext fun s => ?_) <;>
  · obtain rfl := ExtSimplex.eq_vertex_zero s
    change _ + _ = _
    rw [ExtSimplex.map_vertex]
    fin_cases b <;> simp [ExtSimplex.vertex]

theorem mix_lt_mix (s : ℝ) {a b a' b' : ℝ} (h : a < b) (h' : a' < b') :
    (1 - s.smoothTransition) * a + s.smoothTransition * a' <
      (1 - s.smoothTransition) * b + s.smoothTransition * b' := by
  have h₀ := Real.smoothTransition.nonneg s
  have h₁ := Real.smoothTransition.le_one s
  rcases h₀.eq_or_lt with h₂ | h₂
  · simpa [← h₂] using h
  · nlinarith

/-- Maps strictly between intervals land in an open box, which is not empty. -/
theorem exists_convex_box {r m : ℕ} {k : Fin (m + 1) → ℕ} (I : ∀ i, IntSimplex (k i) 0)
    {W : Type} {j : W → (Fin r → ℝ) × (Fin m → ℝ)}
    (hbtw : ∀ w (i : Fin m), (I i.castSucc).b 0 (ExtSimplex.vertex 0) < (j w).2 i ∧
      (j w).2 i < (I i.castSucc).a (Fin.last _) (ExtSimplex.vertex 0)) :
    ∃ O : Set (Fin m → ℝ), IsOpen O ∧ Convex ℝ O ∧ O.Nonempty ∧ (∀ w, (j w).2 ∈ O) ∧
      (Nonempty W → ∀ y ∈ O, ∀ i : Fin m, (I i.castSucc).b 0 (ExtSimplex.vertex 0) < y i ∧
        y i < (I i.castSucc).a (Fin.last _) (ExtSimplex.vertex 0)) := by
  by_cases hW : Nonempty W
  · obtain ⟨w⟩ := hW
    refine ⟨univ.pi fun i : Fin m => Ioo ((I i.castSucc).b 0 (ExtSimplex.vertex 0))
      ((I i.castSucc).a (Fin.last _) (ExtSimplex.vertex 0)),
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, convex_pi fun _ _ => convex_Ioo _ _,
      ⟨(j w).2, fun i _ => hbtw w i⟩, fun w i _ => hbtw w i, fun _ y hy i => hy i trivial⟩
  · exact ⟨univ, isOpen_univ, convex_univ, univ_nonempty, fun _ => trivial,
      fun h => absurd h hW⟩

end Intervals

section Pad

variable {r m R : ℕ} (v : (Fin r → ℝ) × (Fin m → ℝ)) (s : ℝ)

theorem addHeight_padProd_snd :
    (addHeight R m (padProd r R m v, s)).2 = (addHeight r m (v, s)).2 := funext fun i => by
  induction i using Fin.lastCases with
  | last => rw [addHeight_last, addHeight_last]
  | cast i => rw [addHeight_castSucc, addHeight_castSucc]; rfl

/-- Cutting off the coordinates filled up with zeros gives the vector back. -/
theorem padProd_padProd (h : r ≤ R) : padProd R r m (padProd r R m v) = v := by
  refine Prod.ext (funext fun a => ?_) rfl
  simp [padProd, padCLM, a.2.trans_le h]

/-- An element of the graph space does not change in more free coordinates. -/
theorem heightElement_padProd (h : r ≤ R) {l : ℕ} {X F : Type} {E : X → Type} (t : ExtSimplex l)
    (u : (Fin r → ℝ) × (Fin m → ℝ)) (c : ℝ) (e : TotalSpace F E) :
    heightElement (padProd r R m v, s) t (padProd r R m u, c) e = heightElement (v, s) t (u, c) e :=
  Prod.ext (Prod.ext (Prod.ext (extendZero_padCLM h _) (Prod.ext (addHeight_padProd_snd v s) rfl))
    (Prod.ext (extendZero_padCLM h _) (addHeight_padProd_snd u c))) rfl

end Pad

variable {r m : ℕ} [NeZero m] {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] {k : Fin (m + 1) → ℕ}

/-- The graph of the manifold with boundary `W`, embedded by `j` in `ℝ^r × ℝ^m`, times an interval
in the last direction.  A tangent vector with a height goes to its image under the linear map
`B`. -/
def heightGraph (I : ∀ i, IntSimplex (k i) 0) (j : W → (Fin r → ℝ) × (Fin m → ℝ)) (g : W → X)
    (B : ∀ w, ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (g w)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1))) E (m + 1) 0) :=
  {z | ∃ (w : W) (s : ℝ) (u : TangentSpace (𝓡∂ m) w) (c : ℝ),
    ((addHeight r m (j w, s)).2, ExtSimplex.vertex 0) ∈ boxFamily I ∧
    z = heightElement (j w, s) (ExtSimplex.vertex 0)
      (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) j w u, c)
      ⟨g w, B w (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) j w u, c)⟩}

variable {R : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace m) N]
  {G : ℝ → N → (Fin R → ℝ) × (Fin m → ℝ)} {g : ℝ → N → X}
  {A : ∀ t (x : N), TangentSpace (𝓡∂ m) x × ℝ →ₗ[ℝ] E (g t x)} {I : ∀ i, IntSimplex (k i) 1}
  {S : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1))) E (m + 1) 1)}

omit [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] in
/-- The differential of an extension of an embedding of `W`. -/
theorem mfderiv_eq_padProd {F : N → (Fin R → ℝ) × (Fin m → ℝ)}
    (hF : MDifferentiable (𝓡∂ m) 𝓘(ℝ, (Fin R → ℝ) × (Fin m → ℝ)) F) {i : W → N}
    (hi : MDifferentiable (𝓡∂ m) (𝓡∂ m) i) {j : W → (Fin r → ℝ) × (Fin m → ℝ)}
    (hj : MDifferentiable (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) j)
    (hFj : ∀ w, F (i w) = padProd r R m (j w)) (w : W) (u : TangentSpace (𝓡∂ m) w) :
    mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin R → ℝ) × (Fin m → ℝ)) F (i w) (mfderiv (𝓡∂ m) (𝓡∂ m) i w u) =
      padProd r R m (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) j w u) := by
  rw [← mfderiv_padProd_comp R (hj w) u]
  refine (mfderiv_comp_apply w (hF (i w)) (hi w) u).symm.trans ?_
  exact congrArg (fun F => mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin R → ℝ) × (Fin m → ℝ)) F w u) (funext hFj)

/-- The end of the part in the half-space of a family. -/
theorem preimage_map_eq_heightGraph (hS : ∀ z, z ∈ S ↔ ∃ (t : Fin 1 → ℝ) (x : N) (s : ℝ)
      (u : TangentSpace (𝓡∂ m) x) (c : ℝ),
        ((addHeight R m (G (t 0) x, s)).2, timePoint t) ∈ boxFamily I ∧
        z = heightElement (G (t 0) x, s) (timePoint t)
          (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin R → ℝ) × (Fin m → ℝ)) (G (t 0)) x u, c)
          ⟨g (t 0) x, A (t 0) x (u, c)⟩) (b : Fin 2)
    {I₀ : ∀ i, IntSimplex (k i) 0} (hI : ∀ i, (I i).spatial (fun _ : Fin (0 + 1) => b) = I₀ i)
    {j : W → (Fin r → ℝ) × (Fin m → ℝ)} {g₀ : W → X}
    {B : ∀ w, ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (g₀ w)} {i : W → N}
    (hi : MDifferentiable (𝓡∂ m) (𝓡∂ m) i) (hrR : r ≤ R)
    (hbij : ∀ w, Bijective (mfderiv (𝓡∂ m) (𝓡∂ m) i w))
    (hG : MDifferentiable (𝓡∂ m) 𝓘(ℝ, (Fin R → ℝ) × (Fin m → ℝ)) (G (b : ℕ)))
    (hj : MDifferentiable (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) j)
    (hGj : ∀ w, G (b : ℕ) (i w) = padProd r R m (j w))
    (hG0 : ∀ x, 0 ≤ extendZero R (G (b : ℕ) x).1 0 ↔ x ∈ range i)
    (hA : ∀ w u c, (⟨g (b : ℕ) (i w), A (b : ℕ) (i w) (mfderiv (𝓡∂ m) (𝓡∂ m) i w u, c)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) =
      ⟨g₀ w, B w (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) j w u, c)⟩) :
    GraphInf.map (fun _ : Fin (0 + 1) => b) ⁻¹' (S ∩ GraphInf.halfSpace _ E (m + 1) 1) =
      heightGraph I₀ j g₀ B := by
  set f : Fin (0 + 1) → Fin (1 + 1) := fun _ => b
  set T : Fin 1 → ℝ := fun _ => ((b : ℕ) : ℝ) with hTdef
  have hT (s : ExtSimplex 0) : ExtSimplex.map f s = timePoint T := by
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex, timePoint_const_eq_vertex]
  have hbox (y : Fin (m + 1) → ℝ) :
      (y, timePoint T) ∈ boxFamily I ↔ (y, ExtSimplex.vertex 0) ∈ boxFamily I₀ := by
    rw [← funext hI, ← hT (ExtSimplex.vertex 0)]
    rfl
  have hd := mfderiv_eq_padProd (F := G (T 0)) hG hi hj hGj
  have hpt (w : W) (s : ℝ) (u : TangentSpace (𝓡∂ m) w) (c : ℝ) :
      GraphInf.map f (heightElement (j w, s) (ExtSimplex.vertex 0)
        (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) j w u, c)
        (⟨g₀ w, B w (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) j w u, c)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) =
      heightElement (G (T 0) (i w), s) (timePoint T)
        (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin R → ℝ) × (Fin m → ℝ)) (G (T 0)) (i w)
          (mfderiv (𝓡∂ m) (𝓡∂ m) i w u), c)
        ⟨g (T 0) (i w), A (T 0) (i w) (mfderiv (𝓡∂ m) (𝓡∂ m) i w u, c)⟩ := by
    rw [hd, show G (T 0) (i w) = padProd r R m (j w) from hGj w, ← hT (ExtSimplex.vertex 0)]
    exact (congrArg (heightElement (j w, s) (ExtSimplex.map f (ExtSimplex.vertex 0))
      (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) j w u, c)) (hA w u c).symm).trans
        (heightElement_padProd (j w) s hrR _ _ c _).symm
  ext z
  constructor
  · rintro ⟨hz, hz0⟩
    obtain ⟨t, x, s, u, c, hb, hz⟩ := (hS _).1 hz
    obtain rfl : t = T := timePoint_injective
      ((congrArg (fun y => y.1.1.2.2) hz).symm.trans (hT _))
    obtain ⟨w, rfl⟩ := (hG0 x).1 ((congrArg (fun y => y.1.1.1 0) hz).le.trans' hz0)
    obtain ⟨u, rfl⟩ := (hbij w).2 u
    have h := hz.trans (hpt w s u c).symm
    refine ⟨w, s, u, c, (hbox _).1 ?_, ?_⟩
    · rwa [← addHeight_padProd_snd (R := R) (j w), ← hGj]
    · exact Prod.ext (Prod.ext (Prod.ext (congrArg (fun y => y.1.1.1) h)
        (Prod.ext (congrArg (fun y => y.1.1.2.1) h) (ExtSimplex.eq_vertex_zero _)))
          (congrArg (fun y => y.1.2) h)) (congrArg (fun y => y.2) h)
  · rintro ⟨w, s, u, c, hb, rfl⟩
    have h : (addHeight R m (G (T 0) (i w), s)).2 = (addHeight r m (j w, s)).2 := by
      rw [← addHeight_padProd_snd (R := R) (j w), ← hGj]
    refine ⟨(hS _).2 ⟨T, i w, s, _, c, h ▸ (hbox _).2 hb, hpt w s u c⟩, ?_⟩
    have h₀ := (hG0 (i w)).2 ⟨w, rfl⟩
    rw [hGj] at h₀
    exact h₀.trans_eq (congrFun (extendZero_padCLM hrR _) 0)

variable [IsManifold (𝓡∂ m) ∞ W] [IsManifold (𝓡∂ m) ∞ N] {o : Manifold.Orientation (𝓡∂ m) W}
  {oN : Manifold.Orientation (𝓡∂ m) N} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {L : ∀ x : N, TangentSpace (𝓡∂ m) x →ₗ[ℝ] V} {Q : Type}
  {φ : Q → OrthonormalFrameB (m + 1) E}
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]

/-- The neat embedding `j` of the oriented manifold `W` lies strictly between the intervals `I`, and
the linear maps `B` are a structure on the product of `W` with a line: the downward vector and a
positive basis of `W` go to a positive frame. -/
structure IsStructuredPlace (φ : Q → OrthonormalFrameB (m + 1) E)
    (o : Manifold.Orientation (𝓡∂ m) W) (I : ∀ i, IntSimplex (k i) 0)
    (j : W → (Fin (r + 1) → ℝ) × (Fin m → ℝ)) (g : W → X)
    (B : ∀ w, ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (g w)) : Prop where
  isNeat : IsNeat (n := m) j
  between w (i : Fin m) : (I i.castSucc).b 0 (ExtSimplex.vertex 0) < (j w).2 i ∧
    (j w).2 i < (I i.castSucc).a (Fin.last _) (ExtSimplex.vertex 0)
  continuous : Continuous fun w : W × ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g w.1) (B w.1 w.2)
  exists_positiveFrame w (b : Basis (Fin m) ℝ (TangentSpace (𝓡∂ m) w)) :
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun w →
      ∃ y : PositiveFrame φ, ∀ l, (⟨g w, B w ((Fin.cons (0, -1) fun a =>
        (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ)) j w (b a), 0) :
          Fin (m + 1) → ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ) l)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨y.proj, y.vec l⟩

/-- The linear maps on `W`, pulled back by a retraction `ρ` to `W`, are positive over `W`. -/
theorem exists_positiveFrame_retraction {i : W → N} (hio : o.Preserves oN i) {ρ : N → W}
    (hρ : ∀ w, ρ (i w) = w) {I : ∀ i, IntSimplex (k i) 0}
    {j : W → (Fin (r + 1) → ℝ) × (Fin m → ℝ)} {g₀ : W → X}
    {B : ∀ w, ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (g₀ w)}
    (hj : IsStructuredPlace φ o I j g₀ B) {T : V →ₗ[ℝ] (Fin (r + 1) → ℝ) × (Fin m → ℝ)}
    (hT : ∀ w u, T (L (i w) (mfderiv (𝓡∂ m) (𝓡∂ m) i w u)) =
      mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ)) j w u) (z : EmbeddedFrames oN L)
    (hz : EmbeddedFrames.proj z ∈ range i) : ∃ y : PositiveFrame φ, ∀ l,
      (⟨g₀ (ρ (EmbeddedFrames.proj z)), B (ρ (EmbeddedFrames.proj z))
        (T.prodMap LinearMap.id (lineVec z l))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨y.proj, y.vec l⟩ := by
  obtain ⟨⟨x, v⟩, hv₀, b, hb, hv⟩ := z
  obtain ⟨w, rfl : i w = x⟩ := hz
  replace hv : ∀ a, L (i w) (b a) = v a := hv
  obtain ⟨D, hD, hDo⟩ := hio w
  replace hDo : Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) D (o.toFun w) =
      oN.toFun (i w) := by
    refine (DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ) (M := TangentSpace (𝓡∂ m) (i w))
      (ι := Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))))) _).symm.trans hDo
  have hb' : ((b.map D.symm).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun w := by
    refine (Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) D).injective ?_
    rw [← Basis.orientation_map]
    refine Eq.trans (congrArg Basis.orientation (Basis.eq_of_apply_eq fun l => ?_))
      (hb.trans hDo.symm)
    simp
  obtain ⟨y, hy⟩ := hj.exists_positiveFrame w _ hb'
  refine ⟨y, fun l => ?_⟩
  rw [← hy l]
  change (⟨g₀ (ρ (i w)), B (ρ (i w)) _⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = _
  rw [hρ w]
  refine congrArg (fun u => (⟨g₀ w, B w u⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) ?_
  refine l.cases ?_ fun a => ?_
  · exact Prod.ext (map_zero T) rfl
  · refine Prod.ext ?_ rfl
    change T (v a) = mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ)) j w (D.symm (b a))
    rw [← hT, ← hv a, ← hD, D.apply_symm_apply]

variable [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup (m + 1)) Q]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1))) E] {pr : Q → X}
  [CompactSpace W] [T2Space N] [CompactSpace N] [BoundarylessManifold (𝓡∂ m) N]

/-- **Two places of one manifold with boundary are joined by an edge.**  The manifold `W` lies in
the closed manifold `N`, which has a retraction to it. -/
theorem exists_edge_heightGraph
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (m + 1) :
      Matrix.rotationGroup (m + 1) →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) pr φ)
    {i : W → N} (hi : ContMDiff (𝓡∂ m) (𝓡∂ m) ∞ i) (hinj : Injective i) (hio : o.Preserves oN i)
    {h : N → ℝ} (hh : ContMDiff (𝓡∂ m) 𝓘(ℝ, ℝ) ∞ h) (hih : range i = {x | 0 ≤ h x})
    {ρ : C(N, W)} (hρ : ∀ w, ρ (i w) = w) (hk : ∀ i : Fin m, k i.castSucc = 1)
    {I I' : ∀ i, IntSimplex (k i) 0} {j j' : W → (Fin (r + 1) → ℝ) × (Fin m → ℝ)} {g g' : W → X}
    {B : ∀ w, ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (g w)}
    {B' : ∀ w, ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (g' w)}
    (hj : IsStructuredPlace φ o I j g B) (hj' : IsStructuredPlace φ o I' j' g' B') :
    ∃ γ : StableBdryTuple (EuclideanSpace ℝ (Fin (m + 1))) E (m + 1) (m + 1) 1 k 1,
      (γ.spatial fun _ : Fin (0 + 1) => 0).1 = (I, fun _ => heightGraph I j g B) ∧
      (γ.spatial fun _ : Fin (0 + 1) => 1).1 = (I', fun _ => heightGraph I' j' g' B') ∧
      ∀ z ∈ γ.1.2 0, ∀ i : Fin m, (γ.1.1 i.castSucc).b 0 z.1.1.2.2 < z.1.1.2.1 i.castSucc ∧
        z.1.1.2.1 i.castSucc < (γ.1.1 i.castSucc).a (Fin.last _) z.1.1.2.2 := by
  have hbij w : Bijective (mfderiv (𝓡∂ m) (𝓡∂ m) i w) := by
    obtain ⟨D, hD, -⟩ := hio w
    rw [← show (D : TangentSpace (𝓡∂ m) w → TangentSpace (𝓡∂ m) (i w)) = _ from funext hD]
    exact D.bijective
  obtain ⟨O, hO, hOc, hOn, hjO, hOI⟩ := exists_convex_box I hj.between
  obtain ⟨O', hO', hOc', hOn', hjO', hOI'⟩ := exists_convex_box I' hj'.between
  obtain ⟨q, G, hG, hGi, hGd, hGb, hG₀, hG₁, hGh, hGt, hGO⟩ := exists_neatFamily hi hinj hbij hh hih
    hj.isNeat hj'.isNeat hO hO' hOc hOc' hOn hOn' hjO hjO'
  have hGs (s : ℝ) : ContMDiff (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1 + q) → ℝ) × (Fin m → ℝ)) ∞ (G s) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  -- the tangent spaces in one Euclidean space
  let P := (Fin (r + 1 + q) → ℝ) × (Fin m → ℝ)
  let K : N → P × P := fun x => (G 0 x, G 1 x)
  have hK : ContMDiff (𝓡∂ m) 𝓘(ℝ, P × P) ∞ K := (hGs 0).prodMk_space (hGs 1)
  let D : ∀ x, TangentSpace (𝓡∂ m) x →ₗ[ℝ] P × P := fun x =>
    (mfderiv (𝓡∂ m) 𝓘(ℝ, P × P) K x).toLinearMap
  have hD₀ x v : (D x v).1 = mfderiv (𝓡∂ m) 𝓘(ℝ, P) (G 0) x v :=
    (mfderiv_clm_comp (ContinuousLinearMap.fst ℝ P P) (hK.mdifferentiableAt (by simp)) v).symm
  have hD₁ x v : (D x v).2 = mfderiv (𝓡∂ m) 𝓘(ℝ, P) (G 1) x v :=
    (mfderiv_clm_comp (ContinuousLinearMap.snd ℝ P P) (hK.mdifferentiableAt (by simp)) v).symm
  obtain ⟨eA⟩ : Nonempty ((P × P) ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (P × P)))) :=
    ⟨toEuclidean⟩
  let L : ∀ x, TangentSpace (𝓡∂ m) x →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (P × P))) := fun x =>
    eA.toLinearEquiv.toLinearMap.comp (D x)
  have hL x : Injective (L x) := eA.injective.comp fun v v' h =>
    hGd 0 x ((hD₀ x v).symm.trans ((congrArg Prod.fst h).trans (hD₀ x v')))
  have hLc : Continuous fun ξ : TangentBundle (𝓡∂ m) N => L ξ.1 ξ.2 :=
    eA.continuous.comp ((continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, P × P)).continuous).comp
        (hK.continuous_tangentMap (by simp)))
  let T₀ : EuclideanSpace ℝ (Fin (finrank ℝ (P × P))) →L[ℝ] (Fin (r + 1) → ℝ) × (Fin m → ℝ) :=
    (padProd (r + 1 + q) (r + 1) m).comp
      ((ContinuousLinearMap.fst ℝ P P).comp eA.symm.toContinuousLinearMap)
  let T₁ : EuclideanSpace ℝ (Fin (finrank ℝ (P × P))) →L[ℝ] (Fin (r + 1) → ℝ) × (Fin m → ℝ) :=
    (padProd (r + 1 + q) (r + 1) m).comp
      ((ContinuousLinearMap.snd ℝ P P).comp eA.symm.toContinuousLinearMap)
  have hT₀ w u : T₀ (L (i w) (mfderiv (𝓡∂ m) (𝓡∂ m) i w u)) =
      mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ)) j w u := by
    refine Eq.trans ?_ (padProd_padProd _ (Nat.le_add_right _ q))
    refine congrArg (padProd (r + 1 + q) (r + 1) m) ?_
    rw [← mfderiv_eq_padProd ((hGs 0).mdifferentiable (by simp)) (hi.mdifferentiable (by simp))
      (hj.isNeat.contMDiff.mdifferentiable (by simp)) hG₀, ← hD₀]
    exact congrArg Prod.fst (eA.symm_apply_apply _)
  have hT₁ w u : T₁ (L (i w) (mfderiv (𝓡∂ m) (𝓡∂ m) i w u)) =
      mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ)) j' w u := by
    refine Eq.trans ?_ (padProd_padProd _ (Nat.le_add_right _ q))
    refine congrArg (padProd (r + 1 + q) (r + 1) m) ?_
    rw [← mfderiv_eq_padProd ((hGs 1).mdifferentiable (by simp)) (hi.mdifferentiable (by simp))
      (hj'.isNeat.contMDiff.mdifferentiable (by simp)) hG₁, ← hD₁]
    exact congrArg Prod.snd (eA.symm_apply_apply _)
  have hchart (x : N) : ∃ c : OpenPartialHomeomorph N (Fin m → ℝ), x ∈ c.source := by
    obtain ⟨c, hxc, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := 𝓡∂ m) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))
      (BoundarylessManifold.isInteriorPoint (x := x)) Filter.univ_mem
    exact ⟨c.transHomeomorph (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph, hxc⟩
  have hB {g : W → X} {B : ∀ w, ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (g w)}
      (hB : Continuous fun w : W × ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g w.1) (B w.1 w.2))
      (T : EuclideanSpace ℝ (Fin (finrank ℝ (P × P))) →L[ℝ] (Fin (r + 1) → ℝ) × (Fin m → ℝ)) :
      Continuous fun w : N × EuclideanSpace ℝ (Fin (finrank ℝ (P × P))) × ℝ =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g (ρ w.1))
          ((B (ρ w.1)).comp (T.toLinearMap.prodMap LinearMap.id) w.2) :=
    hB.comp ((ρ.continuous.comp continuous_fst).prodMk
      ((T.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))
  obtain ⟨g₁, A, hA, hAi, hAe⟩ := exists_linearMaps_between hφ hchart hL hLc
    (isCompact_range hi.continuous).isClosed
    (fun x => (B (ρ x)).comp (T₀.toLinearMap.prodMap LinearMap.id))
    (fun x => (B' (ρ x)).comp (T₁.toLinearMap.prodMap LinearMap.id)) (hB hj.continuous T₀)
    (hB hj'.continuous T₁) (exists_positiveFrame_retraction hio hρ hj hT₀)
    (exists_positiveFrame_retraction hio hρ hj' hT₁)
  have hbtw (t : Fin 1 → ℝ) (x : N) (i : Fin m) :
      (mixIntervals (I i.castSucc) (I' i.castSucc)).b 0 (timePoint t) < (G (t 0) x).2 i ∧
      (G (t 0) x).2 i < (mixIntervals (I i.castSucc) (I' i.castSucc)).a (Fin.last _)
        (timePoint t) := by
    obtain ⟨y, hy, y', hy', hyG⟩ := hGO (t 0) x
    have h₁ := hOI ⟨ρ x⟩ y hy i
    have h₂ := hOI' ⟨ρ x⟩ y' hy' i
    rw [hyG]
    exact ⟨mix_lt_mix (t 0) h₁.1 h₂.1, mix_lt_mix (t 0) h₁.2 h₂.2⟩
  obtain ⟨σ, hσI, hσ⟩ := exists_strSimplex_addHeight (fun i => mixIntervals (I i) (I' i)) hk hG hGi
    hGd hGb hbtw (g := g₁) (A := fun t x => (A t x).comp ((L x).prodMap LinearMap.id))
    (hA.comp ((continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp
      (continuous_fst.comp continuous_snd))).prodMk ((hLc.comp
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))) hAi
  have hr : r + 1 ≤ r + 1 + q := Nat.le_add_right _ q
  have hv₀ (v : Fin (r + 1 + q) → ℝ) : extendZero (r + 1 + q) v 0 = v (Fin.castAdd q 0) :=
    dif_pos (r.succ_pos.trans_le hr)
  have hbtw' (z) (hz : z ∈ σ.graphInf) (i : Fin m) :
      (mixIntervals (I i.castSucc) (I' i.castSucc)).b 0 z.1.1.2.2 < z.1.1.2.1 i.castSucc ∧
      z.1.1.2.1 i.castSucc < (mixIntervals (I i.castSucc) (I' i.castSucc)).a (Fin.last _)
        z.1.1.2.2 := by
    obtain ⟨t, x, s, u, c, -, rfl⟩ := (hσ z).1 hz
    have h := hbtw t x i
    rwa [← addHeight_castSucc (G (t 0) x, s)] at h
  have htr : GraphInf.IsTransverse (fun i => mixIntervals (I i) (I' i)) σ.graphInf := by
    have key (z) (hz : z ∈ σ.graphInf) (hz0 : z.1.1.1 0 = 0) : ∃ z' ∈ σ.graphInf,
        z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 ∧ z'.1.2.2 (Fin.last m) = 0 := by
      obtain ⟨t, x, s, u, c, hb, rfl⟩ := (hσ z).1 hz
      obtain ⟨v, hv⟩ := hGt (t 0) x ((hv₀ _).symm.trans hz0)
      exact ⟨_, (hσ _).2 ⟨t, x, s, v, 0, hb, rfl⟩, rfl, fun h => hv ((hv₀ _).symm.trans h),
        addHeight_last _⟩
    refine ⟨fun z hz hz0 => ?_, fun i a z hz hz0 h₁ h₂ => ?_⟩
    · obtain ⟨z', h₃, h₄, h₅, -⟩ := key z hz hz0
      exact ⟨z', h₃, h₄, h₅⟩
    · induction i using Fin.lastCases with
      | last =>
        obtain ⟨z', h₃, h₄, h₅, h₆⟩ := key z hz hz0
        refine ⟨z', h₃, h₄, h₅, fun i' hi' => ?_⟩
        obtain rfl := Fin.last_le_iff.1 hi'
        exact h₆
      | cast i =>
        exfalso
        have h₃ := hbtw' z hz i
        have ha : a = 0 ∨ a = Fin.last _ := by
          have h₄ := hk i
          refine a.val.eq_zero_or_pos.imp (fun h => Fin.ext h) fun h => Fin.ext ?_
          simp only [Fin.val_last]
          omega
        obtain rfl | rfl := ha
        exacts [h₂.not_gt h₃.1, h₁.not_gt h₃.2]
  let γ : StableBdryTuple (EuclideanSpace ℝ (Fin (m + 1))) E (m + 1) (m + 1) 1 k 1 :=
    ⟨(fun i => mixIntervals (I i) (I' i), fun _ => σ.graphInf ∩ GraphInf.halfSpace _ E (m + 1) 1),
      ⟨(fun i => mixIntervals (I i) (I' i), fun _ => σ.graphInf), ⟨_, fun _ => ⟨σ, hσI, rfl⟩⟩,
        fun a b hab => absurd (Subsingleton.elim a b) hab⟩, rfl, fun _ => htr, fun _ => rfl⟩
  have face (b : Fin 2) {t : ℝ} (ht : t = (b : ℕ)) {I₀ : ∀ i, IntSimplex (k i) 0}
      (hI : ∀ i, (mixIntervals (I i) (I' i)).spatial (fun _ : Fin (0 + 1) => b) = I₀ i)
      {j₀ : W → (Fin (r + 1) → ℝ) × (Fin m → ℝ)} {g₀ : W → X}
      {B₀ : ∀ w, ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (g₀ w)}
      (hj₀ : IsStructuredPlace φ o I₀ j₀ g₀ B₀)
      (hGj : ∀ w, G t (i w) = padProd (r + 1) (r + 1 + q) m (j₀ w))
      {T : EuclideanSpace ℝ (Fin (finrank ℝ (P × P))) →L[ℝ] (Fin (r + 1) → ℝ) × (Fin m → ℝ)}
      (hT : ∀ w u, T (L (i w) (mfderiv (𝓡∂ m) (𝓡∂ m) i w u)) =
        mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ)) j₀ w u)
      (hAT : ∀ x ∈ range i, ∀ u s, (⟨g₁ t x, A t x (L x u, s)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) =
          ⟨g₀ (ρ x), (B₀ (ρ x)).comp (T.toLinearMap.prodMap LinearMap.id) (L x u, s)⟩) :
      (γ.spatial fun _ : Fin (0 + 1) => b).1 = (I₀, fun _ => heightGraph I₀ j₀ g₀ B₀) := by
    subst ht
    refine Prod.ext (funext hI) (funext fun _ => ?_)
    refine preimage_map_eq_heightGraph (g := g₁)
      (A := fun t x => (A t x).comp ((L x).prodMap LinearMap.id)) hσ b hI
      (hi.mdifferentiable (by simp)) hr hbij ((hGs _).mdifferentiable (by simp))
      (hj₀.isNeat.contMDiff.mdifferentiable (by simp)) hGj (fun x => ?_) fun w u c => ?_
    · rw [hih, hv₀]
      exact hGh _ x
    · refine (hAT _ ⟨w, rfl⟩ _ c).trans ?_
      rw [hρ w]
      refine congrArg (fun v => (⟨g₀ w, B₀ w v⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) (Prod.ext (hT w u) rfl)
  exact ⟨γ, face 0 (by simp) (fun i => mixIntervals_spatial (I i) (I' i) 0) hj hG₀ hT₀
      fun x hx u s => (hAe x hx u s).1,
    face 1 (by simp) (fun i => mixIntervals_spatial (I i) (I' i) 1) hj' hG₁ hT₁
      fun x hx u s => (hAe x hx u s).2, fun z hz i => hbtw' z hz.1 i⟩

end FurtherNotions
