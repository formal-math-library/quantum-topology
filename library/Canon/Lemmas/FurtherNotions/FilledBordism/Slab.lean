import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Checks.HigherBord.ClosedDouble
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabBasis

/-!
# The product of a manifold with boundary with an interval as a bordism with coloured boundary

## Main definitions and results

* `FurtherNotions.IsSlab`: a bordism with coloured boundary is a compact manifold with boundary times an
  open interval in the last direction.
* `FurtherNotions.exists_isSlab`: every compact oriented manifold with boundary gives such a bordism.
-/

open Bundle Module Set Topology Filter CategoryTheory Opposite Simplicial HigherBord BordismB
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherNotions

section Slab

variable {n : ℕ} {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {W : Type} [TopologicalSpace W]

/-- The graph `G` of a bordism with coloured boundary is that of the manifold with boundary `W`,
embedded by `u` in the half-space with its boundary in the hyperplane, times the open interval from
`a` to `b` in the last direction.  The structure sends every positive basis with an orthonormal
image to a frame of the classifying pair, where a vector along which the last coordinate decreases,
followed by a positive basis of `W`, is positive. -/
structure IsSlab [NeZero n] [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]
    (φ : Q → OrthonormalFrameB (n + 1) E)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0))
    (o : Manifold.Orientation (𝓡∂ n) W) {r : ℕ} (u : W → Fin r → ℝ) (a b : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) ∞ u
  injective : Function.Injective u
  injective_mfderiv x : Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) u x)
  nonneg x : 0 ≤ extendZero r (u x) 0
  isBoundaryPoint_iff x : (𝓡∂ n).IsBoundaryPoint x ↔ extendZero r (u x) 0 = 0
  exists_mfderiv_ne_zero x : (𝓡∂ n).IsBoundaryPoint x →
    ∃ v, extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) u x v) 0 ≠ 0
  support_eq : GraphInf.support (EuclideanSpace ℝ (Fin (n + 1))) E G =
    (fun z : ℝ × W => Total.toInf ((slabMap n u z).1, (slabMap n u z).2,
      ExtSimplex.vertex 0)) '' (Ioo a b ×ˢ univ)
  exists_frame (z : ℝ × W) : z.1 ∈ Ioo a b →
    ∀ b : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡∂ n)) z),
    (b.reindex (finCongr (finrank_real_prod_euclideanSpace n).symm)).orientation =
      ((-Manifold.lineOrientation).prod o).toFun z →
    Orthonormal ℝ (fun i => euclid r (n + 1) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ n))
      𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (slabMap n u) z (b i))) →
    ∃ q : Q, ∀ i, ((Total.toInf ((slabMap n u z).1, (slabMap n u z).2,
        ExtSimplex.vertex 0), extendZeroProd r (n + 1) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ n))
          𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (slabMap n u) z (b i))),
        (⟨(φ q).proj, (φ q).basis i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) ∈ G

/-- At every point of a slab the direction in which the last coordinate decreases, followed by a
positive basis of the manifold, is a frame. -/
theorem IsSlab.exists_frame_cons [NeZero n] [ChartedSpace (EuclideanHalfSpace n) W]
    [IsManifold (𝓡∂ n) ∞ W] {φ : Q → OrthonormalFrameB (n + 1) E}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0)}
    {o : Manifold.Orientation (𝓡∂ n) W} {r : ℕ} {u : W → Fin r → ℝ} {a b : ℝ}
    (h : IsSlab φ G o u a b) {c : ℝ} (hc : c ∈ Ioo a b) (x : W) :
    ∃ e : Basis (Fin n) ℝ (TangentSpace (𝓡∂ n) x),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x ∧
      ∃ q : Q, ∀ i, ((Total.toInf (u x, Pi.single (Fin.last n) c, ExtSimplex.vertex 0),
        Fin.cons (α := fun _ => (ℕ → ℝ) × (Fin (n + 1) → ℝ)) (0, Pi.single (Fin.last n) (-1))
          (fun k => (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) u x (e k)), 0)) i),
        (⟨(φ q).proj, (φ q).basis i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) ∈ G := by
  obtain ⟨e, he, horth⟩ :=
    exists_orthonormal_orientation_eq o h.contMDiff h.injective_mfderiv (n + 1) x
  obtain ⟨B, hB, hB0, hBs⟩ := exists_basis_cons o (c, x) e he
  obtain ⟨q, hq⟩ := h.exists_frame (c, x) hc B hB
    (orthonormal_slabMap (z := (c, x)) (b := e) h.contMDiff horth hB0 hBs)
  refine ⟨e, he, q, fun i => (congrArg (fun v : (ℕ → ℝ) × (Fin (n + 1) → ℝ) =>
    ((Total.toInf (u x, Pi.single (Fin.last n) c, ExtSimplex.vertex 0), v),
      (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) ∈ G)
      ?_).mp (hq i)⟩
  rw [mfderiv_slabMap h.contMDiff]
  induction i using Fin.cases with
  | zero =>
    refine (congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin n) => extendZeroProd r (n + 1)
      (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) u x w.2, Pi.single (Fin.last n) w.1)) hB0).trans
        (Prod.ext ?_ rfl)
    exact (congrArg (extendZero r) (map_zero _)).trans (extendZero_zero r)
  | succ k =>
    exact (congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin n) => extendZeroProd r (n + 1)
      (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) u x w.2, Pi.single (Fin.last n) w.1)) (hBs k)).trans
        (Prod.ext rfl (Pi.single_zero _))

/-- The part of a slab over a smaller open interval is a slab. -/
theorem IsSlab.mono [NeZero n] [ChartedSpace (EuclideanHalfSpace n) W]
    [IsManifold (𝓡∂ n) ∞ W] {φ : Q → OrthonormalFrameB (n + 1) E}
    {G G' : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0)}
    {o : Manifold.Orientation (𝓡∂ n) W} {r : ℕ} {u : W → Fin r → ℝ} {a b a' b' : ℝ}
    (h : IsSlab φ G o u a b) (ha : a ≤ a') (hb : b' ≤ b) (hG : G' ⊆ G)
    (hG' : ∀ z ∈ G, z ∈ G' ↔ z.1.1.2.1 (Fin.last n) ∈ Ioo a' b') : IsSlab φ G' o u a' b' where
  contMDiff := h.contMDiff
  injective := h.injective
  injective_mfderiv := h.injective_mfderiv
  nonneg := h.nonneg
  isBoundaryPoint_iff := h.isBoundaryPoint_iff
  exists_mfderiv_ne_zero := h.exists_mfderiv_ne_zero
  support_eq := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxz⟩ := h.support_eq.subset ⟨z, hG hz, rfl⟩
      refine ⟨x, ⟨?_, mem_univ _⟩, hxz⟩
      have h1 := (hG' z (hG hz)).1 hz
      have h2 : x.1 = z.1.1.2.1 (Fin.last n) :=
        (Pi.single_eq_same (M := fun _ => ℝ) (Fin.last n) x.1).symm.trans
          (congrArg (fun y : TotalInf (n + 1) 0 => y.2.1 (Fin.last n)) hxz)
      exact h2 ▸ h1
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := h.support_eq.ge
        ⟨x, ⟨⟨ha.trans_lt hx.1.1, hx.1.2.trans_le hb⟩, mem_univ _⟩, rfl⟩
      refine ⟨z, (hG' z hz).2 ?_, hzx⟩
      have h2 : x.1 = z.1.1.2.1 (Fin.last n) :=
        (Pi.single_eq_same (M := fun _ => ℝ) (Fin.last n) x.1).symm.trans
          (congrArg (fun y : TotalInf (n + 1) 0 => y.2.1 (Fin.last n)) hzx.symm)
      exact h2 ▸ hx.1
  exists_frame z hz B hB horth := by
    obtain ⟨q, hq⟩ := h.exists_frame z ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩ B hB horth
    refine ⟨q, fun i => (hG' _ (hq i)).2 ?_⟩
    exact (congrArg (· ∈ Ioo a' b')
      (Pi.single_eq_same (M := fun _ => ℝ) (Fin.last n) z.1)).mpr hz

end Slab

section Existence

variable {m : ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup (m + 1 + 1)) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1 + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1 + 1))) E] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle (m + 1 + 1) E).TotalSpace}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
  {K : Fin (m + 1 + 1) → SimplexCategory}
  {N : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}
  {i : W → N.carrier} {h : N.carrier → ℝ} {r : ℕ} {e : N.carrier → EuclideanSpace ℝ (Fin r)}

omit [T2Space W] [CompactSpace W] in
/-- A manifold `W` that is the half `0 ≤ h` of a closed manifold `N` gives a structured bordism on
`N` times an interval whose part in the half-space is `W` times the interval.  The free coordinates
but the first are those of a given embedding of `N`. -/
theorem exists_strSimplex_isSlab
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (m + 1 + 1) :
      Matrix.rotationGroup (m + 1 + 1) →* Matrix.orthogonalGroup (Fin (m + 1 + 1)) ℝ) pr φ)
    {o : Manifold.Orientation (𝓡∂ (m + 1)) W} (hi : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ i)
    (hii : Function.Injective i) (hio : o.Preserves N.orientation i)
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h) (hri : range i = {x | 0 ≤ h x})
    (hbd : ∀ w, (𝓡∂ (m + 1)).IsBoundaryPoint w ↔ h (i w) = 0)
    (hdh : ∀ x, h x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h x ≠ 0)
    (he : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ e) (hemb : Function.Injective e)
    (hde : ∀ x, Function.Injective
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) e x))
    (I : ∀ i, IntSimplex (K i).len 0)
    (hI : ∀ i : Fin (m + 1), (I i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (I i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0))
    (hcut : ∀ (i : Fin (m + 1)) t, (I i.castSucc).a t (ExtSimplex.vertex 0) ≤ 0 →
      ¬0 ≤ (I i.castSucc).b t (ExtSimplex.vertex 0))
    (ha : ∀ s, (I (Fin.last (m + 1))).a 0 s = 0)
    (hb : ∀ s, (I (Fin.last (m + 1))).b (Fin.last _) s = 1) :
    ∃ (σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1 + 1))) E (r + 1) (m + 1 + 1) (m + 1 + 1)
        (fun i => (K i).len) 0) (u : W → Fin (r + 1) → ℝ),
      σ.I = I ∧ GraphInf.IsTransverse I σ.graphInf ∧
        (∀ z ∈ σ.graphInf, ∃ x, ∀ k : Fin r, z.1.1.1 (k + 1) = e x k) ∧
          IsSlab φ (σ.graphInf ∩ GraphInf.halfSpace _ E (m + 1 + 1) 0) o u 0 1 := by
  -- the embedding of the double, with the height as first coordinate
  let Λ : ℝ × EuclideanSpace ℝ (Fin r) →L[ℝ] Fin (r + 1) → ℝ :=
    ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin r)))
      fun k => (EuclideanSpace.proj k).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin r))))
  let v : N.carrier → Fin (r + 1) → ℝ := fun x => Λ (h x, e x)
  have hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin (r + 1) → ℝ) ∞ v :=
    Λ.contMDiff.comp (hh.prodMk_space he)
  have h0 : ∀ w : Fin (r + 1) → ℝ, extendZero (r + 1) w 0 = w 0 := fun w =>
    dif_pos (Nat.succ_pos r)
  have hinj : Function.Injective v := fun x y hxy => hemb (by
    ext k
    exact congrFun hxy k.succ)
  have hL : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : (Fin (r + 1) → ℝ) →L[ℝ] F)
      (x : N.carrier) (w : TangentSpace (𝓡∂ (m + 1)) x),
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, F) (L ∘ v) x w =
        L (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin (r + 1) → ℝ) v x w) := by
    intro F _ _ L x w
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hv.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, L.fderiv]
    rfl
  have hd : ∀ x, Function.Injective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin (r + 1) → ℝ) v x) := by
    intro x w w' hww'
    have h1 := hL ((EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin r => ContinuousLinearMap.proj k.succ)) x
    exact hde x ((h1 w).trans ((congrArg _ hww').trans (h1 w').symm))
  have hd0 : ∀ x w, extendZero (r + 1) (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin (r + 1) → ℝ) v x w) 0 =
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h x w := fun x w =>
    (h0 _).trans (hL (ContinuousLinearMap.proj 0) x w).symm
  -- the structured bordism on the double times the interval
  obtain ⟨σ, hσI, hσM, hσ⟩ := exists_strSimplex_slab hφ N.orientation hv hinj hd I hI hcut ha hb
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin (m + 1 + 1))) E σ.graphInf =
      (fun z : ℝ × N.carrier => Total.toInf ((slabMap (m + 1) v z).1, (slabMap (m + 1) v z).2,
        ExtSimplex.vertex 0)) '' (Ioo 0 1 ×ˢ univ) := by
    rw [GraphInf.support, σ.image_graphInf, hσM, image_image]
  -- the vector that crosses the hyperplane
  have hkey : ∀ z ∈ σ.graphInf, z.1.1.1 0 = 0 →
      ∃ z' ∈ σ.graphInf, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 ∧ ∀ i', z'.1.2.2 i' = 0 := by
    intro z hz hz0
    obtain ⟨y, hy, hyz⟩ := hsupp.subset ⟨z, hz, rfl⟩
    have hy0 : h y.2 = 0 := (h0 (v y.2)).symm.trans
      ((congrArg (fun t : TotalInf (m + 1 + 1) 0 => t.1 0) hyz).trans hz0)
    obtain ⟨b, hb, horth⟩ := exists_orthonormal_orientation_eq N.orientation hv hd (m + 1 + 1) y.2
    obtain ⟨B, hB, hB0, hBs⟩ := exists_basis_cons N.orientation y b hb
    obtain ⟨k, hk⟩ : ∃ k, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h y.2 (b k) ≠ 0 := by
      by_contra! hall
      exact hdh y.2 hy0 (ContinuousLinearMap.coe_injective (b.ext hall))
    obtain ⟨q, hq⟩ := hσ y hy.1 B hB (orthonormal_slabMap hv horth hB0 hBs)
    have hder := (mfderiv_slabMap (n := m + 1) hv y (B k.succ)).trans
      (congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin (m + 1)) =>
        ((mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin (r + 1) → ℝ) v y.2 w.2 : Fin (r + 1) → ℝ),
          (Pi.single (Fin.last (m + 1)) w.1 : Fin (m + 1 + 1) → ℝ))) (hBs k))
    refine ⟨_, hq k.succ, hyz, fun h1 => hk ?_, fun i' => ?_⟩
    · exact (hd0 y.2 (b k)).symm.trans ((congrArg
        (fun w : (Fin (r + 1) → ℝ) × (Fin (m + 1 + 1) → ℝ) => extendZero (r + 1) w.1 0)
          hder).symm.trans h1)
    · exact (congrArg (fun w : (Fin (r + 1) → ℝ) × (Fin (m + 1 + 1) → ℝ) => w.2 i') hder).trans
        (congrFun (Pi.single_zero (M := fun _ => ℝ) (Fin.last (m + 1))) i')
  have htr : GraphInf.IsTransverse I σ.graphInf :=
    ⟨fun z hz hz0 => let ⟨z', h1, h2, h3, _⟩ := hkey z hz hz0; ⟨z', h1, h2, h3⟩,
      fun _ _ z hz hz0 _ _ => let ⟨z', h1, h2, h3, h4⟩ := hkey z hz hz0
        ⟨z', h1, h2, h3, fun i' _ => h4 i'⟩⟩
  have hvi : ∀ w a, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin (r + 1) → ℝ) (v ∘ i) w a =
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin (r + 1) → ℝ) v (i w)
        (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) i w a) := fun w a => by
    rw [mfderiv_comp w (hv.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))]
    rfl
  refine ⟨σ, v ∘ i, hσI, htr, fun z hz => ?_, hv.comp hi, hinj.comp hii, fun w a a' haa' => ?_,
    fun w => ?_, fun w => ?_, fun w hw => ?_, ?_, fun z hz B hB horth => ?_⟩
  · obtain ⟨y, -, hy⟩ := hsupp.subset ⟨z, hz, rfl⟩
    refine ⟨y.2, fun k => ?_⟩
    have h1 := congrArg (fun t : TotalInf (m + 1 + 1) 0 => t.1 (k + 1)) hy
    exact h1.symm.trans (dif_pos (Nat.succ_lt_succ k.2))
  · obtain ⟨A, hA, -⟩ := hio w
    refine A.injective ((hA a).trans ((hd (i w) ?_).trans (hA a').symm))
    exact (hvi w a).symm.trans (haa'.trans (hvi w a'))
  · exact (hri.subset (mem_range_self w)).trans_eq (h0 (v (i w))).symm
  · exact (hbd w).trans (congrArg (· = 0) (h0 (v (i w)))).symm.to_iff
  · obtain ⟨A, hA, -⟩ := hio w
    obtain ⟨a, ha⟩ : ∃ a, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h (i w) a ≠ 0 := by
      by_contra! hall
      exact hdh (i w) ((hbd w).1 hw) (ContinuousLinearMap.ext hall)
    refine ⟨A.symm a, fun h1 => ha ((hd0 (i w) a).symm.trans (Eq.trans ?_ h1))⟩
    rw [hvi, ← hA, A.apply_symm_apply]
  · ext y
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      obtain ⟨x, hx, hxz⟩ := hsupp.subset ⟨z, hz, rfl⟩
      obtain ⟨w, hw⟩ : x.2 ∈ range i := hri.ge (hz0.trans_eq
        ((congrArg (fun t : TotalInf (m + 1 + 1) 0 => t.1 0) hxz).symm.trans (h0 (v x.2))))
      refine ⟨(x.1, w), ⟨hx.1, mem_univ _⟩, Eq.trans ?_ hxz⟩
      change Total.toInf (v (i w), Pi.single (Fin.last (m + 1)) x.1, ExtSimplex.vertex 0) = _
      rw [hw]
      rfl
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hsupp.ge ⟨(x.1, i x.2), ⟨hx.1, mem_univ _⟩, rfl⟩
      refine ⟨z, ⟨hz, ?_⟩, hzx⟩
      exact (hri.subset (mem_range_self x.2)).trans_eq ((h0 (v (i x.2))).symm.trans
        (congrArg (fun t : TotalInf (m + 1 + 1) 0 => t.1 0) hzx).symm)
  · obtain ⟨A, hA, hAo⟩ := hio z.2
    have hA' : Orientation.map _ A (o.toFun z.2) = N.orientation.toFun (i z.2) :=
      (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
    let A₀ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := A
    let B₀ : Basis (Fin (m + 1 + 1)) ℝ (ℝ × EuclideanSpace ℝ (Fin (m + 1))) := B
    let P := (LinearEquiv.refl ℝ ℝ).prodCongr A₀
    have hder : ∀ k, mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)))
        𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1 + 1) → ℝ)) (slabMap (m + 1) v) (z.1, i z.2)
          (B₀.map P k) = mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)))
        𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1 + 1) → ℝ)) (slabMap (m + 1) (v ∘ i)) z (B k) := by
      intro k
      refine (mfderiv_slabMap hv _ _).trans (Eq.trans ?_ (mfderiv_slabMap (hv.comp hi) _ _).symm)
      refine Prod.ext ?_ rfl
      exact (congrArg _ (hA (B₀ k).2)).trans (hvi z.2 (B₀ k).2).symm
    obtain ⟨q, hq⟩ := hσ (z.1, i z.2) hz (B₀.map P)
      ((Basis.orientation_map
        (B₀.reindex (finCongr (finrank_real_prod_euclideanSpace (m + 1)).symm)) P).trans
        ((congrArg (Orientation.map _ P) hB).trans ((Orientation.map_prodCongr_prod _ A₀ _ _).trans
          (congrArg₂ Orientation.prod (by rw [Orientation.map_refl]; rfl) hA'))))
      ((congrArg (Orthonormal ℝ) (funext fun k => congrArg (euclid (r + 1) (m + 1 + 1))
        (hder k))).mpr horth)
    refine ⟨q, fun k => ⟨(congrArg (fun w => ((Total.toInf ((slabMap (m + 1) v (z.1, i z.2)).1,
      (slabMap (m + 1) v (z.1, i z.2)).2, ExtSimplex.vertex 0),
      extendZeroProd (r + 1) (m + 1 + 1) w),
        (⟨(φ q).proj, (φ q).basis k⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) E)) ∈
          σ.graphInf) (hder k)).mp (hq k), ?_⟩⟩
    exact (hri.subset (mem_range_self z.2)).trans_eq (h0 (v (i z.2))).symm

/-- The statement below for the dimension `m + 1`. -/
private theorem exists_isSlab_succ
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (m + 1 + 1) :
      Matrix.rotationGroup (m + 1 + 1) →* Matrix.orthogonalGroup (Fin (m + 1 + 1)) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ (m + 1)) W) (I : ∀ i, IntSimplex (K i).len 0)
    (hI : ∀ i : Fin (m + 1), (I i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (I i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0))
    (hcut : ∀ (i : Fin (m + 1)) t, (I i.castSucc).a t (ExtSimplex.vertex 0) ≤ 0 →
      ¬0 ≤ (I i.castSucc).b t (ExtSimplex.vertex 0))
    (ha : ∀ s, (I (Fin.last (m + 1))).a 0 s = 0)
    (hb : ∀ s, (I (Fin.last (m + 1))).b (Fin.last _) s = 1) :
    ∃ (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (m + 1 + 1))) E (m + 1 + 1)
        (m + 1 + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (r : ℕ) (u : W → Fin r → ℝ),
      p.1.1 = I ∧ IsSlab φ (p.1.2 0) o u 0 1 := by
  obtain ⟨N, i, h, hi, hii, hio, hh, hri, hbd, hdh⟩ := Checks.BoundedManifold.exists_closed_half o
  obtain ⟨r, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (m + 1))
    (M := N.carrier)
  obtain ⟨σ, u, hσ, htr, -, hu⟩ := exists_strSimplex_isSlab hφ hi hii hio hh hri hbd hdh he
    hemb.injective hde I hI hcut ha hb
  let q : StableStrTuple (EuclideanSpace ℝ (Fin (m + 1 + 1))) E (m + 1 + 1) (m + 1 + 1) 1
      (fun i => (K i).len) 0 :=
    ⟨(I, fun _ => σ.graphInf), ⟨r + 1, fun _ => ⟨σ, hσ, rfl⟩⟩,
      fun β β' hβ => absurd (Subsingleton.elim (α := Fin 1) β β') hβ⟩
  exact ⟨⟨(I, fun _ => σ.graphInf ∩ GraphInf.halfSpace _ E (m + 1 + 1) 0), q, rfl, fun _ => htr,
    fun _ => rfl⟩, r + 1, u, rfl, hu⟩

end Existence

section Statement

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup (n + 1)) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1))) E] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle (n + 1) E).TotalSpace}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]
  {K : Fin (n + 1) → SimplexCategory}

/-- **Every compact oriented manifold with boundary times an interval is a bordism with coloured
boundary**, for every choice of intervals in the last direction that reach from `0` to `1` and of
intervals around `0` in the other directions. -/
theorem exists_isSlab
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (n + 1) :
      Matrix.rotationGroup (n + 1) →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ n) W) (I : ∀ i, IntSimplex (K i).len 0)
    (hI : ∀ i : Fin n, (I i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (I i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0))
    (hcut : ∀ (i : Fin n) t, (I i.castSucc).a t (ExtSimplex.vertex 0) ≤ 0 →
      ¬0 ≤ (I i.castSucc).b t (ExtSimplex.vertex 0))
    (ha : ∀ s, (I (Fin.last n)).a 0 s = 0)
    (hb : ∀ s, (I (Fin.last n)).b (Fin.last _) s = 1) :
    ∃ (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj
        (1 : ℕ)).obj (op K)) _⦋0⦌) (r : ℕ) (u : W → Fin r → ℝ),
      p.1.1 = I ∧ IsSlab φ (p.1.2 0) o u 0 1 := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact exists_isSlab_succ hφ o I hI hcut ha hb

end Statement

end FurtherNotions
