/-
Flat edges under diffeomorphisms that fix a ball, and Seifert surfaces along families of
diffeomorphisms.
-/
import Canon.Lemmas.Knot.FlatEdge
import Canon.Lemmas.Knot.SeifertSurfaceFamily
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.SeifertInteriorConnected
import Canon.Lemmas.Knot.SeifertComplementConnected
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Knot.SeifertSymplecticCurves

/-!
# Flat edges and moves of a Seifert surface

* `Knot.IsFlatEdge.mono`, `Knot.IsFlatEdge.of_fixed`: a flat edge stays one in a smaller ball,
  and under a diffeomorphism that fixes the points of the ball.
* `Knot.IsSeifertState L₀ S x L F`: the link `L` is isotopic to `L₀` and `F` is a Seifert surface
  of `L` with Seifert matrix `S` in a basis of the first homology of `F` in which the vectors
  `x k` are the coordinates of the components of `L`.  It is preserved by the end of a family of
  diffeomorphisms (`Knot.IsSeifertState.move`) and by changes of parameter
  (`Knot.IsSeifertState.reparam`).
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n : ℕ}

/-- The end of a family of diffeomorphisms has positive Jacobian determinant. -/
theorem IsDiffeoFamily.det_pos
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
        (h : IsDiffeoFamily ψ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (ψ 1) x).det :=
  SmoothPerturbation.det_fderiv_pos_of_family h.1 h.2 1 x

/-- Two sets that agree on a set agree on every smaller set. -/
theorem inter_eq_inter_of_subset {α : Type*} {A B U V : Set α} (h : A ∩ U = B ∩ U)
    (hVU : V ⊆ U) : A ∩ V = B ∩ V := by
  ext x
  constructor
  · rintro ⟨hA, hV⟩
    have hx : x ∈ A ∩ U := ⟨hA, hVU hV⟩
    rw [h] at hx
    exact ⟨hx.1, hV⟩
  · rintro ⟨hB, hV⟩
    have hx : x ∈ B ∩ U := ⟨hB, hVU hV⟩
    rw [← h] at hx
    exact ⟨hx.1, hV⟩

/-- The image of a set under a bijection that fixes the points of `U` agrees with the set on
`U`. -/
theorem image_inter_eq_of_fixed
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
        {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hΦ : ∀ x ∈ U, Φ x = x) (A : Set (EuclideanSpace ℝ (Fin 3))) : Φ '' A ∩ U = A ∩ U := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have h1 : Φ (Φ x) = Φ x := hΦ _ hy
    have h2 : Φ x = x := Φ.injective h1
    rw [h2] at hy ⊢
    exact ⟨hx, hy⟩
  · rintro ⟨hy, hyU⟩
    exact ⟨⟨y, hy, hΦ y hyU⟩, hyU⟩

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {j : Fin n} {c T W : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ}

/-- A flat edge is a flat edge in every smaller ball. -/
theorem IsFlatEdge.mono (h : IsFlatEdge L F j c T W ρ) {ρ' : ℝ} (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) :
    IsFlatEdge L F j c T W ρ' where
  pos := hρ'
  norm_T := h.norm_T
  norm_W := h.norm_W
  inner_TW := h.inner_TW
  surface := inter_eq_inter_of_subset h.surface (ball_subset_ball hle)
  carrier := inter_eq_inter_of_subset h.carrier (ball_subset_ball hle)
  through := h.through

/-- A flat edge is carried to itself by a diffeomorphism that fixes the points of its ball. -/
theorem IsFlatEdge.of_fixed (h : IsFlatEdge L F j c T W ρ)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hΦ : ∀ x ∈ ball c ρ, Φ x = x) : IsFlatEdge (L.mapDiffeo Φ) (Φ '' F) j c T W ρ where
  pos := h.pos
  norm_T := h.norm_T
  norm_W := h.norm_W
  inner_TW := h.inner_TW
  surface := by rw [image_inter_eq_of_fixed hΦ, h.surface]
  carrier := by rw [Link.carrier_mapDiffeo, image_inter_eq_of_fixed hΦ, h.carrier]
  through := by
    obtain ⟨t₀, κ, hκ, h0, hd⟩ := h.through
    refine ⟨t₀, κ, hκ, ?_, ?_⟩
    · rw [Link.mapDiffeo_apply, h0]
      exact hΦ c (mem_ball_self h.pos)
    · have hcont : Continuous (L j) := (L.contDiff j).continuous
      have hnear : ∀ᶠ t in nhds t₀, L j t ∈ ball c ρ := by
        apply hcont.continuousAt.preimage_mem_nhds
        rw [h0]
        exact isOpen_ball.mem_nhds (mem_ball_self h.pos)
      have heq : (L.mapDiffeo Φ j) =ᶠ[nhds t₀] L j := hnear.mono fun t ht => hΦ _ ht
      rw [heq.deriv_eq, hd]

/-- Two freely homotopic circle maps from a homotopy of periodic paths. -/
theorem _root_.FundamentalGroup.homotopic_of_periodic {X : Type*} [TopologicalSpace X]
    {f : ℝ → ℝ → X} (hf : Continuous (Function.uncurry f))
    (hp : ∀ u, Function.Periodic (f u) (2 * Real.pi)) {c c' : C(Circle, X)}
    (hc : ∀ t, c (Circle.exp t) = f 0 t) (hc' : ∀ t, c' (Circle.exp t) = f 1 t) :
    c.Homotopic c' := by
  let g : C(ℝ × unitInterval, X) := ⟨fun q => f q.2 q.1,
    hf.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩
  obtain ⟨G, hG⟩ := exists_circleMap_of_periodic (X := C(unitInterval, X)) (f := g.curry)
    g.curry.continuous (fun t => ContinuousMap.ext fun u => hp u t)
  let H : C(unitInterval × Circle, X) := ⟨fun q => G q.2 q.1,
    continuous_eval.comp ((G.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  refine ⟨⟨H, fun z => ?_, fun z => ?_⟩⟩ <;>
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z <;>
    simp [hG, g, H, hc, hc'] <;> rfl

/-- If a map carries closed curves whose classes form a basis of the first homology to closed
curves whose classes form a basis, it keeps the coordinates of every closed curve. -/
theorem _root_.FundamentalGroup.repr_eq_of_map {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x₀ : X} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup X x₀))))
    (b' : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup Y (f x₀)))))
    (a : Fin r → C(Circle, X))
    (hb : ∀ l, ∃ g, FundamentalGroup.RepresentsLoop g (a l) ∧
      b l = Additive.ofMul (Abelianization.of g))
    (hb' : ∀ l, ∃ g, FundamentalGroup.RepresentsLoop g (f.comp (a l)) ∧
      b' l = Additive.ofMul (Abelianization.of g))
    {γ₀ : FundamentalGroup X x₀} {γ : FundamentalGroup Y (f x₀)} {d : C(Circle, Y)}
    (hγ' : FundamentalGroup.RepresentsLoop (FundamentalGroup.map f x₀ γ₀) d)
    (hγ : FundamentalGroup.RepresentsLoop γ d) (i : Fin r) :
    b'.repr (Additive.ofMul (Abelianization.of γ)) i =
      b.repr (Additive.ofMul (Abelianization.of γ₀)) i := by
  let Φ : Additive (Abelianization (FundamentalGroup X x₀)) →+
      Additive (Abelianization (FundamentalGroup Y (f x₀))) :=
    (Abelianization.map (FundamentalGroup.map f x₀)).toAdditive
  have hΦ : ∀ g, Φ (Additive.ofMul (Abelianization.of g)) = Additive.ofMul
      (Abelianization.of (FundamentalGroup.map f x₀ g)) := fun g => rfl
  have hΦb : ∀ l, Φ (b l) = b' l := fun l => by
    obtain ⟨g, hg, hbg⟩ := hb l
    obtain ⟨g', hg', hbg'⟩ := hb' l
    rw [hbg, hbg', hΦ]
    exact congrArg Additive.ofMul ((hg.map f).map_eq Abelianization.of hg')
  have hlin : (b'.repr.toLinearMap.comp Φ.toIntLinearMap) = b.repr.toLinearMap :=
    b.ext fun l => by simp [hΦb]
  rw [hγ.map_eq Abelianization.of hγ', ← hΦ]
  exact DFunLike.congr_fun (LinearMap.congr_fun hlin _) i

/-- The link `L` is isotopic to `L₀`, and `F` is a Seifert surface of `L` with closed curves
whose classes form a basis of its first homology and have the matrix `S` of linking numbers with
their push-offs, such that the vector `x k` holds the coordinates in this basis of every closed
curve of `F` that runs once along the `k`-th component of `L`. -/
def IsSeifertState (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℤ) (x : Fin n → Fin r → ℤ)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  L₀.IsotopicB L ∧ ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsSeifertMatrix.IsOrientedSurface L F ν ∧
    ∃ (x₀ : F) (a : Fin r → C(Circle, F))
      (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
        b i = Additive.ofMul (Abelianization.of g)) ∧
      IsSeifertMatrix.OfCurves ν
        (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S ∧
      ∀ (k : Fin n) (d : C(Circle, F)) (γ : FundamentalGroup F x₀),
        (∀ t : ℝ, (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L k t) →
        FundamentalGroup.RepresentsLoop γ d →
          ∀ i, b.repr (Additive.ofMul (Abelianization.of γ)) i = x k i

variable {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
  {x : Fin n → Fin r → ℤ}

/-- The matrix of a Seifert state is a matrix of the Seifert form of its surface. -/
theorem IsSeifertState.isSeifertMatrix (h : IsSeifertState L₀ S x L F) : IsSeifertMatrix L S := by
  obtain ⟨-, ν, hF, x₀, a, b, hsm, hb, hS, -⟩ := h
  exact ⟨F, ν, hF, x₀, a, b, hsm, hb, hS⟩

/-- A Seifert state is carried along by the end of a family of diffeomorphisms. -/
theorem IsSeifertState.move (h : IsSeifertState L₀ S x L F)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hψ : IsDiffeoFamily ψ) : IsSeifertState L₀ S x (L.mapDiffeo (ψ 1)) (ψ 1 '' F) := by
  obtain ⟨hiso, ν, hF, x₀, a, b, ha, hb, hS, hco⟩ := h
  refine ⟨hiso.trans (Link.isotopic_mapDiffeo_of_det_pos L (ψ 1) hψ.det_pos).symm,
    transportUnitNormal (ψ 1) ν, hF.image_of_diffeomorph_family ψ hψ.1 hψ.2, ?_⟩
  let e : F ≃ₜ ψ 1 '' F := (ψ 1).toHomeomorph.image F
  have he : ∀ p : F, (e p : EuclideanSpace ℝ (Fin 3)) = ψ 1 p := fun _ => rfl
  obtain ⟨b', hb'⟩ := FundamentalGroup.exists_basis_of_homeomorph e b a hb
  refine ⟨e x₀, fun i => (e : C(F, ψ 1 '' F)).comp (a i), b',
    fun i => (contDiff_diffeo (ψ 1)).comp (ha i), hb',
    hS.image_of_family (ψ := fun u p => ψ u p) hψ.1 (fun p => by rw [hψ.2]; rfl)
      (fun u => (ψ u).injective) (ψ 1) (fun _ => rfl) hψ.det_pos hF ha,
    fun k d γ hd hγ i => ?_⟩
  -- pull the curve back to `F`, where its coordinates are known
  have : PathConnectedSpace F := by
    obtain ⟨⟨g, hg⟩, hint, hedge, -⟩ := hF
    have : ConnectedSpace F := hg.connectedSpace
    exact pathConnectedSpace_of_surface hint hedge
  let d₀ : C(Circle, F) := (e.symm : C(ψ 1 '' F, F)).comp d
  obtain ⟨γ₀, hγ₀⟩ := FundamentalGroup.exists_representsLoop x₀ d₀
  have hd₀ : ∀ t : ℝ, (d₀ (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L k t := fun t => by
    refine (ψ 1).injective ?_
    show (e (e.symm (d (Circle.exp t))) : EuclideanSpace ℝ (Fin 3)) = ψ 1 (L k t)
    rw [e.apply_symm_apply, hd t, Link.mapDiffeo_apply]
  have hed : (e : C(F, ψ 1 '' F)).comp d₀ = d :=
    ContinuousMap.ext fun z => e.apply_symm_apply (d z)
  have := hγ₀.map (e : C(F, ψ 1 '' F))
  rw [hed] at this
  rw [FundamentalGroup.repr_eq_of_map (e : C(F, ψ 1 '' F)) b b' a hb hb' this hγ i]
  exact hco k d₀ γ₀ hd₀ hγ₀ i

/-- The surface of a Seifert state is compact. -/
theorem IsSeifertState.isCompact (h : IsSeifertState L₀ S x L F) : IsCompact F := by
  obtain ⟨-, ν, ⟨⟨g, hg⟩, -⟩, -⟩ := h
  exact isCompact_iff_compactSpace.2 hg.compactSpace

/-- Near every point of the link the surface of a Seifert state is a surface with boundary
curve the link. -/
theorem IsSeifertState.isSurfaceWithEdgeAt (h : IsSeifertState L₀ S x L F) (i : Fin n) (t : ℝ) :
    IsSurfaceWithEdgeAt F L.carrier (L i t) := by
  obtain ⟨-, ν, ⟨-, -, hedge, -⟩, -⟩ := h
  exact hedge _ (mem_iUnion.2 ⟨i, mem_range_self t⟩)

/-- The link of a Seifert state lies on its surface. -/
theorem IsSeifertState.carrier_subset (h : IsSeifertState L₀ S x L F) : L.carrier ⊆ F := by
  obtain ⟨-, ν, ⟨-, -, hedge, -⟩, -⟩ := h
  exact fun p hp => (hedge p hp).mem hp

end Knot
