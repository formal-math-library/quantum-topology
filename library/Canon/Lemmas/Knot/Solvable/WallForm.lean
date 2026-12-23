/-
The Wall form of a regular covering of a 4-manifold.
-/
import Canon.Lemmas.Knot.Solvable.PushNumber
import Canon.Lemmas.Knot.Solvable.WallNumber
import Canon.Lemmas.MixedLemmas.HalfSolvable.NumberSymmetry

/-!
# The Wall form of a regular covering of a 4-manifold

The covering transformations of a regular covering `p : E → W` form the quotient of `π₁(W)` by the
image `N` of `π₁(E)`.  If `W` is a 4-manifold and `p` preserves orientation near the points, every
two classes of degree 2 of `E` have a Wall intersection number, an element of the group ring of
`π₁(W)/N`.  These numbers are the values of a form that is biadditive, hermitian, and linear over
the group ring in the first class.

## Main results

* `Supplements.exists_deckMulEquiv`: the group of covering transformations.
* `Supplements.isIntersectionNumber_iff`: the coefficients of a Wall intersection number.
* `Supplements.exists_wallForm`: the Wall form.
-/

open AlgebraicTopology CassonGordon CategoryTheory Set TopManifold Topology
open MixedLemmas MixedLemmas.HalfSolvable

noncomputable section

namespace Supplements

/-- **The intersection form.**  On a 4-manifold the intersection numbers are the values of a
symmetric bilinear form. -/
theorem exists_intersectionForm {X : Type} [TopologicalSpace X]
    (hX : IsTopologicalManifold (2 + 2) X) (o : Orientation (2 + 2) X) :
    ∃ B : H₂ X →ₗ[ℤ] H₂ X →ₗ[ℤ] ℤ, (∀ x y, B x y = B y x) ∧
      ∀ x y m, MixedLemmas.IsIntersectionNumber o x y m ↔ m = B x y := by
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  let e := LinearEquiv.ofBijective _ (bijective_homologyMap_manifoldInterior hX 2)
  have key (x : H₂ X) : ∃ f : H₂ X →ₗ[ℤ] ℤ, ∀ y, MixedLemmas.IsIntersectionNumber o x y (f y) := by
    obtain ⟨m, x', -, K, μ, α, hx, -, hK, hμ, hμo, hcap, -⟩ :=
      exists_isIntersectionNumber hX two_pos o x 0
    exact ⟨singularCocycleEval ℤ 2 ⟨α.1, α.2.2⟩ ∘ₗ e.symm.toLinearMap, fun y =>
      ⟨x', e.symm y, K, μ, α, hx, e.apply_symm_apply y, hK, hμ, hμo, hcap, rfl⟩⟩
  choose f hf using key
  have hs (x y) : f x y = f y x := by simpa using (hf y x).symm hX two_pos (hf x y)
  exact ⟨⟨⟨f, fun _ _ => LinearMap.ext fun y => by simp [hs _ y]⟩,
    fun _ _ => LinearMap.ext fun y => by simp [hs _ y]⟩, hs,
    fun x y m => ⟨fun h => h.eq hX two_pos (hf x y), fun h => h ▸ hf x y⟩⟩

section Group

variable {E W : Type*} [TopologicalSpace E] [TopologicalSpace W] {p : C(E, W)} {e₀ : E}

/-- The loops below consecutive paths. -/
private theorem mk_mul_mk {e e' : E} (he : p e₀ = p e) (he' : p e₀ = p e') (γ : Path e₀ e)
    (δ : Path e e') (l : Path (p e₀) (p e₀)) (hl : ∀ t, l t = p (δ t)) :
    FundamentalGroup.Concat.mk ((γ.map p.continuous).cast rfl he) * .mk l =
      FundamentalGroup.Concat.mk (((γ.trans δ).map p.continuous).cast rfl he') := by
  refine congrArg FundamentalGroup.Concat.mk (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
  split_ifs
  · rfl
  · exact hl _

/-- **The covering transformations form the group `π₁(W)/N`**: a transformation is the class of the
loop below any path from the base point to its translate. -/
theorem exists_deckMulEquiv [PathConnectedSpace E] (hp : IsNormalCovering p)
    {N : Subgroup (FundamentalGroup.Concat W (p e₀))} [N.Normal]
    (hN : (FundamentalGroup.Concat.map p rfl).range = N) :
    ∃ φ : deckTransformations p ≃* FundamentalGroup.Concat W (p e₀) ⧸ N,
      ∀ τ (γ : Path e₀ (τ.1 e₀)), φ τ = FundamentalGroup.Concat.mk
        ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm) := by
  have hc := hp.isCoveringMap
  have hmem {e : E} (he : p e₀ = p e) (γ : Path e₀ e) :
      FundamentalGroup.Concat.mk ((γ.map p.continuous).cast rfl he) ∈ N ↔ e = e₀ :=
    hN ▸ FurtherNotions.Wall.mk_mem_range_iff hc he γ
  let φ : deckTransformations p → FundamentalGroup.Concat W (p e₀) ⧸ N := fun τ =>
    FundamentalGroup.Concat.mk (((PathConnectedSpace.somePath e₀ (τ.1 e₀)).map p.continuous).cast
      rfl (congrFun τ.2 e₀).symm)
  have hφ (τ : deckTransformations p) (γ : Path e₀ (τ.1 e₀)) : φ τ = FundamentalGroup.Concat.mk
      ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm) := by
    let δ := PathConnectedSpace.somePath e₀ (τ.1 e₀)
    refine QuotientGroup.eq.2 (Subgroup.Normal.mem_comm ‹_› ?_)
    exact mk_mul_mk _ rfl γ δ.symm ((δ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm).symm
      (fun _ => rfl) ▸ (hmem rfl _).2 rfl
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' φ fun τ σ => ?_)
    ⟨(injective_iff_map_eq_one _).2 fun τ h => ?_, fun g => ?_⟩, hφ⟩
  · let γ := PathConnectedSpace.somePath e₀ (τ.1 e₀)
    let δ := PathConnectedSpace.somePath e₀ (σ.1 e₀)
    rw [hφ (τ * σ) (γ.trans (δ.map τ.1.continuous))]
    exact congrArg _ (mk_mul_mk _ _ γ (δ.map τ.1.continuous) _ fun t =>
      (congrFun τ.2 (δ t)).symm).symm
  · exact Subtype.ext (Homeomorph.ext (congrFun (hc.eq_of_comp_eq τ.1.continuous continuous_id τ.2
      e₀ ((hmem _ _).1 ((QuotientGroup.eq_one_iff _).1 h)))))
  · obtain ⟨⟨⟨l⟩⟩, rfl⟩ := QuotientGroup.mk_surjective g
    let γ := hc.liftPath l e₀ l.source
    have hγ : p (γ 1) = p e₀ := (congrFun (hc.liftPath_lifts l e₀ l.source) 1).trans l.target
    obtain ⟨τ, hτ, hτe⟩ := hp.exists_deck e₀ (γ 1) hγ.symm
    refine ⟨⟨τ, hτ⟩, (hφ ⟨τ, hτ⟩ ⟨γ, hc.liftPath_zero _ _ _, hτe.symm⟩).trans ?_⟩
    exact congrArg (fun l => QuotientGroup.mk (FundamentalGroup.Concat.mk l))
      (Path.ext (hc.liftPath_lifts l e₀ l.source))

end Group

variable {E W : Type} [TopologicalSpace E] [TopologicalSpace W] {p : C(E, W)}
  {o : Orientation (2 + 2) E} {x y : H₂ E}

/-- The identity on homology. -/
private theorem push_id (x : H₂ E) : push₂ (.id E) x = x := by
  rw [push₂, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

/-- **Finitely many translates** of a class have a non-zero intersection number with a given
class. -/
theorem finite_support [T2Space W] [PathConnectedSpace E] (hE : IsTopologicalManifold (2 + 2) E)
    (hp : IsNormalCovering p) (hs : Function.Surjective p) {c : deckTransformations p → ℤ}
    (h : ∀ τ, MixedLemmas.IsIntersectionNumber o x (push₂ (τ.1 : C(E, E)) y) (c τ)) :
    c.support.Finite := by
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  obtain ⟨_, hq, hact⟩ := FurtherNotions.Wall.exists_isAddQuotientCoveringMap hp hs
    (manifoldInterior_eq_preimage (n := 2 + 2) hp.isCoveringMap.isLocalHomeomorph)
  obtain ⟨x', -, K, μ, α, hx, -, hK, hμ, hμo, hcap, -⟩ := h 1
  obtain ⟨b, hb, hby⟩ := exists_interior_chainClass_eq hE y
  let L : Set ↥(manifoldInterior (2 + 2) E) := ⋃ σ ∈ b.support, range (SingularSimplex.toMap σ)
  have hL : IsCompact L := b.support.isCompact_biUnion fun σ _ =>
    isCompact_range (SingularSimplex.toMap σ).continuous
  have hbL : b ∈ singularChainsIn _ L 2 :=
    (mem_singularChainsIn_iff b).2 fun σ hσ t => mem_iUnion₂.2 ⟨σ, hσ, mem_range_self t⟩
  refine (finite_setOf_vadd_mem hq (hK.union hL)).subset fun τ hτ => by_contra fun hτ' => hτ ?_
  let g := translate hq (Additive.ofMul τ)
  have hg : singularChainBoundary _ 2 (singularChainPush 2 g b) = 0 := by
    rw [singularChainBoundary_singularChainPush, hb, map_zero]
  refine (h τ).eq hE two_pos ⟨x', chainClass (singularChainPush 2 g b), K, μ, α, hx, ?_, hK, hμ,
    hμo, hcap, (singularCocycleEval_chainClass _ hg).trans
      (linearCombination_eq_zero_of_mem_relativeCochains α.2.1
        (singularChainPush_mem_singularChainsIn (T := Kᶜ) 2 g (fun e he heK => hτ'
          ⟨e, Or.inr he, Or.inl heK⟩) hbL))⟩
  rw [← hby, ← map_chainClass _ hb, ← map_chainClass _ hb]
  exact (push_comp_apply _ _ _).symm.trans ((congrArg (fun f => push₂ f (chainClass b))
    (ContinuousMap.ext (hact τ))).trans (push_comp_apply _ _ _))

/-- **Covering transformations preserve intersection numbers.** -/
theorem isIntersectionNumber_deck [PathConnectedSpace E] (hE : IsTopologicalManifold (2 + 2) E)
    (hW : IsTopologicalManifold (2 + 2) W) (hp : IsLocalHomeomorph p)
    (ho : ∃ o' : Orientation (2 + 2) W, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (τ : deckTransformations p) {m : ℤ} (h : MixedLemmas.IsIntersectionNumber o x y m) :
    MixedLemmas.IsIntersectionNumber o (push₂ (τ.1 : C(E, E)) x) (push₂ (τ.1 : C(E, E)) y) m := by
  have := hE.2.1
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  obtain ⟨o', ho'⟩ := ho
  obtain ⟨O, π, -, -, hπp, hP, hPo⟩ :=
    FurtherNotions.Wall.exists_pullbackOrientation two_pos hE hW hp ho'
  -- the transformation of the interior
  let g : ↥(manifoldInterior (2 + 2) E) ≃ₜ ↥(manifoldInterior (2 + 2) E) := τ.1.subtype
    (Set.ext_iff.1 (manifoldInterior_eq_preimage (n := 2 + 2) τ.1.isLocalHomeomorph))
  have hτ : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o τ.1 U := by
    refine exists_preservesOn_nhds (d := 3) (p := (τ.1 : C(E, E))) τ.1.isLocalHomeomorph hP
      (fun z e hz => ((hPo z e).1 hz).2) (π := (g : C(_, _))) (fun _ => rfl) g.isLocalHomeomorph
      fun z e hz => ((hPo z e).1 ?_).2
    rwa [(hP.pullback g.isLocalHomeomorph).eq_of_exists hP fun e => ?_] at hz
    obtain ⟨N, hN, z, -, hz⟩ := hP.exists_nhds e
    have he := hz e (mem_of_mem_nhds hN)
    exact ⟨z, ⟨univ, isOpen_univ, mem_univ e, g.injective.injOn, z,
      (mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _, .refl _ _,
      mapsOrientation_pullbackOrientation_of_comp_eq g.injective g.isOpenMap
        (fun e => Subtype.ext (by rw [hπp, hπp]; exact congrFun τ.2 e)) z e he⟩, he⟩
  -- a homeomorphism is a covering without transformations
  let _ : Unique (deckTransformations τ.1) := ⟨⟨1⟩, fun σ =>
    Subtype.ext (Homeomorph.ext fun e => τ.1.injective (congrFun σ.2 e))⟩
  have key := FurtherNotions.Wall.isIntersectionNumber_push_finsum hE hE (p := (τ.1 : C(E, E)))
    ⟨τ.1.isCoveringMap, fun e e' he => ⟨1, one_mem _, τ.1.injective he⟩⟩ τ.1.surjective hτ
    (x := x) (y := y) (c := fun _ => m) fun σ => by
      rw [Unique.eq_default σ]
      refine (congrArg (MixedLemmas.IsIntersectionNumber o x · m) ?_).mpr h
      exact push_id y
  rwa [finsum_unique] at key

variable {e₀ : E} {N : Subgroup (FundamentalGroup.Concat W (p e₀))} [N.Normal]

/-- **The coefficients of a Wall intersection number**, for an isomorphism of the group of covering
transformations to `π₁(W)/N` that sends a transformation to the loop below a path from the base
point to its translate. -/
theorem isIntersectionNumber_iff [PathConnectedSpace E] (hp : IsNormalCovering p)
    (hs : Function.Surjective p)
    (ho : ∃ o' : Orientation (2 + 2) W, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N)
    {φ : deckTransformations p ≃* FundamentalGroup.Concat W (p e₀) ⧸ N}
    (hφ : ∀ τ (γ : Path e₀ (τ.1 e₀)), φ τ = FundamentalGroup.Concat.mk
      ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm))
    {f : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N)} :
    FurtherNotions.Wall.IsIntersectionNumber o p N x y f ↔ ∀ τ : deckTransformations p,
      MixedLemmas.IsIntersectionNumber o x (push₂ (τ.1 : C(E, E)) y) (f.coeff (φ τ)) := by
  refine ⟨fun h τ => ?_, fun h => ⟨hp, hs, ‹_›, ho, hN, fun τ γ => hφ τ γ ▸ h τ⟩⟩
  rw [hφ τ (PathConnectedSpace.somePath _ _)]
  exact h.2.2.2.2.2 τ _

/-- **The Wall form.**  The Wall intersection numbers of a regular covering of a 4-manifold are the
values of a form that is biadditive and hermitian.  A covering transformation of the first class
multiplies the value by its group element. -/
theorem exists_wallForm [PathConnectedSpace E] (hE : IsTopologicalManifold (2 + 2) E)
    (hW : IsTopologicalManifold (2 + 2) W) (hp : IsNormalCovering p) (hs : Function.Surjective p)
    (ho : ∃ o' : Orientation (2 + 2) W, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N) :
    ∃ Λ : H₂ E →+ H₂ E →+ MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N),
      (∀ x y f, FurtherNotions.Wall.IsIntersectionNumber o p N x y f ↔ f = Λ x y) ∧
      (∀ x y a, (Λ y x).coeff a = (Λ x y).coeff a⁻¹) ∧
      ∀ (τ : deckTransformations p) (γ : Path e₀ (τ.1 e₀)) x y,
        Λ (push₂ (τ.1 : C(E, E)) x) y = .single (FundamentalGroup.Concat.mk
          ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm) : _ ⧸ N) 1 * Λ x y := by
  have := hW.2.1
  obtain ⟨B, hB, hB'⟩ := exists_intersectionForm hE o
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  have h0 {x y f} := isIntersectionNumber_iff (x := x) (y := y) (f := f) hp hs ho hN hφ
  have hcomp (τ σ : deckTransformations p) (z : H₂ E) : push₂ (τ.1 : C(E, E))
      (push₂ (σ.1 : C(E, E)) z) = push₂ ((τ * σ).1 : C(E, E)) z := (push_comp_apply _ _ _).symm
  have hinv (τ : deckTransformations p) (x y) :
      B (push₂ (τ.1 : C(E, E)) x) (push₂ (τ.1 : C(E, E)) y) = B x y :=
    ((hB' _ _ _).1 (isIntersectionNumber_deck hE hW hp.isCoveringMap.isLocalHomeomorph ho τ
      ((hB' x y _).2 rfl))).symm
  have hfin (x y : H₂ E) :
      (Function.support fun a => B x (push₂ ((φ.symm a).1 : C(E, E)) y)).Finite :=
    (finite_support hE hp hs (c := fun τ => B x (push₂ (τ.1 : C(E, E)) y)) fun τ =>
      (hB' _ _ _).2 rfl).preimage (f := φ.symm) φ.symm.injective.injOn
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : H₂ E → H₂ E → MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N),
      ∀ x y (τ : deckTransformations p),
        (Λ x y).coeff (φ τ) = B x (push₂ (τ.1 : C(E, E)) y) :=
    ⟨fun x y => .ofCoeff (.ofSupportFinite _ (hfin x y)), fun x y τ => by
      show B x (push₂ ((φ.symm (φ τ)).1 : C(E, E)) y) = _
      rw [φ.symm_apply_apply]⟩
  have hext {f g : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N)}
      (h : ∀ τ, f.coeff (φ τ) = g.coeff (φ τ)) : f = g := by
    ext a
    obtain ⟨τ, rfl⟩ := φ.surjective a
    exact h τ
  have hadd (x y y') : Λ x (y + y') = Λ x y + Λ x y' := hext fun τ => by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hΛ, hΛ, hΛ, map_add, map_add]
  have hadd' (x x' y) : Λ (x + x') y = Λ x y + Λ x' y := hext fun τ => by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hΛ, hΛ, hΛ, map_add, LinearMap.add_apply]
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (Λ x) (hadd x))
    fun x x' => AddMonoidHom.ext (hadd' x x'), fun x y f => ?_, fun x y a => ?_, fun τ γ x y => ?_⟩
  · show _ ↔ f = Λ x y
    refine ⟨fun h => hext fun τ => ?_, fun h => h ▸ h0.2 fun τ => (hB' _ _ _).2 (hΛ x y τ)⟩
    rw [hΛ]
    exact (hB' _ _ _).1 (h0.1 h τ)
  · show (Λ y x).coeff a = (Λ x y).coeff a⁻¹
    obtain ⟨τ, rfl⟩ := φ.surjective a
    have h1 : push₂ (τ⁻¹.1 : C(E, E)) (push₂ (τ.1 : C(E, E)) x) = x := by
      rw [hcomp, inv_mul_cancel]
      exact push_id x
    rw [← map_inv, hΛ, hΛ, hB, ← hinv τ⁻¹, h1]
  · show Λ (push₂ (τ.1 : C(E, E)) x) y = _ * Λ x y
    refine hext fun σ => ?_
    have h1 : push₂ (τ.1 : C(E, E)) (push₂ ((τ⁻¹ * σ).1 : C(E, E)) y) =
        push₂ (σ.1 : C(E, E)) y := by
      rw [hcomp, mul_inv_cancel_left]
    rw [← hφ, MonoidAlgebra.coeff_single_mul_apply, one_mul, ← map_inv, ← map_mul, hΛ, hΛ,
      ← hinv τ x (push₂ ((τ⁻¹ * σ).1 : C(E, E)) y), h1]

end Supplements
