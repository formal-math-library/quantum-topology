/-
Equivariant intersection numbers of transverse surfaces.
-/
import Canon.Lemmas.Knot.Solvable.DoublePoints

/-!
# The equivariant intersection numbers of two transverse surfaces

Let `p : E → W` be a regular covering of oriented 4-manifolds, and let `f : F → E` and `g : G → E`
be lifts of closed oriented surfaces of `W` that meet transversely.  A common point `d` of the two
surfaces in `W` has a sign `ε_d` and a group element `g_d`, the covering transformation that sends
the point of the second lift over `d` to that of the first.  It is the class of the loop that runs
to `d` along the first surface and back along the second.  The Wall intersection number of the
classes of `f` and `g` is the sum of the `ε_d g_d`.

## Main results

* `FurtherNotions.Wall.isIntersectionNumber_sum_single`: any regular covering.
* `MixedLemmas.isEquivariantIntersectionNumber_sum_single`: infinite cyclic coverings.
-/

open AlgebraicTopology CategoryTheory Function TopManifold
open MixedLemmas (chainClass)
open scoped Manifold ContDiff LaurentPolynomial Topology

noncomputable section

variable {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {F G E W : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
  [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G]
  [IsManifold (𝓡 2) ∞ G] [CompactSpace G] [T2Space G]
  [TopologicalSpace E] [ChartedSpace H E] [IsManifold J ∞ E]
  [TopologicalSpace W] [ChartedSpace H W] [IsManifold J ∞ W]
  {oF : Manifold.Orientation (𝓡 2) F} {oG : Manifold.Orientation (𝓡 2) G}
  {oE : Manifold.Orientation J E} {oW : Manifold.Orientation J W} {p : C(E, W)}
  {f : C(F, E)} {g : C(G, E)} {o : TopManifold.Orientation (2 + 2) E}
  {a : singularChain F 2} {b : singularChain G 2} {D : Finset (F × G)}

/-- The intersection number of a surface with a translate of another one is the sum of the signs of
the common points below that belong to the translation. -/
theorem MixedLemmas.isIntersectionNumber_translate (hE : IsTopologicalManifold (2 + 2) E)
    (hpd : IsLocalDiffeomorph J J ∞ p) (hpo : oE.Preserves oW p)
    (hoE : Published3.IsTopologicalOrientation oE o) (ha : Manifold.IsFundamentalCycle oF a)
    (hb : Manifold.IsFundamentalCycle oG b) (hf : ContMDiff (𝓡 2) J ∞ f)
    (hg : ContMDiff (𝓡 2) J ∞ g) (hfi : ∀ x, J.IsInteriorPoint (f x))
    (hgi : ∀ y, J.IsInteriorPoint (g y))
    (hfg : Manifold.Transverse (𝓡 2) (𝓡 2) J (p ∘ f) (p ∘ g))
    (hD : ∀ x y, (x, y) ∈ D ↔ p (f x) = p (g y)) {τ : E ≃ₜ E} (hτ : ∀ e, p (τ e) = p e)
    [DecidablePred fun d : F × G => f d.1 = τ (g d.2)] :
    MixedLemmas.IsIntersectionNumber o (chainClass (singularChainPush 2 f a))
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (τ : C(E, E)))).hom (chainClass (singularChainPush 2 g b)))
      (∑ d ∈ D with f d.1 = τ (g d.2),
        Manifold.intersectionSign oF oG oW (p ∘ f) (p ∘ g) d.1 d.2) := by
  have hp : p ∘ (τ ∘ g) = p ∘ g := funext fun y => hτ (g y)
  have hgs : ContMDiff (𝓡 2) J ∞ (τ ∘ g) := by
    refine (hpd.contMDiff_comp_iff_left (τ.continuous.comp g.continuous)).1 ?_
    rw [hp]
    exact hpd.contMDiff.comp hg
  have hsign : ∀ x y, f x = τ (g y) → Manifold.intersectionSign oF oG oE f (τ ∘ g) x y =
      Manifold.intersectionSign oF oG oW (p ∘ f) (p ∘ g) x y := fun x y h => by
    rw [Supplements.intersectionSign_covering hpd hpo hf hgs h, hp]
  have hb0 : singularChainBoundary E 2 (singularChainPush 2 g b) = 0 := by
    rw [singularChainBoundary_singularChainPush, hb.singularChainBoundary_eq_zero, map_zero]
  have h1 := isIntersectionNumber_of_transverse (g := (τ : C(E, E)).comp g) hE hoE ha hb hf hgs hfi
    (fun y => ?_) fun x y h => ?_
  · rw [map_chainClass (τ : C(E, E)) hb0, ← singularChainPush_comp]
    rw [Manifold.intersectionNumber_eq_sum _ _ _ _ _ (D.filter fun d => f d.1 = τ (g d.2))
      fun d hd => Manifold.intersectionSign_of_ne fun h => hd ?_] at h1
    · rwa [Finset.sum_congr rfl fun d hd => (hsign d.1 d.2 (Finset.mem_filter.1 hd).2).symm]
    · exact Finset.mem_filter.2 ⟨(hD _ _).2 ((congrArg p h).trans (hτ _)), h⟩
  · have h := hgi y
    rw [(hpd _).isInteriorPoint_iff (by simp)] at h ⊢
    exact (hτ (g y)).symm ▸ h
  · refine (Manifold.surjective_sumDeriv_iff_intersectionSign_ne_zero oF oG oE (by simp) h).2 ?_
    have hW : (p ∘ f) x = (p ∘ g) y := (congrArg p h).trans (hτ _)
    exact (hsign x y h).trans_ne
      ((Manifold.surjective_sumDeriv_iff_intersectionSign_ne_zero oF oG oW (by simp) hW).1
        (hfg x y hW))

/-- **The Wall intersection number of two surfaces.**  Let `p : E → W` be the covering with the
group `N`, and let `f` and `g` be lifts of two surfaces of `W` that meet transversely, `D` being the
set of their common points.  The common point `d` has the loop `l d`, which runs from the base point
along the whisker `w` and the first surface to `d`, and back along the second surface and its
whisker `v`.  The Wall intersection number is the sum of the classes of these loops with the
signs. -/
theorem FurtherNotions.Wall.isIntersectionNumber_sum_single [PathConnectedSpace E] {e₀ : E}
    {N : Subgroup (FundamentalGroup.Concat W (p e₀))} [N.Normal]
    (hE : IsTopologicalManifold (2 + 2) E) (hp : IsNormalCovering p) (hs : Surjective p)
    (hpd : IsLocalDiffeomorph J J ∞ p) (hpo : oE.Preserves oW p)
    (hoE : Published3.IsTopologicalOrientation oE o)
    (ho : ∃ o' : TopManifold.Orientation (2 + 2) W, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N) (ha : Manifold.IsFundamentalCycle oF a)
    (hb : Manifold.IsFundamentalCycle oG b) (hf : ContMDiff (𝓡 2) J ∞ f)
    (hg : ContMDiff (𝓡 2) J ∞ g) (hfi : ∀ x, J.IsInteriorPoint (f x))
    (hgi : ∀ y, J.IsInteriorPoint (g y))
    (hfg : Manifold.Transverse (𝓡 2) (𝓡 2) J (p ∘ f) (p ∘ g))
    (hD : ∀ x y, (x, y) ∈ D ↔ p (f x) = p (g y)) {s : F} {t : G} (w : Path e₀ (f s))
    (v : Path e₀ (g t)) {l : F × G → FundamentalGroup.Concat W (p e₀)}
    (hl : ∀ d ∈ D, ∃ (α : Path s d.1) (β : Path t d.2) (h : p (f d.1) = p (g d.2)),
      l d = .mk (((w.trans (α.map f.continuous)).map p.continuous).trans
        (((v.trans (β.map g.continuous)).map p.continuous).cast rfl h).symm)) :
    FurtherNotions.Wall.IsIntersectionNumber o p N (chainClass (singularChainPush 2 f a))
      (chainClass (singularChainPush 2 g b))
      (∑ d ∈ D, .single (l d : FundamentalGroup.Concat W (p e₀) ⧸ N)
        (Manifold.intersectionSign oF oG oW (p ∘ f) (p ∘ g) d.1 d.2)) := by
  classical
  obtain ⟨φ, hφ⟩ := Supplements.exists_deckMulEquiv hp hN
  refine (Supplements.isIntersectionNumber_iff hp hs ho hN hφ).2 fun τ => ?_
  have h1 := MixedLemmas.isIntersectionNumber_translate hE hpd hpo hoE ha hb hf hg hfi hgi hfg hD
    (τ := τ.1) (congrFun τ.2)
  refine (congrArg (MixedLemmas.IsIntersectionNumber o _ _) ?_).mp h1
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨α, β, h, hα⟩ := hl d hd
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, hα]
  exact if_congr (Supplements.mk_trans_symm_eq_iff hp hφ _ _ h τ).symm rfl rfl

/-- **The equivariant intersection number of two surfaces.**  Let `p : E → W` be an infinite cyclic
covering with the generating transformation `t`, and let `f` and `g` be lifts of two surfaces of `W`
that meet transversely, `D` being the set of their common points.  Over the common point `d` the
lifts differ by the power `n d` of `t`.  The equivariant intersection number is the sum of these
powers with the signs. -/
theorem MixedLemmas.isEquivariantIntersectionNumber_sum_single {t : E ≃ₜ E}
    (hE : IsTopologicalManifold (2 + 2) E) (hp : IsInfiniteCyclicCovering p t)
    (hpd : IsLocalDiffeomorph J J ∞ p) (hpo : oE.Preserves oW p)
    (hoE : Published3.IsTopologicalOrientation oE o)
    (ho : ∃ o' : TopManifold.Orientation (2 + 2) W, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (ha : Manifold.IsFundamentalCycle oF a) (hb : Manifold.IsFundamentalCycle oG b)
    (hf : ContMDiff (𝓡 2) J ∞ f) (hg : ContMDiff (𝓡 2) J ∞ g) (hfi : ∀ x, J.IsInteriorPoint (f x))
    (hgi : ∀ y, J.IsInteriorPoint (g y))
    (hfg : Manifold.Transverse (𝓡 2) (𝓡 2) J (p ∘ f) (p ∘ g))
    (hD : ∀ x y, (x, y) ∈ D ↔ p (f x) = p (g y)) {n : F × G → ℤ}
    (hn : ∀ d ∈ D, f d.1 = (t ^ n d) (g d.2)) :
    MixedLemmas.IsEquivariantIntersectionNumber o p t (chainClass (singularChainPush 2 f a))
      (chainClass (singularChainPush 2 g b))
      (∑ d ∈ D, .single (n d) (Manifold.intersectionSign oF oG oW (p ∘ f) (p ∘ g) d.1 d.2)) := by
  classical
  refine ⟨hp, ho, fun m => ?_⟩
  have h1 := MixedLemmas.isIntersectionNumber_translate hE hpd hpo hoE ha hb hf hg hfi hgi hfg hD
    (τ := t ^ m) fun e => ((hp.2.2.2.1 _ _).2 ⟨m, rfl⟩).symm
  refine (congrArg (MixedLemmas.IsIntersectionNumber o _ _) ?_).mp h1
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => h ▸ hn d hd⟩ rfl rfl
  refine sub_eq_zero.1 (hp.2.2.2.2 (n d - m) ((t ^ m) (g d.2)) ?_)
  rw [← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel, ← hn d hd, h]

end
