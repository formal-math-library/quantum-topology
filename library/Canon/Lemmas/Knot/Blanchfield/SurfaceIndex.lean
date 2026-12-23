/-
The lifted chains of a Seifert surface and their intersection numbers.
-/
import Canon.Lemmas.Knot.Blanchfield.DeckTranslate
import Canon.Lemmas.Knot.Blanchfield.Sheet
import Canon.Lemmas.Knot.Blanchfield.SheetIndex
import Canon.Lemmas.Knot.Blanchfield.SurfaceData
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The lifted chains of a Seifert surface

Let `F` be a Seifert surface with Seifert matrix `S` of a knot `k` of `ℝ³`, carried to the knot
`K` by a chart `ι` of the sphere, and let `E` be the covering of the linking number.  The curves
dual to the basis lift to closed curves `β l` of a sheet; the push-offs of the basis give
2-chains `c j` with boundaries `∑ₗ Pₗⱼ β l` for `P = T S - Sᵀ`.  For small parallel copies `α i`
of the `β i` there are integers `M i l` such that the intersection number of `α i` with the
translate `tⁿ c j` is `-(δ - M S) i j` for `n = -1`, `(δ - M Sᵀ) i j` for `n = 0` and `0` otherwise.

## Main results

* `Knot.exists_translate_disjoint`: small translations make finitely many curves disjoint.
* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_parallel_index`: the numbers in the chart.
* `Knot.IsLinkingNumberCovering.exists_lifted_chains_index`: the chains and the numbers.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set Filter LaurentPolynomial
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- Finitely many smooth curves off a closed set have a small translation along which they stay
off the set and at whose end they miss all of the curves. -/
theorem exists_translate_disjoint {r : ℕ} (e : Fin r → C(Circle, EuclideanSpace ℝ (Fin 3)))
    (he : ∀ i, ContDiff ℝ 1 fun t : ℝ => e i (Circle.exp t))
    {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : IsClosed N) (heN : ∀ i z, e i z ∉ N) :
    ∃ v, (∀ i l z z', e i z + v ≠ e l z') ∧ ∀ i (s : unitInterval) z, e i z + (s : ℝ) • v ∉ N := by
  let f : Fin r × Fin r → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun il x =>
    e il.2 (Circle.exp x.2) - e il.1 (Circle.exp x.1)
  have hf : ∀ il, ContDiff ℝ 1 (f il) := fun il =>
    ((he il.2).comp contDiff_snd).sub ((he il.1).comp contDiff_fst)
  have hdense : Dense (⋃ il, range (f il))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun il => (hf il).dimH_range_le) ?_
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_iUnion fun i => isCompact_range (e i).continuous)
    |>.exists_cthickening_subset_open hN.isOpen_compl (iUnion_subset fun i =>
      range_subset_iff.2 (heN i))
  obtain ⟨v, hv, hvd⟩ := hdense.exists_mem_open isOpen_ball
    (⟨(0 : EuclideanSpace ℝ (Fin 3)), mem_ball_self hδ⟩)
  refine ⟨v, fun i l z z' hzz' => hv ?_, fun i s z => hsub ?_⟩
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    obtain ⟨y, rfl⟩ := Circle.exp_surjective z'
    refine mem_iUnion.2 ⟨(i, l), (x, y), ?_⟩
    simp [f, ← hzz']
  · refine mem_cthickening_of_dist_le _ (e i z) _ _ (mem_iUnion.2 ⟨i, mem_range_self z⟩) ?_
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) s.2.2).trans (mem_ball_zero_iff.1 hvd).le

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Parallel copies of the dual curves and the chains of the push-offs.**  The hypothesis
`hlk` says that in the chart intersection numbers give linking numbers. -/
theorem IsSeifertMatrix.IsOrientedSurface.exists_parallel_index
    (ι : C(EuclideanSpace ℝ (Fin 3), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hι : IsLocallyInjective ι)
    (hlk : ∀ (γ β : C(Circle, EuclideanSpace ℝ (Fin 3))) σ,
      ContDiff ℝ ∞ (fun s : ℝ => γ (Circle.exp s)) → ContDiff ℝ ∞ (fun s : ℝ => β (Circle.exp s)) →
      (∀ z z', γ z ≠ β z') → singularChainBoundary _ 2 σ = loopChain β →
        crossingIndex ι hι (loopChain γ) σ =
          curveLinkingNumber (fun s => γ (Circle.exp s)) fun s => β (Circle.exp s))
    (hF : IsSeifertMatrix.IsOrientedSurface k F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun s : ℝ => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun s => (a j (Circle.exp s) : EuclideanSpace ℝ (Fin 3))))
    (i3 : C(↥(cutOpen F k.carrier), EuclideanSpace ℝ (Fin 3)))
    (hi3 : ∀ x, i3 x = ((x : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))) :
    ∃ (u₀ : ↥(cutOpen F k.carrier)) (e e' : Fin r → C(Circle, ↥(cutOpen F k.carrier)))
      (Z : Set (EuclideanSpace ℝ (Fin 3))) (Φ : ↥(F \ k.carrier) × ℝ → ↥(k.carrier)ᶜ)
      (hΦ : Continuous Φ) (ip im : C(↥(F \ k.carrier), ↥(cutOpen F k.carrier)))
      (hip : ∀ x, (ip x : ↥(k.carrier)ᶜ) = Φ (x, 1))
      (him : ∀ x, (im x : ↥(k.carrier)ᶜ) = Φ (x, -1)) (q : ↥(F \ k.carrier))
      (δp : Path u₀ (ip q)) (δm : Path u₀ (im q)) (c : Fin r → C(Circle, ↥(F \ k.carrier)))
      (σp σm : Fin r → singularChain ↥(cutOpen F k.carrier) 2) (M : Matrix (Fin r) (Fin r) ℤ),
      IsPathConnected (cutOpen F k.carrier) ∧ IsPathConnected (F \ k.carrier) ∧ IsClosed F ∧
      (∀ γ : FundamentalGroup ↥(cutOpen F k.carrier) u₀, k.componentLinkingHom 0
        (u₀ : ↥(k.carrier)ᶜ) (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ) =
          1) ∧
      k.componentLinkingHom 0 (u₀ : ↥(k.carrier)ᶜ) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (VanKampen.crossLoop hΦ ip im hip him δp δm))) =
          Multiplicative.ofAdd (-1) ∧
      (∀ i z, i3 (e' i z) ∉ Z) ∧ (∀ l z, i3 (e l z) ∈ Z) ∧
      (∀ x, ((Φ x : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) ∈ Z) ∧
      (∀ i, ∃ w, singularChainBoundary _ 2 w = loopChain (e' i) - loopChain (e i)) ∧
      (∀ j, singularChainBoundary _ 2 (σp j) =
        loopChain (ip.comp (c j)) - ∑ l, S l j • loopChain (e l)) ∧
      (∀ j, singularChainBoundary _ 2 (σm j) =
        loopChain (im.comp (c j)) - ∑ l, S j l • loopChain (e l)) ∧
      (∀ i j, crossingIndex ι hι (singularChainPush 1 i3 (loopChain (e' i)))
        (singularChainPush 2 i3 (σp j)) = (if i = j then 1 else 0) - ∑ l, S l j * M i l) ∧
      ∀ i j, crossingIndex ι hι (singularChainPush 1 i3 (loopChain (e' i)))
        (singularChainPush 2 i3 (σm j)) = (if i = j then 1 else 0) - ∑ l, S j l * M i l := by
  obtain ⟨u₀, e, N, Φ, hΦ, ip, im, hip, him, q, δp, δm, c, hU, hB, hzero, hcross, hesm, hN, hFN,
    heN, hΦN, hdual, hchp, hchm, hchN⟩ := hF.exists_dual_collar_data x₀ a hsm b hb S hS
  choose σp hσp using hchp
  choose σm hσm using hchm
  obtain ⟨⟨g, hType⟩, hint, hedge, -⟩ := hF
  have hCF : k.carrier ⊆ F := fun x hx => IsSurfaceWithEdgeAt.mem (hedge x hx) hx
  let U : Set ↥(k.carrier)ᶜ := cutOpen F k.carrier
  -- the parallel copies
  obtain ⟨v, hve, hvN⟩ := exists_translate_disjoint (fun i => i3.comp (e i))
    (fun i => by simp only [ContinuousMap.comp_apply, hi3]; exact (hesm i).of_le (by simp)) hN
    fun i z => by simp only [ContinuousMap.comp_apply, hi3]; exact heN i z
  let mv : Fin r → C(unitInterval × Circle, U) := fun i =>
    ⟨fun x => ⟨⟨i3 (e i x.2) + (x.1 : ℝ) • v, fun hx' => hvN i x.1 x.2 (hFN (hCF hx'))⟩,
      fun hx' => hvN i x.1 x.2 (hFN hx')⟩,
      (((i3.continuous.comp ((e i).continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk
          _).subtype_mk _⟩
  let e' : Fin r → C(Circle, U) := fun i => (mv i).comp ((ContinuousMap.const _ 1).prodMk (.id _))
  have hmv0 : ∀ i z, mv i (0, z) = e i z := fun i z =>
    Subtype.ext (Subtype.ext (by simp [mv, hi3]))
  have hmv1 : ∀ i z, mv i (1, z) = e' i z := fun i z => rfl
  have he' : ∀ i z, i3 (e' i z) = i3 (e i z) + v := fun i z => by simp [e', mv, hi3]
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := N ∪ ⋃ l, range (i3.comp (e l))
  have he'N : ∀ i z, i3 (e' i z) ∉ N := fun i z => by
    rw [he']; simpa [ContinuousMap.comp_apply] using hvN i 1 z
  have he'e : ∀ i l z z', i3 (e' i z) ≠ i3 (e l z') := fun i l z z' => by
    rw [he']; exact hve i l z z'
  have he'Z : ∀ i z, i3 (e' i z) ∉ Z := fun i z h' => h'.elim (he'N i z) fun h'' => by
    obtain ⟨l, z', h''⟩ := mem_iUnion.1 h''
    exact he'e i l z z' h''.symm
  -- bounding chains in the chart
  choose σe hσe using fun l => exists_boundary_eq_of_normedSpace
    (singularChainBoundary_loopChain (i3.comp (e l)))
  let aX : Fin r → C(Circle, EuclideanSpace ℝ (Fin 3)) := fun i =>
    ⟨fun z => (a i z).1, continuous_subtype_val.comp (a i).continuous⟩
  choose τ hτ using fun i => exists_boundary_eq_of_normedSpace
    (singularChainBoundary_loopChain (aX i))
  let M : Matrix (Fin r) (Fin r) ℤ := fun i l =>
    crossingIndex ι hι (loopChain (i3.comp (e' i))) (σe l)
  have hτval : ∀ i l, crossingIndex ι hι (loopChain (i3.comp (e' i))) (τ l) =
      if i = l then 1 else 0 := fun i l => by
    rw [crossingIndex_eq_of_homotopic ι hι (S := N) (i3.comp (mv i)) (i3.comp (e i))
      (i3.comp (e' i)) (fun z => congrArg i3 (hmv0 i z)) (fun z => congrArg i3 (hmv1 i z))
      (fun x => by simpa [mv, hi3] using hvN i x.1 x.2) (τ := τ l) ?_]
    · have hesm' : ContDiff ℝ ∞ fun s : ℝ => (i3.comp (e i)) (Circle.exp s) := by
        simp only [ContinuousMap.comp_apply, hi3]; exact hesm i
      rw [hlk _ (aX l) _ hesm' (hsm l) (fun z z' hzz' => heN i z ?_) (hτ l)]
      · simp only [ContinuousMap.comp_apply, hi3]; exact hdual i l
      · rw [← hi3]; exact hzz' ▸ hFN (a l z').2
    · rw [hτ]
      exact singularChainsIn_mono (S := range (aX l)) (T := N)
        (range_subset_iff.2 fun z => hFN (a l z).2) 1 (loopChain_mem_range _)
  have hdown : ∀ i l (σ : singularChain U 2) (col : Fin r → ℤ) (cc : C(Circle, U))
      (cN ca : C(Circle, N)), (∀ z, (cN z : EuclideanSpace ℝ (Fin 3)) = i3 (cc z)) →
      (∀ z, (ca z : EuclideanSpace ℝ (Fin 3)) = a l z) →
      singularChainBoundary U 2 σ = loopChain cc - ∑ m, col m • loopChain (e m) →
      (∃ w, singularChainBoundary N 2 w = loopChain cN - loopChain ca) →
      crossingIndex ι hι (singularChainPush 1 i3 (loopChain (e' i))) (singularChainPush 2 i3 σ) =
        (if i = l then 1 else 0) - ∑ m, col m * M i m := by
    rintro i l σ col cc cN ca hcN hca hσ ⟨w, hw⟩
    rw [singularChainPush_loopChain, crossingIndex_pushOff_eq ι hι i3 (i3.comp (e' i)) e
      (he'N i) (he'e i) cc cN ca hcN hw col hσ (aX l) hca (hτ l) σe hσe, hτval]
  have hca : ∀ l, Continuous fun z => (a l z : EuclideanSpace ℝ (Fin 3)) := fun l =>
    continuous_subtype_val.comp (a l).continuous
  let cN : Fin r → ℝ → C(Circle, N) := fun l u => ⟨fun z => ⟨(Φ (c l z, u)).1, hΦN _⟩,
    (continuous_subtype_val.comp (hΦ.comp
      ((c l).continuous.prodMk continuous_const))).subtype_mk _⟩
  let ca : Fin r → C(Circle, N) := fun l => ⟨fun z => ⟨(a l z).1, hFN (a l z).2⟩,
    (hca l).subtype_mk _⟩
  exact ⟨u₀, e, e', Z, Φ, hΦ, ip, im, hip, him, q, δp, δm, c, σp, σm, M, hU, hB,
    (isCompact_iff_compactSpace.2 hType.compactSpace).isClosed, hzero, hcross, he'Z,
    fun l z => Or.inr (mem_iUnion.2 ⟨l, z, rfl⟩), fun x => Or.inl (hΦN x),
    fun i => ⟨annulusChain (mv i), singularChainBoundary_annulusChain _ _ _ (hmv0 i) (hmv1 i)⟩,
    hσp, hσm,
    fun i l => hdown i l (σp l) (fun m => S m l) (ip.comp (c l)) (cN l 1) (ca l)
      (fun z => (congrArg Subtype.val (hip _).symm).trans (hi3 _).symm) (fun _ => rfl) (hσp l)
      (hchN l (cN l 1) (cN l (-1)) (ca l) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).1,
    fun i l => hdown i l (σm l) (fun m => S l m) (im.comp (c l)) (cN l (-1)) (ca l)
      (fun z => (congrArg Subtype.val (him _).symm).trans (hi3 _).symm) (fun _ => rfl) (hσm l)
      (hchN l (cN l 1) (cN l (-1)) (ca l) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).2⟩

/-- **The lifted chains.**  The hypothesis `hlk` says that in the chart intersection numbers give
linking numbers. -/
theorem IsLinkingNumberCovering.exists_lifted_chains_index {E : Type} [TopologicalSpace E]
    [T2Space E] {p : E → K.complement} {t : E ≃ₜ E} (h : IsLinkingNumberCovering K p t)
    (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hπ : IsLocallyInjective π)
    (hπp : ∀ x, π x = p x)
    (ι : C(EuclideanSpace ℝ (Fin 3), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hιs : ContDiff ℝ ∞ (fun x => (ι x : EuclideanSpace ℝ (Fin 4))))
    (hιd : ∀ x, Function.Injective (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x))
    (hιi : Function.Injective ι) (hι : IsLocallyInjective ι) (hιk : ∀ s, ι (k 0 s) = K 0 s)
    (hιl : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2), (∀ i s, L i s = ι (k' i s)) →
        L.sphereLinkingNumber 0 1 = k'.linkingNumber 0 1)
    (hlk : ∀ (γ β : C(Circle, EuclideanSpace ℝ (Fin 3))) σ,
      ContDiff ℝ ∞ (fun s : ℝ => γ (Circle.exp s)) → ContDiff ℝ ∞ (fun s : ℝ => β (Circle.exp s)) →
      (∀ z z', γ z ≠ β z') → singularChainBoundary _ 2 σ = loopChain β →
        crossingIndex ι hι (loopChain γ) σ =
          curveLinkingNumber (fun s => γ (Circle.exp s)) fun s => β (Circle.exp s))
    (hF : IsSeifertMatrix.IsOrientedSurface k F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun s : ℝ => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun s => (a j (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))) :
    ∃ (α β : Fin r → C(Circle, E)) (c : Fin r → singularChain E 2)
      (M : Matrix (Fin r) (Fin r) ℤ),
      (∀ i, ∃ w, singularChainBoundary E 2 w = loopChain (α i) - loopChain (β i)) ∧
      (∀ i l z z', p (α i z) ≠ p (β l z')) ∧
      (∀ j, singularChainBoundary E 2 (c j) = ∑ l, polynomialTranslate t
        (((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) l j) (loopChain (β l))) ∧
      ∀ i j (n : ℤ), crossingIndex π hπ (loopChain (α i))
          (singularChainPush 2 ((t ^ n : E ≃ₜ E) : C(E, E)) (c j)) =
        (if n = 0 then (if i = j then 1 else 0) - ∑ l, S j l * M i l else 0) -
          (if n = -1 then (if i = j then 1 else 0) - ∑ l, S l j * M i l else 0) := by
  let i3 : C(↥(cutOpen F k.carrier), EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => (x : ↥(k.carrier)ᶜ).1, continuous_subtype_val.comp continuous_subtype_val⟩
  obtain ⟨u₀, e, e', Z, Φ, hΦ, ip, im, hip, him, q, δp, δm, c, σp, σm, M, hU, hB, hFc, hzero,
    hcross, he'Z, heZ, hΦZ, hhom, hσp, hσm, hvp, hvm⟩ :=
    hF.exists_parallel_index ι hι hlk x₀ a hsm b hb S hS i3 fun _ => rfl
  -- the part of the complement and the covering over it
  let U : Set k.complement := cutOpen F k.carrier
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hU
  have : LocallyPathConnectedSpace ↥(k.carrierᶜ) :=
    k.isClosed_carrier.isOpen_compl.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace U := (isOpen_cutOpen hFc).locallyPathConnectedSpace
  have : PreconnectedSpace ↥(F \ k.carrier) :=
    isPreconnected_iff_preconnectedSpace.1 hB.isConnected.isPreconnected
  have hιK : ∀ x : k.complement, ι x ∈ K.complement := fun x => by
    rw [Link.mem_complement]
    intro i s hs
    rw [Subsingleton.elim i 0, ← hιk] at hs
    exact (Link.mem_complement k _).1 x.2 0 s (hιi hs)
  let j : C(k.complement, K.complement) := ⟨fun x => ⟨ι x, hιK x⟩, by fun_prop⟩
  obtain ⟨s, G, hs, hG, hG0, hG1⟩ : ∃ (s : C(↥(cutOpen F k.carrier), E))
      (G : C(unitInterval × ↥(F \ k.carrier), E)),
      (∀ u : ↥(cutOpen F k.carrier), p (s u) = j (u : ↥(k.carrier)ᶜ)) ∧
      (∀ x : unitInterval × ↥(F \ k.carrier), p (G x) = j (Φ (x.2, 1 - 2 * (x.1 : ℝ)))) ∧
      (∀ b, G (0, b) = s (ip b)) ∧ ∀ b, G (1, b) = (t ^ (-1 : ℤ)) (s (im b)) :=
    h.exists_sheet ι hιs hιd hιi hιk hιl j (fun _ => rfl)
      (U := U) u₀ hzero hΦ ip im hip him q δp δm hcross
  have hpt : ∀ (n : ℤ) x, π ((t ^ n) x) = π x := fun n x => by
    rw [hπp, hπp, (h.1.2.2.2.1 x ((t ^ n) x)).2 ⟨n, rfl⟩]
  have hi3 : Function.Injective i3 := fun x y hxy => Subtype.ext (Subtype.ext hxy)
  have hsπ : π.comp s = ι.comp i3 := ContinuousMap.ext fun x => by
    show π (s x) = ι x.1.1
    rw [hπp, hs]; rfl
  have hsπ' : ∀ x, π (s x) = ι (i3 x) := fun x => ContinuousMap.congr_fun hsπ x
  have hsi : Function.Injective s := fun x y hxy => hi3 (hιi (by rw [← hsπ', ← hsπ', hxy]))
  have hts : ∀ (n : ℤ) x y, (t ^ n) (s x) = s y → n = 0 := fun n x y hxy => by
    obtain rfl : x = y := hi3 (hιi (by rw [← hsπ', ← hsπ', ← hpt n, hxy]))
    exact h.1.2.2.2.2 n _ hxy
  -- the chains in the covering
  let colA : Fin r → C(unitInterval × Circle, E) := fun i =>
    G.comp ((ContinuousMap.id _).prodMap (c i))
  let tp : ℤ → C(E, E) := fun n => ((t ^ n : E ≃ₜ E) : C(E, E))
  have htp : ∀ m n : ℤ, (tp m).comp (tp n) = tp (m + n) := fun m n => by
    refine ContinuousMap.ext fun x => ?_
    show (t ^ m) ((t ^ n) x) = (t ^ (m + n)) x
    rw [zpow_add]
    rfl
  have htp0 : tp 0 = .id E := ContinuousMap.ext fun _ => rfl
  let cs : Fin r → singularChain E 2 := fun i =>
    singularChainPush 2 s (σm i) -
      singularChainPush 2 (tp 1) (singularChainPush 2 s (σp i) + annulusChain (colA i))
  refine ⟨fun i => s.comp (e' i), fun i => s.comp (e i), cs, M,
    fun i => ?_,
    fun i l z z' hzz' => ?_, fun i => ?_, fun i l n => ?_⟩
  · obtain ⟨w, hw⟩ := hhom i
    exact ⟨singularChainPush 2 s w, by rw [singularChainBoundary_singularChainPush, hw, map_sub,
      singularChainPush_loopChain, singularChainPush_loopChain]⟩
  · have h' : π (s (e' i z)) = π (s (e l z')) := by rw [hπp, hπp]; exact congrArg _ hzz'
    rw [hsπ', hsπ'] at h'
    exact he'Z i z (hιi h' ▸ heZ l z')
  · have hcol : singularChainBoundary E 2 (annulusChain (colA i)) =
        loopChain ((tp (-1)).comp (s.comp (im.comp (c i)))) - loopChain (s.comp (ip.comp (c i))) :=
      singularChainBoundary_annulusChain _ _ _ (fun z => hG0 _) fun z => hG1 _
    have hP : ∀ l, polynomialTranslate t
        (((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) l i) (loopChain (s.comp (e l))) =
          S l i • loopChain ((tp 1).comp (s.comp (e l))) +
            -S i l • loopChain (s.comp (e l)) := fun l => by
      have hP' : ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C) l i =
          C (S l i) * T 1 + C (-S i l) * T 0 := by
        simp [Matrix.sub_apply, mul_comm, sub_eq_add_neg]
      rw [hP', polynomialTranslate_add, polynomialTranslate_C_mul_T, polynomialTranslate_C_mul_T]
      refine congrArg₂ (· + ·) (congrArg _ (lmapDomain_loopChain (tp 1) _))
        (congrArg _ ((lmapDomain_loopChain (tp 0) _).trans ?_))
      rw [htp0, ContinuousMap.id_comp]
    have hbp : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
        (z : singularChain X 2), singularChainBoundary Y 2 (singularChainPush 2 f z) =
          singularChainPush 1 f (singularChainBoundary X 2 z) :=
      fun f z => singularChainBoundary_singularChainPush 2 f z
    rw [Finset.sum_congr rfl fun l _ => hP l]
    simp only [cs, map_sub, map_add, hbp, hσp, hσm, hcol,
      map_sum, map_zsmul, singularChainPush_loopChain, neg_smul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    rw [show (tp 1).comp ((tp (-1)).comp (s.comp (im.comp (c i)))) = s.comp (im.comp (c i)) by
      rw [← ContinuousMap.comp_assoc, htp, add_neg_cancel, htp0, ContinuousMap.id_comp]]
    abel
  · -- the numbers
    have hmemΦ : ∀ (iq : C(↥(F \ k.carrier), ↥(cutOpen F k.carrier))) (u : ℝ),
        (∀ b, (iq b : ↥(k.carrier)ᶜ) = Φ (b, u)) → ∀ z, (iq.comp (c l)) z ∈ i3 ⁻¹' Z :=
      fun iq u hiq z => by
        show ((iq (c l z) : ↥(k.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) ∈ Z
        rw [hiq]
        exact hΦZ _
    show crossingIndex π hπ (loopChain (s.comp (e' i))) (singularChainPush 2 (tp n) (cs l)) = _
    rw [← singularChainPush_loopChain,
      crossingIndex_translate_collar π hπ ι hιi hι s hsi i3 hi3 hsπ t hts hpt (Z := Z)
        (singularChainBoundary_loopChain _)
        (singularChainsIn_mono (range_subset_iff.2 (he'Z i)) 1 (loopChain_mem_range _))
        (hσp l ▸ loopChain_sub_sum_mem _ _ _ (fun z => hmemΦ ip 1 hip z) fun m z => heZ m z)
        (hσm l ▸ loopChain_sub_sum_mem _ _ _ (fun z => hmemΦ im (-1) him z) fun m z => heZ m z)
        (singularChainsIn_mono (range_subset_iff.2 fun x => ?_) 2 (annulusChain_mem_range _)) n,
      hvp, hvm]
    show π (colA l x) ∈ ι '' Z
    rw [hπp, show p (colA l x) = _ from hG _]
    exact mem_image_of_mem ι (hΦZ _)

end Knot
