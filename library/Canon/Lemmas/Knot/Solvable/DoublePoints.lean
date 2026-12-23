/-
The intersection numbers of a framed surface with its translates, counted on its double points.
-/
import Canon.Lemmas.Knot.Solvable.SelfNumber
import Canon.Lemmas.Manifold.IntersectionPullback
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Canon.Lemmas.Manifold.TubeIntersection.Self
import Canon.Lemmas.FurtherNotions.TransverseCount.Count

/-!
# The self-intersection number of a framed surface

Let `E → W` be a regular covering of an oriented 4-manifold with the group `N`, and let `f : F → E`
be a lift of a framed immersed surface of `W` with transverse double points.  A double point `d` has
a sign `ε_d` and a double point loop `g_d`, which leaves `d` on one sheet and comes back on the
other.  With the class `x` of `f` the Wall intersection number `λ(x, x)` is the sum of
`μ = ∑ ε_d g_d` and its conjugate.

## Main result

* `Supplements.isIntersectionNumber_add_antipode_iff`: the self-intersection number is the class
  of the sum over the double points.
-/

open AlgebraicTopology CategoryTheory Filter Function Module Set Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Supplements

section Lift

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- A tube of a map to the base of a covering lifts with the map. -/
theorem exists_lift_tube {p : C(P, N)} (hp : IsCoveringMap p) (hpd : IsLocalDiffeomorph IP IN ∞ p)
    {G : A × V → N} (hG : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, V)) IN ∞ G) (f : C(A, P))
    (hf : ∀ a, G (a, 0) = p (f a)) :
    ∃ G' : A × V → P, IsLocalDiffeomorph (IA.prod 𝓘(ℝ, V)) IP ∞ G' ∧ (∀ q, p (G' q) = G q) ∧
      ∀ a, G' (a, 0) = f a := by
  have hGc : Continuous G := hG.isLocalHomeomorph.continuous
  let H : C(I × (A × V), N) := ⟨fun q => G (q.2.1, (q.1 : ℝ) • q.2.2), by fun_prop⟩
  let f' : C(A × V, P) := f.comp ⟨Prod.fst, continuous_fst⟩
  have h0 : ∀ q, H (0, q) = p (f' q) := fun q => by simpa [H, f'] using hf q.1
  let K := hp.liftHomotopy H f' h0
  have hK : ∀ q, p (K q) = H q := congrFun (hp.liftHomotopy_lifts H f' h0)
  have hK0 : ∀ q, K (0, q) = f' q := hp.liftHomotopy_zero H f' h0
  refine ⟨fun q => K (1, q), fun q => ?_, fun q => by simp [hK, H], fun a => ?_⟩
  · refine (hpd _).of_comp_left (f := fun q => K (1, q)) (by fun_prop) ?_
    rw [show p ∘ (fun q => K (1, q)) = G from funext fun q => by simp [hK, H]]
    exact hG q
  · exact (congrFun (hp.eq_of_comp_eq (g₁ := fun t : I => K (t, (a, 0))) (g₂ := fun _ => f a)
      (by fun_prop) continuous_const (funext fun t => by simp [hK, H, hf]) 0 (hK0 (a, 0))) 1)

end Lift

section Count

variable {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {F E W : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace E] [ChartedSpace H E] [TopologicalSpace W] [ChartedSpace H W] {p : C(E, W)}
  {f : C(F, E)} {G : F × EuclideanSpace ℝ (Fin 2) → W}

/-- A framed surface of the base of a covering lifts to the interior. -/
theorem isInteriorPoint_lift (hpd : IsLocalDiffeomorph J J ∞ p)
    (hG : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) J ∞ G) {e : E} {q}
    (he : G q = p e) : J.IsInteriorPoint e := by
  rw [(hpd e).isInteriorPoint_iff (by simp), ← he, ← (hG q).isInteriorPoint_iff (by simp)]
  exact BoundarylessManifold.isInteriorPoint

variable [IsManifold (𝓡 2) ∞ F] [IsManifold J ∞ E] [IsManifold J ∞ W]
  {oF : Manifold.Orientation (𝓡 2) F} {oE : Manifold.Orientation J E}
  {oW : Manifold.Orientation J W}

/-- A covering keeps the signs of the common points of two surfaces. -/
theorem intersectionSign_covering {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F']
    {oF' : Manifold.Orientation (𝓡 2) F'} (hpd : IsLocalDiffeomorph J J ∞ p)
    (hpo : oE.Preserves oW p) {h : F → E} {k : F' → E} (hh : ContMDiff (𝓡 2) J ∞ h)
    (hk : ContMDiff (𝓡 2) J ∞ k) {a : F} {b : F'} (hab : h a = k b) :
    Manifold.intersectionSign oF oF' oE h k a b =
      Manifold.intersectionSign oF oF' oW (p ∘ h) (p ∘ k) a b := by
  have h1 : ContMDiff J J 1 p := hpd.contMDiff.of_le (by norm_num)
  have h2 : ∀ x, Bijective (mfderiv J J p x) := fun x =>
    (hpd x).bijective_mfderiv (by norm_num)
  rw [Manifold.Orientation.eq_comap_of_preserves h1 h2 hpo]
  exact Manifold.intersectionSign_comap_of_eq oW h1 h2 hab (hh.mdifferentiable (by norm_num) a)
    (hk.mdifferentiable (by norm_num) b)

variable [CompactSpace F] [T2Space F] [T2Space E] [PathConnectedSpace E]

/-- **Translates of a framed surface.**  For every covering transformation `τ` a map homotopic to
`τ ∘ f` is transverse to `f`, and the signed number of the common points is that of the pairs of
different points `a`, `b` with `f a = τ (f b)`. -/
theorem exists_translate (hp : IsCoveringMap p) (hpd : IsLocalDiffeomorph J J ∞ p)
    (hpo : oE.Preserves oW p)
    (hG : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) J ∞ G)
    (hf : ∀ a, G (a, 0) = p (f a))
    (hd : ∀ a b, a ≠ b → p (f a) = p (f b) →
      Manifold.intersectionSign oF oF oW (p ∘ f) (p ∘ f) a b ≠ 0) (τ : deckTransformations p) :
    ∃ k : C(F, E), ((τ.1 : C(E, E)).comp f).Homotopic k ∧ ContMDiff (𝓡 2) J ∞ k ∧
      (∀ a, J.IsInteriorPoint (k a)) ∧
      Manifold.Transverse (𝓡 2) (𝓡 2) J f k ∧ Manifold.intersectionNumber oF oF oE f k =
        ∑ᶠ q ∈ {q : F × F | q.1 ≠ q.2 ∧ f q.1 = τ.1 (f q.2)},
          Manifold.intersectionSign oF oF oW (p ∘ f) (p ∘ f) q.1 q.2 := by
  obtain ⟨G', hG', hpG', hfG'⟩ := exists_lift_tube hp hpd hG f hf
  have hfs : ContMDiff (𝓡 2) J ∞ f := by
    have h1 : ContMDiff (𝓡 2) J ∞ fun a => G' (a, 0) :=
      hG'.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    exact (funext hfG' : (fun a => G' (a, 0)) = f) ▸ h1
  by_cases hτ : τ = 1
  · subst hτ
    have h1 := Manifold.eventually_intersectionNumber_pushoff_self (oA := oF) (oN := oE) (g := f)
      hG' hfG' (LA := univ) isCompact_univ (by simp) (fun a b hab he => by
        rw [intersectionSign_covering hpd hpo hfs hfs he]
        exact hd a b hab (congrArg p he)) (by simp)
    obtain ⟨v, hv, hn⟩ := h1.exists
    refine ⟨⟨fun b => G' (b, v), by have := hG'.contMDiff.continuous; fun_prop⟩, ?_, ?_,
      fun a => isInteriorPoint_lift hpd hG (hpG' _).symm, hv,
      hn.trans (finsum_mem_congr ?_ fun q hq => ?_)⟩
    · exact ⟨{ toFun := fun q => G' (q.2, (q.1 : ℝ) • v)
               continuous_toFun := by have := hG'.contMDiff.continuous; fun_prop
               map_zero_left := fun b => by simp [hfG']
               map_one_left := fun b => by simp }⟩
    · exact hG'.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    · rfl
    · exact intersectionSign_covering hpd hpo hfs hfs hq.2
  · have hfix : ∀ e, τ.1 e ≠ e := fun e he => hτ (Subtype.ext (Homeomorph.ext (congrFun
      (hp.eq_of_comp_eq τ.1.continuous continuous_id τ.2 e he))))
    have hτp : ∀ e, p (τ.1 e) = p e := congrFun τ.2
    have hks : ContMDiff (𝓡 2) J ∞ (τ.1 ∘ f) := by
      refine (hpd.contMDiff_comp_iff_left (τ.1.continuous.comp f.continuous)).1 ?_
      rw [show p ∘ (τ.1 ∘ f) = p ∘ f from funext fun a => hτp (f a)]
      exact hpd.contMDiff.comp hfs
    have hsign : ∀ a b, f a = τ.1 (f b) → Manifold.intersectionSign oF oF oE f (τ.1 ∘ f) a b =
        Manifold.intersectionSign oF oF oW (p ∘ f) (p ∘ f) a b := fun a b he => by
      rw [intersectionSign_covering hpd hpo hfs hks he]
      exact congrArg (Manifold.intersectionSign oF oF oW (p ∘ f) · a b)
        (funext fun b => hτp (f b))
    have hne : ∀ a b, f a = τ.1 (f b) → a ≠ b := fun a b he hab => hfix (f b) (hab ▸ he).symm
    refine ⟨(τ.1 : C(E, E)).comp f, .refl _, hks,
      fun a => isInteriorPoint_lift hpd hG ((hf a).trans (hτp (f a)).symm), fun a b he => ?_, ?_⟩
    · refine (Manifold.surjective_sumDeriv_iff_intersectionSign_ne_zero oF oF oE (by simp) he).2 ?_
      exact (hsign a b he).trans_ne (hd a b (hne a b he) ((congrArg p he).trans (hτp (f b))))
    · rw [finsum_mem_def]
      refine finsum_congr fun q => ?_
      by_cases hq : f q.1 = τ.1 (f q.2)
      · rw [indicator_of_mem (show q ∈ {q : F × F | q.1 ≠ q.2 ∧ f q.1 = τ.1 (f q.2)} from
          ⟨hne _ _ hq, hq⟩)]
        exact hsign _ _ hq
      · rw [indicator_of_notMem fun h => hq h.2]
        exact Manifold.intersectionSign_of_ne hq

end Count

section Loop

variable {E W : Type*} [TopologicalSpace E] [TopologicalSpace W] {p : C(E, W)} {e₀ e e' : E}
  {N : Subgroup (FundamentalGroup.Concat W (p e₀))} [N.Normal]

/-- **Double point loops.**  The loop below two paths from the base point to two points of a fibre,
there along the first path and back along the second, belongs to the covering transformation that
sends the second point to the first. -/
theorem mk_trans_symm_eq_iff (hp : IsNormalCovering p)
    {φ : deckTransformations p ≃* FundamentalGroup.Concat W (p e₀) ⧸ N}
    (hφ : ∀ τ (γ : Path e₀ (τ.1 e₀)), φ τ = FundamentalGroup.Concat.mk
      ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm))
    (γ : Path e₀ e) (δ : Path e₀ e') (he : p e = p e') (τ : deckTransformations p) :
    (FundamentalGroup.Concat.mk ((γ.map p.continuous).trans
      ((δ.map p.continuous).cast rfl he).symm) : FundamentalGroup.Concat W (p e₀) ⧸ N) = φ τ ↔
        e = τ.1 e' := by
  have key : ∀ τ : deckTransformations p, e = τ.1 e' →
      (FundamentalGroup.Concat.mk ((γ.map p.continuous).trans
        ((δ.map p.continuous).cast rfl he).symm) : FundamentalGroup.Concat W (p e₀) ⧸ N) = φ τ := by
    rintro τ rfl
    rw [hφ τ (γ.trans (δ.map τ.1.continuous).symm)]
    refine congrArg (fun l => QuotientGroup.mk (FundamentalGroup.Concat.mk l))
      (Path.ext (funext fun t => ?_))
    have hτ : ∀ x, p (τ.1 x) = p x := congrFun τ.2
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.symm_apply]
    split_ifs
    · rfl
    · exact (hτ _).symm
  refine ⟨fun h => ?_, key τ⟩
  obtain ⟨ρ, hρ, hρe⟩ := hp.exists_deck e' e he.symm
  rw [← φ.injective ((key ⟨ρ, hρ⟩ hρe.symm).symm.trans h), hρe]

end Loop

section Number

open MixedLemmas MixedLemmas.HalfSolvable TopManifold

variable {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {F E W : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
  [TopologicalSpace E] [ChartedSpace H E] [IsManifold J ∞ E] [PathConnectedSpace E]
  [TopologicalSpace W] [ChartedSpace H W] [IsManifold J ∞ W] {oF : Manifold.Orientation (𝓡 2) F}
  {oE : Manifold.Orientation J E} {oW : Manifold.Orientation J W} {p : C(E, W)}
  {f : C(F, E)} {G : F × EuclideanSpace ℝ (Fin 2) → W} {o : TopManifold.Orientation (2 + 2) E}
  {e₀ : E} {N : Subgroup (FundamentalGroup.Concat W (p e₀))} [N.Normal] {z : singularChain F 2}

/-- **The self-intersection number of a framed surface.**  Let `p : E → W` be the covering of an
oriented 4-manifold with the group `N`, let `f` be a lift of an immersed surface of `W` with
transverse double points and a trivial normal bundle, given by the tube `G`, and let `x` be its
class.  Choose an order of the two sheets at every double point: this is the set `D` of pairs.  The
double point `d` has a sign and a double point loop `l d`, which runs along the whisker `w` and the
surface to the first sheet and back from the second.  The elements `m` with `λ(x, x) = m + conj m`
are those in the class of the sum of the `l d` with the signs, modulo the elements `c - conj c`. -/
theorem isIntersectionNumber_add_antipode_iff (hE : IsTopologicalManifold (2 + 2) E)
    (hp : IsNormalCovering p) (hs : Surjective p) (hpd : IsLocalDiffeomorph J J ∞ p)
    (hpo : oE.Preserves oW p) (hoE : Published3.IsTopologicalOrientation oE o)
    (ho : ∃ o' : TopManifold.Orientation (2 + 2) W, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N)
    (hG : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) J ∞ G)
    (hf : ∀ a, G (a, 0) = p (f a)) (hz : Manifold.IsFundamentalCycle oF z) {D : Finset (F × F)}
    (hD : ∀ a b, (a, b) ∈ D ∨ (b, a) ∈ D ↔ a ≠ b ∧ p (f a) = p (f b))
    (hD' : ∀ a b, (a, b) ∈ D → (b, a) ∉ D)
    (hd : ∀ d ∈ D, Manifold.intersectionSign oF oF oW (p ∘ f) (p ∘ f) d.1 d.2 ≠ 0)
    {s : F} (w : Path e₀ (f s)) {l : F × F → FundamentalGroup.Concat W (p e₀)}
    (hl : ∀ d ∈ D, ∃ (α : Path s d.1) (β : Path s d.2) (h : p (f d.1) = p (f d.2)),
      l d = .mk (((w.trans (α.map f.continuous)).map p.continuous).trans
        (((w.trans (β.map f.continuous)).map p.continuous).cast rfl h).symm))
    {m : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N)} :
    FurtherNotions.Wall.IsIntersectionNumber o p N (push₂ f (chainClass z)) (push₂ f (chainClass z))
      (m + HopfAlgebra.antipode ℤ m) ↔
      ∃ c, m = ∑ d ∈ D, .single (l d : FundamentalGroup.Concat W (p e₀) ⧸ N)
          (Manifold.intersectionSign oF oF oW (p ∘ f) (p ∘ f) d.1 d.2) +
        (c - HopfAlgebra.antipode ℤ c) := by
  classical
  have := hE.2.1
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  set ε : F × F → ℤ := fun d => Manifold.intersectionSign oF oF oW (p ∘ f) (p ∘ f) d.1 d.2 with hε
  set μ : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N) :=
    ∑ d ∈ D, .single (l d : FundamentalGroup.Concat W (p e₀) ⧸ N) (ε d) with hμ
  have hsymm : ∀ a b, ε (b, a) = ε (a, b) := fun a b =>
    Manifold.intersectionSign_symm_of_finrank_eq_two (by simp) oF oW (p ∘ f) a b
  have hlφ : ∀ d ∈ D, ∀ τ : deckTransformations p,
      (l d : FundamentalGroup.Concat W (p e₀) ⧸ N) = φ τ ↔ f d.1 = τ.1 (f d.2) := by
    intro d hd τ
    obtain ⟨α, β, h, hα⟩ := hl d hd
    rw [hα]
    exact mk_trans_symm_eq_iff hp hφ _ _ h τ
  have hfs : ContMDiff (𝓡 2) J ∞ f := by
    refine (hpd.contMDiff_comp_iff_left f.continuous).1 ?_
    rw [show p ∘ f = fun a => G (a, 0) from funext fun a => (hf a).symm]
    exact hG.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  -- the coefficients of the sum of the double points and its conjugate
  have key : ∀ τ : deckTransformations p, MixedLemmas.IsIntersectionNumber o
      (push₂ f (chainClass z)) (push₂ (τ.1 : C(E, E)) (push₂ f (chainClass z)))
      ((μ + HopfAlgebra.antipode ℤ μ).coeff (φ τ)) := by
    intro τ
    obtain ⟨k, hk, hks, hki, hkt, hkn⟩ := exists_translate (oF := oF) hp.isCoveringMap hpd hpo hG hf
      (fun a b hab he => by
        rcases (hD a b).2 ⟨hab, he⟩ with h | h
        · exact hd _ h
        · exact (hsymm b a).trans_ne (hd _ h)) τ
    have h1 := isIntersectionNumber_of_transverse hE hoE hz hz hfs hks
      (fun a => isInteriorPoint_lift hpd hG (hf a)) hki hkt
    have h2 : push₂ k (chainClass z) = push₂ (τ.1 : C(E, E)) (push₂ f (chainClass z)) := by
      rw [← push_comp_apply]
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
          (f := TopCat.ofHom _) (g := TopCat.ofHom _) hk)) (chainClass z)).symm
    rw [← map_chainClass f hz.boundary_eq_zero, ← map_chainClass k hz.boundary_eq_zero] at h1
    rw [← h2]
    refine (congrArg (MixedLemmas.IsIntersectionNumber o (push₂ f (chainClass z))
      (push₂ k (chainClass z))) ?_).mp h1
    have hinv : ∀ d ∈ D, (l d : FundamentalGroup.Concat W (p e₀) ⧸ N)⁻¹ = φ τ ↔
        f d.2 = τ.1 (f d.1) := by
      intro d hd
      rw [inv_eq_iff_eq_inv, ← map_inv, hlφ d hd]
      constructor
      · intro h
        rw [h]
        exact (τ.1.apply_symm_apply _).symm
      · intro h
        rw [h]
        exact (τ.1.symm_apply_apply _).symm
    have hdisj : Disjoint D (D.map (Equiv.prodComm F F).toEmbedding) := by
      refine Finset.disjoint_left.2 fun d hd hd' => ?_
      obtain ⟨d', hd'', rfl⟩ := Finset.mem_map.1 hd'
      exact hD' _ _ hd hd''
    have hne : ∀ d ∈ D, d.1 ≠ d.2 := fun d hd => ((hD d.1 d.2).1 (.inl hd)).1
    rw [hkn, finsum_mem_def, finsum_eq_sum_of_support_subset (s := D.disjUnion _ hdisj) _ ?_,
      Finset.sum_disjUnion, Finset.sum_map, hμ, map_sum]
    · simp only [MonoidAlgebra.antipode_single, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sum,
        MonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.finsetSum_apply,
        Finsupp.single_apply]
      refine congrArg₂ _ (Finset.sum_congr rfl fun d hd => ?_)
        (Finset.sum_congr rfl fun d hd => ?_)
      · rw [indicator_apply]
        exact if_congr ((and_iff_right (hne d hd)).trans (hlφ d hd τ).symm) rfl rfl
      · rw [indicator_apply]
        exact if_congr ((and_iff_right (hne d hd).symm).trans (hinv d hd).symm) (hsymm _ _) rfl
    · intro q hq
      have hq' : q ∈ {q : F × F | q.1 ≠ q.2 ∧ f q.1 = τ.1 (f q.2)} := mem_of_indicator_ne_zero hq
      rw [Finset.coe_disjUnion, Finset.coe_map, Set.mem_union]
      exact ((hD q.1 q.2).2 ⟨hq'.1, (congrArg p hq'.2).trans (congrFun τ.2 (f q.2))⟩).imp id
        fun h => ⟨_, h, rfl⟩
  have hanti : ∀ (a : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N)) (g),
      (HopfAlgebra.antipode ℤ a).coeff g = a.coeff g⁻¹ := by
    intro a g
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single h r => simp [MonoidAlgebra.antipode_single, Finsupp.single_apply, inv_eq_iff_eq_inv]
  rw [isIntersectionNumber_iff hp hs ho hN hφ]
  constructor
  · intro h
    have h1 : ∀ g, (m - μ).coeff g + (m - μ).coeff g⁻¹ = 0 := by
      intro g
      obtain ⟨τ, rfl⟩ := φ.surjective g
      have h2 := (h τ).eq hE two_pos (key τ)
      simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.add_apply,
        Finsupp.sub_apply, hanti] at h2 ⊢
      linarith
    obtain ⟨c, hc⟩ := exists_coeff_sub h1
    refine ⟨c, ?_⟩
    rw [← sub_eq_iff_eq_add']
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
    rw [hc, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hanti]
  · rintro ⟨c, rfl⟩ τ
    refine (congrArg (MixedLemmas.IsIntersectionNumber o (push₂ f (chainClass z))
      (push₂ (τ.1 : C(E, E)) (push₂ f (chainClass z)))) ?_).mp (key τ)
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, hanti, inv_inv]
    ring

end Number

end Supplements
