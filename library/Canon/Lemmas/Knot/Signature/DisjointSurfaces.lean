/-
The block linking matrix of two Seifert surfaces of a knot that meet in the knot only.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenTranslation
import Canon.Lemmas.Inertia.Isotropic
import Canon.Lemmas.Knot.SeifertMatrixDeterminant
import Canon.Lemmas.Knot.Signature.Curves
import Canon.Lemmas.Knot.Signature.PushCollar
import Canon.Lemmas.Knot.Signature.PushLinking
import Canon.Lemmas.LinearAlgebra.SkewCongruence

/-!
# Seifert surfaces that meet in the knot only

Let the Seifert surfaces `F`, `F'` of a knot meet in the knot only and cut space into the open
sets `W` and `O`.  The linking numbers of the loops of the two sides with the curves of both
surfaces extend, by van Kampen, to the group of the knot, hence are trivial modulo the push-offs;
so the block linking matrix `Q` admits `Y` with `Q Y = Q` and `Qᵀ Y = 0`, and the two surfaces
have the same signature.

## Main results

* `Knot.exists_block_projection_of_sides`.
* `Knot.signature_eq_of_sides`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set

namespace FundamentalGroup

variable {B₁ B₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]

/-- A loop of a sum at a point of the left summand lies in the left summand. -/
theorem exists_map_inl_eq {b : B₁} (g : FundamentalGroup (B₁ ⊕ B₂) (Sum.inl b)) :
    ∃ g' : FundamentalGroup B₁ b, g = map ⟨Sum.inl, continuous_inl⟩ b g' := by
  induction g using Quotient.inductionOn with
  | _ p =>
    have hpre : IsPreconnected (range p) := isPreconnected_range p.continuous
    have hleft : ∀ t, p t ∈ range (Sum.inl : B₁ → B₁ ⊕ B₂) := fun t =>
      hpre.subset_isClopen isClopen_range_inl ⟨Sum.inl b, ⟨0, p.source⟩, b, rfl⟩ ⟨t, rfl⟩
    let p' : Path b b :=
      { toFun := fun t => Sum.elim id (fun _ => b) (p t)
        continuous_toFun := (continuous_id.sumElim continuous_const).comp p.continuous
        source' := by rw [p.source]; rfl
        target' := by rw [p.target]; rfl }
    refine ⟨fromPath (Path.Homotopic.Quotient.mk p'), ?_⟩
    have h : p = p'.map continuous_inl := by
      ext t
      obtain ⟨y, hy⟩ := hleft t
      show p t = Sum.inl (Sum.elim id (fun _ => b) (p t))
      rw [← hy]
      rfl
    exact congrArg (fun l => fromPath (Path.Homotopic.Quotient.mk l)) h

/-- A loop of a sum at a point of the right summand lies in the right summand. -/
theorem exists_map_inr_eq {b : B₂} (g : FundamentalGroup (B₁ ⊕ B₂) (Sum.inr b)) :
    ∃ g' : FundamentalGroup B₂ b, g = map ⟨Sum.inr, continuous_inr⟩ b g' := by
  induction g using Quotient.inductionOn with
  | _ p =>
    have hpre : IsPreconnected (range p) := isPreconnected_range p.continuous
    have hright : ∀ t, p t ∈ range (Sum.inr : B₂ → B₁ ⊕ B₂) := fun t =>
      hpre.subset_isClopen isClopen_range_inr ⟨Sum.inr b, ⟨0, p.source⟩, b, rfl⟩ ⟨t, rfl⟩
    let p' : Path b b :=
      { toFun := fun t => Sum.elim (fun _ => b) id (p t)
        continuous_toFun := (continuous_const.sumElim continuous_id).comp p.continuous
        source' := by rw [p.source]; rfl
        target' := by rw [p.target]; rfl }
    refine ⟨fromPath (Path.Homotopic.Quotient.mk p'), ?_⟩
    have h : p = p'.map continuous_inr := by
      ext t
      obtain ⟨y, hy⟩ := hright t
      show p t = Sum.inr (Sum.elim (fun _ => b) id (p t))
      rw [← hy]
      rfl
    exact congrArg (fun l => fromPath (Path.Homotopic.Quotient.mk l)) h

end FundamentalGroup

namespace Knot

/-- **Linking with pushed loops of the interior.**  If all pushes `p + t ν p`, `t` in the interval
`T`, of a surface `F` miss the closed curve `K`, a map that pushes each point of `F \ C` by an
amount in `T` carries a loop to one whose linking number with `K` is given by the coordinates of
the loop and the linking numbers with the pushes of the basis by any `ε ∈ T`. -/
theorem linkingHom_push_interior_eq_sum {F C : Set (EuclideanSpace ℝ (Fin 3))}
    [PathConnectedSpace F] {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν : ContDiff ℝ ∞ ν) {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (g : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, b i = Additive.ofMul (Abelianization.of (g i)))
    {T : Set ℝ} (hT : Convex ℝ T)
    (hoff : ∀ t ∈ T, ∀ p ∈ F, p + t • ν p ∉ range K) {ε : ℝ} (hε : ε ∈ T)
    (f : C(↥(F \ C), ↥(range K)ᶜ))
    (hf : ∀ p, ∃ s ∈ T, (f p : EuclideanSpace ℝ (Fin 3)) = p + s • ν p)
    (y : ↥(F \ C)) (q : Path (inclDiff F C y) x₀) (γ : FundamentalGroup ↥(F \ C) y) :
    Multiplicative.toAdd (linkingHom hK hp (f y) (FundamentalGroup.map f y γ)) =
      ∑ j, b.repr (Additive.ofMul (Abelianization.of
          (FundamentalGroup.fundamentalGroupMulEquivOfPath q
            (FundamentalGroup.map (inclDiff F C) y γ)))) j *
        curveLinkingNumber K (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • ν (a j (Circle.exp t))) := by
  have hνc : Continuous ν := hν.continuous
  let P : C(F, ↥(range K)ᶜ) :=
    ⟨fun p => ⟨(p : EuclideanSpace ℝ (Fin 3)) + ε • ν p, hoff ε hε p p.2⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  rw [linkingHom_map_eq_of_segment hK hp f (P.comp (inclDiff F C)) ?_ y γ]
  · have h := linkingHom_map_push_eq_sum hν hK hp a hsm g hrep b hb ε P (fun p => rfl)
      (inclDiff F C y) q (FundamentalGroup.map (inclDiff F C) y γ)
    rw [← h]
    induction γ using Quotient.inductionOn with
    | _ p => rfl
  · intro x t ht
    obtain ⟨s, hs, hfx⟩ := hf x
    have e : (1 - t) • (f x : EuclideanSpace ℝ (Fin 3)) +
        t • ((P.comp (inclDiff F C)) x : EuclideanSpace ℝ (Fin 3)) =
        (x : EuclideanSpace ℝ (Fin 3)) + ((1 - t) • s + t • ε) • ν x := by
      rw [hfx]
      show (1 - t) • ((x : EuclideanSpace ℝ (Fin 3)) + s • ν x) +
        t • ((x : EuclideanSpace ℝ (Fin 3)) + ε • ν x) = _
      simp only [smul_eq_mul]
      module
    rw [e]
    exact hoff _ (hT hs hε (by linarith [ht.2]) ht.1 (by ring)) _ x.2.1

/-- **The block linking matrix of two surfaces of a knot that meet in the knot.**  Let `F`, `F'`
be Seifert surfaces of a knot that meet in it only, with unit normal fields that point into the
open set `W` and away from the disjoint open set `O`, these covering the complement of `F ∪ F'`.
For bases of curves off the knot, with matrices `S`, `S'`, and `X i j = lk (a i, a' j)`, the
matrix `Q` of blocks `S`, `X`, `Xᵀ`, `S'` admits `Y` with `Q Y = Q` and `Qᵀ Y = 0`. -/
theorem exists_block_projection_of_sides {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F F' W O : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hKF : IsSeifertSurface K F) (hKF' : IsSeifertSurface K F')
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (hν' : ContDiff ℝ ∞ ν') (hunit' : ∀ p ∈ F', ‖ν' p‖ = 1)
    (ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F') → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν' (γ 0)) w = 0)
    (hcap : F ∩ F' = K.carrier) (hW : IsOpen W) (hO : IsOpen O) (hWO : Disjoint W O)
    (hcov : W ∪ O = (F ∪ F')ᶜ)
    (hside : ∀ p ∈ F \ K.carrier, ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • ν p ∈ W ∧ p - ε • ν p ∈ O)
    (hside' : ∀ p ∈ F' \ K.carrier, ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • ν' p ∈ W ∧ p - ε • ν' p ∈ O)
    {r : ℕ} {x₀ : F} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (haK : ∀ i z, (a i z : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier)
    (g : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, b i = Additive.ofMul (Abelianization.of (g i)))
    {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S)
    {r' : ℕ} {x₀' : F'} (a' : Fin r' → C(Circle, F'))
    (hsm' : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (haK' : ∀ i z, (a' i z : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier)
    (g' : Fin r' → FundamentalGroup F' x₀')
    (hrep' : ∀ i, FundamentalGroup.RepresentsLoop (g' i) (a' i))
    (b' : Module.Basis (Fin r') ℤ (Additive (Abelianization (FundamentalGroup F' x₀'))))
    (hb' : ∀ i, b' i = Additive.ofMul (Abelianization.of (g' i)))
    {S' : Matrix (Fin r') (Fin r') ℤ}
    (hS' : IsSeifertMatrix.OfCurves ν'
      (fun i t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S') :
    ∃ (X : Matrix (Fin r) (Fin r') ℤ) (Y : Matrix (Fin r ⊕ Fin r') (Fin r ⊕ Fin r') ℤ),
      Matrix.fromBlocks S X Xᵀ S' * Y = Matrix.fromBlocks S X Xᵀ S' ∧
        (Matrix.fromBlocks S X Xᵀ S')ᵀ * Y = 0 := by
  classical
  have hKF₀ := hKF
  obtain ⟨⟨g₀, hType⟩, hint, hedge⟩ := hKF
  obtain ⟨⟨g₀', hType'⟩, hint', hedge'⟩ := hKF'
  set C : Set (EuclideanSpace ℝ (Fin 3)) := K.carrier with hC
  have hCc : IsClosed C := K.isClosed_carrier
  have hCne : C.Nonempty := ⟨K 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hF' : IsCompact F' := isCompact_iff_compactSpace.2 hType'.compactSpace
  have : ConnectedSpace F := hType.connectedSpace
  have : ConnectedSpace F' := hType'.connectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  have : PathConnectedSpace F' := pathConnectedSpace_of_surface hint' hedge'
  have hCF : C ⊆ F := hcap ▸ inter_subset_left
  have hCF' : C ⊆ F' := hcap ▸ inter_subset_right
  have hnot : ∀ p ∈ F \ C, p ∉ F' := fun p hp hp' => hp.2 (hcap.subset ⟨hp.1, hp'⟩)
  have hnot' : ∀ p ∈ F' \ C, p ∉ F := fun p hp hp' => hp.2 (hcap.subset ⟨hp', hp.1⟩)
  -- the curves of both surfaces
  let c : Fin r ⊕ Fin r' → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun i t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
  have hcsm : ∀ s, ContDiff ℝ ∞ (c s) := by
    rintro (i | i)
    exacts [hsm i, hsm' i]
  have hc1 : ∀ s, ContDiff ℝ 1 (c s) := fun s => (hcsm s).of_le (by simp)
  have hcp : ∀ s, Function.Periodic (c s) (2 * Real.pi) := by
    rintro (i | i) t <;> simp only [c, Sum.elim_inl, Sum.elim_inr, Circle.periodic_exp t]
  have hcU : ∀ s t, c s t ∈ F ∪ F' := by
    rintro (i | i) t
    exacts [Or.inl (a i _).2, Or.inr (a' i _).2]
  -- small pushes
  obtain ⟨e₁, he₁, hcone⟩ := exists_pos_forall_add_notMem_of_cone hF hint hedge
    hν.continuous.continuousOn ho (κ := 1 / 2) (by norm_num)
  obtain ⟨e₂, he₂, hcone₂⟩ := exists_pos_forall_add_notMem_of_cone hF hint hedge
    (ν := fun p => -ν p) hν.continuous.neg.continuousOn
    (fun γ w hγ hw => by rw [inner_neg_left, ho γ w hγ hw, neg_zero]) (κ := 1 / 2) (by norm_num)
  obtain ⟨e₁', he₁', hcone'⟩ := exists_pos_forall_add_notMem_of_cone hF' hint' hedge'
    hν'.continuous.continuousOn ho' (κ := 1 / 2) (by norm_num)
  obtain ⟨e₂', he₂', hcone₂'⟩ := exists_pos_forall_add_notMem_of_cone hF' hint' hedge'
    (ν := fun p => -ν' p) hν'.continuous.neg.continuousOn
    (fun γ w hγ hw => by rw [inner_neg_left, ho' γ w hγ hw, neg_zero]) (κ := 1 / 2) (by norm_num)
  -- a distance between the curves of one surface and the other surface
  have hfar : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      (∀ i z, d < Metric.infDist (a i z : EuclideanSpace ℝ (Fin 3)) F') ∧
        ∀ i z, d < Metric.infDist (a' i z : EuclideanSpace ℝ (Fin 3)) F := by
    have main : ∀ (A : Set (EuclideanSpace ℝ (Fin 3))) (k : C(Circle, EuclideanSpace ℝ (Fin 3))),
        IsClosed A → A.Nonempty → (∀ z, k z ∉ A) →
          ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ z, d < Metric.infDist (k z) A := by
      intro A k hA hAne hk
      obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        ((Metric.continuous_infDist_pt A).comp k.continuous).continuousOn
      have hpos := (hA.notMem_iff_infDist_pos hAne).1 (hk z₀)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hpos)] with d hd z
      exact lt_of_lt_of_le hd (hz₀ (mem_univ z))
    refine (Filter.eventually_all.2 fun i => main F' ⟨fun z => (a i z : _),
        continuous_subtype_val.comp (a i).continuous⟩ hF'.isClosed (hCne.mono hCF')
          fun z => hnot _ ⟨(a i z).2, haK i z⟩).and
      (Filter.eventually_all.2 fun i => main F ⟨fun z => (a' i z : _),
        continuous_subtype_val.comp (a' i).continuous⟩ hF.isClosed (hCne.mono hCF)
          fun z => hnot' _ ⟨(a' i z).2, haK' i z⟩)
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      (∀ i j, S i j = curveLinkingNumber (c (Sum.inl i))
        (fun t => c (Sum.inl j) t + ε • ν (c (Sum.inl j) t))) ∧
      (∀ i j, S j i = curveLinkingNumber (c (Sum.inl i))
        (fun t => c (Sum.inl j) t - ε • ν (c (Sum.inl j) t))) ∧
      (∀ i j, S' i j = curveLinkingNumber (c (Sum.inr i))
        (fun t => c (Sum.inr j) t + ε • ν' (c (Sum.inr j) t))) ∧
      (∀ i j, S' j i = curveLinkingNumber (c (Sum.inr i))
        (fun t => c (Sum.inr j) t - ε • ν' (c (Sum.inr j) t))) ∧
      (∀ i z, ε < Metric.infDist (a i z : EuclideanSpace ℝ (Fin 3)) F') ∧
      ∀ i z, ε < Metric.infDist (a' i z : EuclideanSpace ℝ (Fin 3)) F := by
    have hall := hS.and ((eventually_curveLinkingNumber_sub_smul hF hint hedge hν hunit ho
      (c := fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm
      (fun i => hcp (Sum.inl i)) (fun i t => (a i (Circle.exp t)).2) hS).and (hS'.and
      ((eventually_curveLinkingNumber_sub_smul hF' hint' hedge' hν' hunit' ho'
      (c := fun i t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm'
      (fun i => hcp (Sum.inr i)) (fun i t => (a' i (Circle.exp t)).2) hS').and hfar)))
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
    exact ⟨δ, hδ, fun ε h0 h1 => hsub ⟨h0, h1⟩⟩
  set ε₀ : ℝ := min δ (min (min e₁ e₂) (min e₁' e₂')) / 2 with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hbound : ε₀ < δ ∧ ε₀ < e₁ ∧ ε₀ < e₂ ∧ ε₀ < e₁' ∧ ε₀ < e₂' := by
    have h1 := min_le_left δ (min (min e₁ e₂) (min e₁' e₂'))
    have h2 := min_le_right δ (min (min e₁ e₂) (min e₁' e₂'))
    have h3 := min_le_left (min e₁ e₂) (min e₁' e₂')
    have h4 := min_le_right (min e₁ e₂) (min e₁' e₂')
    have := min_le_left e₁ e₂
    have := min_le_right e₁ e₂
    have := min_le_left e₁' e₂'
    have := min_le_right e₁' e₂'
    have : 0 < min δ (min (min e₁ e₂) (min e₁' e₂')) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hSp, hSm, hSp', hSm', hda, hda'⟩ := hδ ε₀ hε₀pos hbound.1
  -- pushes leave the surface
  have hoff : ∀ (G : Set (EuclideanSpace ℝ (Fin 3)))
      (μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (e : ℝ),
      (∀ p ∈ G, ‖μ p‖ = 1) → ε₀ < e →
      (∀ p ∈ G, ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → ‖u‖ < e →
        1 / 2 * ‖u‖ ≤ inner ℝ (μ p) u → p + u ∉ G) →
      ∀ t : ℝ, 0 < t → t ≤ ε₀ → ∀ p ∈ G, p + t • μ p ∉ G := by
    intro G μ e hμ he hcn t ht hte p hp
    have hn : ‖t • μ p‖ = t := by rw [norm_smul, hμ p hp, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    refine hcn p hp _ (by rw [← norm_ne_zero_iff, hn]; exact ht.ne') (by rw [hn]; linarith) ?_
    rw [hn, inner_smul_right, real_inner_self_eq_norm_sq, hμ p hp]
    linarith
  have hofp := hoff F ν e₁ hunit hbound.2.1 hcone
  have hofm : ∀ t : ℝ, 0 < t → t ≤ ε₀ → ∀ p ∈ F, p - t • ν p ∉ F := fun t ht hte p hp => by
    simpa [sub_eq_add_neg] using hoff F (fun p => -ν p) e₂
      (fun q hq => by rw [norm_neg, hunit q hq]) hbound.2.2.1 hcone₂ t ht hte p hp
  have hofp' := hoff F' ν' e₁' hunit' hbound.2.2.2.1 hcone'
  have hofm' : ∀ t : ℝ, 0 < t → t ≤ ε₀ → ∀ p ∈ F', p - t • ν' p ∉ F' := fun t ht hte p hp => by
    simpa [sub_eq_add_neg] using hoff F' (fun p => -ν' p) e₂'
      (fun q hq => by rw [norm_neg, hunit' q hq]) hbound.2.2.2.2 hcone₂' t ht hte p hp
  -- the collars
  obtain ⟨Φ₁, hΦ₁, hΦ₁0, hΦ₁d, hΦ₁p, hΦ₁m⟩ := exists_bicollar_real_away hCc hCne hint hν hunit ho
    hF'.isClosed hCF' hnot hε₀pos
  obtain ⟨Φ₂, hΦ₂, hΦ₂0, hΦ₂d, hΦ₂p, hΦ₂m⟩ := exists_bicollar_real_away hCc hCne hint' hν' hunit'
    ho' hF.isClosed hCF hnot' hε₀pos
  let A : Set ↥(Cᶜ) := {x | (x : EuclideanSpace ℝ (Fin 3)) ∉ F ∧ (x : EuclideanSpace ℝ (Fin 3)) ∉ F'}
  let Φ : (↥(F \ C) ⊕ ↥(F' \ C)) × ℝ → ↥(Cᶜ) :=
    Sum.elim Φ₁ Φ₂ ∘ Homeomorph.sumProdDistrib
  have hnear : ∀ {G : Set (EuclideanSpace ℝ (Fin 3))} {p x : EuclideanSpace ℝ (Fin 3)},
      ‖x - p‖ < Metric.infDist p G / 2 → x ∉ G := by
    intro G p x h hx
    have h1 := Metric.infDist_le_dist_of_mem (x := p) hx
    rw [dist_eq_norm, norm_sub_rev] at h1
    linarith [norm_nonneg (x - p)]
  have hΦ : Topology.IsOpenEmbedding Φ := by
    refine Topology.IsOpenEmbedding.comp ?_ Homeomorph.sumProdDistrib.isOpenEmbedding
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hΦ₁.continuous.sumElim hΦ₂.continuous) ?_ (hΦ₁.isOpenMap.sumElim hΦ₂.isOpenMap)
    refine Function.Injective.sumElim hΦ₁.injective hΦ₂.injective fun u v huv => ?_
    have h1 := hΦ₁d u.1 u.2
    have h2 := hΦ₂d v.1 v.2
    rw [Prod.mk.eta, huv] at h1
    rw [Prod.mk.eta] at h2
    have h3 := Metric.infDist_le_dist_of_mem (x := (u.1 : EuclideanSpace ℝ (Fin 3))) v.1.2.1
    have h4 := Metric.infDist_le_dist_of_mem (x := (v.1 : EuclideanSpace ℝ (Fin 3))) u.1.2.1
    have h5 := dist_triangle_right (u.1 : EuclideanSpace ℝ (Fin 3)) v.1
      ((Φ₂ v : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3))
    rw [dist_comm] at h4
    rw [dist_comm (u.1 : EuclideanSpace ℝ (Fin 3)) ((Φ₂ v : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)),
      dist_comm (v.1 : EuclideanSpace ℝ (Fin 3)) ((Φ₂ v : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3))] at h5
    simp only [dist_eq_norm] at h1 h2 h3 h4 h5
    linarith
  have hoffA : ∀ (z : (↥(F \ C) ⊕ ↥(F' \ C)) × ℝ), z.2 ≠ 0 → Φ z ∈ A := by
    rintro ⟨p | p, t⟩ ht
    · refine ⟨fun hmem => ht ?_, hnear (hΦ₁d p t)⟩
      have e : Φ₁ (⟨_, hmem, (Φ₁ (p, t)).2⟩, 0) = Φ₁ (p, t) := Subtype.ext (hΦ₁0 _)
      exact (congrArg Prod.snd (hΦ₁.injective e)).symm
    · refine ⟨hnear (hΦ₂d p t), fun hmem => ht ?_⟩
      have e : Φ₂ (⟨_, hmem, (Φ₂ (p, t)).2⟩, 0) = Φ₂ (p, t) := Subtype.ext (hΦ₂0 _)
      exact (congrArg Prod.snd (hΦ₂.injective e)).symm
  have hAo : IsOpen A := (hF.isClosed.isOpen_compl.preimage continuous_subtype_val).inter
    (hF'.isClosed.isOpen_compl.preimage continuous_subtype_val)
  have hcut : Aᶜ = Φ '' {z | z.2 = 0} := by
    ext x
    constructor
    · intro hx
      by_cases h : (x : EuclideanSpace ℝ (Fin 3)) ∈ F
      · exact ⟨(Sum.inl ⟨x, h, x.2⟩, 0), rfl, Subtype.ext (hΦ₁0 _)⟩
      · have h' : (x : EuclideanSpace ℝ (Fin 3)) ∈ F' := by
          by_contra h'
          exact hx ⟨h, h'⟩
        exact ⟨(Sum.inr ⟨x, h', x.2⟩, 0), rfl, Subtype.ext (hΦ₂0 _)⟩
    · rintro ⟨⟨p | p, t⟩, (rfl : t = 0), rfl⟩ hx
      · exact hx.1 (by show ((Φ₁ (p, 0) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ F
                       rw [hΦ₁0]; exact p.2.1)
      · exact hx.2 (by show ((Φ₂ (p, 0) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ F'
                       rw [hΦ₂0]; exact p.2.1)
  let ip : C(↥(F \ C) ⊕ ↥(F' \ C), ↥A) :=
    ⟨fun p => ⟨Φ (p, 1), hoffA (p, 1) one_ne_zero⟩,
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let im : C(↥(F \ C) ⊕ ↥(F' \ C), ↥A) :=
    ⟨fun p => ⟨Φ (p, -1), hoffA (p, -1) (by norm_num)⟩,
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hipW : ∀ p, ((ip p : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ W ∧
      ((im p : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ O := by
    rintro (p | p)
    · obtain ⟨s, hs, hsε, hsD, he⟩ := hΦ₁p p
      obtain ⟨s', hs', hsε', hsD', he'⟩ := hΦ₁m p
      have h := fun {s : ℝ} hs hsε hsD => add_smul_mem_and_sub_smul_mem_of_eventually hW hO hWO
        hcov hunit hofp hofm p.2.1 (hside p p.2) (s := s) hs hsε hsD
      constructor
      · show ((Φ₁ (p, 1) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ W
        rw [he]
        exact (h hs hsε hsD).1
      · show ((Φ₁ (p, -1) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ O
        rw [he']
        exact (h hs' hsε' hsD').2
    · obtain ⟨s, hs, hsε, hsD, he⟩ := hΦ₂p p
      obtain ⟨s', hs', hsε', hsD', he'⟩ := hΦ₂m p
      have h := fun {s : ℝ} hs hsε hsD => add_smul_mem_and_sub_smul_mem_of_eventually
        (F := F') (D := F) hW hO hWO (by rw [hcov, union_comm]) hunit' hofp' hofm' p.2.1
        (hside' p p.2) (s := s) hs hsε hsD
      constructor
      · show ((Φ₂ (p, 1) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ W
        rw [he]
        exact (h hs hsε hsD).1
      · show ((Φ₂ (p, -1) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ O
        rw [he']
        exact (h hs' hsε' hsD').2
  -- the linking vectors
  let incl : ∀ s, C(↥A, ↥(range (c s))ᶜ) := fun s =>
    ⟨fun x => ⟨((x : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)), fun ⟨t, ht⟩ => by
        rcases hcU s t with h | h
        · exact x.2.1 (ht ▸ h)
        · exact x.2.2 (ht ▸ h)⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
  let lkv : ∀ u : A, FundamentalGroup A u →* Multiplicative (Fin r ⊕ Fin r' → ℤ) := fun u =>
    MonoidHom.mk' (fun γ => Multiplicative.ofAdd fun s => Multiplicative.toAdd
      (linkingHom (hc1 s) (hcp s) (incl s u) (FundamentalGroup.map (incl s) u γ)))
      fun γ γ' => by
        rw [← ofAdd_add]
        refine congrArg Multiplicative.ofAdd (funext fun s => ?_)
        rw [map_mul, map_mul, toAdd_mul, Pi.add_apply]
  have hlkv : ∀ {u u' : A} (p : Path u u') (γ : FundamentalGroup A u),
      lkv u' (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ) = lkv u γ := by
    intro u u' p γ
    refine congrArg Multiplicative.ofAdd (funext fun s => ?_)
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, linkingHom_mulEquivOfPath]
  let X : Matrix (Fin r) (Fin r') ℤ :=
    Matrix.of fun i j => curveLinkingNumber (c (Sum.inl i)) (c (Sum.inr j))
  have hX : ∀ i j, curveLinkingNumber (c (Sum.inr j)) (c (Sum.inl i)) = X i j := by
    intro i j
    show _ = curveLinkingNumber _ _
    unfold curveLinkingNumber
    rw [linkingIntegral_symm (hc1 _) (hc1 _) fun s t h => by
      have h' : (a' j (Circle.exp s) : EuclideanSpace ℝ (Fin 3)) = a i (Circle.exp t) := h
      exact hnot' _ ⟨(a' j (Circle.exp s)).2, haK' j _⟩ (h' ▸ (a i (Circle.exp t)).2)]
  refine ⟨X, ?_⟩
  set Q : Matrix (Fin r ⊕ Fin r') (Fin r ⊕ Fin r') ℤ := Matrix.fromBlocks S X Xᵀ S' with hQ
  -- the values on the pushes of the loops of the two interiors
  have hcoord : ∀ (y : ↥(F \ C)) (γ : FundamentalGroup ↥(F \ C) y)
      (q : Path (inclDiff F C y) x₀),
      let z : Fin r ⊕ Fin r' → ℤ := Sum.elim (fun j => b.repr (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q
          (FundamentalGroup.map (inclDiff F C) y γ)))) j) 0
      lkv (ip (Sum.inl y)) (FundamentalGroup.map (ip.comp ⟨Sum.inl, continuous_inl⟩) y γ) =
          Multiplicative.ofAdd (Q *ᵥ z) ∧
        lkv (im (Sum.inl y)) (FundamentalGroup.map (im.comp ⟨Sum.inl, continuous_inl⟩) y γ) =
          Multiplicative.ofAdd (Qᵀ *ᵥ z) := by
    intro y γ q z
    have key : ∀ (s : Fin r ⊕ Fin r') (T : Set ℝ) (ε : ℝ)
        (k : C(↥(F \ C) ⊕ ↥(F' \ C), ↥A)), Convex ℝ T →
        (∀ t ∈ T, ∀ p ∈ F, p + t • ν p ∉ range (c s)) → ε ∈ T →
        (∀ p, ∃ t ∈ T, ((k (Sum.inl p) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) = p + t • ν p) →
        Multiplicative.toAdd (lkv (k (Sum.inl y))
            (FundamentalGroup.map (k.comp ⟨Sum.inl, continuous_inl⟩) y γ)) s =
          ∑ j, z (Sum.inl j) * curveLinkingNumber (c s)
            (fun t => c (Sum.inl j) t + ε • ν (c (Sum.inl j) t)) := by
      intro s T ε k hT hoffT hεT hk
      have h := linkingHom_push_interior_eq_sum hν (hc1 s) (hcp s) a hsm g hrep b hb hT hoffT hεT
        ((incl s).comp (k.comp ⟨Sum.inl, continuous_inl⟩)) hk y q γ
      refine Eq.trans ?_ h
      induction γ using Quotient.inductionOn with
      | _ p => rfl
    constructor
    all_goals
      refine (Multiplicative.toAdd.injective (funext fun s => ?_))
      rw [toAdd_ofAdd, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [z, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero]
      rcases s with i | i
    · rw [key (Sum.inl i) (Ioc 0 ε₀) ε₀ ip (convex_Ioc _ _)
        (fun t ht p hp ⟨u, hu⟩ => hofp t ht.1 ht.2 p hp (hu ▸ (a i (Circle.exp u)).2))
        ⟨hε₀pos, le_rfl⟩ fun p => (hΦ₁p p).imp fun t ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2.2⟩]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← hSp i j, hQ, Matrix.fromBlocks_apply₁₁, mul_comm]
        rfl
    · rw [key (Sum.inr i) (Icc (-ε₀) ε₀) 0 ip (convex_Icc _ _) ?_ ⟨by linarith, hε₀pos.le⟩
        fun p => (hΦ₁p p).imp fun t ht => ⟨⟨by linarith [ht.1], ht.2.1⟩, ht.2.2.2⟩]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [zero_smul, add_zero]
        rw [hX j i, hQ, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, mul_comm]
        rfl
      · rintro t ht p hp ⟨u, hu⟩
        have h1 : ε₀ < Metric.infDist (c (Sum.inr i) u) F := hda' i (Circle.exp u)
        have h2 := Metric.infDist_le_dist_of_mem (x := c (Sum.inr i) u) hp
        rw [hu, dist_eq_norm, add_sub_cancel_left, norm_smul, hunit p hp, mul_one,
          Real.norm_eq_abs] at h2
        rw [hu] at h1
        linarith [abs_le.2 ⟨ht.1, ht.2⟩]
    · rw [key (Sum.inl i) (Ico (-ε₀) 0) (-ε₀) im (convex_Ico _ _)
        (fun t ht p hp ⟨u, hu⟩ => hofm (-t) (by linarith [ht.2]) (by linarith [ht.1]) p hp
          (by rw [neg_smul, sub_neg_eq_add, ← hu]; exact (a i (Circle.exp u)).2))
        ⟨le_rfl, by linarith⟩
        fun p => by
          obtain ⟨t, h0, h1, -, he⟩ := hΦ₁m p
          exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [neg_smul, ← sub_eq_add_neg]; exact he⟩]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [neg_smul, ← sub_eq_add_neg]
      rw [← hSm i j, Matrix.transpose_apply, hQ, Matrix.fromBlocks_apply₁₁, mul_comm]
      rfl
    · rw [key (Sum.inr i) (Icc (-ε₀) ε₀) 0 im (convex_Icc _ _) ?_ ⟨by linarith, hε₀pos.le⟩
        fun p => by
          obtain ⟨t, h0, h1, -, he⟩ := hΦ₁m p
          exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [neg_smul, ← sub_eq_add_neg]; exact he⟩]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [zero_smul, add_zero]
        rw [hX j i, Matrix.transpose_apply, hQ, Matrix.fromBlocks_apply₁₂, mul_comm]
        rfl
      · rintro t ht p hp ⟨u, hu⟩
        have h1 : ε₀ < Metric.infDist (c (Sum.inr i) u) F := hda' i (Circle.exp u)
        have h2 := Metric.infDist_le_dist_of_mem (x := c (Sum.inr i) u) hp
        rw [hu, dist_eq_norm, add_sub_cancel_left, norm_smul, hunit p hp, mul_one,
          Real.norm_eq_abs] at h2
        rw [hu] at h1
        linarith [abs_le.2 ⟨ht.1, ht.2⟩]
  have hcoord' : ∀ (y : ↥(F' \ C)) (γ : FundamentalGroup ↥(F' \ C) y)
      (q : Path (inclDiff F' C y) x₀'),
      let z : Fin r ⊕ Fin r' → ℤ := Sum.elim 0 (fun j => b'.repr (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q
          (FundamentalGroup.map (inclDiff F' C) y γ)))) j)
      lkv (ip (Sum.inr y)) (FundamentalGroup.map (ip.comp ⟨Sum.inr, continuous_inr⟩) y γ) =
          Multiplicative.ofAdd (Q *ᵥ z) ∧
        lkv (im (Sum.inr y)) (FundamentalGroup.map (im.comp ⟨Sum.inr, continuous_inr⟩) y γ) =
          Multiplicative.ofAdd (Qᵀ *ᵥ z) := by
    intro y γ q z
    have key : ∀ (s : Fin r ⊕ Fin r') (T : Set ℝ) (ε : ℝ)
        (k : C(↥(F \ C) ⊕ ↥(F' \ C), ↥A)), Convex ℝ T →
        (∀ t ∈ T, ∀ p ∈ F', p + t • ν' p ∉ range (c s)) → ε ∈ T →
        (∀ p, ∃ t ∈ T, ((k (Sum.inr p) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) = p + t • ν' p) →
        Multiplicative.toAdd (lkv (k (Sum.inr y))
            (FundamentalGroup.map (k.comp ⟨Sum.inr, continuous_inr⟩) y γ)) s =
          ∑ j, z (Sum.inr j) * curveLinkingNumber (c s)
            (fun t => c (Sum.inr j) t + ε • ν' (c (Sum.inr j) t)) := by
      intro s T ε k hT hoffT hεT hk
      have h := linkingHom_push_interior_eq_sum hν' (hc1 s) (hcp s) a' hsm' g' hrep' b' hb' hT
        hoffT hεT ((incl s).comp (k.comp ⟨Sum.inr, continuous_inr⟩)) hk y q γ
      refine Eq.trans ?_ h
      induction γ using Quotient.inductionOn with
      | _ p => rfl
    have hfar' : ∀ i, ∀ t ∈ Icc (-ε₀) ε₀, ∀ p ∈ F', p + t • ν' p ∉ range (c (Sum.inl i)) := by
      rintro i t ht p hp ⟨u, hu⟩
      have h1 : ε₀ < Metric.infDist (c (Sum.inl i) u) F' := hda i (Circle.exp u)
      have h2 := Metric.infDist_le_dist_of_mem (x := c (Sum.inl i) u) hp
      rw [hu, dist_eq_norm, add_sub_cancel_left, norm_smul, hunit' p hp, mul_one,
        Real.norm_eq_abs] at h2
      rw [hu] at h1
      linarith [abs_le.2 ⟨ht.1, ht.2⟩]
    constructor
    all_goals
      refine (Multiplicative.toAdd.injective (funext fun s => ?_))
      rw [toAdd_ofAdd, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [z, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add]
      rcases s with i | i
    · rw [key (Sum.inl i) (Icc (-ε₀) ε₀) 0 ip (convex_Icc _ _) (hfar' i)
        ⟨by linarith, hε₀pos.le⟩
        fun p => (hΦ₂p p).imp fun t ht => ⟨⟨by linarith [ht.1], ht.2.1⟩, ht.2.2.2⟩]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [zero_smul, add_zero]
      rw [hQ, Matrix.fromBlocks_apply₁₂, mul_comm]
      rfl
    · rw [key (Sum.inr i) (Ioc 0 ε₀) ε₀ ip (convex_Ioc _ _)
        (fun t ht p hp ⟨u, hu⟩ => hofp' t ht.1 ht.2 p hp (hu ▸ (a' i (Circle.exp u)).2))
        ⟨hε₀pos, le_rfl⟩ fun p => (hΦ₂p p).imp fun t ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2.2⟩]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← hSp' i j, hQ, Matrix.fromBlocks_apply₂₂, mul_comm]
        rfl
    · rw [key (Sum.inl i) (Icc (-ε₀) ε₀) 0 im (convex_Icc _ _) (hfar' i)
        ⟨by linarith, hε₀pos.le⟩
        fun p => by
          obtain ⟨t, h0, h1, -, he⟩ := hΦ₂m p
          exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [neg_smul, ← sub_eq_add_neg]; exact he⟩]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [zero_smul, add_zero]
      rw [Matrix.transpose_apply, hQ, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, mul_comm]
      rfl
    · rw [key (Sum.inr i) (Ico (-ε₀) 0) (-ε₀) im (convex_Ico _ _)
        (fun t ht p hp ⟨u, hu⟩ => hofm' (-t) (by linarith [ht.2]) (by linarith [ht.1]) p hp
          (by rw [neg_smul, sub_neg_eq_add, ← hu]; exact (a' i (Circle.exp u)).2))
        ⟨le_rfl, by linarith⟩
        fun p => by
          obtain ⟨t, h0, h1, -, he⟩ := hΦ₂m p
          exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [neg_smul, ← sub_eq_add_neg]; exact he⟩]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [neg_smul, ← sub_eq_add_neg]
      rw [← hSm' i j, Matrix.transpose_apply, hQ, Matrix.fromBlocks_apply₂₂, mul_comm]
      rfl
  -- the family on the two sides
  let φlin : (Fin r ⊕ Fin r' → ℤ) →+
      (Fin r ⊕ Fin r' → ℤ) × (Fin r ⊕ Fin r' → ℤ) :=
    AddMonoidHom.mk' (fun z => (Q *ᵥ z, -(Qᵀ *ᵥ z))) fun z z' => by
      simp [Matrix.mulVec_add, add_comm]
  let N := φlin.range
  let π := QuotientAddGroup.mk' N
  let inW : Multiplicative (Fin r ⊕ Fin r' → ℤ) →* Multiplicative (_ ⧸ N) :=
    AddMonoidHom.toMultiplicative (π.comp (AddMonoidHom.inl _ _))
  let inO : Multiplicative (Fin r ⊕ Fin r' → ℤ) →* Multiplicative (_ ⧸ N) :=
    AddMonoidHom.toMultiplicative (π.comp (AddMonoidHom.inr _ _))
  let f : ∀ u : A, FundamentalGroup A u →* Multiplicative (_ ⧸ N) := fun u =>
    if ((u : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ W then inW.comp (lkv u) else inO.comp (lkv u)
  have hsideconst : ∀ {u u' : A}, Path u u' →
      (((u : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ W ↔
        ((u' : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ W) := by
    intro u u' p
    have hpre : IsPreconnected
        (range fun t => (((p t : A) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3))) :=
      isPreconnected_range ((continuous_subtype_val.comp continuous_subtype_val).comp p.continuous)
    have hsub : (range fun t => (((p t : A) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3))) ⊆ W ∪ O := by
      rintro _ ⟨t, rfl⟩
      rw [hcov]
      exact fun h => h.elim (p t).2.1 (p t).2.2
    constructor
    · intro h
      simpa using hpre.subset_left_of_subset_union hW hO hWO hsub
        ⟨_, ⟨0, rfl⟩, by simpa using h⟩ ⟨1, rfl⟩
    · intro h
      simpa using hpre.subset_left_of_subset_union hW hO hWO hsub
        ⟨_, ⟨1, rfl⟩, by simpa using h⟩ ⟨0, rfl⟩
  have hf : ∀ {u u' : A} (p : Path u u') (γ : FundamentalGroup A u),
      f u' (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ) = f u γ := by
    intro u u' p γ
    by_cases h : ((u : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ W
    · simp only [f, if_pos h, if_pos ((hsideconst p).1 h), MonoidHom.comp_apply, hlkv]
    · simp only [f, if_neg h, if_neg fun h' => h ((hsideconst p).2 h'), MonoidHom.comp_apply, hlkv]
  have hfip : ∀ (p : ↥(F \ C) ⊕ ↥(F' \ C)), f (ip p) = inW.comp (lkv (ip p)) := fun p =>
    if_pos (hipW p).1
  have hfim : ∀ (p : ↥(F \ C) ⊕ ↥(F' \ C)), f (im p) = inO.comp (lkv (im p)) := fun p =>
    if_neg (disjoint_right.1 hWO (hipW p).2)
  have hagree : ∀ z, inO (Multiplicative.ofAdd (Qᵀ *ᵥ z)) = inW (Multiplicative.ofAdd (Q *ᵥ z)) := by
    intro z
    refine congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq).2 ⟨z, ?_⟩)
    simp [φlin]
  have hflat : ∀ (b₀ : ↥(F \ C) ⊕ ↥(F' \ C))
      (γ : FundamentalGroup (↥(F \ C) ⊕ ↥(F' \ C)) b₀),
      f (im b₀) (FundamentalGroup.map im b₀ γ) = f (ip b₀) (FundamentalGroup.map ip b₀ γ) := by
    rintro (y | y) γ
    · obtain ⟨γ', rfl⟩ := FundamentalGroup.exists_map_inl_eq γ
      obtain ⟨h1, h2⟩ := hcoord y γ' (PathConnectedSpace.somePath _ _)
      rw [hfip, hfim, MonoidHom.comp_apply, MonoidHom.comp_apply]
      have e1 : FundamentalGroup.map im (Sum.inl y)
          (FundamentalGroup.map ⟨Sum.inl, continuous_inl⟩ y γ') =
          FundamentalGroup.map (im.comp ⟨Sum.inl, continuous_inl⟩) y γ' := by
        induction γ' using Quotient.inductionOn with
        | _ p => rfl
      have e2 : FundamentalGroup.map ip (Sum.inl y)
          (FundamentalGroup.map ⟨Sum.inl, continuous_inl⟩ y γ') =
          FundamentalGroup.map (ip.comp ⟨Sum.inl, continuous_inl⟩) y γ' := by
        induction γ' using Quotient.inductionOn with
        | _ p => rfl
      rw [e1, e2]
      exact (congrArg inO h2).trans ((hagree _).trans (congrArg inW h1).symm)
    · obtain ⟨γ', rfl⟩ := FundamentalGroup.exists_map_inr_eq γ
      obtain ⟨h1, h2⟩ := hcoord' y γ' (PathConnectedSpace.somePath _ _)
      rw [hfip, hfim, MonoidHom.comp_apply, MonoidHom.comp_apply]
      have e1 : FundamentalGroup.map im (Sum.inr y)
          (FundamentalGroup.map ⟨Sum.inr, continuous_inr⟩ y γ') =
          FundamentalGroup.map (im.comp ⟨Sum.inr, continuous_inr⟩) y γ' := by
        induction γ' using Quotient.inductionOn with
        | _ p => rfl
      have e2 : FundamentalGroup.map ip (Sum.inr y)
          (FundamentalGroup.map ⟨Sum.inr, continuous_inr⟩ y γ') =
          FundamentalGroup.map (ip.comp ⟨Sum.inr, continuous_inr⟩) y γ' := by
        induction γ' using Quotient.inductionOn with
        | _ p => rfl
      rw [e1, e2]
      exact (congrArg inO h2).trans ((hagree _).trans (congrArg inW h1).symm)
  obtain ⟨φ, -, hφA⟩ := VanKampen.exists_family_extension_of_collar hΦ hAo hcut f hf ip im
    (fun _ => rfl) (fun _ => rfl) hflat
  have hone : ∀ (u : A) (γ : FundamentalGroup A u), f u γ = 1 := by
    intro u γ
    rw [← hφA u γ]
    exact map_eq_one_of_componentLinkingHom_eq_one K (φ (u : ↥(Cᶜ)))
      (componentLinkingHom_map_eq_one_of_notMem hKF₀ (Y := ↥A)
        ⟨Subtype.val, continuous_subtype_val⟩ (fun x => x.2.1) u γ)
  -- the loops of the basis curves pushed into `O`
  have hcol : ∀ s : Fin r ⊕ Fin r', ∃ z : Fin r ⊕ Fin r' → ℤ,
      Q *ᵥ z = 0 ∧ -(Qᵀ *ᵥ z) = Qᵀ *ᵥ Pi.single s 1 := by
    have hN : ∀ v, inO (Multiplicative.ofAdd v) = 1 → ∃ z, Q *ᵥ z = 0 ∧ -(Qᵀ *ᵥ z) = v := by
      intro v hv
      obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).1 (congrArg Multiplicative.toAdd hv)
      exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩
    rintro (j | j)
    · let d : C(Circle, ↥(F \ C)) :=
        ⟨fun z => ⟨(a j z : EuclideanSpace ℝ (Fin 3)), (a j z).2, haK j z⟩,
          (continuous_subtype_val.comp (a j).continuous).subtype_mk _⟩
      let γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop d))
      have hγ : FundamentalGroup.RepresentsLoop γ d :=
        FundamentalGroup.representsLoop_fromPath _ _ fun t => rfl
      let q : Path (inclDiff F C (d 1)) x₀ := PathConnectedSpace.somePath _ _
      obtain ⟨-, h2⟩ := hcoord (d 1) γ q
      have hclass : Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath q
          (FundamentalGroup.map (inclDiff F C) (d 1) γ)) = Abelianization.of (g j) := by
        refine FundamentalGroup.RepresentsLoop.map_eq (ℓ := a j) Abelianization.of
          ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 ?_) (hrep j)
        exact hγ.map (inclDiff F C)
      rw [hclass, ← hb j, Module.Basis.repr_self] at h2
      have hz : (Sum.elim (fun k => (Finsupp.single j (1 : ℤ)) k) 0 : Fin r ⊕ Fin r' → ℤ) =
          Pi.single (Sum.inl j) 1 := by
        funext s
        rcases s with k | k <;> simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [hz] at h2
      refine hN _ ?_
      rw [← h2, ← MonoidHom.comp_apply, ← hfim, hone]
    · let d : C(Circle, ↥(F' \ C)) :=
        ⟨fun z => ⟨(a' j z : EuclideanSpace ℝ (Fin 3)), (a' j z).2, haK' j z⟩,
          (continuous_subtype_val.comp (a' j).continuous).subtype_mk _⟩
      let γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop d))
      have hγ : FundamentalGroup.RepresentsLoop γ d :=
        FundamentalGroup.representsLoop_fromPath _ _ fun t => rfl
      let q : Path (inclDiff F' C (d 1)) x₀' := PathConnectedSpace.somePath _ _
      obtain ⟨-, h2⟩ := hcoord' (d 1) γ q
      have hclass : Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath q
          (FundamentalGroup.map (inclDiff F' C) (d 1) γ)) = Abelianization.of (g' j) := by
        refine FundamentalGroup.RepresentsLoop.map_eq (ℓ := a' j) Abelianization.of
          ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 ?_) (hrep' j)
        exact hγ.map (inclDiff F' C)
      rw [hclass, ← hb' j, Module.Basis.repr_self] at h2
      have hz : (Sum.elim 0 (fun k => (Finsupp.single j (1 : ℤ)) k) : Fin r ⊕ Fin r' → ℤ) =
          Pi.single (Sum.inr j) 1 := by
        funext s
        rcases s with k | k <;> simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [hz] at h2
      refine hN _ ?_
      rw [← h2, ← MonoidHom.comp_apply, ← hfim, hone]
  choose z hz1 hz2 using hcol
  refine ⟨Matrix.of fun k s => (Pi.single s (1 : ℤ) : Fin r ⊕ Fin r' → ℤ) k + z s k, ?_, ?_⟩
  · ext i s
    have h := congrFun (hz1 s) i
    show (Q *ᵥ ((Pi.single s (1 : ℤ) : Fin r ⊕ Fin r' → ℤ) + z s)) i = Q i s
    rw [Matrix.mulVec_add, Pi.add_apply, h, Pi.zero_apply, add_zero, Matrix.mulVec_single_one]
    rfl
  · ext i s
    have h := congrFun (hz2 s) i
    show (Qᵀ *ᵥ ((Pi.single s (1 : ℤ) : Fin r ⊕ Fin r' → ℤ) + z s)) i = 0
    rw [Matrix.mulVec_add, Pi.add_apply, ← h, Pi.neg_apply, neg_add_cancel]

/-- **Two Seifert surfaces that meet in the knot only have the same signature.**  The surfaces
cut space into two sides; the positive normal of each points to one side all along it. -/
theorem signature_eq_of_sides {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F F' W O : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface K F ν) (h' : IsSeifertMatrix.IsOrientedSurface K F' ν')
    (hcap : F ∩ F' = K.carrier) (hW : IsOpen W) (hO : IsOpen O) (hWO : Disjoint W O)
    (hcov : W ∪ O = (F ∪ F')ᶜ)
    (hside : ∀ p ∈ F \ K.carrier, ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • ν p ∈ W ∧ p - ε • ν p ∈ O)
    (hside' : (∀ p ∈ F' \ K.carrier, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        p + ε • ν' p ∈ W ∧ p - ε • ν' p ∈ O) ∨
      ∀ p ∈ F' \ K.carrier, ∀ᶠ ε in 𝓝[>] (0 : ℝ), p - ε • ν' p ∈ W ∧ p + ε • ν' p ∈ O)
    {r r' : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} {S' : Matrix (Fin r') (Fin r') ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) (hS' : IsSeifertMatrix.OnSurface F' ν' S') :
    ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature =
      ((S' + S'ᵀ).map (Int.cast : ℤ → ℝ)).signature := by
  obtain ⟨x₀, a, g, b, S₁, hsm, haK, hrep, hb, hS₁, -, hsig⟩ :=
    IsSeifertMatrix.exists_curves_off_knot h hS
  obtain ⟨x₀', a', g', b', S₁', hsm', haK', hrep', hb', hS₁', -, hsig'⟩ :=
    IsSeifertMatrix.exists_curves_off_knot h' hS'
  obtain ⟨hType, hint, hedge, hν, hunit, ho⟩ := h
  obtain ⟨hType', hint', hedge', hν', hunit', ho'⟩ := h'
  have ho₁ := fun γ w h1 h2 => (ho γ w h1 h2).1
  have ho₁' := fun γ w h1 h2 => (ho' γ w h1 h2).1
  have hd : ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℤ}, IsSeifertMatrix K N →
      (N + Nᵀ).det ≠ 0 := by
    intro n N hN h0
    obtain ⟨k, -, hk⟩ := hN.exists_eq_two_mul_and_det_sub_transpose
    have hodd := (LinkPoly.odd_det_add_transpose_iff N).2 (by rw [hk]; exact odd_one)
    rw [h0] at hodd
    simp at hodd
  have hnew : IsSeifertMatrix K S₁ :=
    ⟨F, ν, ⟨hType, hint, hedge, hν, hunit, ho⟩, x₀, a, b, hsm, fun i => ⟨g i, hrep i, hb i⟩, hS₁⟩
  have hnew' : IsSeifertMatrix K S₁' :=
    ⟨F', ν', ⟨hType', hint', hedge', hν', hunit', ho'⟩, x₀', a', b', hsm',
      fun i => ⟨g' i, hrep' i, hb' i⟩, hS₁'⟩
  have hd₁ := hd hnew
  have hd₁' := hd hnew'
  rw [← hsig, ← hsig']
  have hF'c : IsCompact F' := by
    obtain ⟨k, hk⟩ := hType'
    exact isCompact_iff_compactSpace.2 hk.compactSpace
  rcases hside' with hpos | hneg
  · obtain ⟨X, Y, h1, h2⟩ := exists_block_projection_of_sides ⟨hType, hint, hedge⟩
      ⟨hType', hint', hedge'⟩ hν hunit ho₁ hν' hunit' ho₁' hcap hW hO hWO hcov hside hpos
      a hsm haK g hrep b hb hS₁ a' hsm' haK' g' hrep' b' hb' hS₁'
    exact Matrix.signature_eq_of_block_projection S₁ S₁' X Y h1 h2 hd₁ hd₁'
  · have hS₂ : IsSeifertMatrix.OfCurves (fun p => -ν' p)
        (fun i t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S₁'ᵀ := by
      filter_upwards [eventually_curveLinkingNumber_sub_smul hF'c hint' hedge' hν' hunit' ho₁'
        (c := fun i t => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm'
        (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a' i (Circle.exp t)).2)
        hS₁'] with ε hε i j
      rw [Matrix.transpose_apply, hε i j]
      unfold IsSeifertMatrix.pushOff
      simp [sub_eq_add_neg]
    obtain ⟨X, Y, h1, h2⟩ := exists_block_projection_of_sides ⟨hType, hint, hedge⟩
      ⟨hType', hint', hedge'⟩ hν hunit ho₁ hν'.neg
      (fun p hp => by rw [norm_neg, hunit' p hp])
      (fun γ w h1 h2 => by rw [inner_neg_left, ho₁' γ w h1 h2, neg_zero]) hcap hW hO hWO hcov
      hside (fun p hp => by simpa [sub_eq_add_neg] using hneg p hp)
      a hsm haK g hrep b hb hS₁ a' hsm' haK' g' hrep' b' hb' hS₂
    rw [Matrix.signature_eq_of_block_projection S₁ S₁'ᵀ X Y h1 h2 hd₁
      (by rwa [Matrix.transpose_transpose, add_comm]), Matrix.transpose_transpose, add_comm S₁'ᵀ]

end Knot
