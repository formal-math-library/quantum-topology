import Canon.Bordism.Higher.Comparison
import Canon.Lemmas.Bordism.Higher.BoxVertex
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The ends of embedded bordisms

The ends of a bordism that is embedded in a cell of the space of bordisms are embedded in the faces
of the cell over its first and last interval in the last direction.

## Main results

* `FurtherNotions.BordismComparison.isEmbeddedClosedManifold_map_inEnd`
* `FurtherNotions.BordismComparison.isEmbeddedClosedManifold_map_outEnd`
-/

open CategoryTheory Opposite Simplicial HigherCat HigherBord
open scoped Manifold ContDiff

namespace FurtherNotions.BordismComparison

variable {k l : ℕ} {K K' : (Fin (1 + l) → SimplexCategory)ᵒᵖ}
  {q : (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj K) _⦋0⦌}
  {p : (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj K') _⦋0⦌}
  {u v : ℝ} {M N : Unoriented.BordismB.ClosedManifold k}
  {W : Unoriented.BordismB M N} {J : W.carrier → TotalInf (1 + l) 0}

/-- The inclusion of the incoming end of a bordism is smooth. -/
theorem contMDiff_inEnd (W : Unoriented.BordismB M N) :
    ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ W.inEnd :=
  W.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The inclusion of the outgoing end of a bordism is smooth. -/
theorem contMDiff_outEnd (W : Unoriented.BordismB M N) :
    ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ W.outEnd :=
  W.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The inclusion of the incoming end of a bordism has injective differentials. -/
theorem injective_mfderiv_inEnd (W : Unoriented.BordismB M N) (x : M.carrier) :
    Function.Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) W.inEnd x) := by
  have hιs : ContMDiff (𝓡 k) ((𝓡∂ 1).prod (𝓡 k)) ∞
      (fun y : M.carrier => (Manifold.halfLineMk 0, y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hι : MDifferentiableAt (𝓡 k) ((𝓡∂ 1).prod (𝓡 k))
      (fun y : M.carrier => (Manifold.halfLineMk 0, y)) x :=
    (hιs.mdifferentiable (by simp)) x
  have hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) W.inCollar
      (Manifold.halfLineMk 0, x) :=
    (W.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp)) _
  have hd : mfderiv (𝓡 k) (𝓡∂ (k + 1)) W.inEnd x =
      (mfderiv ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) W.inCollar (Manifold.halfLineMk 0, x)).comp
        (mfderiv (𝓡 k) ((𝓡∂ 1).prod (𝓡 k)) (fun y : M.carrier => (Manifold.halfLineMk 0, y)) x) :=
    mfderiv_comp x hc hι
  rw [hd]
  have h1 : Function.Injective
      (mfderiv ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) W.inCollar (Manifold.halfLineMk 0, x)) := by
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe
      (W.isLocalDiffeomorph_inCollar (Manifold.halfLineMk 0, x)) (by simp)]
    exact ContinuousLinearEquiv.injective _
  have h2 : Function.Injective
      (mfderiv (𝓡 k) ((𝓡∂ 1).prod (𝓡 k)) (fun y : M.carrier => (Manifold.halfLineMk 0, y)) x) := by
    rw [mfderiv_prod_right]
    intro v w hvw
    exact (Prod.mk.inj hvw).2
  exact h1.comp h2

/-- The inclusion of the outgoing end of a bordism has injective differentials. -/
theorem injective_mfderiv_outEnd (W : Unoriented.BordismB M N) (x : N.carrier) :
    Function.Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) W.outEnd x) := by
  have hιs : ContMDiff (𝓡 k) ((𝓡∂ 1).prod (𝓡 k)) ∞
      (fun y : N.carrier => (Manifold.halfLineMk 0, y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hι : MDifferentiableAt (𝓡 k) ((𝓡∂ 1).prod (𝓡 k))
      (fun y : N.carrier => (Manifold.halfLineMk 0, y)) x :=
    (hιs.mdifferentiable (by simp)) x
  have hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) W.outCollar
      (Manifold.halfLineMk 0, x) :=
    (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp)) _
  have hd : mfderiv (𝓡 k) (𝓡∂ (k + 1)) W.outEnd x =
      (mfderiv ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) W.outCollar (Manifold.halfLineMk 0, x)).comp
        (mfderiv (𝓡 k) ((𝓡∂ 1).prod (𝓡 k)) (fun y : N.carrier => (Manifold.halfLineMk 0, y)) x) :=
    mfderiv_comp x hc hι
  rw [hd]
  have h1 : Function.Injective
      (mfderiv ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) W.outCollar (Manifold.halfLineMk 0, x)) := by
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe
      (W.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, x)) (by simp)]
    exact ContinuousLinearEquiv.injective _
  have h2 : Function.Injective
      (mfderiv (𝓡 k) ((𝓡∂ 1).prod (𝓡 k)) (fun y : N.carrier => (Manifold.halfLineMk 0, y)) x) := by
    rw [mfderiv_prod_right]
    intro v w hvw
    exact (Prod.mk.inj hvw).2
  exact h1.comp h2

/-- The inclusion of the incoming end of a bordism is injective. -/
theorem injective_inEnd (W : Unoriented.BordismB M N) : Function.Injective W.inEnd :=
  fun _ _ h => (Prod.mk.inj (W.injective_inCollar h)).2

/-- The inclusion of the outgoing end of a bordism is injective. -/
theorem injective_outEnd (W : Unoriented.BordismB M N) : Function.Injective W.outEnd :=
  fun _ _ h => (Prod.mk.inj (W.injective_outCollar h)).2

/-- The incoming end of an embedded bordism is an embedded closed manifold: if `J` embeds the
bordism `W` from `M` to `N` between the cuts `u` and `v` of the last direction of the vertex `q`,
and the fibre of a vertex `p` over the midpoint of its first interval is the fibre of `q` over `u`,
then the restriction of `J` to the incoming end embeds `M` at `p`. -/
theorem isEmbeddedClosedManifold_inEnd
    (h : PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) u v W J)
    (hp : PBordGamma.total p 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint p (Fin.addNat 0 l) 0} =
      PBordGamma.total q 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) = u}) :
    PBordGamma.IsEmbeddedClosedManifold p M (J ∘ W.inEnd) := by
  obtain ⟨-, r, J₀, hsm, hinj, himm, hJ, -, hri, -⟩ := h
  refine ⟨r, J₀ ∘ W.inEnd, hsm.comp (contMDiff_inEnd W), hinj.comp (injective_inEnd W),
    fun x => ?_, fun x => hJ (W.inEnd x), hri.trans hp.symm⟩
  have hd : mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) (J₀ ∘ W.inEnd) x =
      (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) J₀ (W.inEnd x)).comp
        (mfderiv (𝓡 k) (𝓡∂ (k + 1)) W.inEnd x) :=
    mfderiv_comp x ((hsm.mdifferentiable (by simp)) (W.inEnd x))
      (((contMDiff_inEnd W).mdifferentiable (by simp)) x)
  rw [hd]
  exact (himm (W.inEnd x)).comp (injective_mfderiv_inEnd W x)

/-- The outgoing end of an embedded bordism is an embedded closed manifold: if `J` embeds the
bordism `W` from `M` to `N` between the cuts `u` and `v` of the last direction of the vertex `q`,
and the fibre of a vertex `p` over the midpoint of its first interval is the fibre of `q` over `v`,
then the restriction of `J` to the outgoing end embeds `N` at `p`. -/
theorem isEmbeddedClosedManifold_outEnd
    (h : PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) u v W J)
    (hp : PBordGamma.total p 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint p (Fin.addNat 0 l) 0} =
      PBordGamma.total q 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) = v}) :
    PBordGamma.IsEmbeddedClosedManifold p N (J ∘ W.outEnd) := by
  obtain ⟨-, r, J₀, hsm, hinj, himm, hJ, -, -, hro⟩ := h
  refine ⟨r, J₀ ∘ W.outEnd, hsm.comp (contMDiff_outEnd W), hinj.comp (injective_outEnd W),
    fun x => ?_, fun x => hJ (W.outEnd x), hro.trans hp.symm⟩
  have hd : mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) (J₀ ∘ W.outEnd) x =
      (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + l) → ℝ)) J₀ (W.outEnd x)).comp
        (mfderiv (𝓡 k) (𝓡∂ (k + 1)) W.outEnd x) :=
    mfderiv_comp x ((hsm.mdifferentiable (by simp)) (W.outEnd x))
      (((contMDiff_outEnd W).mdifferentiable (by simp)) x)
  rw [hd]
  exact (himm (W.outEnd x)).comp (injective_mfderiv_outEnd W x)

/-- The fibre of a face over a midpoint: if a simplicial structure map `g` keeps the first and
the last interval in every direction but the last, then the fibre of the image of a vertex `q`
under `g` over the midpoint of its first interval in the last direction is the fibre of `q` over
the midpoint of the interval that `g` selects first. -/
theorem total_map_inter_midpoint (g : K ⟶ K')
    (q : (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj K) _⦋0⦌)
    (h0 : ∀ i, i ≠ Fin.addNat 0 l → (g.unop i).toOrderHom 0 = 0)
    (h1 : ∀ i, i ≠ Fin.addNat 0 l → (g.unop i).toOrderHom (Fin.last _) = Fin.last _) :
    PBordGamma.total ((((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).map g).app (op ⦋0⦌) q) 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint
          ((((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).map g).app (op ⦋0⦌) q) (Fin.addNat 0 l) 0} =
      PBordGamma.total q 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) =
          PBordGamma.midpoint q (Fin.addNat 0 l) ((g.unop (Fin.addNat 0 l)).toOrderHom 0)} := by
  ext y
  constructor
  · rintro ⟨hy, hmid⟩
    exact ⟨hy.1, hmid⟩
  · rintro ⟨hy, hmid⟩
    refine ⟨⟨hy, fun i => ?_⟩, hmid⟩
    have hbox := PBordGamma.total_subset_box q 0 y hy i
    by_cases hi : i = Fin.addNat 0 l
    · subst hi
      have hs : y.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
      have hmid' : y.2.1 (Fin.addNat 0 l) =
          ((PBordGamma.intervals q (Fin.addNat 0 l)).a
              ((g.unop (Fin.addNat 0 l)).toOrderHom 0) y.2.2 +
            (PBordGamma.intervals q (Fin.addNat 0 l)).b
              ((g.unop (Fin.addNat 0 l)).toOrderHom 0) y.2.2) / 2 := by
        rw [hs]
        exact hmid
      have hlt := (PBordGamma.intervals q (Fin.addNat 0 l)).lt
        ((g.unop (Fin.addNat 0 l)).toOrderHom 0) y.2.2
      have hmono := (PBordGamma.intervals q (Fin.addNat 0 l)).b_mono
        ((g.unop (Fin.addNat 0 l)).toOrderHom 0)
        ((g.unop (Fin.addNat 0 l)).toOrderHom (Fin.last _))
        ((g.unop (Fin.addNat 0 l)).toOrderHom.monotone (Fin.zero_le _)) y.2.2
      constructor
      · change (PBordGamma.intervals q (Fin.addNat 0 l)).a
          ((g.unop (Fin.addNat 0 l)).toOrderHom 0) y.2.2 < y.2.1 (Fin.addNat 0 l)
        rw [hmid']
        linarith
      · change y.2.1 (Fin.addNat 0 l) < (PBordGamma.intervals q (Fin.addNat 0 l)).b
          ((g.unop (Fin.addNat 0 l)).toOrderHom (Fin.last _)) y.2.2
        rw [hmid']
        linarith
    · constructor
      · change (PBordGamma.intervals q i).a ((g.unop i).toOrderHom 0) y.2.2 < y.2.1 i
        rw [h0 i hi]
        exact hbox.1
      · change y.2.1 i < (PBordGamma.intervals q i).b ((g.unop i).toOrderHom (Fin.last _)) y.2.2
        rw [h1 i hi]
        exact hbox.2

/-- The source of an embedded bordism embeds its incoming end: if `J` embeds the bordism `W`
from `M` to `N` at the vertex `q`, cut in the last direction at the midpoint of the first interval,
and the simplicial structure map `g` keeps the first and the last interval in every direction but
the last and selects the first interval in the last direction first, then the restriction of `J` to
the incoming end embeds `M` at the image of `q` under `g`. -/
theorem isEmbeddedClosedManifold_map_inEnd
    (h : PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) u v W J)
    (hu : u = PBordGamma.midpoint q (Fin.addNat 0 l) 0) (g : K ⟶ K')
    (h0 : ∀ i, i ≠ Fin.addNat 0 l → (g.unop i).toOrderHom 0 = 0)
    (h1 : ∀ i, i ≠ Fin.addNat 0 l → (g.unop i).toOrderHom (Fin.last _) = Fin.last _)
    (hg : (g.unop (Fin.addNat 0 l)).toOrderHom 0 = 0) :
    PBordGamma.IsEmbeddedClosedManifold
      ((((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).map g).app (op ⦋0⦌) q) M (J ∘ W.inEnd) :=
  isEmbeddedClosedManifold_inEnd h ((total_map_inter_midpoint g q h0 h1).trans (by rw [hg, hu]))

/-- The target of an embedded bordism embeds its outgoing end: if `J` embeds the bordism `W`
from `M` to `N` at the vertex `q`, cut in the last direction at the midpoint of the last interval,
and the simplicial structure map `g` keeps the first and the last interval in every direction but
the last and selects the last interval in the last direction first, then the restriction of `J` to
the outgoing end embeds `N` at the image of `q` under `g`. -/
theorem isEmbeddedClosedManifold_map_outEnd
    (h : PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 l) u v W J)
    (hv : v = PBordGamma.midpoint q (Fin.addNat 0 l) (Fin.last _)) (g : K ⟶ K')
    (h0 : ∀ i, i ≠ Fin.addNat 0 l → (g.unop i).toOrderHom 0 = 0)
    (h1 : ∀ i, i ≠ Fin.addNat 0 l → (g.unop i).toOrderHom (Fin.last _) = Fin.last _)
    (hg : (g.unop (Fin.addNat 0 l)).toOrderHom 0 = Fin.last _) :
    PBordGamma.IsEmbeddedClosedManifold
      ((((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).map g).app (op ⦋0⦌) q) N (J ∘ W.outEnd) :=
  isEmbeddedClosedManifold_outEnd h ((total_map_inter_midpoint g q h0 h1).trans
    (by rw [hg, hv]))

end FurtherNotions.BordismComparison
