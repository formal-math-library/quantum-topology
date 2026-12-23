/-
The complex points of a family of curves near a node of a fibre.
-/
import Canon.Lemmas.AlgebraicGeometry.HolomorphicExtension.EtalePoints
import Canon.Lemmas.GromovWitten.BehrendFantechi.DoubleCover
import Canon.Lemmas.Topology.PartialHomeomorphSubsets
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Complex points near a node

Near a node of a fibre the complex points of a flat family of curves are those of a double cover
`w² = D (s, p)` of the line over the base, where `D` is holomorphic in `s` and has a double zero on
the fibre.

Route: `GromovWitten.IsNodeFrame.exists_doubleCover` is the same statement for an étale
neighbourhood of the line over the base, and étale algebras give local homeomorphisms of complex
points.

## Main definitions

* `Algebra.adjoinRootPoints`: the points of an algebra with a root adjoined.

## Main results

* `GromovWitten.IsNodeFrame.exists_openPartialHomeomorph`: the double cover.
-/

open Filter Polynomial Topology

noncomputable section

attribute [local instance] Algebra.pointTopology RingHom.ker_isPrime

namespace Algebra

/-- The points of an algebra with a root adjoined are the points with a root. -/
def adjoinRootPoints {T : Type*} [CommRing T] [Algebra ℂ T] (f : T[X]) : (AdjoinRoot f →ₐ[ℂ] ℂ) ≃ₜ
    {q : (T →ₐ[ℂ] ℂ) × ℂ | f.eval₂ q.1.toRingHom q.2 = 0} where
  toFun z := ⟨(z.comp (IsScalarTower.toAlgHom ℂ T (AdjoinRoot f)), z (AdjoinRoot.root f)), by
    have := congrArg z (AdjoinRoot.eval₂_root f)
    rwa [map_zero, ← AlgHom.coe_toRingHom, hom_eval₂] at this⟩
  invFun q := AdjoinRoot.liftAlgHom f q.1.1 q.1.2 q.2
  left_inv z := AdjoinRoot.algHom_ext' (AlgHom.ext fun _ => eval₂_C _ _) (eval₂_X _ _)
  right_inv q := Subtype.ext (Prod.ext (AlgHom.ext fun _ => eval₂_C _ _) (eval₂_X _ _))
  continuous_toFun :=
    (continuous_comp_toAlgHom.prodMk (continuous_apply_point _)).subtype_mk _
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_pi fun z => ?_)
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    refine ((continuous_eval_map p).comp continuous_subtype_val).congr fun q => ?_
    exact (eval_map _ _).trans (AdjoinRoot.liftAlgHom_mk f q.1.1 q.1.2 q.2 p).symm

end Algebra

namespace GromovWitten.IsNodeFrame

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra ℂ R] {x : R →ₐ[ℂ] ℂ}
  {s w : R}

/-- **Near a node of a fibre a family of curves is a double cover** `w² = D (s, p)` of the line over
the base, and `D` has a double zero on the fibre. -/
theorem exists_openPartialHomeomorph [Algebra ℂ A] [IsScalarTower ℂ A R] [IsNoetherianRing A]
    [Algebra.FiniteType A R] [Module.Flat A R] (h : IsNodeFrame A x s w) :
    ∃ (m D : ℂ × (A →ₐ[ℂ] ℂ) → ℂ) (e : OpenPartialHomeomorph (R →ₐ[ℂ] ℂ)
        {q : ℂ × ℂ × (A →ₐ[ℂ] ℂ) // q.2.1 ^ 2 = D (q.1, q.2.2)}),
      (∀ᶠ q in 𝓝 ((0 : ℂ), x.comp (IsScalarTower.toAlgHom ℂ A R)), ContinuousAt m q ∧
        ContinuousAt D q ∧ AnalyticAt ℂ (fun t => m (t, q.2)) q.1 ∧
          AnalyticAt ℂ (fun t => D (t, q.2)) q.1) ∧
      analyticOrderAt (fun t => D (t, x.comp (IsScalarTower.toAlgHom ℂ A R))) 0 = 2 ∧
      m (0, x.comp (IsScalarTower.toAlgHom ℂ A R)) = 0 ∧ x ∈ e.source ∧
      ∀ y ∈ e.source, (e y : ℂ × ℂ × (A →ₐ[ℂ] ℂ)) =
        (y s, y w - m (y s, y.comp (IsScalarTower.toAlgHom ℂ A R)),
          y.comp (IsScalarTower.toAlgHom ℂ A R)) := by
  obtain ⟨T, _, _, m, d, u, v, φ, y₀, _, hφ, hyx, hf, hw, hu, hv, hmem⟩ := h.exists_doubleCover
  let : Algebra ℂ T := ((algebraMap A[X] T).comp (algebraMap ℂ A[X])).toAlgebra
  have : IsScalarTower ℂ A[X] T := .of_algebraMap_eq' rfl
  let f : T[X] := X ^ 2 - C d
  let : Algebra R (AdjoinRoot f) := φ.toAlgebra
  have : Algebra.Etale R (AdjoinRoot f) := hφ
  have hA (a : A) : φ (algebraMap A R a) = AdjoinRoot.of f (algebraMap A[X] T (C a)) := by
    rw [← hf, aeval_C]
  have : IsScalarTower ℂ R (AdjoinRoot f) := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ A R]
    exact (hA _).symm
  let z₀ : AdjoinRoot f →ₐ[ℂ] ℂ :=
    { y₀ with
      commutes' := fun c => by
        rw [IsScalarTower.algebraMap_apply ℂ R (AdjoinRoot f)]
        exact (hyx _).trans (x.commutes c) }
  have hz₀ : z₀.comp (IsScalarTower.toAlgHom ℂ R (AdjoinRoot f)) = x := AlgHom.ext hyx
  let t₀ : T →ₐ[ℂ] ℂ := z₀.comp (IsScalarTower.toAlgHom ℂ T (AdjoinRoot f))
  obtain ⟨ρ, hρ₀, hρ, -⟩ := Algebra.exists_openPartialHomeomorph_of_isEtaleAt (R := R) z₀
  obtain ⟨θ, hθ₀, hθ, ha⟩ := Algebra.exists_openPartialHomeomorph_prod (A := A) t₀
  let E : OpenPartialHomeomorph ((T →ₐ[ℂ] ℂ) × ℂ) (ℂ × ℂ × (A →ₐ[ℂ] ℂ)) :=
    (θ.prod (.refl ℂ)).trans ((Homeomorph.prodAssoc _ _ _).trans
      ((Homeomorph.refl ℂ).prodCongr (Homeomorph.prodComm _ _))).toOpenPartialHomeomorph
  let M (q : ℂ × (A →ₐ[ℂ] ℂ)) : ℂ := θ.symm q m
  let D (q : ℂ × (A →ₐ[ℂ] ℂ)) : ℂ := θ.symm q d
  have hE (q) (hq : q ∈ E.source) : q ∈ {q : (T →ₐ[ℂ] ℂ) × ℂ | f.eval₂ q.1.toRingHom q.2 = 0} ↔
      E q ∈ {q : ℂ × ℂ × (A →ₐ[ℂ] ℂ) | q.2.1 ^ 2 = D (q.1, q.2.2)} := by
    have : θ.symm (θ q.1) = q.1 := θ.left_inv hq.1.1
    change f.eval₂ _ _ = 0 ↔ q.2 ^ 2 = θ.symm (θ q.1) d
    rw [this, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    rfl
  have hz₀E : (t₀, z₀ (AdjoinRoot.root f)) ∈ E.source := ⟨⟨hθ₀, trivial⟩, trivial⟩
  have : Nonempty {q : (T →ₐ[ℂ] ℂ) × ℂ | f.eval₂ q.1.toRingHom q.2 = 0} :=
    ⟨Algebra.adjoinRootPoints f z₀⟩
  have : Nonempty {q : ℂ × ℂ × (A →ₐ[ℂ] ℂ) | q.2.1 ^ 2 = D (q.1, q.2.2)} :=
    ⟨_, (hE _ hz₀E).1 (Algebra.adjoinRootPoints f z₀).2⟩
  let G := (Algebra.adjoinRootPoints f).toOpenPartialHomeomorph.trans (E.restrictSets hE)
  have hθ' (z : AdjoinRoot f →ₐ[ℂ] ℂ)
      (hz : z.comp (IsScalarTower.toAlgHom ℂ T (AdjoinRoot f)) ∈ θ.source) :
      θ (z.comp (IsScalarTower.toAlgHom ℂ T (AdjoinRoot f))) = (z (φ s), (z.comp
        (IsScalarTower.toAlgHom ℂ R (AdjoinRoot f))).comp (IsScalarTower.toAlgHom ℂ A R)) := by
    refine Prod.ext ((hθ _ hz).1.trans ?_) (AlgHom.ext fun a => ((hθ _ hz).2 a).trans ?_)
    · exact congrArg z ((hf X).symm.trans (congrArg φ (aeval_X s)))
    · exact congrArg z (hA a).symm
  have h0 : θ t₀ = (0, x.comp (IsScalarTower.toAlgHom ℂ A R)) := by
    rw [hθ' _ hθ₀, hz₀]
    exact congrArg (·, _) ((hyx s).trans h.apply_fst)
  have hmem₀ := h0 ▸ θ.map_source hθ₀
  let p₀ := x.comp (IsScalarTower.toAlgHom ℂ A R)
  have hsymm : θ.symm (0, p₀) = t₀ := by rw [← h0, θ.left_inv hθ₀]
  have ha₀ (a : T) : AnalyticAt ℂ (fun t => θ.symm (t, p₀) a) 0 := ha _ hmem₀ a
  have hu₀ : θ.symm (0, p₀) u ≠ 0 := by rwa [hsymm]
  have hv₀ : θ.symm (0, p₀) v ≠ 0 := by rwa [hsymm]
  have hD2 : analyticOrderAt (fun t => D (t, p₀)) 0 = 2 := by
    refine ((ha₀ d).analyticOrderAt_eq_natCast (n := 2)).2
      ⟨_, (ha₀ v).div (ha₀ u) hu₀, div_ne_zero hv₀ hu₀, ?_⟩
    have hc : ContinuousAt (fun t : ℂ => (t, p₀)) 0 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (θ.open_target.mem_nhds hmem₀),
      (ha₀ u).continuousAt.eventually_ne hu₀] with t ht hut
    have hτ := hθ _ (θ.map_target ht)
    rw [θ.right_inv ht] at hτ
    have hI : u * d - v * algebraMap A[X] T X ^ 2 ∈ RingHom.ker (θ.symm (t, p₀)).toRingHom := by
      refine (Ideal.map_le_iff_le_comap.2 fun a ha' => ?_) hmem
      exact (hτ.2 a).symm.trans ha'
    have hI : θ.symm (t, p₀) (u * d - v * algebraMap A[X] T X ^ 2) = 0 := hI
    rw [map_sub, map_mul, map_mul, map_pow, ← hτ.1, sub_eq_zero] at hI
    rw [sub_zero, smul_eq_mul, Pi.div_apply, ← mul_div_assoc, eq_div_iff hut, mul_comm, hI,
      mul_comm]
  refine ⟨M, D, ρ.symm.trans G, ?_, hD2, ?_, ?_, fun y hy => ?_⟩
  · filter_upwards [θ.open_target.mem_nhds hmem₀] with q hq
    have hc := θ.symm.continuousAt hq
    exact ⟨(Algebra.continuous_apply_point m).continuousAt.comp hc,
      (Algebra.continuous_apply_point d).continuousAt.comp hc, ha q hq m, ha q hq d⟩
  · have h1 : z₀ (AdjoinRoot.root f) ^ 2 = D (0, p₀) :=
      ((hE _ hz₀E).1 (Algebra.adjoinRootPoints f z₀).2).trans (congrArg D h0)
    have h2 : D (0, p₀) = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero
      (f := fun t => D (t, p₀)) (by rw [hD2]; exact two_ne_zero)
    have h3 := (congrArg z₀ hw).symm.trans ((hyx w).trans h.apply_snd)
    rw [map_add, pow_eq_zero_iff two_ne_zero |>.1 (h1.trans h2), zero_add] at h3
    change θ.symm (0, p₀) m = 0
    rw [hsymm]
    exact h3
  · have h1 : ρ z₀ = x := (hρ z₀ hρ₀).trans hz₀
    have h2 : ρ.symm x = z₀ := by rw [← h1, ρ.left_inv hρ₀]
    refine ⟨h1 ▸ ρ.map_source hρ₀, (?_ : ρ.symm x ∈ G.source)⟩
    rw [h2]
    exact ⟨trivial, hz₀E⟩
  · have hz : (ρ.symm y).comp (IsScalarTower.toAlgHom ℂ R (AdjoinRoot f)) = y :=
      (hρ _ (ρ.map_target hy.1)).symm.trans (ρ.right_inv hy.1)
    have hyθ : (ρ.symm y).comp (IsScalarTower.toAlgHom ℂ T (AdjoinRoot f)) ∈ θ.source :=
      hy.2.2.1.1
    have h1 := hθ' (ρ.symm y) hyθ
    rw [hz] at h1
    refine (E.coe_restrictSets hE hy.2.2).trans ?_
    have h2 : (ρ.symm y) (φ s) = y s := DFunLike.congr_fun hz s
    rw [h2] at h1
    refine Prod.ext (congrArg Prod.fst h1 :) (Prod.ext ?_ (congrArg Prod.snd h1 :))
    change ρ.symm y (AdjoinRoot.root f) = y w - θ.symm (y s, _) m
    rw [← h1, θ.left_inv hyθ, eq_sub_iff_add_eq]
    exact (map_add (ρ.symm y) _ _).symm.trans ((congrArg (ρ.symm y) hw).symm.trans
      (DFunLike.congr_fun hz w))

end GromovWitten.IsNodeFrame
