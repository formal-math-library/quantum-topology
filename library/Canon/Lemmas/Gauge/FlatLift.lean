/-
Horizontal lifts for flat connections over a vector space.
-/
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.FormAlongMap
import Canon.Lemmas.Manifold.GroupODE
import Canon.Lemmas.Manifold.LieGroupModel
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Horizontal lifts of maps from a vector space for flat connections

Let `Θ_v` be a smooth family of flat connections on a smooth principal bundle and `ψ` a smooth
map to the total space from a vector space `N`.  Solving `ġ = -Θ_v(ψ̇)` on the right along the
rays gives a smooth `g : V × N → G` with `g (v, 0) = 1` for which every `u ↦ ψ u · g (v, u)` is
horizontal for `Θ_v`.

## Main results

* `PrincipalBundle.exists_horizontal_gauge`: the map `g`.
-/

open Bundle MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'}

/-- The left translate back to the identity of a right translate is the adjoint action. -/
theorem mfderiv_mul_left_inv_mul_right (h : G) (a : E) :
    (mfderiv I I (fun z : G ↦ h⁻¹ * z) h (mfderiv I I (fun z : G ↦ z * h) 1 a : E) : E) =
      LieGroup.adjoint I G h⁻¹ a := by
  have e1 := mfderiv_comp_apply_of_eq (g := fun z : G ↦ h⁻¹ * z) (f := fun z : G ↦ z * h) 1
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_mul_right (I := I) (n := ∞)).mdifferentiableAt (by simp)) (one_mul h) a
  have e2 : ((fun z : G ↦ h⁻¹ * z) ∘ fun z : G ↦ z * h) = fun z : G ↦ h⁻¹ * z * (h⁻¹)⁻¹ := by
    funext z
    simp [mul_assoc]
  rw [e2] at e1
  exact e1.symm

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Horizontal lifts.**  For a smooth family of flat connections and a smooth map `ψ` from a
vector space to the total space there is a smooth `g`, equal to `1` at the origin, with
`u ↦ ψ u · g (v, u)` horizontal for the connection of the parameter `v`. -/
theorem exists_horizontal_gauge
    {Θ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ∀ v, P.IsConnection I I' hP (Θ v))
    (hsm : ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
      fun z : V × TangentBundle I' P.E ↦ @id E (Θ z.1 z.2.1 z.2.2))
    (hflat : ∀ v p (a b : TangentSpace I' p), LieGroup.curvatureForm I I' (Θ v) p a b = 0)
    {ψ : N → P.E} (hψ : ContMDiff 𝓘(ℝ, N) I' ∞ ψ) :
    ∃ g : V × N → G, ContMDiff 𝓘(ℝ, V × N) I ∞ g ∧ (∀ v, g (v, 0) = 1) ∧
      ∀ (v : V) (u w : N), Θ v (op (g (v, u)) • ψ u)
        (mfderiv 𝓘(ℝ, N) I' (fun u' ↦ op (g (v, u')) • ψ u') u w) = 0 := by
  -- the coefficient along the rays
  set a : ℝ × V × N → E := fun z ↦
    -@id E (Θ z.2.1 (ψ (z.1 • z.2.2)) (mfderiv 𝓘(ℝ, N) I' ψ (z.1 • z.2.2) z.2.2)) with hadef
  have hmk : ContMDiff 𝓘(ℝ, N × N) 𝓘(ℝ, N).tangent ∞
      (fun z : N × N ↦ (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, N) N)) :=
    Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, N)) (M := N) (fun _ _ ↦ rfl)
      contDiff_fst.contMDiff contDiff_snd.contMDiff
  have ha : ContDiff ℝ ∞ a := by
    refine contMDiff_iff_contDiff.1 (ContMDiff.neg (G := E) ?_)
    have h1 : ContDiff ℝ ∞ (fun z : ℝ × V × N ↦ (z.1 • z.2.2, z.2.2)) :=
      (contDiff_fst.smul (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)
    exact hsm.comp (((contDiff_fst.comp contDiff_snd).contMDiff).prodMk
      ((hψ.contMDiff_tangentMap le_rfl).comp (hmk.comp h1.contMDiff)))
  obtain ⟨g, hg, hg0, hgd, -⟩ := LieGroup.exists_rightLogDeriv_solution (I := I) (G := G)
    (fun h ↦ (LieGroup.boundarylessManifold I G).isInteriorPoint' h) ha
  have hg' : ∀ (t : ℝ) (w : V × N), mfderiv 𝓘(ℝ, ℝ) I (fun τ ↦ g (τ, w)) t (1 : ℝ) =
      (mfderiv I I (fun h : G ↦ h * g (t, w)) 1 (a (t, w)) : E) := by
    intro t w
    have h := hgd t w
    rw [LieGroup.HasRightLogDerivAt] at h
    rw [h.mfderiv]
    exact (ContinuousLinearMap.toSpanSingleton_apply ℝ
      (@id E (LieGroup.rightTranslate I (g (t, w)) (a (t, w)))) (1 : ℝ)).trans (one_smul ℝ _)
  set g₁ : V × N → G := fun z ↦ g (1, z) with hg₁
  have hg₁s : ContMDiff 𝓘(ℝ, V × N) I ∞ g₁ :=
    hg.comp ((contDiff_const.prodMk contDiff_id).contMDiff)
  have hψd : MDifferentiable 𝓘(ℝ, N) I' ψ := hψ.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hA : ContMDiff (I'.prod I) I' ∞ (fun z : P.E × G ↦ op z.2 • z.1) := hP.contMDiff_smul
  -- the rays are horizontal
  have hray : ∀ (v : V) (u : N) (t : ℝ), @id E (Θ v (op (g (t, v, u)) • ψ (t • u))
      (mfderiv 𝓘(ℝ, ℝ) I' (fun τ : ℝ ↦ op (g (τ, v, u)) • ψ (τ • u)) t (1 : ℝ))) = 0 := by
    intro v u t
    have hh : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun τ : ℝ ↦ g (τ, v, u)) t :=
      (hg.comp ((contDiff_id.prodMk contDiff_const).contMDiff)).mdifferentiableAt (by simp)
    have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, N) (fun τ : ℝ ↦ τ • u) t :=
      ((contDiff_id (n := ∞)).smul contDiff_const).contMDiff.mdifferentiableAt (by simp)
    rw [(hΘ v).apply_mfderiv_smul (r := fun τ : ℝ ↦ ψ (τ • u)) (h := fun τ : ℝ ↦ g (τ, v, u))
      ((hψd _).comp t hl) hh (1 : ℝ)]
    have e1 : (mfderiv 𝓘(ℝ, ℝ) I' (fun τ : ℝ ↦ ψ (τ • u)) t (1 : ℝ) : E') =
        mfderiv 𝓘(ℝ, N) I' ψ (t • u) u := by
      have := mfderiv_comp_apply_of_eq (g := ψ) (f := fun τ : ℝ ↦ τ • u) t (hψd _) hl rfl (1 : ℝ)
      refine this.trans (congrArg _ ?_)
      rw [mfderiv_eq_fderiv]
      exact (congrArg (fun L : ℝ →L[ℝ] N ↦ L 1)
        ((hasDerivAt_id t).smul_const u).hasFDerivAt.fderiv).trans (by simp)
    have e2 : (mfderiv I I (fun z : G ↦ (g (t, v, u))⁻¹ * z) (g (t, v, u))
        (mfderiv 𝓘(ℝ, ℝ) I (fun τ : ℝ ↦ g (τ, v, u)) t (1 : ℝ)) : E) =
          LieGroup.adjoint I G (g (t, v, u))⁻¹ (a (t, v, u)) :=
      (congrArg (fun c : E ↦ (mfderiv I I (fun z : G ↦ (g (t, v, u))⁻¹ * z) (g (t, v, u)) c : E))
        (hg' t (v, u))).trans (mfderiv_mul_left_inv_mul_right _ _)
    rw [e2]
    have e3 : a (t, v, u) = -@id E (Θ v (ψ (t • u))
        (mfderiv 𝓘(ℝ, ℝ) I' (fun τ : ℝ ↦ ψ (τ • u)) t (1 : ℝ))) := by
      rw [hadef]
      exact congrArg (fun c : E' ↦ -@id E (Θ v (ψ (t • u)) c)) e1.symm
    rw [e3]
    exact (congrArg₂ (fun c d : E ↦ c + d) rfl
      (map_neg (LieGroup.adjoint I G (g (t, v, u))⁻¹) _)).trans (add_neg_cancel _)
  -- the lift is horizontal in every direction
  have hhor : ∀ (v : V) (u w : N), @id E (Θ v (op (g₁ (v, u)) • ψ u)
      (mfderiv 𝓘(ℝ, N) I' (fun u' ↦ op (g₁ (v, u')) • ψ u') u w)) = 0 := by
    intro v u w
    set R : ℝ × ℝ → P.E := fun p ↦ op (g (p.2, v, u + p.1 • w)) • ψ (p.2 • (u + p.1 • w)) with hR
    have hl : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ u + p.1 • w) :=
      contDiff_const.add (contDiff_fst.smul contDiff_const)
    have hRs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I' ∞ R := hA.comp
      ((hψ.comp (contDiff_snd.smul hl).contMDiff).prodMk
        (hg.comp (contDiff_snd.prodMk (contDiff_const.prodMk hl)).contMDiff))
    set ξ : ℝ × ℝ → E := fun p ↦
      @id E (Θ v (R p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I' R p ((1 : ℝ), (0 : ℝ)))) with hξ
    have hmk2 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
      Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) (fun _ _ ↦ rfl)
        contDiff_fst.contMDiff contDiff_snd.contMDiff
    have hξs : ContDiff ℝ ∞ ξ := contMDiff_iff_contDiff.1 ((hΘ v).contMDiff.comp
      ((hRs.contMDiff_tangentMap le_rfl).comp
        (hmk2.comp (contDiff_id.prodMk contDiff_const).contMDiff)))
    have hη : ∀ p : ℝ × ℝ,
        @id E (Θ v (R p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I' R p ((0 : ℝ), (1 : ℝ)))) = 0 := by
      rintro ⟨s, t⟩
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun τ : ℝ ↦ (s, τ)) t :=
        (contDiff_const.prodMk (contDiff_id (n := ∞))).contMDiff.mdifferentiableAt (by simp)
      have e := mfderiv_comp_apply_of_eq (g := R) (f := fun τ : ℝ ↦ (s, τ)) t
        (hRs.mdifferentiableAt (by simp)) hc rfl (1 : ℝ)
      have e' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun τ : ℝ ↦ (s, τ)) t (1 : ℝ) : ℝ × ℝ) =
          ((0 : ℝ), (1 : ℝ)) := by
        rw [mfderiv_eq_fderiv]
        exact congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ ↦ L 1)
          ((hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)).fderiv
      rw [e'] at e
      refine (congrArg (fun c : E' ↦ @id E (Θ v (R (s, t)) c)) e.symm).trans ?_
      exact hray v (u + s • w) t
    have hd0 : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ ξ (0, τ)) (0 : E) t := by
      intro t
      have hc := LieGroup.curvatureForm_mfderiv (I := I) (G := G) (hΘ v).contMDiff
        (p₀ := ((0 : ℝ), t)) (r := R) (hRs _) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
      rw [hflat v] at hc
      have e0 : (fun p : ℝ × ℝ ↦ @id E (Θ v (R p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I' R p ((0 : ℝ), (1 : ℝ))))) = fun _ ↦ (0 : E) := funext hη
      have e1 : Θ v (R ((0 : ℝ), t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I' R ((0 : ℝ), t) ((0 : ℝ), (1 : ℝ))) =
            (0 : GroupLieAlgebra I G) := hη _
      rw [e1, zero_lie, add_zero, e0, fderiv_const_apply] at hc
      simp only [zero_apply, sub_zero] at hc
      have h2 := ((hξs.differentiable (by simp)).differentiableAt
        (x := ((0 : ℝ), t))).hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id t))
      exact h2.congr_deriv hc.symm
    have hconst : ξ (0, 1) = ξ (0, 0) :=
      is_const_of_deriv_eq_zero (fun t ↦ (hd0 t).differentiableAt) (fun t ↦ (hd0 t).deriv) 1 0
    have hc : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun σ : ℝ ↦ (σ, t)) 0 := fun t ↦
      ((contDiff_id (n := ∞)).prodMk contDiff_const).contMDiff.mdifferentiableAt (by simp)
    have hstart : ∀ t : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I' R (0, t) ((1 : ℝ), (0 : ℝ)) : E') =
        mfderiv 𝓘(ℝ, ℝ) I' (R ∘ fun σ : ℝ ↦ (σ, t)) 0 (1 : ℝ) := by
      intro t
      have e := mfderiv_comp_apply_of_eq (g := R) (f := fun σ : ℝ ↦ (σ, t)) 0
        (hRs.mdifferentiableAt (by simp)) (hc t) rfl (1 : ℝ)
      have e' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun σ : ℝ ↦ (σ, t)) 0 (1 : ℝ) : ℝ × ℝ) =
          ((1 : ℝ), (0 : ℝ)) := by
        rw [mfderiv_eq_fderiv]
        exact congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ ↦ L 1)
          ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const t 0)).fderiv
      rw [e'] at e
      exact e.symm
    have h00 : ξ (0, 0) = 0 := by
      have e : (R ∘ fun σ : ℝ ↦ (σ, (0 : ℝ))) = fun _ ↦ ψ 0 := by
        funext σ
        simp [hR, hg0]
      have e2 := hstart 0
      rw [e, mfderiv_const] at e2
      exact (congrArg (fun c : E' ↦ @id E (Θ v (R (0, 0)) c)) e2).trans
        (map_zero (Θ v (R (0, 0))))
    set S : N → P.E := fun u' ↦ op (g₁ (v, u')) • ψ u' with hS
    have hSs : ContMDiff 𝓘(ℝ, N) I' ∞ S := hA.comp
      (hψ.prodMk (hg₁s.comp (contDiff_const.prodMk contDiff_id).contMDiff))
    have e : (R ∘ fun σ : ℝ ↦ (σ, (1 : ℝ))) = S ∘ fun σ : ℝ ↦ u + σ • w := by
      funext σ
      simp [hR, hS, hg₁]
    have e2 := hstart 1
    rw [e] at e2
    have hlin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, N) (fun σ : ℝ ↦ u + σ • w) 0 :=
      (contDiff_const.add ((contDiff_id (n := ∞)).smul contDiff_const)).contMDiff.mdifferentiableAt
        (by simp)
    have e3 := mfderiv_comp_apply_of_eq (g := S) (f := fun σ : ℝ ↦ u + σ • w) 0
      (hSs.mdifferentiableAt (by simp)) hlin (by simp : u + (0 : ℝ) • w = u) (1 : ℝ)
    have e4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, N) (fun σ : ℝ ↦ u + σ • w) 0 (1 : ℝ) : N) = w := by
      rw [mfderiv_eq_fderiv]
      exact (congrArg (fun L : ℝ →L[ℝ] N ↦ L 1)
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u).hasFDerivAt.fderiv).trans (by simp)
    rw [e4] at e3
    rw [e3] at e2
    have eR : R (0, 1) = op (g₁ (v, u)) • ψ u := by simp [hR, hg₁]
    calc @id E (Θ v (op (g₁ (v, u)) • ψ u) (mfderiv 𝓘(ℝ, N) I' S u w))
        = @id E (Θ v (R (0, 1)) (mfderiv 𝓘(ℝ, N) I' S u w : E')) :=
          LieGroup.form_apply_foot_congr (Θ v) eR.symm _
      _ = ξ (0, 1) := (congrArg (fun c : E' ↦ @id E (Θ v (R (0, 1)) c)) e2).symm
      _ = 0 := hconst.trans h00
  -- normalise at the origin
  have hc0 : ContMDiff 𝓘(ℝ, V × N) I ∞ (fun z : V × N ↦ (g₁ (z.1, 0))⁻¹) :=
    (hg₁s.comp (contDiff_fst.prodMk contDiff_const).contMDiff).inv
  refine ⟨fun z ↦ g₁ z * (g₁ (z.1, 0))⁻¹, hg₁s.mul hc0, fun v ↦ mul_inv_cancel _,
    fun v (u w : N) ↦ ?_⟩
  have hSd : MDifferentiableAt 𝓘(ℝ, N) I' (fun u' ↦ op (g₁ (v, u')) • ψ u') u :=
    (hA.comp (hψ.prodMk (hg₁s.comp (contDiff_const.prodMk contDiff_id).contMDiff)))
      |>.mdifferentiableAt (by simp)
  have e : (fun u' ↦ op (g₁ (v, u') * (g₁ (v, 0))⁻¹) • ψ u') =
      fun u' ↦ op (g₁ (v, 0))⁻¹ • (op (g₁ (v, u')) • ψ u') := by
    funext u'
    rw [smul_smul, ← op_mul]
  show Θ v (op (g₁ (v, u) * (g₁ (v, 0))⁻¹) • ψ u)
    (mfderiv 𝓘(ℝ, N) I' (fun u' ↦ op (g₁ (v, u') * (g₁ (v, 0))⁻¹) • ψ u') u w) = 0
  rw [e]
  have e5 := (hΘ v).apply_mfderiv_smul (h := fun _ : N ↦ (g₁ (v, 0))⁻¹) hSd
    mdifferentiableAt_const w
  rw [mfderiv_const] at e5
  refine (LieGroup.form_apply_foot_congr (Θ v) ?_ _).trans (e5.trans ?_)
  · rw [smul_smul, ← op_mul]
  · exact (congrArg₂ (fun c d : E ↦ c + d)
      ((congrArg (LieGroup.adjoint I G ((g₁ (v, 0))⁻¹)⁻¹) (hhor v u w)).trans (map_zero _))
      (map_zero _)).trans (add_zero _)

end PrincipalBundle
