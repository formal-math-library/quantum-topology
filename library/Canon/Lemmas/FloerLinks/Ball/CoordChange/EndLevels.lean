/-
The levels of a pulled back cobordism at the two spheres are links seen in charts.
-/
import Canon.FoamCategories.Ball.Linked
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PulledPaths
import Canon.Lemmas.Lasagna.GlTwo.Natural.Motions
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# The levels at the two spheres

At the height of a sphere the maps of the shell restrict to the sphere, so when the cobordism's
level there is the link of a linked ball in a chart, the level of the pulled back family is the
same link in the chart moved by the map, with the same directions as both charts are positive.

## Main results

* `FloerLinks.Ball.det_pos_of_comp_charts`: the change between two charts is positive.
* `FloerLinks.Ball.isLevelLink_pulledFamily`: the level links.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

variable {X : BallLink}

/-- Two charts of the boundary differ by a map of positive Jacobian. -/
theorem det_pos_of_comp_charts {p p' : X.space} {ψ ψ' : R3 → X.space} (hψ : X.IsChart p ψ)
    (hψ' : X.IsChart p' ψ') {h : R3 → R3} {x : R3} (hh : DifferentiableAt ℝ h x)
    (he : ψ' ∘ h =ᶠ[𝓝 x] ψ) : 0 < LinearMap.det (fderiv ℝ h x : R3 →ₗ[ℝ] R3) := by
  have hx : ψ' (h x) = ψ x := he.self_of_nhds
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (hψ.2.2.2.2.2.1.le (mem_range_self x)).1
  obtain ⟨b, hb, hbo⟩ := hψ.2.2.2.2.2.2 x ν hν
  obtain ⟨b', hb', hbo'⟩ := hψ'.2.2.2.2.2.2 (h x) ν (hx.symm ▸ hν)
  set d : R3 →ₗ[ℝ] E₄ := (mfderiv (𝓡 3) (𝓡∂ 4) ψ' (h x)).toLinearMap
  set A : R3 →ₗ[ℝ] R3 := (fderiv ℝ h x).toLinearMap
  have hm : ∀ v : R3, (mfderiv (𝓡 3) (𝓡∂ 4) ψ x v : E₄) = d (A v) := fun v => by
    rw [← he.mfderiv_eq, mfderiv_comp x ((hψ'.2.2.1 _).mdifferentiableAt (by simp))
      hh.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  -- both frames as bases of the model space
  let B : Basis (Fin 4) ℝ E₄ :=
    (show Basis (Fin (finrank ℝ E₄)) ℝ E₄ from b).reindex (finCongr finrank_euclideanSpace_fin)
  let B' : Basis (Fin 4) ℝ E₄ :=
    (show Basis (Fin (finrank ℝ E₄)) ℝ E₄ from b').reindex (finCongr finrank_euclideanSpace_fin)
  have hB : ⇑B = Fin.cons ν fun i => d (A (EuclideanSpace.single i (1 : ℝ))) := by
    funext i
    rw [Basis.reindex_apply]
    refine (hb i).trans ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact hm _
  have hB' : ⇑B' = Fin.cons ν fun i => d (EuclideanSpace.single i (1 : ℝ)) := by
    funext i
    rw [Basis.reindex_apply]
    refine (hb' i).trans ?_
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have ho₀ : (show _root_.Orientation ℝ E₄ (Fin (finrank ℝ E₄)) from X.orientation.toFun (ψ' (h x)))
      = X.orientation.toFun (ψ x) := by rw [hx]
  have ho₁ : (show Basis (Fin (finrank ℝ E₄)) ℝ E₄ from b').orientation =
      (show Basis (Fin (finrank ℝ E₄)) ℝ E₄ from b).orientation :=
    hbo'.trans (ho₀.trans hbo.symm)
  have ho : B'.orientation = B.orientation := by
    rw [Basis.orientation_reindex, Basis.orientation_reindex, ho₁]
  have hdet := (Basis.orientation_eq_iff_det_pos B' B).1 ho
  let F : R3 [⋀^Fin 3]→ₗ[ℝ] ℝ := (B'.det.curryLeft ν).compLinearMap d
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he' : ⇑e = fun i => EuclideanSpace.single i (1 : ℝ) := funext fun i => by simp [e]
  have h1 : F e = 1 := by
    show B'.det (Fin.cons ν fun i => d (e i)) = 1
    rw [he', ← hB', Basis.det_self]
  have h2 : F (A ∘ e) = LinearMap.det A := by
    rw [F.eq_smul_basis_det e, AlternatingMap.smul_apply, Basis.det_comp, Basis.det_self,
      h1, one_smul, mul_one]
  rw [← h2]
  show 0 < B'.det (Fin.cons ν fun i => d (A (e i)))
  rw [he', ← hB]
  exact hdet

/-- The map of space by which the level at height `t` is pulled back at the time `u`. -/
def levelMap (τ₀ : R3 → S₃) (F : ℝ → E₄ → E₄) (τ : R3 → S₃) (u t : ℝ) (x : R3) : R3 :=
  (pulledMap τ₀ F τ ((u, t), x)).2

variable {L M : SpaceLink} {S : Knot.LinkCobordism L.2 M.2} {q₀ q : S₃} {τ₀ τ : R3 → S₃}
  {F : ℝ → E₄ → E₄} {hF : IsShellFamily F} {hτ₀ : IsSphereChart q₀ τ₀} {hτ : IsSphereChart q τ}

/-- Two linked-ball charts, one the other moved by a map of the shell: if the level of the
cobordism at the height of a sphere is the link in the first, that of the pulled back family is
the link in the second. -/
theorem isLevelLink_pulledFamily {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t = 0 ∨ t = 1)
    {j : S₃ → X.space} {c a : LinkChart X} (hcp : c.point = j q₀)
    (hc : ∀ x, c.toFun x = j (τ₀ x))
    (ha : ∀ x, a.toFun x = j (LinkedBall.radialDir (F u (polarPoint τ (t, x)))))
    (hS : (LevelFamily.ofCobordism S).IsLevelLink t ⟨_, c.link⟩) :
    (pulledFamily S hF hτ₀ hτ).IsLevelLink (u, t) ⟨_, a.link⟩ := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  set y : R3 → E₄ := fun x => F u (polarPoint τ (t, x))
  have hy : ∀ x, y x ∈ roundShell := fun x =>
    (hF.isShellMap u hu).bijOn.mapsTo (shellAt_mem_roundShell _ htI)
  have hn : ∀ x, shellLevel (y x) = t := fun x => by
    have h := norm_shellAt (τ x) (show -1 ≤ t by linarith [htI.1])
    have hmem := shellAt_mem_roundShell (τ x) htI
    show shellLevel (F u (shellAt (τ x) t)) = t
    rcases ht with rfl | rfl
    · rw [shellLevel, ((hF.isShellMap u hu).norm_eq_half_iff _ hmem).2 (by rw [h]; norm_num)]
      norm_num
    · rw [shellLevel, ((hF.isShellMap u hu).norm_eq_one_iff _ hmem).2 (by rw [h]; norm_num)]
      norm_num
  set h : R3 → R3 := levelMap τ₀ F τ u t
  have hmap : ∀ x, pulledMap τ₀ F τ ((u, t), x) = (t, h x) := fun x => Prod.ext (hn x) rfl
  have hjc : ∀ x, LinkedBall.radialDir (y x) ≠ q₀ → c.toFun (h x) = a.toFun x := fun x hx => by
    rw [hc, ha]
    exact congrArg j (apply_invFun_sphereChart hτ₀ hx)
  have hlink : ∀ x, a.toFun x ∈ X.link.carrier → LinkedBall.radialDir (y x) ≠ q₀ := fun x hx e =>
    c.isChart'.2.1 (by rw [hcp, ← e]; exact ha x ▸ hx)
  have hcar : ∀ x, ((u, t), x) ∈ (pulledFamily S hF hτ₀ hτ).carrier ↔ x ∈ a.link.carrier := by
    intro x
    rw [mem_pulledFamily_iff hu htI]
    constructor
    · rintro ⟨hd, hm⟩
      have hm' : h x ∈ c.link.carrier :=
        (Set.ext_iff.1 hS.1 _).2 (by
          have hm₁ : pulledMap τ₀ F τ ((u, t), x) ∈ (LevelFamily.ofCobordism S).carrier := hm
          rwa [hmap] at hm₁)
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm'
      have e : a.toFun x = X.link i s := by rw [← hjc x hd.2, ← hs]; exact c.isLinkInChart'.2 i s
      exact mem_iUnion.2 ⟨i, s, a.isChart'.2.2.2.1 ((a.isLinkInChart'.2 i s).trans e.symm)⟩
    · intro hx
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
      have hm : a.toFun x ∈ X.link.carrier :=
        mem_iUnion.2 ⟨i, s, by rw [← hs]; exact (a.isLinkInChart'.2 i s).symm⟩
      have hd := hlink x hm
      refine ⟨⟨ne_zero_of_mem_roundShell (hy x), hd⟩, ?_⟩
      show pulledMap τ₀ F τ ((u, t), x) ∈ (LevelFamily.ofCobordism S).carrier
      rw [hmap]
      refine (Set.ext_iff.1 hS.1 _).1 (mem_iUnion.2 ⟨i, s, c.isChart'.2.2.2.1 ?_⟩)
      exact (c.isLinkInChart'.2 i s).trans ((hjc x hd).trans (hs ▸ a.isLinkInChart'.2 i s)).symm
  refine ⟨Set.ext fun x => (hcar x).symm, ?_⟩
  rintro _ _ ⟨U, g, hg, rfl, rfl⟩ i s ⟨hp, hU⟩ v w hv hw
  set x := a.link i s
  obtain ⟨hUo, hgs, -, -⟩ := (LevelFamily.ofCobordism S).isEquation' U g hg
  have hΦ : DifferentiableAt ℝ (pulledMap τ₀ F τ) ((u, t), x) :=
    ((contDiffOn_pulledMap hF hτ₀ hτ).contDiffAt
      ((isOpen_pulledSource hF hτ).mem_nhds hp)).differentiableAt (by simp)
  have hΦx : HasFDerivAt (fun x' => pulledMap τ₀ F τ ((u, t), x'))
      ((fderiv ℝ (pulledMap τ₀ F τ) ((u, t), x)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) R3)) x :=
    hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (u, t) x)
  have hhd : DifferentiableAt ℝ h x := (hasFDerivAt_snd.comp x hΦx).differentiableAt
  set A := fderiv ℝ h x
  have hA : ∀ z, fderiv ℝ (pulledMap τ₀ F τ) ((u, t), x) (0, z) = (0, A z) := fun z => by
    have h' := hΦx.unique (((hasFDerivAt_const t x).prodMk hhd.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall hmap))
    exact DFunLike.congr_fun h' z
  have hdir : ∀ᶠ x' in 𝓝 x, LinkedBall.radialDir (y x') ≠ q₀ := by
    have hc' : ContinuousAt (fun x' : R3 => (((u, t) : ℝ × ℝ), x')) x := by fun_prop
    filter_upwards [hc'.eventually_mem ((isOpen_pulledSource hF hτ).mem_nhds hp)] with x' hx'
    exact hx'.2.2.2
  have hdet : 0 < spaceDet A := by
    rw [spaceDet_eq_det]
    exact det_pos_of_comp_charts a.isChart' c.isChart' hhd (hdir.mono fun x' hx' => hjc x' hx')
  have hcomp : ∀ s', h (a.link i s') = c.link i s' := fun s' => c.isChart'.2.2.2.1 <| by
    have hm : a.toFun (a.link i s') ∈ X.link.carrier :=
      mem_iUnion.2 ⟨i, s', (a.isLinkInChart'.2 i s').symm⟩
    rw [hjc _ (hlink _ hm), a.isLinkInChart'.2 i s', c.isLinkInChart'.2 i s']
  have hvel : deriv (c.link i) s = A (deriv (a.link i) s) := by
    have hd : HasDerivAt (fun s' => h (a.link i s')) (A (deriv (a.link i) s)) s :=
      hhd.hasFDerivAt.comp_hasDerivAt s ((a.link.contDiff i).differentiable (by simp) s).hasDerivAt
    rw [← hd.deriv]
    exact congrArg (deriv · s) (funext fun s' => (hcomp s').symm)
  have hU' : (t, c.link i s) ∈ U := by
    have h' : pulledMap τ₀ F τ ((u, t), x) ∈ U := hU
    rwa [hmap, hcomp] at h'
  have hrule : ∀ z, fderiv ℝ (g ∘ pulledMap τ₀ F τ) ((u, t), x) (0, z) =
      fderiv ℝ g (t, c.link i s) (0, A z) := fun z => by
    rw [fderiv_comp _ ((hgs.contDiffAt (hUo.mem_nhds hU)).differentiableAt (by simp)) hΦ,
      ContinuousLinearMap.comp_apply, hA, hmap, hcomp]
  have hpos := hS.2 U g hg i s hU' (A v) (A w) ((hrule v).symm.trans hv) ((hrule w).symm.trans hw)
  rw [hvel, Lasagna.GlTwo.planeDet_map] at hpos
  exact (mul_pos_iff_of_pos_left hdet).1 hpos

end FloerLinks.Ball

end
