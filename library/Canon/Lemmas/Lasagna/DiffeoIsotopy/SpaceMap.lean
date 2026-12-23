/-
Diffeomorphisms of the sphere read in space from turned poles.
-/
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMotion
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.PlaneIsotopy
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Diffeomorphisms of the sphere read in space

A diffeomorphism `g` that carries the turned pole of `c` to that of `d` is read in space as
`spaceMap g c d`; if it preserves orientation, a motion joins the identity to it.

## Main definitions and results

* `Lasagna.poleCoord`: the inverse of `turnedPole`;
* `Lasagna.spaceMap`, `Lasagna.toSphere_spaceMap`, `Lasagna.exists_motion_spaceMap`.
-/

open scoped Manifold ContDiff Topology
open Metric Knot Function

noncomputable section

namespace Lasagna

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ}

/-- The parameter of a turned pole. -/
def poleCoord (b : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  (1 + b 3)⁻¹ • !₂[b 0, b 1, b 2]

theorem poleCoord_turnedPole (c : EuclideanSpace ℝ (Fin 3)) :
    poleCoord (turnedPole c) = c := by
  have hc : (‖c‖ ^ 2 + 1) ≠ 0 := (by positivity : (0 : ℝ) < ‖c‖ ^ 2 + 1).ne'
  have h3 : 1 + (turnedPole c : EuclideanSpace ℝ (Fin 4)) 3 = 2 / (‖c‖ ^ 2 + 1) := by
    simp [turnedPole]
    field_simp
    ring
  ext i
  simp only [poleCoord, h3, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [turnedPole] <;> field_simp

theorem turnedPole_poleCoord {b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hb : (b : EuclideanSpace ℝ (Fin 4)) 3 ≠ -1) : turnedPole (poleCoord b) = b := by
  obtain ⟨c, rfl⟩ := exists_turnedPole_eq hb
  rw [poleCoord_turnedPole]

theorem turnedPole_injective : Injective turnedPole := fun c c' h => by
  rw [← poleCoord_turnedPole c, h, poleCoord_turnedPole]

theorem turnedPole_apply_three_ne (c : EuclideanSpace ℝ (Fin 3)) :
    (turnedPole c : EuclideanSpace ℝ (Fin 4)) 3 ≠ -1 := by
  have hc : (0 : ℝ) < ‖c‖ ^ 2 + 1 := by positivity
  simp [turnedPole]
  field_simp
  intro h
  linarith

/-- A turn carries only the pole to its turned pole. -/
theorem sphereEquiv_poleTurn_eq_iff (c : EuclideanSpace ℝ (Fin 3))
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Manifold.sphereEquiv (poleTurn c) y = turnedPole c ↔ y = spherePole := by
  rw [← poleTurn_spherePole]
  exact (Manifold.sphereEquiv (poleTurn c)).injective.eq_iff

section SpaceMap

variable (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c d : EuclideanSpace ℝ (Fin 3))

/-- The diffeomorphism `g` read in space from the turned pole of `c` to that of `d`. -/
def spaceMap (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  stereoProj ((Manifold.sphereEquiv (poleTurn d).symm
    (g (Manifold.sphereEquiv (poleTurn c) (stereoInv x)))) : EuclideanSpace ℝ (Fin 4))

variable {g c d} (hgc : g (turnedPole c) = turnedPole d)

include hgc

theorem turn_symm_ne_pole (x : EuclideanSpace ℝ (Fin 3)) :
    Manifold.sphereEquiv (poleTurn d).symm
      (g (Manifold.sphereEquiv (poleTurn c) (stereoInv x))) ≠ spherePole := fun h => by
  have h1 := congrArg (Manifold.sphereEquiv (poleTurn d)) h
  rw [← Manifold.sphereEquiv_symm, Equiv.apply_symm_apply, poleTurn_spherePole, ← hgc] at h1
  exact stereoInv_ne_spherePole x ((sphereEquiv_poleTurn_eq_iff c _).1 (g.injective h1))

theorem turn_spaceMap (x : EuclideanSpace ℝ (Fin 3)) :
    Manifold.sphereEquiv (poleTurn d) (stereoInv (spaceMap g c d x)) =
      g (Manifold.sphereEquiv (poleTurn c) (stereoInv x)) := by
  rw [spaceMap, stereoInv_stereoProj_of_ne_spherePole (turn_symm_ne_pole hgc x),
    ← Manifold.sphereEquiv_symm, Equiv.apply_symm_apply]

theorem contDiff_spaceMap : ContDiff ℝ ∞ (spaceMap g c d) :=
  contMDiff_iff_contDiff.1 (contMDiffOn_stereoProj_coe.comp_contMDiff
    ((((Manifold.contMDiff_sphereEquiv (n := 3) (poleTurn d).symm).of_le le_top).comp
      g.contMDiff).comp
      (((Manifold.contMDiff_sphereEquiv (n := 3) (poleTurn c)).of_le le_top).comp
        contMDiff_stereoInv))
    (turn_symm_ne_pole hgc))

theorem injective_spaceMap : Injective (spaceMap g c d) := fun x y h => by
  have h1 := turn_spaceMap hgc x
  rw [h, turn_spaceMap hgc y] at h1
  exact stereoInv_injective ((Manifold.sphereEquiv (poleTurn c)).injective (g.injective h1.symm))

/-- The link moved in space by the map read from `g` is the image of the link, seen from the new
turned pole. -/
theorem toSphere_spaceMap {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hM : M.toSphere = L.rotate (poleTurn c).symm) (h : ∀ i t, M' i t = spaceMap g c d (M i t)) :
    M'.toSphere = (L.mapDiffeo g).rotate (poleTurn d).symm :=
  Link.ext fun i t => by
    have h1 : stereoInv (M i t) = (Manifold.sphereEquiv (poleTurn c).symm) (L i t) :=
      congrArg (fun L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n => L i t) hM
    show stereoInv (M' i t) = (Manifold.sphereEquiv (poleTurn d).symm) (g (L i t))
    rw [← Manifold.sphereEquiv_symm, Equiv.eq_symm_apply, h, turn_spaceMap hgc, h1,
      ← Manifold.sphereEquiv_symm, Equiv.apply_symm_apply]

end SpaceMap

/-- The coordinate of a pole is smooth away from the south pole. -/
theorem contDiffAt_poleCoord {b : EuclideanSpace ℝ (Fin 4)} (hb : b 3 ≠ -1) :
    ContDiffAt ℝ ∞ poleCoord b := by
  have h3 : 1 + b 3 ≠ 0 := fun h => hb (by linarith)
  have hi : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i :=
    contDiff_euclidean.1 contDiff_id
  refine ((contDiff_const.add (hi 3)).contDiffAt.inv h3).smul ?_
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simpa using (hi _).contDiffAt

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A rotation by a family smooth in the point of space, as a map of the sphere, is smooth. -/
theorem contMDiff_sphereEquiv_family {T : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) => T p.1 p.2)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold J ∞ X]
    {a : X → EuclideanSpace ℝ (Fin 3)} (ha : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ a)
    {y : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : ContMDiff J (𝓡 3) ∞ y) :
    ContMDiff J (𝓡 3) ∞ fun x => Manifold.sphereEquiv (T (a x)) (y x) := by
  have h : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun x => T (a x) (y x : EuclideanSpace ℝ (Fin 4)) :=
    hT.contMDiff.comp (ha.prodMk_space ((contMDiff_coe_sphere (n := 3)).comp hy))
  exact (h.codRestrict_sphere (n := 3) fun x => mem_sphere_zero_iff_norm.2
    (((T (a x)).norm_map _).trans (mem_sphere_zero_iff_norm.1 (y x).2))).congr fun x =>
    Subtype.ext (Manifold.coe_sphereEquiv _ _)

/-- The coordinates of the images of moving poles are smooth. -/
theorem contDiff_of_turnedPole_eq
    {g : P → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : ContMDiff ((𝓘(ℝ, P)).prod (𝓡 3)) (𝓡 3) ∞
      fun x : P × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g x.1 x.2)
    {γ δ : P → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ p, g p (turnedPole (γ p)) = turnedPole (δ p)) : ContDiff ℝ ∞ δ := by
  have hp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ turnedPole :=
    (contDiff_coe_turnedPole.contMDiff.codRestrict_sphere (n := 3) fun c => (turnedPole c).2).congr
      fun c => rfl
  have h1 : ContDiff ℝ ∞ fun p => (g p (turnedPole (γ p)) : EuclideanSpace ℝ (Fin 4)) :=
    ((contMDiff_coe_sphere (n := 3)).comp
      (hg.comp (contMDiff_id.prodMk (hp.comp hγ.contMDiff)))).contDiff
  have e : δ = fun p => poleCoord (g p (turnedPole (γ p)) : EuclideanSpace ℝ (Fin 4)) :=
    funext fun p => by rw [h, poleCoord_turnedPole]
  rw [e]
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  exact (contDiffAt_poleCoord (by rw [h]; exact turnedPole_apply_three_ne _)).comp p
    h1.contDiffAt

/-- Diffeomorphisms read in space depend smoothly on the parameter and the point. -/
theorem contDiff_spaceMap_family
    {g : P → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : ContMDiff ((𝓘(ℝ, P)).prod (𝓡 3)) (𝓡 3) ∞
      fun x : P × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g x.1 x.2)
    {γ δ : P → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ p, g p (turnedPole (γ p)) = turnedPole (δ p)) :
    ContDiff ℝ ∞ fun x : P × EuclideanSpace ℝ (Fin 3) =>
      spaceMap (g x.1) (γ x.1) (δ x.1) x.2 := by
  have hδ := contDiff_of_turnedPole_eq hg hγ h
  have h1 := contMDiff_sphereEquiv_family (X := P × EuclideanSpace ℝ (Fin 3))
    (J := 𝓘(ℝ, P × EuclideanSpace ℝ (Fin 3))) contDiff_poleTurn
    (hγ.comp contDiff_fst).contMDiff (contMDiff_stereoInv.comp contDiff_snd.contMDiff)
  have h2 := hg.comp (contDiff_fst.contMDiff.prodMk h1)
  have h3 := contMDiff_sphereEquiv_family (T := fun c => (poleTurn c).symm)
    contDiff_poleTurn_symm (hδ.comp contDiff_fst).contMDiff h2
  exact contMDiff_iff_contDiff.1 (contMDiffOn_stereoProj_coe.comp_contMDiff h3 fun x =>
    turn_symm_ne_pole (h x.1) x.2)

end Family

section Rules

variable {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {c d e : EuclideanSpace ℝ (Fin 3)}
  (hgc : g (turnedPole c) = turnedPole d)

include hgc

/-- A composite is read in space as the composite of the readings. -/
theorem spaceMap_trans (hgd : g' (turnedPole d) = turnedPole e) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceMap (g.trans g') c e x = spaceMap g' d e (spaceMap g c d x) := by
  have h : (g.trans g') (turnedPole c) = turnedPole e := by simp [hgc, hgd]
  refine stereoInv_injective ((Manifold.sphereEquiv (poleTurn e)).injective ?_)
  rw [turn_spaceMap h, turn_spaceMap hgd, turn_spaceMap hgc]
  rfl

/-- A diffeomorphism read in space is an immersion. -/
theorem injective_fderiv_spaceMap (x : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ (spaceMap g c d) x) := by
  have hgd : g.symm (turnedPole d) = turnedPole c := by rw [← hgc, g.symm_apply_apply]
  have e : spaceMap g.symm d c ∘ spaceMap g c d = id := funext fun y => by
    refine stereoInv_injective ((Manifold.sphereEquiv (poleTurn c)).injective ?_)
    rw [Function.comp_apply, turn_spaceMap hgd, turn_spaceMap hgc, g.symm_apply_apply]
    rfl
  have h := fderiv_comp x ((contDiff_spaceMap hgd).differentiable (by simp) (spaceMap g c d x))
    ((contDiff_spaceMap hgc).differentiable (by simp) x)
  rw [e, fderiv_id] at h
  intro v w hvw
  have hv := congrArg (fun L : _ →L[ℝ] _ => L v) h
  have hw := congrArg (fun L : _ →L[ℝ] _ => L w) h
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hvw] at hv hw
  exact hv.trans hw.symm

end Rules

/-- The identity is read in space as the identity. -/
theorem spaceMap_refl (c x : EuclideanSpace ℝ (Fin 3)) :
    spaceMap (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) c c x = x :=
  stereoInv_injective ((Manifold.sphereEquiv (poleTurn c)).injective
    (turn_spaceMap (g := Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      rfl x))

theorem preserves_poleTurn (c : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv (poleTurn c)) := by
  refine (Manifold.preserves_sphereEquiv_iff 3 _).2 ?_
  have h := Pole.det_turn (turnedPole c)
  have h2 : LinearMap.det ((poleTurn c).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) *
      LinearMap.det ((Pole.turn (turnedPole c)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
    rw [← LinearMap.det_comp]
    convert LinearMap.det_id
    exact LinearMap.ext fun x => (Pole.turn (turnedPole c)).symm_apply_apply x
  rw [h, mul_one] at h2
  rw [h2]
  exact one_pos

/-- A map of space that keeps the standard orientation at a point has positive Jacobian there. -/
theorem det_fderiv_pos_of_preservesAt {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (h : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f x) :
    0 < LinearMap.det (fderiv ℝ f x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := by
  obtain ⟨T, hT, hTo⟩ := h
  let B : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := T
  have hB : (B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (fderiv ℝ f x).toLinearMap := by
    ext v : 1
    exact (hT v).trans (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x)) v :)
  rw [← hB]
  exact (_root_.Orientation.map_eq_iff_det_pos _ B (Fintype.card_fin _)).1
    ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hTo)

/-- An orientation-preserving diffeomorphism read in space has positive Jacobian. -/
theorem det_fderiv_spaceMap_pos {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {c d : EuclideanSpace ℝ (Fin 3)} (hgc : g (turnedPole c) = turnedPole d)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ (spaceMap g c d) x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := by
  let o₃ := Manifold.Orientation.euclidean 3
  let o := Manifold.sphereOrientation 3
  let ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3) := fun y =>
    stereoProj (Manifold.sphereEquiv (poleTurn d).symm y : EuclideanSpace ℝ (Fin 4))
  let j : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
    Manifold.sphereEquiv (poleTurn d) (stereoInv u)
  let k : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
    g (Manifold.sphereEquiv (poleTurn c) (stereoInv u))
  have hA : ∀ e : EuclideanSpace ℝ (Fin 3), ContMDiff (𝓡 3) (𝓡 3) ∞
      (Manifold.sphereEquiv (poleTurn e)) := fun e =>
    (Manifold.contMDiff_sphereEquiv (n := 3) (poleTurn e)).of_le le_top
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j := (hA d).comp contMDiff_stereoInv
  have hk : ContMDiff (𝓡 3) (𝓡 3) ∞ k := g.contMDiff.comp ((hA c).comp contMDiff_stereoInv)
  have hψ : ∀ y, Manifold.sphereEquiv (poleTurn d).symm y ≠ spherePole →
      MDifferentiableAt (𝓡 3) (𝓡 3) ψ y := fun y hy =>
    ((contMDiffOn_stereoProj_coe.contMDiffAt (isOpen_compl_singleton.mem_nhds hy)).comp y
      (((Manifold.contMDiff_sphereEquiv (n := 3) (poleTurn d).symm).of_le le_top) y))
      |>.mdifferentiableAt (by simp)
  obtain ⟨u, hu⟩ : ∃ u, j u = k x := ⟨spaceMap g c d x, turn_spaceMap hgc x⟩
  have hju : o₃.PreservesAt o j u :=
    Manifold.Orientation.PreservesAt.comp (preserves_poleTurn d _) (preserves_stereoInv u)
      ((hA d).mdifferentiable (by simp) _) (contMDiff_stereoInv.mdifferentiable (by simp) _)
  have hid : o₃.PreservesAt o₃ (ψ ∘ j) u := by
    have e : ψ ∘ j = id := funext fun v => by
      simp [ψ, j, ← Manifold.sphereEquiv_symm, stereoProj_stereoInv]
    rw [e]
    exact Manifold.Orientation.preservesAt_id _ _
  have hy : Manifold.sphereEquiv (poleTurn d).symm (k x) ≠ spherePole := turn_symm_ne_pole hgc x
  have hψk : o.PreservesAt o₃ ψ (k x) := hu ▸ hju.of_comp_right hid (hu ▸ hψ _ hy)
    (hj.mdifferentiable (by simp) u)
  have hkx : o₃.PreservesAt o k x :=
    Manifold.Orientation.PreservesAt.comp (hg _)
      (Manifold.Orientation.PreservesAt.comp (preserves_poleTurn c _) (preserves_stereoInv x)
        ((hA c).mdifferentiable (by simp) _) (contMDiff_stereoInv.mdifferentiable (by simp) _))
      (g.contMDiff.mdifferentiable (by simp) _)
      (((hA c).comp contMDiff_stereoInv).mdifferentiable (by simp) _)
  have hf : o₃.PreservesAt o₃ (spaceMap g c d) x :=
    hψk.comp hkx (hψ _ hy) (hk.mdifferentiable (by simp) x)
  exact det_fderiv_pos_of_preservesAt hf

/-- A motion joins the identity to an orientation-preserving diffeomorphism read in space. -/
theorem exists_motion_spaceMap {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {c d : EuclideanSpace ℝ (Fin 3)} (hgc : g (turnedPole c) = turnedPole d) :
    ∃ G : SpaceMotion ℝ, (∀ x, G.toFun 0 x = x) ∧ ∀ x, G.toFun 1 x = spaceMap g c d x := by
  set f := spaceMap g c d with hfdef
  have hdet := det_fderiv_spaceMap_pos hg hgc
  let Le : ∀ x, EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hdet x).ne'
  let F : SpaceMotion ℝ :=
    { toFun := fun _ => f
      contDiff' := (contDiff_spaceMap hgc).comp contDiff_snd
      injective' := fun _ => injective_spaceMap hgc
      fderiv_injective' := fun _ x => (Le x).injective }
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family
    ((Le 0).symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (pos_of_mul_pos_right (by
      rw [← LinearMap.det_comp, show ((fderiv ℝ f 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
          (((Le 0).symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = LinearMap.id from
          LinearMap.ext fun v => (Le 0).apply_symm_apply v, LinearMap.det_id]
      exact one_pos) (hdet 0).le)
  let D : SpaceMotion ℝ := SpaceMotion.linear A (contDiff_clm_apply_iff.2 fun v =>
      hAs.comp (contDiff_id.prodMk contDiff_const))
    fun t => ((A t).toContinuousLinearEquivOfDetNeZero (hA t).ne').injective
  refine ⟨(F.shrink.comp D).reparam (fun t => ((Real.smoothTransition t, 0), t))
    (((Real.smoothTransition.contDiff).prodMk contDiff_const).prodMk contDiff_id),
    fun x => ?_, fun x => ?_⟩
  · show F.shrink.toFun (Real.smoothTransition 0, 0) (A 0 x) = x
    rw [Real.smoothTransition.zero, F.shrink_zero, hA0]
    exact (Le 0).apply_symm_apply x
  · show F.shrink.toFun (Real.smoothTransition 1, 0) (A 1 x) = f x
    rw [Real.smoothTransition.one, F.shrink_one, hA1]
    rfl

end Lasagna

end
