/-
Diagrams moved by supported families of diffeomorphisms, with fields that stay nowhere tangent.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isotopies of diagrams from supported families

A family of diffeomorphisms of `ℝ⁴` with support inside the unit ball and off the input balls
carries a diagram along.  If along the family a field on the moving surface stays nowhere
tangent to it and is fixed on the boundary, and it is the framing at both ends, then the two
diagrams are isotopic rel boundary.  So in order to compare two diagrams it suffices to move
points: the framings need not be carried along.

## Main results

* `Lasagna.Diagram.isIsotopicRel_of_family`: the isotopy.
* `Lasagna.Diagram.isIsotopicRel_of_fields`: equal surfaces with homotopic framings.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The tangent map of a map of `ℝ⁴` at a vector. -/
theorem tangentMap_euclidean_apply (f : E4 → E4) (v : TangentBundle (𝓡 4) E4) :
    tangentMap (𝓡 4) (𝓡 4) f v = ⟨f v.proj, fderiv ℝ f v.proj v.2⟩ := by
  simp only [tangentMap, mfderiv_eq_fderiv]
  rfl

namespace Diagram

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- **Diagrams joined by a supported family.**  The family moves the surface of `D` to that of
`D'`, orientations included, inside the unit ball and off the input balls; the fields `N t` are
nowhere tangent to the moving surface, agree with `N 0` on the boundary and are the framings at
the two ends.  Then `D` and `D'` are isotopic rel boundary. -/
theorem isIsotopicRel_of_family (D D' : Diagram L T)
    (hb : ∀ i, ∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = (D'.ball i).toFun p)
    {O : Set E4} {Θ : ℝ → E4 → E4} (hΘ : Manifold.IsSupportedFamily O Θ)
    (hO : O ⊆ Metric.ball 0 1) (hOb : ∀ i, Disjoint O (D.ball i).image)
    (hc : Θ 1 '' D.surface.carrier = D'.surface.carrier)
    (hf : Prod.map (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) ''
      D.surface.frames = D'.surface.frames)
    (N : ℝ → E4 → E4)
    (hN : ContinuousOn (uncurry N)
      {q : ℝ × E4 | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Θ q.1 '' D.surface.carrier})
    (hN0 : D.surface.normal =
      (fun x => (⟨x, N 0 x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hN1 : D'.surface.normal =
      (fun x => (⟨x, N 1 x⟩ : TangentBundle (𝓡 4) E4)) '' D'.surface.carrier)
    (hNt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D.surface.frames, N t (Θ t q.1.proj) ∉
      Submodule.span ℝ ({fderiv ℝ (Θ t) q.1.proj q.1.snd, fderiv ℝ (Θ t) q.1.proj q.2.snd} :
        Set E4))
    (hNb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.surface.boundary, N t x = N 0 x) :
    D.IsIsotopicRel D' := by
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  -- the stages are diffeomorphisms, and near the boundary they are the identity
  let F : ℝ → E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 := fun t =>
    { toFun := Θ t
      invFun := Θ' t
      left_inv := fun x => (hinv t x).1
      right_inv := fun x => (hinv t x).2
      contMDiff_toFun := (hΘ.contDiff t).contMDiff
      contMDiff_invFun := (hΘ'.contDiff t).contMDiff }
  have hF : ∀ t x, F t x = Θ t x := fun _ _ => rfl
  have hsph : ∀ p : sphere (0 : E4) 1, (p : E4) ∉ O := fun p hp => by
    have := mem_ball_zero_iff.1 (hO hp)
    rw [mem_sphere_zero_iff_norm.1 p.2] at this
    exact lt_irrefl _ this
  have hbs : ∀ i (p : sphere (0 : E4) 1), (D.ball i).sphereMap p ∉ O := fun i p hp =>
    disjoint_left.1 (hOb i) hp (mem_image_of_mem _ (sphere_subset_closedBall p.2))
  have hbd : ∀ x ∈ D.surface.boundary, x ∉ O := by
    rw [D.boundary_eq']
    rintro x (⟨p, -, rfl⟩ | hx)
    · exact hsph p
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
      exact hbs i p
  have hbd' : D'.surface.boundary = D.surface.boundary := by
    rw [D'.boundary_eq', D.boundary_eq']
    refine congrArg (_ ∪ ·) (iUnion_congr fun i => image_congr fun p _ => ?_)
    exact (hb i p (sphere_subset_closedBall p.2)).symm
  have hnear : ∀ t, ∀ x ∉ O, fderiv ℝ (Θ t) x = ContinuousLinearMap.id ℝ E4 := fun t x hx => by
    have e : Θ t =ᶠ[𝓝 x] id := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hCO h)] with y hy
      exact hid t y hy
    rw [e.fderiv_eq, fderiv_id]
  -- the differential of a stage and its inverse
  let J : ℝ → E4 → E4 →L[ℝ] E4 := fun t y => fderiv ℝ (Θ t) y
  let e : ℝ → E4 → E4 ≃L[ℝ] E4 := fun t y =>
    (LinearEquiv.ofBijective (J t y : E4 →ₗ[ℝ] E4) (hΘ.bijective_fderiv t y)).toContinuousLinearEquiv
  have he : ∀ t y, (e t y : E4 →L[ℝ] E4) = J t y := fun t y =>
    ContinuousLinearMap.ext fun v => rfl
  have hJinv : ∀ t y, (J t y).inverse = ((e t y).symm : E4 →L[ℝ] E4) := fun t y => by
    rw [← he, ContinuousLinearMap.inverse_equiv]
  let H : ℝ → E4 → E4 := fun t x =>
    J 1 (Θ' 1 x) ((J t (Θ' 1 x)).inverse (N t (Θ t (Θ' 1 x))))
  have h0 : ∀ x, H 0 x = J 1 (Θ' 1 x) (N 0 (Θ' 1 x)) := fun x => by
    have hid0 : Θ 0 = id := funext hΘ.2.1
    have hJ0 : J 0 (Θ' 1 x) = ContinuousLinearMap.id ℝ E4 := by
      simp only [J, hid0, fderiv_id]
    simp only [H, hΘ.2.1, hJ0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.coe_id', id_eq]
  have h1 : ∀ x, H 1 x = N 1 x := fun x => by
    simp only [H, (hinv 1 x).2, hJinv, ContinuousLinearEquiv.coe_coe]
    exact (e 1 _).apply_symm_apply _
  have hmem : ∀ x ∈ D'.surface.carrier, Θ' 1 x ∈ D.surface.carrier := by
    rw [← hc]
    rintro _ ⟨y, hy, rfl⟩
    rwa [(hinv 1 y).1]
  refine ⟨hb, F, H, hΘ.1, hΘ.2.1, fun t p => ⟨hΘ.eq_of_notMem t (hsph p),
    fun i => hΘ.eq_of_notMem t (hbs i p)⟩, hc, hf, ?_, fun t ht q hq => ?_, fun t ht x hx => ?_,
    ?_, ?_⟩
  · -- continuity of the homotopy
    have hd : Continuous fun q : ℝ × E4 => J q.1 q.2 := by
      exact (ContDiff.fderiv (f := fun q : ℝ × E4 => Θ q.1) (g := fun q : ℝ × E4 => q.2)
        (n := 0) (m := 1)
        ((hΘ.1.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).of_le (by simp))
        contDiff_snd (by norm_num)).continuous
    have hy : Continuous fun q : ℝ × E4 => Θ' 1 q.2 :=
      (hΘ'.contDiff 1).continuous.comp continuous_snd
    have hJt : Continuous fun q : ℝ × E4 => (J q.1 (Θ' 1 q.2)).inverse := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      have h := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (e q.1 (Θ' 1 q.2))).continuousAt
      rw [he] at h
      exact ContinuousAt.comp (x := q) h (hd.comp (continuous_fst.prodMk hy)).continuousAt
    have hJ1 : Continuous fun q : ℝ × E4 => J 1 (Θ' 1 q.2) :=
      hd.comp (continuous_const.prodMk hy)
    have hN' : ContinuousOn (fun q : ℝ × E4 => N q.1 (Θ q.1 (Θ' 1 q.2)))
        (Icc 0 1 ×ˢ D'.surface.carrier) :=
      hN.comp ((continuous_fst.prodMk (hΘ.1.continuous.comp
        (continuous_fst.prodMk hy))).continuousOn)
        fun q hq => ⟨hq.1, mem_image_of_mem _ (hmem _ hq.2)⟩
    exact hJ1.continuousOn.clm_apply (hJt.continuousOn.clm_apply hN')
  · -- nowhere tangent
    rw [← hf] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨hp1, hp2⟩ := D.surface.proj_mem_carrier_of_mem_frames hp
    have hpp : p.2.proj = p.1.proj := by
      obtain ⟨X, _, _, _, _, _, oX, i, ν, -, -, -, -, -, -, -, -, hfr, -⟩ :=
        D.surface.exists_parametrization'
      rw [hfr] at hp
      obtain ⟨s, b, -, rfl⟩ := hp
      rfl
    rw [Prod.map_fst, Prod.map_snd, tangentMap_euclidean_apply (Θ 1) p.1,
      tangentMap_euclidean_apply (Θ 1) p.2]
    simp only [H, (hinv 1 p.1.proj).1, hpp, hJinv]
    intro hmem'
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hmem'
    refine hNt t ht p hp (Submodule.mem_span_pair.2 ⟨a, b, ?_⟩)
    let u₁ : E4 := p.1.snd
    let u₂ : E4 := p.2.snd
    have h2 : (e t p.1.proj).symm (N t (Θ t p.1.proj)) = a • u₁ + b • u₂ := by
      refine (hΘ.bijective_fderiv 1 p.1.proj).1 ?_
      rw [map_add, map_smul, map_smul]
      exact hab.symm
    have h3 := congrArg (J t p.1.proj) h2
    rw [← he, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      map_add, map_smul, map_smul] at h3
    exact h3.symm
  · -- fixed on the boundary
    rw [hbd'] at hx
    have hxO := hbd x hx
    have hy : Θ' 1 x = x := hΘ'.eq_of_notMem 1 hxO
    have key : ∀ s, H s x = N s x := fun s => by
      simp only [H, hy, J, hnear _ x hxO, hΘ.eq_of_notMem s hxO, ContinuousLinearMap.inverse_id,
        ContinuousLinearMap.coe_id', id_eq]
    rw [key, key, hNb t ht x hx]
  · rw [hN0, ← hc, image_image, image_image]
    refine image_congr fun y hy => ?_
    rw [tangentMap_euclidean_apply, h0]
    simp only [(hinv 1 y).1]
    rfl
  · rw [hN1]
    exact image_congr fun x _ => by rw [h1]

/-- **Homotopic framings.**  Two diagrams with the same balls, points and positive bases whose
framings are joined by nowhere tangent fields, fixed on the boundary, are isotopic rel
boundary. -/
theorem isIsotopicRel_of_fields (D D' : Diagram L T)
    (hb : ∀ i, ∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = (D'.ball i).toFun p)
    (hc : D.surface.carrier = D'.surface.carrier) (hf : D.surface.frames = D'.surface.frames)
    (N : ℝ → E4 → E4) (hN : ContinuousOn (uncurry N) (Icc 0 1 ×ˢ D.surface.carrier))
    (hN0 : D.surface.normal =
      (fun x => (⟨x, N 0 x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hN1 : D'.surface.normal =
      (fun x => (⟨x, N 1 x⟩ : TangentBundle (𝓡 4) E4)) '' D'.surface.carrier)
    (hNt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ D.surface.frames, N t q.1.proj ∉
      Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    (hNb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.surface.boundary, N t x = N 0 x) :
    D.IsIsotopicRel D' := by
  refine D.isIsotopicRel_of_family D' hb (Manifold.IsSupportedFamily.refl ∅) (empty_subset _)
    (fun i => empty_disjoint _) (by rw [image_id', hc]) ?_ N ?_ hN0 hN1 ?_ hNb
  · rw [hf, show (fun x : E4 => x) = id from rfl, tangentMap_id, Prod.map_id, image_id]
  · refine hN.mono fun q hq => ⟨hq.1, ?_⟩
    simpa using hq.2
  · intro t ht q hq
    have e : fderiv ℝ (fun x : E4 => x) q.1.proj = ContinuousLinearMap.id ℝ E4 := fderiv_fun_id
    rw [e]
    exact hNt t ht q hq

end Diagram

end Lasagna

end
