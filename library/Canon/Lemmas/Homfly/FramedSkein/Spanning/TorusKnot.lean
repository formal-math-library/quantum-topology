/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Goldman.Diagram.Angle
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CoreMem
import Canon.Lemmas.Skein.CoreFraming

/-!
# A knot over a diagram of one curve on the torus

Over a closed curve of class `k (p, q)` on the torus, `(p, q)` primitive, there is a knot which
is isotopic, up to its framing, to a knot in a neighbourhood of the curve of class `(p, q)`: it
climbs with the winding of the lift across that direction.

## Main results

* `Homfly.TorusPlacement.slopeCover γ`: the covering of the thickened torus in the basis `γ`.
* `Homfly.TorusAlgebra.exists_mk_liftBands_mem`: such a knot lies in every submodule which
  contains the decorations of all curves.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.IsLatticeCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {π : V → M} {Γ : AddSubgroup V}

/-- Immersed closed curves upstairs which stay disjoint modulo the deck group give a family of
core systems. -/
theorem isCoreFamily_comp (hπ : IsLatticeCover I π Γ) {n : ℕ} {c : ℝ → Fin n → ℝ → V}
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hper : ∀ u i s, c u i (s + 1) - c u i s ∈ Γ)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, deriv (c u i) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', π (c u i s) = π (c u j s') →
      i = j ∧ ∃ k : ℤ, s' = s + k) :
    Fibred.IsCoreFamily I fun u i s => π (c u i s) := by
  refine ⟨fun i => hπ.1.comp (hc i).contMDiff, fun u hu => ⟨fun i => ?_,
    fun i s => (hπ.2.2.2 _ _).2 (hper u i s), fun i s => ?_, hinj u hu, fun i s => hπ.2.2.1 _⟩⟩
  · exact hπ.1.comp ((hc i).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  · have hsm : ContDiff ℝ ∞ (c u i) := (hc i).comp (contDiff_const.prodMk contDiff_id)
    have h := (hπ.1.mdifferentiableAt (x := c u i s) (by simp)).hasMFDerivAt.comp s
      ((hsm.differentiable (by simp) s).hasDerivAt.hasFDerivAt.hasMFDerivAt)
    show Injective (mfderiv 𝓘(ℝ, ℝ) I (π ∘ c u i) s)
    rw [h.mfderiv]
    refine (hπ.2.1 _).comp fun (v : ℝ) (w : ℝ) hvw => ?_
    exact smul_left_injective ℝ (hd u hu i s) hvw

end Skein.IsLatticeCover

namespace Homfly.TorusPlacement

open Matrix Skein Real

/-- The covering of the thickened torus by `ℝ³` in the basis given by the columns of `γ`. -/
def slopeCover (γ : SpecialLinearGroup (Fin 2) ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    (Circle × Circle) × ℝ :=
  thickMatrix γ (RibbonGrid.torusCover x)

/-- The value of the covering in the basis `γ`. -/
theorem slopeCover_apply (γ : SpecialLinearGroup (Fin 2) ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    slopeCover γ x = ((Circle.exp (2 * π * ((γ 0 0 : ℝ) * x 0 + (γ 0 1 : ℝ) * x 1)),
      Circle.exp (2 * π * ((γ 1 0 : ℝ) * x 0 + (γ 1 1 : ℝ) * x 1))), x 2) := by
  simp only [slopeCover, thickMatrix, RibbonGrid.torusCover_apply, ← Circle.exp_intCast_mul,
    ← Circle.exp_add]
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> ring_nf

/-- The covering in the basis `γ` has the lattice `ℤ² × 0` as deck group. -/
theorem isLatticeCover_slopeCover (γ : SpecialLinearGroup (Fin 2) ℤ) :
    IsLatticeCover (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (slopeCover γ) gridLattice := by
  have h := RibbonGrid.isLatticeCover_torusCover
  refine ⟨(contMDiff_thickMatrix γ).comp h.1, fun x => ?_,
    fun _ => BoundarylessManifold.isInteriorPoint,
    fun x y => ((injective_thickMatrix γ).eq_iff).trans (h.2.2.2 x y)⟩
  rw [show slopeCover γ = thickMatrix γ ∘ RibbonGrid.torusCover from rfl,
    mfderiv_comp x ((contMDiff_thickMatrix γ).mdifferentiableAt (by simp))
      (h.1.mdifferentiableAt (by simp))]
  obtain ⟨A, hA, -⟩ := preserves_thickMatrix γ (RibbonGrid.torusCover x)
  have hinj : Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (thickMatrix γ) (RibbonGrid.torusCover x)) :=
    fun v w hvw => A.injective ((hA v).trans (hvw.trans (hA w).symm))
  exact hinj.comp (h.2.1 x)

/-- Two points over one point of the thickened torus differ by an integer vector. -/
theorem exists_int_of_slopeCover_eq {γ : SpecialLinearGroup (Fin 2) ℤ}
    {x y : EuclideanSpace ℝ (Fin 3)} (h : slopeCover γ x = slopeCover γ y) :
    (∃ a : ℤ, x 0 = y 0 + a) ∧ (∃ b : ℤ, x 1 = y 1 + b) ∧ x 2 = y 2 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hc⟩ := ((isLatticeCover_slopeCover γ).2.2.2 x y).1 h
  simp only [PiLp.sub_apply] at ha hb hc
  exact ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩, by linarith⟩

/-- A smooth closed curve on the torus has a lift which advances by `k (1, 0)` in some basis. -/
theorem exists_lift_adapted {c : ℝ → Circle × Circle}
    (hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c) (hper : Periodic c 1) :
    ∃ (γ : SpecialLinearGroup (Fin 2) ℤ) (k : ℤ) (u y : ℝ → ℝ),
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ y ∧ (∀ t, u (t + 1) = u t + k) ∧ Periodic y 1 ∧
      ∀ t, (slopeCover γ !₂[u t, y t, 0]).1 = c t := by
  obtain ⟨θ₁, hθ₁, hθ₁'⟩ := exists_contDiff_circleExp_eq
    (f := fun q : ℝ × ℝ => (c q.1).1) ((hc.comp contDiff_fst.contMDiff).fst)
  obtain ⟨θ₂, hθ₂, hθ₂'⟩ := exists_contDiff_circleExp_eq
    (f := fun q : ℝ × ℝ => (c q.1).2) ((hc.comp contDiff_fst.contMDiff).snd)
  set L : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => !₂[θ₁ q / (2 * π), θ₂ q / (2 * π), 0] with hL
  have hpi : 2 * π ≠ 0 := by positivity
  have hcov : ∀ q, RibbonGrid.torusCover (L q) = (c q.1, 0) := fun q => by
    rw [RibbonGrid.torusCover_apply]
    simp [hL, mul_div_cancel₀ _ hpi, hθ₁', hθ₂']
  obtain ⟨g, hg, hgp⟩ := RibbonGrid.isLatticeCover_torusCover.exists_period
    (f := L) (Skein.contDiff_vec3 (hθ₁.div_const _) (hθ₂.div_const _) contDiff_const).continuous
    fun s t => (RibbonGrid.isLatticeCover_torusCover.2.2.2 _ _).1 (by rw [hcov, hcov, hper])
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, -⟩ := mem_gridLattice.1 hg
  obtain ⟨γ, k, hk0, hk1⟩ : ∃ (γ : SpecialLinearGroup (Fin 2) ℤ) (k : ℤ),
      p = k * γ 0 0 ∧ q = k * γ 1 0 := by
    by_cases h0 : p = 0 ∧ q = 0
    · exact ⟨1, 0, by simp [h0.1], by simp [h0.2]⟩
    obtain ⟨a, b, p', q', h1, h2, h3, -⟩ := Surface.SimpleLoop.exists_bezout_quotients p q h0
    exact ⟨⟨!![p', -b; q', a], by rw [Matrix.det_fin_two_of]; linarith⟩, _, h1, h2⟩
  have hdet : (γ 0 0 : ℝ) * γ 1 1 - (γ 0 1 : ℝ) * γ 1 0 = 1 := by
    have h : (γ 0 0) * (γ 1 1) - (γ 0 1) * (γ 1 0) = (1 : ℤ) := by
      rw [← Matrix.det_fin_two]; exact γ.det_coe
    exact_mod_cast h
  set u : ℝ → ℝ := fun t => (γ 1 1 : ℝ) * L (t, 0) 0 - (γ 0 1 : ℝ) * L (t, 0) 1 with hu
  set y : ℝ → ℝ := fun t => -(γ 1 0 : ℝ) * L (t, 0) 0 + (γ 0 0 : ℝ) * L (t, 0) 1 with hy
  have hsm : ∀ j : Fin 2, ContDiff ℝ ∞ fun t : ℝ => L (t, 0) j.castSucc := by
    intro j
    fin_cases j
    · exact (hθ₁.div_const _).comp (contDiff_id.prodMk contDiff_const)
    · exact (hθ₂.div_const _).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨γ, k, u, y, (contDiff_const.mul (hsm 0)).sub (contDiff_const.mul (hsm 1)),
    (contDiff_const.mul (hsm 0)).add (contDiff_const.mul (hsm 1)), fun t => ?_, fun t => ?_,
    fun t => ?_⟩
  all_goals have e := hgp (t, 0)
  all_goals have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) e
  all_goals have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) e
  all_goals simp only [PiLp.add_apply, hp, hq, hk0, hk1, Int.cast_mul] at e0 e1
  · simp only [hu, e0, e1]
    linear_combination (k : ℝ) * hdet
  · simp only [hy, e0, e1]
    ring
  · have hx : RibbonGrid.torusCover (L (t, 0)) = (c t, 0) := hcov (t, 0)
    rw [slopeCover_apply]
    rw [RibbonGrid.torusCover_apply] at hx
    refine Eq.trans (Prod.ext ?_ ?_) (congrArg Prod.fst hx)
    · show Circle.exp _ = Circle.exp _
      congr 2
      simp only [hu, hy, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination L (t, 0) 0 * hdet
    · show Circle.exp _ = Circle.exp _
      congr 2
      simp only [hu, hy, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination L (t, 0) 1 * hdet

end Homfly.TorusPlacement

namespace Homfly.TorusPlacement

open Skein Real Goldman

/-- The motion of the coordinate across a slope into the interval of the standard annulus. -/
def squeeze (v x : ℝ) : ℝ :=
  (1 - v) * x + v * (Real.arctan x / (2 * π))

/-- The derivative of the motion. -/
theorem hasDerivAt_squeeze (v x : ℝ) :
    HasDerivAt (squeeze v) ((1 - v) * 1 + v * (1 / (1 + x ^ 2) / (2 * π))) x :=
  ((hasDerivAt_id x).const_mul (1 - v)).add
    (((Real.hasDerivAt_arctan x).div_const (2 * π)).const_mul v)

/-- The motion has a derivative in `(0, 1]`. -/
theorem deriv_squeeze_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    deriv (squeeze v) x ∈ Ioc (0 : ℝ) 1 := by
  rw [(hasDerivAt_squeeze v x).deriv]
  have h0 : 0 < 1 / (1 + x ^ 2) / (2 * π) := by positivity
  have h1 : 1 / (1 + x ^ 2) / (2 * π) ≤ 1 := by
    rw [div_div, div_le_one (by positivity)]
    nlinarith [sq_nonneg x, Real.two_le_pi]
  constructor
  · rcases hv.2.eq_or_lt with rfl | hv1
    · simpa using h0
    · nlinarith [mul_nonneg hv.1 h0.le]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hv.1]

/-- The motion is strictly increasing. -/
theorem strictMono_squeeze {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : StrictMono (squeeze v) :=
  strictMono_of_deriv_pos fun x => (deriv_squeeze_mem hv x).1

/-- The motion does not stretch. -/
theorem abs_squeeze_sub_le {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (x x' : ℝ) :
    |squeeze v x - squeeze v x'| ≤ |x - x'| := by
  have hd : Differentiable ℝ (squeeze v) := fun z => (hasDerivAt_squeeze v z).differentiableAt
  have h : ∀ a b, a ≤ b → squeeze v b - squeeze v a ≤ b - a := fun a b hab => by
    simpa using Convex.image_sub_le_mul_sub_of_deriv_le convex_univ hd.continuous.continuousOn
      hd.differentiableOn (fun z _ => (deriv_squeeze_mem hv z).2) a (mem_univ _) b (mem_univ _) hab
  rcases le_total x x' with hle | hle
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hle),
      abs_of_nonneg (sub_nonneg.2 ((strictMono_squeeze hv).monotone hle))]
    exact h _ _ hle
  · rw [abs_of_nonneg (sub_nonneg.2 hle),
      abs_of_nonneg (sub_nonneg.2 ((strictMono_squeeze hv).monotone hle))]
    exact h _ _ hle

/-- The motion is smooth, jointly with a function moved by it. -/
theorem contDiff_squeeze_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v y : X → ℝ}
    (hv : ContDiff ℝ ∞ v) (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ fun q => squeeze (v q) (y q) :=
  ((contDiff_const.sub hv).mul hy).add (hv.mul ((Real.contDiff_arctan.comp hy).div_const _))

/-- A curve of `ℝ³` with a moving horizontal component moves. -/
theorem deriv_vec3_ne_zero {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) {t : ℝ} (hne : deriv f t ≠ 0 ∨ deriv g t ≠ 0) :
    deriv (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) t :=
    (Skein.contDiff_vec3 hf hg hh).differentiable (by simp) t
  have hk : ∀ l : Fin 3, deriv (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3)) l) t =
      0 := by
    intro l
    have := ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hd.hasDerivAt).deriv
    rwa [h0, map_zero] at this
  rcases hne with hne | hne
  · exact hne (by simpa using hk 0)
  · exact hne (by simpa using hk 1)

/-- The lift of an immersed curve is immersed. -/
theorem deriv_lift_ne_zero {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} {u y : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hy : ContDiff ℝ ∞ y) {c : ℝ → Circle × Circle}
    (hc : ∀ t, (slopeCover γ !₂[u t, y t, 0]).1 = c t) {t : ℝ}
    (hv : pathVelocity ((𝓡 1).prod (𝓡 1)) c t ≠ 0) : deriv u t ≠ 0 ∨ deriv y t ≠ 0 := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  rw [not_not] at h1 h2
  set L : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[u t, y t, 0] with hL
  have hd : DifferentiableAt ℝ L t :=
    (Skein.contDiff_vec3 hu hy contDiff_const).differentiable (by simp) t
  have h0 : deriv L t = 0 := by
    ext l
    have hl := ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        ℝ).hasFDerivAt.comp_hasDerivAt
      t hd.hasDerivAt).deriv
    fin_cases l <;> simpa [hL, comp_def, h1, h2] using hl.symm
  have hflat : HasDerivAt L 0 t := h0 ▸ hd.hasDerivAt
  have hm := (hasMFDerivAt_fst (slopeCover γ (L t))).comp t
    (((isLatticeCover_slopeCover γ).1.mdifferentiableAt (x := L t) (by simp)).hasMFDerivAt.comp t
      hflat.hasFDerivAt.hasMFDerivAt)
  have hzero : ∀ {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X]
      [NormedSpace ℝ X] (B : W →L[ℝ] X) (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] W),
      (B.comp (A.comp (ContinuousLinearMap.toSpanSingleton ℝ 0))) (1 : ℝ) = 0 := by
    intros
    simp
  refine hv ?_
  rw [pathVelocity, show c = Prod.fst ∘ slopeCover γ ∘ L from funext fun t => (hc t).symm,
    hm.mfderiv]
  exact hzero (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ)
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ]
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ from
      mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (slopeCover γ) (L t))

end Homfly.TorusPlacement

namespace Homfly.TorusAlgebra

open Matrix Skein Goldman TorusPlacement Real

variable {R : Type*} [CommRing R] {a z δ : R}
  {S : Submodule R (FramedSkeinAlgebra Surface.torusOrientation a z δ)}

/-- A knot of the thickened annulus, pushed along a slope, has a core system. -/
theorem isCoreSystem_of_slopeEmbedding_comp (γ : SpecialLinearGroup (Fin 2) ℤ) {n : ℕ}
    {q : Fin n → ℝ → (Circle × ℝ) × ℝ}
    (hq : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (q i))
    {c : Fin n → ℝ → (Circle × Circle) × ℝ} (hc : ∀ i t, slopeEmbedding γ (q i t) = c i t)
    (hcs : Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) c) :
    Fibred.IsCoreSystem (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) q := by
  refine ⟨hq, fun i t => injective_slopeEmbedding γ (by rw [hc, hc]; exact hcs.2.1 i t),
    fun i t => ?_, fun i j t t' he => hcs.2.2.2.1 i j t t' (by rw [← hc, ← hc, he]),
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  have hcomp := mfderiv_comp t ((contMDiff_slopeEmbedding γ).mdifferentiableAt (by simp))
    ((hq i).mdifferentiableAt (by simp))
  have h2 := hcs.2.2.1 i t
  rw [show c i = slopeEmbedding γ ∘ q i from funext fun t => (hc i t).symm, hcomp] at h2
  exact Function.Injective.of_comp h2

/-- A lift squeezed across its slope, at moving heights, gives a family of core systems as soon as
it separates the parameters. -/
theorem isCoreFamily_squeeze (γ : SpecialLinearGroup (Fin 2) ℤ) {k : ℤ} {u y ρ : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hy : ContDiff ℝ ∞ y) (hρ : ContDiff ℝ ∞ ρ)
    (hρI : ∀ v ∈ Icc (0 : ℝ) 1, ρ v ∈ Icc (0 : ℝ) 1)
    (hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 q.2) (huper : ∀ t, u (t + 1) = u t + k)
    (hyper : Periodic y 1) (hHper : ∀ v, Periodic (H v) 1)
    (himm : ∀ t, deriv u t ≠ 0 ∨ deriv y t ≠ 0)
    (hsep : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t t' (n m : ℤ), u t = u t' + n →
      squeeze (ρ v) (y t) = squeeze (ρ v) (y t') + m → H v t = H v t' →
      ∃ l : ℤ, t' = t + l) :
    Fibred.IsCoreFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun v (_ : Fin 1) t => slopeCover γ !₂[u t, squeeze (ρ v) (y t), H v t] := by
  refine (isLatticeCover_slopeCover γ).isCoreFamily_comp
    (c := fun v _ t => !₂[u t, squeeze (ρ v) (y t), H v t]) (fun _ => ?_) (fun v _ t => ?_)
    (fun v hv _ t => ?_) fun v hv i j t t' he => ?_
  · exact Skein.contDiff_vec3 (hu.comp contDiff_snd)
      (contDiff_squeeze_comp (hρ.comp contDiff_fst) (hy.comp contDiff_snd)) hH
  · exact ⟨⟨k, by simp [huper t]⟩, ⟨0, by simp [hyper t]⟩, by simp [hHper v t]⟩
  · refine deriv_vec3_ne_zero hu (contDiff_squeeze_comp contDiff_const hy)
      (hH.comp (contDiff_const.prodMk contDiff_id)) ((himm t).imp_right fun hne => ?_)
    have hd := (hasDerivAt_squeeze (ρ v) (y t)).comp t
      (hy.differentiable (by simp) t).hasDerivAt
    rw [← (hasDerivAt_squeeze (ρ v) (y t)).deriv] at hd
    rw [show (fun t => squeeze (ρ v) (y t)) = squeeze (ρ v) ∘ y from rfl, hd.deriv]
    exact mul_ne_zero (deriv_squeeze_mem (hρI v hv) _).1.ne' hne
  · obtain ⟨⟨n, hn⟩, ⟨m, hm⟩, hh⟩ := exists_int_of_slopeCover_eq he
    exact ⟨Subsingleton.elim i j, hsep v hv t t' n m (by simpa using hn) (by simpa using hm)
      (by simpa using hh)⟩

/-- An integer of absolute value less than one is zero. -/
theorem eq_zero_of_abs_cast_lt_one {m : ℤ} (h : |(m : ℝ)| < 1) : m = 0 := by
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h
  exact h

/-- A lift whose squeeze to the standard annulus is a knot gives an element of `S`. -/
theorem exists_mk_mem_of_squeeze (hS : ∀ γ x, decorate a z δ γ x ∈ S)
    (γ : SpecialLinearGroup (Fin 2) ℤ) {u y η : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hy : ContDiff ℝ ∞ y) (hη : ContDiff ℝ ∞ η)
    (hcs : Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun (_ : Fin 1) t => slopeCover γ !₂[u t, squeeze 1 (y t), η t]) :
    ∃ (b : Fin 1 → ℝ × ℝ → (Circle × Circle) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b),
      (∀ i t, b i (t, 0) = slopeCover γ !₂[u t, squeeze 1 (y t), η t]) ∧
      FramedSkein.mk (thickenedOrientation Surface.torusOrientation) a z δ b hb ∈ S := by
  set q : Fin 1 → ℝ → (Circle × ℝ) × ℝ := fun _ t => ((Circle.exp (2 * π * u t), y t), η t)
  have hq : ∀ i t, slopeEmbedding γ (q i t) = slopeCover γ !₂[u t, squeeze 1 (y t), η t] :=
    fun i t => by
    have hpi : 2 * π * (Real.arctan (y t) / (2 * π)) = Real.arctan (y t) :=
      mul_div_cancel₀ _ (by positivity)
    simp [slopeEmbedding, slopeCover, q, squeeze, axisAnnulus, RibbonGrid.torusCover_apply, hpi]
  have hqc := isCoreSystem_of_slopeEmbedding_comp γ (q := q) (fun _ =>
    (((contMDiff_circleExp.comp (contDiff_const.mul hu).contMDiff)).prodMk hy.contMDiff).prodMk
      hη.contMDiff) hq hcs
  obtain ⟨bq, hbq, hbq0⟩ := Fibred.IsCoreSystem.exists_isBandFamily (by simp) hqc
  refine ⟨fun i p => slopeEmbedding γ (bq i p), hbq.comp_of_preserves (contMDiff_slopeEmbedding γ)
    (injective_slopeEmbedding γ) (preserves_slopeEmbedding γ),
    fun i t => (congrArg (slopeEmbedding γ) (hbq0 i t)).trans (hq i t), ?_⟩
  have h := hS γ (FramedSkein.mk _ a z δ bq hbq)
  rwa [decorate, FramedSkein.map_mk] at h

/-- Over a diagram of one curve on the torus some knot lies in every submodule which contains
the decorations of all curves, the framing parameter being a unit. -/
theorem exists_mk_liftBands_mem (ha : IsUnit a) (hS : ∀ γ x, decorate a z δ γ x ∈ S)
    {c : Fin 1 → ℝ → Circle × Circle} (h : IsDiagram ((𝓡 1).prod (𝓡 1)) c) :
    ∃ (g : Fin 1 → ℝ → ℝ) (hg : IsHeights c g) (r : ℝ) (hr : IsGap c g r),
      FramedSkein.mk (thickenedOrientation Surface.torusOrientation) a z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S := by
  obtain ⟨γ, k, u, y, hu, hy, huper, hyper, hlift⟩ :=
    exists_lift_adapted (h.contMDiff 0) (h.periodic 0)
  obtain ⟨θ, hθ⟩ := h.exists_angle
  set η : ℝ → ℝ := fun t => cos (2 * π * (t - θ)) / 3 with hη
  have hηs : ContDiff ℝ ∞ η :=
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _
  have hηp : Periodic η 1 := fun t => by
    simp only [hη, show 2 * π * (t + 1 - θ) = 2 * π * (t - θ) + 2 * π by ring, cos_add_two_pi]
  have hηb : ∀ s t, |η s - η t| < 1 := fun s t => by
    have h1 := abs_le.1 (abs_cos_le_one (2 * π * (s - θ)))
    have h2 := abs_le.1 (abs_cos_le_one (2 * π * (t - θ)))
    rw [abs_lt]
    simp only [hη]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- equal points of the lift, with equal second coordinate and height, have one parameter
  have hkey : ∀ t t' (n : ℤ), u t = u t' + n → y t = y t' → η t = η t' →
      SameParam (0 : Fin 1) t 0 t' := by
    intro t t' n hu' hy' hη'
    by_contra hne
    refine hθ 0 t t' ?_ hne (by simpa [hη] using hη')
    rw [← hlift, ← hlift]
    refine congrArg Prod.fst (((isLatticeCover_slopeCover γ).2.2.2 _ _).2
      ⟨⟨n, ?_⟩, ⟨0, ?_⟩, ?_⟩) <;> simp [hu', hy']
  set g : Fin 1 → ℝ → ℝ := fun _ t => y t + η t with hg'
  have hg : IsHeights c g := by
    refine ⟨fun _ => hy.add hηs, fun _ t => by simp only [hg', hyper t, hηp t],
      fun i t j t' heq hne he => hne ?_⟩
    fin_cases i; fin_cases j
    simp only [hg'] at he
    have hlift' : slopeCover γ !₂[u t, y t, 0] = slopeCover γ !₂[u t', y t', 0] :=
      Prod.ext ((hlift t).trans (heq.trans (hlift t').symm)) (by simp [slopeCover_apply])
    obtain ⟨⟨n, hn⟩, ⟨m, hm⟩, -⟩ := exists_int_of_slopeCover_eq hlift'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hn hm
    have hb := hηb t' t
    rw [show η t' - η t = y t - y t' by linarith, show y t - y t' = (m : ℝ) by linarith] at hb
    rw [eq_zero_of_abs_cast_lt_one hb, Int.cast_zero, add_zero] at hm
    exact hkey t t' n hn hm (by linarith)
  obtain ⟨r, hr⟩ := hg.exists_isGap h
  refine ⟨g, hg, r, hr, ?_⟩
  have himm : ∀ t, deriv u t ≠ 0 ∨ deriv y t ≠ 0 := fun t =>
    deriv_lift_ne_zero hu hy hlift (h.velocity_ne_zero 0 t)
  -- into the standard annulus, then down to the small heights
  have hC₁ := isCoreFamily_squeeze γ (ρ := id) (H := fun _ t => y t + η t) hu hy contDiff_id
    (fun v hv => hv) ((hy.add hηs).comp contDiff_snd) huper hyper
    (fun _ t => by simp only [hyper t, hηp t]) himm fun v hv t t' n m hn hm hh => by
      have hb := lt_of_le_of_lt (abs_squeeze_sub_le hv (y t) (y t'))
        (show |y t - y t'| < 1 by
          rw [show y t - y t' = η t' - η t by linarith]; exact hηb _ _)
      simp only [id] at hm
      rw [show squeeze v (y t) - squeeze v (y t') = (m : ℝ) by linarith] at hb
      rw [eq_zero_of_abs_cast_lt_one hb, Int.cast_zero, add_zero] at hm
      have hy' := (strictMono_squeeze hv).injective hm
      exact (hkey t t' n hn hy' (by linarith)).2
  have hC₂ := isCoreFamily_squeeze γ (ρ := fun _ => 1) (H := fun v t => (1 - v) * y t + η t) hu hy
    contDiff_const (fun _ _ => right_mem_Icc.2 zero_le_one)
    (((contDiff_const.sub contDiff_fst).mul (hy.comp contDiff_snd)).add (hηs.comp contDiff_snd))
    huper hyper (fun v t => by simp only [hyper t, hηp t]) himm fun v _ t t' n m hn hm hh => by
      simp only [squeeze, sub_self, zero_mul, zero_add, one_mul] at hm
      have hb : |((m : ℤ) : ℝ)| < 1 := by
        rw [show ((m : ℤ) : ℝ) = Real.arctan (y t) / (2 * π) - Real.arctan (y t') / (2 * π) by
          linarith, ← sub_div, abs_div, abs_of_pos Real.two_pi_pos, div_lt_one Real.two_pi_pos,
          abs_lt]
        constructor <;>
          linarith [Real.neg_pi_div_two_lt_arctan (y t), Real.arctan_lt_pi_div_two (y t),
            Real.neg_pi_div_two_lt_arctan (y t'), Real.arctan_lt_pi_div_two (y t'), Real.pi_pos]
      rw [eq_zero_of_abs_cast_lt_one hb, Int.cast_zero, add_zero] at hm
      have hy' : y t = y t' := Real.arctan_injective ((div_left_inj' (by positivity)).1 hm)
      rw [hy'] at hh
      exact (hkey t t' n hn hy' (by linarith)).2
  have hE : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by
    simp
  have hcs : Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun (_ : Fin 1) t => slopeCover γ !₂[u t, squeeze 1 (y t), η t] := by
    simpa using hC₂.2 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨b₂, hb₂, hb₂0, hmem⟩ := exists_mk_mem_of_squeeze (S := S) hS γ hu hy hηs hcs
  obtain ⟨b₁, hb₁, hb₁0⟩ :=
    Fibred.IsCoreSystem.exists_isBandFamily hE (hC₁.2 1 (right_mem_Icc.2 zero_le_one))
  refine (FramedSkein.mk_mem_iff_of_isCoreFamily (S := S) ha hE hC₁ _ hb₁ (fun i t => ?_)
    hb₁0).2 ((FramedSkein.mk_mem_iff_of_isCoreFamily (S := S) ha hE hC₂ hb₁ hb₂ (fun i t => ?_)
    fun i t => ?_).2 hmem)
  · fin_cases i
    refine Prod.ext ?_ ?_
    · simp [← hlift, squeeze, slopeCover_apply]
    · simp [g, slopeCover_apply]
  · rw [hb₁0]
    simp
  · rw [hb₂0]
    simp

end Homfly.TorusAlgebra
