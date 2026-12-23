/-
A basis of the first homology of a Seifert surface with a half-twisted band glued in.
-/
import Canon.Lemmas.GroupTheory.AbelianizationAdjoin
import Canon.Lemmas.FundamentalGroup.CollarCrossLoop
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.BandCollar
import Canon.Lemmas.Knot.BandRetraction
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Mathlib.Analysis.Convex.Contractible

/-!
# The first homology of a surface with a band glued in

Let `F` be a Seifert surface in band position (`Knot.IsBandPosition`) and `Knot.bandSurface F σ`
the surface obtained by gluing in the half-twisted band of sign `σ = ± 1`.  The band is a
two-sided collar of its co-core, and the surface with the band, cut along the co-core, retracts
by deformation onto `F`.  By the theorem of Seifert and van Kampen for a collar, the fundamental
group of the surface with the band is obtained from that of `F` by freely adjoining the class of
a loop that crosses the band once.  Hence a basis of the first homology of `F`, together with
the class of a closed curve that runs once through the band along its core and returns through
`F`, is a basis of the first homology of the surface with the band.

## Main results

* `VanKampen.exists_basis_snoc_of_collar`: the abstract statement, for a space cut along a
  two-sided collar of a simply connected set whose complement is homotopy equivalent to a space
  with a given basis of its abelianised fundamental group.
* `Knot.IsBandPosition.exists_basis_bandSurface`: the basis of the first homology of the surface
  with the band.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace VanKampen

open FundamentalGroup

/-- **The first homology of a space cut along a collar of a simply connected set.**  Let `Φ` be
an open embedding of `B × ℝ` into `X`, with `B` path connected with trivial fundamental groups,
and let `U` be an open path-connected subset of `X` whose complement is the image of the height
`0`.  Let `e` be a homotopy equivalence from a space `Y` to `U`, and `b` a basis of the
abelianised fundamental group of `Y`.  Let `γ` be a closed curve of `X` that runs in the collar
over one point of `B`, from the height `1` to the height `-1`, for the angles in `[θa, θb]`, and
stays in `U` for the angles in `[θb, θa + 2π]`.  Then the images of the members of `b` together
with the class of an element representing `γ` form a basis of the abelianised fundamental group
of `X`. -/
theorem exists_basis_snoc_of_collar {X B Y : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace Y] [PathConnectedSpace B]
    (hB : ∀ b : B, Subsingleton (FundamentalGroup B b)) {U : Set X} {Φ : B × ℝ → X}
    (hΦ : IsOpenEmbedding Φ) (hU : IsOpen U) (hUc : IsPathConnected U)
    (hcut : Uᶜ = Φ '' {z : B × ℝ | z.2 = 0}) (e : ContinuousMap.HomotopyEquiv Y U) (y₀ : Y)
    {r : ℕ} (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup Y y₀))))
    (b₀ : B) (γ : C(Circle, X)) {θa θb : ℝ} (hab : θa ≤ θb) (hba : θb ≤ θa + 2 * Real.pi)
    (ha : γ (Circle.exp θa) = Φ (b₀, 1)) (hb : γ (Circle.exp θb) = Φ (b₀, -1))
    (hcore : ∀ θ ∈ Icc θa θb, ∃ h : ℝ, γ (Circle.exp θ) = Φ (b₀, h))
    (hret : ∀ θ ∈ Icc θb (θa + 2 * Real.pi), γ (Circle.exp θ) ∈ U) :
    ∃ b' : Module.Basis (Fin (r + 1)) ℤ
        (Additive (Abelianization (FundamentalGroup X (e y₀ : X)))),
      (∀ k (g : FundamentalGroup Y y₀), b k = Additive.ofMul (Abelianization.of g) →
        b' (Fin.castSucc k) = Additive.ofMul (Abelianization.of (FundamentalGroup.map
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp e.toFun) y₀ g))) ∧
      ∃ g : FundamentalGroup X (e y₀ : X), RepresentsLoop g γ ∧
        b' (Fin.last r) = Additive.ofMul (Abelianization.of g) := by
  classical
  have hmem : ∀ h : ℝ, h ≠ 0 → ∀ p : B, Φ (p, h) ∈ U := fun h hh p =>
    (apply_mem_iff_of_cut hΦ hcut (p, h)).2 hh
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  let ip : C(B, U) := ⟨fun p => ⟨Φ (p, 1), hmem 1 one_ne_zero p⟩,
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let im : C(B, U) := ⟨fun p => ⟨Φ (p, -1), hmem (-1) hm1 p⟩,
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hip : ∀ p, (ip p : X) = Φ (p, 1) := fun p => rfl
  have him : ∀ p, (im p : X) = Φ (p, -1) := fun p => rfl
  obtain ⟨δp, δm, hrep⟩ := exists_representsLoop_crossLoop (u₀ := e y₀) hΦ hUc ip im hip him b₀
    γ hab hba ha hb hcore hret
  have hex : ∀ (H : Type) [CommGroup H] (F : FundamentalGroup U (e y₀) →* H) (h : H),
      ∃ Ψ : FundamentalGroup X (e y₀ : X) →* H,
        Ψ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (e y₀)) = F ∧
        Ψ (fromPath (Path.Homotopic.Quotient.mk
          (crossLoop hΦ.continuous ip im hip him δp δm))) = h := by
    intro H _ F h
    refine exists_monoidHom_of_collar hΦ hU hUc hcut ip im hip him δp δm F h fun β => ?_
    have hβ : β = 1 := (hB b₀).elim _ _
    rw [hβ, map_one, map_one, map_one, map_one, mul_one, mul_inv_cancel]
  have huniq : ∀ Ψ₁ Ψ₂ : FundamentalGroup X (e y₀ : X) →*
      Abelianization (FundamentalGroup X (e y₀ : X)),
      Ψ₁.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (e y₀)) =
        Ψ₂.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (e y₀)) →
      Ψ₁ (fromPath (Path.Homotopic.Quotient.mk
          (crossLoop hΦ.continuous ip im hip him δp δm))) =
        Ψ₂ (fromPath (Path.Homotopic.Quotient.mk
          (crossLoop hΦ.continuous ip im hip him δp δm))) → Ψ₁ = Ψ₂ :=
    fun Ψ₁ Ψ₂ h1 h2 => monoidHom_ext_of_collar hΦ hU hUc hcut ip im hip him δp δm h1 h2
  -- the basis of the abelianised fundamental group of `U`
  let E : FundamentalGroup Y y₀ ≃* FundamentalGroup U (e y₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map e.toFun y₀)
      (FundamentalGroup.map_bijective_of_homotopyEquiv e y₀)
  let bU : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup U (e y₀)))) :=
    b.map (MulEquiv.toAdditive E.abelianizationCongr).toIntLinearEquiv
  obtain ⟨b', hb'1, hb'2⟩ := Abelianization.exists_basis_snoc_of_adjoin _ _ hex huniq bU
  refine ⟨b', fun k g hg => ?_, _, hrep, hb'2⟩
  rw [hb'1]
  have h1 : bU k = Additive.ofMul (Abelianization.of (E g)) := by
    show Additive.ofMul (E.abelianizationCongr (Additive.toMul (b k))) = _
    rw [hg, toMul_ofMul, abelianizationCongr_of]
  rw [h1, toMul_ofMul, Abelianization.map_of]
  exact congrArg (fun x => Additive.ofMul (Abelianization.of x))
    (FundamentalGroup.map_comp_apply _ _ _ _).symm

end VanKampen

namespace Knot

variable {n : ℕ}

/-- The points of the core of the band in strip coordinates. -/
theorem stripPoint_zero_right (σ s : ℝ) :
    stripPoint σ s 0 = (!₂[0, s, 0] : EuclideanSpace ℝ (Fin 3)) := by
  simp [stripPoint, Skein.smoothAbs_zero]

/-- The height in the collar of a point of the core: for `|θ| < 1` the number
`h = -θ / (1 - |θ|)` satisfies `-(h / (1 + |h|)) = θ`. -/
theorem neg_div_one_add_abs_eq {θ : ℝ} (hθ : |θ| < 1) :
    -((-θ / (1 - |θ|)) / (1 + |(-θ / (1 - |θ|))|)) = θ := by
  have h1 : 0 < 1 - |θ| := by linarith
  rw [abs_div, abs_neg, abs_of_pos h1]
  have h2 : (1 : ℝ) + |θ| / (1 - |θ|) = 1 / (1 - |θ|) := by
    field_simp
    ring
  rw [h2]
  field_simp

/-- **The first homology of a Seifert surface with a half-twisted band.**  Let `F` be a Seifert
surface in band position, with closed curves `a₁, …, aᵣ` whose classes form a basis of its first
homology, and let `c` be a closed curve that runs once through the band along the core
`(0, t, 0)`, `-2 ≤ t ≤ 2`, and returns through `F`.  Then the curves `a₁, …, aᵣ` together with
`c` give a basis of the first homology of the surface with the band of sign `σ = ± 1`. -/
theorem IsBandPosition.exists_basis_bandSurface
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin (n + 2)}
    (hpos : IsBandPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    {r : ℕ} {x₀ : F} (a : Fin r → C(Circle, F))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ k, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a k) ∧
      b k = Additive.ofMul (Abelianization.of g))
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (hcp : Function.Periodic c (2 * Real.pi))
    (hcore : ∀ t ∈ Icc (-2 : ℝ) 2, c t = !₂[0, t, 0])
    (hcF : ∀ t ∈ Icc (1 : ℝ) (2 * Real.pi - 1), c t ∈ F)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (x : bandSurface F σ) (A : Fin (r + 1) → C(Circle, bandSurface F σ))
      (B : Module.Basis (Fin (r + 1)) ℤ
        (Additive (Abelianization (FundamentalGroup (bandSurface F σ) x)))),
      (∀ k, ∃ g : FundamentalGroup (bandSurface F σ) x,
        FundamentalGroup.RepresentsLoop g (A k) ∧
          B k = Additive.ofMul (Abelianization.of g)) ∧
      (∀ k z, (A (Fin.castSucc k) z : EuclideanSpace ℝ (Fin 3)) = a k z) ∧
      ∀ t, (A (Fin.last r) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = c t := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  obtain ⟨⟨g₀, hg₀⟩, hint, hedge, -, -, -⟩ := hF
  have hconn : ConnectedSpace F := hg₀.connectedSpace
  have hpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  have hFc : IsPathConnected F := isPathConnected_iff_pathConnectedSpace.2 hpc
  obtain ⟨hUo, hUc, e, he⟩ := hpos.exists_homotopyEquiv_cocoreCompl hσ hFc
  obtain ⟨Φ, hΦ, hΦv, hcut⟩ := hpos.exists_collar hσ
  -- the interval `[-1, 1]`
  have hBne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  have : ContractibleSpace (Icc (-1 : ℝ) 1) := (convex_Icc _ _).contractibleSpace hBne
  have hB : ∀ p : Icc (-1 : ℝ) 1, Subsingleton (FundamentalGroup (Icc (-1 : ℝ) 1) p) := by
    intro p
    refine ⟨fun β β' => ?_⟩
    induction β using Quotient.inductionOn with | _ l =>
    induction β' using Quotient.inductionOn with | _ l' =>
    exact Quotient.sound (SimplyConnectedSpace.paths_homotopic l l')
  -- the closed curve as a map of the circle into the surface with the band
  have hcX : ∀ t, c t ∈ bandSurface F σ := by
    intro t
    obtain ⟨t', ht', htt'⟩ := hcp.exists_mem_Ico (by positivity : (0 : ℝ) < 2 * Real.pi) t (-2)
    rw [htt']
    by_cases h2 : t' ≤ 2
    · rw [hcore t' ⟨ht'.1, h2⟩, ← stripPoint_zero_right σ t']
      refine Or.inr (stripPoint_mem_image hσ (by simp) ?_)
      have : |t'| ≤ 2 := abs_le.2 ⟨ht'.1, h2⟩
      simp only [abs_zero, add_zero, mul_one]
      linarith
    · exact subset_bandSurface F σ (hcF t' ⟨by linarith, by linarith [ht'.2]⟩)
  have hcc : Continuous fun t => (⟨c t, hcX t⟩ : bandSurface F σ) :=
    hc.continuous.subtype_mk _
  have hcper : Function.Periodic (fun t => (⟨c t, hcX t⟩ : bandSurface F σ)) (2 * Real.pi) :=
    fun t => Subtype.ext (hcp t)
  obtain ⟨γc, hγc⟩ := exists_circleMap_of_periodic hcc hcper
  -- the curve crosses the collar once
  have h0B : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcoreΦ : ∀ θ : ℝ, |θ| < 1 →
      γc (Circle.exp θ) = Φ (⟨0, h0B⟩, -θ / (1 - |θ|)) := by
    intro θ hθ
    rw [hγc]
    refine Subtype.ext ?_
    rw [hΦv]
    show c θ = stripPoint σ (-((-θ / (1 - |θ|)) / (1 + |(-θ / (1 - |θ|))|))) 0
    have hθ' := abs_lt.1 hθ
    rw [neg_div_one_add_abs_eq hθ, stripPoint_zero_right,
      hcore θ ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩]
  have ha : γc (Circle.exp (-(1 / 2))) = Φ (⟨0, h0B⟩, 1) := by
    rw [hcoreΦ (-(1 / 2)) (by rw [abs_neg, abs_of_pos] <;> norm_num)]
    congr 2
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hb' : γc (Circle.exp (1 / 2)) = Φ (⟨0, h0B⟩, -1) := by
    rw [hcoreΦ (1 / 2) (by rw [abs_of_pos] <;> norm_num)]
    congr 2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hcore' : ∀ θ ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      ∃ h : ℝ, γc (Circle.exp θ) = Φ (⟨0, h0B⟩, h) := fun θ hθ =>
    ⟨_, hcoreΦ θ (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)⟩
  have hret : ∀ θ ∈ Icc (1 / 2 : ℝ) (-(1 / 2) + 2 * Real.pi),
      γc (Circle.exp θ) ∈ cocoreCompl (bandSurface F σ) := by
    intro θ hθ
    rw [hγc]
    show ¬ (c θ 0 = 0 ∧ c θ 1 = 0 ∧ |c θ 2| ≤ 1)
    rintro ⟨h0, h1, h2⟩
    by_cases hθ2 : θ ≤ 2
    · rw [hcore θ ⟨by linarith [hθ.1], hθ2⟩] at h1
      have : θ = 0 := by simpa using h1
      linarith [hθ.1]
    by_cases hθ3 : θ ≤ 2 * Real.pi - 2
    · have hmemF : c θ ∈ F := hcF θ ⟨by linarith, by linarith⟩
      have hcube : ∀ k, |c θ k| ≤ 7 := by
        intro k
        fin_cases k
        · simp [h0]
        · simp [h1]
        · exact h2.trans (by norm_num)
      have := hpos.one_le_abs_of_mem hmemF hcube
      rw [h1, abs_zero] at this
      linarith
    · have hper : c θ = c (θ - 2 * Real.pi) := (hcp.sub_eq θ).symm
      rw [hper, hcore (θ - 2 * Real.pi) ⟨by linarith, by linarith [hθ.2]⟩] at h1
      have : θ - 2 * Real.pi = 0 := by simpa using h1
      linarith [hθ.2]
  obtain ⟨B, hB1, g, hg, hB2⟩ := VanKampen.exists_basis_snoc_of_collar hB hΦ hUo hUc hcut e x₀ b
    ⟨0, h0B⟩ γc (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2) (by linarith) ha hb' hcore' hret
  refine ⟨(e x₀ : bandSurface F σ),
    Fin.snoc (α := fun _ => C(Circle, bandSurface F σ))
      (fun k => ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(cocoreCompl (bandSurface F σ), bandSurface F σ)).comp e.toFun).comp (a k)) γc,
    B, fun k => ?_, fun k z => ?_, fun t => ?_⟩
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · refine ⟨g, ?_, hB2⟩
      rw [Fin.snoc_last]
      exact hg
    · obtain ⟨g₁, hrep₁, hb₁⟩ := hb k
      refine ⟨_, ?_, hB1 k g₁ hb₁⟩
      rw [Fin.snoc_castSucc]
      exact hrep₁.map _
  · rw [Fin.snoc_castSucc]
    exact he (a k z)
  · rw [Fin.snoc_last, hγc]

end Knot
