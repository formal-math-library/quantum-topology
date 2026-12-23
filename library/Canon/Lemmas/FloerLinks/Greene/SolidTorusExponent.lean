/-
Exponents of loops in a Heegaard solid torus of a lens space.
-/
import Canon.Lemmas.FloerLinks.Greene.DualClass
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Topology.CircleDegree

/-!
# The exponent of a loop in a solid torus of a lens space

A loop in the solid torus is freely homotopic to a multiple of the core, by its winding number.
The core of the solid torus `‖w‖ ≤ ‖z‖` of a lens space is the image of the circle `w = 0`, whose
exponent is one.  So under any embedding onto this solid torus the exponent of a loop is the
winding number up to one sign.

## Main results

* `FloerLinks.Greene.exists_homotopic_corePower`: loops of the solid torus.
* `FloerLinks.Greene.exists_sign_hasExponent`: the exponent in the lens space.
-/

open Metric Set Topology
open scoped Real

noncomputable section

namespace FloerLinks.Greene

open Manifold3 Manifold3.ComplexSphere

/-- The power `v ↦ (0, v ^ d)` of the core of the solid torus. -/
def corePower (d : ℤ) : C(Circle, closedBall (0 : ℂ) 1 × Circle) :=
  ⟨fun v => (⟨0, mem_closedBall_self zero_le_one⟩, v ^ d), by fun_prop⟩

/-- The winding number of a loop along the solid torus. -/
abbrev winding (δ : C(Circle, closedBall (0 : ℂ) 1 × Circle)) : ℤ :=
  Circle.degree (ContinuousMap.snd.comp δ)

/-- The winding number of the powers of the core. -/
theorem winding_corePower (d : ℤ) : winding (corePower d) = d :=
  Circle.degree_zpow d

/-- A loop in the solid torus is freely homotopic to the power of the core by its winding
number. -/
theorem exists_homotopic_corePower (δ : C(Circle, closedBall (0 : ℂ) 1 × Circle)) :
    δ.Homotopic (corePower (winding δ)) := by
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
    (f := ⟨fun v => (ContinuousMap.snd.comp δ) v ^ (1 : ℤ) * (ContinuousMap.id Circle) v ^
      (-winding δ), by fun_prop⟩) (by
      rw [Circle.degree_zpow_mul_zpow, Circle.degree_id]
      ring)
  have hmem : ∀ x : unitInterval × Circle,
      (1 - (x.1 : ℝ) : ℝ) • ((δ x.2).1 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun x => by
    have h0 : 0 ≤ (x.1 : ℝ) := x.1.2.1
    have h1 : 0 ≤ 1 - (x.1 : ℝ) := sub_nonneg.2 x.1.2.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h1]
    exact mul_le_one₀ (by linarith) (norm_nonneg _) (mem_closedBall_zero_iff.1 (δ x.2).1.2)
  refine ⟨{
    toFun := fun x => (⟨(1 - (x.1 : ℝ) : ℝ) • ((δ x.2).1 : ℂ), hmem x⟩,
      x.2 ^ winding δ * Circle.exp ((1 - (x.1 : ℝ)) * φ x.2))
    continuous_toFun := (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)
    map_zero_left := fun v => Prod.ext (Subtype.ext (by simp)) ?_
    map_one_left := fun v => Prod.ext (Subtype.ext (by simp [corePower])) (by simp [corePower]) }⟩
  have h := hφ v
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.snd_apply,
    ContinuousMap.id_apply, zpow_one] at h
  show v ^ winding δ * Circle.exp ((1 - ((0 : unitInterval) : ℝ)) * φ v) = (δ v).2
  simp only [Icc.coe_zero, sub_zero, one_mul, ← h]
  simp

/-- Winding numbers do not change along homotopies. -/
theorem winding_eq_of_homotopic {δ δ' : C(Circle, closedBall (0 : ℂ) 1 × Circle)}
    (h : δ.Homotopic δ') : winding δ = winding δ' :=
  Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp h)

/-- A self-map of the solid torus multiplies winding numbers by that of the image of the core. -/
theorem winding_comp (ψ : C(closedBall (0 : ℂ) 1 × Circle, closedBall (0 : ℂ) 1 × Circle))
    (δ : C(Circle, closedBall (0 : ℂ) 1 × Circle)) :
    winding (ψ.comp δ) = winding (ψ.comp (corePower 1)) * winding δ := by
  rw [winding_eq_of_homotopic
    ((ContinuousMap.Homotopic.refl ψ).comp (exists_homotopic_corePower δ))]
  have h : ψ.comp (corePower (winding δ)) =
      (ψ.comp (corePower 1)).comp ⟨fun v : Circle => v ^ winding δ, continuous_zpow _⟩ := by
    ext v : 1
    simp [corePower]
  rw [h, winding, winding, ← ContinuousMap.comp_assoc, Circle.degree_comp, Circle.degree_zpow]

/-- **Exponents of loops in a Heegaard solid torus.** An embedding of the solid torus onto the
piece `‖w‖ ≤ ‖z‖` of `L(n, a)` gives loops of winding number `k` the exponent `ε k`. -/
theorem exists_sign_hasExponent {n : ℕ} {a : ℤ} (hn : 0 < n) (hco : IsCoprime (n : ℤ) a)
    {J : closedBall (0 : ℂ) 1 × Circle → LensSpace n a} (hJ : IsClosedEmbedding J)
    (hr : range J = LensSpace.mk n a '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ δ : C(Circle, closedBall (0 : ℂ) 1 × Circle),
      HasExponent (LensSpace.mk n a) n a (fun t => J (δ (Circle.exp t))) (ε * winding δ) := by
  have hf : IsQuotientMap (LensSpace.mk n a) := isQuotientMap_quotient_mk'
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div n hn.ne'
  obtain ⟨u, r, hur⟩ := id hco
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_solidTorus_swap_apply hf hζ hn.ne' (r := r)
    (show a * r ≡ 1 [ZMOD n] from Int.modEq_iff_dvd.2 ⟨u, by linarith⟩) (LensSpace.mk_eq_mk_iff n a)
  let Ψ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    (hJ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).trans e₂
  have hΨ : ∀ x, J x = (e₂.symm (Ψ x) : LensSpace n a) := fun x => by
    rw [show e₂.symm (Ψ x) = Homeomorph.setCongr hr (hJ.isEmbedding.toHomeomorph x) from
      e₂.symm_apply_apply _]
    rfl
  set ε := winding ((Ψ : C(_, _)).comp (corePower 1))
  have hε : ε = 1 ∨ ε = -1 := by
    refine Int.eq_one_or_neg_one_of_mul_eq_one
      (v := winding ((Ψ.symm : C(_, _)).comp (corePower 1))) ?_
    have h := winding_comp (Ψ : C(_, _)) ((Ψ.symm : C(_, _)).comp (corePower 1))
    rw [← ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm,
      ContinuousMap.id_comp, winding_corePower] at h
    exact h.symm
  refine ⟨ε, hε, fun δ => ?_⟩
  set d := ε * winding δ with hd
  obtain ⟨b, hb⟩ := exists_hasExponent hf hn hco (LensSpace.mk_eq_mk_iff n a)
    (γ := fun t => J (δ (Circle.exp t))) (hJ.continuous.comp (by fun_prop))
    (by simp)
  refine hb.congr ?_
  obtain ⟨H⟩ := exists_homotopic_corePower ((Ψ : C(_, _)).comp δ)
  have hw : winding ((Ψ : C(_, _)).comp δ) = d := winding_comp _ _
  let Γ : C(ℝ, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun t => ComplexSphere.mk (Circle.exp (d * t / n) : ℂ) 0
      (by rw [Circle.norm_coe, norm_zero]; norm_num), by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
        (continuous_pi fun i => ?_)) _
      fin_cases i <;> dsimp <;> fun_prop⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hΓ : ∀ t, LensSpace.mk n a (Γ t) = (e₂.symm (corePower d (Circle.exp t)) : LensSpace n a) :=
    fun t => by
    have hx : ‖(Γ t : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(Γ t : EuclideanSpace ℂ (Fin 2)) 0‖ := by
      simp [Γ]
    suffices e₂ ⟨LensSpace.mk n a (Γ t), mem_image_of_mem _ hx⟩ = corePower d (Circle.exp t) by
      rw [← this, e₂.symm_apply_apply]
    rw [he₂ _ hx]
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [coe_toSolidTorus_fst]
      simp [Γ, corePower]
    · have hdir : direction ⟨swap (Γ t), hx⟩ = Circle.exp (d * t / n) := Circle.ext (by
        show (Circle.exp (d * t / n) : ℂ) / (‖(Circle.exp (d * t / n) : ℂ)‖ : ℂ) = _
        rw [Circle.norm_coe, Complex.ofReal_one, div_one])
      rw [toSolidTorus_snd, hdir]
      show Circle.exp (d * t / n) ^ n = Circle.exp t ^ d
      rw [← Circle.exp_intCast_mul, ← zpow_natCast, ← Circle.exp_intCast_mul]
      congr 1
      push_cast
      field_simp
  refine HasExponent.modEq_of_homotopy hf hn hco (LensSpace.mk_eq_mk_iff n a)
    (fun x => (e₂.symm (H (x.1, Circle.exp x.2)) : LensSpace n a)) ?_ ?_ ?_ ?_
  · exact continuous_subtype_val.comp (e₂.symm.continuous.comp (H.continuous.comp (by fun_prop)))
  · intro s
    simp
  · obtain ⟨B, hB, hBe⟩ := hb
    exact ⟨B, fun t ht => by rw [hB t ht]; simp [hΨ], hBe⟩
  · refine ⟨Γ, fun t _ => by rw [hΓ]; simp [hw], (rot_eq_iff.2 ⟨?_, ?_⟩).symm⟩
    · have h0 : Circle.exp (2 * π / n) ^ d * Circle.exp (d * 0 / n) =
          Circle.exp (d * (2 * π) / n) := by
        rw [← Circle.exp_intCast_mul, ← Circle.exp_add]
        congr 1
        ring
      show ((Circle.exp (d * (2 * π) / n) : Circle) : ℂ) =
        ((Circle.exp (2 * π / n) ^ d : Circle) : ℂ) * ((Circle.exp (d * 0 / n) : Circle) : ℂ)
      rw [← Circle.coe_mul, h0]
    · simp [Γ]

end FloerLinks.Greene

end
