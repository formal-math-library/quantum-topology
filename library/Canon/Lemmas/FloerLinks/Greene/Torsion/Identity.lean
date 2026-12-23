/-
The torsion identity of a knot with a dual knot in a lens space.
-/
import Canon.Lemmas.CWComplex.TorsionModel.Unique
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.FloerLinks.Greene.Torsion.Classes
import Canon.Lemmas.FloerLinks.Greene.Torsion.Gluing
import Canon.Lemmas.FloerLinks.Greene.Torsion.KnotTorsion
import Canon.Lemmas.FloerLinks.Greene.Torsion.LinkTorsion
import Canon.Lemmas.FloerLinks.Greene.Torsion.Offset
import Canon.Lemmas.FloerLinks.Greene.Torsion.Pieces

/-!
# The torsion identity

When the surgery of slope `n` on a knot is the oriented lens space `L(n, q)` and the dual knot
has exponent `a`, then `q a ^ 2 ≡ -1` and `Δ(t) (t ^ a - 1) (t ^ (q a) - 1) = ± t ^ j (t - 1) ^ 2`
at the `n`-th roots of unity.

Route: the exterior of the knot is the exterior of the link of the great circle and the pullback
of a parallel of the dual knot with one solid torus glued in, so its torsion is that of the link
over `t ^ l - 1`, `l` the linking number; Torres' formula evaluates that of the link.

## Main results

* `FloerLinks.Greene.IsSurgeryCore.torsion_identity`
-/

open scoped Manifold ContDiff Topology Real LaurentPolynomial
open Metric Set LaurentPolynomial Manifold3 Manifold3.UnknotSurgery Knot.SphereTube
open Topology Topology.RelCWComplex SingularHomology

noncomputable section

namespace FloerLinks.Greene

open _root_.Knot (Link Tube)

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
  finrank_real_complexPlane_eq_three_add_one

variable {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L]

/-- The evaluation at an `n`-th root of unity of an identity `Δ (T ^ l - 1) = w P (T - 1)` with
Torres' formula for `P`. -/
theorem exists_torsion_eval {n : ℕ} {Δ P : ℤ[T;T⁻¹]} {x l a q : ℤ} (hxl : (n : ℤ) ∣ x * l + 1)
    (hax : (n : ℤ) ∣ a - x) (hql : (n : ℤ) ∣ q * a - l) {w : ℤ[T;T⁻¹]ˣ}
    (hid : Δ * (T l - 1) = (w : ℤ[T;T⁻¹]) * P * (T 1 - 1)) {ε : ℤˣ} {j : ℤ}
    (hP : ∀ t : ℂˣ, t ^ (n : ℤ) = 1 → eval₂ (Int.castRingHom ℂ) t P * ((t : ℂ) ^ x - 1) =
      ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) ^ (x * l) - 1)) :
    ∃ (ε' : ℤˣ) (j' : ℤ), ∀ t : ℂˣ, t ^ n = 1 →
      eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ a - 1) * ((t : ℂ) ^ (q * a) - 1) =
        ((ε' : ℤ) : ℂ) * (t : ℂ) ^ j' * ((t : ℂ) - 1) ^ 2 := by
  obtain ⟨k, hk⟩ := LaurentPolynomial.int_isUnit_iff.1 w.isUnit
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (w : ℤ[T;T⁻¹]) = (((σ : ℤ)) : ℤ[T;T⁻¹]) * T k := by
    rcases hk with hk | hk
    · exact ⟨1, by simp [hk]⟩
    · exact ⟨-1, by simp [hk]⟩
  refine ⟨-(σ * ε), k + j - 1, fun t ht => ?_⟩
  have ht' : t ^ (n : ℤ) = 1 := by rw [zpow_natCast, ht]
  have hmod : ∀ u v : ℤ, (n : ℤ) ∣ u - v → (t : ℂ) ^ u = (t : ℂ) ^ v := by
    rintro u v ⟨d, hd⟩
    rw [show u = v + n * d by linarith, ← Units.val_zpow_eq_zpow_val, zpow_add, zpow_mul, ht',
      one_zpow, mul_one, Units.val_zpow_eq_zpow_val]
  have he := congrArg (eval₂ (Int.castRingHom ℂ) t) hid
  rw [hσ] at he
  simp only [map_mul, map_sub, map_one, map_intCast, eval₂_T, zpow_one,
    Units.val_zpow_eq_zpow_val] at he
  have hne : (t : ℂ) ≠ 0 := t.ne_zero
  have hinv : (t : ℂ) ^ (x * l) = (t : ℂ)⁻¹ := by
    rw [hmod (x * l) (-1) (by simpa using hxl), zpow_neg_one]
  have hP' := hP t ht'
  rw [hinv] at hP'
  rw [hmod a x hax, hmod (q * a) l hql, zpow_sub₀ hne, zpow_add₀ hne, zpow_one, Units.val_neg,
    Units.val_mul, Int.cast_neg, Int.cast_mul]
  calc eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ x - 1) * ((t : ℂ) ^ l - 1)
      = eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ l - 1) * ((t : ℂ) ^ x - 1) := by ring
    _ = ((σ : ℤ) : ℂ) * (t : ℂ) ^ k * ((t : ℂ) - 1) *
        (eval₂ (Int.castRingHom ℂ) t P * ((t : ℂ) ^ x - 1)) := by rw [he]; ring
    _ = _ := by
      rw [hP']
      field_simp
      ring

variable {K : Link (𝓡 3) S3 1} {T : Tube K}

/-- **The torsion identity**, for the dual knot in the lens space itself. -/
theorem IsSurgeryCore.torsion_identity
    (hTo : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hT : T.IsZeroFramed) {n : ℕ}
    (hn : 2 ≤ n) {oL : Manifold.Orientation (𝓡 3) L} {C : Link (𝓡 3) L 1}
    (hC : IsSurgeryCore T n oL C) {q : ℤ} {π₀ : S3 → L}
    (hπ : IsLensSpaceProjection (𝓡 3) n q (π₀ ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves oL π₀) {a : ℤ}
    (ha : HasExponent (π₀ ∘ complexCoordinates) n q (fun t => C 0 t) a) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) :
    (n : ℤ) ∣ q * a ^ 2 + 1 ∧ ∃ (ε : ℤˣ) (j : ℤ), ∀ t : ℂˣ, t ^ n = 1 →
      eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ a - 1) * ((t : ℂ) ^ (q * a) - 1) =
        ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2 := by
  classical
  obtain ⟨U, r, s, Φ, hU, hnrs, hglue⟩ := hC
  have hn0 : 0 < n := by omega
  have hT2 : T2Space L := hπ.t2Space hn0
  obtain ⟨u₀, v₀, huv⟩ := hπ.isCoprime hn0
  have hab : q * (-v₀) + 1 = u₀ * n := by linear_combination -huv
  obtain ⟨c, R, C', U', L₂, N, ρ, j, hc, hR, hU', hρ, hN, hA₂, hN0, hj, hj1, hj0, hsol, hrange⟩ :=
    exists_pieces hπ hn0 ho hab U hU
  obtain ⟨δ, hδR, hδ0⟩ : ∃ δ, δ = (√(1 + R))⁻¹ ∧ 0 < δ :=
    ⟨_, rfl, inv_pos.2 (Real.sqrt_pos.2 (by linarith))⟩
  set T' := T.scale δ hδ0.ne'
  obtain ⟨f, hf⟩ := exists_homeomorph_exterior_of_gluing T U hnrs hglue hc hR U' hU' hδ0.ne' hδR
  have hT'o : T'.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Tube.scale_preservesOrientation hTo hδ0
  have hT'0 : (T'.corePair 0).sphereLinkingNumber 0 1 = 0 :=
    (Tube.sphereLinkingNumber_corePair_scale T 0 hδ0).trans (T.isZeroFramed_iff_corePair.1 hT 0)
  -- the covering
  obtain ⟨_, E, _, _, p, hp⟩ := T'.exists_isMaximalAbelianCovering_exterior
  have hpq := hp.1.toMultiplicative
  have := hpq.toContinuousConstSMul
  obtain ⟨κ, hκ, -⟩ := T'.existsUnique_hom_meridianH1 fun _ => (1 : ℤ)
  set ψ := AddMonoidHom.toMultiplicative κ
  have hQ := hpq.homeomorph_comp f
  set Q : E → ↥U'.exterior := f ∘ p
  -- the torus of the knot
  have hexp : ∀ x : ℝ, ‖Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)‖ = 1 := fun x =>
    Complex.norm_exp_ofReal_mul_I _
  let τT : C(ℝ × ℝ, ↥T'.exterior) :=
    ⟨fun y => ⟨T' 0 (2 * π * y.1, Complex.exp (((2 * π * y.2 : ℝ) : ℂ) * Complex.I)),
      T'.apply_mem_exterior_iff.2 (hexp _).ge⟩, ((T'.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  let τX : C(ℝ × ℝ, ↥U'.exterior) := ⟨fun y => f (τT y), by fun_prop⟩
  have hτ₁ : ∀ x y, τT (x + 1, y) = τT (x, y) := fun x y => Subtype.ext (by
    show T' 0 (2 * π * (x + 1), _) = T' 0 (2 * π * x, _)
    rw [mul_add, mul_one, T'.periodic])
  have hτ₂ : ∀ x y, τT (x, y + 1) = τT (x, y) := fun x y => Subtype.ext (by
    show T' 0 (_, Complex.exp _) = T' 0 (_, Complex.exp _)
    rw [cexp_two_pi_add_one])
  obtain ⟨g₁, hg₁⟩ := exists_hasMonodromy hQ (f := fun x => τX (x, 0))
    (τX.continuous.comp (by fun_prop)) fun x => congrArg f (hτ₁ x 0)
  obtain ⟨g₂, hg₂⟩ := exists_hasMonodromy hQ (f := fun x => τX (0, x))
    (τX.continuous.comp (by fun_prop)) fun x => congrArg f (hτ₂ 0 x)
  have hmer : ∀ x, τT (0, x) = T'.exteriorMeridian 0 (Circle.exp (2 * π * x)) := fun x =>
    Subtype.ext (by simp [τT, Knot.Tube.exteriorMeridian, Circle.coe_exp])
  have hψ₂ : Multiplicative.toAdd (ψ g₂) = 1 := by
    obtain ⟨Λ, hΛ, hΛ1⟩ := hp.exists_lift_circle (T'.exteriorMeridian 0)
    have h := hasMonodromy_of_lift hQ (f := fun x => τX (0, x))
      (g := Multiplicative.ofAdd (integralH1.map (T'.exteriorMeridian 0)
        integralH1.circleGenerator)) (Λ := Λ)
      (fun x => congrArg f ((hΛ x).trans (hmer x).symm)) (fun x => congrArg f (hτ₂ 0 x)) hΛ1
    rw [hg₂.eq hQ h]
    exact hκ 0
  have hψ₁ : Multiplicative.toAdd (ψ g₁) = 0 := by
    have h := monodromy_parallel_of_isEmbedding T' hT'o f f.isEmbedding hQ
      (fun _ x => τT (0, x)) (fun _ x => τT (x, 0))
      (fun i x => by rw [Subsingleton.elim i 0]; simp [τT])
      (fun i x => by rw [Subsingleton.elim i 0]; simp [τT])
      (μ := fun _ => g₂) (lam := fun _ => g₁) (fun _ => hg₂) (fun _ => hg₁) 0
    rw [Fin.prod_univ_one, Knot.Link.linkingMatrix_apply_self, hT'0, zpow_zero] at h
    rw [h, map_one, toAdd_one]
  have hline := HasMonodromy.torus hQ τX (fun x y => congrArg f (hτ₁ x y))
    (fun x y => congrArg f (hτ₂ x y)) hg₁ hg₂
  -- the curves of the tube about the parallel
  let m : ℝ → ↥U'.exterior := fun x =>
    ⟨U' 0 (0, Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)),
      U'.apply_mem_exterior_iff.2 (hexp _).ge⟩
  let pl : ℝ → ↥U'.exterior := fun x =>
    ⟨U' 0 (2 * π * x, 1), U'.apply_mem_exterior_iff.2 norm_one.ge⟩
  have hgm : HasMonodromy Q m (g₁ ^ (1 : ℤ) * g₂ ^ (n : ℤ)) := by
    have h := hline 1 (n : ℤ) 0 0
    convert h using 2 with x
    refine Subtype.ext (hf _ 0 (2 * π * x) ?_).symm
    show (T.scale δ hδ0.ne') 0 _ = (T.scale δ hδ0.ne') 0 _
    refine congrArg ((T.scale δ hδ0.ne') 0) (Prod.ext ?_ ?_) <;>
      simp only [mul_zero, add_zero, Int.cast_natCast, Int.cast_one, one_mul]
    congr 2
    push_cast
    ring
  have hgpl : HasMonodromy Q pl (g₁ ^ s * g₂ ^ r) := by
    have h := hline s r 0 0
    convert h using 2 with x
    refine Subtype.ext ?_
    show U' 0 _ = (f (τT _) : L)
    rw [hf (τT _) (2 * π * x) 0 ?_]
    · simp
    · show (T.scale δ hδ0.ne') 0 _ = (T.scale δ hδ0.ne') 0 _
      refine congrArg ((T.scale δ hδ0.ne') 0) (Prod.ext ?_ ?_) <;>
        simp only [mul_zero, add_zero, zero_add]
      · ring
      · congr 2
        push_cast
        ring
  -- the curves in the pieces
  obtain ⟨hhs, -⟩ := contMDiff_and_preserves hπ ho hn0 ((tube q).contMDiff_self 0)
    (Knot.SphereTube.preserves_sphereOrientation q 0)
  set H := coreMap π₀ n q
  have hHc : Continuous H := hhs.continuous
  have hHper : ∀ t w, H (t + 2 * π, w) = H (t, w) := fun t w =>
    (coreMap_eq_iff hπ hn0 _ _).2 ⟨rfl, 1, by push_cast; ring⟩
  let z : ℝ → ↥U'.exterior := fun x =>
    ⟨H (2 * π * x, 0), hsol _ _ (by rw [norm_zero]; linarith)⟩
  have hzc : Continuous z := (hHc.comp (by fun_prop)).subtype_mk _
  have hzp : Function.Periodic z 1 := fun x => Subtype.ext (by
    show H (2 * π * (x + 1), 0) = H (2 * π * x, 0)
    rw [mul_add, mul_one, hHper])
  let mA : ℝ → ↥N.exterior := fun x =>
    ⟨N 0 (0, Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)),
      N.apply_mem_exterior_iff.2 (hexp _).ge⟩
  have hmAc : Continuous mA := ((N.continuous 0).comp (by fun_prop)).subtype_mk _
  have hmAp : Function.Periodic mA 1 := fun x => Subtype.ext (by
    show N 0 (0, Complex.exp _) = N 0 (0, Complex.exp _)
    rw [cexp_two_pi_add_one])
  obtain ⟨gz, hgz⟩ := exists_hasMonodromy hQ hzc hzp
  obtain ⟨μ, hμ⟩ := exists_hasMonodromy hQ (hj.continuous.comp hmAc) fun x => congrArg j (hmAp x)
  obtain ⟨hR₁, hR₂, hR₃⟩ := monodromy_relations hHc hHper U' N hN hN0 hρ j hj hj1 hj0 hsol hQ id
    IsEmbedding.id m pl z (fun x => rfl) (fun x => rfl) (fun x => rfl) hgm hgpl hgz mA
    (fun x => rfl) hμ
  set k := (N.corePair 1).sphereLinkingNumber 0 1
  set l := L₂.sphereLinkingNumber 0 1
  set x := Multiplicative.toAdd (ψ μ) with hx
  have e₁ := congrArg (fun g => Multiplicative.toAdd (ψ g)) hR₁
  have e₂ := congrArg (fun g => Multiplicative.toAdd (ψ g)) hR₂
  have e₃ := congrArg (fun g => Multiplicative.toAdd (ψ g)) hR₃
  simp only [map_mul, map_zpow, map_one, toAdd_mul, toAdd_zpow, toAdd_one, hψ₁, hψ₂, smul_eq_mul,
    mul_zero, mul_one, zero_add, ← hx] at e₁ e₂ e₃
  have hxa : x = v₀ * l := by
    have h : (n : ℤ) * (x - v₀ * l) = 0 := by linear_combination e₂
    rcases mul_eq_zero.1 h with h | h <;> omega
  have hxl : (n : ℤ) ∣ x * l + 1 := ⟨s - k, by linear_combination -e₁ - hnrs⟩
  have hqx : (n : ℤ) ∣ q * x - l := ⟨-(l * u₀), by rw [hxa]; linear_combination -l * hab⟩
  have hgzl : Multiplicative.toAdd (ψ gz) = l := by
    rw [e₃, hxa]
    linear_combination -l * hab
  have hl : l ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_add] at hxl
    have := Int.le_of_dvd one_pos hxl
    omega
  have hqx2 : (n : ℤ) ∣ q * x ^ 2 + 1 := by
    obtain ⟨d₁, hd₁⟩ := hqx
    obtain ⟨d₂, hd₂⟩ := hxl
    exact ⟨x * d₁ + d₂, by linear_combination x * hd₁ + hd₂⟩
  -- the exponent
  have hax : (n : ℤ) ∣ a - x := by
    obtain ⟨G₀, _, _, ζ, hP, hgen, hord, hexpo, hcore⟩ := exists_lensMonodromy hπ hn0
    set P := π₀ ∘ complexCoordinates
    have hι : IsEmbedding (Subtype.val : ↥U'.exterior → L) := IsEmbedding.subtypeVal
    obtain ⟨gm', hgm'⟩ := exists_hasMonodromy hP (f := fun x => (m x : L))
      ((U'.continuous 0).comp (by fun_prop)) (fun x => by simp only [m, cexp_two_pi_add_one])
    obtain ⟨gp', hgp'⟩ := exists_hasMonodromy hP (f := fun x => (pl x : L))
      ((U'.continuous 0).comp (by fun_prop))
      (fun x => by simp only [pl, mul_add, mul_one, U'.periodic])
    obtain ⟨μ', hμ'⟩ := exists_hasMonodromy hP (f := fun x => (j (mA x) : L))
      (hι.continuous.comp (hj.continuous.comp hmAc)) fun x => congrArg (fun y => (j y : L)) (hmAp x)
    obtain ⟨hS₁, -, hS₃⟩ := monodromy_relations hHc hHper U' N hN hN0 hρ j hj hj1 hj0 hsol hP
      Subtype.val hι m pl z (fun x => rfl) (fun x => rfl) (fun x => rfl) hgm' hgp' hcore mA
      (fun x => rfl) hμ'
    have hgm1 : gm' = 1 := by
      refine HasMonodromy.eq_of_homotopy hP
        (fun y => U' 0 (0, ((1 - (y.1 : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * π * y.2 : ℝ) : ℂ) * Complex.I)))
        ((U'.continuous 0).comp (by fun_prop)) (fun v x => by simp only [cexp_two_pi_add_one])
        (fun x => by simp [m]) (fun x => ?_) hgm' (hasMonodromy_const hP (U' 0 (0, 0)))
      simp
    obtain ⟨e, he⟩ := hgen gp'
    obtain ⟨eA, heA⟩ := hgen μ'
    rw [hgm1, heA, he, one_zpow, one_mul, ← zpow_mul] at hS₁
    rw [hgm1, heA, one_zpow, one_zpow, one_mul, ← zpow_mul] at hS₃
    have h₁ : (n : ℤ) ∣ e - eA * l := (hord _).1 (by rw [zpow_sub, hS₁, mul_inv_cancel])
    have h₃ : (n : ℤ) ∣ eA * q - 1 := (hord _).1 (by rw [zpow_sub, zpow_one, ← hS₃, mul_inv_cancel])
    rw [he] at hgp'
    have hpar := hexpo _ e hgp'
    set w₀ := c + Knot.radialShrink R 1
    have hpl : (fun t => (pl (t / (2 * π)) : L)) = fun t => U 0 (t, w₀) := funext fun t => by
      show U' 0 (_, 1) = _
      rw [hU', mul_div_cancel₀ _ Real.two_pi_pos.ne']
    rw [hpl] at hpar
    have hae : a ≡ e [ZMOD n] := HasExponent.modEq_of_homotopy hπ.isQuotientMap hn0
      (hπ.isCoprime hn0) hπ.eq_iff_exists_zpow
      (fun y => U 0 (y.2, ((y.1 : ℝ) : ℂ) * w₀)) ((U.continuous 0).comp (by fun_prop))
      (fun v => by simpa using U.periodic 0 0 (((v : ℝ) : ℂ) * w₀))
      (by simpa [U.core] using ha) (by simpa using hpar)
    obtain ⟨d₁, hd₁⟩ := h₁
    obtain ⟨d₂, hd₂⟩ := hqx
    obtain ⟨d₃, hd₃⟩ := h₃
    obtain ⟨d₄, hd₄⟩ := Int.modEq_iff_dvd.1 hae
    exact ⟨x * d₃ + d₁ - d₄ - eA * d₂, by linear_combination hd₁ - eA * hd₂ + x * hd₃ - hd₄⟩
  have hqal : (n : ℤ) ∣ q * a - l := by
    obtain ⟨d₁, hd₁⟩ := hax
    obtain ⟨d₂, hd₂⟩ := hqx
    exact ⟨q * d₁ + d₂, by linear_combination q * hd₁ + hd₂⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨d₁, hd₁⟩ := hax
    obtain ⟨d₂, hd₂⟩ := hqx2
    exact ⟨q * d₁ * (a + x) + d₂, by linear_combination q * (a + x) * hd₁ + hd₂⟩
  -- the torsions
  let K' := FractionRing ℤ[T;T⁻¹]
  let θ : ℤ[T;T⁻¹] →+* K' := algebraMap _ _
  have hθ : Function.Injective θ := IsFractionRing.injective _ _
  obtain ⟨τK, hτK, u, hu⟩ := exists_knotTorsion T' hT'o hΔ θ hθ
  set φ := θ.comp (Alexander.groupRingHom ψ)
  have hE : IsModelTorsion E φ τK := hτK hpq ψ fun Λ g hΛ hg => by
    have h := hasMonodromy_of_lift hQ (f := fun x => τX (0, x)) (Λ := Λ)
      (fun x => congrArg f ((hΛ x).trans (hmer x).symm)) (fun x => congrArg f (hτ₂ 0 x)) hg
    rw [h.eq hQ hg₂]
    exact Multiplicative.toAdd.injective hψ₂
  have hxn : IsCoprime x (n : ℤ) := by
    obtain ⟨d, hd⟩ := hxl
    exact ⟨-l, d, by linear_combination -hd⟩
  have hn' : (n : ℤ) ≠ 0 := by omega
  obtain ⟨τW, P, hτW, ⟨u', hu'⟩, ε, jP, hPev⟩ := exists_linkTorsion N hN hA₂ hxn hn' θ hθ
  have hinv : ∀ (g : Multiplicative (integralH1 ↥T'.exterior)) (e : E), Q (g • e) = Q e :=
    fun g e => hQ.map_smul g
  have hW : IsModelTorsion (MulAction.preimageSubMulAction hinv (range j)) φ τW := by
    refine hτW ((hQ.preimageSubMulAction hinv (range j)).homeomorph_comp hj.toHomeomorph.symm) ψ
      fun i Λ g hΛ hg => ?_
    have hΛ' : ∀ y, Q (Λ y).1 = j (N.exteriorMeridian i (Circle.exp (2 * π * y))) := fun y =>
      congrArg Subtype.val ((hj.toHomeomorph.symm_apply_eq).1 (hΛ y))
    have h := hasMonodromy_of_lift hQ
      (f := fun y => j (N.exteriorMeridian i (Circle.exp (2 * π * y))))
      (g := g) (Λ := ⟨fun y => (Λ y).1, by fun_prop⟩) hΛ'
      (fun y => by simp [mul_add]) (congrArg Subtype.val hg)
    refine Multiplicative.toAdd.injective ?_
    fin_cases i
    · have hjm : (fun y => j (N.exteriorMeridian 0 (Circle.exp (2 * π * y)))) = j ∘ mA :=
        funext fun y => congrArg j (Subtype.ext (by
          simp [mA, Knot.Tube.exteriorMeridian, Circle.coe_exp]))
      rw [show g = μ from HasMonodromy.eq hQ (hjm ▸ h) hμ]
      rfl
    · have hjm : (fun y => j (N.exteriorMeridian 1 (Circle.exp (2 * π * y)))) = m :=
        funext fun y => Subtype.ext (hj1 _ 0 (2 * π * y)
          (by simp [Knot.Tube.exteriorMeridian, Circle.coe_exp]))
      rw [show g = g₁ ^ (1 : ℤ) * g₂ ^ (n : ℤ) from HasMonodromy.eq hQ (hjm ▸ h) hgm]
      simp [hψ₁, hψ₂]
  have hφz : φ (MonoidAlgebra.of ℤ _ gz) = θ (LaurentPolynomial.T l) := by
    rw [RingHom.comp_apply, Alexander.groupRingHom_of, hgzl]
  have hTl : θ (LaurentPolynomial.T l) - 1 ≠ 0 := sub_ne_zero.2 (by
    rw [← map_one θ, hθ.ne_iff, ← LaurentPolynomial.T_zero]
    exact LaurentPolynomial.T_injective.ne hl)
  have hglued := isModelTorsion_of_solidTorus (X := U'.exterior) hHc
    (isLocalDiffeomorph_of_preserves hhs (contMDiff_and_preserves hπ ho hn0
      ((tube q).contMDiff_self 0) (Knot.SphereTube.preserves_sphereOrientation q 0)).2
      ).isLocalHomeomorph.isOpenMap (coreMap_eq_iff hπ hn0) hρ hsol hrange hQ φ z (fun y => rfl)
    hgz (by rw [hφz]; exact sub_ne_zero.1 hTl) hW
  rw [hφz] at hglued
  obtain ⟨v, hv⟩ := IsModelTorsion.exists_unit_eq (Alexander.groupRingHom ψ) θ hE hglued
  have hid : Δ * (LaurentPolynomial.T l - 1) =
      ((u⁻¹ * v * u' : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * P * (LaurentPolynomial.T 1 - 1) := by
    have h1 : θ ((u : ℤ[T;T⁻¹]) * Δ * (LaurentPolynomial.T l - 1)) =
        θ ((v : ℤ[T;T⁻¹]) * (u' : ℤ[T;T⁻¹]) * P * (LaurentPolynomial.T 1 - 1)) := by
      simp only [map_mul, map_sub, map_one]
      calc θ u * θ Δ * (θ (LaurentPolynomial.T l) - 1)
          = τK * (θ (LaurentPolynomial.T 1) - 1) * (θ (LaurentPolynomial.T l) - 1) := by rw [hu]
        _ = _ := by
          rw [hv, hu']
          linear_combination (θ v * θ u' * θ P * (θ (LaurentPolynomial.T 1) - 1)) *
            inv_mul_cancel₀ hTl
    have h2 := hθ h1
    calc Δ * (LaurentPolynomial.T l - 1)
        = ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          ((u : ℤ[T;T⁻¹]) * Δ * (LaurentPolynomial.T l - 1)) := by
          rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h2, Units.val_mul, Units.val_mul]; ring
  exact exists_torsion_eval hxl hax hqal hid fun t ht => hPev t ht

end FloerLinks.Greene

end
