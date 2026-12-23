/-
Tubes around tori in the product of the line and a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.BoundedTube
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LineHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Column

/-!
# Tori in the product of the line and a three-manifold

Coordinates around a torus on which the group acts by translations make the product of the torus and
the plane a part of a piece.  In the product of the line and a three-manifold there are such
coordinates around the tori of a column.  If the complex structure does not depend on one coordinate
of the torus, it is that of the product up to homotopy.

## Main results

* `FurtherProofs.PropertyP.exists_isPart_tube_of_smul`: tubes in a piece.
* `FurtherProofs.PropertyP.TorusColumn.exists_isPart_torusHalf`: small tubes around the tori of a
  column.
* `FurtherProofs.PropertyP.TwistedHalf.IsLine.exists_isPart_torusHalf`: tubes in a straight half.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The complex structure is turned by a unit function which is homotopic to one. -/
theorem IsUnitHomotopy.carriesField {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}
    {H : ℝ × X → ℍ[ℝ]} {w : X → ℍ[ℝ]} (h : IsUnitHomotopy H w) (s : X → ℍ[ℝ]) :
    Piece.CarriesField (id : X → X) s fun x => star (w x) * s x * w x := by
  obtain rfl : (fun x => H (1, x)) = w := funext h.apply_one
  let T : SpinTurn X :=
    { left := fun x => H (1, x)
      right := fun _ => 1
      path := fun p => (pairTurn (H p) 1)ᵀ
      contMDiff_left := h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_right := contMDiff_const
      contMDiff_path := fun i j p =>
        contMDiffAt_pairTurn (h.contMDiff p) contMDiffAt_const j i
      norm_left := fun x => h.norm_eq _
      norm_right := fun _ => norm_one
      det_ne_zero := fun p => by simp [Matrix.det_transpose, det_pairTurn, h.norm_eq]
      left_smul := fun g => h.smul_eq g 1
      right_smul := fun _ _ => rfl
      path_smul := fun g t x => by rw [h.smul_eq]
      path_zero := fun x => by rw [h.apply_zero, pairTurn_one, Matrix.transpose_one] }
  have hT (x) : T.matrix x = 1 := by
    show (pairTurn (H (1, x)) 1)ᵀ * pairTurn (H (1, x)) 1 = 1
    rw [transpose_pairTurn, pairTurn_star_mul (h.norm_eq _) norm_one]
  refine ⟨T, fun i x => ?_, fun _ => rfl⟩
  rw [hT, mfderiv_id]
  simp [Matrix.one_apply]

section Tube

variable {Y : Piece (Fin 2 → ℤˣ) pairTwist}

/-- **Tubes around tori.**  Coordinates around a torus on which the group acts by translations give
a part, up to a reflection of the plane. -/
theorem exists_isPart_tube_of_smul {g : ℂ × EuclideanSpace ℝ (Fin 2) → Y}
    (hg : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) ∞ g)
    (hG : ∀ (a : Fin 2 → ℤˣ) z (s s' : EuclideanSpace ℝ (Fin 2)),
      (∀ i, s' i = s i + if a i = 1 then 0 else 1) → a • g (z, s) = g (z, s'))
    (hi : ∀ p p', g p = g p' → p.1 = p'.1 ∧ ∀ i, ∃ m : ℤ, p.2 i = p'.2 i + m) :
    ∃ (κ : ℂ ≃L[ℝ] ℂ) (τ : torusPiece 0 isLocalFrameOn_planeFrame → Y),
      (∀ z, ‖κ z‖ = ‖z‖) ∧ Piece.IsPart τ ∧
      ∀ p, τ (torusPiece.mk 0 isLocalFrameOn_planeFrame p) = g (κ p.1, p.2) := by
  have hl := torusPiece.isLocalDiffeomorph_mk 0 isLocalFrameOn_planeFrame
  -- the periods
  have h1 (z) (s s' : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ)
      (hm : ∀ i, s' i = s i + 2 * m i) : g (z, s') = g (z, s) := by
    have h2 := periodic_int (f := fun q : (Fin 2 → ℝ) × ℂ => g (q.2, WithLp.toLp 2 (2 • q.1)))
      (fun i q => by
        let a : Fin 2 → ℤˣ := fun l => if l = i then -1 else 1
        have h3 := hG a q.2 (WithLp.toLp 2 (2 • q.1)) (WithLp.toLp 2 (2 • q.1 + Pi.single i 1))
          fun l => by by_cases hl : l = i <;> simp [a, hl]
        have h4 := hG a q.2 (WithLp.toLp 2 (2 • q.1 + Pi.single i 1))
          (WithLp.toLp 2 (2 • (q.1 + Pi.single i 1))) fun l => by
            by_cases hl : l = i
            · subst hl
              simp [a]
              ring
            · simp [a, hl]
        have h5 : a * a = 1 := funext fun l => Int.units_mul_self (a l)
        simp only [Prod.fst_add, Prod.snd_add, add_zero]
        rw [← h4, ← h3, smul_smul, h5, one_smul]) m ((2 : ℝ)⁻¹ • fun i => s i, z)
    have h6 : (WithLp.toLp 2 (2 • ((2 : ℝ)⁻¹ • (fun i => s i) + fun i => (m i : ℝ))) :
        EuclideanSpace ℝ (Fin 2)) = s' := by
      ext i
      simp [hm]
    have h7 : (WithLp.toLp 2 (2 • (2 : ℝ)⁻¹ • fun i => s i) : EuclideanSpace ℝ (Fin 2)) = s := by
      ext i
      simp
    refine Eq.trans ?_ (h2.trans (congrArg (fun v => g (z, v)) h7))
    exact congrArg g (Prod.ext (add_zero z).symm h6.symm)
  have h2 (p p') : g p = g p' ↔ p.1 = p'.1 ∧ ∀ i, ∃ m : ℤ, p.2 i = p'.2 i + 2 * m := by
    refine ⟨fun h => ?_, fun ⟨h, hm⟩ => ?_⟩
    · obtain ⟨h3, hm⟩ := hi p p' h
      choose m hm using hm
      let a : Fin 2 → ℤˣ := fun i => if m i % 2 = 0 then 1 else -1
      let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => p'.2 i + if a i = 1 then 0 else 1
      have h4 (i) : (m i : ℝ) = (if a i = 1 then 0 else 1) + 2 * (m i / 2 : ℤ) := by
        have h5 : m i = (if a i = 1 then 0 else 1) + 2 * (m i / 2) := by
          simp only [a]
          split_ifs with h6 h7 h7 <;> first | omega | simp_all
        conv_lhs => rw [h5]
        split_ifs <;> push_cast <;> rfl
      have h5 : a • g p' = g p' := by
        conv_rhs => rw [← h]
        refine (hG a p'.1 p'.2 s fun i => rfl).trans ?_
        rw [← h3]
        refine (h1 p.1 s p.2 (fun i => m i / 2) fun i => ?_).symm
        rw [hm, h4]
        exact (add_assoc _ _ _).symm
      have h6 := Y.isTwist.eq_one_of_smul_eq a _ h5
      refine ⟨h3, fun i => ⟨m i / 2, ?_⟩⟩
      rw [hm, h4, h6]
      simp
    · choose m hm using hm
      rw [← Prod.mk.eta (p := p), h, h1 p'.1 p'.2 p.2 m hm]
  have main (κ : ℂ ≃L[ℝ] ℂ) (hκ1 : ∀ z, ‖κ z‖ = ‖z‖)
      (hM : ∀ p, ∃ M : Matrix (Fin 4) (Fin 4) ℝ, 0 < M.det ∧ ∀ i,
        mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) (fun p => g (κ p.1, p.2)) p (tubeFrame i p) =
          ∑ j, M i j • Y.frame j (g (κ p.1, p.2))) :
      ∃ (κ : ℂ ≃L[ℝ] ℂ) (τ : torusPiece 0 isLocalFrameOn_planeFrame → Y),
        (∀ z, ‖κ z‖ = ‖z‖) ∧ Piece.IsPart τ ∧
        ∀ p, τ (torusPiece.mk 0 isLocalFrameOn_planeFrame p) = g (κ p.1, p.2) := by
    have hκ : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
        fun p : ℂ × EuclideanSpace ℝ (Fin 2) => (κ p.1, p.2) :=
      (κ.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h3 (p p') : g (κ p.1, p.2) = g (κ p'.1, p'.2) ↔
        torusPiece.mk 0 isLocalFrameOn_planeFrame p =
          torusPiece.mk 0 isLocalFrameOn_planeFrame p' := by
      rw [h2, torusPiece.mk_eq_iff, κ.injective.eq_iff]
    obtain ⟨τ, hτ, -, hτs⟩ := exists_descend isOpen_univ (fun p _ => hl p)
      (hg.contMDiff.comp hκ).contMDiffOn (fun p _ p' _ hp => (h3 p p').2 hp) fun _ => g 0
    have hτ1 (p) : τ (torusPiece.mk 0 isLocalFrameOn_planeFrame p) = g (κ p.1, p.2) := hτ p trivial
    refine ⟨κ, τ, hκ1, ⟨fun x y hxy => ?_, fun x => ?_, fun a x => ?_, fun x => ?_⟩, hτ1⟩ <;>
      obtain ⟨p, rfl⟩ := torusPiece.exists_mk_eq 0 isLocalFrameOn_planeFrame x
    · obtain ⟨p', rfl⟩ := torusPiece.exists_mk_eq 0 isLocalFrameOn_planeFrame y
      rw [hτ1, hτ1] at hxy
      exact (h3 p p').1 hxy
    · exact hτs p trivial
    · rw [torusPiece.smul_mk 0 isLocalFrameOn_planeFrame a p.1
        (s' := WithLp.toLp 2 fun i => p.2 i + if a i = 1 then 0 else 1) fun i => rfl, hτ1, hτ1]
      exact (hG a _ _ _ fun i => rfl).symm
    · obtain ⟨M, hM0, hM⟩ := hM p
      refine ⟨M, hM0, fun i => ?_⟩
      rw [← torusPiece.mfderiv_mk, hτ1]
      refine (mfderiv_comp_apply p ((hτs p trivial).mdifferentiableAt (by simp))
        ((hl p).contMDiffAt.mdifferentiableAt (by simp)) _).symm.trans ?_
      rw [show τ ∘ torusPiece.mk 0 isLocalFrameOn_planeFrame = fun p => g (κ p.1, p.2) from
        funext hτ1]
      exact hM i
  obtain ⟨N, hN, hN0, hN1⟩ := exists_frameMatrix hg isLocalFrameOn_tubeFrame Y.isLocalFrameOn
  rcases forall_det_pos_or_neg hN hN0 with h3 | h3
  · exact main (.refl ℝ ℂ) (fun _ => rfl) fun p => ⟨N p, h3 p, hN1 p⟩
  · refine main Complex.conjCLE Complex.norm_conj fun p =>
      ⟨.diagonal ![1, -1, 1, 1] * N (Complex.conjCLE p.1, p.2), ?_, fun i => ?_⟩
    · rw [Matrix.det_mul, Matrix.det_diagonal]
      simpa [Fin.prod_univ_four] using h3 _
    · have h4 : MDifferentiableAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2))
          (fun p : ℂ × EuclideanSpace ℝ (Fin 2) => (Complex.conjCLE p.1, p.2)) p :=
        ((Complex.conjCLE.contDiff.contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd).mdifferentiableAt (n := ∞) (by simp)
      refine (mfderiv_comp_apply p ((hg _).contMDiffAt.mdifferentiableAt (by simp)) h4 _).trans ?_
      rw [mfderiv_conj_tubeFrame]
      refine (map_smul (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) g _) _ _).trans ?_
      rw [hN1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, Matrix.diagonal_mul]

end Tube

/-- The coordinates on a column in which the lines of the matrix `L` are the units of the tori. -/
def latticePoint (L : Fin 2 → Fin 2 → ℤ) (r : ℝ) (s : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![r, s 0 * L 0 0 + s 1 * L 1 0, s 0 * L 0 1 + s 1 * L 1 1]

/-- The coordinates are linear. -/
def latticeEquiv {L : Fin 2 → Fin 2 → ℤ} {d : ℤ} (hd : d * (L 0 0 * L 1 1 - L 0 1 * L 1 0) = 1) :
    (ℂ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × (Fin 3 → ℝ) :=
  have hd' : (d : ℝ) * (L 0 0 * L 1 1 - L 0 1 * L 1 0) = 1 := by exact_mod_cast hd
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1.re, latticePoint L p.1.im p.2)
      invFun := fun q => (⟨q.1, q.2 0⟩,
        !₂[d * (q.2 1 * L 1 1 - q.2 2 * L 1 0), d * (q.2 2 * L 0 0 - q.2 1 * L 0 1)])
      map_add' := fun p q => Prod.ext rfl (by
        ext i
        fin_cases i <;> simp [latticePoint] <;> ring)
      map_smul' := fun r p => Prod.ext (by simp) (by
        ext i
        fin_cases i <;> simp [latticePoint] <;> ring)
      left_inv := fun p => Prod.ext rfl (by
        ext i
        fin_cases i
        · simp [latticePoint]
          linear_combination p.2 0 * hd'
        · simp [latticePoint]
          linear_combination p.2 1 * hd')
      right_inv := fun q => Prod.ext rfl (by
        ext i
        fin_cases i
        · simp [latticePoint]
        · simp [latticePoint]
          linear_combination q.2 1 * hd'
        · simp [latticePoint]
          linear_combination q.2 2 * hd') }

section Column

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]

/-- In suitable coordinates of the tori the group acts by the unit translations. -/
theorem TorusColumn.exists_smul_latticePoint (C : TorusColumn J N (Fin 2 → ℤˣ)) :
    ∃ (L : Fin 2 → Fin 2 → ℤ) (d : ℤ), d * (L 0 0 * L 1 1 - L 0 1 * L 1 0) = 1 ∧
      ∀ (a : Fin 2 → ℤˣ) (r : ℝ) (s s' : Fin 2 → ℝ), (∀ i, s' i = s i + if a i = 1 then 0 else 1) →
        a • C.coord (latticePoint L r s) = C.coord (latticePoint L r s') := by
  have h1 (a : Fin 2 → ℤˣ) (n : ℕ) : ∃ m : Fin 2, a ^ n = a ^ (m : ℕ) :=
    ⟨⟨n % 2, n.mod_lt two_pos⟩, pow_eq_pow_mod n (funext fun i => Int.units_sq (a i))⟩
  have key : ∀ a b : Fin 2 → ℤˣ, (∀ g, ∃ m n : Fin 2, g = a ^ (m : ℕ) * b ^ (n : ℕ)) →
      ∃ L : Fin 2 → Fin 2 → Fin 2, ((L 0 0 * L 1 1 : ℕ) - (L 0 1 * L 1 0 : ℕ) : ℤ) ^ 2 = 1 ∧
        a ^ (L 0 0 : ℕ) * b ^ (L 0 1 : ℕ) = ![-1, 1] ∧
        a ^ (L 1 0 : ℕ) * b ^ (L 1 1 : ℕ) = ![1, -1] := by decide
  obtain ⟨L, hL, h2, h3⟩ := key C.first C.second fun g => by
    obtain ⟨m, n, h⟩ := C.exists_eq_pow g
    obtain ⟨m', hm⟩ := h1 C.first m
    obtain ⟨n', hn⟩ := h1 C.second n
    exact ⟨m', n', by rw [h, hm, hn]⟩
  have h4 (m n : Fin 2) (x : Fin 3 → ℝ) : (C.first ^ (m : ℕ) * C.second ^ (n : ℕ)) • C.coord x =
      C.coord (x + ![0, ((m : ℕ) : ℝ), ((n : ℕ) : ℝ)]) := by
    have h5 : x + ![0, ((m : ℕ) : ℝ), ((n : ℕ) : ℝ)] =
        x + Pi.single 2 ((n : ℕ) : ℝ) + Pi.single 1 ((m : ℕ) : ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [h5, mul_smul]
    fin_cases m <;> fin_cases n <;> simp [C.coord_add_first, C.coord_add_second]
  refine ⟨fun i k => (L i k : ℕ), ((L 0 0 * L 1 1 : ℕ) - (L 0 1 * L 1 0 : ℕ) : ℤ), ?_,
    fun a r s s' hs => ?_⟩
  · rw [← hL]
    push_cast
    ring
  · have h5 : ∀ a : Fin 2 → ℤˣ, a =
        (if a 0 = 1 then 1 else ![-1, 1]) * if a 1 = 1 then 1 else ![1, -1] := by decide
    rw [h5 a, mul_smul, ← h2, ← h3]
    split_ifs with h6 h7 h7 <;> simp only [one_smul, h4] <;> refine congrArg C.coord ?_ <;>
      ext i <;> fin_cases i <;> simp [latticePoint, hs, h6, h7] <;> ring

/-- **Tubes around the tori of a column**: if a piece contains the product of the line and a
three-manifold, then the torus of a column has small neighbourhoods which are parts.  The torus is
that over the point zero of the plane.  The complex structure does not depend on one of its
coordinates. -/
theorem TorusColumn.exists_isPart_torusHalf (C : TorusColumn J N (Fin 2 → ℤˣ))
    {Y : Piece (Fin 2 → ℤˣ) pairTwist} {v : Y → ℍ[ℝ]} (hv : Piece.IsField v) {j : ℝ × N → Y}
    (hj : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) (𝓡 4) ∞ j) (hj1 : Injective j)
    (hjG : ∀ (a : Fin 2 → ℤˣ) t y, a • j (t, y) = j (t, a • y)) {c : N → ℍ[ℝ]}
    (hjc : ∀ p, v (j p) = c p.2) {i : Fin 3} (hi : i ≠ 0)
    (hc : ∀ x r, c (C.coord (x + Pi.single i r)) = c (C.coord x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : Fin 2 → ℤ) (φ : (torusHalf (.whole 1) n).toPiece → Y), Piece.IsPart φ ∧
      Piece.CarriesField φ (fun _ => unitI) v ∧
      (∀ x, ∃ t y, |t| ≤ ε ∧ |y 0| ≤ ε ∧ φ x = j (t, C.coord y)) ∧
      ∀ p, (∃ ζ s, φ (sheetCoordinates n ζ (s, 0)) = j p) ↔
        p.1 = 0 ∧ ∃ y, y 0 = 0 ∧ C.coord y = p.2 := by
  obtain ⟨L, d, hd, hL⟩ := C.exists_smul_latticePoint
  -- the complex structure on the column
  have hc1 (y) : c y = v (j (0, y)) := (hjc (0, y)).symm
  have hc2 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c := by
    rw [funext hc1]
    exact hv.contMDiff.comp (hj.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hc3 (g : Fin 2 → ℤˣ) (y) : c (g • y) = c y := by
    rw [hc1, ← hjG, hv.smul, ← hc1]
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, ∀ x, c (C.coord x) = c (C.coord ![x 0, x k.succ, x k.succ]) := by
    fin_cases i
    · exact absurd rfl hi
    · refine ⟨1, fun x => ?_⟩
      rw [← hc x (x 2 - x 1)]
      refine congrArg (c ∘ C.coord) ?_
      ext l
      fin_cases l <;> simp
    · refine ⟨0, fun x => ?_⟩
      rw [← hc x (x 1 - x 2)]
      refine congrArg (c ∘ C.coord) ?_
      ext l
      fin_cases l <;> simp
  -- the tube
  let g (p : ℂ × EuclideanSpace ℝ (Fin 2)) : Y := j (p.1.re, C.coord (latticePoint L p.1.im p.2))
  have hg : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) ∞ g := fun p => by
    have h1 : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) ∞
        (latticeEquiv hd) := by
      rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
        chartedSpaceSelf_prod]
      exact (latticeEquiv hd).toDiffeomorph.isLocalDiffeomorph
    exact (h1 p).comp _ _ ((((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
      (C.isLocalDiffeomorph _)).comp _ _ (hj _))
  obtain ⟨κ, τ', hκ, hτ', hτg⟩ := exists_isPart_tube_of_smul hg (fun a z s s' hs => by
      simp only [g]
      rw [hjG, hL a _ _ _ hs]) fun p p' hp => by
    have h1 := hj1 hp
    obtain ⟨m, n, hmn⟩ := C.exists_eq_add (congrArg Prod.snd h1)
    have hd' : (d : ℝ) * (L 0 0 * L 1 1 - L 0 1 * L 1 0) = 1 := by exact_mod_cast hd
    have h2 : p.1.im = p'.1.im + 0 + 0 := congrFun hmn 0
    have h3 : p.2 0 * L 0 0 + p.2 1 * L 1 0 = p'.2 0 * L 0 0 + p'.2 1 * L 1 0 + m + 0 :=
      congrFun hmn 1
    have h4 : p.2 0 * L 0 1 + p.2 1 * L 1 1 = p'.2 0 * L 0 1 + p'.2 1 * L 1 1 + 0 + n :=
      congrFun hmn 2
    refine ⟨Complex.ext (congrArg Prod.fst h1) (by simpa using h2), Fin.forall_fin_two.2
      ⟨⟨d * (m * L 1 1 - n * L 1 0), ?_⟩, ⟨d * (n * L 0 0 - m * L 0 1), ?_⟩⟩⟩
    · push_cast
      linear_combination (p'.2 0 - p.2 0) * hd' + d * L 1 1 * h3 - d * L 1 0 * h4
    · push_cast
      linear_combination (p'.2 1 - p.2 1) * hd' + d * L 0 0 * h4 - d * L 0 1 * h3
  obtain ⟨n, φ, T, hφ, hT, hT1, hφτ⟩ := exists_isTurn_tube hτ' (ρ := ε / 4) (by positivity)
  have hA := isTorusAtlas_sheetCoordinates (k := 1) n
  let y (p : (Fin 2 → ℝ) × ℂ) : Fin 3 → ℝ := latticePoint L (κ (squareMap (ε / 4) p.2)).im p.1
  have hφ1 (ζ p) : φ (sheetCoordinates n ζ p) =
      j ((κ (squareMap (ε / 4) p.2)).re, C.coord (y p)) := by rw [hφτ, hτg]
  -- the complex structure of the tube
  let q (p : ℝ × ℂ) : ℍ[ℝ] := c (C.coord ![(κ (squareMap (ε / 4) p.2)).im, p.1, p.1])
  have hq : ContDiff ℝ ∞ q := by
    refine (hc2.comp C.isLocalDiffeomorph.contMDiff).contDiff.comp (contDiff_pi.2 fun l => ?_)
    have h1 := Complex.imCLM.contDiff.comp (κ.contDiff.comp
      ((contDiff_squareMap (ε / 4)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))))
    fin_cases l
    exacts [h1, contDiff_fst, contDiff_fst]
  have hq1 (b) : Periodic (fun r => q (r, b)) 1 := fun r => by
    refine Eq.trans (congrArg (c ∘ C.coord) (funext fun l => ?_))
      ((congrArg c (C.coord_add_second _)).trans ((hc3 _ _).trans
        ((congrArg c (C.coord_add_first _)).trans (hc3 _ _))))
    simp only [Pi.add_apply]
    fin_cases l <;> simp
  obtain ⟨w, hw, hw1, hwq, hwp⟩ := exists_conj_unitI hq fun p => by
    simp only [q, hc1]
    exact hv.mul_self _
  have hwp' (m : ℤ) (r b) : w (r + m, b) = w (r, b) :=
    hwp _ _ (fun b => by simpa using (hq1 b).int_mul m r) b
  have hLk (r) (s : Fin 2 → ℝ) : latticePoint L r s k.succ = s 0 * L 0 k + s 1 * L 1 k := by
    fin_cases k <;> rfl
  obtain ⟨u, hu, hu1, hu2⟩ := hA.exists_eq_apply
    (F := fun _ p => w (latticePoint L 0 p.2.1 k.succ, p.2.2)) (fun ζ => hw.comp (by
      simp only [hLk]
      fun_prop)) fun ζ t i p => by
        have h1 : latticePoint L 0 (p + (Pi.single i 1, 0)).1 k.succ =
            latticePoint L 0 p.1 k.succ + L i k := by
          simp only [hLk, Prod.fst_add, Pi.add_apply]
          fin_cases i <;> simp <;> ring
        simp only [h1, hwp', Prod.snd_add, add_zero]
  have hu3 (x) : ‖u (0, x)‖ = 1 := by
    obtain ⟨ζ, p, rfl⟩ := hA.exists_eq x
    rw [hu1, hw1]
  have hu4 : (fun x => v (φ x)) = fun x => star (u (0, x)) * unitI * u (0, x) := by
    funext x
    obtain ⟨ζ, p, rfl⟩ := hA.exists_eq x
    rw [hu1, ← hwq, hφ1, hjc]
    refine (hk _).trans (congrArg (c ∘ C.coord) ?_)
    simp only [y, hLk]
    rfl
  obtain ⟨H, hH⟩ := hA.exists_isUnitHomotopy (w := fun x => u (0, x))
    (hu.comp (contMDiff_const.prodMk contMDiff_id)) hu3 fun g x => hu2 g 0 x
  have h1 : Piece.CarriesField φ (fun x => v (φ x)) v :=
    ⟨T, hT, fun x => by simp [(hT1 x).1]⟩
  rw [hu4] at h1
  have h0 (ζ s) : φ (sheetCoordinates n ζ (s, 0)) = j (0, C.coord (latticePoint L 0 s)) := by
    have h2 : squareMap (ε / 4) 0 = 0 := by simp [squareMap, Complex.ext_iff]
    simp only [hφ1, y, h2, map_zero, Complex.zero_re, Complex.zero_im]
  refine ⟨n, φ, hφ, h1.comp (hH.carriesField _) hφ .id, fun x => ?_, fun p => ⟨?_, ?_⟩⟩
  rotate_left
  · rintro ⟨ζ, s, hs⟩
    rw [← hj1 ((h0 ζ s).symm.trans hs)]
    exact ⟨rfl, _, rfl, rfl⟩
  · rintro ⟨hp, x, hx, hxp⟩
    have h2 := congrArg Prod.snd ((latticeEquiv hd).apply_symm_apply (0, x))
    have h3 : latticePoint L (x 0) ((latticeEquiv hd).symm (0, x)).2 = x := h2
    rw [hx] at h3
    exact ⟨1, _, (h0 _ _).trans (by rw [h3, hxp, ← hp])⟩
  obtain ⟨ζ, p, rfl⟩ := hA.exists_eq x
  have h2 : ‖κ (squareMap (ε / 4) p.2)‖ ≤ ε :=
    (hκ _).trans_le ((norm_squareMap_le (by positivity) p.2).trans (by linarith))
  exact ⟨_, _, (Complex.abs_re_le_norm _).trans h2, (Complex.abs_im_le_norm _).trans h2, hφ1 ζ p⟩

end Column

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {R : TwistedHalf (fun i y => -sheetsFrame id f i y) (fun y => -lineEndTurn A y)
    fun y => c (Sheets.proj y)}
  {τ : R.toPiece → ℝ} {j : OpenPartialHomeomorph (ℝ × N) R.toPiece}

/-- **Tubes in the product of the line and a three-manifold**: the torus of a column has small
neighbourhoods which are parts, if the complex structure does not depend on one coordinate of the
torus. -/
theorem TwistedHalf.IsLine.exists_isPart_torusHalf (h : R.IsLine c τ j)
    (C : TorusColumn J N (Fin 2 → ℤˣ)) {i : Fin 3} (hi : i ≠ 0)
    (hc : ∀ x r, c (C.coord (x + Pi.single i r)) = c (C.coord x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : Fin 2 → ℤ) (φ : (torusHalf (.whole 1) n).toPiece → R.toPiece), Piece.IsPart φ ∧
      Piece.CarriesField φ (fun _ => unitI) R.complexField ∧
      ∀ x, ∃ t y, |t| ≤ ε ∧ |y 0| ≤ ε ∧ φ x = j (t, C.coord y) :=
  let ⟨n, φ, hφ, hφc, hφj, _⟩ := C.exists_isPart_torusHalf
    ⟨R.contMDiff_complexField, R.complexField_mul_self, R.complexField_smul⟩
    (fun p => isLocalDiffeomorphAt_of_symm_contMDiffOn j h.isProductPart.contMDiffOn
      h.isProductPart.contMDiffOn_symm (h.isProductPart.mem_source (mem_univ p.1)))
    (fun p q hpq => j.injOn (h.isProductPart.mem_source (mem_univ p.1))
      (h.isProductPart.mem_source (mem_univ q.1)) hpq)
    (fun a t y => (h.isProductPart.smul a t y (mem_univ _)).symm) h.complexField_eq hi hc hε
  ⟨n, φ, hφ, hφc, hφj⟩

end FurtherProofs.PropertyP
