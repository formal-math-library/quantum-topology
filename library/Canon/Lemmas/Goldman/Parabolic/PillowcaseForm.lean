import Canon.Geometry.Manifold.FlatConnection.AtiyahBottGoldmanForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.HolonomyVelocity
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Quaternion
import Canon.Lemmas.Goldman.Parabolic.PillowcaseAlgebra
import Canon.Lemmas.Goldman.Parabolic.RelatorChain
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.StandardGenerators.Existence

/-!
# The form on the pillowcase of the sphere with four holes

Flat connections on the sphere with four holes and holonomy in the class of the quaternion `i`
round every hole: the family with loop holonomies `cos θⱼ i + sin θⱼ j` of angles `0`, `a`, `b`,
`b - a` carries, away from the four points where all commute, the Atiyah–Bott–Goldman form
`-(B (k, k) / 2) da ∧ db`.  The group is not abelian and the boundary terms contribute.

## Main results

* `Goldman.Pillowcase.exists_isAtiyahBottGoldmanForm`: the form.
* `Goldman.Pillowcase.exists_isAtiyahBottGoldmanForm_half_area`: for `B (X, Y) = Re (X Y)` it is
  half the area form, on the group presented by the relation of the four holes.
-/

open scoped Manifold ContDiff Quaternion commutatorElement
open Real Function TopologicalSpace

noncomputable section

namespace Goldman.Pillowcase

/-- The parameters at which the four units do not all commute. -/
def regularSet : Opens (ℝ × ℝ) :=
  ⟨{x | sin x.1 ≠ 0} ∪ {x | sin x.2 ≠ 0},
    (isOpen_ne_fun (by fun_prop) continuous_const).union
      (isOpen_ne_fun (by fun_prop) continuous_const)⟩

/-- The angles as linear forms. -/
def angleForm : Fin 4 → (ℝ × ℝ →L[ℝ] ℝ) :=
  ![0, ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ,
    ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ]

/-- The angles are linear. -/
theorem angle_eq (x : ℝ × ℝ) (j : Fin 4) : angle x j = angleForm j x := by
  fin_cases j <;> simp [angle, angleForm]

/-- The unit of a linear angle is smooth. -/
theorem contMDiff_loopUnit (L : ℝ × ℝ →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q => loopUnit (L q) := by
  refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
  have e : (Units.val ∘ fun q => loopUnit (L q)) = fun q : ℝ × ℝ =>
      cos (L q) • (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]) +
        sin (L q) • (Quaternion.ofFour 0 0 1 0 : ℍ[ℝ]) := by
    funext q
    ext <;> simp [loopUnit]
  rw [e]
  exact (((contDiff_cos.comp L.contDiff).smul contDiff_const).add
    ((contDiff_sin.comp L.contDiff).smul contDiff_const)).contMDiff

variable {Γ : Type} [Group Γ]

/-- A holonomy `loopUnit (L x)` has velocity `L v k`. -/
theorem holonomyVelocity_loopUnit (hol : regularSet → Γ →* ℍ[ℝ]ˣ) (γ : Γ) (L : ℝ × ℝ →L[ℝ] ℝ)
    (h : ∀ q, hol q γ = loopUnit (L q.1)) (w : regularSet) (v : ℝ × ℝ) :
    holonomyVelocity 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) hol w v γ = L v • tangentVector 0 1 0 := by
  let g : ℝ × ℝ → ℍ[ℝ]ˣ := fun q => loopUnit (L q)
  let Dg : ℝ × ℝ →L[ℝ] ℍ[ℝ] :=
    L.smulRight ((Quaternion.ofFour 0 (-sin (L w.1)) (cos (L w.1)) 0 : ℍ[ℝ]))
  have hg : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) g w.1 Dg := by
    refine ⟨((contMDiff_loopUnit L).continuous).continuousAt, ?_⟩
    have h1 := ((L.hasFDerivAt (x := w.1)).cos.smul_const
      (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ])).add
      ((L.hasFDerivAt (x := w.1)).sin.smul_const (Quaternion.ofFour 0 0 1 0 : ℍ[ℝ]))
    have e : (fun q : ℝ × ℝ => ((g q : ℍ[ℝ]ˣ) : ℍ[ℝ])) = fun q : ℝ × ℝ =>
        cos (L q) • (Quaternion.ofFour 0 1 0 0 : ℍ[ℝ]) +
          sin (L q) • (Quaternion.ofFour 0 0 1 0 : ℍ[ℝ]) := by
      funext q
      ext <;> simp [g, loopUnit]
    refine HasFDerivAt.hasFDerivWithinAt ?_
    show HasFDerivAt (fun q : ℝ × ℝ => ((g q : ℍ[ℝ]ˣ) : ℍ[ℝ])) Dg w.1
    rw [e]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    ext <;> simp [Dg] <;> ring
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun q => hol q γ) w v = Dg v := by
    rw [show (fun q => hol q γ) = g ∘ Subtype.val from funext h]
    refine (DFunLike.congr_fun (mfderiv_comp w hg.mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞) (U := regularSet)).mdifferentiableAt (by simp))) v).trans ?_
    rw [Manifold.mfderiv_opens_subtype_val, hg.mfderiv]
    rfl
  show @id ℍ[ℝ] (LieGroup.rightMaurerCartan 𝓘(ℝ, ℍ[ℝ]) (hol w γ)
    (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun q => hol q γ) w (![v] i))) =
      L v • @id ℍ[ℝ] (tangentVector 0 1 0)
  show (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun k : ℍ[ℝ]ˣ => k * (hol w γ)⁻¹) (hol w γ)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun q => hol q γ) w v) : ℍ[ℝ]) = _
  rw [hd]
  have hm := Units.mfderiv_mul_mul_apply (𝕜 := ℝ) 1 (hol w γ)⁻¹ (hol w γ) (Dg v)
  rw [show (fun k : ℍ[ℝ]ˣ => k * (hol w γ)⁻¹) = fun k => 1 * k * (hol w γ)⁻¹ from
    funext fun k => by rw [one_mul]]
  refine hm.trans ?_
  rw [h]
  show _ = L v • (Quaternion.ofFour _ _ _ _ : ℍ[ℝ])
  have hsc := sin_sq_add_cos_sq (L w.1)
  ext
  all_goals simp [loopUnit, Dg]
  all_goals first
    | linear_combination L v * hsc
    | linear_combination -(L v) * hsc
    | exact Or.inr (by ring)

variable {a b : Fin 0 → Γ} {c : Fin 4 → Γ}

/-- **The form on the pillowcase.**  For every invariant form `m` on the quaternions the family of
angles `0`, `a`, `b`, `b - a` has the form `-(B (k, k) / 2) da ∧ db`. -/
theorem exists_isAtiyahBottGoldmanForm (h : Surface.IsPresentedBySurfaceRelation a b c)
    (m : LieGroup.OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :
    ∃ hol : regularSet → Γ →* ℍ[ℝ]ˣ,
      (∀ w j, hol w (c j) = loopUnit (angle w.1 j)) ∧
      IsAtiyahBottGoldmanForm 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) m a b c (relatorChain a b c) hol
        fun _ => (-(1 / 2) * m.form (tangentVector 0 1 0) (tangentVector 0 1 0)) •
          LieGroup.planeArea := by
  set k := tangentVector 0 1 0
  set A := LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ
  have hex : ∀ w : regularSet, ∃ φ : Γ →* ℍ[ℝ]ˣ, ∀ j, φ (c j) = loopUnit (angle w.1 j) :=
    fun w => by
      obtain ⟨φ, hφ⟩ := h.exists_hom (A := fun i => i.elim0) (B := fun i => i.elim0)
        (C := fun j : Fin 4 => loopUnit (angle w.1 j))
        (by simpa [List.ofFn_succ, mul_assoc] using prod_loopUnit w.1)
      exact ⟨φ, fun j => by simpa using hφ (Sum.inr j)⟩
  choose hol hhol using hex
  have hlin : ∀ (q : regularSet) j, hol q (c j) = loopUnit (angleForm j q.1) := fun q j => by
    rw [hhol, angle_eq]
  have hsurj := h.1
  have hsmooth : ∀ γ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ fun w => hol w γ := fun γ => by
    obtain ⟨t, rfl⟩ := hsurj γ
    induction t using FreeGroup.induction_on with
    | C1 => simpa using contMDiff_const
    | of y =>
      rcases y with (i | i) | j
      · exact i.elim0
      · exact i.elim0
      · simpa [hlin, comp_def] using (contMDiff_loopUnit (angleForm j)).comp contMDiff_subtype_val
    | inv_of y hy => simpa [Pi.inv_def] using hy.inv
    | mul p q hp hq => simpa [Pi.mul_def] using hp.mul hq
  have hdiff := fun γ (w : regularSet) => ((hsmooth γ) w).mdifferentiableAt (n := ∞) (by simp)
  have hvel : ∀ w (v : ℝ × ℝ) j, holonomyVelocity 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) hol w v (c j) =
      angleForm j v • k := fun w v j =>
    holonomyVelocity_loopUnit hol (c j) (angleForm j) (fun q => hlin q j) w v
  have hr : ∀ w v γ, @id ℍ[ℝ] (holonomyVelocity 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) hol w v γ) =
      LieGroup.rightMomentDeriv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) (fun q => hol q γ) w v := fun w v γ => by
    have e : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun q => hol q γ) w (![v] i)) =
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun q => hol q γ) w v] :=
      funext fun i => by fin_cases i; rfl
    show @id ℍ[ℝ] (LieGroup.rightMaurerCartan 𝓘(ℝ, ℍ[ℝ]) (hol w γ)
      (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℍ[ℝ]) (fun q => hol q γ) w (![v] i))) = _
    rw [e]
    exact LieGroup.rightMaurerCartan_eq_adjointRep _ _
  have hcoc : ∀ w v γ δ, holonomyVelocity 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) hol w v (γ * δ) =
      holonomyVelocity 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) hol w v γ +
        A (hol w γ) (holonomyVelocity 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) hol w v δ) := fun w v γ δ => by
    refine (hr w v (γ * δ)).trans
      ((LieGroup.rightMomentDeriv_hom_mul (fun γ => hdiff γ w) v γ δ).trans ?_)
    rw [← hr, ← hr]
    rfl
  have hAk : ∀ θ, A (loopUnit θ) k = -k := fun θ => by
    refine (conj_tangentVector θ 0 1 0).trans ?_
    show (Quaternion.ofFour _ _ _ _ : ℍ[ℝ]) = -(Quaternion.ofFour _ _ _ _ : ℍ[ℝ])
    ext <;> simp
  refine ⟨hol, hhol, ⟨h, by simp⟩, ⟨hsmooth, fun w (v : ℝ × ℝ) => ⟨hcoc w v, fun j => ?_⟩⟩,
    fun w (v : ℝ × ℝ) z hz => ?_, fun w U hU => ?_,
    fun w (v : ℝ × ℝ) (v' : ℝ × ℝ) ξ hξ => ?_⟩
  · refine ⟨(angleForm j v / 2) • k, ?_⟩
    refine (hvel w v j).trans ?_
    show _ = _ - A (hol w (c j)) _
    rw [hlin, map_smul, hAk]
    module
  · have hj : ∀ j, angleForm j v = 2 * (@id ℍ[ℝ] z).imK := fun j => by
      have e := (hvel w v j).symm.trans ((hz (c j)).trans (by rw [hlin, sub_conj]))
      rw [← tangentVector_zero (angleForm j w.1)] at e
      exact congrArg QuaternionAlgebra.imK (show (Quaternion.ofFour _ _ _ _ : ℍ[ℝ]) =
        Quaternion.ofFour _ _ _ _ from e)
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    simp [angleForm] at h0 h1 h2
    exact Prod.ext (show v.1 = 0 by linarith) (show v.2 = 0 by linarith)
  · have hU1 : U 1 = 0 := by simpa using hU.1 1 1
    have hcoord : ∀ j, ∃ p q : ℝ, U (c j) = tangentVector (angle w.1 j) p q := fun j => by
      obtain ⟨ξ, hξ⟩ := hU.2 j
      exact ⟨_, _, hξ.trans (by rw [hhol]; exact sub_conj _ ξ)⟩
    choose p q hpq using hcoord
    have hprod : c 0 * (c 1 * (c 2 * c 3)) = 1 := by
      simpa [Goldman.commutatorPrefix, List.ofFn_succ] using h.relation
    have hsum : U (c 0) + A (loopUnit 0) (U (c 1) + A (loopUnit w.1.1) (U (c 2) +
        A (loopUnit w.1.2) (U (c 3)))) = 0 := by
      have e := hU1
      rw [← hprod, hU.1, hU.1, hU.1, hhol, hhol, hhol] at e
      exact e
    simp only [hpq, map_add, A, conj_tangentVector] at hsum
    obtain ⟨hk, hs, hc⟩ := coord_of_sum_eq_zero hsum
    simp [angle] at hk hs hc
    have h13 : 2 * w.1.2 - (w.1.2 - w.1.1) - 2 * w.1.1 = w.1.2 - w.1.1 := by ring
    rw [h13] at hs hc
    obtain ⟨s, t, e0, e1, e2, e3⟩ := exists_solution (a := w.1.1) (b := w.1.2) (q₀ := q 0)
      (q₁ := q 1) (q₂ := q 2) (q₃ := q 3) (by simpa [regularSet] using w.2)
      (by linear_combination -hs) (by linear_combination hc)
    let z : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ := (Quaternion.ofFour 0 s t (p 0 / 2) : ℍ[ℝ])
    let vv : ℝ × ℝ := (p 1 - p 0, p 2 - p 0)
    refine ⟨vv, z, ?_⟩
    refine LieGroup.eq_of_cocycle_of_generators (I := 𝓘(ℝ, ℍ[ℝ])) hsurj (ψ := hol w) hU.1
      (V := fun γ => holonomyVelocity 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) hol w vv γ +
        (z - A (hol w γ) z)) (fun γ δ => ?_) fun y => ?_
    · have key : ∀ X Y, X + A (hol w γ) Y + (z - A (hol w (γ * δ)) z) =
          X + (z - A (hol w γ) z) + A (hol w γ) (Y + (z - A (hol w δ) z)) := fun X Y => by
        rw [map_add, map_sub, map_mul, map_mul, Module.End.mul_apply]
        abel
      exact (congrArg (· + _) (hcoc w vv γ δ)).trans (key _ _)
    · rcases y with (i | i) | j
      · exact i.elim0
      · exact i.elim0
      · show U (c j) = _ + (z - A (hol w (c j)) z)
        refine Eq.trans ?_ (congrArg (· + _) (hvel w vv j)).symm
        rw [hhol, sub_conj, ← tangentVector_zero (angle w.1 j), tangentVector_add, hpq]
        have e4 : (@id ℍ[ℝ] z).imK = p 0 / 2 ∧ (@id ℍ[ℝ] z).imI = s ∧ (@id ℍ[ℝ] z).imJ = t := by
          refine ⟨?_, ?_, ?_⟩ <;> simp [z]
        rw [e4.1, e4.2.1, e4.2.2]
        congr 1 <;> fin_cases j <;> simp [angle, angleForm, e0, e1, e2, e3] <;> linarith
  · show (-(1 / 2) * m.form k k) * LieGroup.planeArea ![v, v'] = _
    have hB : ∀ (g : ℍ[ℝ]ˣ) X Y, m.form (A g X) (A g Y) = m.form X Y := fun g X Y =>
      m.adjoint_invariant g X Y
    have hξk : ∀ j, 2 * m.form (ξ j) k = angleForm j v * m.form k k := fun j => by
      have e := congrArg (fun X => m.form X k) ((hξ j).symm.trans (hvel w v j))
      rw [hlin] at e
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
      have e' : m.form (A (loopUnit (angleForm j w.1)) (ξ j)) k = -m.form (ξ j) k := by
        rw [← hB (loopUnit (angleForm j w.1)) (ξ j) k, hAk, map_neg, neg_neg]
      linear_combination e + e'
    have hchain : ∀ w₁ w₂ : Γ → GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ,
        (∀ x y, w₁ (x * y) = w₁ x + A (hol w x) (w₁ y)) →
        cupPairing 𝓘(ℝ, ℍ[ℝ]) m.form (hol w) (relatorChain a b c) w₁ w₂ =
          m.form (w₁ (c 0)) (A (hol w (c 0)) (w₂ (c 1))) +
            m.form (w₁ (c 0) + A (hol w (c 0)) (w₁ (c 1)))
              (A (hol w (c 0)) (A (hol w (c 1)) (w₂ (c 2)))) +
            m.form (w₁ (c 0) + A (hol w (c 0)) (w₁ (c 1)) +
              A (hol w (c 0)) (A (hol w (c 1)) (w₁ (c 2))))
              (A (hol w (c 0)) (A (hol w (c 1)) (A (hol w (c 2)) (w₂ (c 3))))) := by
      intro w₁ w₂ hw
      have h1 : w₁ 1 = 0 := by simpa using hw 1 1
      rw [cupPairing_eq_linearCombination_comp, relatorChain_eq, fanChain]
      simp [QuasiHamiltonian.handleLetters, List.ofFn_succ]
      erw [Fin.sum_univ_four]
      simp [hw, h1, map_add, A]
      ring
    rw [parabolicCupPairing, hchain _ _ (hcoc w v), Fin.sum_univ_four, LieGroup.planeArea_apply]
    simp only [hvel, hlin, map_smul, map_add, hAk, map_neg, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
    have g0 := hξk 0
    have g1 := hξk 1
    have g2 := hξk 2
    have g3 := hξk 3
    simp [angleForm] at g0 g1 g2 g3 ⊢
    linear_combination (-v'.1 / 2) * g1 + (-v'.2 / 2) * g2 + (-(v'.2 - v'.1) / 2) * g3

/-- For the form `Re (X Y)` the group of the sphere with four holes has a family carrying half the
area form. -/
theorem exists_isAtiyahBottGoldmanForm_half_area :
    ∃ (m : LieGroup.OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) (Γ : Type) (_ : Group Γ)
      (a b : Fin 0 → Γ) (c : Fin 4 → Γ) (hol : regularSet → Γ →* ℍ[ℝ]ˣ),
      (∀ w j, hol w (c j) = loopUnit (angle w.1 j)) ∧
      IsAtiyahBottGoldmanForm 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) m a b c (relatorChain a b c) hol
        fun _ => (1 / 2 : ℝ) • LieGroup.planeArea := by
  obtain ⟨m, hm⟩ := LieGroup.exists_orthogonalStructure_re_mul
  obtain ⟨hol, h1, h2⟩ := exists_isAtiyahBottGoldmanForm
    (Surface.isPresentedBySurfaceRelation_of_mulEquiv
      (MulEquiv.refl (PresentedGroup {Surface.boundedRelator 0 4}))) m
  have e : -(1 / 2) * m.form (tangentVector 0 1 0) (tangentVector 0 1 0) = (1 / 2 : ℝ) := by
    rw [show m.form (tangentVector 0 1 0) (tangentVector 0 1 0) = -1 from
      (hm _ _).trans (show ((Quaternion.ofFour 0 (-(0 * sin 0)) (0 * cos 0) 1 : ℍ[ℝ]) *
        Quaternion.ofFour 0 (-(0 * sin 0)) (0 * cos 0) 1).re = -1 by simp)]
    norm_num
  rw [e] at h2
  exact ⟨m, _, inferInstance, _, _, _, hol, h1, h2⟩

end Goldman.Pillowcase
