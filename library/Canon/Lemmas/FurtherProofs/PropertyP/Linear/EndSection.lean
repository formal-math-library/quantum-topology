/-
Twisted forms on a torus end in flat coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndPair
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedSpaces
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndOperator

/-!
# Twisted forms on torus ends

The turn of the frame is invariant under the translations of the lattice and those by which the
group of the twist acts.  So twisted forms are twisted sections in the coordinates of an end.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.isTwistedSection_pullForm`: one-forms.
* `FurtherProofs.PropertyP.TorusEnd.isTwistedSection_pullValue`: pairs of a function and a
  self-dual form.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP.TorusEnd

/-- Matrices preserve the forms with imaginary coefficients. -/
theorem formTurn_mem_imaginaryForms (R : Matrix (Fin 4) (Fin 4) ℝ) {p : FormSpace}
    (hp : p ∈ imaginaryForms) : formTurn R p ∈ imaginaryForms := fun i =>
  Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb]) rfl
    fun j _ => by simp [hp j]

/-- The group of the twist acts on each coefficient. -/
theorem formTurn_twistForm {G : Type*} (R : Matrix (Fin 4) (Fin 4) ℝ) (q : G → ℍ[ℝ]) (g : G)
    (p : FormSpace) :
    formTurn R (twistForm q g p) = twistForm q g (formTurn R p) := by
  ext i : 1
  simp only [formTurn_apply, twistForm_apply, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
    mul_smul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} (Φ : TorusEnd e G) {y : Space 4} {u b : M → FormSpace} {g h : G}

variable [IsManifold I ∞ M]

/-- The turn does not change under the translations by which the group acts. -/
theorem turnAt_add_step (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (g : G)
    (hy : 0 < y 0) : Φ.turnAt (y + Φ.step g) = Φ.turnAt y := by
  ext i j
  have h0 : 0 < (y + Φ.step g) 0 := by simpa [step, torusPoint_apply_zero] using hy
  let c : M → E → ℝ := fun x v => he.coeff j x v
  have h1 : Φ.coord ∘ (fun z => z + Φ.step g) =ᶠ[𝓝 y] fun z => g • Φ.coord z :=
    Filter.eventually_of_mem ((isOpen_slab isOpen_Ioi).mem_nhds hy) fun z hz => Φ.coord_add g hz
  have h2 : (mfderiv 𝓘(ℝ, Space 4) I Φ.coord (y + Φ.step g) (basisVec i) : E) =
      mfderiv 𝓘(ℝ, Space 4) I (fun z => g • Φ.coord z) y (basisVec i) := by
    have h3 : HasMFDerivAt 𝓘(ℝ, Space 4) 𝓘(ℝ, Space 4) (fun z => z + Φ.step g) y
        (ContinuousLinearMap.id ℝ (Space 4)) := ((hasFDerivAt_id y).add_const _).hasMFDerivAt
    have h4 := (HasMFDerivAt.comp y (Φ.mdifferentiableAt_coord h0).hasMFDerivAt h3).mfderiv
    exact congrArg (fun L : Space 4 →L[ℝ] E => L (basisVec i))
      (h4.symm.trans (h1.mfderiv_eq (I := 𝓘(ℝ, Space 4)) (I' := I)))
  have hg := ht.isFrameIdentification g
  have h3 : c (g • Φ.coord y) (mfderiv 𝓘(ℝ, Space 4) I (fun z => g • Φ.coord z) y (basisVec i)) =
      c (Φ.coord y) (mfderiv 𝓘(ℝ, Space 4) I Φ.coord y (basisVec i)) := by
    have h4 := mfderiv_comp y (hg.mdifferentiableAt (x := Φ.coord y) (mem_univ _))
      (Φ.mdifferentiableAt_coord hy)
    exact (congrArg (he.coeff j (g • Φ.coord y)) (DFunLike.congr_fun h4 (basisVec i))).trans
      (hg.coeff_mfderiv (mem_univ _) j _)
  have h4 : Φ.turnAt (y + Φ.step g) i j =
      c (Φ.coord (y + Φ.step g)) (mfderiv 𝓘(ℝ, Space 4) I Φ.coord (y + Φ.step g) (basisVec i)) :=
    (Φ.coeff_mfderiv_coord h0 i j).symm
  have h5 : Φ.turnAt y i j = c (Φ.coord y) (mfderiv 𝓘(ℝ, Space 4) I Φ.coord y (basisVec i)) :=
    (Φ.coeff_mfderiv_coord hy i j).symm
  rw [h4, h5, ← h3]
  exact congrArg₂ c (Φ.coord_add g hy) h2

/-- The turn is periodic. -/
theorem turnAt_add_int (he : IsLocalFrameOn I E ∞ e univ) (y : Space 4) (n : Fin 3 → ℤ) :
    Φ.turnAt (y + torusPoint Φ.length (0, fun i => n i)) = Φ.turnAt y := by
  rw [turnAt, map_add, torusCoord_torusPoint Φ.length_pos]
  refine Φ.turn_eq he one_pos one_pos ((Φ.toFun_eq_iff _ _ _ _ one_pos one_pos).2
    ⟨rfl, n, fun i => rfl⟩)

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] {J : Set ℝ}

/-- **Twisted one-forms** are twisted sections in the coordinates of the end. -/
theorem isTwistedSection_pullForm (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hu : ContMDiff I 𝓘(ℝ, FormSpace) ∞ u) (hut : IsCarried (twistForm q) imaginaryForms u)
    (hJ : J ⊆ Ioi 0) (g h : G) :
    IsTwistedSection Φ.length ![Φ.step g, Φ.step h] ![q g, q h] J (Φ.pullForm u) where
  contDiffOn := (Φ.contDiffOn_pullForm he hu).mono fun _ hx => hJ hx
  mem x _ := formTurn_mem_imaginaryForms _ (hut.mem _)
  apply_add k i x hx := by
    have h1 (g : G) : Φ.pullForm u (x + Φ.step g) = twistForm q g (Φ.pullForm u x) := by
      rw [pullForm, Φ.turnAt_add_step he ht g (hJ hx), step, Φ.coord_add g (hJ hx), hut.smul,
        formTurn_twistForm, pullForm]
    fin_cases k
    · exact congrArg (fun p : FormSpace => p i) (h1 g)
    · exact congrArg (fun p : FormSpace => p i) (h1 h)
  isSlicePeriodic x hx n := by
    rw [pullForm, Φ.turnAt_add_int he, Φ.coord_add_int (hJ hx), pullForm]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- **Pairs of a function and a self-dual form** are twisted sections in the coordinates of the
end. -/
theorem isTwistedSection_pullValue (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hb : ContMDiff I 𝓘(ℝ, FormSpace) ∞ b) (hbt : IsCarried (twistForm q) imaginaryForms b)
    (hJ : J ⊆ Ioi 0) (g h : G) :
    IsTwistedSection Φ.length ![Φ.step g, Φ.step h] ![q g, q h] J (Φ.pullValue b) where
  contDiffOn := (Φ.contDiffOn_pullValue hb).mono fun _ hx => hJ hx
  mem x _ := formTurn_mem_imaginaryForms _ (hbt.mem _)
  apply_add k i x hx := by
    have h1 (g : G) : Φ.pullValue b (x + Φ.step g) = twistForm q g (Φ.pullValue b x) := by
      rw [pullValue, Φ.turnAt_add_step he ht g (hJ hx), step, Φ.coord_add g (hJ hx), hbt.smul,
        formTurn_twistForm, pullValue]
    fin_cases k
    · exact congrArg (fun p : FormSpace => p i) (h1 g)
    · exact congrArg (fun p : FormSpace => p i) (h1 h)
  isSlicePeriodic x hx n := by
    rw [pullValue, Φ.turnAt_add_int he, Φ.coord_add_int (hJ hx), pullValue]

end FurtherProofs.PropertyP.TorusEnd
