/-
The twists by characters with values in the centre preserve the complex structures.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Lift

/-!
# Twists by characters

The tensor product with a character `χ` of the surface group with values in the centre of `SU(n)`
acts on the moduli space.  It does not change the adjoint representation, so it preserves twisted
holomorphic forms and their periods, and hence the complex structures.  The lifts of the twists to
the prequantum line bundle preserve holomorphic sections.

## Main definitions

* `FurtherTheory.Faithful.twistModuli`: the action on the irreducible locus.

## Main results

* `FurtherTheory.Faithful.isRotationBy_twist`: the twists are holomorphic.
* `FurtherTheory.Faithful.comp_twist_mem_verlindeFibre`
-/

open Complex Matrix Set FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- A homomorphism to a commutative group kills the relator of the surface group. -/
theorem lift_surfaceWord_comm {A : Type*} [Group A] (hA : ∀ a b : A, a * b = b * a)
    (c : Fin g × Fin 2 → A) : FreeGroup.lift c (FreeGroup.mk (surfaceWord g)) = 1 := by
  rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  simp only [List.mem_map, List.mem_ofFn] at hx
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, hA]

/-- The value at a word after multiplication of the generators by central elements. -/
theorem lift_centre_mul {ι G : Type*} [Group G] (c : ι → Subgroup.center G) (a : ι → G)
    (w : FreeGroup ι) : FreeGroup.lift (fun x => (c x).1 * a x) w =
      (FreeGroup.lift c w).1 * FreeGroup.lift a w := by
  have hz : ∀ (z : Subgroup.center G) (y : G), y * z.1 = z.1 * y := fun z =>
    Subgroup.mem_center_iff.1 z.2
  let A : FreeGroup ι →* G :=
    { toFun := fun w => (FreeGroup.lift c w).1 * FreeGroup.lift a w
      map_one' := by simp
      map_mul' := fun v w => by
        rw [map_mul, map_mul, Subgroup.coe_mul, mul_assoc, mul_assoc,
          ← mul_assoc (FreeGroup.lift a v), hz, mul_assoc] }
  exact DFunLike.congr_fun (show FreeGroup.lift (fun x => (c x).1 * a x) = A from
    FreeGroup.ext_hom _ _ fun x => by simp [A]) w

/-- The central elements of `SU(n)` are scalar matrices. -/
theorem exists_centre_eq_smul (j : ZMod n) :
    ∃ e : ℂ, e * star e = 1 ∧ (specialUnitaryCentre n j).1.1 = e • 1 := by
  refine ⟨exp ((2 * Real.pi * j.val / n : ℝ) * I), ?_, rfl⟩
  rw [Complex.star_def, ← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_add, mul_neg,
    add_neg_cancel, exp_zero]

/-- The representation `χ ⊗ ρ` exists. -/
theorem exists_twistRep (χ : Fin g × Fin 2 → ZMod n) (ρ : IrreducibleRep g n d) :
    ∃ ρ' : IrreducibleRep g n d,
      tuple ρ' = fun x => (specialUnitaryCentre n (χ x)).1 * tuple ρ x := by
  refine exists_tuple_eq ⟨ρ.2.1, fun W hW => (isIrreducible_tuple ρ).2 W fun x v hv => ?_⟩ ?_
  · obtain ⟨e, he, hχ⟩ := exists_centre_eq_smul (χ x)
    have h := W.smul_mem (star e) (hW x v hv)
    rwa [Submonoid.coe_mul, hχ, smul_mul, one_mul, smul_mulVec, smul_smul, mul_comm, he,
      one_smul] at h
  · rw [lift_centre_mul, lift_surfaceWord_comm fun a b => Subtype.ext
      (Subgroup.mem_center_iff.1 b.2 a.1), OneMemClass.coe_one, one_mul, lift_tuple]

/-- The representation `χ ⊗ ρ`. -/
def twistRep (χ : Fin g × Fin 2 → ZMod n) (ρ : IrreducibleRep g n d) : IrreducibleRep g n d :=
  (exists_twistRep χ ρ).choose

variable (χ : Fin g × Fin 2 → ZMod n)

theorem tuple_twistRep (ρ : IrreducibleRep g n d) :
    tuple (twistRep χ ρ) = fun x => (specialUnitaryCentre n (χ x)).1 * tuple ρ x :=
  (exists_twistRep χ ρ).choose_spec

/-- The values at the generators of `χ ⊗ ρ` are multiples of those of `ρ`. -/
theorem exists_holonomy_twistRep (x : Fin g × Fin 2) : ∃ e : ℂ, e * star e = 1 ∧
    ∀ ρ : IrreducibleRep g n d, (twistRep χ ρ).holonomy (FreeGroup.of x) =
      e • ρ.holonomy (FreeGroup.of x) := by
  obtain ⟨e, he, hχ⟩ := exists_centre_eq_smul (χ x)
  refine ⟨e, he, fun ρ => ?_⟩
  rw [← values_tuple, ← values_tuple, values, values, tuple_twistRep, Submonoid.coe_mul, hχ,
    smul_mul, one_mul]

/-- A smooth curve of representations twisted by a character is smooth. -/
theorem isSmoothRepCurve_twistRep {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ) :
    IsSmoothRepCurve fun t => twistRep χ (γ t) := fun x i j => by
  obtain ⟨e, -, h⟩ := exists_holonomy_twistRep (d := d) χ x
  simp only [h]
  exact contDiff_const.mul (hγ x i j)

/-- The velocity of a curve twisted by a character. -/
theorem velocity_twistRep (γ : ℝ → IrreducibleRep g n d) (x : Fin g × Fin 2) :
    velocity (fun t => twistRep χ (γ t)) (FreeGroup.of x) = velocity γ (FreeGroup.of x) := by
  obtain ⟨e, he, h⟩ := exists_holonomy_twistRep (d := d) χ x
  have h1 : (Matrix.of fun i j => deriv (fun t => (e • (γ t).holonomy (FreeGroup.of x)) i j) 0) =
      e • Matrix.of fun i j => deriv (fun t => (γ t).holonomy (FreeGroup.of x) i j) 0 :=
    Matrix.ext fun i j => deriv_const_mul_field e
  simp only [velocity, h]
  rw [h1, star_smul, smul_mul, Matrix.mul_smul, smul_smul, he, one_smul]

/-- A twisted form for `ρ` is one for `χ ⊗ ρ`. -/
theorem isAdjointDifferential_twistRep {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) : IsAdjointDifferential h (twistRep χ ρ) f := by
  refine ⟨hf.1, hf.2.1, fun x z => ?_⟩
  obtain ⟨e, he, h⟩ := exists_holonomy_twistRep (d := d) χ x
  rw [hf.2.2 x z, h, star_smul, smul_mul, smul_mul, Matrix.mul_smul, smul_smul, he, one_smul]

/-- The map of the irreducible locus that multiplies representations by the character `χ`. -/
def twistModuli (m : irreducibleModuli g n d) : irreducibleModuli g n d :=
  (twistRep χ (Function.surjInv isOpenQuotientMap_toModuli.surjective m)).toModuli

/-- The class of `χ ⊗ ρ`. -/
theorem toModuli_twistRep (ρ : IrreducibleRep g n d) :
    (twistRep χ ρ).toModuli = twistModuli χ ρ.toModuli := by
  obtain ⟨k, hk⟩ := toModuli_eq_iff_tuple.1
    (Function.surjInv_eq isOpenQuotientMap_toModuli.surjective ρ.toModuli).symm
  refine toModuli_eq_iff_tuple.2 ⟨k, ?_⟩
  rw [tuple_twistRep, tuple_twistRep, ← hk]
  funext x
  have hz := Subgroup.mem_center_iff.1 (specialUnitaryCentre n (χ x)).2 k
  simp only [conjTuple, ← mul_assoc, hz]

/-- Twists by two characters are the twist by the sum. -/
theorem twistModuli_add [NeZero n] (χ' : Fin g × Fin 2 → ZMod n) (m : irreducibleModuli g n d) :
    twistModuli χ (twistModuli χ' m) = twistModuli (χ + χ') m := by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  rw [← toModuli_twistRep, ← toModuli_twistRep, ← toModuli_twistRep]
  refine congrArg _ (injective_tuple (funext fun x => ?_))
  simp only [tuple_twistRep, Pi.add_apply, specialUnitaryCentre_add, Subgroup.coe_mul, mul_assoc]

/-- The image of a class is its twist by `χ`. -/
theorem isTwist_twistModuli (m : irreducibleModuli g n d) :
    QuantumModuli.IsTwist χ m.1 (twistModuli χ m).1 := by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  rw [← toModuli_twistRep]
  exact ⟨ρ.1, (twistRep χ ρ).1, rfl, rfl, fun x => congrFun (tuple_twistRep χ ρ) x⟩

section Family

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of representations twisted by a character is smooth. -/
theorem IsSmoothFamilyAt.twistRep {F : M → IrreducibleRep g n d} {p : M}
    (hF : IsSmoothFamilyAt I F p) : IsSmoothFamilyAt I (fun q => Faithful.twistRep χ (F q)) p :=
  fun x i j => by
  obtain ⟨e, -, h⟩ := exists_holonomy_twistRep (d := d) χ x
  simp only [h]
  exact (ContinuousLinearMap.mul ℝ ℂ e).contMDiff.contMDiffAt.comp p (hF x i j)

end Family

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

section Smooth

variable [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **The twists act smoothly** on the irreducible locus. -/
theorem IsModuliAtlas.contMDiff_twistModuli (hA : IsModuliAtlas g n d) (hg : 0 < g) :
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞
      (twistModuli χ : irreducibleModuli g n d → irreducibleModuli g n d) := fun m => by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨U, σ, hU, hρ, -, hσ⟩ := hA.exists_section hg ρ
  refine (hA.contMDiffAt_toModuli hg ((hσ _ hρ).2.twistRep χ)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hρ] with m hm
  rw [toModuli_twistRep, (hσ m hm).1]

end Smooth

/-- The tangent vector of a curve of representations twisted by a character. -/
theorem mfderiv_twistModuli {γ : ℝ → IrreducibleRep g n d} {ρ : IrreducibleRep g n d} (h0 : γ 0 = ρ)
    (hχ : MDifferentiableAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) ρ.toModuli)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0) :
    (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) ρ.toModuli
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ)) :
        EuclideanSpace ℝ (Fin (moduliDim g n))) =
      mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (twistRep χ (γ t)).toModuli) 0 (1 : ℝ) := by
  subst h0
  refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => L 1)
    (mfderiv_comp (0 : ℝ) hχ hγ)).symm.trans ?_
  exact congrArg (fun F : ℝ → irreducibleModuli g n d =>
    (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) F 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n))))
    (funext fun t => (toModuli_twistRep χ (γ t)).symm)

omit [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)] in
/-- The periods of a twisted form depend on the representation only through the form. -/
theorem harmonicPeriod_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {ρ ρ' : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) (hf' : IsAdjointDifferential h ρ' f)
    (y : SurfaceGroupExtension g) : harmonicPeriod h hh hf y = harmonicPeriod h hh hf' y :=
  rfl

/-- **The twists preserve harmonic pairs.** -/
theorem isHarmonicPair_twist {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {m : irreducibleModuli g n d}
    (hχ : MDifferentiableAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m)
    (hcurve : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0)
    {v w : EuclideanSpace ℝ (Fin (moduliDim g n))} (H : IsHarmonicPair h hh m v w) :
    IsHarmonicPair h hh (twistModuli χ m)
      (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m v)
      (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m w) := by
  obtain ⟨γ, γ', f, hγ, hγ', h0, rfl, hf, hp, hp', rfl, rfl⟩ := H
  exact ⟨fun t => twistRep χ (γ t), fun t => twistRep χ (γ' t), f,
    isSmoothRepCurve_twistRep χ hγ, isSmoothRepCurve_twistRep χ hγ',
    congrArg (twistRep χ) h0, toModuli_twistRep χ _, isAdjointDifferential_twistRep χ hf,
    fun x => ((velocity_twistRep χ γ x).trans (hp x)).trans (harmonicPeriod_eq hh _ _ _),
    fun x => ((velocity_twistRep χ γ' x).trans (hp' x)).trans (harmonicPeriod_eq hh _ _ _),
    mfderiv_twistModuli χ rfl hχ (hcurve γ hγ), mfderiv_twistModuli χ h0.symm hχ (hcurve γ' hγ')⟩

/-- **The twists are holomorphic**: their differentials commute with the complex structures. -/
theorem isRotationBy_twist {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {m : irreducibleModuli g n d}
    (hχ : MDifferentiableAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m)
    (hcurve : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0)
    {J J' : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : IsRotationBy (IsHarmonicPair h hh m) J)
    (hJ' : IsRotationBy (IsHarmonicPair h hh (twistModuli χ m)) J')
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m (J v) =
      J' (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m v) := by
  obtain ⟨w, hw⟩ := hJ.2.1 v
  rw [hJ.2.2 v w hw]
  exact (hJ'.2.2 _ _ (isHarmonicPair_twist χ hh hχ hcurve hw)).symm

section Lift

omit [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- The twist of an irreducible class by a character is unique. -/
theorem eq_twistModuli {m : irreducibleModuli g n d} {m' : SpecialUnitaryModuli g n d}
    (h : QuantumModuli.IsTwist χ m.1 m') : m' = (twistModuli χ m).1 := by
  obtain ⟨ρ, ρ', hρ, rfl, hχ⟩ := h
  let σ : IrreducibleRep g n d := ⟨ρ, isIrreducible_of_mk_mem (hρ ▸ m.2)⟩
  have hσ : σ.toModuli = m := Subtype.ext hρ
  rw [← hσ, ← toModuli_twistRep]
  refine congrArg Quotient.mk'' (Subtype.ext (funext fun o => ?_))
  cases o with
  | none => exact ρ'.2.2.trans (twistRep χ σ).1.2.2.symm
  | some x => exact (hχ x).trans (congrFun (tuple_twistRep χ σ) x).symm

variable {χ} {Q : QuantumModuli g n d} (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ))

/-- The lift of a twist covers the action on the irreducible locus. -/
theorem projIrr_twist (p : IrrTotal Q) :
    Q.projIrr (Ψ.restrict p) = twistModuli χ (Q.projIrr p) := by
  have h := Ψ.rel_proj p.1
  rw [← Ψ.restrict_apply] at h
  exact Subtype.ext (eq_twistModuli χ (m := Q.projIrr p) h)

/-- The differential of the lift of a twist covers that of the twist. -/
theorem dproj_twist (p : IrrTotal Q) (u : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    letI := Q.charted
    Q.dproj (Ψ.restrict p)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict p u) =
      mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) (Q.projIrr p)
        (Q.dproj p u) := by
  let := Q.charted
  let := Q.isManifold
  have hχ : MDifferentiable (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n))
      (twistModuli χ : irreducibleModuli g n d → irreducibleModuli g n d) :=
    (IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff
      (two_pos.trans_le Q.two_le_genus)).mdifferentiable (by simp)
  have hp : MDifferentiable (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr :=
    Q.contMDiff_proj.mdifferentiable (by simp)
  have h1 := mfderiv_comp p (hp _) (Ψ.contMDiff_restrict.mdifferentiable (by simp) p)
  have h2 := mfderiv_comp p (hχ _) (hp p)
  rw [show Q.projIrr ∘ Ψ.restrict = twistModuli χ ∘ Q.projIrr from
    funext (projIrr_twist Ψ)] at h1
  exact congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) => A u) (h1.symm.trans h2)

/-- **The lifts of the twists preserve the complex structures.** -/
theorem complexStructure_twist {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {p : IrrTotal Q} {v w : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (hw : Q.dproj p w = Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v)) :
    Q.dproj (Ψ.restrict p)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict p w) =
      Q.complexStructure h hh (Q.projIrr (Ψ.restrict p)) (Q.dproj (Ψ.restrict p)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict p v)) := by
  let := Q.charted
  let := Q.isManifold
  rw [dproj_twist, dproj_twist, hw, projIrr_twist]
  exact isRotationBy_twist χ hh ((IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus)).mdifferentiable (by simp) _) (fun γ hγ =>
    (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (two_pos.trans_le Q.two_le_genus)
      (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))
    (Q.complexStructureData h hh _).2 (Q.complexStructureData h hh _).2 _

/-- Composition with the lift of a twist keeps sections holomorphic. -/
theorem isHolomorphicAt_comp_twist {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {k : ℕ+} {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    {p : IrrTotal Q} (hp : Q.IsHolomorphicAt h hh k s (Ψ.restrict p)) :
    Q.IsHolomorphicAt h hh k (s ∘ Ψ.restrict) p := fun v w hvw =>
  (cov_comp_restrict Ψ hs p w).trans ((hp _ _ (complexStructure_twist Ψ hh hvw)).trans
    (congrArg (Complex.I * ·) (cov_comp_restrict Ψ hs p v)).symm)

/-- **The lifts of the twists act on the holomorphic sections.** -/
theorem comp_twist_mem_verlindeFibre {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {k : ℕ+} {s : IrrTotal Q → ℂ} (hs : s ∈ Q.verlindeFibre k h hh) :
    s ∘ Ψ.restrict ∈ Q.verlindeFibre k h hh := by
  obtain ⟨hsm, hol, S, hS, hSs⟩ := hs
  exact ⟨comp_restrict_mem_smoothSections Ψ hsm, fun p => isHolomorphicAt_comp_twist Ψ hsm (hol _),
    S ∘ Ψ.toHomeomorph, hS.comp Ψ.toHomeomorph.continuous, fun p => by
      rw [Function.comp_apply, Function.comp_apply, ← Ψ.restrict_apply, hSs]⟩

end Lift

end FurtherTheory.Faithful
