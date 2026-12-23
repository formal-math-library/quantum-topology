/-
The two-form of the relator at the ends of the path of a representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorSmooth
import Canon.Lemmas.FurtherTheory.Faithful.Locus.TangentMap

/-!
# The two-form of the relator at the ends of the path of a representation

At the first end of the path of homomorphisms of a representation the two-form of the relator is the
pairing of Atiyah and Bott, at the last end it vanishes.

## Main results

* `FurtherTheory.Faithful.wordForm_pathRep_zero`
* `FurtherTheory.Faithful.wordForm_pathRep_one`
-/

open Filter FlatConnection QuantumRep.SUn Matrix
open scoped ContDiff Topology Real Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

section General

variable {𝔸 P S : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {τ : 𝔸 →L[ℝ] ℝ}

/-- The two-form of a word along the first factor of the parameters. -/
theorem wordForm_left {ρ : P × ℝ → FreeGroup S →* 𝔸} {p : P} {t : ℝ}
    (hρ : ∀ x, DifferentiableAt ℝ (fun z => ρ z x) (p, t)) (L : List (S × Bool)) (v w : P) :
    wordForm τ ρ L (p, t) (v, 0) (w, 0) = wordForm τ (fun q => ρ (q, t)) L p v w := by
  simp only [wordForm, variation, fderiv_left (hρ _)]

/-- The two-form of the relator of a surface group vanishes on homomorphisms that are trivial at one
of the two generators of every handle. -/
theorem wordForm_surfaceWord_eq_zero {g : ℕ} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {ρ : P → FreeGroup (Fin g × Fin 2) →* 𝔸} (j : Fin 2)
    (h : ∀ q i, ρ q (FreeGroup.of (i, j)) = 1) (p v w : P) :
    wordForm τ ρ (surfaceWord g) p v w = 0 := by
  let φ : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2) :=
    FreeGroup.lift fun y => if y.2 = j then 1 else FreeGroup.of y
  have hφ : ∀ q x, ρ q x = ρ q (φ x) := fun q => DFunLike.congr_fun (freeGroup_hom_ext
    (ψ := (ρ q).comp φ) fun y => by
      obtain ⟨i, k⟩ := y
      by_cases hk : k = j
      · simp [φ, hk, h]
      · simp [φ, hk])
  have hv : ∀ v x, variation ρ p v x = variation ρ p v (φ x) := fun v x => by
    rw [variation, variation, ← map_inv, ← hφ]
    simp only [hφ _ x]
  have h1 : ∀ v, variation ρ p v 1 = 0 := by simp [variation]
  have hs : ∀ x, τ (variation ρ p v x * variation ρ p w x) -
      τ (variation ρ p w x * variation ρ p v x) = 0 := fun x => sub_eq_zero.2 (hτ _ _)
  have hc : ∀ L y, wordForm τ ρ (L ++ [y]) p v w = wordForm τ ρ L p v w +
      (τ (variation ρ p v (φ (FreeGroup.mk L)) *
          variation ρ p w (φ (FreeGroup.mk L) * φ (FreeGroup.mk [y]))) -
        τ (variation ρ p w (φ (FreeGroup.mk L)) *
          variation ρ p v (φ (FreeGroup.mk L) * φ (FreeGroup.mk [y])))) := fun L y => by
    rw [wordForm_concat, ← map_mul, ← hv, ← hv, ← hv, ← hv]
  let r : Fin g → List ((Fin g × Fin 2) × Bool) := fun i =>
    [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]
  have key : ∀ l : List (Fin g), φ (FreeGroup.mk (l.flatMap r)) = 1 ∧
      wordForm τ ρ (l.flatMap r) p v w = 0 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨map_one φ, rfl⟩
    | append_singleton l i ih =>
      rw [List.flatMap_append, List.flatMap_singleton]
      generalize l.flatMap r = L at ih ⊢
      have e : L ++ r i = L ++ [((i, 0), true)] ++ [((i, 1), true)] ++ [((i, 0), false)] ++
        [((i, 1), false)] := by simp [r]
      have e1 : ∀ k : Fin 2, φ (FreeGroup.mk [((i, k), true)]) =
        if k = j then 1 else FreeGroup.of (i, k) := fun k => by simp [φ]
      have e2 : ∀ k : Fin 2, φ (FreeGroup.mk [((i, k), false)]) =
        if k = j then 1 else (FreeGroup.of (i, k))⁻¹ := fun k => by
          by_cases hk : k = j <;> simp [φ, hk]
      rw [e]
      simp only [hc, ← FreeGroup.mul_mk, map_mul, ih.1, ih.2, e1, e2]
      fin_cases j <;> simp [h1, hs]
  exact (key _).2

end General

variable {g n : ℕ} {d : ZMod n}

section Blocks

variable {P S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The two-form of a word on a family of homomorphisms to block diagonal matrices is the sum of
those of the blocks. -/
theorem wordForm_blockDiagonal {ρ : P → FreeGroup S →* Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ}
    {A : P → Fin 2 → FreeGroup S →* Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ q x, ρ q x = blockDiagonal fun j => A q j x) {p : P}
    (hA : ∀ j x, DifferentiableAt ℝ (fun q => A q j x) p) (L : List (S × Bool)) (v w : P) :
    wordForm (reTrace (Fin n × Fin 2)) ρ L p v w =
      ∑ j, wordForm (reTrace (Fin n)) (fun q => A q j) L p v w := by
  let D : (Fin 2 → Matrix (Fin n) (Fin n) ℂ) →ₗ[ℝ] Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
    { toFun := blockDiagonal
      map_add' := blockDiagonal_add
      map_smul' := blockDiagonal_smul }
  have hv : ∀ v x, variation ρ p v x =
      blockDiagonal fun j => variation (fun q => A q j) p v x := fun v x => by
    have h1 : fderiv ℝ (fun q => ρ q x) p v =
        blockDiagonal fun j => fderiv ℝ (fun q => A q j x) p v := by
      rw [funext fun q => h q x]
      exact congrArg (fun M : P →L[ℝ] Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ => M v)
        (D.toContinuousLinearMap.hasFDerivAt.comp p
          (hasFDerivAt_pi.2 fun j => (hA j x).hasFDerivAt)).fderiv
    rw [variation, h1, h, ← blockDiagonal_mul]
    rfl
  have ht : ∀ M N : Fin 2 → Matrix (Fin n) (Fin n) ℂ,
      reTrace (Fin n × Fin 2) (blockDiagonal M * blockDiagonal N) =
        ∑ j, reTrace (Fin n) (M j * N j) := fun M N => by
    rw [← blockDiagonal_mul]
    exact (congrArg Complex.re (trace_blockDiagonal _)).trans (Complex.re_sum _ _)
  simp only [wordForm, hv, ht, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

end Blocks

/-- A matrix that acts on a coordinate line is block diagonal. -/
theorem blockEmbed_single (k : Fin 2) (x : Matrix (Fin n) (Fin n) ℂ) :
    blockEmbed (Matrix.single k k 1) x = blockDiagonal fun j => if k = j then x else 1 := by
  ext ⟨i, a⟩ ⟨i', b⟩
  by_cases hab : a = b
  · subst hab
    by_cases hk : k = a <;> simp [blockEmbed, blockDiagonal_apply, hk]
  · by_cases hk : k = a <;> simp [blockEmbed, blockDiagonal_apply, hab, hk]

/-- The matrix of a representation at a generator is invertible. -/
theorem isUnit_of_entries (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (y : Fin g × Fin 2) : IsUnit (Matrix.of (entries ρ y)) :=
  (Group.isUnit (ρ.1 (some y))).map (specialUnitaryGroup (Fin n) ℂ).subtype

/-- Where the lines of the generators are coordinate lines, the path of a representation consists of
block diagonal matrices. -/
theorem pathRep_eq_blockDiagonal {κ : Fin g × Fin 2 → Fin 2} {t : ℝ}
    (ht : ∀ y, lineProj (angle y t) = Matrix.single (κ y) (κ y) 1)
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (x : FreeGroup (Fin g × Fin 2)) :
    pathRep (entries ρ, t) x = blockDiagonal fun j =>
      liftUnits (fun y => if κ y = j then Matrix.of (entries ρ y) else 1) x := by
  have hu : ∀ y j, IsUnit (if κ y = j then Matrix.of (entries ρ y) else 1) := fun y j => by
    split_ifs
    · exact isUnit_of_entries ρ y
    · exact isUnit_one
  refine DFunLike.congr_fun (freeGroup_hom_ext (φ := pathRep (entries ρ, t))
    (ψ := (blockDiagonalRingHom (Fin n) (Fin 2) ℂ).toMonoidHom.comp (MonoidHom.pi fun j =>
      liftUnits fun y => if κ y = j then Matrix.of (entries ρ y) else 1)) fun y => ?_) x
  have hb := (Pi.isUnit_iff.2 (hu y)).map (blockDiagonalRingHom (Fin n) (Fin 2) ℂ)
  have e : blockEmbed (lineProj (angle y t)) (Matrix.of (entries ρ y)) =
      blockDiagonalRingHom (Fin n) (Fin 2) ℂ fun j =>
        if κ y = j then Matrix.of (entries ρ y) else 1 := by
    rw [ht]
    exact blockEmbed_single (κ y) _
  rw [pathRep, liftUnits_of (by rw [e]; exact hb)]
  refine e.trans (congrArg (blockDiagonalRingHom (Fin n) (Fin 2) ℂ) (funext fun j => ?_))
  exact (liftUnits_of (hu y j)).symm

/-- The matrix at a generator as a continuous linear map. -/
def ofCLM (y : Fin g × Fin 2) :
    (Fin g × Fin 2 → Fin n → Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℝ).toLinearMap ∘ₗ LinearMap.proj y)

/-- The two-form of the relator along the path of a representation, where the lines of the
generators are coordinate lines. -/
theorem wordForm_pathRep {κ : Fin g × Fin 2 → Fin 2} {t : ℝ}
    (ht : ∀ y, lineProj (angle y t) = Matrix.single (κ y) (κ y) 1)
    {F : ℝ × ℝ → IrreducibleRep g n d}
    (hF : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q => entries (F q).1) q) (v w : ℝ × ℝ) :
    wordForm (reTrace (Fin n × Fin 2)) (fun z : (ℝ × ℝ) × ℝ => pathRep (entries (F z.1).1, z.2))
      (surfaceWord g) (0, t) (v, 0) (w, 0) = ∑ j, wordForm (reTrace (Fin n))
        (fun q => liftUnits fun y => if κ y = j then Matrix.of (entries (F q).1 y) else 1)
        (surfaceWord g) 0 v w := by
  have hd : ∀ x, DifferentiableAt ℝ
      (fun z : (ℝ × ℝ) × ℝ => pathRep (entries (F z.1).1, z.2) x) (0, t) := fun x =>
    ((contDiffAt_pathRep (F 0).1 t x).comp (0, t) ((hF.self_of_nhds.comp (0, t)
      contDiffAt_fst).prodMk contDiffAt_snd)).differentiableAt (by simp)
  rw [wordForm_left hd]
  refine wordForm_blockDiagonal (fun q x => pathRep_eq_blockDiagonal ht _ x) (fun j x => ?_) _ _ _
  refine (contDiffAt_liftUnits (fun y => ?_) x).differentiableAt (by simp)
  split_ifs
  · exact ⟨(ofCLM y).contDiff.contDiffAt.comp 0 hF.self_of_nhds, isUnit_of_entries _ y⟩
  · exact ⟨contDiffAt_const, isUnit_one⟩

/-- The two-form of the relator vanishes at the last end of the path of a representation. -/
theorem wordForm_pathRep_one {F : ℝ × ℝ → IrreducibleRep g n d}
    (hF : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q => entries (F q).1) q) (v w : ℝ × ℝ) :
    wordForm (reTrace (Fin n × Fin 2)) (fun z : (ℝ × ℝ) × ℝ => pathRep (entries (F z.1).1, z.2))
      (surfaceWord g) (0, 1) (v, 0) (w, 0) = 0 := by
  have h1 : Real.smoothTransition (5 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have ht : ∀ y : Fin g × Fin 2, lineProj (angle y 1) = Matrix.single y.2 y.2 1 := by
    rintro ⟨i, k⟩
    ext a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [lineProj, angle, h1]
  rw [wordForm_pathRep ht hF]
  refine Finset.sum_eq_zero fun j _ => wordForm_surfaceWord_eq_zero
    (fun a b => congrArg Complex.re (trace_mul_comm a b)) (1 - j) (fun q i => ?_) _ _ _
  have hj : 1 - j ≠ j := by fin_cases j <;> decide
  simp [liftUnits, hj]

/-- A representation as a homomorphism that is determined by its matrices at the generators. -/
theorem liftUnits_entries (ρ : IrreducibleRep g n d) :
    liftUnits (fun y => Matrix.of (entries ρ.1 y)) = holonomyHom ρ :=
  (liftUnits_comp (specialUnitaryGroup (Fin n) ℂ).subtype fun y => ρ.1.1 (some y)).trans rfl

/-- A cocycle that is the variation of a smooth family of representations at the generators is its
variation. -/
theorem eq_variation {F : ℝ × ℝ → IrreducibleRep g n d}
    (hF : ContDiffAt ℝ ∞ (fun q => entries (F q).1) 0) {v : ℝ × ℝ} {c : (F 0).tangentCocycles}
    (hc : ∀ x, c.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 v x) *
      star ((F 0).holonomy (FreeGroup.of x))) (x : FreeGroup (Fin g × Fin 2)) :
    c.1 x = variation (fun q => holonomyHom (F q)) 0 v x := by
  have hd : ∀ x, DifferentiableAt ℝ (fun q => holonomyHom (F q) x) 0 := fun x => by
    simp only [← liftUnits_entries]
    exact (contDiffAt_liftUnits (fun y => ⟨(ofCLM y).contDiff.contDiffAt.comp 0 hF,
      isUnit_of_entries (F 0).1 y⟩) x).differentiableAt (by simp)
  have hi : ∀ x, holonomyHom (F 0) x⁻¹ = star ((F 0).holonomy x) := holonomy_inv (F 0)
  have h1 : c.1 1 = 0 := by
    have e : (F 0).holonomy 1 = 1 := map_one (holonomyHom (F 0))
    simpa [e] using c.2.2.1 1 1
  induction x using FreeGroup.induction_on with
  | C1 => rw [h1]; simp [variation]
  | of x =>
    have h : (fun q => holonomyHom (F q) (FreeGroup.of x)) = fun q => ofCLM x (entries (F q).1) :=
      funext fun q => congrArg Subtype.val
        (FreeGroup.lift_apply_of (f := fun y => (F q).1.1 (some y)))
    have h' := ((ofCLM x).hasFDerivAt.comp 0 (hF.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hc, variation, hi, h]
    exact congrArg (fun M : ℝ × ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
      M v * star ((F 0).holonomy (FreeGroup.of x))) h'.symm
  | inv_of x hx =>
    rw [variation_inv v (hd _) (hd _), ← hx]
    have h := c.2.2.1 (FreeGroup.of x)⁻¹ (FreeGroup.of x)
    rw [inv_mul_cancel, h1, ← holonomy_inv, inv_inv] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  | mul x y hx hy => rw [variation_mul v (hd x) (hd y), ← hx, ← hy, c.2.2.1, hi]; rfl

/-- The two-form of the relator at the first end of the path of a representation is a multiple of
the pairing of Atiyah and Bott. -/
theorem wordForm_pathRep_zero (F : ℝ × ℝ → IrreducibleRep g n d) (c c' : (F 0).tangentCocycles)
    (hF : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q => entries (F q).1) q)
    (hc : ∀ x, c.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (1, 0) x) *
      star ((F 0).holonomy (FreeGroup.of x)))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (0, 1) x) *
      star ((F 0).holonomy (FreeGroup.of x))) :
    wordForm (reTrace (Fin n × Fin 2)) (fun z : (ℝ × ℝ) × ℝ => pathRep (entries (F z.1).1, z.2))
      (surfaceWord g) (0, 0) ((1, 0), 0) ((0, 1), 0) = 16 * π ^ 2 * atiyahBottPairing c c' := by
  have h1 : Real.smoothTransition (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have ht : ∀ y : Fin g × Fin 2, lineProj (angle y 0) = Matrix.single 0 0 1 := by
    intro y
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lineProj, angle, h1]
  have h2 := wordForm_surfaceWord_eq_zero (g := g) (τ := reTrace (Fin n))
    (ρ := fun q => liftUnits fun y => if (0 : Fin 2) = 1 then Matrix.of (entries (F q).1 y) else 1)
    (fun a b => congrArg Complex.re (trace_mul_comm a b)) 0 fun q i => by simp [liftUnits]
  rw [wordForm_pathRep ht hF, Fin.sum_univ_two, h2, add_zero]
  simp only [if_true]
  rw [funext fun q => liftUnits_entries (F q), atiyahBottPairing, ← mul_assoc,
    mul_one_div_cancel (by positivity), one_mul, Complex.re_sum]
  simp only [eq_variation hF.self_of_nhds hc, eq_variation hF.self_of_nhds hc']
  exact Finset.sum_congr rfl fun l _ =>
    ((congrArg Complex.re (trace_sub _ _)).trans (Complex.sub_re _ _)).symm

end FurtherTheory.Faithful
