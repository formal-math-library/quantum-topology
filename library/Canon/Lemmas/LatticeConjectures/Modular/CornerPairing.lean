/-
The junctions of one curve in the two sheets at a corner.
-/
import Canon.Lemmas.LatticeConjectures.Modular.QTrace
import Canon.Lemmas.LatticeConjectures.Modular.Planar
import Canon.Lemmas.LatticeConjectures.Modular.RingKink
import Canon.Lemmas.LatticeConjectures.Modular.SheetedWord

/-!
# The pairing of junctions across a corner

On a corner a point of a curve in the bottom sheet is capped against its opposite in the top
sheet, and a gap of the bottom sheet against its dual in the top sheet.  A junction of each sheet
then leaves a multiple of the cap of the two gaps on their left: the corner coupling.

The coupling is unitary in each variable.  At the opposite points, on the flipped junctions, it is
the conjugate coupling times the conjugate topological spin of the label.

## Main definitions

* `LatticeConjectures.Modular.gapCap`, `LatticeConjectures.Modular.pointCap`,
  `LatticeConjectures.Modular.cornerCoupling`.

## Main results

* `LatticeConjectures.Modular.cornerCap_eq`: the defining equation of the coupling.
* `LatticeConjectures.Modular.sum_cornerCoupling_mul_star`: orthonormal rows.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A morphism from the unit into a pair of dual labels is its value at any pair of the loop value
of the label, times that pair. -/
theorem eq_smul_of_pair {x y : M} (hy : y = T.dual x)
    (c : 𝟙_ T.Obj ⟶ simpleObj T x ⊗ simpleObj T y)
    (hc : c ≫ adjointHom c = (T.qdim x : ℂ) • 𝟙 (𝟙_ T.Obj))
    (f : 𝟙_ T.Obj ⟶ simpleObj T x ⊗ simpleObj T y) :
    f = (qtrace (f ≫ adjointHom c) / T.qdim x) • c := by
  subst hy
  obtain ⟨z, rfl⟩ := exists_smul_labelCoevaluation x c
  obtain ⟨w, rfl⟩ := exists_smul_labelCoevaluation x f
  have hd : (T.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos x).ne'
  simp only [adjointHom_smul, Linear.smul_comp, Linear.comp_smul,
    labelCoevaluation_comp_adjointHom, smul_smul] at hc ⊢
  have hz := congrArg qtrace hc
  simp only [qtrace_smul, qtrace_unit, mul_one] at hz ⊢
  congr 1
  have hz' : z * star z = 1 := mul_right_cancel₀ hd (by linear_combination hz)
  field_simp
  linear_combination -w * hz'

/-- A leg closed by any pair of its loop value is the closed leg. -/
theorem closeLabel_of_pair {X Y : T.Obj} {a b : M} (hb : b = T.dual a)
    (c : 𝟙_ T.Obj ⟶ simpleObj T a ⊗ simpleObj T b)
    (hc : c ≫ adjointHom c = (T.qdim a : ℂ) • 𝟙 (𝟙_ T.Obj))
    (f : X ⊗ simpleObj T a ⟶ Y ⊗ simpleObj T a) :
    (ρ_ X).inv ≫ (X ◁ c) ≫ (α_ _ _ _).inv ≫ (f ▷ simpleObj T b) ≫
      (α_ _ _ _).hom ≫ (Y ◁ adjointHom c) ≫ (ρ_ Y).hom = closeLabel a f := by
  subst hb
  obtain ⟨z, rfl⟩ := exists_smul_labelCoevaluation a c
  have hz := congrArg qtrace hc
  simp only [adjointHom_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
    labelCoevaluation_comp_adjointHom, qtrace_smul, qtrace_unit, mul_one] at hz
  have hd : (T.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos a).ne'
  have hz' : z * star z = 1 := mul_right_cancel₀ hd (by linear_combination hz)
  simp only [closeLabel, adjointHom_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [mul_comm (star z), hz', one_smul]

/-- Two labels capped one inside the other by pairs of their loop values. -/
noncomputable def nestedPairCap {x x' z z' : M}
    (cx : 𝟙_ T.Obj ⟶ simpleObj T x ⊗ simpleObj T x')
    (cz : 𝟙_ T.Obj ⟶ simpleObj T z ⊗ simpleObj T z') :
    (simpleObj T x ⊗ simpleObj T z) ⊗ (simpleObj T z' ⊗ simpleObj T x') ⟶ 𝟙_ T.Obj :=
  (α_ _ _ _).hom ≫ simpleObj T x ◁ ((α_ _ _ _).inv ≫ adjointHom cz ▷ _ ≫ (λ_ _).hom) ≫
    adjointHom cx

/-- An endomorphism of two labels closed by nested pairs has the value of its quantum trace. -/
theorem adjointHom_nestedPairCap_comp {x x' z z' : M} (hz : z' = T.dual z)
    (cx : 𝟙_ T.Obj ⟶ simpleObj T x ⊗ simpleObj T x')
    (hcx : cx ≫ adjointHom cx = (T.qdim x : ℂ) • 𝟙 (𝟙_ T.Obj))
    (cz : 𝟙_ T.Obj ⟶ simpleObj T z ⊗ simpleObj T z')
    (hcz : cz ≫ adjointHom cz = (T.qdim z : ℂ) • 𝟙 (𝟙_ T.Obj))
    (f : simpleObj T x ⊗ simpleObj T z ⟶ simpleObj T x ⊗ simpleObj T z) :
    adjointHom (nestedPairCap cx cz) ≫ f ▷ _ ≫ nestedPairCap cx cz =
      qtrace f • 𝟙 (𝟙_ T.Obj) := by
  calc _ = cx ≫ ((ρ_ (simpleObj T x)).inv ≫ (simpleObj T x ◁ cz) ≫ (α_ _ _ _).inv ≫
        (f ▷ simpleObj T z') ≫ (α_ _ _ _).hom ≫ (simpleObj T x ◁ adjointHom cz) ≫
          (ρ_ (simpleObj T x)).hom) ▷ simpleObj T x' ≫ adjointHom cx := by
        simp only [nestedPairCap, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
          adjointHom_adjointHom, adjointHom_associator_hom, adjointHom_associator_inv,
          adjointHom_leftUnitor]
        monoidal
    _ = _ := by
        rw [closeLabel_of_pair hz cz hcz f, ← qtrace_closeLabel z f,
          eq_scalar_smul_id (closeLabel z f), qtrace_smul_id_simpleObj,
          MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
          Linear.comp_smul, hcx, smul_smul]

/-- A morphism out of the unit into two labels that are not dual vanishes. -/
theorem hom_pair_eq_zero {x y : M} (h : y ≠ T.dual x)
    (f : simpleObj T x ⊗ simpleObj T y ⟶ 𝟙_ T.Obj) : f = 0 := by
  rw [← vacuumProjection_comp f, vacuumProjection_pair_of_ne h, Limits.zero_comp]

/-- The adjoint of zero is zero. -/
theorem adjointHom_zero (X Y : T.Obj) : adjointHom (0 : X ⟶ Y) = 0 := by
  have h := adjointHom_smul (T := T) (0 : ℂ) (0 : X ⟶ Y)
  simpa using h

/-- The cap of a bottom gap with a top gap, zero unless they are dual. -/
noncomputable def gapCap (g' g : M) : simpleObj T g' ⊗ simpleObj T g ⟶ 𝟙_ T.Obj :=
  if h : g' = T.dual g then eqToHom (congrArg (simpleObj T) h) ▷ _ ≫ labelEvaluation g else 0

/-- The cap of dual gaps is the annihilation. -/
theorem gapCap_dual (g : M) : gapCap (T := T) (T.dual g) g = labelEvaluation g := by
  simp [gapCap]

/-- The cap of a point with an opposite point. -/
noncomputable def pointCap {p q : M × Bool} (e : q = opposite p) :
    pointObj T p ⊗ pointObj T q ⟶ 𝟙_ T.Obj :=
  adjointHom (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) e.symm))

variable (B : T.Braiding)

/-- The caps of a point and of the gap on its right, across the sheets. -/
noncomputable def cornerCap {p q : M × Bool} (e : q = opposite p) (k' k : M) :
    (pointObj T p ⊗ simpleObj T k') ⊗ (pointObj T q ⊗ simpleObj T k) ⟶ 𝟙_ T.Obj :=
  letI := B.braidedCategory
  pairCap (k' := (pointObj T p, pointObj T q)) (k := (simpleObj T k', simpleObj T k))
    (pointCap e) (gapCap k' k)

/-- The coupling of a junction in the bottom sheet and one in the top sheet at a corner. -/
noncomputable def cornerCoupling {p q : M × Bool} (e : q = opposite p) {g' k' g k : M}
    (φb : Step T p g' k') (φt : Step T q g k) : ℂ :=
  letI := B.braidedCategory
  qtrace (adjointHom (gapCap g' g) ≫ (stepVec φb ⊗ₘ stepVec φt) ≫ cornerCap B e k' k) / T.qdim g

/-- **The coupling of two junctions**: under the caps of a corner they leave it times the cap of
the gaps on their left. -/
theorem cornerCap_eq {p q : M × Bool} (e : q = opposite p) {g' k' g k : M}
    (φb : Step T p g' k') (φt : Step T q g k) :
    letI := B.braidedCategory
    (stepVec φb ⊗ₘ stepVec φt) ≫ cornerCap B e k' k =
      cornerCoupling B e φb φt • gapCap g' g := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  by_cases h : g' = T.dual g
  · subst h
    have hy : g = T.dual (T.dual g) := (T.dual_dual g).symm
    have hc : adjointHom (labelEvaluation g) ≫ adjointHom (adjointHom (labelEvaluation g)) =
        (T.qdim (T.dual g) : ℂ) • 𝟙 (𝟙_ T.Obj) := by
      rw [adjointHom_adjointHom, adjointHom_labelEvaluation_comp, qdim_dual]
    set f := (stepVec φb ⊗ₘ stepVec φt) ≫ cornerCap B e k' k with hf
    have h' := congrArg adjointHom (eq_smul_of_pair hy _ hc (adjointHom f))
    rw [adjointHom_adjointHom, adjointHom_smul, adjointHom_adjointHom] at h'
    rw [cornerCoupling, gapCap_dual, ← hf]
    refine h'.trans (congrArg (· • labelEvaluation g) ?_)
    rw [star_div₀, ← qtrace_adjointHom, adjointHom_comp, adjointHom_adjointHom, qdim_dual,
      Complex.star_def, Complex.conj_ofReal]
  · have hne : g ≠ T.dual g' := fun hg => h (by rw [hg, T.dual_dual])
    rw [hom_pair_eq_zero hne ((stepVec φb ⊗ₘ stepVec φt) ≫ cornerCap B e k' k),
      gapCap, dif_neg h, smul_zero]

/-- A coupling vanishes unless the gaps on the left are dual. -/
theorem cornerCoupling_of_ne {p q : M × Bool} (e : q = opposite p) {g' k' g k : M}
    (h : g' ≠ T.dual g) (φb : Step T p g' k') (φt : Step T q g k) :
    cornerCoupling B e φb φt = 0 := by
  rw [cornerCoupling, gapCap, dif_neg h, adjointHom_zero, Limits.zero_comp, qtrace_zero,
    zero_div]

/-- The creation of a point and its opposite has the loop value of the object of the point. -/
theorem cup_comp_adjointHom (p : M × Bool) :
    cup p ≫ adjointHom (cup p) =
      (T.qdim (bif p.2 then p.1 else T.dual p.1) : ℂ) • 𝟙 (𝟙_ T.Obj) := by
  obtain ⟨s, _ | _⟩ := p
  · simp only [cup, adjointHom_adjointHom, cond_false, qdim_dual]
    exact adjointHom_labelEvaluation_comp s
  · exact labelCoevaluation_comp_adjointHom s

/-- The caps of a corner are nested caps after the exchange of the top pair. -/
theorem cornerCap_eq_nested (p : M × Bool) (k : M) :
    letI := B.braidedCategory
    cornerCap B (q := opposite p) rfl (T.dual k) k =
      (pointObj T p ⊗ simpleObj T (T.dual k)) ◁
          (β_ (pointObj T (opposite p)) (simpleObj T k)).hom ≫
        nestedPairCap (cup p) (adjointHom (labelEvaluation k)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  set A := pointObj T p
  set Q := pointObj T (opposite p)
  set K := simpleObj T (T.dual k)
  set K₂ := simpleObj T k
  have h := BraidedCategory.braiding_naturality_right Q (labelEvaluation (T := T) k)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  have h' := congrArg (fun f => (α_ K Q K₂).inv ≫ (β_ Q K).inv ▷ K₂ ≫ (α_ Q K K₂).hom ≫ f ≫
    (λ_ Q).hom) h
  have hex : (α_ K Q K₂).inv ≫ (β_ Q K).inv ▷ K₂ ≫ (α_ Q K K₂).hom ≫
      Q ◁ labelEvaluation k ≫ (ρ_ Q).hom =
      K ◁ (β_ Q K₂).hom ≫ (α_ K K₂ Q).inv ≫ labelEvaluation k ▷ Q ≫ (λ_ Q).hom := by
    simpa [K, K₂, Q] using h'
  simp only [cornerCap, pairCap, pointCap, gapCap_dual, nestedPairCap, tensor_δ, tensor_obj,
    tensorδ, adjointHom_adjointHom, eqToHom_refl, whiskerLeft_id, Category.comp_id]
  calc _ = (α_ A K (Q ⊗ K₂)).hom ≫ A ◁ ((α_ K Q K₂).inv ≫ (β_ Q K).inv ▷ K₂ ≫
        (α_ Q K K₂).hom ≫ Q ◁ labelEvaluation k ≫ (ρ_ Q).hom) ≫ adjointHom (cup p) := by
        simp only [tensorHom_def', A, Q, K, K₂]
        monoidal
    _ = _ := by
        rw [hex]
        simp only [A, Q, K, K₂]
        monoidal

/-- The caps of a corner closed round an endomorphism of the bottom pair give its quantum
trace. -/
theorem adjointHom_cornerCap_comp {p q : M × Bool} (e : q = opposite p) (k : M)
    (f : pointObj T p ⊗ simpleObj T (T.dual k) ⟶ pointObj T p ⊗ simpleObj T (T.dual k)) :
    adjointHom (cornerCap B e (T.dual k) k) ≫ f ▷ _ ≫ cornerCap B e (T.dual k) k =
      qtrace f • 𝟙 (𝟙_ T.Obj) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst e
  have hcz : adjointHom (labelEvaluation k) ≫ adjointHom (adjointHom (labelEvaluation k)) =
      (T.qdim (T.dual k) : ℂ) • 𝟙 (𝟙_ T.Obj) := by
    rw [adjointHom_adjointHom, adjointHom_labelEvaluation_comp, qdim_dual]
  have h := adjointHom_nestedPairCap_comp (T.dual_dual k).symm (cup p)
    (cup_comp_adjointHom p) _ hcz f
  rw [cornerCap_eq_nested, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_braiding_hom B]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp]
  exact h

/-- A junction of the bottom sheet under the caps of a corner is the combination of the adjoint
junctions of the top sheet with the couplings. -/
theorem stepVec_whiskerRight_comp_cornerCap {p q : M × Bool} (e : q = opposite p) {g' k' k : M}
    (φb : Step T p g' k') :
    letI := B.braidedCategory
    stepVec φb ▷ _ ≫ cornerCap B e k' k =
      ∑ g, ∑ φt : Step T q g k, cornerCoupling B e φb φt •
        (simpleObj T g' ◁ adjointHom (stepVec φt) ≫ gapCap g' g) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  conv_lhs => rw [← Category.id_comp (stepVec φb ▷ _ ≫ _), ← whiskerLeft_id,
    ← sum_adjointHom_stepVec_comp q k]
  simp only [whiskerLeft_sum, Preadditive.sum_comp, whiskerLeft_comp, Category.assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun φt _ => ?_
  rw [← Linear.comp_smul, ← cornerCap_eq, tensorHom_def']
  simp only [Category.assoc]

/-- **The couplings with a junction of the bottom sheet are orthonormal.** -/
theorem sum_cornerCoupling_mul_star {p q : M × Bool} (e : q = opposite p) (g k : M)
    (φb φb' : Step T p (T.dual g) (T.dual k)) :
    ∑ φt : Step T q g k, cornerCoupling B e φb φt * star (cornerCoupling B e φb' φt) =
      if φb = φb' then 1 else 0 := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hG : adjointHom (stepVec φb' ▷ _ ≫ cornerCap B e (T.dual k) k) ≫
      stepVec φb ▷ _ ≫ cornerCap B e (T.dual k) k =
      qtrace (stepVec φb ≫ adjointHom (stepVec φb')) • 𝟙 (𝟙_ T.Obj) := by
    rw [qtrace_comp_comm, ← adjointHom_cornerCap_comp B e k, adjointHom_comp,
      adjointHom_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
  rw [stepVec_whiskerRight_comp_cornerCap, stepVec_whiskerRight_comp_cornerCap,
    stepVec_comp_adjointHom, qtrace_smul_id_simpleObj, qdim_dual] at hG
  have hterm : ∀ (g₁ g₂ : M) (φ₁ : Step T q g₁ k) (φ₂ : Step T q g₂ k),
      adjointHom (simpleObj T (T.dual g) ◁ adjointHom (stepVec φ₁) ≫ gapCap (T.dual g) g₁) ≫
        simpleObj T (T.dual g) ◁ adjointHom (stepVec φ₂) ≫ gapCap (T.dual g) g₂ =
      (if g₁ = g ∧ (⟨g₁, φ₁⟩ : Σ g₀, Step T q g₀ k) = ⟨g₂, φ₂⟩ then (T.qdim g : ℂ) else 0) •
        𝟙 (𝟙_ T.Obj) := by
    intro g₁ g₂ φ₁ φ₂
    rw [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_adjointHom, Category.assoc,
      ← whiskerLeft_comp_assoc]
    by_cases h₁ : g₁ = g
    · subst h₁
      by_cases h₂ : g₁ = g₂
      · subst h₂
        rw [stepVec_comp_adjointHom, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
          Linear.smul_comp, Category.id_comp, Linear.comp_smul, gapCap_dual,
          adjointHom_labelEvaluation_comp, smul_smul]
        by_cases hφ : φ₁ = φ₂
        · subst hφ
          simp
        · simp [hφ]
      · rw [hom_simpleObj_eq_zero h₂ (stepVec φ₁ ≫ adjointHom (stepVec φ₂)),
          MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero,
          if_neg (fun h => h₂ (congrArg Sigma.fst h.2)), zero_smul]
    · have hne : T.dual g ≠ T.dual g₁ := fun hd => h₁ (by rw [← T.dual_dual g₁, ← hd, T.dual_dual])
      rw [gapCap, dif_neg hne, adjointHom_zero, Limits.zero_comp, if_neg (fun h => h₁ h.1),
        zero_smul]
  simp only [adjointHom_sum, adjointHom_smul, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, hterm, smul_smul] at hG
  have hq := congrArg qtrace hG
  simp only [qtrace_sum, qtrace_smul, qtrace_unit, mul_one] at hq
  simp only [mul_ite, mul_zero] at hq
  refine mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (T.qdim_pos g).ne' : (T.qdim g : ℂ) ≠ 0)
    (Eq.trans ?_ hq)
  rw [Finset.sum_eq_single g (fun g₁ _ h₁ => ?_) (by simp), Finset.sum_mul]
  · refine Finset.sum_congr rfl fun φt _ => ?_
    rw [Finset.sum_eq_single g (fun g₂ _ h₂ => Finset.sum_eq_zero fun φ _ =>
        if_neg fun h => h₂ h.1) (by simp),
      Finset.sum_eq_single φt (fun φ _ hφ => if_neg fun h => hφ (by simpa using h.2)) (by simp),
      if_pos ⟨rfl, rfl⟩]
    ring
  · refine Finset.sum_eq_zero fun φt _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g₂ _ =>
      Finset.sum_eq_zero fun φ _ => if_neg fun h => h₁ ?_)
    exact ((congrArg Sigma.fst h.2).symm.trans h.1)

end LatticeConjectures.Modular
