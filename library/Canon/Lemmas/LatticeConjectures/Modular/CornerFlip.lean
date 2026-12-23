/-
The coupling of a corner seen from the other end of its pieces of curve.
-/
import Canon.Lemmas.LatticeConjectures.Modular.CornerPairing
import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.LatticeConjectures.Modular.CapValue
import Canon.Lemmas.LatticeConjectures.Modular.ShuffleCaps

/-!
# The coupling of a corner at the opposite points

A curve that changes the sheet at two corners curls: the loop value of its label times the
conjugate topological spin.  As the rows of the coupling are unit vectors, this forces the
coupling at the opposite points, on the flipped junctions, to be the conjugate spin times the
conjugate coupling.  With the fold, which twists where the curve leaves the bottom sheet, it is
the conjugate exactly.

## Main definitions

* `LatticeConjectures.Modular.foldPhase`, `LatticeConjectures.Modular.junctionCoupling`.

## Main results

* `LatticeConjectures.Modular.junctionCoupling_flip`: the rotation identity.
* `LatticeConjectures.Modular.sum_junctionCoupling_mul_star`: orthonormal rows.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v

namespace LatticeConjectures.Modular

section Caps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {k' k l : C × C}

/-- A created word under the first of two caps leaves its value. -/
theorem map_leftUnitor_inv_pairCap (n : 𝟙_ (C × C) ⟶ k) (κ : (tensor C).obj k ⟶ 𝟙_ C)
    (ω : (tensor C).obj l ⟶ 𝟙_ C) :
    (tensor C).map ((λ_ l).inv ≫ n ▷ l) ≫ pairCap κ ω =
      (λ_ _).inv ≫ (ε (tensor C) ≫ (tensor C).map n ≫ κ) ▷ _ ≫ (λ_ _).hom ≫ ω := by
  rw [Functor.map_comp, Category.assoc, pairCap, ← δ_natural_left_assoc,
    Functor.Monoidal.map_leftUnitor_inv, tensorHom_def, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

end Caps

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A creation at the left of a gap is the sum of the junctions with their flips. -/
theorem cupInsert_eq_sum (p : M × Bool) (g : M) :
    cupInsert p (simpleObj T g) = ∑ m, ∑ φ : Step T p g m, (√(T.qdim m / T.qdim g) : ℂ) •
      (stepVec φ ≫ pointObj T p ◁ stepVec (stepFlip φ)) := by
  have key : ∀ (m : M) (ψ : Step T (opposite p) m g),
      cupInsert p (simpleObj T g) ≫ pointObj T p ◁ adjointHom (stepVec ψ) =
        ∑ φ : Step T p g m, (if ψ = stepFlip φ then (√(T.qdim m / T.qdim g) : ℂ) else 0) •
          stepVec φ := by
    intro m ψ
    conv_lhs => rw [← Category.comp_id (cupInsert p (simpleObj T g) ≫ _),
      ← sum_adjointHom_stepVec_comp p m]
    simp only [Preadditive.comp_sum, Category.assoc]
    rw [Finset.sum_eq_single g]
    · refine Finset.sum_congr rfl fun φ _ => ?_
      rw [reassoc_of% cupInsert_comp_chord φ ψ, Linear.smul_comp, Category.id_comp]
    · intro g' _ hg
      refine Finset.sum_eq_zero fun φ _ => ?_
      have h0 : cupInsert p (simpleObj T g) ≫ pointObj T p ◁ adjointHom (stepVec ψ) ≫
          adjointHom (stepVec φ) = 0 := hom_simpleObj_eq_zero (Ne.symm hg) _
      rw [reassoc_of% h0, Limits.zero_comp]
    · simp
  conv_lhs => rw [← Category.comp_id (cupInsert p (simpleObj T g)), ← whiskerLeft_id,
    ← sum_adjointHom_stepVec_comp (opposite p) g]
  simp only [whiskerLeft_sum, whiskerLeft_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [reassoc_of% key m, Preadditive.sum_comp, Linear.smul_comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_eq_single (stepFlip φ) (fun ψ _ h => by simp [h]) (by simp), if_pos rfl]

/-- The junctions of a point with the gap `h` on its right, weighted by the dimensions of the gaps
on their left. -/
theorem sum_card_step_mul_qdim (p : M × Bool) (h : M) :
    ∑ g, (Fintype.card (Step T p g h) : ℂ) * T.qdim g = (T.qdim p.1 : ℂ) * T.qdim h := by
  have h' := congrArg qtrace (sum_adjointHom_stepVec_comp (T := T) p h)
  simp only [qtrace_sum, qtrace_id, objDim_tensor, qtrace_comp_comm (adjointHom (stepVec _)),
    stepVec_comp_adjointHom, if_true, qtrace_smul_id_simpleObj, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h'
  rw [h']
  have hd : ∀ x : M, objDim (simpleObj T x) = (T.qdim x : ℂ) := fun x => by
    rw [← qtrace_id, ← one_mul ((T.qdim x : ℂ)), ← qtrace_smul_id_simpleObj, one_smul]
  obtain ⟨s, _ | _⟩ := p <;> simp [hd, qdim_dual]

variable (B : T.Braiding)

/-- A junction of a corner whose gaps on the right are not dual has no coupling. -/
theorem cornerCoupling_of_ne_right {p q : M × Bool} (e : q = opposite p) {g' k' g k : M}
    (h : k' ≠ T.dual k) (φb : Step T p g' k') (φt : Step T q g k) :
    cornerCoupling B e φb φt = 0 := by
  simp [cornerCoupling, cornerCap, pairCap, gapCap, dif_neg h]

/-- A curve through two corners curls against the spin of its label. -/
theorem corner_loop_value (p : M × Bool) :
    letI := B.braidedCategory
    ε (tensor T.Obj) ≫ (tensor T.Obj).map (Y := (pointObj T p, pointObj T (opposite p)) ⊗
        (pointObj T (opposite p), pointObj T (opposite (opposite p))))
        ((cup p, cup (opposite p)) : 𝟙_ (T.Obj × T.Obj) ⟶ _) ≫
      pairCap (k' := (pointObj T p, pointObj T (opposite p)))
        (k := (pointObj T (opposite p), pointObj T (opposite (opposite p))))
        (pointCap (T := T) rfl) (pointCap rfl) =
      (star (T.topologicalSpin B p.1) * T.qdim p.1) • 𝟙 (𝟙_ T.Obj) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  set o := opposite p
  calc _ = cup p ≫ pointObj T p ◁ curl (cup o) (β_ (pointObj T o) (pointObj T o)).inv ≫
        adjointHom (cup p) := by
        simp only [pairCap, pointCap, curl, tensor_ε, tensor_map, tensor_δ, tensor_obj, tensorδ,
          eqToHom_refl, whiskerLeft_id, Category.comp_id, o]
        rw [tensorHom_def (cup p) (cup (opposite p)), tensorHom_def']
        monoidal
    _ = _ := by
        have hx : (bif (opposite o).2 then (opposite o).1 else T.dual (opposite o).1) =
            T.dual (bif o.2 then o.1 else T.dual o.1) := by
          obtain ⟨s, _ | _⟩ := p <;> simp [o, T.dual_dual]
        rw [curl_braiding_inv B hx (cup o) (cup_comp_adjointHom o),
          MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
          Linear.comp_smul, cup_comp_adjointHom, smul_smul]
        obtain ⟨s, _ | _⟩ := p <;> simp [o, B.topologicalSpin_dual, qdim_dual]

/-- The couplings at two opposite pairs of points add up to the curl of the label. -/
theorem sum_cornerCoupling_mul_flip (p : M × Bool) (g : M) :
    ∑ m, ((T.qdim m / T.qdim g : ℝ) : ℂ) *
        ∑ φb : Step T p (T.dual g) (T.dual m), ∑ φt : Step T (opposite p) g m,
          cornerCoupling B rfl φb φt * cornerCoupling B rfl (stepFlip φb) (stepFlip φt) =
      star (T.topologicalSpin B p.1) * T.qdim p.1 := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  set o := opposite p
  let κ : (tensor T.Obj).obj (pointObj T p, pointObj T o) ⟶ 𝟙_ T.Obj := pointCap rfl
  let κ' : (tensor T.Obj).obj (pointObj T o, pointObj T (opposite o)) ⟶ 𝟙_ T.Obj := pointCap rfl
  let ω : (tensor T.Obj).obj (simpleObj T (T.dual g), simpleObj T g) ⟶ 𝟙_ T.Obj :=
    gapCap (T.dual g) g
  let DC := pairCap κ (pairCap κ' ω)
  have hterm : ∀ (m' m : M) (φb : Step T p (T.dual g) m') (φt : Step T o g m),
      ((stepVec φb ≫ pointObj T p ◁ stepVec (stepFlip φb)) ⊗ₘ
          (stepVec φt ≫ pointObj T o ◁ stepVec (stepFlip φt))) ≫ DC =
        (cornerCoupling B rfl φb φt * cornerCoupling B rfl (stepFlip φb) (stepFlip φt)) •
          labelEvaluation g := by
    intro m' m φb φt
    rw [← tensorHom_comp_tensorHom, Category.assoc]
    have h := map_whiskerLeft_pairCap (p := (pointObj T p, pointObj T o))
      ((stepVec (stepFlip φb), stepVec (stepFlip φt)) :
        (simpleObj T m', simpleObj T m) ⟶ (pointObj T o, pointObj T (opposite o)) ⊗
          (simpleObj T (T.dual g), simpleObj T g)) κ (pairCap κ' ω)
    refine (congrArg ((stepVec φb ⊗ₘ stepVec φt) ≫ ·) (h.trans (congrArg (pairCap κ)
      (cornerCap_eq B rfl (stepFlip φb) (stepFlip φt))))).trans ?_
    rw [mul_comm, ← smul_smul, ← gapCap_dual, ← cornerCap_eq B rfl φb φt]
    simp only [pairCap, cornerCap, tensorHom_smul, Linear.smul_comp, Linear.comp_smul]
    rfl
  have hloop : (cupInsert p (simpleObj T (T.dual g)) ⊗ₘ cupInsert o (simpleObj T g)) ≫ DC =
      (star (T.topologicalSpin B p.1) * T.qdim p.1) • labelEvaluation g := by
    have h1 := pairCap_assoc κ κ' ω
    have h2 := map_leftUnitor_inv_pairCap (l := (simpleObj T (T.dual g), simpleObj T g))
      (k := (pointObj T p, pointObj T o) ⊗ (pointObj T o, pointObj T (opposite o)))
      (cup p, cup o) (pairCap κ κ') ω
    have e : (cupInsert p (simpleObj T (T.dual g)) ⊗ₘ cupInsert o (simpleObj T g)) ≫ DC =
        (tensor T.Obj).map ((λ_ ((simpleObj T (T.dual g), simpleObj T g) : T.Obj × T.Obj)).inv ≫
          ((cup p, cup o) : 𝟙_ (T.Obj × T.Obj) ⟶ (pointObj T p, pointObj T o) ⊗
            (pointObj T o, pointObj T (opposite o))) ▷ _) ≫
          (tensor T.Obj).map (α_ _ _ _).hom ≫ DC := by
      rw [← Functor.map_comp_assoc, Category.assoc]
      rfl
    rw [e, h1, h2]
    erw [corner_loop_value B p]
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Iso.inv_hom_id_assoc]
    exact congrArg _ (gapCap_dual g)
  rw [cupInsert_eq_sum, cupInsert_eq_sum] at hloop
  simp only [sum_tensor, tensor_sum, smul_tensorHom, tensorHom_smul, Preadditive.sum_comp,
    Linear.smul_comp, hterm, smul_smul, ← Finset.sum_smul] at hloop
  have hq := congrArg (fun f => qtrace (adjointHom (labelEvaluation g) ≫ f)) hloop
  simp only [Linear.comp_smul, adjointHom_labelEvaluation_comp, qtrace_smul, qtrace_unit,
    mul_one] at hq
  refine Eq.trans ?_ (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (T.qdim_pos g).ne' :
    (T.qdim g : ℂ) ≠ 0) hq)
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (T.dual m), Finset.sum_comm]
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun φt _ => Finset.sum_congr rfl fun φb _ => ?_
    have hs : (√(T.qdim m / T.qdim g) : ℂ) * (√(T.qdim (T.dual m) / T.qdim (T.dual g)) : ℂ) =
        ((T.qdim m / T.qdim g : ℝ) : ℂ) := by
      rw [qdim_dual, qdim_dual, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_pos (T.qdim_pos m) (T.qdim_pos g)).le]
    rw [← hs]
  · intro m' _ hm
    refine Finset.sum_eq_zero fun φt _ => Finset.sum_eq_zero fun φb _ => ?_
    rw [cornerCoupling_of_ne B rfl hm (stepFlip φb) (stepFlip φt), mul_zero, mul_zero]
  · simp

/-- **The rotation identity**: at the opposite points, on the flipped junctions, the coupling is
the conjugate coupling times the conjugate spin of the label. -/
theorem cornerCoupling_flip (p : M × Bool) {g m : M} (φb : Step T p (T.dual g) (T.dual m))
    (φt : Step T (opposite p) g m) :
    cornerCoupling B rfl (stepFlip φb) (stepFlip φt) =
      star (T.topologicalSpin B p.1) * star (cornerCoupling B rfl φb φt) := by
  set z := star (T.topologicalSpin B p.1)
  have hz : z * star z = 1 := by rw [star_star]; exact B.star_topologicalSpin_mul _
  set a : ∀ m, Step T p (T.dual g) (T.dual m) → Step T (opposite p) g m → ℂ := fun m φb φt =>
    cornerCoupling B rfl (stepFlip φb) (stepFlip φt)
  set b : ∀ m, Step T p (T.dual g) (T.dual m) → Step T (opposite p) g m → ℂ := fun m φb φt =>
    cornerCoupling B rfl φb φt
  set w : M → ℂ := fun m => ((T.qdim m / T.qdim g : ℝ) : ℂ)
  have hb : ∀ m, ∑ φb, ∑ φt, b m φb φt * star (b m φb φt) =
      (Fintype.card (Step T p (T.dual g) (T.dual m)) : ℂ) := fun m => by
    simp only [b, sum_cornerCoupling_mul_star, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have ha : ∀ m, ∑ φb, ∑ φt, a m φb φt * star (a m φb φt) =
      (Fintype.card (Step T p (T.dual g) (T.dual m)) : ℂ) := fun m => by
    refine ((stepFlip (T := T) (p := p) (g := T.dual g) (h := T.dual m)).sum_comp fun ψ =>
      ∑ φt, cornerCoupling B rfl ψ (stepFlip φt) *
        star (cornerCoupling B rfl ψ (stepFlip φt))).trans ?_
    rw [Fintype.card_congr (stepFlip (T := T) (p := p) (g := T.dual g) (h := T.dual m))]
    refine (Finset.sum_congr rfl fun ψ _ => (Equiv.sum_comp stepFlip fun χ =>
      cornerCoupling B rfl ψ χ * star (cornerCoupling B rfl ψ χ)).trans
        (sum_cornerCoupling_mul_star B rfl m g ψ ψ)).trans ?_
    simp
  have hw : ∑ m, w m * (Fintype.card (Step T p (T.dual g) (T.dual m)) : ℂ) = T.qdim p.1 := by
    have h := sum_card_step_mul_qdim (T := T) (opposite p) (T.dual g)
    rw [qdim_dual] at h
    have hg : (T.qdim g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos g).ne'
    refine mul_right_cancel₀ hg (Eq.trans ?_ h)
    rw [Finset.sum_mul]
    conv_rhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm T.dual T.dual_dual)]
    refine Finset.sum_congr rfl fun m _ => ?_
    change _ = (Fintype.card (Step T (opposite p) (T.dual m) (T.dual g)) : ℂ) * T.qdim (T.dual m)
    rw [qdim_dual,
      ← Fintype.card_congr (stepFlip (T := T) (p := p) (g := T.dual g) (h := T.dual m))]
    simp only [w]
    push_cast
    field_simp
  have hcross : ∑ m, w m * ∑ φb, ∑ φt, b m φb φt * a m φb φt = z * T.qdim p.1 :=
    sum_cornerCoupling_mul_flip B p g
  clear_value z
  have hzero : ∑ m, ∑ φb, ∑ φt, T.qdim m / T.qdim g *
      Complex.normSq (a m φb φt - z * star (b m φb φt)) = 0 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero]
    have hexp : ∀ m φb φt, w m * (Complex.normSq (a m φb φt - z * star (b m φb φt)) : ℂ) =
        w m * (a m φb φt * star (a m φb φt)) + w m * (b m φb φt * star (b m φb φt)) -
          star z * (w m * (b m φb φt * a m φb φt)) -
            z * (w m * star (b m φb φt * a m φb φt)) := by
      intro m φb φt
      simp only [← Complex.mul_conj, map_sub, map_mul, ← Complex.star_def, star_star, star_mul']
      linear_combination (w m * b m φb φt * star (b m φb φt)) * hz
    have hc' : ∑ m, w m * star (∑ φb, ∑ φt, b m φb φt * a m φb φt) = star (z * T.qdim p.1) := by
      rw [← hcross, star_sum]
      simp [w, Complex.conj_ofReal]
    refine (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun φb _ =>
      Finset.sum_congr rfl fun φt _ => hexp m φb φt).trans ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb,
      ← star_sum, hw, hcross, hc']
    rw [star_mul', show star (T.qdim p.1 : ℂ) = T.qdim p.1 from Complex.conj_ofReal _]
    linear_combination -2 * (T.qdim p.1 : ℂ) * hz
  have hnn : ∀ m (φb : Step T p (T.dual g) (T.dual m)) (φt : Step T (opposite p) g m),
      0 ≤ T.qdim m / T.qdim g * Complex.normSq (a m φb φt - z * star (b m φb φt)) := fun m _ _ =>
    mul_nonneg (div_pos (T.qdim_pos m) (T.qdim_pos g)).le (Complex.normSq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ => Finset.sum_nonneg fun φb _ =>
    Finset.sum_nonneg fun φt _ => hnn m φb φt] at hzero
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun φb _ =>
    Finset.sum_nonneg fun φt _ => hnn m φb φt).1 (hzero m (Finset.mem_univ _)) φb
        (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun φt _ => hnn m φb φt).1 h₁ φt (Finset.mem_univ _)
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1
    ((mul_eq_zero.1 h₂).resolve_left (div_pos (T.qdim_pos m) (T.qdim_pos g)).ne'))

/-- The phase of the fold of a curve over a rim: the spin where it leaves the bottom sheet. -/
noncomputable def foldPhase (p : M × Bool) : ℂ :=
  bif p.2 then T.topologicalSpin B p.1 else 1

/-- The coupling of a junction of the bottom sheet and one of the top sheet at a fold. -/
noncomputable def junctionCoupling (Jb Jt : Junction T) : ℂ :=
  if e : Jt.1 = opposite Jb.1 then foldPhase B Jb.1 * cornerCoupling B e Jb.2.2.2 Jt.2.2.2 else 0

/-- The coupling of junctions at opposite points. -/
theorem junctionCoupling_mk {p q : M × Bool} (e : q = opposite p) {g' k' g k : M}
    (φb : Step T p g' k') (φt : Step T q g k) :
    junctionCoupling B ⟨p, g', k', φb⟩ ⟨q, g, k, φt⟩ =
      foldPhase B p * cornerCoupling B e φb φt :=
  dif_pos e

/-- **Seen from the other ends, a fold is conjugate.** -/
theorem junctionCoupling_flip : ∀ Jb Jt : Junction T,
    junctionCoupling B Jb.flip Jt.flip = star (junctionCoupling B Jb Jt)
  | ⟨p, g', k', φb⟩, ⟨q, g, k, φt⟩ => by
    by_cases e : q = opposite p
    · subst e
      simp only [Junction.flip]
      rw [junctionCoupling_mk B rfl, junctionCoupling_mk B rfl]
      by_cases hg : g' = T.dual g
      · by_cases hk : k' = T.dual k
        · subst hg hk
          rw [cornerCoupling_flip, star_mul']
          have h := B.star_topologicalSpin_mul p.1
          obtain ⟨s, _ | _⟩ := p
          · simp only [foldPhase, Bool.not_false, cond_true, cond_false, star_one, one_mul]
            linear_combination star (cornerCoupling B rfl φb φt) * h
          · simp [foldPhase]
        · rw [cornerCoupling_of_ne B rfl hk, cornerCoupling_of_ne_right B rfl hk]
          simp
      · rw [cornerCoupling_of_ne_right B rfl hg, cornerCoupling_of_ne B rfl hg]
        simp
    · have e' : opposite q ≠ opposite (opposite p) := fun h => e (by
        obtain ⟨s, x⟩ := p
        obtain ⟨s', y⟩ := q
        simpa [opposite] using h)
      simp only [Junction.flip, junctionCoupling, dif_neg e, star_zero]
      exact dif_neg e'

/-- The folds of a junction of the bottom sheet form orthonormal rows. -/
theorem sum_junctionCoupling_mul_star {p q : M × Bool} (e : q = opposite p) (g k : M)
    (φb φb' : Step T p (T.dual g) (T.dual k)) :
    ∑ φt : Step T q g k, junctionCoupling B ⟨p, T.dual g, T.dual k, φb⟩ ⟨q, g, k, φt⟩ *
        star (junctionCoupling B ⟨p, T.dual g, T.dual k, φb'⟩ ⟨q, g, k, φt⟩) =
      if φb = φb' then 1 else 0 := by
  have hf : foldPhase B p * star (foldPhase B p) = 1 := by
    obtain ⟨s, _ | _⟩ := p
    · simp [foldPhase]
    · rw [mul_comm]; exact B.star_topologicalSpin_mul s
  simp only [junctionCoupling_mk B e, star_mul', mul_mul_mul_comm, hf, one_mul,
    sum_cornerCoupling_mul_star]

end LatticeConjectures.Modular
