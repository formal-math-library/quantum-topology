/-
The rings round an edge.
-/
import Canon.Lemmas.LatticeConjectures.Modular.OpenVertex
import Canon.Lemmas.LatticeConjectures.Modular.Planar
import Canon.Lemmas.LatticeConjectures.Modular.RingKill
import Canon.Lemmas.LatticeConjectures.Modular.VisitKink

/-!
# The rings round an edge with a bundle of strings

The bundle of an edge is a word of points in each sheet. A ring is given by a chain of junctions
in each sheet: the gaps at the two ends of the top chain are `g` and `h`, those of the bottom chain
are their duals, and the bottom chain has the weight `√(d_h / d_g)`, so that it is read from the
right gap. The ring is the open edge of the two chains, closed by the rims of `g` and `h`. For a
nondegenerate braiding the rings are orthogonal, each with the norm `D²`.

## Main definitions and results

* `LatticeConjectures.Modular.RingIndex`, `LatticeConjectures.Modular.ringFamily`.
* `LatticeConjectures.Modular.rimKink_eq_smul`: the rim of the left gap is the conjugate spin.
* `LatticeConjectures.Modular.sum_qdim_mul_ringFamily`: the orthogonality.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type w}

variable (T) in
/-- The bundle of an edge: a word of points in the bottom sheet and one in the top sheet. -/
noncomputable abbrev ringBundle (pb pt : α → M × Bool) (lb lt : List α) : T.Obj × T.Obj :=
  (pointsObj T pb lb, pointsObj T pt lt)

variable (T) in
/-- The rings: a chain of junctions in each sheet with dual gaps at the two ends. -/
abbrev RingIndex (pb pt : α → M × Bool) (lb lt : List α) : Type u :=
  Σ g h : M, Chain T pb lb (T.dual g) (T.dual h) × Chain T pt lt g h

variable {pb pt : α → M × Bool} {lb lt : List α}

variable (T) in
/-- The sheeted pair of a left gap. -/
noncomputable abbrev rimPair (g : M) : T.Obj × T.Obj :=
  (simpleObj T (T.dual g), simpleObj T g)

variable (T) in
/-- The dual of the sheeted pair of a left gap: the rim that closes it. -/
noncomputable abbrev leftRim (g : M) : T.Obj × T.Obj :=
  (simpleObj T (T.dual (T.dual g)), simpleObj T (T.dual g))

/-- The two chains of a ring as a morphism of sheeted objects out of the pair of their left
gaps. -/
noncomputable def ringChains (g h : M) (cb : Chain T pb lb (T.dual g) (T.dual h))
    (ct : Chain T pt lt g h) : rimPair T g ⟶ ringBundle T pb pt lb lt ⊗ rimPair T h :=
  ((√(T.qdim h / T.qdim g) : ℂ) • chainVec cb, chainVec ct)

/-- The word of a ring: the rim of the left gap, the bundle and the rim of the right gap. -/
noncomputable def ringWord (g h : M) (cb : Chain T pb lb (T.dual g) (T.dual h))
    (ct : Chain T pt lt g h) :
    𝟙_ (T.Obj × T.Obj) ⟶ leftRim T g ⊗ (ringBundle T pb pt lb lt ⊗ rimPair T h) :=
  ((adjointHom (labelEvaluation (T.dual g)), adjointHom (labelEvaluation g)) :
      𝟙_ (T.Obj × T.Obj) ⟶ leftRim T g ⊗ rimPair T g) ≫ leftRim T g ◁ ringChains g h cb ct

variable (B : T.Braiding)

/-- A ring: the open edge of the two chains, capped by plain annihilations at the rims. -/
noncomputable def ringFamily (s : RingIndex T pb pt lb lt) (a : M) :
    simpleObj T a ⟶ (tensor T.Obj).obj (ringBundle T pb pt lb lt) ⊗ simpleObj T a :=
  letI := B.braidedCategory
  openEdge (ringWord s.1 s.2.1 s.2.2.1 s.2.2.2) (labelEvaluation (T.dual s.1))
    (labelEvaluation s.2.1) (simpleObj T a)

/-- A pair created in the other order and passed once is the conjugate spin times the pair. -/
theorem adjointHom_labelEvaluation_comp_braiding (x : M) :
    letI := B.braidedCategory
    adjointHom (labelEvaluation x) ≫ (β_ (simpleObj T (T.dual x)) (simpleObj T x)).hom =
      star (T.topologicalSpin B x) • labelCoevaluation x := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h := congrArg (fun f => f ≫ (β_ (simpleObj T (T.dual x)) (simpleObj T x)).hom)
    (labelCoevaluation_comp_braiding_inv B x)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp] at h
  rw [h, smul_smul, B.star_topologicalSpin_mul, one_smul]

/-- A strand that curls on its left and is capped there is the conjugate spin. -/
theorem leftCurl_eq_smul (x : M) :
    letI := B.braidedCategory
    (λ_ (simpleObj T x)).inv ≫
        (adjointHom (labelEvaluation x) ▷ simpleObj T x) ≫ (α_ _ _ _).hom ≫
        (simpleObj T (T.dual x) ◁ (β_ (simpleObj T x) (simpleObj T x)).inv) ≫ (α_ _ _ _).inv ≫
        (labelEvaluation x ▷ simpleObj T x) ≫ (λ_ (simpleObj T x)).hom =
      star (T.topologicalSpin B x) • 𝟙 (simpleObj T x) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  set X := simpleObj T x
  set Y := simpleObj T (T.dual x)
  have hexch : (Y ◁ (β_ X X).inv) ≫ (α_ _ _ _).inv ≫ (labelEvaluation x ▷ X) ≫ (λ_ X).hom =
      (α_ Y X X).inv ≫ ((β_ Y X).hom ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ labelEvaluation x) ≫
        (ρ_ X).hom := by
    have h := BraidedCategory.braiding_naturality_left (labelEvaluation (T := T) x) X
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    have h' := congrArg (fun f => (Y ◁ (β_ X X).inv) ≫ (α_ Y X X).inv ≫ f ≫ (ρ_ X).hom) h
    simpa [X, Y] using h'
  calc _ = (λ_ X).inv ≫ ((adjointHom (labelEvaluation x) ≫ (β_ Y X).hom) ▷ X) ≫
        (α_ X Y X).hom ≫ (X ◁ labelEvaluation x) ≫ (ρ_ X).hom := by
        rw [hexch]; simp [X, Y]
    _ = star (T.topologicalSpin B x) • ((λ_ X).inv ≫ ((labelCoevaluation x ▷ X) ≫ (α_ _ _ _).hom ≫
          (X ◁ labelEvaluation x)) ≫ (ρ_ X).hom) := by
        rw [adjointHom_labelEvaluation_comp_braiding]; simp [X, Y]
    _ = _ := by
        rw [label_evaluation_coevaluation]
        simp [X]

/-- The rim of the left gap is the conjugate spin times the creation of the pair of that gap. -/
theorem rimKink_eq_smul (g : M) :
    letI := B.braidedCategory
    ε (tensor T.Obj) ≫ (tensor T.Obj).map
        ((adjointHom (labelEvaluation (T.dual g)), adjointHom (labelEvaluation g)) :
          𝟙_ (T.Obj × T.Obj) ⟶ leftRim T g ⊗ rimPair T g) ≫
      δ (tensor T.Obj) (leftRim T g) (rimPair T g) ≫
        labelEvaluation (T.dual g) ▷ _ ≫ (λ_ _).hom =
      star (T.topologicalSpin B g) • adjointHom (labelEvaluation g) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  calc _ = adjointHom (labelEvaluation g) ≫ (((λ_ (simpleObj T (T.dual g))).inv ≫
          (adjointHom (labelEvaluation (T.dual g)) ▷ simpleObj T (T.dual g)) ≫ (α_ _ _ _).hom ≫
          (simpleObj T (T.dual (T.dual g)) ◁
            (β_ (simpleObj T (T.dual g)) (simpleObj T (T.dual g))).inv) ≫ (α_ _ _ _).inv ≫
          (labelEvaluation (T.dual g) ▷ simpleObj T (T.dual g)) ≫
          (λ_ (simpleObj T (T.dual g))).hom) ▷ simpleObj T g) := by
        simp only [tensor_ε, tensor_map, tensor_δ, tensorδ, tensor_obj, leftRim, rimPair,
          tensorHom_def']
        monoidal
    _ = _ := by
        rw [leftCurl_eq_smul, B.topologicalSpin_dual, MonoidalLinear.smul_whiskerRight,
            id_whiskerRight,
          Linear.comp_smul]
        exact congrArg _ (Category.comp_id _)

/-- The scaled chains of two rings with equal gaps pair to the Kronecker delta, times the ratio
of the gaps. -/
theorem ringChains_comp_adjoint (g h : M) (cb cb' : Chain T pb lb (T.dual g) (T.dual h))
    (ct ct' : Chain T pt lt g h) :
    (tensor T.Obj).map (ringChains g h cb ct) ≫
        adjointHom ((tensor T.Obj).map (ringChains g h cb' ct')) =
      ((if cb = cb' ∧ ct = ct' then (T.qdim h / T.qdim g : ℝ) else 0 : ℝ) : ℂ) •
        𝟙 ((tensor T.Obj).obj (rimPair T g)) := by
  rw [adjointHom_tensor_map, ← Functor.map_comp]
  have hpos : 0 ≤ T.qdim h / T.qdim g := (div_pos (T.qdim_pos h) (T.qdim_pos g)).le
  change (((√(T.qdim h / T.qdim g) : ℂ) • chainVec cb) ≫
      adjointHom ((√(T.qdim h / T.qdim g) : ℂ) • chainVec cb')) ⊗ₘ
        (chainVec ct ≫ adjointHom (chainVec ct')) = _
  rw [adjointHom_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, chainVec_comp_adjointHom,
    chainVec_comp_adjointHom, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hpos, tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, tensor_obj]
  by_cases hb : cb = cb' <;> by_cases ht : ct = ct' <;> simp [hb, ht]

/-- The two chains of a ring beside the pairs of its gaps, after the rim of the left gap. -/
noncomputable def ringCreation (s : RingIndex T pb pt lb lt) :
    𝟙_ T.Obj ⟶ (tensor T.Obj).obj (ringBundle T pb pt lb lt) ⊗
      (tensor T.Obj).obj (rimPair T s.2.1) :=
  letI := B.braidedCategory
  ε (tensor T.Obj) ≫ (tensor T.Obj).map (ringWord s.1 s.2.1 s.2.2.1 s.2.2.2) ≫
    δ (tensor T.Obj) _ _ ≫ labelEvaluation (T.dual s.1) ▷ _ ≫ (λ_ _).hom ≫
      δ (tensor T.Obj) _ _

/-- A ring is its creation, then the rim of the right gap behind the leg. -/
theorem ringFamily_eq (s : RingIndex T pb pt lb lt) (a : M) :
    letI := B.braidedCategory
    ringFamily B s a = (λ_ (simpleObj T a)).inv ≫ (ringCreation B s ▷ simpleObj T a) ≫
      (α_ _ _ _).hom ≫ (tensor T.Obj).obj (ringBundle T pb pt lb lt) ◁
        passCap (labelEvaluation s.2.1) (simpleObj T a) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [ringFamily, openEdge, create, capFirst, capLast, split, ringCreation, passCap,
    tensor_obj, leftRim, rimPair]
  monoidal

/-- The creation of a ring is the conjugate spin of its left gap times the pair of that gap
followed by the chains. -/
theorem ringCreation_eq_smul (g h : M) (cb : Chain T pb lb (T.dual g) (T.dual h))
    (ct : Chain T pt lt g h) :
    letI := B.braidedCategory
    ringCreation B ⟨g, h, cb, ct⟩ = star (T.topologicalSpin B g) •
      (adjointHom (labelEvaluation g) ≫ (tensor T.Obj).map (ringChains g h cb ct) ≫
        δ (tensor T.Obj) _ _) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [← Linear.smul_comp]
  erw [← rimKink_eq_smul B g]
  simp only [ringCreation, ringWord, Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc]
  erw [whisker_exchange_assoc]
  erw [leftUnitor_naturality_assoc]

/-- The creations of two rings with the same right gap pair to the Kronecker delta times its
dimension. -/
theorem ringCreation_comp_adjoint (g g' h : M) (cb : Chain T pb lb (T.dual g) (T.dual h))
    (ct : Chain T pt lt g h) (cb' : Chain T pb lb (T.dual g') (T.dual h))
    (ct' : Chain T pt lt g' h) :
    ringCreation B ⟨g, h, cb, ct⟩ ≫ adjointHom (ringCreation B ⟨g', h, cb', ct'⟩) =
      (if (⟨g, h, cb, ct⟩ : RingIndex T pb pt lb lt) = ⟨g', h, cb', ct'⟩ then (T.qdim h : ℂ)
        else 0) • 𝟙 (𝟙_ T.Obj) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hN := ringCreation_eq_smul (pb := pb) (pt := pt) (lb := lb) (lt := lt) B
  by_cases hg : g = g'
  · subst hg
    rw [hN, hN, adjointHom_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, star_star,
      B.star_topologicalSpin_mul, one_smul, adjointHom_comp, adjointHom_comp, adjointHom_adjointHom,
          adjointHom_δ B]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    rw [← Category.assoc ((tensor T.Obj).map (ringChains g h cb ct)), ringChains_comp_adjoint,
      Linear.smul_comp, Linear.comp_smul]
    erw [Category.id_comp, adjointHom_labelEvaluation_comp]
    rw [smul_smul]
    congr 1
    by_cases hc : cb = cb' ∧ ct = ct'
    · obtain ⟨rfl, rfl⟩ := hc
      rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, ← Complex.ofReal_mul, div_mul_cancel₀ _ (T.qdim_pos g).ne']
    · rw [if_neg hc, if_neg (fun e => hc (by cases e; exact ⟨rfl, rfl⟩)), Complex.ofReal_zero,
        zero_mul]
  · rw [if_neg (fun e => hg (congrArg Sigma.fst e)), zero_smul, hN, hN, adjointHom_smul,
      adjointHom_comp, adjointHom_comp, adjointHom_adjointHom, adjointHom_δ B,
      Linear.smul_comp, Linear.comp_smul, adjointHom_tensor_map]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc]
    have h0 : chainVec ct ≫ adjointHom (chainVec ct') = 0 := hom_simpleObj_eq_zero hg _
    simp [ringChains, h0, tensor_map]

/-- The rings are orthogonal, each with the norm `D²`. -/
theorem sum_qdim_mul_ringFamily (hB : B.IsNondegenerate) (s t : RingIndex T pb pt lb lt) :
    ∑ a, ((T.qdim a : ℂ) * (T.qdim a : ℂ)) *
        (ringFamily B s a ≫ adjointHom (ringFamily B t a)) a (gen T a) (gen T a) =
      if s = t then ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) else 0 := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let N := ringCreation B s
  let N' := ringCreation B t
  have step : ∀ a, closeLabel a ((λ_ (simpleObj T a)).hom ≫
      (ringFamily B s a ≫ adjointHom (ringFamily B t a)) ≫ (λ_ (simpleObj T a)).inv) =
      N ≫ ((tensor T.Obj).obj (ringBundle T pb pt lb lt) ◁
        closeLabel a (passCap (labelEvaluation s.2.1) (simpleObj T a) ≫
          adjointHom (passCap (labelEvaluation t.2.1) (simpleObj T a)))) ≫ adjointHom N' := by
    intro a
    rw [← closeLabel_whiskerLeft, closeLabel_comp, comp_closeLabel, ringFamily_eq, ringFamily_eq]
    congr 1
    simp [N, N', adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_associator_hom, adjointHom_associator_inv, adjointHom_leftUnitor_inv]
  have unit : ∀ (a : M) (X : simpleObj T a ⟶ simpleObj T a),
      closeLabel a ((λ_ (simpleObj T a)).hom ≫ X ≫ (λ_ (simpleObj T a)).inv) =
        ((T.qdim a : ℂ) * X a (gen T a) (gen T a)) • 𝟙 (𝟙_ T.Obj) := by
    intro a X
    conv_lhs => rw [eq_scalar_smul_id X]
    simp only [Linear.smul_comp, Linear.comp_smul, closeLabel_smul, Category.id_comp,
      Iso.hom_inv_id]
    rw [mul_comm, ← smul_smul, ← labelCoevaluation_comp_adjointHom]
    congr 1
    simp only [closeLabel]
    monoidal
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset M) = Finset.univ) fun a _ =>
    congrArg ((T.qdim a : ℂ) • ·) ((unit a _).symm.trans (step a))
  simp only [smul_smul, ← Finset.sum_smul] at hsum
  have hpull : ∀ C : M → ((tensor T.Obj).obj (rimPair T s.2.1) ⟶
        (tensor T.Obj).obj (rimPair T t.2.1)),
      ∑ a, (T.qdim a : ℂ) •
          (N ≫ ((tensor T.Obj).obj (ringBundle T pb pt lb lt) ◁ C a) ≫ adjointHom N') =
        N ≫ ((tensor T.Obj).obj (ringBundle T pb pt lb lt) ◁ ∑ a, (T.qdim a : ℂ) • C a) ≫
          adjointHom N' := fun C => by
    simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
      Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  rw [hpull] at hsum
  have hq := congrArg qtrace hsum
  simp only [qtrace_smul, qtrace_unit, mul_one, ← mul_assoc] at hq
  rw [hq]
  obtain ⟨g, h, cb, ct⟩ := s
  obtain ⟨g', h', cb', ct'⟩ := t
  by_cases hh : h = h'
  · subst hh
    rw [sum_qdim_smul_closeLabel_rim_self B hB, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, qtrace_smul]
    erw [whiskerLeft_id, Category.id_comp, ringCreation_comp_adjoint]
    rw [qtrace_smul, qtrace_unit, mul_one]
    split_ifs
    · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (T.qdim_pos h).ne')
    · exact mul_zero _
  · rw [sum_qdim_smul_closeLabel_rim_of_ne B hB hh, if_neg (fun e => hh (by cases e; rfl))]
    simp

end LatticeConjectures.Modular
