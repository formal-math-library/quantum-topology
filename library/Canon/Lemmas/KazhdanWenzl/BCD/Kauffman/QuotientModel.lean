/-
Labelled categories with generated towers as quotients of the Kauffman skein category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Realisable
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleSpan
import Canon.TensorCat.BraidedEquivalence

/-!
# A labelled category with a generated power tower is a Kauffman quotient

* `TubaWenzl.Tower.IsPowerTower.isKauffmanQuotient_of_retract`: a semisimple category with a power
  tower reached by its generators on a generator is a Kauffman quotient.
* `TubaWenzl.Tower.IsPowerTower.isKauffmanQuotient`: a semisimple labelled category with a power
  tower reached by its generators is the quotient of the Kauffman category with the parameters of
  the tower.
* `TubaWenzl.HasThreeSummandSquare.setOf_eigenvalue_eq`: the eigenvalues of the braiding of a
  generator whose square has three summands.
* `TubaWenzl.IsKauffmanQuotient.eigenvalues_of_equivalence`: the eigenvalues of an object that an
  equivalence takes to the generator of a Kauffman quotient.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl Module

namespace TubaWenzl

universe w v u v' u'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- A labelling can be changed to take a given object of the same class at one box. -/
theorem IsBoxRuleLabelling.exists_at_oneBox {S : Set YoungDiagram} {Y : YoungDiagram → C}
    [HasFiniteBiproducts C] (h : IsBoxRuleLabelling S Y) {X : C} (e : Y oneBox ≅ X) :
    ∃ Y' : YoungDiagram → C, IsBoxRuleLabelling S Y' ∧ Y' oneBox = X := by
  classical
  refine ⟨fun μ => if μ = oneBox then X else Y μ, h.congr_iso fun μ => ?_, if_pos rfl⟩
  by_cases hμ : μ = oneBox
  · subst hμ
    exact ⟨e ≪≫ eqToIso (if_pos rfl).symm⟩
  · exact ⟨eqToIso (if_neg hμ).symm⟩

variable [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **A generated power tower on a generator makes a Kauffman quotient.** The parameters of the
quotient are `γ (q - q⁻¹)`, `γ r` and `d`, for `γ ^ 2 = 1`. -/
theorem Tower.IsPowerTower.isKauffmanQuotient_of_retract {X : C}
    (hret : ∀ Z : C, Simple Z → ∃ m, Nonempty (Retract Z (lpow X m)))
    (hzero : ∀ n m, ¬ n ≡ m [MOD 2] → ∀ f : lpow X n ⟶ lpow X m, f = 0)
    {P : Param k} {γ : k} (hγ : γ ^ 2 = 1) {p : ExactPairing X X}
    {T : Tower P fun n => End (lpow X n)} (hT : T.IsPowerTower p γ)
    (hgen : ∀ n, Function.Surjective (T.genHom n)) :
    IsKauffmanQuotient k X (γ * P.eta) (γ * P.r) P.d := by
  have := IsLocallyFinite.hasKernels k C
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  have hγ0 : γ ≠ 0 := fun h => by simp [h] at hγ
  have hγi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right (by rw [← sq, hγ])
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have : IsIdempotentComplete C :=
    letI := IsLocallyFinite.toAbelian k C
    inferInstance
  refine ⟨mul_ne_zero hγ0 P.r.ne_zero,
    by rw [mul_inv, hγi, ← mul_sub, P.skein, Param.eta]; ring,
    finrank_end_simple k _, ⟨p, ?_, ?_, ?_, ?_, ?_⟩, ‹_›, ‹_›, fun Z => ?_, fun {Z} f hf => ?_⟩
  · have hg : (T.g 0 : End (lpow X 2)) =
        lastTwoAlgHom k X (lpow X 0) (γ⁻¹ • (β_ X X).hom) := by
      rw [map_smul, lastTwoAlgHom_apply]
      exact hT.g_eq 0
    have hgi : (((T.g 0)⁻¹ : (End (lpow X 2))ˣ) : End (lpow X 2)) =
        lastTwoAlgHom k X (lpow X 0) (γ • (β_ X X).inv) := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hg, ← map_mul, ← map_one (lastTwoAlgHom k X (lpow X 0))]
      congr 1
      show (γ • (β_ X X).inv) ≫ (γ⁻¹ • (β_ X X).hom) = 𝟙 _
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hγ0, one_smul,
        Iso.inv_hom_id]
    have he : T.e 0 = lastTwoAlgHom k X (lpow X 0)
        (γ ^ 2 • (p.evaluation' ≫ p.coevaluation' : End (X ⊗ X))) := by
      rw [map_smul, lastTwoAlgHom_apply]
      exact hT.e_eq 0
    have h := T.skein 0
    rw [hgi, hg, he, ← map_one (lastTwoAlgHom k X (lpow X 0)), ← map_sub,
      ← map_sub, ← map_smul] at h
    have h' := Tower.lastTwo_tensorUnit_injective
      (show lastTwo _ (𝟙_ C) = lastTwo _ (𝟙_ C) from h)
    rw [hγ, one_smul, hγi, ← smul_sub] at h'
    have h'' := congrArg (γ • ·) h'
    simp only [smul_smul] at h''
    rw [← sq, hγ, one_smul] at h''
    exact h''
  · rw [hT.cup_braiding hγ0, Tower.unitEigenvalue, mul_inv, hγi]
  · rw [hT.braiding_cap hγ0, Tower.unitEigenvalue, mul_inv, hγi]
  · rw [hT.loop, hγ, div_one]
  · intro n m
    rw [range_tangleValue]
    exact hT.span_isTangleValue hγ0 hgen
      hzero n m
  · obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject Z
    choose m hm using fun j => hret (Q j) (hQ j)
    refine ⟨l, m, fun j => e.hom ≫ b.π j ≫ (hm j).some.i ≫ (lpowTensorPowIso _ (m j)).hom,
      fun j => (lpowTensorPowIso _ (m j)).inv ≫ (hm j).some.r ≫ b.ι j ≫ e.inv, ?_⟩
    calc _ = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 Z := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
  · obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject Z
    obtain ⟨j, hj⟩ : ∃ j, f ≫ e.hom ≫ b.π j ≠ 0 := by
      by_contra hne
      push Not at hne
      refine hf ?_
      calc f = f ≫ e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
            rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
        _ = 0 := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
            exact Finset.sum_eq_zero fun j _ => by
              rw [reassoc_of% hne j, zero_comp]
    have := hQ j
    have := isIso_of_hom_simple hj
    refine ⟨e.hom ≫ b.π j ≫ inv (f ≫ e.hom ≫ b.π j), ?_⟩
    rw [show f ≫ e.hom ≫ b.π j ≫ inv (f ≫ e.hom ≫ b.π j) = 𝟙 _ by
      rw [← IsIso.hom_inv_id (f ≫ e.hom ≫ b.π j)]; simp only [Category.assoc]]
    exact id_nonzero _

/-- **A generated power tower of a labelled category makes a Kauffman quotient.** The parameters of the quotient are
`γ (q - q⁻¹)`, `γ r` and `d`, for `γ ^ 2 = 1`. -/
theorem Tower.IsPowerTower.isKauffmanQuotient {S : Set YoungDiagram} {Y : YoungDiagram → C}
    (hY : IsBoxRuleLabelling S Y) (hS : IsConnectedBelow S) {X : C} (hX : Y oneBox = X)
    {P : Param k} {γ : k} (hγ : γ ^ 2 = 1) {p : ExactPairing X X}
    {T : Tower P fun n => End (lpow X n)} (hT : T.IsPowerTower p γ)
    (hgen : ∀ n, Function.Surjective (T.genHom n)) :
    IsKauffmanQuotient k X (γ * P.eta) (γ * P.r) P.d := by
  subst hX
  have := IsLocallyFinite.hasKernels k C
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  exact hT.isKauffmanQuotient_of_retract (exists_retract_lpow k hY hS)
    (fun _ _ hm => hom_lpow_eq_zero_of_not_modEq k hY hm) hγ hgen

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The eigenvalues of the braiding on morphisms into the square of a generator with three
summands. -/
theorem HasThreeSummandSquare.setOf_eigenvalue_eq {X A B : C} {a b c : k}
    (h : HasThreeSummandSquare X A B) (he : HasEigenvalues X A B a b c) :
    {μ : k | ∃ (W : C) (f : W ⟶ X ⊗ X), f ≠ 0 ∧ f ≫ (β_ X X).hom = μ • f} = {a, b, c} := by
  have hsym : ∀ {Y : C} {y : k}, rSymbol k X X Y = y • LinearMap.id → ∀ f : Y ⟶ X ⊗ X,
      f ≫ (β_ X X).hom = y • f := fun hy f => LinearMap.congr_fun hy f
  have hsub : ∀ {Y : C} {y : k}, Nontrivial (Y ⟶ X ⊗ X) →
      rSymbol k X X Y = y • LinearMap.id →
      ∃ (W : C) (f : W ⟶ X ⊗ X), f ≠ 0 ∧ f ≫ (β_ X X).hom = y • f := fun {Y _} hn hy => by
    obtain ⟨f, hf⟩ := exists_ne (0 : Y ⟶ X ⊗ X)
    exact ⟨_, f, hf, hsym hy f⟩
  have := IsLocallyFinite.hasKernels k C
  refine Set.ext fun μ => ⟨fun ⟨W, f, hf, hμ⟩ => ?_, ?_⟩
  · obtain ⟨l, Q, b', hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject W
    obtain ⟨j, hj⟩ : ∃ j, b'.ι j ≫ e.inv ≫ f ≠ 0 := by
      by_contra hne
      push Not at hne
      refine hf ?_
      calc f = e.hom ≫ (∑ j, b'.π j ≫ b'.ι j) ≫ e.inv ≫ f := by
            rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id_assoc]
        _ = 0 := by
            simp only [Preadditive.sum_comp, Category.assoc, hne,
              comp_zero, Finset.sum_const_zero]
    have := hQ j
    have key : ∀ (Y : C) [Simple Y] (y : k), rSymbol k X X Y = y • LinearMap.id →
        ∀ i : Q j ≅ Y, μ = y := fun Y _ y hy i => by
      have h0 : i.inv ≫ b'.ι j ≫ e.inv ≫ f ≠ 0 := fun h0 => hj (by
        rw [← Iso.hom_inv_id_assoc i (b'.ι j ≫ e.inv ≫ f), h0, comp_zero])
      refine smul_left_injective k h0 ?_
      change μ • (i.inv ≫ b'.ι j ≫ e.inv ≫ f) = y • (i.inv ≫ b'.ι j ≫ e.inv ≫ f)
      rw [← hsym hy (i.inv ≫ b'.ι j ≫ e.inv ≫ f)]
      simp only [Category.assoc, hμ, Linear.comp_smul]
    have : FiniteDimensional k (Q j ⟶ X ⊗ X) := IsLocallyFinite.finite_hom (k := k) _ _
    have hpos : 0 < finrank k (Q j ⟶ X ⊗ X) := finrank_pos_iff_exists_ne_zero.2 ⟨_, hj⟩
    rw [h.finrank_hom k] at hpos
    have iso : ∀ {Y : C} [Simple Y], 0 < finrank k (Q j ⟶ Y) → Nonempty (Q j ≅ Y) :=
      fun {Y} _ hY => by
        have : FiniteDimensional k (Q j ⟶ Y) := IsLocallyFinite.finite_hom (k := k) _ _
        obtain ⟨g, hg⟩ := finrank_pos_iff_exists_ne_zero.1 hY
        have := isIso_of_hom_simple hg
        exact ⟨asIso g⟩
    have : Simple (𝟙_ C) := TensorCat.simple_unit k
    have := h.simple_left
    have := h.simple_right
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    obtain hp | hp | hp : 0 < finrank k (Q j ⟶ A) ∨ 0 < finrank k (Q j ⟶ B) ∨
        0 < finrank k (Q j ⟶ 𝟙_ C) := by omega
    · exact Or.inl (key A a he.1.2 (iso hp).some)
    · exact Or.inr (Or.inl (key B b he.2.1.2 (iso hp).some))
    · exact Or.inr (Or.inr (key _ c he.2.2.2 (iso hp).some))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact hsub he.1.1 he.1.2
    · exact hsub he.2.1.1 he.2.1.2
    · exact hsub he.2.2.1 he.2.2.2

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The eigenvalues of the generator of a Kauffman quotient.** If a braided equivalence takes
`X` to the generator of a quotient with parameters `z`, `r`, `d` and the square of `X` has three
summands with eigenvalues `a`, `b`, `c`, then `c = r⁻¹` and `a - a⁻¹ = z = b - b⁻¹`. -/
theorem IsKauffmanQuotient.eigenvalues_of_equivalence {V : D} {z r d : k}
    (hV : IsKauffmanQuotient k V z r d) {F : C ⥤ D} [F.Braided] (hF : IsBraidedEquivalence k F)
    {X A B : C} (e : F.obj X ≅ V) (h : HasThreeSummandSquare X A B) {a b c : k}
    (he : HasEigenvalues X A B a b c) : c = r⁻¹ ∧ a - a⁻¹ = z ∧ b - b⁻¹ = z := by
  obtain ⟨⟨hadd, hlin, -, -, -⟩, hequ⟩ := hF
  obtain ⟨p, hskein, hcup, -, -, -⟩ := hV.exists_pairing_span
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have : Simple X := h.simple
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have := h.simple_left
  have := h.simple_right
  let φ : F.obj (X ⊗ X) ≅ V ⊗ V := (Functor.Monoidal.μIso F X X).symm ≪≫ (e ⊗ᵢ e)
  have hφ : F.map (β_ X X).hom ≫ φ.hom = φ.hom ≫ (β_ V V).hom := by
    simp only [φ, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom]
    rw [Functor.map_braiding]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc,
      ← BraidedCategory.braiding_naturality]
  -- an eigenvector in `C` gives one in `D`
  have move : ∀ {Y : C} {y : k} (f : Y ⟶ X ⊗ X), f ≫ (β_ X X).hom = y • f →
      (F.map f ≫ φ.hom) ≫ (β_ V V).hom = y • (F.map f ≫ φ.hom) := fun {Y y} f hf => by
    rw [Category.assoc, ← hφ, ← Category.assoc, ← F.map_comp, hf, F.map_smul, Linear.smul_comp]
  have side : ∀ {Y : C} [Simple Y] {y : k}, IsEmpty (Y ≅ 𝟙_ C) → Nontrivial (Y ⟶ X ⊗ X) →
      rSymbol k X X Y = y • LinearMap.id → y - y⁻¹ = z := fun {Y} _ {y} hne hn hy => by
    obtain ⟨f, hf⟩ := exists_ne (0 : Y ⟶ X ⊗ X)
    set g := F.map f ≫ φ.hom with hg
    have hg0 : g ≠ 0 := fun h0 => hf (F.map_injective (by
      rw [F.map_zero, ← cancel_mono φ.hom, zero_comp]; exact h0))
    have hgy : g ≫ (β_ V V).hom = y • g := move f (LinearMap.congr_fun hy f)
    have hy0 : y ≠ 0 := fun h0 => hg0 (by
      rw [h0, zero_smul] at hgy
      rw [← Category.comp_id g, ← Iso.hom_inv_id (β_ V V), reassoc_of% hgy, zero_comp])
    have hgi : g ≫ (β_ V V).inv = y⁻¹ • g := by
      rw [Iso.comp_inv_eq, Linear.smul_comp, hgy, smul_smul, inv_mul_cancel₀ hy0, one_smul]
    have hge : g ≫ p.evaluation' = 0 := by
      obtain ⟨u, hu⟩ := F.map_surjective (g ≫ p.evaluation' ≫ (Functor.Monoidal.εIso F).hom)
      have hu0 : u = 0 := by_contra fun hu0 => by
        have := isIso_of_hom_simple hu0
        exact hne.false (asIso u)
      rw [hu0, F.map_zero, ← Category.assoc] at hu
      exact (cancel_mono (Functor.Monoidal.εIso F).hom).1 (hu.symm.trans zero_comp.symm)
    have := congrArg (g ≫ ·) hskein
    simp only [Preadditive.comp_sub, hgy, hgi, Linear.comp_smul, Category.comp_id,
      reassoc_of% hge, zero_comp, sub_zero, ← sub_smul] at this
    exact smul_left_injective k hg0 this
  refine ⟨?_, side ⟨fun i => h.unit_left.false i.symm⟩ he.1.1 he.1.2,
    side ⟨fun i => h.unit_right.false i.symm⟩ he.2.1.1 he.2.1.2⟩
  -- the eigenvalue on the unit
  obtain ⟨u, hu⟩ := F.map_surjective
    ((Functor.Monoidal.εIso F).inv ≫ p.coevaluation' ≫ φ.inv)
  have hcoev : p.coevaluation' ≠ 0 := fun h0 => by
    have hz := p.evaluation_coevaluation'
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
    refine id_nonzero X (F.map_injective ?_)
    rw [F.map_id, F.map_zero, ← cancel_mono e.hom, Category.id_comp, zero_comp]
    calc e.hom = e.hom ≫ (λ_ V).inv ≫ ((λ_ V).hom ≫ (ρ_ V).inv) ≫ (ρ_ V).hom := by simp
      _ = 0 := by rw [← hz]; simp
  have hu0 : u ≠ 0 := fun h0 => hcoev (by
    rw [h0, F.map_zero] at hu
    have := congrArg (fun t => (Functor.Monoidal.εIso F).hom ≫ t ≫ φ.hom) hu
    simpa using this.symm)
  have hv := move u (LinearMap.congr_fun he.2.2.2 u)
  rw [hu] at hv
  simp only [Category.assoc, hcup, Linear.comp_smul, Iso.inv_hom_id,
    Category.comp_id] at hv
  refine smul_left_injective k (fun h0 => hcoev ?_) hv.symm
  rw [← Iso.hom_inv_id_assoc (Functor.Monoidal.εIso F) p.coevaluation', h0, comp_zero]

end TubaWenzl
