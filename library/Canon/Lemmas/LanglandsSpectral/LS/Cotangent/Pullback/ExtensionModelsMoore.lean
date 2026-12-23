import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionModels

/-!
# The cycles of an exact model of an extension

When `R` consists of `K` and the normalised chains of `M` alone, the map from `K ⊕ M` to the
cycles of `R ⊗ Ω` is a Moore equivalence.

## Main results

* `LanglandsSpectral.ExtensionModel.isMooreEquivalence_toCycles`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology DirectSum DerivedGeometry
open AlgebraicTopology.NormalizedMooreComplex (objX)
open DerivedGeometry.PolynomialForm (relativeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

namespace ExtensionModel

variable {M : SimplicialObject (ModuleCat.{u} K)} {R : CommDGAlgCat.{u} k}

/-- The algebra consists of the scalars and the chains alone. -/
structure IsExact (E : ExtensionModel M R) : Prop where
  /-- In degree zero the sum is direct. -/
  injective_zero : ∀ (a : K) c, (E.unit a).1 + E.part 0 c = 0 → a = 0 ∧ c = 0
  /-- It is everything in degree zero. -/
  surjective_zero : ∀ x ∈ R.obj.deg 0, ∃ (a : K) (c : _), (E.unit a).1 + E.part 0 c = x
  /-- In positive degrees the chains are not identified. -/
  injective_succ : ∀ p : ℕ, Function.Injective (E.part (p + 1))
  /-- They are everything in positive degrees. -/
  surjective_succ : ∀ (p : ℕ), ∀ x ∈ R.obj.deg ((p : ℤ) + 1), ∃ c, E.part (p + 1) c = x

variable {E : ExtensionModel M R}

/-- The chains of an exact model are not identified in any degree. -/
theorem IsExact.injective_part (hE : E.IsExact) : ∀ p : ℕ, Function.Injective (E.part p) := by
  intro p
  cases p with
  | zero =>
    intro c c' h
    exact sub_eq_zero.1 (hE.injective_zero 0 (c - c') (by
      rw [map_zero, map_sub, h, sub_self, add_zero]; rfl)).2
  | succ p => exact hE.injective_succ p

variable (E)

/-- The value on a vertex. -/
theorem cycleElt_toCycles_zero (a : K) (c : (mooreChains M).X 0) :
    cycleElt (R := R) (d := op ⦋0⦌) ((algebraGroupMap E.toCycles).app (op ⦋0⦌)
        (TrivSqZeroExt.inl a + TrivSqZeroExt.inr ((objX M 0).arrow.hom c) :
          TrivSqZeroExt K (M _⦋0⦌))) =
      formTerm R 0 ((E.unit a).1 + E.part 0 c) (relativeClass k 0) := by
  show cycleElt (R := R) (d := op ⦋0⦌) ((E.toCycles.app (op ⦋0⦌)).hom _) = _
  rw [toCycles_app, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  refine Eq.trans ?_ (congrArg (formsCoefficients R 0).symm
    (TensorProduct.add_tmul (E.unit a).1 (E.part 0 c) (relativeClass k 0))).symm
  rw [map_add]
  exact congrArg₂ (· + ·) rfl (E.moduleCycles_arrow 0 c)

/-- The value on a cycle of positive dimension. -/
theorem cycleElt_toCycles_succ (p : ℕ) (c : (mooreChains M).X (p + 1))
    (hc : ((mooreChains M).d (p + 1) p).hom c = 0) :
    cycleElt (R := R) (d := op ⦋p + 1⦌) ((algebraGroupMap E.toCycles).app (op ⦋p + 1⦌)
        (TrivSqZeroExt.inr ((objX M (p + 1)).arrow.hom c) : TrivSqZeroExt K (M _⦋p + 1⦌))) =
      formTerm R (p + 1) (chainSign (p + 1) • E.part (p + 1) c) (relativeClass k (p + 1)) := by
  show cycleElt (R := R) (d := op ⦋p + 1⦌) ((E.toCycles.app (op ⦋p + 1⦌)).hom _) = _
  rw [toCycles_app, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_zero, zero_add,
    E.moduleCycles_arrow (p + 1) c, E.chainForm_of_d_eq_zero (p + 1) c fun _ _ => by
      rw [E.d_part, hc, map_zero]]
  simp only [formTerm, ← TensorProduct.smul_tmul', map_zsmul]

variable {E}

/-- A normalised chain without differential gives a simplex of the extension without faces. -/
theorem δ_inr_arrow {p : ℕ} (c : (mooreChains M).X (p + 1)) (j : Fin (p + 2)) :
    (additiveGroups (M ⋙ squareZeroOfModule K)).δ j
        (TrivSqZeroExt.inr ((objX M (p + 1)).arrow.hom c) : TrivSqZeroExt K (M _⦋p + 1⦌)) =
      (TrivSqZeroExt.inr (if j = 0 then
        (objX M p).arrow.hom (((mooreChains M).d (p + 1) p).hom c) else 0) :
          TrivSqZeroExt K (M _⦋p⦌)) := by
  show TrivSqZeroExt.map (M.δ j).hom (TrivSqZeroExt.inr _) = _
  rw [TrivSqZeroExt.map_inr]
  refine congrArg TrivSqZeroExt.inr ?_
  split_ifs with hj
  · subst hj
    exact (congr($(arrow_normalizedMooreComplex_d M p) c)).symm
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact δ_succ_objX_arrow M p i c

variable [Algebra ℚ k]

/-- **The map to the cycles of an exact model is a Moore equivalence.** -/
theorem isMooreEquivalence_toCycles (hE : E.IsExact) :
    IsMooreEquivalence (algebraGroupMap E.toCycles) where
  injective n := by
    intro x hx hnull
    obtain ⟨a, m, rfl⟩ : ∃ (a : K) (m : M.obj (op ⦋n⦌)),
        x = (TrivSqZeroExt.inl a + TrivSqZeroExt.inr m : TrivSqZeroExt K (M.obj (op ⦋n⦌))) :=
      ⟨_, _, (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm⟩
    cases n with
    | zero =>
      obtain ⟨c, rfl⟩ : ∃ c : (mooreChains M).X 0, (objX M 0).arrow.hom c = m :=
        ((ModuleCat.epi_iff_surjective (⊤ : Subobject (M _⦋0⦌)).arrow).1 inferInstance) m
      obtain ⟨b, hb, hdb⟩ := exists_primitive_of_isMooreNull (R := R) (n := 0)
        (c := (E.unit a).1 + E.part 0 c)
        (add_mem (E.unit a).2.1 (E.part_mem 0 c))
        (by rw [map_add, (E.unit a).2.2, E.d_part_zero, add_zero])
        (E.cycleElt_toCycles_zero a c) hnull
      obtain ⟨c', rfl⟩ := hE.surjective_succ 0 b hb
      rw [E.d_part] at hdb
      obtain ⟨rfl, hc⟩ := hE.injective_zero a (c - ((mooreChains M).d 1 0).hom c') (by
        rw [map_sub, ← add_sub_assoc, ← hdb, sub_self])
      rw [sub_eq_zero] at hc
      subst hc
      rw [TrivSqZeroExt.inl_zero, zero_add]
      exact ⟨(TrivSqZeroExt.inr ((objX M 1).arrow.hom c') : TrivSqZeroExt K (M _⦋1⦌)),
        (δ_inr_arrow c' 0).trans (congrArg TrivSqZeroExt.inr (if_pos rfl)),
        fun j hj => (δ_inr_arrow c' j).trans
          ((congrArg TrivSqZeroExt.inr (if_neg hj)).trans (TrivSqZeroExt.inr_zero _))⟩
    | succ n =>
      have hx' : ∀ j, TrivSqZeroExt.map (M.δ j).hom
          (TrivSqZeroExt.inl a + TrivSqZeroExt.inr m : TrivSqZeroExt K (M _⦋n + 1⦌)) = 0 := hx
      obtain rfl : a = 0 := by simpa using congrArg TrivSqZeroExt.fst (hx' 0)
      rw [TrivSqZeroExt.inl_zero, zero_add] at hx' hnull ⊢
      have hm : ∀ j, (M.δ j).hom m = 0 := fun j => by
        simpa using congrArg TrivSqZeroExt.snd (hx' j)
      obtain ⟨c, rfl⟩ : ∃ c : (mooreChains M).X (n + 1), (objX M (n + 1)).arrow.hom c = m :=
        exists_objX_arrow_eq M n m fun i => hm i.succ
      have hc : ((mooreChains M).d (n + 1) n).hom c = 0 :=
        (ModuleCat.mono_iff_injective (objX M n).arrow).1 inferInstance
          ((congr($(arrow_normalizedMooreComplex_d M n) c)).trans
            ((hm 0).trans (map_zero _).symm))
      obtain ⟨b, hb, hdb⟩ := exists_primitive_of_isMooreNull (R := R) (n := n + 1)
        (c := chainSign (n + 1) • E.part (n + 1) c) (zsmul_mem (E.part_mem _ c) _)
        (by rw [map_zsmul, E.d_part, hc, map_zero, smul_zero])
        (E.cycleElt_toCycles_succ n c hc) hnull
      obtain ⟨c', rfl⟩ := hE.surjective_succ (n + 1) b hb
      rw [E.d_part, ← map_zsmul] at hdb
      have hc' : ((mooreChains M).d (n + 2) (n + 1)).hom (chainSign (n + 1) • c') = c := by
        rw [map_zsmul, hE.injective_part _ hdb, smul_smul, chainSign_mul_self, one_smul]
      exact ⟨(TrivSqZeroExt.inr ((objX M (n + 2)).arrow.hom (chainSign (n + 1) • c')) :
          TrivSqZeroExt K (M _⦋n + 2⦌)),
        (δ_inr_arrow _ 0).trans (congrArg TrivSqZeroExt.inr
          ((if_pos rfl).trans (congrArg (objX M (n + 1)).arrow.hom hc'))),
        fun j hj => (δ_inr_arrow _ j).trans
          ((congrArg TrivSqZeroExt.inr (if_neg hj)).trans (TrivSqZeroExt.inr_zero _))⟩
  surjective n b hb := by
    obtain ⟨e, he, hde, h⟩ := exists_class_sub_isMooreNull b hb
    cases n with
    | zero =>
      obtain ⟨a, c, rfl⟩ := hE.surjective_zero e he
      exact ⟨(TrivSqZeroExt.inl a + TrivSqZeroExt.inr ((objX M 0).arrow.hom c) :
        TrivSqZeroExt K (M _⦋0⦌)), trivial, h _ (E.cycleElt_toCycles_zero a c)⟩
    | succ n =>
      obtain ⟨c, rfl⟩ := hE.surjective_succ n e he
      have hc : ((mooreChains M).d (n + 1) n).hom c = 0 :=
        hE.injective_part n ((E.d_part n c).symm.trans (hde.trans (map_zero _).symm))
      have hc' : ((mooreChains M).d (n + 1) n).hom (chainSign (n + 1) • c) = 0 := by
        rw [map_zsmul, hc, smul_zero]
      refine ⟨(TrivSqZeroExt.inr ((objX M (n + 1)).arrow.hom (chainSign (n + 1) • c)) :
        TrivSqZeroExt K (M _⦋n + 1⦌)), fun j => ?_, h _ ?_⟩
      · refine (δ_inr_arrow _ j).trans ?_
        rw [hc']
        exact (congrArg TrivSqZeroExt.inr (show (if j = 0 then (objX M n).arrow.hom 0 else 0) =
          (0 : M _⦋n⦌) by split_ifs; exacts [map_zero _, rfl])).trans (TrivSqZeroExt.inr_zero _)
      · rw [E.cycleElt_toCycles_succ n _ hc', map_zsmul, smul_smul, chainSign_mul_self, one_smul]

end ExtensionModel

end LanglandsSpectral

end
