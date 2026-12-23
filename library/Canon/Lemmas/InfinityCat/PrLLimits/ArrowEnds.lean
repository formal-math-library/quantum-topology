import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# The ends of arrows form isofibrations

The map from the arrows of a quasicategory to the pairs of their ends is restriction along the
inclusion of the ends of `Δ[1]`, so an isofibration; hence so are the projections of the arrows
out of values of a functor to their objects and targets.

## Main results

* `InfinityCat.isIsofibration_arrowEnds`
* `InfinityCat.arrowsFrom.isIsofibration_baseπ`, `InfinityCat.arrowsFrom.isIsofibration_π`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {C D : SSet.{u}}

/-- Isofibrations compose. -/
theorem IsIsofibration.trans {E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E} (hF : IsIsofibration F)
    (hG : IsIsofibration G) : IsIsofibration (F ≫ G) := by
  obtain ⟨hC, -, hF', hF⟩ := hF
  obtain ⟨-, hE, hG', hG⟩ := hG
  refine ⟨hC, hE, ⟨innerFibrations.comp_mem _ _ hF'.mem hG'.mem⟩, fun x z f hf => ?_⟩
  obtain ⟨y, e, he, hey⟩ := hG (F.app _ x) z f hf
  obtain ⟨w, a, ha, haw⟩ := hF x y e he
  exact ⟨w, a, ha, (congrArg (G.app _) haw).trans hey⟩

/-- An isomorphism of quasicategories is an isofibration. -/
theorem isIsofibration_isoMap [Quasicategory C] (F : C ⟶ D) [IsIso F] : IsIsofibration F := by
  refine ⟨inferInstance, quasicategory_of_iso (asIso F), ⟨MorphismProperty.of_isIso innerFibrations F⟩,
    fun x y f ⟨I⟩ => ?_⟩
  have h : ∀ d (z : C.obj d), (inv F).app d (F.app d z) = z := fun d z =>
    congrArg (fun φ : C ⟶ C => φ.app d z) (IsIso.hom_inv_id F)
  refine ⟨(inv F).app _ y, (f.map (inv F)).ofEq (h _ x) rfl, ⟨(I.map (inv F)).ofEq rfl⟩, ?_⟩
  exact congrArg (fun φ : D ⟶ D => φ.app _ f.edge) (IsIso.inv_hom_id F)

/-- The projection of a product of quasicategories is an isofibration. -/
theorem isIsofibration_snd (C D : SSet.{u}) [Quasicategory C] [Quasicategory D] :
    IsIsofibration (snd C D) := by
  have := HomInitial.quasicategory_point.{u}
  have hC : IsIsofibration (stdSimplex.isTerminalObj₀.from C) := by
    refine ⟨inferInstance, inferInstance,
      (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance,
      fun x y f _ => ⟨x, Edge.id x, ⟨Edge.InvStruct.invStructId x⟩,
        SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩⟩
  refine hC.of_isPullback (t := fst C D) (g := stdSimplex.isTerminalObj₀.from D) ⟨⟨?_⟩, ⟨?_⟩⟩
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine PullbackCone.IsLimit.mk _ (fun s => lift s.fst s.snd) (fun s => lift_fst _ _)
    (fun s => lift_snd _ _) fun s m hm₁ hm₂ => ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, hm₁]
  · rw [lift_snd, hm₂]

open scoped Classical in
/-- Two families of vertices as a family of maps out of the boundary of `Δ[1]`. -/
noncomputable def ofEnds (D : SSet.{u}) :
    D ⊗ D ⟶ (ihom ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})).obj D :=
  curry
    { app := fun d => ↾fun z => if z.1.1 = endSimplex d 0 then z.2.1 else z.2.2
      naturality := fun d d' θ => by
        ext ⟨⟨t, ht⟩, a, b⟩
        obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        have hne : ∀ e, endSimplex.{u} e 1 ≠ endSimplex e 0 := fun e h =>
          endSimplex_zero_ne_one e h.symm
        change (if (Δ[1] : SSet.{u}).map θ (endSimplex d i) = endSimplex d' 0 then D.map θ a
          else D.map θ b) = D.map θ (if endSimplex d i = endSimplex d 0 then a else b)
        rw [map_endSimplex]
        fin_cases i
        · simp
        · simp [hne] }

/-- **The ends of the arrows form an isofibration.** -/
theorem isIsofibration_arrowEnds (D : SSet.{u}) [Quasicategory D] :
    IsIsofibration (lift (arrowEnd D 0) (arrowEnd D 1)) := by
  let S : SSet.{u} := ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})
  have hv : ∀ i : Fin 2, SSet.stdSimplex.obj₀Equiv.symm i ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun i => by
    rw [boundary_obj_eq_univ 0 1 Nat.one_pos]
    exact Set.mem_univ _
  let ev : Fin 2 → ((ihom S).obj D ⟶ D) := fun i =>
    SSet.evalAt D (⟨SSet.stdSimplex.obj₀Equiv.symm i, hv i⟩ : S _⦋0⦌)
  let e : (ihom S).obj D ⟶ D ⊗ D := lift (ev 0) (ev 1)
  have hT : ∀ i, ofEnds D ≫ ev i = if i = 0 then fst _ _ else snd _ _ := fun i => by
    have h : ofEnds D ≫ ev i = lift (SSet.const (⟨SSet.stdSimplex.obj₀Equiv.symm i, hv i⟩ :
        S _⦋0⦌)) (𝟙 _) ≫ uncurry (ofEnds D) := by
      ext d z
      rfl
    rw [h, ofEnds, uncurry_curry]
    ext d ⟨a, b⟩
    have hne : endSimplex.{u} d 1 ≠ endSimplex d 0 := fun h => endSimplex_zero_ne_one d h.symm
    change (if endSimplex d i = endSimplex d 0 then a else b) = _
    fin_cases i
    · exact (if_pos rfl).trans rfl
    · exact (if_neg hne).trans rfl
  have : IsIso e := by
    refine ⟨ofEnds D, ?_, ?_⟩
    · refine uncurry_injective ?_
      rw [ofEnds, uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
      ext d ⟨⟨t, ht⟩, φ⟩
      obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      change (if endSimplex d i = endSimplex d 0 then _ else _) = _
      have hne : endSimplex.{u} d 1 ≠ endSimplex d 0 := fun h => endSimplex_zero_ne_one d h.symm
      fin_cases i
      · exact (if_pos rfl).trans rfl
      · exact (if_neg hne).trans rfl
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hT, if_pos rfl, Category.id_comp]
      · rw [Category.assoc, lift_snd, hT, if_neg (by decide), Category.id_comp]
  have h : IsIsofibration ((pre ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι)).app D ≫ e) :=
    (isIsofibration_pre _).trans (isIsofibration_isoMap e)
  convert h using 1
  rfl

namespace arrowsFrom

variable [Quasicategory C] [Quasicategory D] (F : C ⟶ D)

/-- The object and the target of an arrow out of a value form an isofibration. -/
theorem isIsofibration_baseπ : IsIsofibration (lift (base F) (π F)) := by
  have : Quasicategory (C ⊗ D) := quasicategory_tensorObj C D
  refine (isIsofibration_arrowEnds D).of_isPullback (t := pullback.snd F (arrowEnd D 0))
    (g := F ▷ D) ?_
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp [base, pullback.condition]
    · simp [π]
  refine PullbackCone.IsLimit.mk _ (fun s => pullback.lift (s.snd ≫ fst _ _) s.fst ?_) ?_ ?_ ?_
  · have h := congrArg (· ≫ fst _ _) s.condition
    simpa using h.symm
  · exact fun s => pullback.lift_snd _ _ _
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        (pullback.lift_fst _ _ _))
    · have h := congrArg (· ≫ snd _ _) s.condition
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
      simpa using h
  · intro s m hm₁ hm₂
    apply pullback.hom_ext
    · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      rw [← hm₂, Category.assoc, lift_fst, base]
    · exact hm₁.trans (pullback.lift_snd _ _ _).symm

/-- The target of an arrow out of a value is an isofibration. -/
theorem isIsofibration_π : IsIsofibration (π F) := by
  have h : IsIsofibration (snd C D) := isIsofibration_snd C D
  simpa using (isIsofibration_baseπ F).trans h

end arrowsFrom

end InfinityCat
