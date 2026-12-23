import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.PrRLimits.OrthHom
import Canon.Lemmas.InfinityCat.PrRLimits.OrthTransformation
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Comparison with a colimit cocone and orthogonality

Let `h` be a cocone and `h₀` a colimit cocone under the same diagram.  The comparison morphism
between the vertices is orthogonal to a map that lifts homotopies from the end `1` and sees the
colimit cocone exactly when this map sees `h`: the base of the cone is orthogonal over `h`.  An
edge orthogonal to all fat slices is invertible.  So a cocone under a diagram with a colimit is a
colimit cocone exactly when the base of its cone is orthogonal to all fat slices, and a functor
preserving the colimit cocone inverts the comparison exactly when it carries `h` to a colimit
cocone.

## Main results

* `InfinityCat.IsOrth.isInvertibleEdge`: edges orthogonal to all slices are invertible.
* `InfinityCat.LiftsHomotopiesFromOne.isOrth_coneBase_iff`: orthogonality of the comparison.
* `InfinityCat.exists_comparisonCylinder`: the family of cocones of an edge of the slice.
* `InfinityCat.exists_comparison`: the comparison with a colimit cocone.
* `InfinityCat.isColimitCocone_iff_forall_isOrth`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {R C D U : SSet.{u}} {π : R ⟶ C}

/-- An edge that is orthogonal to the fat slices over its two ends is invertible. -/
theorem IsOrth.isInvertibleEdge [Quasicategory C] {n m : C _⦋0⦌} (s : Edge n m)
    (hn : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm n : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm s.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]))
    (hm : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm m : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm s.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    C.IsInvertibleEdge s.edge := by
  obtain ⟨r, hr⟩ := (IsOrth.bijective_homMk_comp s hn).2 (𝟙 _)
  have hr' : r ≫ HomotopyCategory.homMk s.toTruncated = 𝟙 _ :=
    (IsOrth.bijective_homMk_comp s hm).1 (by
      change _ ≫ r ≫ _ = _
      rw [← Category.assoc]
      exact (congrArg (· ≫ _) hr).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact (isInvertibleEdge_iff_isIso_homMk s).2 ⟨r, hr, hr'⟩

/-- The vertex of the cone. -/
noncomputable def coneTop (U : SSet.{u}) : (cone U) _⦋0⦌ :=
  (conePoint U).app _ (stdSimplex.obj₀Equiv.symm 0)

/-- A comparison of cocones under one diagram: the base of the cone is orthogonal over the end
`1` exactly when the component at the cone point is, if it is so over the end `0`. -/
theorem LiftsHomotopiesFromOne.isOrth_coneBase_iff (hπ : LiftsHomotopiesFromOne π)
    (P : cone U ⊗ Δ[1] ⟶ C) (p : U ⟶ C) (hbase : coneBase U ▷ Δ[1] ≫ P = fst _ _ ≫ p)
    (h₀ : IsOrth π (ι₀ ≫ P) (coneBase U)) :
    IsOrth π (ι₁ ≫ P) (coneBase U) ↔
      IsOrth π (lift (SSet.const (coneTop U)) (𝟙 Δ[1]) ≫ P)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  have := mono_coneBase U
  have := mono_whiskerRight_interval (coneBase U)
  have : Mono (conePoint U) := ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := mono_whiskerRight_interval (conePoint U)
  have : Mono (ι₀ : cone U ⟶ cone U ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  have hU : IsOrth π (coneBase U ▷ Δ[1] ≫ P) (ι₀ : U ⟶ U ⊗ Δ[1]) :=
    hπ.isOrth_ι₀ _ fun k => by
      rw [hbase, lift_fst_assoc, const_comp]
      exact hπ.isOrth_const_zero_const _
  let o : Δ[0] ⟶ Δ[0] ⊗ Δ[1] := ι₀
  let a : Δ[1] ⟶ (Δ[0] ⊗ Δ[1] : SSet.{u}) := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have ha : a ≫ snd _ _ = 𝟙 _ := lift_snd _ _
  have ha' : snd (Δ[0] : SSet.{u}) Δ[1] ≫ a = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      rw [Category.assoc, ha, Category.comp_id, Category.id_comp])
  have hoa : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ a = o :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
  have hap : a ≫ conePoint U ▷ Δ[1] = lift (SSet.const (coneTop U)) (𝟙 Δ[1]) := by
    rw [show a = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) from rfl, lift_whiskerRight]
    refine congrArg (fun φ => lift φ (𝟙 (Δ[1] : SSet.{u}))) ?_
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)), const_comp]
    rfl
  have hpt : IsOrth π P (conePoint U ▷ (Δ[1] : SSet.{u})) := by
    refine IsOrth.of_comp_left hπ (hπ.isOrth_ι₁ _) ?_
    rw [ι₁_comp]
    exact IsOrth.comp (hπ.isOrth_conePoint _) (hπ.isOrth_ι₁ P)
  constructor
  · intro h₁
    have hjU : IsOrth π P (coneBase U ▷ (Δ[1] : SSet.{u})) := by
      refine IsOrth.of_comp_left hπ (hπ.isOrth_ι₁ _) ?_
      rw [ι₁_comp]
      exact IsOrth.comp h₁ (hπ.isOrth_ι₁ P)
    have hι₀ : IsOrth π P (ι₀ : cone U ⟶ cone U ⊗ Δ[1]) := by
      refine IsOrth.of_comp_left hπ (i := coneBase U) h₀ ?_
      rw [← ι₀_comp]
      exact IsOrth.comp hU hjU
    have ho : IsOrth π (conePoint U ▷ Δ[1] ≫ P) o := by
      refine IsOrth.of_comp_right ?_ hpt
      rw [ι₀_comp]
      exact IsOrth.comp (hπ.isOrth_conePoint _) hι₀
    refine IsOrth.of_retract (i' := o) (sA := 𝟙 _) (rA := 𝟙 _) (sW := a) (rW := snd _ _)
      (Category.id_comp _) ha (hoa.trans (Category.id_comp _).symm)
      (by rw [← hoa, Category.assoc, ha, Category.comp_id, Category.id_comp]) ?_
    rwa [← hap, ← Category.assoc, ← Category.assoc, ha', Category.id_comp]
  · intro he
    have ho : IsOrth π (conePoint U ▷ Δ[1] ≫ P) o := by
      refine IsOrth.of_retract (i' := (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]))
        (sA := 𝟙 _) (rA := 𝟙 _) (sW := snd _ _) (rW := a) (Category.id_comp _) ha'
        (by rw [← hoa, Category.assoc, ha, Category.comp_id, Category.id_comp])
        (hoa.trans (Category.id_comp _).symm) ?_
      rwa [← Category.assoc, hap]
    have hι₀ : IsOrth π P (ι₀ : cone U ⟶ cone U ⊗ Δ[1]) := by
      refine IsOrth.of_comp_left hπ (i := conePoint U) (hπ.isOrth_conePoint _) ?_
      rw [← ι₀_comp]
      exact IsOrth.comp ho hpt
    have hjU : IsOrth π P (coneBase U ▷ (Δ[1] : SSet.{u})) := by
      refine IsOrth.of_comp_left hπ hU ?_
      rw [ι₀_comp]
      exact IsOrth.comp h₀ hι₀
    refine IsOrth.of_comp_right ?_ (hπ.isOrth_ι₁ P)
    rw [← ι₁_comp]
    exact IsOrth.comp (hπ.isOrth_ι₁ _) hjU

/-- The family of cocones given by an edge of the slice under a diagram: it is constant on the
diagram and its component at the vertices is the projection of the edge. -/
theorem exists_comparisonCylinder {hc h : U ⊗ Δ[1] ⟶ C} {c x : C _⦋0⦌}
    (hcx : ι₁ ≫ hc = SSet.const c) (hx : ι₁ ≫ h = SSet.const x) (hp : ι₀ ≫ h = ι₀ ≫ hc)
    (E : Edge (altSlice.coconeVertex hc c hcx) (altSlice.coconeVertexOf h x hp hx)) :
    ∃ P : cone U ⊗ Δ[1] ⟶ C, ι₀ ≫ P = coneDesc hc c hcx ∧
      ι₁ ≫ P = coneDesc h x hx ∧ coneBase U ▷ Δ[1] ≫ P = fst _ _ ≫ ι₀ ≫ hc ∧
      lift (SSet.const (coneTop U)) (𝟙 Δ[1]) ≫ P =
        SSet.yonedaEquiv.symm (E.map (altSlice.forget _)).edge := by
  let p : U ⟶ C := ι₀ ≫ hc
  let G : (U ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := E.edge.1.1
  let v : Δ[1] ⟶ C := E.edge.1.2
  have hG₀ : ι₀ ≫ G = fst _ _ ≫ p := E.edge.2.1
  have hG₁ : ι₁ ≫ G = snd _ _ ≫ v := E.edge.2.2
  have hsrc := E.src_eq
  have htgt := E.tgt_eq
  let sw : (U ⊗ Δ[1]) ⊗ Δ[1] ⟶ (U ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have sq := (IsPushout.of_hasPushout (ι₁ : U ⟶ U ⊗ Δ[1])
    (stdSimplex.isTerminalObj₀.from U)).map (tensorRight (Δ[1] : SSet.{u}))
  obtain ⟨P, hPl, hPr⟩ : ∃ P : cone U ⊗ Δ[1] ⟶ C,
      pushout.inl (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U) ▷ Δ[1] ≫ P = sw ≫ G ∧
      conePoint U ▷ Δ[1] ≫ P = snd _ _ ≫ v := by
    refine ⟨sq.desc (sw ≫ G) (snd _ _ ≫ v) ?_, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
    ext d ⟨k, t⟩
    exact congrArg (fun φ : U ⊗ Δ[1] ⟶ C => φ.app d (k, t)) hG₁
  have hsq := IsPushout.of_hasPushout (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U)
  have hv : ∀ (i : Fin 2) (δ : (Δ[0] : SSet.{u}) ⟶ Δ[1]),
      δ = SSet.const (stdSimplex.obj₀Equiv.symm i) → ∀ d (o : (Δ[0] : SSet.{u}).obj d),
        δ.app d o = endSimplex d i := by
    rintro i _ rfl d o
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have hend : ∀ (i j : Fin 2) (hji : j = i.rev) (ι : cone U ⟶ cone U ⊗ Δ[1])
      (hι : ι = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))) (hh : U ⊗ Δ[1] ⟶ C)
      (y : C _⦋0⦌) (hy : ι₁ ≫ hh = SSet.const y) (hp' : ι₀ ≫ hh = p),
      (altSlice p).δ j E.edge = altSlice.coconeVertexOf hh y hp' hy →
        ι ≫ P = coneDesc hh y hy := by
    intro i j hji ι hι hh y hy hp' e
    have hδ : SSet.stdSimplex.δ j = (SSet.const (stdSimplex.obj₀Equiv.symm i) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
      subst hji
      fin_cases i <;> [exact stdSimplex.δ_one_eq_const; exact stdSimplex.δ_zero_eq_const]
    have e₁ : (U ◁ SSet.stdSimplex.δ j) ▷ Δ[1] ≫ G = fst U Δ[0] ▷ Δ[1] ≫ hh :=
      congrArg (fun s => s.1.1) e
    have e₂ : SSet.stdSimplex.δ j ≫ v = SSet.const y := congrArg (fun s => s.1.2) e
    subst hι
    refine hsq.hom_ext ?_ ?_
    · rw [coneDesc, pushout.inl_desc]
      ext d ⟨k, t⟩
      refine (congrArg (fun φ : (U ⊗ Δ[1]) ⊗ Δ[1] ⟶ C => φ.app d ((k, t), endSimplex d i)) hPl).trans
        ?_
      refine Eq.trans ?_ (congrArg (fun φ : (U ⊗ Δ[0]) ⊗ Δ[1] ⟶ C =>
        φ.app d ((k, SSet.stdSimplex.const 0 0 d), t)) e₁)
      exact congrArg (G.app d) (Prod.ext (Prod.ext rfl (hv i _ hδ d _).symm) rfl)
    · rw [coneDesc, pushout.inr_desc]
      ext d o
      refine (congrArg (fun φ : Δ[0] ⊗ Δ[1] ⟶ C => φ.app d (o, endSimplex d i)) hPr).trans ?_
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ C => φ.app d o) e₂)
      exact congrArg (v.app d) (hv i _ hδ d _).symm
  have hsymm : lift (SSet.const (coneTop U)) (𝟙 Δ[1]) ≫ P = v := by
    ext d t
    refine Eq.trans ?_
      (congrArg (fun φ : Δ[0] ⊗ Δ[1] ⟶ C => φ.app d (SSet.stdSimplex.const 0 0 d, t)) hPr)
    refine congrArg (fun y => P.app d (y, t)) ?_
    exact ((NatTrans.naturality_apply (conePoint U) _ _).symm.trans
      (congrArg ((conePoint U).app d) (SSet.stdSimplex.ext _ _ fun _ => rfl)))
  refine ⟨P, hend 0 1 rfl ι₀ rfl hc c hcx rfl hsrc, hend 1 0 rfl ι₁ rfl h x hx hp htgt, ?_, ?_⟩
  · ext d ⟨k, t⟩
    refine (congrArg (fun φ : (U ⊗ Δ[1]) ⊗ Δ[1] ⟶ C => φ.app d ((k, endSimplex d 0), t)) hPl).trans ?_
    exact congrArg (fun φ : U ⊗ Δ[1] ⟶ C => φ.app d (k, t)) hG₀
  · rw [hsymm]
    exact (Equiv.symm_apply_apply _ _).symm

/-- **Comparison with a colimit cocone.**  A cocone under the diagram of a colimit cocone is
compared with it by a family of cocones that is constant on the diagram; if its component at the
vertices is invertible, the cocone is a colimit cocone. -/
theorem exists_comparison [Quasicategory C] {hc h : U ⊗ Δ[1] ⟶ C} {c x : C _⦋0⦌}
    (hhc : IsColimitCocone hc c) (hcx : ι₁ ≫ hc = SSet.const c) (hx : ι₁ ≫ h = SSet.const x)
    (hp : ι₀ ≫ h = ι₀ ≫ hc) :
    ∃ (P : cone U ⊗ Δ[1] ⟶ C) (v : Edge c x), ι₀ ≫ P = coneDesc hc c hcx ∧
      ι₁ ≫ P = coneDesc h x hx ∧ coneBase U ▷ Δ[1] ≫ P = fst _ _ ≫ ι₀ ≫ hc ∧
      lift (SSet.const (coneTop U)) (𝟙 Δ[1]) ≫ P = SSet.yonedaEquiv.symm v.edge ∧
      (C.IsInvertibleEdge v.edge → IsColimitCocone h x) := by
  have hs := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf hc c rfl hcx).1 hhc
  obtain ⟨E⟩ := hs.nonempty_edge (altSlice.coconeVertexOf h x hp hx)
  obtain ⟨P, hP₀, hP₁, hPb, hPv⟩ := exists_comparisonCylinder hcx hx hp E
  refine ⟨P, (E.map (altSlice.forget _)).ofEq (SSet.yonedaEquiv_const c) (SSet.yonedaEquiv_const x),
    hP₀, hP₁, hPb, hPv, fun hinv => ?_⟩
  obtain ⟨I⟩ := (altSlice.leftFibrations_forget _).isInvertibleEdge_of_map (e := E.edge) hinv
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).2 ?_
  exact E.tgt_eq ▸ IsStronglyInitial.of_invStruct (E.src_eq.symm ▸ hs) I

/-- **Colimit cocones are seen by fat slices.**  A cocone under a diagram with a colimit is a
colimit cocone exactly when the base of its cone is orthogonal to all fat slices. -/
theorem isColimitCocone_iff_forall_isOrth [Quasicategory C] {h : U ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) {hc : U ⊗ Δ[1] ⟶ C} {c : C _⦋0⦌}
    (hhc : IsColimitCocone hc c) (hcx : ι₁ ≫ hc = SSet.const c) (hp : ι₀ ≫ h = ι₀ ≫ hc) :
    IsColimitCocone h x ↔ ∀ z : C _⦋0⦌,
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) (coneDesc h x hx)
        (coneBase U) := by
  refine ⟨fun hh z => isOrth_coneBase h x hh hx z, fun hall => ?_⟩
  obtain ⟨P, v, hP₀, hP₁, hPb, hPv, hinv⟩ := exists_comparison hhc hcx hx hp
  have key : ∀ z : C _⦋0⦌, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm v.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := fun z => hPv ▸
    ((LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_coneBase_iff P _ hPb
      (hP₀ ▸ isOrth_coneBase hc c hhc hcx z)).1 (hP₁ ▸ hall z)
  exact hinv (IsOrth.isInvertibleEdge v (key c) (key x))

end InfinityCat
