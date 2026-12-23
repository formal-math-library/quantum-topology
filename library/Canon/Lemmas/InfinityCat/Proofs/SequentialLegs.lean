import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Chain
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Canon.Lemmas.InfinityCat.WeakPushout

/-!
# Legs of colimits of sequences

The legs of the colimit of a sequence of invertible morphisms are invertible.  So if a sequence
is the even part of a diagram whose odd part is a sequence of invertible morphisms, its first leg
is the first morphism of the diagram followed by an invertible morphism (Lurie, *Higher topos
theory*, Proposition 4.3.1.12 and Proposition 4.1.1.8).

## Main results

* `InfinityCat.isIso_homMk_leg_of_invertible`: invertible sequences have invertible legs.
* `InfinityCat.exists_isIso_legs`: two colimits of one diagram, with their legs.
* `InfinityCat.exists_isIso_evens_leg`: the first leg of the even part.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls component)
open SSet.Truncated (HomotopyCategory)

variable {E : SSet.{u}}

/-- A simplex of the nerve of the natural numbers is determined by its vertices. -/
theorem natNerve_ext {d : SimplexCategoryᵒᵖ} {s t : natNerve.{u}.obj d}
    (h : ∀ i, s.obj i = t.obj i) : s = t :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The edge between two numbers. -/
def natEdge {i j : ℕ} (h : i ≤ j) : Edge (natVertex.{u} i) (natVertex j) :=
  Edge.mk (natArrow h) (natNerve_ext fun l => by fin_cases l; rfl)
    (natNerve_ext fun l => by fin_cases l; rfl)

/-- The triangle of three numbers. -/
def natCompStruct {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    Edge.CompStruct (natEdge.{u} h) (natEdge h') (natEdge (h.trans h')) :=
  Edge.CompStruct.mk
    (ComposableArrows.mk₂ (homOfLE (show (⟨i⟩ : ULift.{u} ℕ) ≤ ⟨j⟩ from h))
      (homOfLE (show (⟨j⟩ : ULift.{u} ℕ) ≤ ⟨k⟩ from h')))
    (natNerve_ext fun l => by fin_cases l <;> rfl) (natNerve_ext fun l => by fin_cases l <;> rfl)
    (natNerve_ext fun l => by fin_cases l <;> rfl)

/-- The deformation of the natural numbers that starts at zero and ends at the identity. -/
def natContraction : natNerve.{u} ⊗ Δ[1] ⟶ natNerve.{u} where
  app d := ↾fun p => Monotone.functor
    (f := fun j => if stdSimplex.asOrderHom p.2 j = 0 then (⟨0⟩ : ULift.{u} ℕ) else p.1.obj j)
    fun i j hij => by
      change (if SSet.stdSimplex.asOrderHom p.2 i = 0 then (⟨0⟩ : ULift.{u} ℕ) else p.1.obj i) ≤
        if SSet.stdSimplex.asOrderHom p.2 j = 0 then (⟨0⟩ : ULift.{u} ℕ) else p.1.obj j
      by_cases hi : SSet.stdSimplex.asOrderHom p.2 i = 0
      · rw [if_pos hi]
        exact Nat.zero_le _
      · have hj : SSet.stdSimplex.asOrderHom p.2 j ≠ 0 := fun h0 => hi (le_antisymm
          (((SSet.stdSimplex.asOrderHom p.2).monotone hij).trans h0.le) (Fin.zero_le _))
        rw [if_neg hi, if_neg hj]
        exact leOfHom (X := ULift.{u} ℕ) (p.1.map (homOfLE hij))
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun p => natNerve_ext fun l => ?_
    rfl

/-- The values of the deformation. -/
theorem natContraction_app_obj {d : SimplexCategoryᵒᵖ} (p : (natNerve.{u} ⊗ Δ[1]).obj d)
    (j : Fin (d.unop.len + 1)) : (natContraction.app d p).obj j =
      if SSet.stdSimplex.asOrderHom p.2 j = 0 then (⟨0⟩ : ULift.{u} ℕ) else p.1.obj j :=
  rfl

/-- The deformation starts at zero. -/
theorem ι₀_natContraction :
    ι₀ ≫ natContraction.{u} = SSet.const (natVertex 0) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => natNerve_ext fun l => ?_)
  exact (natContraction_app_obj ((ι₀ : natNerve.{u} ⟶ natNerve ⊗ Δ[1]).app d p) l).trans
    (if_pos rfl)

/-- The deformation ends at the identity. -/
theorem ι₁_natContraction : ι₁ ≫ natContraction.{u} = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => natNerve_ext fun l => ?_)
  exact (natContraction_app_obj ((ι₁ : natNerve.{u} ⟶ natNerve ⊗ Δ[1]).app d p) l).trans
    (if_neg Fin.zero_ne_one.symm)

/-- The component of the deformation at a number is the arrow from zero. -/
theorem natContraction_component (k : natNerve.{u} _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ natContraction) =
      natArrow (Nat.zero_le (k.obj 0).down) := by
  refine natNerve_ext fun l => ?_
  refine (natContraction_app_obj ((lift (SSet.const k) (𝟙 Δ[1])).app _
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))) l).trans ?_
  fin_cases l
  · exact if_pos rfl
  · exact if_neg Fin.zero_ne_one.symm

variable [Quasicategory E]

omit [Quasicategory E] in
/-- A sequence of invertible morphisms has invertible composites from zero. -/
theorem isIso_homMk_natEdge_map (d : natNerve.{u} ⟶ E)
    (hd : ∀ n, IsIso (HomotopyCategory.homMk ((natEdge (Nat.le_succ n)).map d).toTruncated))
    (n : ℕ) : IsIso (HomotopyCategory.homMk ((natEdge (Nat.zero_le n)).map d).toTruncated) := by
  induction n with
  | zero =>
    have e : (natEdge (Nat.zero_le 0)).map d = (Edge.id (natVertex.{u} 0)).map d := by
      refine Edge.ext (congrArg (d.app _) (natNerve_ext fun l => ?_))
      fin_cases l <;> rfl
    rw [e, Edge.map_id]
    exact ((HomotopyCategory.homMk_id _).symm ▸ inferInstance)
  | succ n ih =>
    have e := HomotopyCategory.homMk_comp_homMk
      ((natCompStruct (Nat.zero_le n) (Nat.le_succ n)).map d).toTruncated
    have := hd n
    rw [← e]
    infer_instance

variable {h : natNerve.{u} ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌}

/-- **The legs of the colimit of a sequence of invertible morphisms are invertible.** -/
theorem isIso_homMk_leg_of_invertible {d : natNerve.{u} ⟶ E}
    (hd : ∀ n, IsIso (HomotopyCategory.homMk ((natEdge (Nat.le_succ n)).map d).toTruncated))
    (hh : IsColimitCocone h x) (h₀ : ι₀ ≫ h = d) (h₁ : ι₁ ≫ h = SSet.const x) :
    IsIso (HomotopyCategory.homMk ((component h h₀ h₁ (natVertex 0)).ofEq rfl
      (const_app_vertex x _)).toTruncated) := by
  let d₀ : E _⦋0⦌ := d.app _ (natVertex 0)
  let l : Edge d₀ x := (component h h₀ h₁ (natVertex 0)).ofEq rfl (const_app_vertex x _)
  let T : natNerve.{u} ⊗ Δ[1] ⟶ E := natContraction ≫ d
  have T₀ : ι₀ ≫ T = SSet.const d₀ := by rw [← Category.assoc, ι₀_natContraction, const_comp]
  have T₁ : ι₁ ≫ T = d := by rw [← Category.assoc, ι₁_natContraction, Category.id_comp]
  have hk : ∀ k : natNerve.{u} _⦋0⦌, natVertex (k.obj 0).down = k := fun k =>
    natNerve_ext fun l => by fin_cases l; rfl
  have hTedge : ∀ k, (component T T₀ T₁ k).edge = ((natEdge (Nat.zero_le (k.obj 0).down)).map d).edge := by
    intro k
    refine (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans ?_
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (d.app _) (natContraction_component k)
  have hT : IsIso (cls T T₀ T₁) := by
    refine MapEdge.isIso_cls T T₀ T₁ ((MapEdge.isInvertibleTransformation_iff T T₀ T₁).2 fun k => ?_)
    have := isIso_homMk_natEdge_map d hd (k.obj 0).down
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk
      ((natEdge (Nat.zero_le (k.obj 0).down)).map d) this
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (SSet.isInvertibleEdge_of_left_right _ (I.ofEq (hTedge k).symm).homInvId
        (I.ofEq (hTedge k).symm).invHomId)
  obtain ⟨T', T'₀, T'₁, hT'⟩ := MapEdge.exists_cls_eq (inv (cls T T₀ T₁))
  obtain ⟨r, hr⟩ := hh.exists_cls_comp_constCls_eq h₀ h₁ (cls T' T'₀ T'₁)
  have hleg : HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk r.toTruncated = 𝟙 _ := by
    let P : Edge d₀ d₀ := (component T' T'₀ T'₁ (natVertex 0)).ofEq rfl (const_app_vertex d₀ _)
    refine (homMk_leg_comp h h₀ h₁ T' T'₀ T'₁ hr (natVertex 0) P rfl).trans ?_
    have hc : cls T T₀ T₁ ≫ cls T' T'₀ T'₁ =
        cls (fst natNerve Δ[1] ≫ SSet.const d₀) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) := by
      rw [hT', IsIso.hom_inv_id, MapEdge.cls_fst]
    obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hc
    obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := T₀) (a₁ := T₁) (b₀ := T'₀)
      (b₁ := T'₁) (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) s₂ s₀ s₁ (natVertex 0)
    have hcomp := HomotopyCategory.homMk_comp_homMk (s.ofEq (f₀₁ := Edge.id d₀) (f₁₂ := P)
      (f₀₂ := Edge.id d₀) ((hTedge _).trans ?_) rfl ?_).toTruncated
    · replace hcomp := (congrArg₂ (· ≫ ·) (HomotopyCategory.homMk_id _).symm rfl).trans
        (hcomp.trans (HomotopyCategory.homMk_id _))
      exact (Category.id_comp _).symm.trans hcomp
    · refine Eq.trans (congrArg (d.app _) (natNerve_ext fun l => ?_))
        (congrArg Edge.edge (Edge.map_id (natVertex.{u} 0) d))
      fin_cases l <;> rfl
    · exact (component_fst_comp _ _).trans (congrArg (fun z => (Edge.id z).edge)
        (const_app_vertex d₀ _))
  refine ⟨HomotopyCategory.homMk r.toTruncated, hleg, ?_⟩
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk l.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff r l e).2 he.symm
  have key : cls T T₀ T₁ ≫ cls h h₀ h₁ = constCls _ l := by
    have hsq := MapEdge.cls_square ((natContraction ▷ Δ[1]) ≫ h) T h (constEdge _ l)
      (fst _ _ ≫ SSet.const x) T₀ T₁ h₀ h₁ (ι₀_constEdge l) (ι₁_constEdge l)
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      (by rw [ι₀_comp_assoc, h₀])
      (by rw [← comp_whiskerRight_assoc, ι₁_natContraction, id_whiskerRight, Category.id_comp])
      (by
        have e' : (SSet.const (natVertex.{u} 0) : natNerve.{u} ⟶ natNerve) ▷ Δ[1] =
            snd _ Δ[1] ≫ lift (SSet.const (natVertex 0)) (𝟙 Δ[1]) := by ext : 1 <;> simp
        rw [← comp_whiskerRight_assoc, ι₀_natContraction, e', Category.assoc, constEdge]
        exact congrArg (snd _ Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _).symm)
      (by rw [ι₁_comp_assoc, h₁, comp_const, comp_const])
    rwa [MapEdge.cls_fst, Category.comp_id] at hsq
  refine he.symm.trans ((hh.homMk_eq_of_cls_comp_eq h₀ h₁ e (Edge.id x) ?_).trans
    (HomotopyCategory.homMk_id _))
  rw [constCls_id, Category.comp_id, ← constCls_comp s, ← Category.assoc, hr, hT', ← key,
    IsIso.inv_hom_id_assoc]

/-- **Two colimits of one diagram** are joined by an invertible morphism compatible with the
legs. -/
theorem exists_isIso_legs {K : SSet.{u}} {φ : K ⟶ E} {k k' : K ⊗ Δ[1] ⟶ E} {y y' : E _⦋0⦌}
    (hk : IsColimitCocone k y) (k₀ : ι₀ ≫ k = φ) (k₁ : ι₁ ≫ k = SSet.const y)
    (hk' : IsColimitCocone k' y') (k'₀ : ι₀ ≫ k' = φ) (k'₁ : ι₁ ≫ k' = SSet.const y') :
    ∃ t : HomotopyCategory.mk (V := (truncation 2).obj E) y ⟶ HomotopyCategory.mk y',
      IsIso t ∧ ∀ v, HomotopyCategory.homMk
          ((component k k₀ k₁ v).ofEq rfl (const_app_vertex y v)).toTruncated ≫ t =
        HomotopyCategory.homMk
          ((component k' k'₀ k'₁ v).ofEq rfl (const_app_vertex y' v)).toTruncated := by
  obtain ⟨a, ha⟩ := hk.exists_cls_comp_constCls_eq k₀ k₁ (cls k' k'₀ k'₁)
  obtain ⟨a', ha'⟩ := hk'.exists_cls_comp_constCls_eq k'₀ k'₁ (cls k k₀ k₁)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk a'.toTruncated)
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a'.toTruncated ≫ HomotopyCategory.homMk a.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a a' e).2 he.symm
  obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff a' a e').2 he'.symm
  refine ⟨HomotopyCategory.homMk a.toTruncated, ⟨HomotopyCategory.homMk a'.toTruncated, ?_, ?_⟩,
    fun v => homMk_leg_comp k k₀ k₁ k' k'₀ k'₁ ha v _ rfl⟩
  · refine he.symm.trans ((hk.homMk_eq_of_cls_comp_eq k₀ k₁ e (Edge.id y) ?_).trans
      (HomotopyCategory.homMk_id _))
    rw [constCls_id, Category.comp_id, ← constCls_comp s, ← Category.assoc, ha, ha']
  · refine he'.symm.trans ((hk'.homMk_eq_of_cls_comp_eq k'₀ k'₁ e' (Edge.id y') ?_).trans
      (HomotopyCategory.homMk_id _))
    rw [constCls_id, Category.comp_id, ← constCls_comp s', ← Category.assoc, ha', ha]

/-- **The first leg of the even part.**  If the odd part of a diagram on the natural numbers is a
sequence of invertible morphisms, the first leg of the colimit of its even part is its first
morphism followed by an invertible one. -/
theorem exists_isIso_evens_leg (hE : HasColimitsOfShape natNerve.{u} E) (b : natNerve.{u} ⟶ E)
    (hb : ∀ n, IsIso (HomotopyCategory.homMk
      ((natEdge (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)).map b).toTruncated))
    (hh : IsColimitCocone h x) (h₀ : ι₀ ≫ h = nerveMap evens ≫ b) (h₁ : ι₁ ≫ h = SSet.const x) :
    ∃ w : HomotopyCategory.mk (V := (truncation 2).obj E) (b.app _ (natVertex 1)) ⟶
        HomotopyCategory.mk x, IsIso w ∧
      HomotopyCategory.homMk ((component h h₀ h₁ (natVertex 0)).ofEq
          (congrArg (b.app _) (natNerve_ext fun l => by fin_cases l; rfl :
            (nerveMap evens).app _ (natVertex 0) = natVertex 0))
          (const_app_vertex x _)).toTruncated =
        HomotopyCategory.homMk ((natEdge (Nat.zero_le 1)).map b).toTruncated ≫ w := by
  obtain ⟨k, y, k₀, hk⟩ := hE b
  obtain ⟨k₁, -⟩ := id hk
  have ev : IsColimitCocone (nerveMap evens ▷ Δ[1] ≫ k) y :=
    (IsCofinal.isColimitCocone_precomp_iff isCofinal_evens k₁).2 hk
  have od : IsColimitCocone (nerveMap odds ▷ Δ[1] ≫ k) y :=
    (IsCofinal.isColimitCocone_precomp_iff isCofinal_odds k₁).2 hk
  have o₀ : ι₀ ≫ nerveMap odds ▷ Δ[1] ≫ k = nerveMap odds ≫ b := by rw [ι₀_comp_assoc, k₀]
  have o₁ : ι₁ ≫ nerveMap odds ▷ Δ[1] ≫ k = SSet.const y := by
    rw [ι₁_comp_assoc, k₁, comp_const]
  have e₀ : ι₀ ≫ nerveMap evens ▷ Δ[1] ≫ k = nerveMap evens ≫ b := by rw [ι₀_comp_assoc, k₀]
  have e₁ : ι₁ ≫ nerveMap evens ▷ Δ[1] ≫ k = SSet.const y := by
    rw [ι₁_comp_assoc, k₁, comp_const]
  let v₁ : Edge (b.app _ (natVertex 1)) y :=
    (component k k₀ k₁ (natVertex 1)).ofEq rfl (const_app_vertex y _)
  let v₀ : Edge (b.app _ (natVertex 0)) y :=
    (component k k₀ k₁ (natVertex 0)).ofEq rfl (const_app_vertex y _)
  have hres : ∀ (g : natNerve.{u} ⟶ natNerve) (v : natNerve.{u} _⦋0⦌) (j : ℕ),
      g.app _ v = natVertex j →
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ g ▷ Δ[1] ≫ k) =
        SSet.yonedaEquiv (lift (SSet.const (natVertex j)) (𝟙 Δ[1]) ≫ k) := fun g v j hg => by
    rw [← Category.assoc, lift_whiskerRight, const_comp, hg]
  have hv₁ : IsIso (HomotopyCategory.homMk v₁.toTruncated) := by
    have h' := isIso_homMk_leg_of_invertible (d := nerveMap odds ≫ b) (fun n => by
      have e : ((natEdge (Nat.le_succ n)).map (nerveMap odds ≫ b)).edge =
          ((natEdge (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)).map b).edge :=
        congrArg (b.app _) (natNerve_ext fun l => by fin_cases l <;> rfl)
      obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ (hb n)
      exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
        (SSet.isInvertibleEdge_of_left_right _ (I.ofEq e.symm).homInvId
          (I.ofEq e.symm).invHomId)) od o₀ o₁
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ h'
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1 (SSet.isInvertibleEdge_of_left_right _
      (I.ofEq (hom' := v₁) (hres (nerveMap odds) (natVertex 0) 1
        (natNerve_ext fun l => by fin_cases l; rfl))).homInvId
      (I.ofEq (hom' := v₁) (hres (nerveMap odds) (natVertex 0) 1
        (natNerve_ext fun l => by fin_cases l; rfl))).invHomId)
  obtain ⟨t, ht, hleg⟩ := exists_isIso_legs ev e₀ e₁ hh h₀ h₁
  refine ⟨HomotopyCategory.homMk v₁.toTruncated ≫ t, inferInstance, ?_⟩
  have n01 := homMk_comp_of_component_square k k₀ k₁ (natEdge.{u} (Nat.zero_le 1))
  rw [← Category.assoc, n01]
  have cast : ∀ {a a' : E _⦋0⦌} (_ : a = a') {f : Edge a y} {g : Edge a x} {f' : Edge a' y}
      {g' : Edge a' x}, f.edge = f'.edge → g.edge = g'.edge →
      HomotopyCategory.homMk f.toTruncated ≫ t = HomotopyCategory.homMk g.toTruncated →
        HomotopyCategory.homMk g'.toTruncated = HomotopyCategory.homMk f'.toTruncated ≫ t := by
    rintro a _ rfl f g f' g' hf hg h
    obtain rfl := Edge.ext hf
    obtain rfl := Edge.ext hg
    exact h.symm
  exact cast (congrArg (b.app _) (natNerve_ext fun l => by fin_cases l; rfl :
      (nerveMap evens).app _ (natVertex 0) = natVertex 0))
    (f := (component (nerveMap evens ▷ Δ[1] ≫ k) e₀ e₁ (natVertex 0)).ofEq rfl
      (const_app_vertex y _))
    (g := (component h h₀ h₁ (natVertex 0)).ofEq rfl (const_app_vertex x _))
    (hres (nerveMap evens) (natVertex 0) 0 (natNerve_ext fun l => by fin_cases l; rfl)) rfl
    (hleg (natVertex 0))

end InfinityCat
