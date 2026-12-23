/-
Free modules over a monad.
-/
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowCriterion

/-!
# Free modules

An edge of `N(Δᵒᵖ)` has, out of every object of the action pulled back along a monad, a lift with
degenerate marked entry.  Lifting the edges that forget the mark out of the marked intervals
labelled by the objects of `C` gives sections, which are modules, free on the objects (Lurie,
*Higher algebra*, Proposition 4.2.4.2 and Corollary 4.2.4.8).

## Main results

* `InfinityCat.Monadicity.exists_push_monadAction`: the lifts.
* `InfinityCat.Monadicity.exists_freeModule`: free modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {C : SSet.{u}} {T : (monads C) _⦋0⦌}

/-- A simplex of the horn `Λ[1, 0]` is degenerate at the vertex `0`. -/
theorem horn_one_zero_eq_const {k : SimplexCategory} (a : (Λ[1, 0] : SSet.{u}).obj (op k)) :
    a.1 = (Δ[1] : SSet.{u}).map (SimplexCategory.const k ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  change SSet.stdSimplex.asOrderHom a.1 i = 0
  by_contra h
  have h1 : SSet.stdSimplex.asOrderHom a.1 i = 1 := by
    revert h
    generalize SSet.stdSimplex.asOrderHom a.1 i = j
    fin_cases j <;> simp
  have hne := (mem_horn_iff 0 a.1).1 a.2
  apply hne
  ext j
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  fin_cases j
  · exact Or.inr rfl
  · exact Or.inl ⟨i, h1⟩

/-- Maps out of the horn `Λ[1, 0]` agree when they agree at the vertex. -/
theorem horn_one_zero_hom_ext {X : SSet.{u}} {f g : (Λ[1, 0] : SSet.{u}) ⟶ X}
    (v : (Λ[1, 0] : SSet.{u}) _⦋0⦌) (hv : v.1 = SSet.stdSimplex.obj₀Equiv.symm 0)
    (h : f.app _ v = g.app _ v) : f = g := by
  ext ⟨k⟩ a
  have ha : a = (Λ[1, 0] : SSet.{u}).map (SimplexCategory.const k ⦋0⦌ 0).op v := by
    refine Subtype.ext ((horn_one_zero_eq_const a).trans ?_)
    exact congrArg ((Δ[1] : SSet.{u}).map (SimplexCategory.const k ⦋0⦌ 0).op) hv.symm
  rw [ha]
  exact ((NatTrans.naturality_apply f _ v).trans (congrArg _ h)).trans
    (NatTrans.naturality_apply g _ v).symm

/-- The marked part of a last value moved along an equality is the marked entry. -/
theorem lastValue_snd_eq_markedEntry {k : SimplexCategory}
    (s : RelativeNerveSimplex (evaluationDiagram C) k) {X : SmallDeltaOp.{u}}
    (h : s.chain.obj (Fin.last k.len) = X) : (lastValue s h).2 = markedEntry (k := op k) s := by
  subst h
  exact congrArg Prod.snd (lastValue_rfl s)

/-- An image in the value at the last object has the marked entry as marked part. -/
theorem markedEntry_of_pushLast (b : Δ[1] ⟶ nerve SmallDeltaOp.{u})
    (L : Δ[1] ⟶ evaluationTotal C)
    (hL : L ≫ Export.relativeNerve.proj (evaluationDiagram C) = 𝟙 _ ≫ b) :
    ((pushLast b (𝟙 _) L hL).app (op ⦋1⦌) (topSimplex ⦋1⦌)).2 =
      markedEntry (k := op ⦋1⦌) (L.app (op ⦋1⦌) (topSimplex ⦋1⦌)) := by
  refine (congrArg Prod.snd (pushLast_app b (𝟙 Δ[1]) L hL ⦋1⦌ (topSimplex ⦋1⦌))).trans ?_
  have hid : ∀ (g : lastObj (𝟙 _ ≫ b) (topSimplex ⦋1⦌) ⟶ lastObj b (topSimplex ⦋1⦌)),
      g = eqToHom rfl → ((((evaluationDiagram C).map g).app (op ⦋1⦌))
        ((Family.ofHom L hL).val ⦋1⦌ (topSimplex ⦋1⦌))).2 =
          ((Family.ofHom L hL).val ⦋1⦌ (topSimplex ⦋1⦌)).2 := by
    rintro _ rfl
    exact congrArg (fun φ => (φ.app (op ⦋1⦌) ((Family.ofHom L hL).val ⦋1⦌ (topSimplex ⦋1⦌))).2)
      ((evaluationDiagram C).map_id _)
  refine (hid _ (toLast_eq_eqToHom b _ rfl rfl)).trans ?_
  exact lastValue_snd_eq_markedEntry (simplexAt L (topSimplex ⦋1⦌)) _

/-- Every edge of `N(Δᵒᵖ)` has lifts with degenerate marked entries. -/
theorem exists_push_monadAction (x₀ : (monadAction T) _⦋0⦌) (e : (NDelta.{u} 1) _⦋1⦌)
    (hs : (NDelta.{u} 1).δ 1 e =
      (pullback.snd (evaluationAction C) (monadSection T)).app _ x₀) :
    ∃ a : (monadAction T) _⦋1⦌, (monadAction T).δ 1 a = x₀ ∧
      (pullback.snd (evaluationAction C) (monadSection T)).app _ a = e ∧
      C.IsInvertibleEdge (markedOf a) := by
  let y : (evaluationTotal C) _⦋0⦌ := (pullback.fst (evaluationAction C) (monadSection T)).app _ x₀
  let τ : Δ[1] ⟶ compositionTotal C := SSet.yonedaEquiv.symm ((monadSection T).app _ e)
  let b : Δ[1] ⟶ nerve SmallDeltaOp.{u} := τ ≫ Export.relativeNerve.proj (compositionDiagram C)
  let σ : (Λ[1, 0] : SSet.{u}) ⟶ evaluationTotal C := SSet.const y
  let v : (Λ[1, 0] : SSet.{u}) _⦋0⦌ := ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff]
    intro h
    have h1 := (h ▸ Set.mem_univ (1 : Fin 2) :
      (1 : Fin 2) ∈ Set.range (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.obj₀Equiv.symm 0 :
        (Δ[1] : SSet.{u}) _⦋0⦌)) ∪ {0})
    rcases h1 with ⟨i, hi⟩ | h1
    · exact absurd hi Fin.zero_ne_one
    · exact absurd h1 (Fin.zero_ne_one).symm⟩
  have w : σ ≫ nerveMapNat (forgetMarked C) = (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ τ := by
    refine horn_one_zero_hom_ext v rfl ?_
    refine (congrArg ((evaluationAction C).app (op ⦋0⦌))
      (const_app_vertex (X := (Λ[1, 0] : SSet.{u})) y v)).trans ?_
    refine (congrArg (fun φ : monadAction T ⟶ compositionTotal C => φ.app (op ⦋0⦌) x₀)
      pullback.condition).trans ?_
    refine (congrArg ((monadSection T).app (op ⦋0⦌)) hs.symm).trans ?_
    refine (δ_naturality_apply (monadSection T) 1 e).trans ?_
    exact (yonedaEquiv_symm_app_zero _).symm
  have hσ : σ ≫ Export.relativeNerve.proj (evaluationDiagram C) =
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ b := by
    rw [← nerveMapNat_proj (forgetMarked C), ← Category.assoc, w, Category.assoc]
  have hσ' : σ ≫ Export.relativeNerve.proj (evaluationDiagram C) =
      ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ 𝟙 _) ≫ b := by
    rw [Category.comp_id, hσ]
  let s := pushLast b ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ 𝟙 _) σ hσ'
  let c : C _⦋0⦌ := (s.app _ v).2
  let l : Δ[1] ⟶ (evaluationDiagram C).obj (lastObj b (topSimplex ⦋1⦌)) :=
    lift (pushLast b (𝟙 _) τ (Category.id_comp _).symm) (SSet.const c)
  have hl : (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ l = s := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have hw : (σ ≫ nerveMapNat (forgetMarked C)) ≫
          Export.relativeNerve.proj (compositionDiagram C) =
            ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ 𝟙 _) ≫ b := by
        rw [Category.assoc, nerveMapNat_proj, hσ']
      refine Eq.trans ?_ (pushLast_nerveMapNat (forgetMarked C) b _ σ hσ' hw)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
      simp only [w]
      exact (comp_pushLast b (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι (𝟙 _) τ
        (Category.id_comp _).symm _).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        (comp_const _ _))).trans ?_
      refine horn_one_zero_hom_ext v rfl ?_
      exact const_app_vertex (X := (Λ[1, 0] : SSet.{u})) c v
  obtain ⟨L, hL, hLA, hLα, hLl⟩ := exists_lift_over_last b (forgetMarked C) (𝟙 _)
    (last_mem_of_notMem_horn (n := 1) (i := 0) (by decide)) σ τ (Category.id_comp _).symm hσ' w l
    hl (lift_fst _ _)
  let top : (Δ[1] : SSet.{u}) _⦋1⦌ := topSimplex ⦋1⦌
  obtain ⟨a, ha, haq⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (evaluationAction C) (monadSection T)) (L.app _ top) e (by
      refine (congrArg (fun φ : Δ[1] ⟶ compositionTotal C => φ.app (op ⦋1⦌) top) hLα).trans ?_
      exact SSet.yonedaEquiv.apply_symm_apply ((monadSection T).app (op ⦋1⦌) e))
  refine ⟨a, ?_, haq, ?_⟩
  · refine app_ext_of_isPullback (IsPullback.of_hasPullback (evaluationAction C) (monadSection T))
      ?_ ?_
    · rw [δ_naturality_apply, ha]
      refine (δ_naturality_apply L 1 top).symm.trans ?_
      refine Eq.trans ?_ ((congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ evaluationTotal C =>
        φ.app (op ⦋0⦌) v) hLA).trans (const_app_vertex (X := (Λ[1, 0] : SSet.{u})) y v))
      exact congrArg (L.app (op ⦋0⦌)) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    · rw [δ_naturality_apply, haq, hs]
  · have h := congrArg (fun φ : Δ[1] ⟶ (evaluationDiagram C).obj (lastObj b (topSimplex ⦋1⦌)) =>
      (φ.app (op ⦋1⦌) top).2) hLl
    have e₁ : ((pushLast b (𝟙 Δ[1]) L hL).app (op ⦋1⦌) top).2 =
        markedEntry (k := op ⦋1⦌) (L.app (op ⦋1⦌) top) :=
      markedEntry_of_pushLast b L hL
    rw [markedOf, ha, ← e₁]
    refine (congrArg C.IsInvertibleEdge h).mpr ?_
    exact ⟨(Edge.InvStruct.invStructId c).ofEq
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => C.map g.op c) (Subsingleton.elim _ _))⟩

variable [Quasicategory C]

/-- Free modules exist, with the universal property of the free one and free for the action. -/
theorem exists_freeModule (T : (monads C) _⦋0⦌) (x : C _⦋0⦌) :
    ∃ (m : (monadModules C T) _⦋0⦌) (η : Edge x ((monadModulesForget C T).app _ m))
      (η₁ : Edge x (moduleInnerObject T m)),
      IsUniversalArrow (monadModulesForget C T) η ∧
      Nonempty (Edge.CompStruct η₁ (moduleLast T m) η) ∧
      IsIso (Truncated.HomotopyCategory.homMk (η₁.map (monadEndofunctor C T)).toTruncated ≫
        Truncated.HomotopyCategory.homMk (moduleAction T m).toTruncated) := by
  let q := pullback.snd (evaluationAction C) (monadSection T)
  let a₀ : NDelta.{u} 1 ⊗ C ⟶ monadAction T :=
    chartVertex (monadChart T) topOp (snd _ _ ≫ 𝟙 C)
  have hpush : ∀ k : (NDelta.{u} 1 ⊗ C : SSet.{u}) _⦋0⦌, ∃ e : (monadAction T) _⦋1⦌,
      (monadAction T).δ 1 e = a₀.app _ k ∧
      q.app _ e = transportValue (homotopyAt (Z := C) skipTop) k ∧
      C.IsInvertibleEdge (markedOf e) := fun k => exists_push_monadAction _ _ (by
    refine (δ_one_component (homotopyAt (Z := C) skipTop) k).trans ?_
    refine (congrArg (fun φ : NDelta.{u} 1 ⊗ C ⟶ NDelta.{u} 1 => φ.app (op ⦋0⦌) k)
      (ι₀_homotopyAt (Z := C) skipTop)).trans ?_
    exact (congrArg (fun φ : NDelta.{u} 1 ⊗ C ⟶ NDelta.{u} 1 => φ.app (op ⦋0⦌) k)
      (chartVertex_comp (isPullback_monadChart T) topOp (snd _ _ ≫ 𝟙 C))).symm)
  choose e he₁ he₂ he₃ using hpush
  have hinert : ∀ k, NDelta.IsInertEdge (q.app _ (e k)) := fun k =>
    (congrArg NDelta.IsInertEdge (he₂ k)).mpr (isInertEdge_homotopyAt_skipTop k)
  obtain ⟨P⟩ := exists_freeSection (isPullback_monadChart T) fun k =>
    ⟨e k, he₁ k, he₂ k, isCoCartesianEdge_of_markedOf _ (hinert k) (he₃ k)⟩
  have hG : ∀ k, C.IsInvertibleEdge (markedOf (transportValue P.transport.map k)) := fun k => by
    have hq : q.app _ (transportValue P.transport.map k) =
        transportValue (homotopyAt (Z := C) skipTop) k :=
      (component_comp P.transport.map q k).symm.trans
        (congrArg (fun h : (NDelta.{u} 1 ⊗ C) ⊗ Δ[1] ⟶ NDelta.{u} 1 => transportValue h k)
          P.transport_comp)
    refine isInvertibleEdge_markedOf_of_lift _ (e k) (P.isCoCartesianEdge_transport k)
      ?_ ((he₂ k).trans hq.symm) ((congrArg NDelta.IsInertEdge hq).mpr
        (isInertEdge_homotopyAt_skipTop k)) (he₃ k)
    exact (he₁ k).trans ((δ_one_component P.transport.map k).trans
      (congrArg (fun φ : NDelta.{u} 1 ⊗ C ⟶ monadAction T => φ.app (op ⦋0⦌) k)
        P.transport.src)).symm
  have hM : P.sections ≫ q = fst _ _ := free_comp P.transport P.transport_comp
  obtain ⟨g, hg⟩ := exists_hom_monadModules P.sections hM fun c d hd =>
    (isInvertibleEdge_transportValue_iff P.transport P.transport_comp c hd (hG _)).2 (hG _)
  have hU : P.underlying = g ≫ monadModulesForget C T := by
    refine eq_of_chartVertex_eq (isPullback_monadChart T) ?_
    rw [← P.moveTo_sections, ← hg, moveTo_whiskerLeft, moveTo_pointOp_modulesSection,
      whiskerLeft_chartVertex]
  let unit : FamilyArrow (𝟙 C) (g ≫ monadModulesForget C T) := P.unit.copy rfl hU
  let G : FamilyArrow (chartVertex (monadChart T) topOp (snd _ _ ≫ 𝟙 C))
      (NDelta.{u} 1 ◁ g ≫ modulesSection T) := P.transport.copy rfl hg.symm
  have hGu : IsUnit (monadChart T) G unit := P.isUnit.congr G unit rfl rfl
  have hT : IsTransport (monadChart T) (NDelta.{u} 1 ◁ g ≫ modulesSection T) unit G :=
    isTransport_of_isUnit (isPullback_monadChart T) G P.transport_comp hGu (by
      rw [moveTo_whiskerLeft, moveTo_pointOp_modulesSection, whiskerLeft_chartVertex])
  let η : Edge x ((monadModulesForget C T).app _ (g.app _ x)) :=
    Edge.mk (transportValue unit.map x)
      ((δ_one_component unit.map x).trans
        (congrArg (fun φ : C ⟶ C => φ.app (op ⦋0⦌) x) unit.src))
      ((δ_zero_component unit.map x).trans
        (congrArg (fun φ : C ⟶ C => φ.app (op ⦋0⦌) x) unit.tgt))
  obtain ⟨η₁, c, ⟨hc⟩, hc', e'⟩ := exists_factor_of_isTransport g unit G hT x (η₀ := η) rfl
  have hiso : IsIso (Truncated.HomotopyCategory.homMk (η₁.map (monadEndofunctor C T)).toTruncated ≫
      Truncated.HomotopyCategory.homMk (moduleAction T (g.app _ x)).toTruncated) := by
    rw [e']
    exact (isInvertibleEdge_iff_isIso_homMk c).1 (hc' ▸ hG (pointVertex, x))
  exact ⟨g.app _ x, η, η₁, isUniversalArrow_monadModulesForget η η₁ hc hiso, ⟨hc⟩, hiso⟩

end

end InfinityCat.Monadicity
