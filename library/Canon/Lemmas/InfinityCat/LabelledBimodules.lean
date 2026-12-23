import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory.OverAlgebra
import Canon.Lemmas.InfinityCat.DisjointCopies
import Canon.Lemmas.InfinityCat.LabelledWords
import Canon.Lemmas.SSet.ArrowVertex

/-!
# Bimodules among labelled words

For a preorder `L`, a label `a` makes an algebra in each algebra colour of the labelled words
over `BM^⊗`, and for labels `a, b, m` with `a ≤ m` and `b ≤ m` the label `m` is a right
`b`-module among the left `a`-modules: `SSet.LabelledBimodules.nonempty_of_le`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.LabelledBimodules

variable {L : Type} [Preorder L]

/-- Products of inert maps are inert. -/
theorem inert_prAss {x x' y y' : LM} (α : x ⟶ x') (β : y ⟶ y')
    (hα : FinPointed.inert α.toAss.toFinPointed) (hβ : FinPointed.inert β.toAss.toFinPointed) :
    FinPointed.inert (BM.prAss α β).toFinPointed := by
  have hpre : ∀ {z z' : LM} (γ : z ⟶ z'), FinPointed.inert γ.toAss.toFinPointed →
      ∀ t' : Fin z'.n, ∃ t, γ.toAss.toFun t = some t' ∧
        (∀ o, γ.toAss.toFun o = some t' → o = t) ∧ (z'.col t' = .m → z.col t = .m) := by
    intro z z' γ hγ t'
    obtain ⟨o, ho, hu⟩ := hγ t'
    change Option (Fin z.n) at o
    cases o with
    | none => cases γ.toAss.toFinPointed.hom.map_point.symm.trans ho
    | some t =>
      refine ⟨t, ho, fun o h => Option.some_injective _ (hu (some o) h), fun hm => ?_⟩
      have hfib : γ.toAss.fibre t' = [t] :=
        BMInert.eq_singleton_of_nodup (γ.toAss.nodup _) t fun s =>
          ⟨fun hs => Option.some_injective _ (hu (some s) ((γ.toAss.mem_fibre s _).1 hs)),
            fun hs => hs ▸ (γ.toAss.mem_fibre t _).2 ho⟩
      obtain ⟨c, hc⟩ := γ.coloring t'
      rw [hfib, hm] at hc
      cases c with
      | zero => simpa using hc
      | succ c => exact absurd (congrArg List.length hc) (by simp)
  intro k'
  obtain ⟨i, hi, hiu, hic⟩ := hpre α hα (BM.prPoint k').1
  obtain ⟨j, hj, hju, hjc⟩ := hpre β hβ (BM.prPoint k').2
  obtain ⟨k, hk⟩ : ∃ k, BM.prIndex x y (i, j) = some k := by
    cases h : BM.prIndex x y (i, j) with
    | none =>
      exact absurd ((DisjointCopies.mem_prSupport_iff _).2
        (((DisjointCopies.mem_prSupport_iff _).1 (List.get_mem (BM.prSupport x' y') k')).imp
          hic hjc)) (List.finIdxOf?_eq_none_iff.1 h)
    | some k => exact ⟨k, rfl⟩
  have hkp : BM.prPoint k = (i, j) := (DisjointCopies.prIndex_eq_some_iff _ _).1 hk
  refine ⟨some k, ?_, ?_⟩
  · change BM.prFun α β k = some k'
    rw [BM.prFun, hkp, hi, Option.bind_some, hj, Option.bind_some]
    exact (DisjointCopies.prIndex_eq_some_iff _ _).2 rfl
  · rintro (_ | k₂) ho'
    · cases (BM.prAss α β).toFinPointed.hom.map_point.symm.trans ho'
    · change BM.prFun α β k₂ = some k' at ho'
      simp only [BM.prFun, Option.bind_eq_some_iff, DisjointCopies.prIndex_eq_some_iff] at ho'
      obtain ⟨i₂, h1, j₂, h2, h3⟩ := ho'
      have h4 : BM.prPoint k₂ = BM.prPoint k := by
        rw [hkp]
        exact Prod.ext (hiu _ (h1.trans (by rw [h3]))) (hju _ (h2.trans (by rw [h3])))
      have h5 := (DisjointCopies.prIndex_eq_some_iff (BM.prPoint k) k₂).2 h4
      rw [(DisjointCopies.prIndex_eq_some_iff (BM.prPoint k) k).2 rfl] at h5
      exact congrArg some (Option.some_injective _ h5).symm

/-- An edge of `LM^⊗ × RM^⊗` with two inert components goes to a map over an inert one. -/
theorem inert_bmProj_prNerveMap (p : (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}) _⦋1⦌)
    (h1 : FinPointed.inert (lmProj.app _ p.1).down.hom)
    (h2 : FinPointed.inert (rmProj.app _ p.2).down.hom) :
    FinPointed.inert (bmProj.app _ (prNerveMap.app _ p)).down.hom :=
  inert_prAss _ _ h1 h2

/-- Edges of labelled words have growing labels. -/
theorem exists_le_of_edge (F : (LabelledWord.total.{u} L) _⦋1⦌)
    (i : Fin (((LabelledWord.over L).app _ F).down.obj 0).n)
    (j : Fin (((LabelledWord.over L).app _ F).down.obj 1).n)
    (h : (((LabelledWord.over L).app _ F).down.map' 0 1).toAss.toFun i = some j) :
    ∃ x y, LabelledWord.vertexLab ((LabelledWord.total.{u} L).δ 1 F) i.1 = some x ∧
      LabelledWord.vertexLab ((LabelledWord.total.{u} L).δ 0 F) j.1 = some y ∧ x ≤ y :=
  ⟨_, _, LabelledWord.labNat_val (F.down.obj 0) i, LabelledWord.labNat_val (F.down.obj 1) j,
    (F.down.map' 0 1).2 i j h⟩

/-! ### Algebras -/

/-- The algebra of a label in an algebra colour, as a map. -/
def algebraMap (c : Fin 2) (a : L) : assNerve.{u} ⟶ LabelledWord.total.{u} L :=
  bmAlgColour c ≫ LabelledWord.byColour (le_refl a) (le_refl a)

/-- The algebra of a label lies over its colour. -/
theorem algebraMap_over (c : Fin 2) (a : L) :
    algebraMap.{u} c a ≫ LabelledWord.over L = bmAlgColour c := by
  rw [algebraMap, Category.assoc, LabelledWord.byColour_over, Category.comp_id]

/-- The algebra of a label sends inert edges to inert edges. -/
theorem isInertOver_algebraMap (c : Fin 2) (a : L) (e : assNerve.{u} _⦋1⦌)
    (he : IsInertOver assProj e) :
    IsInertOver (LabelledWord.over L ≫ bmProj) ((algebraMap c a).app _ e) :=
  LabelledWord.isInertOver_byColour _ _ _ he.1

/-- The map of the vertex of a map over `S` is that map. -/
theorem toHom_ofHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    relativeFunctorSpace.toHom (yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
      rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
        ← curry_natural_right, Category.assoc, hF]) : Δ[0] ⟶ relativeFunctorSpace f q)) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The algebra of a label. -/
def algebra (c : Fin 2) (a : L) :
    (bmSideAlgebras (LabelledWord.over.{u} L) c : SSet.{u}) _⦋0⦌ :=
  ⟨yonedaEquiv (pullback.lift (curry (fst assNerve.{u} Δ[0] ≫ algebraMap c a)) (𝟙 _) (by
      rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
        ← curry_natural_right, Category.assoc, algebraMap_over])),
    SSet.ArrowVertex.mem_largestWith_zero.2 fun e he => by
      rw [toHom_ofHom _ (algebraMap_over c a)]
      exact isInertOver_algebraMap c a e he⟩

/-- The functor of the algebra of a label. -/
theorem toHom_algebra (c : Fin 2) (a : L) :
    relativeFunctorSpace.toHom ((bmSideAlgebras (LabelledWord.over.{u} L) c).ι.app _
      (algebra c a)) = algebraMap c a :=
  toHom_ofHom _ (algebraMap_over c a)

/-! ### The left modules and their section -/

variable {a b m : L} (ha : a ≤ m) (hb : b ≤ m)

/-- The section restricts to the algebra of `a` on the colour `a₋`. -/
theorem minus_byColour : bmAlgColour.{u} 0 ≫ LabelledWord.byColour ha hb = algebraMap 0 a := by
  refine LabelledWord.hom_ext ?_ fun x => ?_
  · rw [algebraMap_over, Category.assoc, LabelledWord.byColour_over, Category.comp_id]
  · exact congrArg LabelledWord.labNat (LabelledWord.ext_labNat rfl (congrArg LabelledWord.labNat
      (show (⟨_, _⟩ : LabelledWord L) = ⟨_, _⟩ from congrArg _ (funext fun _ => rfl))))

/-- The section restricts to the algebra of `b` on the colour `a₊`. -/
theorem plus_byColour : bmAlgColour.{u} 1 ≫ LabelledWord.byColour ha hb = algebraMap 1 b := by
  refine LabelledWord.hom_ext ?_ fun x => ?_
  · rw [algebraMap_over, Category.assoc, LabelledWord.byColour_over, Category.comp_id]
  · exact congrArg LabelledWord.labNat (LabelledWord.ext_labNat rfl (congrArg LabelledWord.labNat
      (show (⟨_, _⟩ : LabelledWord L) = ⟨_, _⟩ from congrArg _ (funext fun _ => rfl))))

/-- The left modules `Pr(-, X)` labelled by colours preserve inert edges. -/
theorem range_modules :
    Subcomplex.range (pullback.lift (curry (prNerveMap ≫ LabelledWord.byColour ha hb)) (𝟙 _) (by
      rw [← curry_natural_right, Category.assoc, LabelledWord.byColour_over, Category.comp_id,
        Category.id_comp]) : rmNerve.{u} ⟶ leftModuleFamily (LabelledWord.over.{u} L)) ≤
      relativeLeftModuleOperad (LabelledWord.over.{u} L) :=
  OverAlgebra.range_le_largestWith_zero _ fun x e he => by
    rw [← NatTrans.comp_app_apply, pullback.lift_fst, OverAlgebra.mapOfVertex_curry_app]
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact LabelledWord.isInertOver_byColour ha hb _
      (DisjointCopies.isInertOver_bmProj_pr X e he).1

/-- The left modules `Pr(-, X)` labelled by colours. -/
def modules : rmNerve.{u} ⟶ relativeLeftModuleOperad (LabelledWord.over.{u} L) :=
  Subcomplex.lift _ (range_modules ha hb)

/-- The left modules restrict to `a` after `∧'`. -/
theorem assToLM_whiskerRight_byColour :
    assToLM.{u} ▷ rmNerve.{u} ≫ prNerveMap ≫ LabelledWord.byColour ha hb =
      assNerve.{u} ◁ tauNerveMap ≫ wedgeNerveMap ≫ algebraMap 0 a := by
  rw [← minus_byColour ha hb, ← Category.assoc, assToLM_whiskerRight_prNerveMap]
  simp only [Category.assoc]

/-- The section of the left `a`-modules. -/
def sectionMap : rmNerve.{u} ⟶
    leftModuleOperadOver (LabelledWord.over.{u} L) (algebra 0 a) :=
  pullback.lift (modules ha hb) (𝟙 _) (by
    refine (cancel_mono (minusAlgebraOperad (LabelledWord.over.{u} L)).ι).1
      (pullback.hom_ext ?_ ?_)
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift, modules,
        Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_fst]
      rw [pullback.lift_fst_assoc, curry_pre_app, toHom_algebra, assToLM_whiskerRight_byColour]
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift, modules,
        Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_snd,
        relativeLeftModuleOperad.proj])

/-- The section lies over `RM^⊗`. -/
theorem sectionMap_proj :
    sectionMap.{u} ha hb ≫ leftModuleOperadOver.proj (LabelledWord.over.{u} L) (algebra 0 a) =
      𝟙 _ :=
  pullback.lift_snd _ _ _

section Filling

variable {n : ℕ}

/-- Every vertex of the simplex lies in the horn. -/
abbrev hornVertex (n : ℕ) (d : (Δ[n + 2] : SSet.{u}) _⦋0⦌) : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ :=
  horn.const n 0 (stdSimplex.obj₀Equiv d) (op ⦋0⦌)

/-- The vertex of the horn at a vertex of the simplex. -/
theorem ι_hornVertex (d : (Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    Λ[n + 2, 0].ι.app _ (hornVertex n d) = d :=
  stdSimplex.ext _ _ fun j => by fin_cases j; rfl

/-- A vertex of the horn is the vertex at its image. -/
theorem hornVertex_ι (d : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌) :
    hornVertex n (Λ[n + 2, 0].ι.app _ d) = d :=
  Subtype.ext (ι_hornVertex _)

/-- Maps from a product with a simplex to labelled words that lie over the same map agree when
they agree over a horn. -/
theorem hom_ext_horn {K : SSet.{u}} {F G : K ⊗ Δ[n + 2] ⟶ LabelledWord.total.{u} L}
    (h : F ≫ LabelledWord.over L = G ≫ LabelledWord.over L)
    (h' : K ◁ Λ[n + 2, 0].ι ≫ F = K ◁ Λ[n + 2, 0].ι ≫ G) : F = G :=
  LabelledWord.hom_ext h fun p => by
    obtain ⟨k, d⟩ := p
    have := congrArg (fun φ : K ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ _ =>
      LabelledWord.vertexLab (φ.app (op ⦋0⦌) (k, hornVertex n d))) h'
    conv_lhs => rw [← ι_hornVertex d]
    conv_rhs => rw [← ι_hornVertex d]
    exact this

variable (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶
  leftModuleOperadOver (LabelledWord.over.{u} L) (algebra 0 a))

/-- A horn of left modules, as a map to labelled words. -/
def hornMap : lmNerve.{u} ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ LabelledWord.total.{u} L :=
  uncurry (σ ≫ leftModuleOperadOver.toLeftModule _ _ ≫ (relativeLeftModuleOperad _).ι ≫
    pullback.fst _ _)

/-- The map of a horn of left modules lies over `Pr`. -/
theorem hornMap_over :
    hornMap σ ≫ LabelledWord.over L =
      lmNerve.{u} ◁ (σ ≫ leftModuleOperadOver.proj _ _) ≫ prNerveMap := by
  refine curry_injective ?_
  rw [curry_natural_left, hornMap, ← uncurry_natural_right, curry_uncurry]
  simp only [Category.assoc, pullback.condition]
  rw [← leftModuleOperadOver.fst_proj, relativeLeftModuleOperad.proj]
  simp only [Category.assoc]

variable (l₀ : (Δ[n + 2] : SSet.{u}) ⟶ rmNerve.{u})

/-- The labels of the extension of a horn. -/
def fillLab (p : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋0⦌) (i : ℕ) : L :=
  (LabelledWord.vertexLab ((hornMap σ).app _ (p.1, hornVertex n p.2)) i).getD a

variable {σ l₀}
variable {e : rmNerve.{u} _⦋1⦌}

/-- Along the first edge the horn is the section. -/
theorem hornMap_first
    (hσ : σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) = (sectionMap ha hb).app _ e)
    (t : lmNerve.{u} _⦋0⦌) (k : Fin 2) :
    LabelledWord.vertexLab ((hornMap σ).app _ (t, (Λ[n + 2, 0] : SSet.{u}).δ k
      (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega))))) =
      LabelledWord.vertexLab ((LabelledWord.byColour ha hb).app _
        (prNerveMap.app _ (t, rmNerve.{u}.δ k e))) := by
  have h : σ.app _ ((Λ[n + 2, 0] : SSet.{u}).δ k (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega)))) = (sectionMap ha hb).app _ (rmNerve.{u}.δ k e) :=
    (SSet.δ_naturality_apply σ k _).trans
      ((congrArg (fun z => (leftModuleOperadOver (LabelledWord.over.{u} L) (algebra 0 a)).δ k z)
        hσ).trans (SSet.δ_naturality_apply _ k _).symm)
  set G : lmNerve.{u} ⊗ leftModuleOperadOver (LabelledWord.over.{u} L) (algebra 0 a) ⟶
      LabelledWord.total.{u} L :=
    uncurry (leftModuleOperadOver.toLeftModule _ _ ≫ (relativeLeftModuleOperad _).ι ≫
      pullback.fst _ _) with hG
  have hhorn : hornMap σ = lmNerve.{u} ◁ σ ≫ G := uncurry_natural_left _ _
  have hsec : lmNerve.{u} ◁ sectionMap.{u} ha hb ≫ G =
      prNerveMap ≫ LabelledWord.byColour ha hb := by
    rw [hG, ← uncurry_natural_left]
    simp only [sectionMap, leftModuleOperadOver.toLeftModule, pullback.lift_fst_assoc, modules,
      Subcomplex.lift_ι_assoc, pullback.lift_fst, uncurry_curry]
  refine congrArg LabelledWord.vertexLab ?_
  rw [hhorn]
  refine Eq.trans (congrArg (fun z => G.app (op ⦋0⦌) ((t, z) : (lmNerve.{u} ⊗
    leftModuleOperadOver (LabelledWord.over.{u} L) (algebra 0 a) : SSet.{u}) _⦋0⦌)) h) ?_
  exact congrArg (fun φ : lmNerve.{u} ⊗ rmNerve.{u} ⟶ _ => φ.app (op ⦋0⦌) (t, rmNerve.{u}.δ k e))
    hsec

/-- The labels of the extension at a vertex of the horn. -/
theorem exists_hornMap_lab (hl₀ : Λ[n + 2, 0].ι ≫ l₀ = σ ≫ leftModuleOperadOver.proj _ _)
    (t : lmNerve.{u} _⦋0⦌) (d : (Δ[n + 2] : SSet.{u}) _⦋0⦌)
    (i : Fin ((prNerveMap.app _ (t, l₀.app _ d)).down.obj 0).n) :
    LabelledWord.vertexLab ((hornMap σ).app _ (t, hornVertex n d)) i.1 =
      some (fillLab σ (t, d) i.1) := by
  have hw : ((LabelledWord.over L).app _ ((hornMap σ).app _ (t, hornVertex n d))) =
      prNerveMap.app _ (t, l₀.app _ d) := by
    refine (congrArg (fun φ : lmNerve.{u} ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ bmNerve.{u} =>
      φ.app (op ⦋0⦌) (t, hornVertex n d)) (hornMap_over σ)).trans ?_
    rw [← hl₀]
    exact congrArg (fun z => prNerveMap.app (op ⦋0⦌) ((t, l₀.app _ z) :
      (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}) _⦋0⦌)) (ι_hornVertex d)
  have hn : i.1 < (((hornMap σ).app _ (t, hornVertex n d)).down.obj 0).word.n := by
    have := congrArg (fun v : bmNerve.{u} _⦋0⦌ => (v.down.obj 0).n) hw
    exact lt_of_lt_of_eq i.2 this.symm
  have h := LabelledWord.labNat_val _ (⟨i.1, hn⟩ : Fin _)
  exact h.trans (congrArg (fun o : Option L => some (o.getD a)) h).symm

/-- Edges in the horn have growing labels. -/
theorem le_of_horn_edge (hl₀ : Λ[n + 2, 0].ι ≫ l₀ = σ ≫ leftModuleOperadOver.proj _ _)
    (p : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋1⦌)
    (hp : p.2 ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌))
    (i : Fin (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ p).down.obj 0).n)
    (j : Fin (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ p).down.obj 1).n)
    (h : (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ p).down.map' 0 1).toAss.toFun i = some j) :
    fillLab σ (((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u})).δ 1 p) i.1 ≤
      fillLab σ (((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u})).δ 0 p) j.1 := by
  set ph : (lmNerve.{u} ⊗ (Λ[n + 2, 0] : SSet.{u}) : SSet.{u}) _⦋1⦌ := (p.1, ⟨p.2, hp⟩) with hph
  have hw : (LabelledWord.over L).app _ ((hornMap σ).app _ ph) =
      (lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ p := by
    refine (congrArg (fun φ : lmNerve.{u} ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ bmNerve.{u} =>
      φ.app (op ⦋1⦌) ph) (hornMap_over σ)).trans ?_
    rw [← hl₀]
    rfl
  have hv : ∀ k : Fin 2, (lmNerve.{u}.δ k p.1, hornVertex n ((Δ[n + 2] : SSet.{u}).δ k p.2)) =
      (lmNerve.{u} ⊗ (Λ[n + 2, 0] : SSet.{u}) : SSet.{u}).δ k ph :=
    fun k => Prod.ext rfl ((congrArg (hornVertex n)
      (SSet.δ_naturality_apply Λ[n + 2, 0].ι k ⟨p.2, hp⟩).symm).trans (hornVertex_ι _))
  have key : ∀ F : bmNerve.{u} _⦋1⦌, F = (LabelledWord.over L).app _ ((hornMap σ).app _ ph) →
      ∀ (i : Fin (F.down.obj 0).n) (j : Fin (F.down.obj 1).n),
        (F.down.map' 0 1).toAss.toFun i = some j → ∃ x y,
          LabelledWord.vertexLab ((hornMap σ).app _ ((lmNerve.{u} ⊗ _ : SSet.{u}).δ 1 ph)) i.1 =
            some x ∧
          LabelledWord.vertexLab ((hornMap σ).app _ ((lmNerve.{u} ⊗ _ : SSet.{u}).δ 0 ph)) j.1 =
            some y ∧ x ≤ y := by
    rintro F rfl i j h
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_le_of_edge _ i j h
    refine ⟨x, y, ?_, ?_, hxy⟩
    · exact (congrArg (fun v => LabelledWord.vertexLab v i.1)
        (SSet.δ_naturality_apply (hornMap σ) 1 ph)).trans hx
    · exact (congrArg (fun v => LabelledWord.vertexLab v j.1)
        (SSet.δ_naturality_apply (hornMap σ) 0 ph)).trans hy
  obtain ⟨x, y, hx, hy, hxy⟩ := key _ hw.symm i j h
  rw [← hv] at hx hy
  refine le_trans (le_of_eq ?_) (hxy.trans (le_of_eq ?_))
  · exact (congrArg (fun o => o.getD a) hx)
  · exact (congrArg (fun o => o.getD a) hy).symm

/-- The first edge of a horn. -/
abbrev firstEdge (n : ℕ) : (Λ[n + 2, 0] : SSet.{u}) _⦋1⦌ :=
  horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (by omega))

/-- Through a triangle on the first edge, labels grow along the third edge. -/
theorem le_of_triangle (he : IsInertOver rmProj e)
    (hσ : σ.app _ (firstEdge n) = (sectionMap ha hb).app _ e)
    (hl₀ : Λ[n + 2, 0].ι ≫ l₀ = σ ≫ leftModuleOperadOver.proj _ _)
    (s : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋2⦌)
    (h2 : ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s).2 = Λ[n + 2, 0].ι.app _ (firstEdge n))
    (h2' : FinPointed.inert (lmProj.app _ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s).1).down.hom)
    (h1 : ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 s).2 ∈
      (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌))
    (i : Fin (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.obj 1).n)
    (j : Fin (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.obj 2).n)
    (h : (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.map' 1 2 (by decide) (by decide)).toAss.toFun i = some j) :
    fillLab σ (LabelledWord.place (k := ⦋2⦌) s 1) i.1 ≤
      fillLab σ (LabelledWord.place (k := ⦋2⦌) s 2) j.1 := by
  have hface : ∀ k : Fin 3, (lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ k s) = bmNerve.{u}.δ k ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s) :=
    fun k => SSet.δ_naturality_apply (lmNerve.{u} ◁ l₀ ≫ prNerveMap) k s
  have hplace : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s) = LabelledWord.place (k := ⦋2⦌) s 0 ∧
      (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0 ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s) = LabelledWord.place (k := ⦋2⦌) s 1 ∧
      (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 s) = LabelledWord.place (k := ⦋2⦌) s 0 ∧
      (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0 ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 s) = LabelledWord.place (k := ⦋2⦌) s 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [LabelledWord.place, SimplicialObject.δ, SimplicialObject.δ,
        ← CategoryTheory.Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun α : ⦋0⦌ ⟶ ⦋2⦌ => (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).map α.op s) ?_
      ext t
      fin_cases t
      rfl
  -- the map from the place `0` to the place `1` is inert
  have hin : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.map' 0 1 (by decide) (by decide))) := by
    have h3 : rmNerve.{u}.δ 0 (l₀.app _ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s).2) = rmNerve.{u}.δ 0 e ∧
        l₀.app _ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s).2 = e := by
      have : l₀.app _ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s).2 = e := by
        rw [h2]
        refine (congrArg (fun φ : (Λ[n + 2, 0] : SSet.{u}) ⟶ rmNerve.{u} =>
          φ.app (op ⦋1⦌) (firstEdge n)) hl₀).trans ?_
        change (leftModuleOperadOver.proj _ _).app _ (σ.app _ (firstEdge n)) = e
        rw [hσ]
        exact congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app (op ⦋1⦌) e)
          (sectionMap_proj ha hb)
      exact ⟨congrArg _ this, this⟩
    have h4 := inert_bmProj_prNerveMap (((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s).1, l₀.app _ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s).2) h2'
      (by rw [h3.2]; exact he.1)
    have h5 : ∀ F : bmNerve.{u} _⦋1⦌, F = bmNerve.{u}.δ 2 ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s) →
        FinPointed.inert (bmProj.app _ F).down.hom →
        FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.map' 0 1 (by decide) (by decide))) := by
      rintro F rfl hF
      exact hF
    exact h5 _ (hface 2) h4
  obtain ⟨k, -, hk, hlo, hhi⟩ := BMInert.fibre_eq_singleton_of_inert _ hin i
  have hkj : (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.map' 0 2 (by decide) (by decide)).toAss.toFun k = some j := by
    have hc : ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.map' 0 2 (by decide) (by decide) =
        ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.map' 0 1 (by decide) (by decide) ≫ ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.map' 1 2 (by decide) (by decide) :=
      ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.map'_comp 0 1 2 (by decide) (by decide) (by decide)
    rw [hc]
    exact (congrArg (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.map' 1 2 (by decide) (by decide)).toAss.toFinPointed.hom.toFun hk).trans h
  -- labels grow along the second edge
  have hle : fillLab σ (LabelledWord.place (k := ⦋2⦌) s 0) k.1 ≤
      fillLab σ (LabelledWord.place (k := ⦋2⦌) s 2) j.1 := by
    have key : ∀ F : bmNerve.{u} _⦋1⦌, F = bmNerve.{u}.δ 1 ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s) →
        (∀ (i : Fin (F.down.obj 0).n) (j : Fin (F.down.obj 1).n),
          (F.down.map' 0 1 (by decide) (by decide)).toAss.toFun i = some j →
          fillLab σ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 s)) i.1 ≤ fillLab σ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0 ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 s)) j.1) →
        fillLab σ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 s)) k.1 ≤ fillLab σ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0 ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 s)) j.1 := by
      rintro F rfl hF
      exact hF k j hkj
    rw [← hplace.2.2.1, ← hplace.2.2.2]
    exact key _ (hface 1) (le_of_horn_edge hl₀ _ h1)
  -- the first two places carry the labels of the colours
  have hcol : ∀ (d : Fin 2) (r : Fin 3) (_ : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ d ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s) = LabelledWord.place (k := ⦋2⦌) s r)
      (l : Fin (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ (LabelledWord.place (k := ⦋2⦌) s r)).down.obj 0).n),
      fillLab σ (LabelledWord.place (k := ⦋2⦌) s r) l.1 =
        LabelledWord.colourLabel a m b
          ((((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ (LabelledWord.place (k := ⦋2⦌) s r)).down.obj 0).lo l)
          ((((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ (LabelledWord.place (k := ⦋2⦌) s r)).down.obj 0).hi l) := by
    intro d r hdr
    rw [← hdr]
    intro l
    have hd : ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ d ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s)).2 = Λ[n + 2, 0].ι.app _ ((Λ[n + 2, 0] : SSet.{u}).δ d (firstEdge n)) :=
      (congrArg (fun z => (Δ[n + 2] : SSet.{u}).δ d z) h2).trans
        (SSet.δ_naturality_apply Λ[n + 2, 0].ι d (firstEdge n)).symm
    have hr : l₀.app _ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ d ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s)).2 = rmNerve.{u}.δ d e := by
      rw [hd]
      refine (congrArg (fun φ : (Λ[n + 2, 0] : SSet.{u}) ⟶ rmNerve.{u} =>
        φ.app (op ⦋0⦌) ((Λ[n + 2, 0] : SSet.{u}).δ d (firstEdge n))) hl₀).trans ?_
      refine (SSet.δ_naturality_apply (σ ≫ leftModuleOperadOver.proj _ _) d (firstEdge n)).trans ?_
      refine congrArg _ ?_
      change (leftModuleOperadOver.proj _ _).app _ (σ.app _ (firstEdge n)) = e
      rw [hσ]
      exact congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app (op ⦋1⦌) e)
        (sectionMap_proj ha hb)
    have hlab := hornMap_first ha hb hσ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ d ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s)).1 d
    have hw : (lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ d ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s)) =
        prNerveMap.app _ (((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ d ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s)).1, rmNerve.{u}.δ d e) :=
      congrArg (fun z => prNerveMap.app (op ⦋0⦌) ((((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ d ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s)).1, z) :
        (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}) _⦋0⦌)) hr
    rw [← hw] at hlab
    have hv : hornVertex n ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ d ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s)).2 = (Λ[n + 2, 0] : SSet.{u}).δ d (firstEdge n) := by
      rw [hd, hornVertex_ι]
    refine (congrArg (fun o => o.getD a) (Eq.trans ?_ ((congrFun hlab l.1).trans
      (LabelledWord.labNat_val ((LabelledWord.byColourFunctor ha hb).obj
        (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ d ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s))).down.obj 0)) l))))
    rw [hv]
  have e0 : ∀ r : Fin 3, ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ (LabelledWord.place (k := ⦋2⦌) s r)).down.obj 0 =
      ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s).down.obj r := fun r => by
    rw [LabelledWord.place, NatTrans.naturality_apply]
    rfl
  have heq : fillLab σ (LabelledWord.place (k := ⦋2⦌) s 1) i.1 =
      fillLab σ (LabelledWord.place (k := ⦋2⦌) s 0) k.1 := by
    have hc : ∀ (r : Fin 3) (W : BM), W = ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ (LabelledWord.place (k := ⦋2⦌) s r)).down.obj 0 →
        (∀ l : Fin (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ (LabelledWord.place (k := ⦋2⦌) s r)).down.obj 0).n,
          fillLab σ (LabelledWord.place (k := ⦋2⦌) s r) l.1 = LabelledWord.colourLabel a m b
            ((((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ (LabelledWord.place (k := ⦋2⦌) s r)).down.obj 0).lo l)
            ((((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ (LabelledWord.place (k := ⦋2⦌) s r)).down.obj 0).hi l)) →
        ∀ l : Fin W.n, fillLab σ (LabelledWord.place (k := ⦋2⦌) s r) l.1 =
          LabelledWord.colourLabel a m b (W.lo l) (W.hi l) := by
      rintro r W rfl hl l
      exact hl l
    exact (hc 1 _ (e0 1).symm (hcol 0 1 hplace.2.1) i).trans
      ((congrArg₂ (LabelledWord.colourLabel a m b) hlo hhi).trans
        (hc 0 _ (e0 0).symm (hcol 1 0 hplace.1) k).symm)
  exact heq ▸ hle

/-- An edge of the simplex that misses a vertex other than `0` lies in the horn. -/
theorem mem_horn_of_card (d : (Δ[n + 2] : SSet.{u}) _⦋1⦌)
    (H : ({0, d 0, d 1} : Finset (Fin (n + 3))).card ≤ n + 2) :
    d ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
  have h := (horn.edge.{u} (n + 2) 0 (d 0) (d 1) (stdSimplex.monotone_apply d (Fin.zero_le _)) H).2
  convert h using 1
  refine stdSimplex.ext _ _ fun t => ?_
  fin_cases t <;> rfl

/-- A degenerate edge of `LM^⊗` lies over an inert map. -/
theorem inert_lmProj_σ (v : lmNerve.{u} _⦋0⦌) :
    FinPointed.inert (lmProj.app _ (lmNerve.{u}.σ 0 v)).down.hom := by
  obtain ⟨v⟩ := v
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective v
  exact fun t => ⟨some t, rfl, fun o ho => ho⟩

/-- The labels of the extension grow along every edge. -/
theorem grows_fillLab (he : IsInertOver rmProj e)
    (hσ : σ.app _ (firstEdge n) = (sectionMap ha hb).app _ e)
    (hl₀ : Λ[n + 2, 0].ι ≫ l₀ = σ ≫ leftModuleOperadOver.proj _ _) :
    LabelledWord.Grows (lmNerve.{u} ◁ l₀ ≫ prNerveMap) (fillLab σ) := by
  rintro ⟨el, ed⟩ i j h
  obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective ed
  set a' := x.toOrderHom 0 with ha'
  set b' := x.toOrderHom 1 with hb'
  have hab : a' ≤ b' := x.toOrderHom.monotone (Fin.zero_le _)
  by_cases h1 : a'.1 = 1
  · -- the edge ends a triangle on the first edge
    set tri : ⦋2⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.Hom.mk ⟨![0, a', b'], Fin.monotone_iff_le_succ.2
      fun t => by
        fin_cases t
        · exact Fin.zero_le _
        · exact hab⟩ with htri
    set s : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋2⦌ :=
      (lmNerve.{u}.σ 0 el, stdSimplex.objEquiv.symm tri) with hs
    have hδ : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0 s =
        (el, stdSimplex.objEquiv.symm x) := by
      refine Prod.ext (SSet.δ_comp_σ_self_apply (i := 0) el) (stdSimplex.ext _ _ fun t => ?_)
      fin_cases t <;> rfl
    have hplace : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1
          ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0 s) = LabelledWord.place (k := ⦋2⦌) s 1 ∧
        (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0
          ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0 s) = LabelledWord.place (k := ⦋2⦌) s 2 := by
      refine ⟨?_, ?_⟩ <;>
      · rw [LabelledWord.place, SimplicialObject.δ, SimplicialObject.δ,
          ← CategoryTheory.Functor.map_comp_apply, ← op_comp]
        refine congrArg (fun α : ⦋0⦌ ⟶ ⦋2⦌ =>
          (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).map α.op s) ?_
        ext t
        fin_cases t
        rfl
    have key : ∀ q : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋1⦌,
        q = (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0 s →
        ∀ (i : Fin (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ q).down.obj 0).n)
          (j : Fin (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ q).down.obj 1).n),
          (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ q).down.map' 0 1).toAss.toFun i = some j →
            fillLab σ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 1 q) i.1 ≤
              fillLab σ ((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 0 q) j.1 := by
      rintro q rfl
      rw [hplace.1, hplace.2]
      have hq : ∀ F : bmNerve.{u} _⦋1⦌,
          F = bmNerve.{u}.δ 0 ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _ s) →
          ∀ (i : Fin (F.down.obj 0).n) (j : Fin (F.down.obj 1).n),
            (F.down.map' 0 1).toAss.toFun i = some j →
              fillLab σ (LabelledWord.place (k := ⦋2⦌) s 1) i.1 ≤
                fillLab σ (LabelledWord.place (k := ⦋2⦌) s 2) j.1 := by
        rintro F rfl i j h
        refine le_of_triangle ha hb he hσ hl₀ s ?_ ?_ ?_ i j h
        · refine stdSimplex.ext _ _ fun t => ?_
          fin_cases t
          · rfl
          · exact Fin.ext h1
        · have hd : (((lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}).δ 2 s).1) =
              lmNerve.{u}.σ 0 (lmNerve.{u}.δ 1 el) :=
            SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1))
              (by decide) el
          rw [hd]
          exact inert_lmProj_σ _
        · refine mem_horn_of_card _ ?_
          change ({0, 0, b'} : Finset (Fin (n + 3))).card ≤ n + 2
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
          exact Finset.card_le_two.trans (by omega)
      exact hq _ (SSet.δ_naturality_apply _ 0 s)
    exact key _ hδ.symm i j h
  · refine le_of_horn_edge hl₀ _ (mem_horn_of_card _ ?_) i j h
    change ({0, a', b'} : Finset (Fin (n + 3))).card ≤ n + 2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · revert hab h1
      generalize a' = p
      generalize b' = q
      revert p q
      decide
    · exact Finset.card_le_three.trans (by omega)

/-- The extension of a horn of left modules, as a map to labelled words. -/
def fillMap (he : IsInertOver rmProj e)
    (hσ : σ.app _ (firstEdge n) = (sectionMap ha hb).app _ e)
    (hl₀ : Λ[n + 2, 0].ι ≫ l₀ = σ ≫ leftModuleOperadOver.proj _ _) :
    lmNerve.{u} ⊗ Δ[n + 2] ⟶ LabelledWord.total.{u} L :=
  LabelledWord.lift (grows_fillLab ha hb he hσ hl₀)

/-- The labels of the extension at a vertex are those of the horn there. -/
theorem vertexLab_fillMap (he : IsInertOver rmProj e)
    (hσ : σ.app _ (firstEdge n) = (sectionMap ha hb).app _ e)
    (hl₀ : Λ[n + 2, 0].ι ≫ l₀ = σ ≫ leftModuleOperadOver.proj _ _)
    (t : lmNerve.{u} _⦋0⦌) (d : (Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    LabelledWord.vertexLab ((fillMap ha hb he hσ hl₀).app _
      ((t, d) : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋0⦌)) =
        LabelledWord.vertexLab ((hornMap σ).app _ (t, hornVertex n d)) := by
  funext i
  have hw : ((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _
      ((t, d) : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋0⦌)) = prNerveMap.app _
        ((t, l₀.app _ d) : (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}) _⦋0⦌) := rfl
  have hh : (LabelledWord.over L).app _ ((hornMap σ).app _ (t, hornVertex n d)) =
      (lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _
        ((t, d) : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋0⦌) := by
    refine (congrArg (fun φ : lmNerve.{u} ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ bmNerve.{u} =>
      φ.app (op ⦋0⦌) (t, hornVertex n d)) (hornMap_over σ)).trans ?_
    rw [hw, ← hl₀]
    exact congrArg (fun z => prNerveMap.app (op ⦋0⦌) ((t, l₀.app _ z) :
      (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}) _⦋0⦌)) (ι_hornVertex d)
  by_cases hi : i < (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _
      ((t, d) : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋0⦌)).down.obj 0).n
  · have h1 := LabelledWord.vertexLab_lift (grows_fillLab ha hb he hσ hl₀)
      ((t, d) : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋0⦌) ⟨i, hi⟩
    have h2 := exists_hornMap_lab hl₀ t d ⟨i, lt_of_lt_of_eq hi
      (congrArg (fun v : bmNerve.{u} _⦋0⦌ => (v.down.obj 0).n) hw)⟩
    exact h1.trans h2.symm
  · have h1 : LabelledWord.vertexLab ((LabelledWord.lift (grows_fillLab ha hb he hσ hl₀)).app _
        ((t, d) : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋0⦌)) i = none :=
      dif_neg hi
    have hn : (((hornMap σ).app _ (t, hornVertex n d)).down.obj 0).word.n =
        (((lmNerve.{u} ◁ l₀ ≫ prNerveMap).app _
          ((t, d) : (lmNerve.{u} ⊗ Δ[n + 2] : SSet.{u}) _⦋0⦌)).down.obj 0).n :=
      congrArg (fun v : bmNerve.{u} _⦋0⦌ => (v.down.obj 0).n) hh
    have h2 : LabelledWord.vertexLab ((hornMap σ).app _ (t, hornVertex n d)) i = none :=
      dif_neg fun h => hi (lt_of_lt_of_eq h hn)
    exact h1.trans h2.symm

/-- The extension restricts to the horn. -/
theorem whiskerLeft_fillMap (he : IsInertOver rmProj e)
    (hσ : σ.app _ (firstEdge n) = (sectionMap ha hb).app _ e)
    (hl₀ : Λ[n + 2, 0].ι ≫ l₀ = σ ≫ leftModuleOperadOver.proj _ _) :
    lmNerve.{u} ◁ Λ[n + 2, 0].ι ≫ fillMap ha hb he hσ hl₀ = hornMap σ := by
  refine LabelledWord.hom_ext ?_ fun p => ?_
  · rw [Category.assoc, fillMap, LabelledWord.lift_over, hornMap_over, ← hl₀,
      MonoidalCategory.whiskerLeft_comp_assoc]
  · obtain ⟨t, d⟩ := p
    have h := vertexLab_fillMap ha hb he hσ hl₀ t (Λ[n + 2, 0].ι.app _ d)
    rw [hornVertex_ι] at h
    exact h

end Filling

/-- A horn of left modules on the section extends over every lift of its simplex. -/
theorem exists_extension {n : ℕ} {e : rmNerve.{u} _⦋1⦌} (he : IsInertOver rmProj e)
    (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶
      leftModuleOperadOver (LabelledWord.over.{u} L) (algebra 0 a))
    (hσ : σ.app _ (firstEdge n) = (sectionMap ha hb).app _ e)
    (l₀ : (Δ[n + 2] : SSet.{u}) ⟶ rmNerve.{u})
    (hl₀ : Λ[n + 2, 0].ι ≫ l₀ = σ ≫ leftModuleOperadOver.proj _ _) :
    ∃ l : (Δ[n + 2] : SSet.{u}) ⟶ leftModuleOperadOver (LabelledWord.over.{u} L) (algebra 0 a),
      Λ[n + 2, 0].ι ≫ l = σ ∧ l ≫ leftModuleOperadOver.proj _ _ = l₀ := by
  set l₁ : (Δ[n + 2] : SSet.{u}) ⟶ leftModuleFamily (LabelledWord.over.{u} L) :=
    pullback.lift (curry (fillMap ha hb he hσ hl₀)) l₀ (by
      rw [← curry_natural_right, fillMap, LabelledWord.lift_over, curry_natural_left]) with hl₁
  have hhorn : Λ[n + 2, 0].ι ≫ l₁ =
      σ ≫ leftModuleOperadOver.toLeftModule _ _ ≫ (relativeLeftModuleOperad _).ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [hl₁, Category.assoc, pullback.lift_fst, ← curry_natural_left, whiskerLeft_fillMap,
        hornMap, curry_uncurry]
      simp only [Category.assoc]
    · rw [hl₁, Category.assoc, pullback.lift_snd, hl₀, ← leftModuleOperadOver.fst_proj,
        relativeLeftModuleOperad.proj]
      simp only [Category.assoc]
  have hle : Subcomplex.range l₁ ≤ relativeLeftModuleOperad (LabelledWord.over.{u} L) :=
    OverAlgebra.range_le_largestWith_zero _ fun d => by
      have h1 : l₁.app _ d = (σ ≫ leftModuleOperadOver.toLeftModule _ _ ≫
          (relativeLeftModuleOperad _).ι).app _ (hornVertex n d) := by
        rw [← hhorn]
        exact congrArg (fun z => l₁.app (op ⦋0⦌) z) (ι_hornVertex d).symm
      rw [h1]
      exact OverAlgebra.of_mem_largestWith_zero
        ((leftModuleOperadOver.toLeftModule _ _).app _ (σ.app _ (hornVertex n d))).2
  refine ⟨pullback.lift (Subcomplex.lift l₁ hle) l₀ ?_, ?_, pullback.lift_snd _ _ _⟩
  · refine (cancel_mono (minusAlgebraOperad (LabelledWord.over.{u} L)).ι).1
      (pullback.hom_ext ?_ ?_)
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Subcomplex.lift_ι_assoc, pullback.lift_fst]
      rw [hl₁, pullback.lift_fst_assoc, curry_pre_app, ← curry_natural_left]
      refine congrArg curry (hom_ext_horn ?_ ?_)
      · rw [Category.assoc, fillMap, LabelledWord.lift_over, ← whisker_exchange_assoc,
          assToLM_whiskerRight_prNerveMap, toHom_algebra]
        simp only [Category.assoc, algebraMap_over]
      · rw [whisker_exchange_assoc, whiskerLeft_fillMap]
        apply curry_injective
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hl₀, ← curry_pre_app, hornMap,
          curry_uncurry, curry_natural_left]
        have h := congrArg (· ≫ (minusAlgebraOperad (LabelledWord.over.{u} L)).ι ≫ pullback.fst _ _)
          (pullback.condition (f := relativeLeftModuleOperad.toMinusAlgebras
            (LabelledWord.over.{u} L)) (g := algebraRightModuleLift _ (algebra 0 a)))
        simp only [Category.assoc, algebraRightModuleLift_comp_fst,
          relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc,
          pullback.lift_fst] at h
        simp only [Category.assoc]
        exact congrArg (σ ≫ ·) h
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Category.comp_id, Subcomplex.lift_ι_assoc, pullback.lift_snd,
        relativeLeftModuleOperad.proj, hl₁]
  · refine pullback.hom_ext ((cancel_mono (relativeLeftModuleOperad _).ι).1 ?_) ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι, hhorn,
        leftModuleOperadOver.toLeftModule]
      simp only [Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, hl₀]
      rfl

/-- The section sends inert edges to inert edges. -/
theorem isInertOver_sectionMap (e : rmNerve.{u} _⦋1⦌) (he : IsInertOver rmProj e) :
    IsInertOver (leftModuleOperadOver.proj (LabelledWord.over.{u} L) (algebra 0 a) ≫ rmProj)
      ((sectionMap ha hb).app _ e) := by
  have hv : (leftModuleOperadOver.proj _ _).app _ ((sectionMap ha hb).app _ e) = e :=
    congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app (op ⦋1⦌) e) (sectionMap_proj ha hb)
  refine ⟨?_, fun n σ τ hσ sq => ?_⟩
  · change FinPointed.inert (rmProj.app _ ((leftModuleOperadOver.proj _ _).app _ _)).down.hom
    rw [hv]
    exact he.1
  obtain ⟨⟨l₀⟩⟩ := he.2 n (σ ≫ leftModuleOperadOver.proj _ _) τ
    (by rw [NatTrans.comp_app_apply, hσ, hv]) ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨l, hl, hl'⟩ := exists_extension ha hb he σ hσ l₀.l l₀.fac_left
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := by rw [← Category.assoc, hl', l₀.fac_right] }⟩⟩

/-- The right module of the section. -/
def rightModule :
    (rightModuleObjects (leftModuleOperadOver.proj (LabelledWord.over.{u} L) (algebra 0 a)) :
      SSet.{u}) _⦋0⦌ :=
  ⟨yonedaEquiv (pullback.lift (curry (fst rmNerve.{u} Δ[0] ≫ sectionMap ha hb)) (𝟙 _) (by
      rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
        ← curry_natural_right, Category.assoc, sectionMap_proj])),
    SSet.ArrowVertex.mem_largestWith_zero.2 fun e he => by
      rw [toHom_ofHom _ (sectionMap_proj ha hb)]
      exact isInertOver_sectionMap ha hb e he⟩

/-- The module under the right module of the section. -/
theorem assToRM_sectionMap_toModule :
    assToRM.{u} ≫ sectionMap ha hb ≫ leftModuleOperadOver.toModule _ _ = algebraMap 1 b := by
  rw [← plus_byColour ha hb]
  have h : sectionMap.{u} ha hb ≫ leftModuleOperadOver.toModule _ _ =
      prModuleSlice ≫ LabelledWord.byColour ha hb := by
    rw [sectionMap, leftModuleOperadOver.toModule, leftModuleOperadOver.toLeftModule,
      pullback.lift_fst_assoc, modules, relativeLeftModuleOperad.forget, pullback.lift_fst,
      Subcomplex.lift_ι_assoc, pullback.lift_fst_assoc, ← Category.assoc (curry _), comp_lift,
      comp_const, Category.comp_id, ← Category.id_comp (curry _), ← lift_whiskerLeft,
      Category.assoc, whiskerLeft_curry_ihom_ev_app]
    rfl
  rw [h, ← Category.assoc, assToRM_prModuleSlice]

/-- With `a ≤ m` and `b ≤ m` there is a right `b`-module among the left `a`-modules in the
labelled words over `BM^⊗`. -/
theorem nonempty_of_le (ha : a ≤ m) (hb : b ≤ m) :
    Nonempty ((bimoduleObjectsOver (LabelledWord.over.{u} L) (algebra 0 a) (algebra 1 b)) _⦋0⦌) := by
  have hR : (bimoduleAlgebraRestriction _ _).app _ (rightModule ha hb) =
      (bmSideAlgebras (LabelledWord.over.{u} L) 1).ι.app _ (algebra 1 b) := by
    refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    refine congrArg _ ?_
    have hlift : ∀ {A : SSet.{u}} {D : SSet.{u}} (v : ((ihom A).obj D) _⦋0⦌),
        yonedaEquiv (curry (fst A Δ[0] ≫ mapOfVertex v)) = v := fun {A D} v => by
      have h : fst A (Δ[0] : SSet.{u}) ≫ mapOfVertex v = uncurry (yonedaEquiv.symm v) := by
        rw [mapOfVertex, ← Category.assoc]
        rw [show fst A (Δ[0] : SSet.{u}) ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) = 𝟙 _
          from CartesianMonoidalCategory.hom_ext _ _ (by simp)
            (stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp]
      rw [h, curry_uncurry, Equiv.apply_symm_apply]
    rw [← hlift (A := assNerve.{u}) ((pullback.fst _ _ :
        relativeFunctorSpace (bmAlgColour 1) (LabelledWord.over.{u} L) ⟶ _).app _
          ((bimoduleAlgebraRestriction _ _).app _ (rightModule ha hb))),
      ← hlift (A := assNerve.{u}) ((pullback.fst _ _ :
        relativeFunctorSpace (bmAlgColour 1) (LabelledWord.over.{u} L) ⟶ _).app _
          ((bmSideAlgebras (LabelledWord.over.{u} L) 1).ι.app _ (algebra 1 b)))]
    refine congrArg (fun φ => yonedaEquiv (curry (fst assNerve.{u} Δ[0] ≫ φ))) ?_
    rw [← NatTrans.comp_app_apply, bimoduleAlgebraRestriction_fst]
    refine Eq.trans ?_ (toHom_algebra (L := L) 1 b).symm
    rw [← assToRM_sectionMap_toModule ha hb,
      ← toHom_ofHom (sectionMap.{u} ha hb) (sectionMap_proj ha hb)]
    have hcomp : ∀ {A A' D E : SSet.{u}} (g : A' ⟶ A) (φ : D ⟶ E) (w : ((ihom A).obj D) _⦋0⦌),
        mapOfVertex (((pre g).app D ≫ (ihom A').map φ).app _ w) = g ≫ mapOfVertex w ≫ φ := by
      intro A A' D E g φ w
      rw [← Category.assoc, ← OverAlgebra.mapOfVertex_pre_app g w, NatTrans.comp_app_apply,
        mapOfVertex, mapOfVertex, Category.assoc, ← uncurry_natural_right, yonedaEquiv_symm_comp]
    exact hcomp _ _ _
  exact ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm (rightModule ha hb)) (𝟙 Δ[0])
    (yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, hR,
        DisjointCopies.const_app_zero])))⟩

end SSet.LabelledBimodules

end
