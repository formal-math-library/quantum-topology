import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.CartesianBaseChange
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.KanExtension.InitialUnder
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Extension from a reflective subcategory by Cartesian edges

Let `i : C ⥤ Q` be the inclusion of a reflective full subcategory, and `q` an inner fibration with Cartesian
lifts of the units of the adjunction.  Then a map from the nerve of `C` over the base extends to the nerve of
`Q`, uniquely up to equivalence over the base, if the units are to go to Cartesian edges.

## Main definitions and results

* `InfinityCat.IsCartesianOnUnits`: the units of the adjunction go to Cartesian edges.
* `InfinityCat.exists_extension_of_reflective`: the extension exists.
* `InfinityCat.areNaturallyEquivalentOver_of_reflective`: it is unique.
-/

universe u

open CategoryTheory Simplicial SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {C Q : Type u} [Category.{0} C] [Category.{0} Q]

/-- Being a value of `i`, as a condition on objects of the opposite category. -/
def InImage (i : C ⥤ Q) (b : Qᵒᵖ) : Prop :=
  ∃ x, i.obj x = b.unop

/-- The chains of a full subcategory are the chains of its objects. -/
theorem isIso_lift_chainsIn (i : C ⥤ Q) [i.Full] [i.Faithful] (hi : Function.Injective i.obj) :
    IsIso (Subcomplex.lift (B := KanExtension.chainsIn (InImage i)) (nerveMap i) (by
      rintro d _ ⟨x, rfl⟩ l
      exact ⟨_, rfl⟩)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  constructor
  · intro x y h
    replace h : (x : ComposableArrows C _) ⋙ i = (y : ComposableArrows C _) ⋙ i := congrArg Subtype.val h
    have hobj (j) : (x : ComposableArrows C d.unop.len).obj j = (y : ComposableArrows C d.unop.len).obj j :=
      hi (Functor.congr_obj h j)
    refine CategoryTheory.Functor.ext hobj fun j k f => i.map_injective ?_
    rw [i.map_comp, i.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h f
  · rintro ⟨x, hx⟩
    let x' : ComposableArrows Q d.unop.len := x
    choose o ho using show ∀ j, ∃ c, i.obj c = x'.obj j from hx
    let y : ComposableArrows C d.unop.len :=
      { obj := o
        map := fun {j k} f => i.preimage (eqToHom (ho j) ≫ x'.map f ≫ eqToHom (ho k).symm)
        map_id := fun j => i.map_injective (by simp)
        map_comp := fun f g => i.map_injective (by simp) }
    exact ⟨y, Subtype.ext (CategoryTheory.Functor.ext ho fun j k f => i.map_preimage _)⟩

/-- If a transformation has Cartesian values on an edge at both ends and its component at the end of
the edge is Cartesian, then so is the component at its start. -/
theorem isCartesianEdge_component_start {X S K : SSet.{u}} {q : X ⟶ S} [Quasicategory S]
    (hq : InnerFibration q) (h : K ⊗ Δ[1] ⟶ X) {x y : K _⦋0⦌} (e : Edge x y)
    (h₀ : SSet.IsCartesianEdge q ((ι₀ ≫ h).app _ e.edge))
    (h₁ : SSet.IsCartesianEdge q ((ι₁ ≫ h).app _ e.edge))
    (hy : SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ h))) :
    SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) := by
  let φ : Δ[1] ⟶ K := SSet.yonedaEquiv.symm e.edge
  have hφ (ε : Fin 2) : SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm ε) ≫ φ =
      SSet.const (K.δ ε.rev e.edge) := by
    rw [const_comp]
    refine congrArg SSet.const (congrArg (fun r : ⦋0⦌ ⟶ ⦋1⦌ => K.map r.op e.edge) ?_)
    ext j
    fin_cases j
    fin_cases ε <;> rfl
  let h' : Δ[1] ⊗ Δ[1] ⟶ X := lift (snd _ _ ≫ φ) (fst _ _) ≫ h
  have hend (ε : Fin 2) : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ h' =
      lift (SSet.const (K.δ ε.rev e.edge)) (𝟙 Δ[1]) ≫ h := by
    rw [comp_lift_assoc, lift_snd_assoc, lift_fst, hφ]
  have hval (ε : Fin 2) : SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ h') =
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ h).app _ e.edge := by
    rw [comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp]
    exact congrArg (fun z => h.app _ (z, _)) (SSet.yonedaEquiv.apply_symm_apply e.edge)
  have := isCartesianEdge_app_start hq h' (SSet.yonedaEquiv (𝟙 Δ[1]))
    (by rw [← SSet.yonedaEquiv_comp, Category.id_comp]; exact (hend 1).symm ▸ e.tgt_eq.symm ▸ hy) fun k => by
    obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    rw [hval]
    fin_cases ε
    · exact h₀
    · exact h₁
  rw [← SSet.yonedaEquiv_comp, Category.id_comp] at this
  exact e.src_eq ▸ (hend 0) ▸ this

variable {i : C ⥤ Q} {r : Q ⥤ C} (adj : r ⊣ i)

/-- The unit of the adjunction, below an object in the opposite category. -/
def unitBelow (b : Qᵒᵖ) : KanExtension.Below.{0, u} (InImage i) b :=
  CostructuredArrow.mk (S := ObjectProperty.ι (InImage i))
    (Y := (⟨op (i.obj (r.obj b.unop)), _, rfl⟩ : ObjectProperty.FullSubcategory (InImage i)))
    (adj.unit.app b.unop).op

/-- The unit is initial among the morphisms to the subcategory. -/
theorem nonempty_isTerminal_unitBelow [i.Full] (b : Qᵒᵖ) :
    Nonempty (IsTerminal (unitBelow adj b)) := by
  refine ⟨@IsTerminal.ofUnique _ _ _ fun a => Classical.choice ?_⟩
  obtain ⟨⟨⟨a⟩, x, h : i.obj x = a⟩, _, f⟩ := a
  subst h
  refine ⟨⟨⟨CostructuredArrow.homMk ⟨(i.map ((adj.homEquiv _ _).symm (show op (i.obj x) ⟶ b from f).unop)).op⟩
    (Quiver.Hom.unop_inj ?_)⟩, fun g => ?_⟩⟩
  · exact (adj.homEquiv_apply_eq _ _).2 rfl
  · refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj ?_))
    obtain ⟨h, hh⟩ := i.map_surjective g.left.hom.unop
    refine hh.symm.trans (congrArg i.map ?_)
    rw [Equiv.eq_symm_apply, adj.homEquiv_unit, hh]
    exact congrArg Quiver.Hom.unop (CostructuredArrow.w g)

variable {X S : SSet.{u}} {q : X ⟶ S} {v : nerve Q ⟶ S}

variable (q) in
/-- The units of the adjunction go to Cartesian edges. -/
def IsCartesianOnUnits (M : nerve Q ⟶ X) : Prop :=
  ∀ b, SSet.IsCartesianEdge q (M.app (op ⦋1⦌) (ComposableArrows.mk₁ (adj.unit.app b)))

variable [Quasicategory S] [InnerFibration q] [i.Full] [i.Faithful] (hi : Function.Injective i.obj)
  (hlift : ∀ (b : Q) (y : X _⦋0⦌), q.app _ y = v.app (op ⦋0⦌) (nerveEquiv.symm (i.obj (r.obj b))) →
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ q.app _ e = v.app (op ⦋1⦌) (ComposableArrows.mk₁ (adj.unit.app b)) ∧
      SSet.IsCartesianEdge q e)

include hi hlift

/-- **Extension from a reflective subcategory by Cartesian edges**, in families. -/
theorem exists_family_extension_of_reflective {K₀ K : SSet.{u}} (i₀ : K₀ ⟶ K) [Mono i₀]
    (g : nerve C ⊗ K ⟶ X) (hg : g ≫ q = fst _ _ ≫ nerveMap i ≫ v)
    (G₀ : nerve Q ⊗ K₀ ⟶ X) (hG₀ : nerveMap i ▷ K₀ ≫ G₀ = nerve C ◁ i₀ ≫ g)
    (hG₀q : G₀ ≫ q = fst _ _ ≫ v)
    (hG₀c : ∀ a : K₀ _⦋0⦌, IsCartesianOnUnits adj q (lift (𝟙 _) (const a) ≫ G₀)) :
    ∃ G : nerve Q ⊗ K ⟶ X, nerveMap i ▷ K ≫ G = g ∧ G ≫ q = fst _ _ ≫ v ∧
      (∀ a : K _⦋0⦌, IsCartesianOnUnits adj q (lift (𝟙 _) (const a) ≫ G)) ∧
      nerve Q ◁ i₀ ≫ G = G₀ := by
  let j : nerve C ⟶ (KanExtension.chainsIn (InImage i) : SSet.{u}) :=
    Subcomplex.lift (nerveMap i) (by
      rintro d _ ⟨x, rfl⟩ l
      exact ⟨_, rfl⟩)
  have : IsIso j := isIso_lift_chainsIn i hi
  have hj : j ≫ (KanExtension.chainsIn (InImage i)).ι = nerveMap i := Subcomplex.lift_ι _ _
  have hj' : (KanExtension.chainsIn (InImage i)).ι = inv j ≫ nerveMap i := by
    rw [← hj, IsIso.inv_hom_id_assoc]
  obtain ⟨G, hGg, hGq, hGc, hG₀⟩ := KanExtension.exists_extension_of_initial_under
    (Y := InImage i) (q := q) (t := fun b _ => unitBelow adj b) (v := v)
    (fun b _ => (nonempty_isTerminal_unitBelow adj b).some) (fun b _ y hy => by
      obtain ⟨ε, h₀, h₁, h⟩ := hlift b.unop y (hy.trans (congrArg (v.app _) (ComposableArrows.ext₀ rfl)))
      exact ⟨ε, h₀, h₁, (isCartesianEdge_iff_isCoCartesianEdge_op _).1 h⟩)
    i₀ (inv j ▷ K ≫ g) (by rw [Category.assoc, hg, whiskerRight_fst_assoc, hj', Category.assoc]) G₀
    (by rw [hj', comp_whiskerRight_assoc, hG₀, whisker_exchange_assoc]) hG₀q
    fun a b _ => (isCartesianEdge_iff_isCoCartesianEdge_op _).1 (hG₀c a b.unop)
  refine ⟨G, ?_, hGq, fun a b => ?_, hG₀⟩
  · rw [← hj, comp_whiskerRight_assoc, hGg, ← comp_whiskerRight_assoc, IsIso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  · by_cases hb : InImage i (op b)
    · obtain ⟨x, rfl : _ = b⟩ := hb
      exact isCartesianEdge_of_isInvertibleEdge inferInstance
        ((nerve.edgeMk (adj.unit.app (i.obj x))).map (lift (𝟙 _) (const a) ≫ G))
        (IsInvertibleEdge.map ((isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_nerve_mk₁ _)) _)
    · exact (isCartesianEdge_iff_isCoCartesianEdge_op _).2 (hGc a _ hb)

/-- **Extension from a reflective subcategory by Cartesian edges.** -/
theorem exists_extension_of_reflective (M : nerve C ⟶ X) (hM : M ≫ q = nerveMap i ≫ v) :
    ∃ M' : nerve Q ⟶ X, nerveMap i ≫ M' = M ∧ M' ≫ q = v ∧ IsCartesianOnUnits adj q M' := by
  let K₀ : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  have hK₀ {d} (s : (K₀ : SSet.{u}).obj d) : False := s.2
  let G₀ : nerve Q ⊗ (K₀ : SSet.{u}) ⟶ X :=
    { app := fun d => ↾fun x => (hK₀ x.2).elim
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => (hK₀ x.2).elim }
  have hext {A Y : SSet.{u}} (f g : A ⊗ (K₀ : SSet.{u}) ⟶ Y) : f = g :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => (hK₀ x.2).elim
  obtain ⟨G, hG, hGq, hGc, -⟩ := exists_family_extension_of_reflective adj hi hlift K₀.ι
    (fst _ _ ≫ M) (by rw [Category.assoc, hM]) G₀ (hext _ _) (hext _ _) fun a => (hK₀ a).elim
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨lift (𝟙 _) (const pt) ≫ G, ?_, ?_, hGc pt⟩
  · refine Eq.trans ?_ ((congrArg (lift (𝟙 (nerve C)) (const pt) ≫ ·) hG).trans
      ((lift_fst_assoc _ _ _).trans (Category.id_comp M)))
    rfl
  · rw [Category.assoc, hGq, lift_fst_assoc, Category.id_comp]

/-- **The extension by Cartesian edges is unique.** -/
theorem areNaturallyEquivalentOver_of_reflective {M N : nerve Q ⟶ X} (hM : M ≫ q = v)
    (hN : N ≫ q = v) (hMc : IsCartesianOnUnits adj q M) (hNc : IsCartesianOnUnits adj q N)
    (h : AreNaturallyEquivalentOver q (nerveMap i ≫ M) (nerveMap i ≫ N)) :
    AreNaturallyEquivalentOver q M N := by
  obtain ⟨h, h₀, h₁, hq, hh⟩ := areNaturallyEquivalentOver_iff.1 h
  let F : Fin 2 → (nerve Q ⟶ X) := ![M, N]
  obtain ⟨G₀, hG₀⟩ := exists_hom_boundaryInterval M N
  have hs (ε : Fin 2) (d) : endSimplex.{u} d ε ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d :=
    fun h => by
      obtain ⟨i, hi⟩ := h (1 - ε)
      replace hi : ε = 1 - ε := hi
      fin_cases ε <;> simp at hi
  have hF (ε d x) : G₀.app d (x, ⟨endSimplex d ε, hs ε d⟩) = (F ε).app d x := by
    fin_cases ε
    · exact (hG₀ d _).trans (if_pos rfl)
    · exact (hG₀ d _).trans (if_neg Fin.zero_ne_one.symm)
  have hFq (ε) : F ε ≫ q = v := by
    fin_cases ε
    exacts [hM, hN]
  have hFc (ε) : IsCartesianOnUnits adj q (F ε) := by
    fin_cases ε
    exacts [hMc, hNc]
  have hFh (ε d x) : h.app d (x, endSimplex d ε) = (F ε).app d ((nerveMap i).app d x) := by
    fin_cases ε
    exacts [congrArg (fun φ => φ.app d x) h₀, congrArg (fun φ => φ.app d x) h₁]
  obtain ⟨H, hHh, hHq, -, hH₀⟩ := exists_family_extension_of_reflective adj hi hlift
    (∂Δ[1] : Δ[1].Subcomplex).ι h (by rw [hq, Category.assoc, hM]) G₀
    (by
      ext d ⟨x, s, h⟩
      obtain ⟨ε, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact (hF ε d _).trans (hFh ε d x).symm)
    (by
      ext d ⟨x, s, h⟩
      obtain ⟨ε, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact (congrArg (q.app d) (hF ε d _)).trans (congrArg (fun φ => φ.app d x) (hFq ε)))
    (by
      rintro ⟨a, h⟩ b
      obtain ⟨ε, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact cast (congrArg (SSet.IsCartesianEdge q) (hF ε _ _).symm) (hFc ε b))
  have hH (ε d x) : H.app d (x, endSimplex d ε) = (F ε).app d x :=
    (congrArg (fun φ => φ.app d (x, ⟨endSimplex d ε, hs ε d⟩)) hH₀).trans (hF ε d x)
  have hH₀' : ι₀ ≫ H = M := by
    ext d x
    exact hH 0 d x
  have hH₁' : ι₁ ≫ H = N := by
    ext d x
    exact hH 1 d x
  refine areNaturallyEquivalentOver_iff.2 ⟨H, hH₀', hH₁', by rw [hHq, hM], fun k => ?_⟩
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
  refine IsCartesianEdge.isInvertibleEdge_of_degenerate (q := q) inferInstance (Edge.mk' _)
    (isCartesianEdge_component_start inferInstance H (nerve.edgeMk (adj.unit.app b)) ?_ ?_ ?_)
    (s := v.app _ (nerveEquiv.symm b)) ?_
  · rw [hH₀']
    exact hMc b
  · rw [hH₁']
    exact hNc b
  · have e₁ : lift (const (nerveEquiv.symm (i.obj (r.obj b)))) (𝟙 Δ[1]) ≫ H =
        lift (const (nerveEquiv.symm (r.obj b))) (𝟙 Δ[1]) ≫ h := by
      rw [← hHh, lift_whiskerRight_assoc]
      exact congrArg (fun φ => lift φ (𝟙 Δ[1]) ≫ H) (((const_comp _ _).trans
        (congrArg const (HigherCat.nerveMap_app_nerveEquiv_symm _ _))).symm)
    refine cast (congrArg (fun φ => SSet.IsCartesianEdge q (SSet.yonedaEquiv φ)) e₁.symm) ?_
    exact isCartesianEdge_of_isInvertibleEdge inferInstance _ (hh _)
  · change q.app _ (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hHq, lift_fst_assoc]
    refine (congrArg (fun φ => SSet.yonedaEquiv φ) (const_comp _ _)).trans ?_
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op _) (Subsingleton.elim _ _)

end InfinityCat
