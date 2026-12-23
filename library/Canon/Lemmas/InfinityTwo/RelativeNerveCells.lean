/-
The cells of a functor between relative nerves.
-/
import Canon.Lemmas.FurtherTheory.RightSelfTensored.InertLifts
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFaces
import Canon.Lemmas.InfinityTwo.ChainCells
import Canon.Lemmas.InfinityTwo.RelativeNerveFunctor

/-!
# The cells of a functor between relative nerves

A functor between the relative nerves of two diagrams over the nerve of the index category has a cell
for each chain of arrows of the index category (`AdditionalLemmas.RelativeNerve.cells`). Here we show that
these cells fit together, and that the cell over an arrow is invertible at an object if the functor
preserves the coCartesian lift there.

## Main results

* `AdditionalLemmas.RelativeNerve.cells_mk₀`, `AdditionalLemmas.RelativeNerve.cells_mk₁`: the cells over an
  object and over an arrow.
* `AdditionalLemmas.RelativeNerve.whiskerLeft_cells`: the restriction of the cell over a chain to a face
  is the cell over the sub-chain.
* `AdditionalLemmas.RelativeNerve.isInvertibleEdge_arrowCell`: where the cell over an arrow is invertible.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

namespace AdditionalLemmas.RelativeNerve

open Export (relativeNerve)

section

variable {I : Type u} [SmallCategory I] {P Q : I ⥤ SSet.{u}}
  (σ : relativeNerve P ⟶ relativeNerve Q)
  (hσ : σ ≫ Export.relativeNerve.proj Q = Export.relativeNerve.proj P)

/-- Over a chain with one arrow the cell is the natural transformation at the arrow. -/
theorem cells_mk₁ {i j : I} (f : i ⟶ j) :
    cells σ hσ (ComposableArrows.mk₁ f) = arrowCell σ hσ f :=
  rfl

/-- The coCartesian simplices over a chain with one object are the objects of the value. -/
theorem lift_chainHom_mk₀ (i : I) :
    lift (𝟙 (P.obj i)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      chainHom P (ComposableArrows.mk₀ i) = valueIncl P i := by
  ext k a
  refine simplex_ext ?_ fun m θ => ?_
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      (comp_id_id (𝟙 i)).symm
  · refine (map_map_apply P _ _ _).trans ?_
    refine (map_map_apply P _ _ _).trans ?_
    refine congrArg (fun g => (P.map g).app (op m) ((P.obj i).map θ.op a)) ?_
    exact comp_id_id (𝟙 i)

/-- Over a chain with one object the cell is the functor between the values. -/
theorem cells_mk₀ (i : I) :
    lift (𝟙 (P.obj i)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      cells σ hσ (ComposableArrows.mk₀ i) = valueMap σ hσ i := by
  have h : lift (𝟙 (P.obj i)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      chainHom P (ComposableArrows.mk₀ i) ≫ σ = valueMap σ hσ i ≫ valueIncl Q i :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (lift_chainHom_mk₀ i)).trans
      (valueMap_valueIncl σ hσ i).symm)
  have hp : (valueMap σ hσ i ≫ valueIncl Q i) ≫ Export.relativeNerve.proj Q =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ chainMap (ComposableArrows.mk₀ i) := by
    rw [Category.assoc, valueIncl_proj, comp_const, const_comp]
    rfl
  refine (comp_pushLast' _ _ _ rfl h hp).trans ?_
  refine (pushLast_valueIncl _ _ i (ComposableArrows.ext₀ rfl) _ hp).trans ?_
  refine (congrArg (fun g : i ⟶ i => valueMap σ hσ i ≫ Q.map g) (a₂ := 𝟙 i) ?_).trans
    ((congrArg (valueMap σ hσ i ≫ ·) (Q.map_id i)).trans (Category.comp_id _))
  change 𝟙 i ≫ 𝟙 i ≫ 𝟙 i ≫ 𝟙 i = 𝟙 i
  simp only [Category.comp_id]

/-! ### Coherence -/

variable {m n : SimplexCategory} (φ : m ⟶ n) (c : ComposableArrows I n.len)

/-- The simplices over a chain restrict to the simplices over its sub-chains. -/
theorem whiskerLeft_chainHom :
    (P.obj c.left ◁ SSet.stdSimplex.map φ) ≫ chainHom P c =
      (P.map (c.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))) ▷ SSet.stdSimplex.obj m) ≫
        chainHom P (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor) := by
  ext k a
  refine simplex_ext rfl fun l θ => ?_
  refine (map_map_apply P _ _ _).trans ?_
  refine (map_map_apply P _ _ _).trans (Eq.trans ?_ (map_map_apply P _ _ _).symm)
  refine Eq.trans ?_ (congrArg ((P.map _).app (op l))
    (NatTrans.naturality_apply (P.map _) θ.op a.1))
  refine Eq.trans ?_ (map_map_apply P _ _ _).symm
  refine congrArg (fun g => (P.map g).app (op l) ((P.obj c.left).map θ.op a.1)) ?_
  change c.map _ ≫ 𝟙 _ ≫ 𝟙 _ = c.map _ ≫ c.map _ ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, Category.comp_id]
  exact c.map_comp _ _

/-- The morphisms to the last object of a chain. -/
theorem toLast_chainMap {k : SimplexCategory} (a : (SSet.stdSimplex.{u}.obj n).obj (op k)) :
    toLast (chainMap c) a = c.map (homOfLE
      (Fin.le_last ((stdSimplex.objEquiv a).toOrderHom (Fin.last k.len)))) := by
  rw [toLast, lastTransition, eqToHom_trans_assoc]
  refine (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans ((Category.id_comp _).trans ?_)
  rfl

/-- The chain of a sub-chain. -/
theorem map_chainMap : SSet.stdSimplex.map φ ≫ chainMap c =
    chainMap (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor) :=
  SSet.yonedaEquiv_symm_naturality_left (X := nerve I) φ c

/-- The last value of a map into the relative nerve does not depend on how its map to the nerve is
written. -/
theorem map_ofHom_val {A : SSet.{u}} {b b' : A ⟶ nerve I} (τ : A ⟶ relativeNerve Q)
    (h : τ ≫ Export.relativeNerve.proj Q = b) (h' : τ ≫ Export.relativeNerve.proj Q = b')
    {k : SimplexCategory} (a : A.obj (op k)) {j : I} (f : lastObj b a ⟶ j) (f' : lastObj b' a ⟶ j)
    (hf : f = eqToHom (congrArg (fun b => lastObj b a) (h.symm.trans h')) ≫ f') :
    (Q.map f).app (op k) ((Family.ofHom τ h).val k a) =
      (Q.map f').app (op k) ((Family.ofHom τ h').val k a) := by
  subst h h' hf
  exact congrArg (fun f => (Q.map f).app (op k) _) (Category.id_comp f')

/-- The morphisms to the last object of a chain, from the objects of a sub-chain. -/
theorem toLast_map_chainMap {k : SimplexCategory} (x : (SSet.stdSimplex.{u}.obj m).obj (op k))
    (e : lastObj (chainMap c) ((SSet.stdSimplex.map φ).app (op k) x) =
      lastObj (chainMap (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor)) x) :
    toLast (chainMap c) ((SSet.stdSimplex.map φ).app (op k) x) = eqToHom e ≫
      toLast (chainMap (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor)) x ≫
        c.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last m.len)))) := by
  rw [toLast_chainMap c, toLast_chainMap (n := m)]
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact c.map_comp _ _

/-- Pushing to the last value along a chain is pushing along a sub-chain and moving the value to
the last object. -/
theorem pushLast_chainMap {A : SSet.{u}} (g : A ⟶ SSet.stdSimplex.obj m) (τ : A ⟶ relativeNerve Q)
    (h : τ ≫ Export.relativeNerve.proj Q = (g ≫ SSet.stdSimplex.map φ) ≫ chainMap c)
    (h' : τ ≫ Export.relativeNerve.proj Q =
      g ≫ chainMap (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor)) :
    pushLast (chainMap c) (g ≫ SSet.stdSimplex.map φ) τ h =
      pushLast (chainMap (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor)) g τ h' ≫
        Q.map (c.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last m.len))))) := by
  ext k a
  refine (pushLast_app _ _ τ h k.unop a).trans ?_
  refine Eq.trans ?_ (congrArg ((Q.map _).app k) (pushLast_app _ g τ h' k.unop a)).symm
  refine Eq.trans ?_ (map_map_apply Q _ _ _).symm
  exact map_ofHom_val τ h h' a _ _ (toLast_map_chainMap φ c (g.app (op k.unop) a) _)

/-- The cells of a functor of relative nerves fit together: the restriction of the cell over a
chain to a face is the cell over the sub-chain. -/
theorem whiskerLeft_cells :
    (P.obj c.left ◁ SSet.stdSimplex.map φ) ≫ cells σ hσ c =
      (P.map (c.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))) ▷ SSet.stdSimplex.obj m) ≫
        cells (n := m.len) σ hσ (c.whiskerLeft φ.toOrderHom.monotone.functor) ≫
          Q.map (c.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last m.len))))) := by
  have h₁ : (P.obj c.left ◁ SSet.stdSimplex.map φ) ≫ chainHom P c ≫ σ =
      (P.map (c.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))) ▷ SSet.stdSimplex.obj m) ≫
        chainHom P (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor) ≫ σ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (whiskerLeft_chainHom φ c)).trans
      (Category.assoc _ _ _))
  have h₀ : (chainHom P (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor) ≫ σ) ≫
      Export.relativeNerve.proj Q = snd _ _ ≫
        chainMap (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor) := by
    rw [Category.assoc, hσ, chainHom_proj]
  have h₂ : ((P.map (c.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))) ▷ SSet.stdSimplex.obj m) ≫
      chainHom P (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor) ≫ σ) ≫
        Export.relativeNerve.proj Q = snd _ _ ≫
          chainMap (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₀).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (whiskerRight_snd _ _))))
  have h₃ : ((P.map (c.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))) ▷ SSet.stdSimplex.obj m) ≫
      chainHom P (n := m.len) (c.whiskerLeft φ.toOrderHom.monotone.functor) ≫ σ) ≫
        Export.relativeNerve.proj Q = (snd _ _ ≫ SSet.stdSimplex.map φ) ≫ chainMap c :=
    h₂.trans ((congrArg (snd _ _ ≫ ·) (map_chainMap φ c)).symm.trans (Category.assoc _ _ _).symm)
  refine (comp_pushLast' (chainMap c) _ _ (whiskerLeft_snd _ _) h₁ h₃).trans ?_
  refine (pushLast_chainMap φ c (snd _ _) _ h₃ h₂).trans ?_
  exact (congrArg (· ≫ _) (comp_pushLast' _ _ h₀ (whiskerRight_snd _ _) rfl h₂)).symm.trans
    (Category.assoc _ _ _)

/-! ### Restriction along a natural transformation -/

section

variable {P' : I ⥤ SSet.{u}} {n : ℕ}

/-- A natural transformation moves the coCartesian simplices over a chain to such simplices. -/
theorem chainHom_nerveMapNat (β : P' ⟶ P) (c : ComposableArrows I n) :
    chainHom P' c ≫ nerveMapNat β = (β.app c.left ▷ Δ[n]) ≫ chainHom P c := by
  have h : (β.app c.left ▷ Δ[n]) ≫ snd _ _ ≫ chainMap c = snd _ _ ≫ chainMap c :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ chainMap c) (whiskerRight_snd _ _))
  refine hom_ext (b := snd _ _ ≫ chainMap c) rfl h fun k a => ?_
  refine (Family.ofHom_nerveMapNat β (chainHom P' c) (chainHom_proj P' c) k a).trans ?_
  refine (congrArg ((β.app _).app (op k)) (congrArg (fun φ : Family _ P' => φ.val k a)
    (chainFamily P' c).ofHom_toHom)).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ : Family _ P => φ.val k ((β.app c.left).app (op k) a.1, a.2))
    (chainFamily P c).ofHom_toHom).symm
  exact congr($(NatTrans.congr_app (β.naturality (c.map
    (homOfLE (Fin.zero_le ((stdSimplex.objEquiv a.2).toOrderHom (Fin.last k.len)))))) (op k)) a.1)

/-- The cells of the restriction of a functor of relative nerves along a natural transformation. -/
theorem cells_nerveMapNat_comp (β : P' ⟶ P) (c : ComposableArrows I n)
    (h : (nerveMapNat β ≫ σ) ≫ Export.relativeNerve.proj Q = Export.relativeNerve.proj P') :
    cells (nerveMapNat β ≫ σ) h c = (β.app c.left ▷ Δ[n]) ≫ cells σ hσ c := by
  have h₁ : (β.app c.left ▷ Δ[n]) ≫ chainHom P c ≫ σ = chainHom P' c ≫ nerveMapNat β ≫ σ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (chainHom_nerveMapNat β c)).symm.trans
      (Category.assoc _ _ _))
  exact (comp_pushLast' (chainMap c) _ _ (whiskerRight_snd _ _) h₁ _).symm

end

/-! ### Invertible cells -/

/-- The natural transformation at an arrow is invertible at an object if the image of the
coCartesian lift that starts there is coCartesian. -/
theorem isInvertibleEdge_arrowCell (hQ : ∀ i, SSet.Quasicategory (Q.obj i)) {i j : I} (f : i ⟶ j)
    (x : (P.obj i) _⦋0⦌)
    (h : InfinityCat.IsCoCartesianEdge (Export.relativeNerve.proj Q)
      (σ.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ pushHom P f)))) :
    (Q.obj j).IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ arrowCell σ hσ f)) := by
  have hp : (pushHom P f ≫ σ) ≫ Export.relativeNerve.proj Q =
      snd _ _ ≫ SSet.yonedaEquiv.symm (homEdge f) := by rw [Category.assoc, hσ, pushHom_proj]
  obtain ⟨J⟩ := isInvertibleEdge_lastValue hQ h
    (congrArg (fun c : ComposableArrows I 1 => c.obj (Fin.last 1)) (simplexAt_chain _ hp _))
  exact SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := (Edge.mk' _).map (Q.map _)) rfl
    ⟨J.map (Q.map _)⟩

end

end AdditionalLemmas.RelativeNerve
