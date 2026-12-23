import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LineStable

/-!
# Tensor stable bar colimits along lines

The proofs use the following form of good relative tensor products of an `E_n`-monoidal
quasicategory: the bar construction of every algebra along one of the `n` lines has a colimit which
tensoring with objects on both sides preserves. It agrees with the official notion, good relative
tensor products of the `n` underlying monoidal infinity-categories.

## Main results

* `Published3.Links.LineBarColimits.hasLineBarColimits_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory Limits InfinityCat
open HigherCat.Bridge (diagramBase innerFibration_diagramBase)
open Canon (NerveSection MultiSimplex EnMonoidalQuasicategory)
open Canon.MultiSimplex Canon.EnMonoidalQuasicategory

namespace Published3.Links.LineBarColimits

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} (i : Fin n)

/-- A map into the pairs on a line, constant in one cell and the identity in the other, followed by
the tensor product, is tensoring with objects. -/
theorem exists_isTwoSidedTensoring
    (L : (C.lineMonoidal i).diagram.obj (op (one 1)) ⟶ (C.lineMonoidal i).diagram.obj (op two))
    {c c' : Cell two} (hne : c ≠ c') {y}
    (hc : AreEquivalentMaps (L ≫ (C.lineMonoidal i).diagram.map (cellMap c).op) (const y))
    (hc' : AreEquivalentMaps (L ≫ (C.lineMonoidal i).diagram.map (cellMap c').op) (𝟙 _)) :
    ∃ x w, C.IsTwoSidedTensoring i x w (eqToHom (C.line_one_eq i).symm ≫
      (L ≫ (C.lineMonoidal i).diagram.map longEdge.op) ≫ eqToHom (C.line_one_eq i)) := by
  have htwo : (lineThrough i).obj two = box (twoIn i) := lineThrough_obj i two
  have hone : (lineThrough i).obj (one 1) = one n := (lineThrough_obj i _).trans (by simp)
  let e := eqToHom (C.line_one_eq i)
  let e' := eqToHom (C.line_one_eq i).symm
  let Φ : C.underlying ⟶ C.diagram.obj (op (box (twoIn i))) :=
    e' ≫ L ≫ C.diagram.map (eqToHom htwo.symm).op
  have pull : ∀ (f : one 1 ⟶ two) (d : one n ⟶ box (twoIn i)),
      d = eqToHom hone.symm ≫ (lineThrough i).map f ≫ eqToHom htwo →
      Φ ≫ C.diagram.map d.op = e' ≫ (L ≫ (C.lineMonoidal i).diagram.map f.op) ≫ e := by
    rintro f _ rfl
    have h : C.diagram.map (eqToHom htwo.symm).op ≫ C.diagram.map
        (eqToHom hone.symm ≫ (lineThrough i).map f ≫ eqToHom htwo).op =
        C.diagram.map ((lineThrough i).map f).op ≫ e := by
      rw [← C.diagram.map_comp, ← op_comp, Category.assoc, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id, op_comp, C.diagram.map_comp, eqToHom_op, eqToHom_map]
    exact (Category.assoc _ _ _).trans (congrArg (e' ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (L ≫ ·) h).trans (Category.assoc _ _ _).symm)))
  have hcell : ∀ (a : Cell two) (d : Cell (box (twoIn i))), (d i : ℕ) = a 0 →
      cellMap d = eqToHom hone.symm ≫ (lineThrough i).map (cellMap a) ≫ eqToHom htwo :=
    fun a d had => box_hom_ext fun j y => by
      show _ = ((eqToHom htwo j).toOrderHom (((lineThrough i).map (cellMap a) j).toOrderHom
        ((eqToHom hone.symm j).toOrderHom y)) : ℕ)
      rw [eqToHom_apply_val, lineThrough_map_apply, cellMap_apply]
      by_cases h : j = i
      · subst h
        rw [dif_pos rfl, cellMap_apply, had]
        simp
      · have := (d j).2
        simp only [twoIn, Function.update_of_ne h] at this
        rw [dif_neg h, eqToHom_apply_val]
        omega
  have hlong : endsMap (box (twoIn i)) =
      eqToHom hone.symm ≫ (lineThrough i).map longEdge ≫ eqToHom htwo := box_hom_ext fun j y => by
    show _ = ((eqToHom htwo j).toOrderHom (((lineThrough i).map longEdge j).toOrderHom
      ((eqToHom hone.symm j).toOrderHom y)) : ℕ)
    rw [eqToHom_apply_val, lineThrough_map_apply, endsMap_apply]
    by_cases h : j = i
    · subst h
      rw [dif_pos rfl, endsMap_apply]
      simp
    · rw [dif_neg h, eqToHom_apply_val]
      simp [h]
  obtain ⟨f, hf, hfc⟩ : ∃ f : ℕ → (C.underlying ⟶ C.underlying), (∀ a : Cell two,
      AreEquivalentMaps (e' ≫ (L ≫ (C.lineMonoidal i).diagram.map (cellMap a).op) ≫ e) (f (a 0))) ∧
      ∃ x, (f 0 = const x ∧ f 1 = 𝟙 _ ∨ f 0 = 𝟙 _ ∧ f 1 = const x) := by
    have hval : ∀ a b : Cell two, (a 0 : ℕ) = b 0 → a = b := fun a b h => funext fun j => by
      obtain rfl := Subsingleton.elim j 0
      exact Fin.ext h
    have h2 : ∀ a : Cell two, (a 0 : ℕ) < 2 := fun a => (a 0).2
    have hcc : (c 0 : ℕ) ≠ c' 0 := fun h => hne (hval _ _ h)
    refine ⟨fun m => if m = c 0 then const (e.app _ y) else 𝟙 _, fun a => ?_, e.app _ y, ?_⟩
    · by_cases ha : (a 0 : ℕ) = c 0
      · obtain rfl := hval _ _ ha
        exact ((hc.postcomp e).precomp e').trans (.of_eq (((congrArg (e' ≫ ·)
          (const_comp y e)).trans (comp_const _ _)).trans (if_pos rfl).symm))
      · obtain rfl : a = c' := hval _ _ (by have := h2 a; have := h2 c; have := h2 c'; omega)
        exact ((hc'.postcomp e).precomp e').trans (.of_eq (((congrArg (e' ≫ ·)
          (Category.id_comp e)).trans (eqToHom_trans _ _)).trans (if_neg ha).symm))
    · obtain h | h : (c 0 : ℕ) = 0 ∨ (c 0 : ℕ) = 1 := by have := h2 c; omega
      · exact .inl ⟨if_pos h.symm, if_neg (by omega)⟩
      · exact .inr ⟨if_neg (by omega), if_pos h.symm⟩
  have hg : C.IsBinaryTensor i (f 0) (f 1)
      (e' ≫ (L ≫ (C.lineMonoidal i).diagram.map longEdge.op) ≫ e) := by
    refine ⟨Φ, fun d => ?_, .of_eq (pull _ _ hlong)⟩
    let a : Cell two := fun _ => ⟨d i, by simpa using (d i).2⟩
    refine (AreEquivalentMaps.of_eq (pull _ _ (hcell a d rfl))).trans ((hf a).trans (.of_eq ?_))
    have h2 : (d i : ℕ) < 2 := by simpa using (d i).2
    obtain h | h : (d i : ℕ) = 0 ∨ (d i : ℕ) = 1 := by omega
    all_goals simp [a, h]
  obtain ⟨u, v, h⟩ := IsTwoSidedTensoring.exists_id C i
  obtain ⟨x, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hfc
  · rw [h0, h1] at hg
    obtain ⟨w, hw⟩ := h.cons_left hg
    exact ⟨w, v, hw⟩
  · rw [h0, h1] at hg
    obtain ⟨w, hw⟩ := h.cons_right hg
    exact ⟨u, w, hw⟩

/-- A colimit after a map read along an equality is one after the map. -/
theorem isColimitCylinder_of_eqToHom {K X Y : SSet.{u}} (h : X = Y) {k : K ⊗ Δ[1] ⟶ Y}
    {z : Y _⦋0⦌} {g : X ⟶ X}
    (hg : IsColimitCylinder (k ≫ eqToHom h.symm ≫ g ≫ eqToHom h)
      ((eqToHom h.symm ≫ g ≫ eqToHom h).app _ z)) :
    IsColimitCylinder ((k ≫ eqToHom h.symm) ≫ g) (g.app _ ((eqToHom h.symm).app _ z)) := by
  subst h
  simpa using hg

/-- The bar construction of an algebra along a line has a colimit, and tensoring with an object on
one side along the line preserves its colimits. -/
theorem exists_isColimitCylinder_and_preservesColimitOf (hline : C.HasLineBarColimits)
    {s : NerveSection cellularChains (C.lineMonoidal i).diagram}
    (hs : s.PreservesCocartesian (MultiSimplex.inert 1)) :
    (∃ K z, ι₀ ≫ K = Canon.barDiagram s ∧ IsColimitCylinder K z) ∧
      ∀ (L : (C.lineMonoidal i).diagram.obj (op (one 1)) ⟶ (C.lineMonoidal i).diagram.obj (op two))
        (c c' : Cell two) (y), c ≠ c' →
        AreEquivalentMaps (L ≫ (C.lineMonoidal i).diagram.map (cellMap c).op) (const y) →
        AreEquivalentMaps (L ≫ (C.lineMonoidal i).diagram.map (cellMap c').op) (𝟙 _) →
          PreservesColimitOf (L ≫ (C.lineMonoidal i).diagram.map longEdge.op)
            (Canon.barDiagram s) := by
  obtain ⟨K, z, hK₀, hK⟩ := hline i s hs
  have h₀ : ι₀ ≫ K ≫ eqToHom (C.line_one_eq i).symm = Canon.barDiagram s :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hK₀).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans
        (Category.comp_id _))))
  have h₁ := isColimitCylinder_eqToHom (C.line_one_eq i).symm hK.1
  refine ⟨⟨_, _, h₀, h₁⟩, fun L c c' y hne hc hc' => ?_⟩
  obtain ⟨x, w, hg⟩ := exists_isTwoSidedTensoring i L hne hc hc'
  have := (C.lineMonoidal i).isQuasicategory (op (one 1))
  exact .of_isColimitCylinder h₀ h₁ (isColimitCylinder_of_eqToHom _ (hK.2 i x w _ hg))

/-- Tensor stable bar colimits along lines give good relative tensor products along lines. -/
theorem hasGoodRelativeTensorProducts (hline : C.HasLineBarColimits) :
    HasGoodRelativeTensorProducts (diagramBase (C.lineMonoidal i).diagram) := by
  have hq : ∀ c, Quasicategory ((C.lineMonoidal i).diagram.obj c) :=
    (C.lineMonoidal i).isQuasicategory
  have := innerFibration_diagramBase hq
  refine ⟨isDeltaMonoidal_diagramBase _, fun A d G hA hG h₀ h₁ => ?_⟩
  obtain ⟨s, rfl⟩ := exists_cellAlg_eq A hA.1
  obtain ⟨⟨K, z, hK₀, hK⟩, hpres⟩ := exists_isColimitCylinder_and_preservesColimitOf i hline
    ((isDeltaAlg_cellAlg_iff s).1 hA)
  let e := underlyingIso (C.lineMonoidal i)
  let bd := Canon.barDiagram s
  have hd : AreEquivalentMaps (barChains ≫ bd) (d ≫ e.hom) :=
    areEquivalentMaps_barDiagram s d G hG h₀ h₁
  refine ⟨?_, fun h x y T e₀ hh hT => ?_⟩
  · obtain ⟨k, v, hk, hkc⟩ := (exists_isColimitCylinder_barChains_iff bd).2 ⟨K, z, hK₀, hK⟩
    obtain ⟨k', z', hk', hk'c⟩ := exists_isColimitCylinder_congr hd hk hkc
    obtain ⟨H', hH', -⟩ := hk'c.exists_homotopy
    refine ⟨k' ≫ e.inv, e.inv.app _ z', ?_, isColimitCocone_iff_isColimitCylinder.2
      ((isColimitCylinder_comp_iso_iff e.symm (by rw [← hH']; exact H'.h₁)).2 hk'c)⟩
    rw [← Category.assoc, hk', Category.assoc, e.hom_inv_id, Category.comp_id]
  have he : e.inv ≫ 𝟙 _ ≫ e.hom = 𝟙 _ := by simp
  have hey : e.inv ≫ const y ≫ e.hom = const (e.hom.app _ y) := by rw [const_comp, comp_const]
  have h₃ : PreservesColimitOf (e.inv ≫ T ≫ e.hom) bd := by
    rcases hT with hT | hT <;> obtain ⟨L, h₁, h₂, h₃⟩ := exists_lift_of_isBinaryTensor _ hT
    · exact (hpres L (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2)) _
        (fun h => absurd (congrFun h 0) (by decide)) (h₂.trans (.of_eq hey))
        (h₁.trans (.of_eq he))).congr_map h₃
    · exact (hpres L (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) _
        (fun h => absurd (congrFun h 0) (by decide)) (h₁.trans (.of_eq hey))
        (h₂.trans (.of_eq he))).congr_map h₃
  have h₄ : PreservesColimitOf (e.inv ≫ T ≫ e.hom) (d ≫ e.hom) :=
    ((preservesColimitOf_barChains_iff _ hK₀ hK).2 h₃).congr_diagram hd
  rw [isColimitCocone_iff_isColimitCylinder] at hh ⊢
  obtain ⟨H', hH', -⟩ := hh.exists_homotopy
  have hx : ι₁ ≫ h = const x := by rw [← hH']; exact H'.h₁
  have h₅ := h₄ (h ≫ e.hom) (e.hom.app _ x) (by rw [← Category.assoc, e₀])
    ((isColimitCylinder_comp_iso_iff e hx).2 hh)
  refine (isColimitCylinder_comp_iso_iff e (by rw [← Category.assoc, hx, const_comp])).1 ?_
  have e' : (h ≫ e.hom) ≫ e.inv ≫ T ≫ e.hom = (h ≫ T) ≫ e.hom := by simp
  have e'' : (e.inv ≫ T ≫ e.hom).app _ (e.hom.app _ x) = e.hom.app _ (T.app _ x) := by
    show e.hom.app _ (T.app _ ((e.hom ≫ e.inv).app _ x)) = _
    rw [Iso.hom_inv_id]
    rfl
  rwa [e', e''] at h₅

/-- **Tensor stable bar colimits along lines.** An `E_n`-monoidal quasicategory `C`, given as a
diagram, has tensor stable bar colimits along lines exactly when every underlying monoidal
infinity-category of its relative nerve has good relative tensor products officially. -/
theorem hasLineBarColimits_iff (C : EnMonoidalQuasicategory.{u} n) :
    C.HasLineBarColimits ↔ ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase C.diagram) k r → HasGoodRelativeTensorProducts r := by
  refine ⟨fun h k W r hr => (hasGoodRelativeTensorProducts_iff_hasBarColimits C k hr).2
    ((hasGoodRelativeTensorProducts_diagramBase_iff (C.lineMonoidal k)).1
      (hasGoodRelativeTensorProducts k h)), fun h => ?_⟩
  have hk : ∀ k, IsUnderlyingMonoidal (diagramBase C.diagram) k
      (diagramBase (C.lineMonoidal k).diagram) := fun k =>
    ⟨isDeltaMonoidal_diagramBase C, _, isPullback_lineNerve C.diagram k⟩
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact fun k => k.elim0
  · exact hasLineBarColimits_of_hasBarColimits hn C fun k =>
      (hasGoodRelativeTensorProducts_iff_hasBarColimits C k (hk k)).1 (h k _ _ (hk k))

end Published3.Links.LineBarColimits
