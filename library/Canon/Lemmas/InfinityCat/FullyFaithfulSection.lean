import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalComparison
import Canon.Lemmas.InfinityCat.PathFibreProduct.StrictCones

/-!
# Full faithfulness at a section

Let `f : W ⟶ M` be a left fibration of left fibrations over a quasicategory `B` and `s` a section
of `W`.  The vertical paths of `W` are a left fibration over the pairs of points of `W` with a
path between their images in `M`.  If its fibres over the pairs `(s z, s z)` with a loop at
`f (s z)` are contractible, that is if `f` is fully faithful at the section, then the points of
`W` that receive an edge from `s` form a trivial fibration over the points of `M` that receive one
from `f ∘ s`.  For stacks of torsors this reduces a comparison to automorphisms of the trivial
torsor.

## Main results

* `SSet.leftFibrations.leftFibrations_pathsToFibreProduct`: paths over pairs with a path below.
* `SSet.leftFibrations.rlp_monomorphisms_reached_of_section`: the trivial fibration.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}} {W M : Over B} (f : W ⟶ M)

/-- A vertical path gives its ends and its image. -/
def pathsToFibreProduct : SSet.VerticalPath W.hom ⟶
    pullback (imagesOfPair f f) (SSet.VerticalPath.ends M.hom) :=
  pullback.lift (SSet.VerticalPath.ends W.hom) (SSet.VerticalPath.map f.left (Over.w f)) (by
    apply pullback.hom_ext
    · simp only [imagesOfPair, Category.assoc, pullback.lift_fst, SSet.VerticalPath.ends_fst,
        SSet.VerticalPath.ends_fst_assoc, SSet.VerticalPath.map_source]
    · simp only [imagesOfPair, Category.assoc, pullback.lift_snd, SSet.VerticalPath.ends_snd,
        SSet.VerticalPath.ends_snd_assoc, SSet.VerticalPath.map_target])

end InfinityCat

namespace SSet.leftFibrations

open InfinityCat VerticalPath

variable {B : SSet.{u}} {W M : Over B}

/-- The vertical paths of the source of a left fibration are a left fibration over pairs of their
ends with a path between the images. -/
theorem leftFibrations_pathsToFibreProduct (f : W ⟶ M) (hf : leftFibrations f.left) :
    leftFibrations (pathsToFibreProduct f) := by
  intro Z V j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let i : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := ∂Δ[1].ι
  let P₁ := pullback.fst (imagesOfPair f f) (ends M.hom)
  let a := bot ≫ P₁ ≫ pullback.fst W.hom W.hom
  let b := bot ≫ P₁ ≫ pullback.snd W.hom W.hom
  let H := bot ≫ pullback.snd (imagesOfPair f f) (ends M.hom)
  have hHa : H ≫ source M.hom = a ≫ f.left := by
    simp only [H, a, P₁, Category.assoc]
    rw [← ends_fst, ← pullback.condition_assoc,
      show imagesOfPair f f ≫ pullback.fst M.hom M.hom = _ from pullback.lift_fst _ _ _]
  have hHb : H ≫ target M.hom = b ≫ f.left := by
    simp only [H, b, P₁, Category.assoc]
    rw [← ends_snd, ← pullback.condition_assoc,
      show imagesOfPair f f ≫ pullback.snd M.hom M.hom = _ from pullback.lift_snd _ _ _]
  have hta : top ≫ source W.hom = j ≫ a := by
    simp only [a, P₁, ← reassoc_of% sq.w, pathsToFibreProduct, pullback.lift_fst_assoc, ends_fst]
  have htb : top ≫ target W.hom = j ≫ b := by
    simp only [b, P₁, ← reassoc_of% sq.w, pathsToFibreProduct, pullback.lift_fst_assoc, ends_snd]
  have htH : top ≫ VerticalPath.map f.left (Over.w f) = j ≫ H := by
    simp only [H, ← reassoc_of% sq.w, pathsToFibreProduct, pullback.lift_snd]
  let u : V ⊗ (∂Δ[1] : SSet.{u}) ⟶ W.left :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      Eventual.endsDesc (Z := Δ[0]) (fst V _ ≫ a) (fst V _ ≫ b)
  have hend : ∀ ε, Eventual.endIncl V ε ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
      lift (𝟙 V) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        Eventual.endIncl V ε ▷ Δ[0] := fun ε ↦ rfl
  have hu₀ : Eventual.endIncl V 0 ≫ u = a := by
    rw [← Category.assoc, hend, Category.assoc, Eventual.endIncl_zero_endsDesc, lift_fst_assoc,
      Category.id_comp]
  have hu₁ : Eventual.endIncl V 1 ≫ u = b := by
    rw [← Category.assoc, hend, Category.assoc, Eventual.endIncl_one_endsDesc, lift_fst_assoc,
      Category.id_comp]
  have hu : u ≫ f.left = V ◁ i ≫ H ▷ Δ[1] ≫ ev M.hom := by
    apply Eventual.ends_hom_ext'
    intro ε
    fin_cases ε
    · change Eventual.endIncl V 0 ≫ _ = Eventual.endIncl V 0 ≫ _
      rw [reassoc_of% hu₀, ← Category.assoc, (Eventual.endIncl_whiskerLeft V).1, ← comp_source,
        hHa]
    · change Eventual.endIncl V 1 ≫ _ = Eventual.endIncl V 1 ≫ _
      rw [reassoc_of% hu₁, ← Category.assoc, (Eventual.endIncl_whiskerLeft V).2, ← comp_target,
        hHb]
  have hzu : (Z ◁ i) ≫ (top ▷ Δ[1]) ≫ ev W.hom = (j ▷ _) ≫ u := by
    apply Eventual.ends_hom_ext'
    intro ε
    fin_cases ε
    · change Eventual.endIncl Z 0 ≫ _ = Eventual.endIncl Z 0 ≫ _
      rw [← Category.assoc, (Eventual.endIncl_whiskerLeft Z).1, ← comp_source, hta,
        reassoc_of% (show Eventual.endIncl Z 0 ≫ j ▷ (∂Δ[1] : SSet.{u}) =
          j ≫ Eventual.endIncl V 0 from rfl), hu₀]
    · change Eventual.endIncl Z 1 ≫ _ = Eventual.endIncl Z 1 ≫ _
      rw [← Category.assoc, (Eventual.endIncl_whiskerLeft Z).2, ← comp_target, htb,
        reassoc_of% (show Eventual.endIncl Z 1 ≫ j ▷ (∂Δ[1] : SSet.{u}) =
          j ≫ Eventual.endIncl V 1 from rfl), hu₁]
  obtain ⟨L, hL, hLu, hLv⟩ := hf.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj))
    ((β_ _ _).hom ≫ H ▷ Δ[1] ≫ ev M.hom) ((β_ _ _).hom ≫ u)
    ((β_ _ _).hom ≫ (top ▷ Δ[1]) ≫ ev W.hom)
    (by rw [Category.assoc, hu, BraidedCategory.braiding_naturality_left_assoc])
    (by
      rw [Category.assoc, Category.assoc, ← map_ev f.left (Over.w f), ← comp_whiskerRight_assoc,
        htH, comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right_assoc])
    (by
      rw [BraidedCategory.braiding_naturality_left_assoc, hzu,
        BraidedCategory.braiding_naturality_right_assoc])
  have hLp : ((β_ V Δ[1]).hom ≫ L) ≫ W.hom = fst _ _ ≫ H ≫ proj M.hom := by
    rw [← Over.w f, Category.assoc, reassoc_of% hL, ev_comp, whiskerRight_fst_assoc,
      SymmetricCategory.symmetry_assoc]
  refine ⟨⟨⟨curry W.hom ((β_ _ _).hom ≫ L) hLp, VerticalPath.hom_ext W.hom ?_, ?_⟩⟩⟩
  · rw [comp_whiskerRight_assoc, whiskerRight_curry_ev,
      BraidedCategory.braiding_naturality_left_assoc, hLv, SymmetricCategory.symmetry_assoc]
  · have hLu' : (V ◁ i) ≫ (β_ V Δ[1]).hom ≫ L = u := by
      rw [BraidedCategory.braiding_naturality_right_assoc, hLu, SymmetricCategory.symmetry_assoc]
    rw [pathsToFibreProduct]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have ha' : ι₀ ≫ (β_ V Δ[1]).hom ≫ L = a := by
        rw [← (Eventual.endIncl_whiskerLeft V).1, Category.assoc, hLu', hu₀]
      have hb' : ι₁ ≫ (β_ V Δ[1]).hom ≫ L = b := by
        rw [← (Eventual.endIncl_whiskerLeft V).2, Category.assoc, hLu', hu₁]
      have ha := (comp_source W.hom _).trans
        ((congrArg (ι₀ ≫ ·) (whiskerRight_curry_ev W.hom _ hLp)).trans ha')
      have hb := (comp_target W.hom _).trans
        ((congrArg (ι₁ ≫ ·) (whiskerRight_curry_ev W.hom _ hLp)).trans hb')
      apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ends_fst _)).trans
          (ha.trans (Category.assoc _ _ _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ends_snd _)).trans
          (hb.trans (Category.assoc _ _ _).symm))
    · rw [Category.assoc, pullback.lift_snd]
      refine VerticalPath.hom_ext M.hom ?_
      rw [comp_whiskerRight_assoc, map_ev, ← Category.assoc, whiskerRight_curry_ev,
        Category.assoc, hL, SymmetricCategory.symmetry_assoc]

/-- An edge out of a value of a section is followed, over an identity, from the value of the
section at the image of its end. -/
theorem exists_vertical_edge_from_section {X : SSet.{u}} {p : X ⟶ B} (hp : leftFibrations p)
    {s : B ⟶ X} (hs : s ≫ p = 𝟙 B) {z₀ : B _⦋0⦌} {x : X _⦋0⦌} (e : Edge (s.app _ z₀) x) :
    ∃ l : Edge (s.app _ (p.app _ x)) x, p.app _ l.edge = (Edge.id (p.app _ x)).edge := by
  have hps : ∀ {n : ℕ} (a : B _⦋n⦌), p.app _ (s.app _ a) = a := fun a =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) a
  let b := p.app _ e.edge
  have hb₀ : B.δ 1 b = z₀ := by
    rw [← δ_naturality_apply, e.src_eq, hps]
  have hb₁ : B.δ 0 b = p.app _ x := by
    rw [← δ_naturality_apply, e.tgt_eq]
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle (s.app _ b) e.edge (B.σ 1 b)
    (by rw [← δ_naturality_apply, hb₀, e.src_eq])
    (by
      rw [hps]
      exact δ_comp_σ_succ_apply (1 : Fin 2) b)
    (δ_comp_σ_self_apply (1 : Fin 2) b)
  refine ⟨Edge.mk (X.δ 0 τ) ?_ ?_, ?_⟩
  · refine (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans ?_)
    rw [← δ_naturality_apply, hb₁]
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans e.tgt_eq)
  · change p.app _ (X.δ 0 τ) = _
    rw [δ_naturality_apply, hτ, Edge.id_edge, ← hb₁]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl b

/-- An edge over an identity is invertible. -/
theorem isInvertibleEdge_of_map_id {X : SSet.{u}} [Quasicategory B] {p : X ⟶ B}
    (hp : leftFibrations p) {e : X _⦋1⦌} {z : B _⦋0⦌} (h : p.app _ e = (Edge.id z).edge) :
    X.IsInvertibleEdge e :=
  hp.isInvertibleEdge_of_map (h ▸ ⟨(Edge.InvStruct.invStructId z).ofEq rfl⟩)

/-- An invertible edge has an invertible edge back. -/
theorem exists_invertible_edge_back {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y)
    (he : X.IsInvertibleEdge e.edge) : ∃ e' : Edge y x, X.IsInvertibleEdge e'.edge := by
  obtain ⟨I⟩ := he
  let I' : e.InvStruct := I.ofEq rfl
  exact ⟨I'.inv, ⟨({ inv := e, homInvId := I'.invHomId, invHomId := I'.homInvId } :
    I'.inv.InvStruct).ofEq rfl⟩⟩

/-- In a left fibration over a quasicategory, the fillers in a fibre give fillers in the fibre
over the start of an invertible edge ending there. -/
theorem exists_filler_of_invertible_edge {X T : SSet.{u}} [Quasicategory T] {q : X ⟶ T}
    (hq : leftFibrations q) {t t' : T _⦋0⦌} (e : Edge t t') (he : T.IsInvertibleEdge e.edge)
    (h : ∀ (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ X), u ≫ q = SSet.const t' →
      ∃ w : Δ[n] ⟶ X, ∂Δ[n].ι ≫ w = u ∧ w ≫ q = SSet.const t')
    (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ X) (hu : u ≫ q = SSet.const t) :
    ∃ w : Δ[n] ⟶ X, ∂Δ[n].ι ≫ w = u ∧ w ≫ q = SSet.const t := by
  let l : Δ[1] ⟶ T := yonedaEquiv.symm e.edge
  have hvert : ∀ i : Fin 2, l.app _ (stdSimplex.obj₀Equiv.symm i.rev) = T.δ i e.edge := fun i =>
    ((congrArg (l.app _) (stdSimplex.obj₀Equiv.injective (by fin_cases i <;> rfl))).trans
      (δ_naturality_apply l i (stdSimplex.objEquiv.symm (𝟙 _)))).trans
        (congrArg (T.δ i) (yonedaEquiv.apply_symm_apply e.edge))
  have hl₀ : l.app _ (stdSimplex.obj₀Equiv.symm 0) = t := (hvert 1).trans e.src_eq
  have hl₁ : l.app _ (stdSimplex.obj₀Equiv.symm 1) = t' := (hvert 0).trans e.tgt_eq
  obtain ⟨L, hL, hL₀⟩ := hq.exists_homotopy_lift₀ (snd _ _ ≫ l) u
    (by rw [hu, ← Category.assoc, ι₀_snd, SSet.const_comp, hl₀])
  obtain ⟨w₁, hw₁, hw₁q⟩ := h n (ι₁ ≫ L)
    (by rw [Category.assoc, hL, ← Category.assoc, ι₁_snd, SSet.const_comp, hl₁])
  obtain ⟨G, hG, hG₁, hGq⟩ := hq.exists_homotopy_lift_one (Y := Δ[n]) (∂Δ[n]) (fst _ _ ≫ l)
    ((β_ _ _).hom ≫ L) w₁
    (by
      rw [Category.assoc, hL, whiskerLeft_fst_assoc, ← Category.assoc]
      rfl)
    (by
      rw [← Category.assoc (lift _ _), show lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
        (𝟙 (∂Δ[n] : SSet.{u})) ≫ (β_ _ _).hom = ι₁ from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hw₁])
    (by rw [hw₁q, lift_fst_assoc, SSet.const_comp, hl₁])
    fun b => by
      rw [lift_fst_assoc, Category.id_comp]
      exact (yonedaEquiv.apply_symm_apply e.edge).symm ▸ he
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G, ?_, ?_⟩
  · have e₀ : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
        ι₀ ≫ (β_ _ _).hom ≫ (Δ[1] ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, e₀, Category.assoc, Category.assoc, hG, ← Category.assoc (β_ _ _).hom,
      SymmetricCategory.symmetry, Category.id_comp, hL₀]
  · rw [Category.assoc, hGq, lift_fst_assoc, SSet.const_comp, hl₀]

/-- The points that receive an edge from a section receive edges onward. -/
theorem reached_of_edge {X : SSet.{u}} [Quasicategory X] (s : B ⟶ X) {x y : X _⦋0⦌} (e : Edge x y)
    (hx : ∃ z, Nonempty (Edge (s.app _ z) x)) : ∃ z, Nonempty (Edge (s.app _ z) y) := by
  obtain ⟨z, ⟨e₀⟩⟩ := hx
  obtain ⟨e₁, -⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk e₀.toTruncated ≫
      Truncated.HomotopyCategory.homMk e.toTruncated)
  exact ⟨z, ⟨e₁⟩⟩

variable [Quasicategory B] (hW : leftFibrations W.hom) (hM : leftFibrations M.hom) (f : W ⟶ M)
  (hf : leftFibrations f.left) (s : B ⟶ W.left) (hs : s ≫ W.hom = 𝟙 B)
  (hloop : ∀ (z : B _⦋0⦌)
    (v : (pullback (imagesOfPair f f) (VerticalPath.ends M.hom)) _⦋0⦌),
    (pullback.fst (imagesOfPair f f) (VerticalPath.ends M.hom) ≫
      pullback.fst W.hom W.hom).app _ v = s.app _ z →
    (pullback.fst (imagesOfPair f f) (VerticalPath.ends M.hom) ≫
      pullback.snd W.hom W.hom).app _ v = s.app _ z →
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (pathsToFibreProduct f) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)))

include hW hM hf hs hloop

/-- Full faithfulness at a section gives contractibility of the part of the fibre over a value of
the section that the section reaches. -/
theorem exists_filler_over_section (z : B _⦋0⦌) (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ W.left)
    (hu : u ≫ f.left = SSet.const (f.left.app _ (s.app _ z)))
    (huP : ∀ a : (∂Δ[n] : SSet.{u}) _⦋0⦌, ∃ z₀, Nonempty (Edge (s.app _ z₀) (u.app _ a))) :
    ∃ w : Δ[n] ⟶ W.left, ∂Δ[n].ι ≫ w = u ∧ w ≫ f.left = SSet.const (f.left.app _ (s.app _ z)) ∧
      ∀ a : (Δ[n] : SSet.{u}) _⦋0⦌, ∃ z₀, Nonempty (Edge (s.app _ z₀) (w.app _ a)) := by
  let P₁ := pullback.fst (imagesOfPair f f) (VerticalPath.ends M.hom)
  let G := pathsToFibreProduct f
  have hG : leftFibrations G := leftFibrations_pathsToFibreProduct f hf
  have hP₁ : leftFibrations P₁ := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ _).flip hM.leftFibrations_ends
  have hπ : leftFibrations (pullback.fst W.hom W.hom ≫ W.hom) :=
    leftFibrations.comp (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback W.hom W.hom).flip hW) hW
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have := hπ.innerFibration
  have : Quasicategory (pullback W.hom W.hom) :=
    quasicategory_of_innerFibration (pullback.fst W.hom W.hom ≫ W.hom)
  have := hP₁.innerFibration
  have : Quasicategory (pullback (imagesOfPair f f) (VerticalPath.ends M.hom)) :=
    quasicategory_of_innerFibration P₁
  have hσ : ∀ z : B _⦋0⦌, W.hom.app _ (s.app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) z
  -- the fibres of `G` over the pairs in question are contractible
  let S : Set ((pullback (imagesOfPair f f) (VerticalPath.ends M.hom)) _⦋0⦌) :=
    {v | (∃ z₀, Nonempty (Edge (s.app _ z₀) ((P₁ ≫ pullback.fst W.hom W.hom).app _ v))) ∧
      (P₁ ≫ pullback.snd W.hom W.hom).app _ v = s.app _ z}
  have hS : ∀ v ∈ S, ∀ (m : ℕ) (u : (∂Δ[m] : SSet.{u}) ⟶ VerticalPath W.hom),
      u ≫ G = SSet.const v → ∃ w, ∂Δ[m].ι ≫ w = u ∧ w ≫ G = SSet.const v := by
    rintro v ⟨⟨z₀, ⟨e₀⟩⟩, hv⟩
    let x := (P₁ ≫ pullback.fst W.hom W.hom).app _ v
    have hx : W.hom.app _ x = z := by
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (P₁ ≫ ·) (pullback.condition (f := W.hom) (g := W.hom))) (op ⦋0⦌)) v
      exact e.trans ((congrArg (W.hom.app _) hv).trans (hσ z))
    have key := exists_vertical_edge_from_section hW hs e₀
    rw [hx] at key
    obtain ⟨l, hl⟩ := key
    have hc : yonedaEquiv.symm l.edge ≫ W.hom = SSet.const (s.app _ z) ≫ W.hom := by
      rw [SSet.const_comp, hσ, ← Edge.toMap_id, Edge.toMap, yonedaEquiv_symm_comp, hl]
    let E := yonedaEquiv (pullback.lift (yonedaEquiv.symm l.edge) (SSet.const (s.app _ z)) hc :
      Δ[1] ⟶ pullback W.hom W.hom)
    have hEfst : (pullback.fst W.hom W.hom).app _ E = l.edge := by
      rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have hEsnd : (pullback.snd W.hom W.hom).app _ E = (Edge.id (s.app _ z)).edge := by
      rw [← yonedaEquiv_comp, pullback.lift_snd, ← Edge.toMap_id, Edge.toMap,
        Equiv.apply_symm_apply]
    have hE : (pullback W.hom W.hom).δ 0 E = P₁.app _ v := by
      apply yonedaEquiv.symm.injective
      refine pullback.hom_ext ?_ ?_ <;>
        rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, δ_naturality_apply]
      · rw [hEfst, l.tgt_eq]
        rfl
      · rw [hEsnd, (Edge.id _).tgt_eq]
        exact congrArg _ hv.symm
    obtain ⟨e, he₀, he⟩ := hP₁.exists_edge_to_of_invertible v E hE
      (isInvertibleEdge_of_map_id hπ (z := z) (by
        rw [NatTrans.comp_app_apply, hEfst, hl]))
    let v₀ := (pullback (imagesOfPair f f) (VerticalPath.ends M.hom)).δ 1 e
    have hfib : ∀ (m : ℕ) (u : (∂Δ[m] : SSet.{u}) ⟶ VerticalPath W.hom),
        u ≫ G = SSet.const v₀ →
          ∃ w, ∂Δ[m].ι ≫ w = u ∧ w ≫ G = SSet.const v₀ := by
      intro m u hu
      have := hloop (W.hom.app _ x) v₀ (by
        rw [δ_naturality_apply, NatTrans.comp_app_apply, he, hEfst, l.src_eq, hx]) (by
        rw [δ_naturality_apply, NatTrans.comp_app_apply, he, hEsnd, (Edge.id _).src_eq, hx])
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
      have sq : CommSq (pullback.lift u (SSet.stdSimplex.isTerminalObj₀.from _)
          (by rw [hu, SSet.comp_const])) (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
          (pullback.snd G (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ _))
          (SSet.stdSimplex.isTerminalObj₀.from _) :=
        ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      exact ⟨sq.lift ≫ pullback.fst _ _, by rw [← Category.assoc, sq.fac_left, pullback.lift_fst],
        (Category.assoc _ _ _).trans ((congrArg (sq.lift ≫ ·) pullback.condition).trans
          ((congrArg (sq.lift ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)))⟩
    obtain ⟨e', he'⟩ := exists_invertible_edge_back (Edge.mk e rfl he₀)
      (hP₁.isInvertibleEdge_of_map (he ▸ isInvertibleEdge_of_map_id hπ (z := z) (by
        rw [NatTrans.comp_app_apply, hEfst, hl])))
    exact fun m u hu => exists_filler_of_invertible_edge hG e' he' hfib m u hu
  let T : SSet.{u} := (InfinityCat.fullSubcomplex _ S : SSet.{u})
  let ιT : T ⟶ pullback (imagesOfPair f f) (VerticalPath.ends M.hom) :=
    (InfinityCat.fullSubcomplex _ S).ι
  have hGT : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd G ιT) := by
    have hsnd : leftFibrations (pullback.snd G ιT) := MorphismProperty.of_isPullback
      (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback G ιT) hG
    refine hsnd.rlp_monomorphisms_of_fibres fun t m u hu => ?_
    obtain ⟨w, hw, hwG⟩ := hS _ ((vertex_mem_fullSubcomplex_iff _).1 t.2) m (u ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hu, SSet.const_comp]; rfl)
    refine ⟨pullback.lift w (SSet.const t) (by rw [hwG, SSet.const_comp]; rfl), ?_,
      pullback.lift_snd _ _ _⟩
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hw]
    · rw [Category.assoc, pullback.lift_snd, SSet.comp_const, hu]
  -- the boundary with its constant pair of end and path
  let y := f.left.app _ (s.app _ z)
  have hy : M.hom.app _ y = z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) _) _).trans (hσ z)
  have huW : u ≫ W.hom = SSet.const (s.app _ z) ≫ W.hom := by
    rw [← Over.w f, reassoc_of% hu, SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const (hy.trans ?_)
    rw [Over.w f]
    exact (hσ z).symm
  let bot : (∂Δ[n] : SSet.{u}) ⟶ pullback (imagesOfPair f f) (VerticalPath.ends M.hom) :=
    pullback.lift (pullback.lift u (SSet.const (s.app _ z)) huW)
      ((SSet.const y : (∂Δ[n] : SSet.{u}) ⟶ M.left) ≫ VerticalPath.refl M.hom) (by
        apply pullback.hom_ext
        · simp only [imagesOfPair, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            ends_fst, refl_source, Category.comp_id]
          exact hu
        · simp only [imagesOfPair, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
            ends_snd, refl_target, Category.comp_id]
          exact SSet.const_comp _ _)
  have hbot : ∀ a, bot.app _ a ∈ S := fun a => by
    constructor
    · obtain ⟨z₀, he⟩ := huP a
      refine ⟨z₀, ?_⟩
      have e : bot ≫ P₁ ≫ pullback.fst W.hom W.hom = u := by
        simp only [bot, P₁, pullback.lift_fst_assoc, pullback.lift_fst]
      rw [← NatTrans.comp_app_apply, e]
      exact he
    · have e : bot ≫ P₁ ≫ pullback.snd W.hom W.hom = SSet.const (s.app _ z) := by
        simp only [bot, P₁, pullback.lift_fst_assoc, pullback.lift_snd]
      rw [← NatTrans.comp_app_apply, e, SSet.const_app_vertex]
  let bot₀ : (∂Δ[n] : SSet.{u}) ⟶ T := Subcomplex.lift bot (range_le_fullSubcomplex _ hbot)
  have := hGT (initial.to (∂Δ[n] : SSet.{u})) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to (pullback G ιT)) (initial.to (∂Δ[n] : SSet.{u}))
      (pullback.snd G ιT) bot₀ := ⟨initial.hom_ext _ _⟩
  let top := sq.lift ≫ pullback.fst G ιT
  have htop : top ≫ G = bot := by
    rw [Category.assoc, pullback.condition, reassoc_of% sq.fac_right]
    exact Subcomplex.lift_ι _ _
  let L' := top ▷ Δ[1] ≫ ev W.hom
  have hL'₀ : ι₀ ≫ L' = u := by
    have e : G ≫ P₁ ≫ pullback.fst W.hom W.hom = source W.hom := by
      simp only [G, P₁, pathsToFibreProduct, pullback.lift_fst_assoc, ends_fst]
    rw [← comp_source, ← e, reassoc_of% htop]
    simp only [bot, P₁, pullback.lift_fst_assoc, pullback.lift_fst]
  have hL'₁ : ι₁ ≫ L' = SSet.const (s.app _ z) := by
    have e : G ≫ P₁ ≫ pullback.snd W.hom W.hom = target W.hom := by
      simp only [G, P₁, pathsToFibreProduct, pullback.lift_fst_assoc, ends_snd]
    rw [← comp_target, ← e, reassoc_of% htop]
    simp only [bot, P₁, pullback.lift_fst_assoc, pullback.lift_snd]
  have hL'f : L' ≫ f.left = fst _ _ ≫ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
      (SSet.const y : Δ[n] ⟶ M.left) := by
    have e : top ≫ VerticalPath.map f.left (Over.w f) =
        (SSet.const y : (∂Δ[n] : SSet.{u}) ⟶ M.left) ≫ VerticalPath.refl M.hom := by
      refine Eq.trans ?_ ((congrArg (· ≫ pullback.snd _ _) htop).trans (pullback.lift_snd _ _ _))
      simp only [G, Category.assoc, pathsToFibreProduct, pullback.lift_snd]
    rw [Category.assoc, ← map_ev f.left (Over.w f), ← comp_whiskerRight_assoc, e,
      comp_whiskerRight_assoc, VerticalPath.refl, whiskerRight_curry_ev, whiskerRight_fst]
    simp only [SSet.comp_const]
  obtain ⟨L, hL, hLu, hL₁⟩ := hf.exists_homotopy_lift_one_of_const
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (SSet.const y) L' (SSet.const (s.app _ z))
    hL'f (SSet.const_comp _ _) (by rw [hL'₁, SSet.comp_const])
  refine ⟨ι₀ ≫ L, ?_, ?_, fun a => ⟨z, ?_⟩⟩
  · rw [← hL'₀, ← hLu, ι₀_comp_assoc]
  · rw [Category.assoc, hL, ι₀_fst_assoc]
  · -- the component of the homotopy at a vertex runs into the section and is invertible
    let m : Δ[1] ⟶ W.left := lift (SSet.const a) (𝟙 _) ≫ L
    have hm : m ≫ W.hom = SSet.const z := by
      rw [← Over.w f, Category.assoc, reassoc_of% hL, lift_fst_assoc, SSet.const_comp,
        NatTrans.comp_app_apply, SSet.const_app_vertex, hy]
    have hm₀ : W.left.δ 1 (yonedaEquiv m) = (ι₀ ≫ L).app _ a := δ_one_component L a
    have hm₁ : W.left.δ 0 (yonedaEquiv m) = s.app _ z :=
      (δ_zero_component L a).trans (by rw [hL₁, SSet.const_app_vertex])
    obtain ⟨m', -⟩ := exists_invertible_edge_back (Edge.mk (yonedaEquiv m) hm₀ hm₁)
      (isInvertibleEdge_of_map_id hW (z := z) (by
        change W.hom.app _ (yonedaEquiv m) = _
        rw [← yonedaEquiv_comp, hm, ← Edge.toMap_id, Edge.toMap, Equiv.apply_symm_apply]))
    exact ⟨m'⟩

/-- **Full faithfulness at a section.**  If a left fibration `f` of left fibrations is fully
faithful at the section `s`, the points that receive an edge from `s` form a trivial fibration
over those that receive one from `f ∘ s`. -/
theorem rlp_monomorphisms_reached_of_section :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((InfinityCat.fullSubcomplex
          (pullback f.left (InfinityCat.fullSubcomplex M.left
            {y | ∃ z, Nonempty (Edge ((s ≫ f.left).app _ z) y)}).ι)
          {x | (pullback.fst f.left (InfinityCat.fullSubcomplex M.left
            {y | ∃ z, Nonempty (Edge ((s ≫ f.left).app _ z) y)}).ι).app _ x ∈
              {x | ∃ z, Nonempty (Edge (s.app _ z) x)}}).ι ≫
        pullback.snd f.left (InfinityCat.fullSubcomplex M.left
          {y | ∃ z, Nonempty (Edge ((s ≫ f.left).app _ z) y)}).ι) := by
  let P : Set (W.left _⦋0⦌) := {x | ∃ z, Nonempty (Edge (s.app _ z) x)}
  let Q : Set (M.left _⦋0⦌) := {y | ∃ z, Nonempty (Edge ((s ≫ f.left).app _ z) y)}
  let ιQ : (InfinityCat.fullSubcomplex M.left Q : SSet.{u}) ⟶ M.left :=
    (InfinityCat.fullSubcomplex M.left Q).ι
  let p : pullback f.left ιQ ⟶ W.left := pullback.fst f.left ιQ
  let q : pullback f.left ιQ ⟶ (InfinityCat.fullSubcomplex M.left Q : SSet.{u}) :=
    pullback.snd f.left ιQ
  let PF : Set ((pullback f.left ιQ) _⦋0⦌) := {x | p.app _ x ∈ P}
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have := hM.innerFibration
  have : Quasicategory M.left := quasicategory_of_innerFibration M.hom
  have hιP : leftFibrations (InfinityCat.fullSubcomplex W.left P).ι :=
    leftFibrations_fullSubcomplex_ι P fun _ _ e hx => reached_of_edge s e hx
  let qP : (InfinityCat.fullSubcomplex W.left P : SSet.{u}) ⟶ M.left :=
    (InfinityCat.fullSubcomplex W.left P).ι ≫ f.left
  have hqP : leftFibrations qP := leftFibrations.comp hιP hf
  have hσ : (s ≫ f.left) ≫ M.hom = 𝟙 B := by rw [Category.assoc, Over.w f, hs]
  -- fillers over the section, hence over every point that it reaches
  have hfill : ∀ y ∈ Q, ∀ (n : ℕ)
      (u : (∂Δ[n] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex W.left P : SSet.{u})),
      u ≫ qP = SSet.const y → ∃ w, ∂Δ[n].ι ≫ w = u ∧ w ≫ qP = SSet.const y := by
    rintro y ⟨z₀, ⟨e₀⟩⟩
    obtain ⟨l, hl⟩ := exists_vertical_edge_from_section hM hσ e₀
    obtain ⟨l', hl'⟩ := exists_invertible_edge_back l (isInvertibleEdge_of_map_id hM hl)
    refine exists_filler_of_invertible_edge hqP l' hl' fun n u hu => ?_
    obtain ⟨w, hw, hwf, hwP⟩ := exists_filler_over_section hW hM f hf s hs hloop
      (M.hom.app _ y) n (u ≫ (InfinityCat.fullSubcomplex W.left P).ι)
      ((Category.assoc _ _ _).trans hu)
      fun a => (vertex_mem_fullSubcomplex_iff _).1 (u.app _ a).2
    exact ⟨Subcomplex.lift w (range_le_fullSubcomplex _ hwP),
      (cancel_mono (InfinityCat.fullSubcomplex W.left P).ι).1 hw, hwf⟩
  have hι : leftFibrations (InfinityCat.fullSubcomplex _ PF).ι :=
    leftFibrations_fullSubcomplex_ι PF fun _ _ e hx => reached_of_edge s (e.map p) hx
  refine (leftFibrations.comp hι (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback f.left ιQ) hf)).rlp_monomorphisms_of_fibres fun y n u hu => ?_
  let u₀ : (∂Δ[n] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex W.left P : SSet.{u}) :=
    Subcomplex.lift (u ≫ (InfinityCat.fullSubcomplex _ PF).ι ≫ p)
      (range_le_fullSubcomplex _ fun a =>
        show (u.app _ a).1 ∈ PF from (vertex_mem_fullSubcomplex_iff _).1 (u.app _ a).2)
  obtain ⟨w, hw, hwq⟩ := hfill _ ((vertex_mem_fullSubcomplex_iff _).1 y.2) n u₀ (by
    change (u ≫ (InfinityCat.fullSubcomplex _ PF).ι ≫ p) ≫ f.left = _
    simp only [p, Category.assoc, pullback.condition]
    refine Eq.trans ?_ ((congrArg (· ≫ ιQ) hu).trans (SSet.const_comp _ _))
    simp only [Category.assoc])
  let w' : Δ[n] ⟶ pullback f.left ιQ :=
    pullback.lift (w ≫ (InfinityCat.fullSubcomplex W.left P).ι) (SSet.const y)
      ((Category.assoc _ _ _).trans (hwq.trans (SSet.const_comp (X := Δ[n]) y ιQ).symm))
  refine ⟨Subcomplex.lift w' (range_le_fullSubcomplex _ fun a => ?_), ?_, ?_⟩
  · change (w' ≫ p).app _ a ∈ P
    rw [pullback.lift_fst]
    exact (vertex_mem_fullSubcomplex_iff _).1 (w.app _ a).2
  · refine (cancel_mono (InfinityCat.fullSubcomplex _ PF).ι).1 (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc]
      refine (congrArg (∂Δ[n].ι ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw).trans rfl)
    · rw [Category.assoc, Category.assoc]
      exact (congrArg (∂Δ[n].ι ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((SSet.comp_const _ _).trans hu.symm)
  · change Subcomplex.lift w' _ ≫ (InfinityCat.fullSubcomplex _ PF).ι ≫ q = _
    rw [← Category.assoc, Subcomplex.lift_ι]
    exact pullback.lift_snd _ _ _

end SSet.leftFibrations
