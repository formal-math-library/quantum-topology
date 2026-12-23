import Canon.HigherFusion.Ribbon.Functors
import Canon.Lemmas.FusionFieldTheory.Components.Basic
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse
import Canon.Lemmas.TangleGeneral.VertexHomotopy

/-!
# Tangles and their cuts to the boxes of cells

A tangle is cut down to any intervals inside its own in exactly one way, so a family of tangles over
the cone on the parameters of a cell has exactly one family of cuts to the boxes of the cell, if its
intervals contain those of the cell over the base of the cone.  Every tangle is at the apex of such
a family, for some cell without parameters.

At every cell the families with their cuts are the tangles in its boxes, up to homotopy: a family
over the cone is pushed to the base, and there its intervals are moved to those of the cell.  Hence
two descriptions of a ribbon category by tangles that agree on tangles and their cuts agree at every
cell through the value at the first vertex of the parameters, and at standard cells through the
reading.

## Main definitions

* `Supplements.cutTo σ S hS`: the part of the tangle `σ` over the intervals `S`.
* `Supplements.ofCell J`: the tangles in the boxes of the cell `J`, as tangles that are their own
  cuts.

## Main results

* `Supplements.existsUnique_isCut`, `Supplements.existsUnique_cutTangle`
* `Supplements.isWeakEquivalence_toCells`
* `Supplements.nonempty_homotopy_ofCell`, `Supplements.nonempty_homotopy_reading`
* `Supplements.exists_cutTangle`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

open AdditionalLemmas

variable {k : Fin 3 → ℕ} {l m n : ℕ}

/-- The part of a tangle over smaller intervals. -/
def cutTo (σ : OrientedTangSimplex k l) (S : ∀ i, IntSimplex (k i) l)
    (hS : ∀ i, IntervalsWithin (σ.I i) (S i)) : OrientedTangSimplex k l where
  I := S
  M := {x ∈ σ.M | x.2 ∈ boxFamily S}
  subset_box _ hx := hx.2
  isBounded := σ.isBounded.subset (Set.image_mono fun _ hx => hx.1)
  isClosed x hx hbox := ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx) fun i =>
    ⟨(hS i 0 x.2.2).1.trans_lt (hbox i).1, (hbox i).2.trans_le (hS i _ x.2.2).2⟩, hbox⟩
  proper K hK hKc := by
    have h : {x ∈ σ.M | x.2 ∈ boxFamily S} ∩ Prod.snd ⁻¹' K = σ.M ∩ Prod.snd ⁻¹' K :=
      Set.ext fun x => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hK h.2⟩, h.2⟩⟩
    rw [h]
    exact σ.proper K (fun q hq i => ⟨(hS i 0 q.2).1.trans_lt (hK hq i).1,
      (hK hq i).2.trans_le (hS i _ q.2).2⟩) hKc
  submersion x hx := σ.simplicial_submersion S x hx.1 hx.2
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0 S
    change IsSubmersiveOnAt _ (Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' boxFamily S)) _ _ _
    rw [Total.image_inter_box σ.M S hW]
    exact (σ.cut_submersive i j x hx.1 ((hS i j _).1.trans h1) (h2.trans (hS i j _).2)).inter_open
      hWo ((hW x).2 hx.2)
  normal := Set.indicator {x ∈ σ.M | x.2 ∈ boxFamily S} σ.normal
  normal_eq_zero _ hx := Set.indicator_of_notMem hx _
  continuousOn_normal := (σ.continuousOn_normal.mono fun _ hx => hx.1).congr
    fun _ hx => Set.indicator_of_mem hx _
  surjective_normal x hx := by
    rw [Set.indicator_of_mem hx]
    exact σ.surjective_normal _ hx.1
  normal_eq_zero_iff x hx v := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0 S
    change _ ↔ _ ∈ tangentSpace (Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' boxFamily S)) _
    rw [Set.indicator_of_mem hx, σ.normal_eq_zero_iff _ hx.1, Total.image_inter_box σ.M S hW,
      tangentSpace_inter_of_isOpen hWo ((hW x).2 hx.2)]

/-- The part of a tangle over smaller intervals is a cut of it. -/
theorem isCut_cutTo (σ : OrientedTangSimplex k l) (S : ∀ i, IntSimplex (k i) l)
    (hS : ∀ i, IntervalsWithin (σ.I i) (S i)) : IsCut σ (cutTo σ S hS) :=
  ⟨hS, rfl, fun _ hx => Set.indicator_of_mem (s := {x ∈ σ.M | x.2 ∈ boxFamily S}) hx _⟩

/-- Two cuts of a tangle to the same intervals are equal. -/
theorem IsCut.eq {σ τ τ' : OrientedTangSimplex k l} (h : IsCut σ τ) (h' : IsCut σ τ')
    (hI : τ.I = τ'.I) : τ = τ' := by
  have hM : τ.M = τ'.M := by rw [h.2.1, h'.2.1, hI]
  exact OrientedTangSimplex.ext_normal (PBordSimplex.ext hI hM) fun x hx =>
    (h.2.2 x hx).trans (h'.2.2 x (hM ▸ hx)).symm

/-- **A tangle has exactly one cut to any intervals inside its own.** -/
theorem existsUnique_isCut (σ : OrientedTangSimplex k l) (S : ∀ i, IntSimplex (k i) l)
    (hS : ∀ i, IntervalsWithin (σ.I i) (S i)) :
    ∃! τ : OrientedTangSimplex k l, τ.I = S ∧ IsCut σ τ :=
  ⟨cutTo σ S hS, ⟨rfl, isCut_cutTo σ S hS⟩, fun _ h => h.2.eq (isCut_cutTo σ S hS) h.1⟩

/-- Cuts restrict along maps of the parameters. -/
theorem IsCut.spatial {σ τ : OrientedTangSimplex k l} (h : IsCut σ τ)
    (f : Fin (m + 1) → Fin (l + 1)) : IsCut (σ.spatial f) (τ.spatial f) := by
  have hM : (τ.spatial f).M = {x ∈ (σ.spatial f).M | x.2 ∈ boxFamily (τ.spatial f).I} := by
    change Total.map f ⁻¹' τ.M = {x ∈ Total.map f ⁻¹' σ.M | _}
    rw [h.2.1]
    rfl
  refine ⟨fun i j s => h.1 i j _, hM, fun x hx => ?_⟩
  rw [OrientedTangSimplex.spatial_normal f τ hx, h.2.2 _ hx,
    OrientedTangSimplex.spatial_normal f σ ((Set.ext_iff.1 hM x).1 hx).1]

/-- Parts of tangles restrict along maps of the parameters. -/
theorem cutTo_spatial (σ : OrientedTangSimplex k l) (f : Fin (m + 1) → Fin (l + 1))
    {σ' : OrientedTangSimplex k m} (hσ : σ.spatial f = σ') {S : ∀ i, IntSimplex (k i) l}
    {S' : ∀ i, IntSimplex (k i) m} (e : ∀ i, (S i).spatial f = S' i)
    (hS : ∀ i, IntervalsWithin (σ.I i) (S i)) (hS' : ∀ i, IntervalsWithin (σ'.I i) (S' i)) :
    (cutTo σ S hS).spatial f = cutTo σ' S' hS' := by
  subst hσ
  exact ((isCut_cutTo σ S hS).spatial f).eq (isCut_cutTo _ S' hS') (funext e)

/-- Every tangle is a cut of itself. -/
theorem isCut_refl (σ : OrientedTangSimplex k l) : IsCut σ σ :=
  ⟨fun _ _ _ => ⟨le_rfl, le_rfl⟩, Set.ext fun x => ⟨fun h => ⟨h, σ.subset_box x h⟩, fun h => h.1⟩,
    fun _ _ => rfl⟩

/-- A cut of a tangle is one of every larger part of it. -/
theorem IsCut.of_within {σ ρ τ : OrientedTangSimplex k l} (h : IsCut σ τ) (hρ : IsCut σ ρ)
    (hI : ∀ i, IntervalsWithin (ρ.I i) (τ.I i)) : IsCut ρ τ := by
  have hM : τ.M = {x ∈ ρ.M | x.2 ∈ boxFamily τ.I} := by
    rw [h.2.1, hρ.2.1]
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, fun i => ⟨(hI i 0 x.2.2).1.trans_lt (hx.2 i).1,
      (hx.2 i).2.trans_le (hI i _ x.2.2).2⟩⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  exact ⟨hI, hM, fun x hx => (h.2.2 x hx).trans (hρ.2.2 x ((Set.ext_iff.1 hM x).1 hx).1).symm⟩

variable {J : BoxCell}

/-- The simplices of tangles with their cuts. -/
abbrev CutTangle (J : BoxCell) (n : ℕ) : Type :=
  {x : ParameterFamily ((BoxCell.toIndex.op ⋙ OrientedTang).obj (op J)) (J.cell.dim + 1) n ×
    TangleFamily J.cell n // IsCutFamily (J := op J) (L := op ⦋n⦌) x}

/-- A family over the cone whose intervals contain those of a cell over the base, with its parts in
the boxes of the cell. -/
def cutTangle (σ : ParameterFamily ((BoxCell.toIndex.op ⋙ OrientedTang).obj (op J))
      (J.cell.dim + 1) n)
    (h : ∀ p (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) i,
      IntervalsWithin ((σ.1 p ((coneBase _).comp θ) η : OrientedTangSimplex J.cell.len p).I i)
        ((J.cell.I i).spatial θ)) : CutTangle J n :=
  ⟨(σ, ⟨fun p θ η => cutTo (σ.1 p ((coneBase _).comp θ) η) (fun i => (J.cell.I i).spatial θ)
      (h p θ η), fun _ _ _ => rfl, fun p q α θ η => cutTo_spatial _ α
        (σ.2 p q α ((coneBase _).comp θ) η)
        (fun i => (IntSimplex.spatial_comp α θ (J.cell.I i)).symm) _ _⟩),
    fun p θ η => isCut_cutTo _ _ (h p θ η)⟩

/-- **A family over the cone whose intervals contain those of a cell over the base has exactly one
family of cuts to the boxes of the cell.** -/
theorem existsUnique_cutTangle (σ : ParameterFamily ((BoxCell.toIndex.op ⋙ OrientedTang).obj (op J))
      (J.cell.dim + 1) n)
    (h : ∀ p (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) i,
      IntervalsWithin ((σ.1 p ((coneBase _).comp θ) η : OrientedTangSimplex J.cell.len p).I i)
        ((J.cell.I i).spatial θ)) :
    ∃! x : CutTangle J n, x.1.1 = σ := by
  refine ⟨cutTangle σ h, rfl, ?_⟩
  rintro ⟨⟨σ', F⟩, hF⟩ rfl
  exact Subtype.ext (Prod.ext rfl (TangleFamily.ext' fun p θ η =>
    IsCut.eq (hF p θ η) (isCut_cutTo _ _ (h p θ η)) (F.2.1 p θ η)))

/-- The tangles in the boxes of a cell, as tangles that are their own cuts. -/
def ofCell (J : BoxCell) : OrientedTang.onCells.obj (op J.cell) ⟶ cutTangles.obj (op J) where
  app L := TypeCat.ofHom fun F : TangleFamily J.cell L.unop.len =>
    (⟨(⟨fun p θ η => F.1 p ((coneRetract _).comp θ) η, fun p q α θ η =>
      F.2.2 p q α ((coneRetract _).comp θ) η⟩, F), fun _ _ _ => isCut_refl _⟩ :
        CutTangle J L.unop.len)
  naturality _ _ _ := rfl

end Supplements

namespace AdditionalLemmas

open Supplements

variable {J : BoxCell} {n p q : ℕ}

/-- The family over the cone of a pair, pushed to the base, with the same cuts. -/
def pushTangle (x : CutTangle J n) (e : Fin (n + 1) →o Fin 2) : CutTangle J n :=
  ⟨(pushFamily x.1.1 e, x.1.2), fun p θ η => by
    change IsCut (x.1.1.1 p (pushBase ((coneBase _).comp θ) (e.comp η)) η) _
    rw [pushBase_coneBase]
    exact x.2 p θ η⟩

/-- The families over the cones pushed to the base, with the same cuts. -/
def flatten (J : BoxCell) : cutTangles.obj (op J) ⟶ cutTangles.obj (op J) where
  app L := TypeCat.ofHom fun x => pushTangle (J := J) (n := L.unop.len) x (OrderHom.const _ 1)
  naturality _ _ _ := rfl

/-- Pushing the families over the cones to the base is homotopic to the identity. -/
theorem mk_flatten (J : BoxCell) :
    HomotopyClass.mk (flatten J) = HomotopyClass.mk (𝟙 (cutTangles.obj (op J))) := by
  let h : cutTangles.obj (op J) ⊗ (Δ[1] : SSet.{0}) ⟶ cutTangles.obj (op J) :=
    { app := fun L => TypeCat.ofHom fun z => pushTangle (J := J) (n := L.unop.len) z.1
        (SSet.stdSimplex.objEquiv z.2).toOrderHom
      naturality := fun _ _ _ => rfl }
  refine (HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := h, h₀ := ?_, h₁ := rfl,
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some).symm
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact Subtype.ext (Prod.ext (ParameterFamily.ext' fun p θ η =>
    congrArg (fun θ => x.1.1.1 p θ η) (pushBase_zero θ)) rfl)

/-- The tangles of a pair over the base. -/
def baseValue (x : CutTangle J n) (θ : Fin (p + 1) →o Fin (J.cell.dim + 1))
    (η : Fin (p + 1) →o Fin (n + 1)) : OrientedTangSimplex J.cell.len p :=
  x.1.1.1 p ((coneBase _).comp θ) η

/-- The tangles of a pair over the base are compatible. -/
theorem baseValue_spatial (x : CutTangle J n) (α : Fin (q + 1) →o Fin (p + 1))
    (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) :
    (baseValue x θ η).spatial α = baseValue x (θ.comp α) (η.comp α) :=
  x.1.1.2 p q α _ η

/-- The intervals of a pair over the base contain those of the cell. -/
theorem within_baseValue (x : CutTangle J n) (θ : Fin (p + 1) →o Fin (J.cell.dim + 1))
    (η : Fin (p + 1) →o Fin (n + 1)) (i : Fin 3) :
    IntervalsWithin ((baseValue x θ η).I i) ((J.cell.I i).spatial θ) := by
  have h := (x.2 p θ η).1 i
  rwa [x.1.2.2.1] at h

/-- The intervals of a pair over the base, moved towards those of the cell. -/
def towards (c : Fin (n + 1) → ℝ) (x : CutTangle J n) (θ : Fin (p + 1) →o Fin (J.cell.dim + 1))
    (η : Fin (p + 1) →o Fin (n + 1)) (i : Fin 3) : IntSimplex (J.cell.len i) p :=
  IntSimplex.conv (c ∘ η) ((baseValue x θ η).I i) ((J.cell.I i).spatial θ)

/-- The moved intervals lie in those of the tangle. -/
theorem within_towards (c : Fin (n + 1) → ℝ) (x : CutTangle J n)
    (θ : Fin (p + 1) →o Fin (J.cell.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) (i : Fin 3) :
    IntervalsWithin ((baseValue x θ η).I i) (towards c x θ η i) :=
  (intervalsWithin_refl _).conv (within_baseValue x θ η i) _

/-- The moved intervals restrict along maps of the parameters. -/
theorem towards_spatial (c : Fin (n + 1) → ℝ) (x : CutTangle J n)
    (α : Fin (q + 1) →o Fin (p + 1)) (θ : Fin (p + 1) →o Fin (J.cell.dim + 1))
    (η : Fin (p + 1) →o Fin (n + 1)) (i : Fin 3) :
    (towards c x θ η i).spatial α = towards c x (θ.comp α) (η.comp α) i := by
  refine (IntSimplex.conv_spatial _ _ _ _).trans ?_
  have h : ((baseValue x θ η).I i).spatial α = (baseValue x (θ.comp α) (η.comp α)).I i :=
    congrArg (fun σ : OrientedTangSimplex J.cell.len q => σ.I i) (baseValue_spatial x α θ η)
  rw [h, ← IntSimplex.spatial_comp]
  rfl

/-- The family over the cone of a pair, pushed to the base and with its intervals moved towards
those of the cell, with the same cuts. -/
def moveTowards (c : Fin (n + 1) → ℝ) (x : CutTangle J n) : CutTangle J n :=
  ⟨(⟨fun _ θ η => cutTo (baseValue x ((coneRetract _).comp θ) η)
      (towards c x ((coneRetract _).comp θ) η) (within_towards c x _ η),
    fun _ _ α _ η => cutTo_spatial _ α (baseValue_spatial x α _ η) (towards_spatial c x α _ η)
      _ _⟩, x.1.2),
    fun _ θ η => IsCut.of_within (x.2 _ θ η) (isCut_cutTo _ _ (within_towards c x θ η)) fun i =>
      (congrFun (x.1.2.2.1 _ θ η) i).symm ▸
        (within_baseValue x θ η i).conv_outer (intervalsWithin_refl _) _⟩

end AdditionalLemmas

namespace Supplements

open AdditionalLemmas

variable {k : Fin 3 → ℕ}

/-- **The tangles with their cuts to the boxes of a cell are the tangles in these boxes, up to
homotopy**, however the boxes move with the parameters of the cell. -/
theorem isWeakEquivalence_toCells (J : BoxCell) :
    IsWeakEquivalence (cutTangles.toCells.app (op J)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (ofCell J) (Eq.trans ?_ (mk_flatten J)) rfl
  refine (TangleGeneral.mk_eq_of_vertexValues (fun L c x => moveTowards c x)
    (fun _ _ _ => rfl) ?_ ?_).symm
  · intro L x
    refine Subtype.ext (Prod.ext (ParameterFamily.ext' fun p θ η => ?_) rfl)
    refine Eq.trans ?_ (congrArg (fun θ => x.1.1.1 p θ η) (pushBase_one θ)).symm
    exact (isCut_cutTo _ _ (within_towards _ x _ η)).eq (isCut_refl _)
      (funext fun i => IntSimplex.conv_eq_left (fun _ => rfl) _ _)
  · intro L x
    refine Subtype.ext (Prod.ext (ParameterFamily.ext' fun p θ η => ?_) rfl)
    exact (isCut_cutTo _ _ (within_towards _ x _ η)).eq (x.2 p ((coneRetract _).comp θ) η)
      (Eq.trans (funext fun i => IntSimplex.conv_eq_right (fun _ => rfl) _ _)
        (x.1.2.2.1 _ _ _).symm)

/-- Where the two descriptions of a category by tangles agree on tangles and their cuts, they
agree at every cell through the tangle over the first vertex of the parameters, up to homotopy. -/
theorem nonempty_homotopy_ofCell {C : RotatedPictureExtension}
    {j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G} {i : OrientedTang ⟶ C.Y}
    (h : SSet.π₀.mk ((coherentNat.precomp
        (cutTangles.toCells ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
        (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
      SSet.π₀.mk (coherentNat.ofNatTrans
        (cutTangles.toLevels ≫ Functor.whiskerLeft BoxCell.toIndex.op i))) (J : BoxCell) :
    Nonempty (SSet.Homotopy
      (j.app (op (PictureCell.mk J.cell)) ≫ coherentNat.component C.comparison (op J))
      ((ofCell J ≫ cutTangles.toLevels.app (op J)) ≫ i.app (op (BoxCell.toIndex.obj J)))) := by
  have h' := coherentNat.homotopyClass_component_eq h (op J)
  rw [FusionFieldTheory.component_precomp, coherentNat.component_ofNatTrans] at h'
  have : SSet.KanComplex ((BoxCell.toIndex.op ⋙ C.Y).obj (op J)) :=
    C.isPresentation.1.1.kanComplex_obj 0 _
  exact nonempty_homotopy_of_mk_eq (HomotopyClass.mk_comp_congr_right (ofCell J) h')

/-- Where the two descriptions of a category by tangles agree on tangles and their cuts, they
agree at standard cells through the reading, up to homotopy. -/
theorem nonempty_homotopy_reading {C : RotatedPictureExtension}
    {j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G} {i : OrientedTang ⟶ C.Y}
    (h : SSet.π₀.mk ((coherentNat.precomp
        (cutTangles.toCells ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
        (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
      SSet.π₀.mk (coherentNat.ofNatTrans
        (cutTangles.toLevels ≫ Functor.whiskerLeft BoxCell.toIndex.op i)))
    (k : Fin 3 → SimplexCategory) :
    Nonempty (SSet.Homotopy
      (j.app (op (PictureCell.mk (Cell.standard fun a => (k a).len))) ≫
        coherentNat.component C.comparison (op (Cell.standard fun a => (k a).len)))
      (OrientedTang.onCells.reading k ≫ i.app (op k))) :=
  nonempty_homotopy_ofCell h (Cell.standard fun a => (k a).len)

/-- **Every tangle has a cut to some cell without parameters.** -/
theorem exists_cutTangle (σ : OrientedTangSimplex k 0) :
    ∃ (I : {I : ∀ i, IntSimplex (k i) 0 // ∀ i, ∀ j j', j < j' → ∀ s, (I i).b j s < (I i).a j' s})
      (x : (cutTangles.obj (op (⟨0, k, I⟩ : Cell))) _⦋0⦌),
      (cutTangles.toLevels.app _).app _ x = σ :=
  ⟨⟨fun i => shrunkFamily (σ.I i), fun i => isSeparatedFamily_shrunkFamily (σ.I i)⟩,
    cutTangle (J := (⟨0, k, _⟩ : Cell)) ⟨fun _ _ η => σ.spatial η, fun _ _ α _ η =>
        (OrientedTangSimplex.spatial_comp α η σ).symm⟩ fun p θ η i => by
      obtain rfl : η = θ := OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
      exact (intervalsWithin_shrunkFamily (σ.I i)).spatial η,
    OrientedTangSimplex.spatial_id σ⟩

end Supplements

end
