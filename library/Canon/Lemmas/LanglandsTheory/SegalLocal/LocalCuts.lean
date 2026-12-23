import Canon.Lemmas.LanglandsTheory.SegalLocal.Frames
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms

/-!
# A chain on discs from frames at special cuts

Let frames at some special cuts agree off the labels where the cuts differ, and let every cut be,
on every cluster, one of them.  Then every cut has one frame agreeing on each cluster with that
of a special cut which is it there, and these frames form a chain.

## Main definitions

* `LanglandsTheory.chainFrame`: the frames of a chain at its cuts.
* `LanglandsTheory.LocalCuts`, `LanglandsTheory.LocalCuts.IsFrameAt`, `LanglandsTheory.LocalCuts.chain`

## Main results

* `LanglandsTheory.LocalCuts.IsFrameAt.agreeOn`: such frames agree off the labels where cuts differ.
* `LanglandsTheory.LocalCuts.isFrameAt_chainFrame`: those of the chain are such frames.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

open Hecke (topNode le_topNode)

/-- The labels off the cluster of one of them. -/
abbrev offCluster {ρ : FactorisationOperation.{w}} (i : FactorisationOperation.Label ρ) :
    Set (FactorisationOperation.Label ρ) :=
  {j | ¬ (FactorisationOperation.colour ρ).cluster i j}

section ChainFrames

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A frame over another bundle off all labels, along a map from it. -/
def Frame.changeTop {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}
    {T T' : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
    (e : MapOver (functionsTestHom X (labelsHom x (subset_refl Set.univ))) T' T)
    {J : Set (FactorisationOperation.Label ρ)} (A : Frame T J) : Frame T' J where
  bundle := A.bundle
  toBundle := e.compOver A.toBundle (labelsHom_comp (x := x) (Set.subset_univ J) subset_rfl)

/-- Restrictions stay restrictions over another bundle off all labels. -/
theorem Frame.Restricts.changeTop {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}
    {T T' : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
    (e : MapOver (functionsTestHom X (labelsHom x (subset_refl Set.univ))) T' T)
    {J J' : Set (FactorisationOperation.Label ρ)} {A : Frame T J} {B : Frame T J'}
    (h : A.Restricts B) : (A.changeTop e).Restricts (B.changeTop e) :=
  have ⟨hs, m, hm⟩ := h
  ⟨hs, m, (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) hm)⟩

/-- A map of frames over the given bundle is a restriction. -/
theorem Frame.restricts_of_compOver {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}
    {T : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
    {J J' : Set (FactorisationOperation.Label ρ)} {A : Frame T J} {C : Frame T J'} (hs : J ⊆ J')
    (m : MapOver (functionsTestHom X (labelsHom x hs)) C.bundle A.bundle)
    (e : C.toBundle.compOver m (labelsHom_comp (x := x) hs (Set.subset_univ J')) = A.toBundle) :
    A.Restricts C :=
  ⟨hs, m, congrArg MapOver.hom e⟩

/-- Two composites of three maps of bundles are equal when their morphisms are. -/
theorem compOver_compOver_eq {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y₀ Y₁ Y₂ Y₃ : Over B}
    {a : Y₃ ⟶ Y₂} {b : Y₂ ⟶ Y₁} {c : Y₁ ⟶ Y₀} {d : Y₃ ⟶ Y₁} {d' : Y₃ ⟶ Y₀}
    {P₀ : SchemeTorsor G Y₀} {P₁ : SchemeTorsor G Y₁} {P₂ : SchemeTorsor G Y₂}
    {P₃ : SchemeTorsor G Y₃} {e : MapOver a P₃ P₂} {f : MapOver b P₂ P₁} {g : MapOver c P₁ P₀}
    {w : a ≫ b = d} {w' : d ≫ c = d'} {out : MapOver d' P₃ P₀}
    (h : e.hom ≫ f.hom ≫ g.hom = out.hom) : (e.compOver f w).compOver g w' = out :=
  MapOver.ext ((Category.assoc _ _ _).trans h)

variable (A : ChainPoint.{u, w} X (hopfGroup k H))
  (h : (FactorisationOperation.colour A.operation).isHecke = true)

/-- The frame of a chain at a node around all labels. -/
def chainFrame (n : ChainNode A.operation)
    (J : Set (FactorisationOperation.Label A.operation)) :
    Frame (x := A.points) (A.torsor (topNode h)) J where
  bundle := A.torsor (aroundAll n J)
  toBundle := A.restrict (le_topNode h n J)

end ChainFrames

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}

namespace CutBundles

variable (B : CutBundles H ρ x) (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
  (h : (FactorisationOperation.colour ρ).isHecke = true)

omit [IsAlgClosed k] in
variable (x) in
/-- The node with all labels punctured restricts to the disc with all of them punctured. -/
abbrev topNodeHom : (topNode h).disc x ⟶ topDisc x :=
  toTopDisc x (topNode h) Set.univ

/-- The given bundle off all labels as that of the node with all labels punctured. -/
def toTopNode : MapOver (functionsTestHom X (topNodeHom x h)) B.top
    (B.nodeTorsor hx (topNode h)) :=
  (B.fromNode hx (topNode h)).lift (B.toBundle (topNode h)) _
    (ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))

omit [IsAlgClosed k] in
/-- It is the identification of the node around all labels. -/
theorem toTopNode_toAround (h' : aroundAll (topNode h) Set.univ ≤ topNode h) :
    (B.toTopNode hx h).hom ≫ (B.toAround hx h').hom = (B.topMap hx (topNode h) Set.univ).hom := by
  refine hom_comp_eq_of_comp (B.fromAround hx (topNode h) Set.univ) _ _ _
    (labelsHom_comp (x := x) subset_rfl subset_rfl) ?_
  rw [B.toAround_fromAround, B.topMap_fromAround]
  exact MapOver.lift_hom_fst _ _ _ _

variable (hres : ∀ (c n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ))
  (h : aroundAll c ∅ ≤ aroundAll n J), B.Restricts hx h)

/-- Its restriction to a node around all labels is the restriction of the bundle of the cut. -/
theorem toTopNode_restrictMap (n : ChainNode ρ) :
    (B.toTopNode hx h).hom ≫ (B.restrictMap hx hres (le_topNode h n ∅)).hom ≫
        (B.fromNode hx (aroundAll n ∅)).hom = (B.toBundle (aroundAll n ∅)).hom := by
  have hc : aroundAll (aroundAll n ∅) ∅ ≤ aroundAll (topNode h) Set.univ := le_topNode h n ∅
  obtain ⟨r, hr⟩ := hres (aroundAll n ∅) (topNode h) Set.univ hc
  have e₁ := B.restrictMap_fromNode hx hres (n := aroundAll n ∅) (n' := topNode h)
    (le_topNode h n ∅)
  have e₂ := B.restrictCut_eq hx hres (n := topNode h) hc (le_refl _) hr
  have e₃ := B.toTopNode_toAround hx h (le_refl _)
  exact (congrArg ((B.toTopNode hx h).hom ≫ ·) (e₁.trans e₂)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r.hom) e₃).trans hr))

/-- The frame of the chain at a cut. -/
theorem chainFrame_toChain (n : ChainNode ρ) :
    (chainFrame (B.toChain hx hres) h n ∅).changeTop (B.toTopNode hx h) =
      (⟨B.nodeTorsor hx (aroundAll n ∅), (B.toTopNode hx h).compOver
        (B.restrictMap hx hres (le_topNode h n ∅))
        (labelsHom_comp (x := x) (Set.empty_subset Set.univ) subset_rfl)⟩ : Frame B.top ∅) :=
  rfl

/-- The identification of the bundle at the node of a cut with that of the cut, over discs of
labels. -/
def fromCut (n : ChainNode ρ) : MapOver (functionsTestHom X (labelsHom x (subset_refl ∅)))
    (B.nodeTorsor hx (aroundAll n ∅)) (B.bundle (aroundAll n ∅)) :=
  B.fromNode hx (aroundAll n ∅)

/-- The frame of the chain at a cut is the restriction of that of the bundles. -/
theorem restricts_toChain (n : ChainNode ρ) :
    (⟨B.bundle (aroundAll n ∅), B.toBundle (aroundAll n ∅)⟩ : Frame B.top ∅).Restricts
      ((chainFrame (B.toChain hx hres) h n ∅).changeTop (B.toTopNode hx h)) := by
  rw [B.chainFrame_toChain hx h hres n]
  have e := compOver_compOver_eq (d := functionsTestHom X (toTopDisc x n ∅))
    (d' := functionsTestHom X (toTopDisc x (aroundAll n ∅) ∅))
    (w := ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))
    (w' := ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))
    (B.toTopNode_restrictMap hx h hres n)
  exact Frame.restricts_of_compOver subset_rfl (B.fromCut hx n) e

end CutBundles

/-- Frames at special cuts that agree off the labels where the cuts differ, every cut being one of
them on every cluster. -/
structure LocalCuts
    (T : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))) where
  /-- The names of the special cuts. -/
  Index : Type
  /-- The special cuts. -/
  cut : Index → ChainNode ρ
  /-- Their frames. -/
  frame : Index → Frame T ∅
  agree : ∀ s s', (frame s).AgreeOn (changedLabels (cut s) (cut s')) (frame s')
  cover : ∀ (n : ChainNode ρ) i, ∃ s, changedLabels n (cut s) ⊆ offCluster i

namespace LocalCuts

variable {T : SchemeTorsor (hopfGroup k H)
  (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
  (S : LocalCuts T) (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)

/-- The frame agrees, on every cluster, with those of the special cuts that are the cut there. -/
def IsFrameAt (n : ChainNode ρ) (A : Frame T ∅) : Prop :=
  ∀ s i, changedLabels n (S.cut s) ⊆ offCluster i → A.AgreeOn (offCluster i) (S.frame s)

/-- The changed labels of two nodes, through a third. -/
theorem changedLabels_subset (n n' n'' : ChainNode ρ) :
    changedLabels n n'' ⊆ changedLabels n n' ∪ changedLabels n' n'' := by
  rintro j ⟨a, ha, hj⟩
  by_cases h : a ∈ n.inputs ↔ a ∈ n'.inputs
  · exact Or.inr ⟨a, fun e => ha (h.trans e), hj⟩
  · exact Or.inl ⟨a, h, hj⟩

/-- The changed labels do not depend on the order. -/
theorem changedLabels_symm (n n' : ChainNode ρ) : changedLabels n n' ⊆ changedLabels n' n :=
  fun _ ⟨a, ha, hj⟩ => ⟨a, fun e => ha e.symm, hj⟩

include hx in
/-- **Frames at two cuts agree off the labels where these differ.** -/
theorem IsFrameAt.agreeOn {n n' : ChainNode ρ} {A A' : Frame T ∅} (hA : S.IsFrameAt n A)
    (hA' : S.IsFrameAt n' A') {J : Set (FactorisationOperation.Label ρ)}
    (hJ : changedLabels n n' ⊆ J) : A.AgreeOn J A' := by
  refine Frame.agreeOn_of_clusters hx (Set.empty_subset J) (Set.empty_subset J) fun i => ?_
  obtain ⟨s, hs⟩ := S.cover n i
  obtain ⟨s', hs'⟩ := S.cover n' i
  refine (((hA s i hs).mono Set.subset_union_right).trans ((S.agree s s').mono fun j hj => ?_)).trans
    ((hA' s' i hs').symm.mono Set.subset_union_right)
  rcases changedLabels_subset _ n _ hj with hj | hj
  · exact Or.inr (hs (changedLabels_symm _ _ hj))
  rcases changedLabels_subset _ n' _ hj with hj | hj
  · exact Or.inl (hJ hj)
  · exact Or.inr (hs' hj)

include hx in
/-- Every cut has a frame, by its inputs. -/
theorem exists_isFrameAt (n : ChainNode ρ) :
    ∃ A : Frame T ∅, ∀ n' : ChainNode ρ, n'.inputs = n.inputs → S.IsFrameAt n' A := by
  choose s hs using fun q : Quotient (FactorisationOperation.colour ρ).cluster => S.cover n q.out
  obtain ⟨A, hA⟩ := Frame.exists_of_clusters hx (fun i => S.frame (s ⟦i⟧))
    fun i j h => congrArg (fun q => S.frame (s q)) (Quotient.sound h)
  refine ⟨A, fun n' hn t i ht => (hA i).trans ((S.agree _ t).mono ?_)⟩
  intro j hj
  rcases changedLabels_subset _ n _ hj with hj | hj
  · exact fun hc => hs ⟦i⟧ (changedLabels_symm _ _ hj)
      ((FactorisationOperation.colour ρ).cluster.trans (Quotient.mk_out i) hc)
  · obtain ⟨a, ha, hr⟩ := hj
    exact ht ⟨a, fun e => ha ((iff_of_eq (congrArg (a ∈ ·) hn.symm)).trans e), hr⟩

/-- A chosen frame of the cuts with given inputs. -/
def frameOf (U : Set (Fin ρ.src.index.card))
    (h : ∃ A : Frame T ∅, ∀ n : ChainNode ρ, n.inputs = U → S.IsFrameAt n A) : Frame T ∅ :=
  h.choose

/-- The frame of a cut. -/
abbrev cutFrame (n : ChainNode ρ) : Frame T ∅ :=
  S.frameOf n.inputs (S.exists_isFrameAt hx n)

/-- It depends on the inputs alone. -/
theorem cutFrame_congr {n n' : ChainNode ρ} (h : n.inputs = n'.inputs) :
    S.cutFrame hx n = S.cutFrame hx n' := by
  have key : ∀ {U U'} (e : U = U') hU hU', S.frameOf U hU = S.frameOf U' hU' := by
    rintro U _ rfl hU hU'
    rfl
  exact key h _ _

/-- It is a frame of the cut. -/
theorem isFrameAt_cutFrame (n : ChainNode ρ) : S.IsFrameAt n (S.cutFrame hx n) :=
  (S.exists_isFrameAt hx n).choose_spec n rfl

/-- The bundles at the cuts. -/
def cutBundles : CutBundles H ρ x where
  top := T
  bundle c := (S.cutFrame hx c).bundle
  bundle_congr h := by rw [S.cutFrame_congr hx h]
  toBundle c := (S.cutFrame hx c).toBundle
  toBundle_congr h := by rw [S.cutFrame_congr hx h]

/-- The bundle of the cuts at a node around all labels as a frame. -/
abbrev nodeFrame (n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ)) : Frame T J :=
  ⟨(S.cutBundles hx).nodeTorsor hx (aroundAll n J), (S.cutBundles hx).topMap hx n J⟩

/-- It restricts the frame of the cut. -/
theorem restricts_nodeFrame (n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ)) :
    (S.cutFrame hx n).Restricts (S.nodeFrame hx n J) :=
  ⟨Set.empty_subset J, (S.cutBundles hx).fromAround hx n J,
    (S.cutBundles hx).topMap_fromAround hx n J⟩

/-- The bundles at the cuts are identified off the labels where they differ. -/
theorem restricts_cutBundles (c n : ChainNode ρ) (J : Set (FactorisationOperation.Label ρ))
    (h : aroundAll c ∅ ≤ aroundAll n J) : (S.cutBundles hx).Restricts hx h := by
  obtain ⟨C, hc, hn⟩ := (S.isFrameAt_cutFrame hx c).agreeOn S hx (S.isFrameAt_cutFrame hx n)
    (J := J) fun j ⟨a, ha, hj⟩ => h.2.2 a ha j hj
      ⟨j, Set.mem_univ j, (FactorisationOperation.colour ρ).cluster.refl j⟩
  obtain ⟨_, m, hm⟩ := hc.trans (hn.unique (S.restricts_nodeFrame hx n J) subset_rfl)
  exact ⟨m, hm⟩

/-- **The chain of the special cuts.** -/
def chain : ChainPoint.{u, w} X (hopfGroup k H) :=
  (S.cutBundles hx).toChain hx (S.restricts_cutBundles hx)

variable (h : (FactorisationOperation.colour ρ).isHecke = true)

/-- The given bundle off all labels as that of the chain. -/
def chainTop : MapOver (functionsTestHom X (labelsHom x (subset_refl Set.univ))) T
    ((S.chain hx).torsor (topNode h)) :=
  (S.cutBundles hx).toTopNode hx h

/-- **The frames of the chain are frames at its cuts.** -/
theorem isFrameAt_chainFrame (n : ChainNode ρ) :
    S.IsFrameAt n ((chainFrame (S.chain hx) h n ∅).changeTop (S.chainTop hx h)) := by
  intro s i hs
  refine Frame.AgreeOn.trans ?_ (S.isFrameAt_cutFrame hx n s i hs)
  exact Frame.AgreeOn.mono ((S.cutBundles hx).restricts_toChain hx h
    (S.restricts_cutBundles hx) n).agreeOn.symm (Set.empty_subset _)

end LocalCuts

end LanglandsTheory

end
