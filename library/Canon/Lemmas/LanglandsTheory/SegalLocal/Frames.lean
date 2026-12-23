import Canon.Lemmas.LanglandsTheory.SegalLocal.LabelDiscs
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange

/-!
# Bundles with a given restriction off all labels

A frame is a bundle on the disc around all labels, punctured at some, with an identification off
all labels with a given one.  Two frames agree where they have a common restriction, which is
unique, and agreement is local in the clusters of labels.  A frame may be prescribed on every
cluster.

## Main definitions

* `LanglandsTheory.Frame`, `LanglandsTheory.Frame.AgreeOn`

## Main results

* `LanglandsTheory.Frame.agreeOn_of_clusters`: agreement is local in the clusters.
* `LanglandsTheory.Frame.exists_of_clusters`: frames given on the clusters glue.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor
open BeilinsonDrinfeldGrassmannian (IsBaseChange)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Pieces

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y₁ Y₂ D : Over B} {j₁ : Y₁ ⟶ Y}
  {j₂ : Y₂ ⟶ Y} {i₁ : D ⟶ Y₁} {i₂ : D ⟶ Y₂} (hD : IsPullback i₁ i₂ j₁ j₂)
  (hV : BeilinsonDrinfeldGrassmannian.IsOpenPair j₁ j₂) {M : SchemeTorsor G D}
  {P₁ : SchemeTorsor G Y₁} {P₂ : SchemeTorsor G Y₂}

include hD hV in
/-- Torsors on an open pair identified with one on the intersection glue. -/
theorem exists_glued_openPair (e₁ : MapOver i₁ M P₁) (e₂ : MapOver i₂ M P₂) :
    ∃ (P : SchemeTorsor G Y) (q₁ : MapOver j₁ P₁ P) (q₂ : MapOver j₂ P₂ P),
      e₁.hom ≫ q₁.hom = e₂.hom ≫ q₂.hom :=
  have ⟨P, q₁, q₂, h₁, h₂, hw⟩ := IsBaseChange.exists_glue
    (ha := ⟨e₁.isPullback, e₁.act_hom⟩) (hb := ⟨e₂.isPullback, e₂.act_hom⟩) hD hV
  ⟨P, ⟨q₁, h₁.isPullback, h₁.act⟩, ⟨q₂, h₂.isPullback, h₂.act⟩, hw⟩

include hD hV in
/-- Maps on an open pair that agree on the intersection glue. -/
theorem exists_mapOver_openPair {P : SchemeTorsor G Y} {Y' : Over B} {Q : SchemeTorsor G Y'}
    {g : Y ⟶ Y'} {g₁ : Y₁ ⟶ Y'} {g₂ : Y₂ ⟶ Y'} (w₁ : j₁ ≫ g = g₁) (w₂ : j₂ ≫ g = g₂)
    (q₁ : MapOver j₁ P₁ P) (q₂ : MapOver j₂ P₂ P) (e₁ : MapOver i₁ M P₁) (e₂ : MapOver i₂ M P₂)
    (hq : e₁.hom ≫ q₁.hom = e₂.hom ≫ q₂.hom) (f₁ : MapOver g₁ P₁ Q) (f₂ : MapOver g₂ P₂ Q)
    (hf : e₁.hom ≫ f₁.hom = e₂.hom ≫ f₂.hom) :
    ∃ m : MapOver g P Q, q₁.hom ≫ m.hom = f₁.hom := by
  subst w₁ w₂
  obtain ⟨m, ⟨hm, hm₁, -⟩, -⟩ := IsBaseChange.existsUnique_desc
    ⟨q₁.isPullback, q₁.act_hom⟩ ⟨q₂.isPullback, q₂.act_hom⟩ ⟨e₁.isPullback, e₁.act_hom⟩
    ⟨e₂.isPullback, e₂.act_hom⟩ hD hq hV ⟨f₁.isPullback, f₁.act_hom⟩
    ⟨f₂.isPullback, f₂.act_hom⟩ hf
  exact ⟨⟨m, hm.isPullback, hm.act⟩, hm₁⟩

end Pieces

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {ρ : FactorisationOperation.{w}}
  {R : CommAlgCat.{u} k} {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}

section Proper

variable [IsProper X.hom]

/-- A bundle on the disc around all labels punctured at some of them with an identification off
all labels with a given one. -/
structure Frame
    (T : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ))))
    (J : Set (FactorisationOperation.Label ρ)) where
  /-- The bundle. -/
  bundle : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x J)))
  /-- The identification off all labels. -/
  toBundle : MapOver (functionsTestHom X (labelsHom x (Set.subset_univ J))) T bundle

end Proper

namespace Frame

section Proper

variable [IsProper X.hom] {T : SchemeTorsor (hopfGroup k H)
  (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
  {J J' J₁ J₂ J₃ : Set (FactorisationOperation.Label ρ)}

/-- The given bundle off all labels as a frame. -/
def top : Frame T Set.univ where
  bundle := T
  toBundle := MapOver.idMap T (labelsHom_refl (x := x) (Set.subset_univ Set.univ))

/-- The restriction of a frame to more punctures. -/
def res (A : Frame T J) (h : J ⊆ J') : Frame T J' where
  bundle := A.bundle.pullback (functionsTestHom X (labelsHom x h))
  toBundle := (MapOver.ofPullback A.bundle _).lift A.toBundle _
    (labelsHom_comp (x := x) h (Set.subset_univ J'))

/-- The second frame is the restriction of the first. -/
def Restricts (A : Frame T J) (B : Frame T J') : Prop :=
  ∃ (h : J ⊆ J') (m : MapOver (functionsTestHom X (labelsHom x h)) B.bundle A.bundle),
    B.toBundle.hom ≫ m.hom = A.toBundle.hom

/-- The two frames have a common restriction to the given punctures. -/
def AgreeOn (J : Set (FactorisationOperation.Label ρ)) (A : Frame T J₁) (B : Frame T J₂) : Prop :=
  ∃ C : Frame T J, A.Restricts C ∧ B.Restricts C

/-- A restriction restricts. -/
theorem restricts_res (A : Frame T J) (h : J ⊆ J') : A.Restricts (A.res h) :=
  ⟨h, MapOver.ofPullback A.bundle _, MapOver.lift_hom_fst
    (MapOver.ofPullback A.bundle (functionsTestHom X (labelsHom x h))) A.toBundle _
    (labelsHom_comp (x := x) h (Set.subset_univ J'))⟩

/-- Every frame restricts to the given bundle. -/
theorem restricts_top (A : Frame T J) : A.Restricts (top : Frame T Set.univ) :=
  ⟨Set.subset_univ J, A.toBundle, Category.id_comp _⟩

/-- Restrictions compose. -/
theorem Restricts.trans {A : Frame T J₁} {B : Frame T J₂} {C : Frame T J₃} (h : A.Restricts B)
    (h' : B.Restricts C) : A.Restricts C := by
  obtain ⟨hs, m, hm⟩ := h
  obtain ⟨hs', m', hm'⟩ := h'
  refine ⟨hs.trans hs', m'.compOver m (labelsHom_comp hs hs'), ?_⟩
  show _ ≫ m'.hom ≫ m.hom = _
  rw [reassoc_of% hm', hm]

/-- Two restrictions to the same punctures are identified. -/
theorem Restricts.unique {A : Frame T J₁} {B : Frame T J₂} {C : Frame T J₃} (h : A.Restricts B)
    (h' : A.Restricts C) (hJ : J₂ ⊆ J₃) : B.Restricts C := by
  obtain ⟨hs, m, hm⟩ := h
  obtain ⟨hs', m', hm'⟩ := h'
  refine ⟨hJ, m.lift m' _ (labelsHom_comp hs hJ), ?_⟩
  refine hom_comp_eq_of_comp m C.toBundle (m.lift m' _ (labelsHom_comp hs hJ))
    B.toBundle (labelsHom_comp hJ (Set.subset_univ J₃)) ?_
  rw [MapOver.lift_hom_fst, hm', hm]

/-- A frame agrees with its restrictions. -/
theorem Restricts.agreeOn {A : Frame T J₁} {B : Frame T J₂} (h : A.Restricts B) :
    A.AgreeOn J₂ B :=
  have ⟨_, m, hm⟩ := h
  ⟨B, ⟨_, m, hm⟩, subset_rfl, MapOver.idMap B.bundle (labelsHom_refl (x := x) subset_rfl),
    Category.comp_id _⟩

/-- Agreement is symmetric. -/
theorem AgreeOn.symm {A : Frame T J₁} {B : Frame T J₂} (h : A.AgreeOn J B) : B.AgreeOn J A :=
  h.imp fun _ h => ⟨h.2, h.1⟩

/-- Agreement passes to more punctures. -/
theorem AgreeOn.mono {A : Frame T J₁} {B : Frame T J₂} (h : A.AgreeOn J B) (hJ : J ⊆ J') :
    A.AgreeOn J' B :=
  have ⟨C, hA, hB⟩ := h
  ⟨C.res hJ, hA.trans (C.restricts_res hJ), hB.trans (C.restricts_res hJ)⟩

/-- Agreement is transitive. -/
theorem AgreeOn.trans {A : Frame T J₁} {B : Frame T J₂} {C : Frame T J₃} (h : A.AgreeOn J B)
    (h' : B.AgreeOn J C) : A.AgreeOn J C :=
  have ⟨_, hA, hB⟩ := h
  have ⟨D', hB', hC'⟩ := h'
  ⟨D', hA.trans (hB.unique hB' subset_rfl), hC'⟩

/-- Agreement with a restriction. -/
theorem AgreeOn.of_restricts {A : Frame T J₁} {B : Frame T J₂} {C : Frame T J₃}
    (h : A.AgreeOn J B) (hB : C.Restricts B) : A.AgreeOn J C :=
  have ⟨D, hA, hD⟩ := h
  ⟨D, hA, hB.trans hD⟩

/-- All frames agree off all labels. -/
theorem agreeOn_univ (A : Frame T J₁) (B : Frame T J₂) : A.AgreeOn Set.univ B :=
  ⟨top, A.restricts_top, B.restricts_top⟩

end Proper

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {T : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
  {J J₁ J₂ : Set (FactorisationOperation.Label ρ)}
  (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
  {C : Set (FactorisationOperation.Label ρ)}
  (hC : ∀ i j, (FactorisationOperation.colour ρ).cluster i j → i ∈ C → j ∈ C)

include hx hC in
/-- Frames on the two pieces of a union of clusters and the others glue. -/
theorem exists_of_pieces (A₁ : Frame T (J ∪ C)) (A₂ : Frame T (J ∪ Cᶜ)) :
    ∃ A : Frame T J, A.Restricts A₁ ∧ A.Restricts A₂ := by
  obtain ⟨P, q₁, q₂, hw⟩ := exists_glued_openPair (isPullback_labels (x := x) J)
    (isOpenPair_labels (x := x) hx J hC) A₁.toBundle A₂.toBundle
  exact ⟨⟨P, A₁.toBundle.compOver q₁ (labelsHom_comp (x := x) _ _)⟩, ⟨_, q₁, rfl⟩,
    ⟨_, q₂, hw.symm⟩⟩

include hx hC in
/-- A frame is the restriction of another when their restrictions to the two pieces are. -/
theorem restricts_of_pieces {A B : Frame T J} {C₁ : Frame T (J ∪ C)} {C₂ : Frame T (J ∪ Cᶜ)}
    (hA₁ : A.Restricts C₁) (hA₂ : A.Restricts C₂) (hB₁ : B.Restricts C₁) (hB₂ : B.Restricts C₂) :
    A.Restricts B := by
  obtain ⟨h₁, a₁, ha₁⟩ := hA₁
  obtain ⟨h₂, a₂, ha₂⟩ := hA₂
  obtain ⟨_, b₁, hb₁⟩ := hB₁
  obtain ⟨_, b₂, hb₂⟩ := hB₂
  obtain ⟨m, hm⟩ := exists_mapOver_openPair (isPullback_labels (x := x) J)
    (isOpenPair_labels (x := x) hx J hC) (g := functionsTestHom X (labelsHom x (subset_refl J)))
    (labelsHom_comp (x := x) (subset_refl J) h₁) (labelsHom_comp (x := x) (subset_refl J) h₂)
    b₁ b₂ C₁.toBundle C₂.toBundle (hb₁.trans hb₂.symm) a₁ a₂ (ha₁.trans ha₂.symm)
  exact ⟨subset_rfl, m, by rw [← hb₁, Category.assoc, hm, ha₁]⟩

include hx hC in
/-- Agreement may be tested on a union of clusters and on the others. -/
theorem agreeOn_of_pieces {A : Frame T J₁} {B : Frame T J₂} (hA : J₁ ⊆ J) (hB : J₂ ⊆ J)
    (h₁ : A.AgreeOn (J ∪ C) B) (h₂ : A.AgreeOn (J ∪ Cᶜ) B) : A.AgreeOn J B :=
  have ⟨_, hA₁, hB₁⟩ := h₁
  have ⟨_, hA₂, hB₂⟩ := h₂
  ⟨B.res hB, (A.restricts_res hA).trans (restricts_of_pieces hx hC
      ((A.restricts_res hA).unique hA₁ Set.subset_union_left)
      ((A.restricts_res hA).unique hA₂ Set.subset_union_left)
      ((B.restricts_res hB).unique hB₁ Set.subset_union_left)
      ((B.restricts_res hB).unique hB₂ Set.subset_union_left)), B.restricts_res hB⟩

omit hC

include hx in
/-- **Agreement is local in the clusters.** -/
theorem agreeOn_of_clusters {A : Frame T J₁} {B : Frame T J₂} (hA : J₁ ⊆ J) (hB : J₂ ⊆ J)
    (h : ∀ i, A.AgreeOn (J ∪ {j | ¬ (FactorisationOperation.colour ρ).cluster i j}) B) :
    A.AgreeOn J B := by
  classical
  have key : ∀ s : Finset (FactorisationOperation.Label ρ),
      A.AgreeOn (J ∪ {j | ∀ i ∈ s, ¬ (FactorisationOperation.colour ρ).cluster i j}) B := by
    intro s
    induction s using Finset.induction with
    | empty => exact (A.agreeOn_univ B).mono fun j _ => Or.inr (by simp)
    | @insert i s _ ih =>
      refine agreeOn_of_pieces hx
        (C := {j | (FactorisationOperation.colour ρ).cluster i j}) (fun a b hab ha =>
          (FactorisationOperation.colour ρ).cluster.trans ha hab)
        (hA.trans Set.subset_union_left) (hB.trans Set.subset_union_left) (ih.mono ?_)
        ((h i).mono ?_)
      · rintro j (hj | hj)
        · exact Or.inl (Or.inl hj)
        · by_cases hc : (FactorisationOperation.colour ρ).cluster i j
          · exact Or.inr hc
          · exact Or.inl (Or.inr (Finset.forall_mem_insert _ _ _ |>.2 ⟨hc, hj⟩))
      · rintro j (hj | hj)
        exacts [Or.inl (Or.inl hj), Or.inr hj]
  refine (key Finset.univ).mono ?_
  rintro j (hj | hj)
  · exact hj
  · exact absurd ((FactorisationOperation.colour ρ).cluster.refl j) (hj j (Finset.mem_univ j))

include hx in
/-- **Frames given on the clusters glue.** -/
theorem exists_of_clusters (B : FactorisationOperation.Label ρ → Frame T ∅)
    (hB : ∀ i j, (FactorisationOperation.colour ρ).cluster i j → B i = B j) :
    ∃ A : Frame T ∅, ∀ i,
      A.AgreeOn {j | ¬ (FactorisationOperation.colour ρ).cluster i j} (B i) := by
  classical
  let N : Finset (FactorisationOperation.Label ρ) → Set (FactorisationOperation.Label ρ) :=
    fun s => {j | ∀ i ∈ s, ¬ (FactorisationOperation.colour ρ).cluster i j}
  have key : ∀ s, ∃ A : Frame T (N s), ∀ i ∈ s,
      A.AgreeOn {j | ¬ (FactorisationOperation.colour ρ).cluster i j} (B i) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨top.res (fun j _ => by simp [N]), by simp⟩
    | @insert i s _ ih =>
      obtain ⟨A, hA⟩ := ih
      let C : Set (FactorisationOperation.Label ρ) :=
        {j | (FactorisationOperation.colour ρ).cluster i j}
      have h₁ : N s ⊆ N (insert i s) ∪ C := fun j hj =>
        if hc : (FactorisationOperation.colour ρ).cluster i j then Or.inr hc
        else Or.inl ((Finset.forall_mem_insert _ _ _).2 ⟨hc, hj⟩)
      obtain ⟨A', hA₁, hA₂⟩ := exists_of_pieces hx (C := C) (fun a b hab ha =>
          (FactorisationOperation.colour ρ).cluster.trans ha hab) (A.res h₁)
        ((B i).res (Set.empty_subset _))
      refine ⟨A', fun i' hi' => ?_⟩
      by_cases hc : (FactorisationOperation.colour ρ).cluster i i'
      · rw [← hB i i' hc]
        refine (hA₂.agreeOn.of_restricts (restricts_res _ _)).mono ?_
        rintro j (hj | hj)
        · exact hj i' hi'
        · exact fun h => hj ((FactorisationOperation.colour ρ).cluster.trans hc h)
      · have hs : i' ∈ s := (Finset.mem_insert.1 hi').resolve_left fun e => hc
          (e ▸ (FactorisationOperation.colour ρ).cluster.refl i)
        refine ((hA₁.agreeOn.of_restricts (A.restricts_res h₁)).mono ?_).trans (hA i' hs)
        rintro j (hj | hj)
        · exact hj i' hi'
        · exact fun h => hc ((FactorisationOperation.colour ρ).cluster.trans hj
            ((FactorisationOperation.colour ρ).cluster.symm h))
  obtain ⟨A, hA⟩ := key Finset.univ
  have hN : N Finset.univ ⊆ (∅ : Set (FactorisationOperation.Label ρ)) := fun j hj =>
    absurd ((FactorisationOperation.colour ρ).cluster.refl j) (hj j (Finset.mem_univ j))
  exact ⟨A.res hN, fun i => ((((A.restricts_res hN).agreeOn).symm).mono
    (Set.empty_subset _)).trans (hA i (Finset.mem_univ i))⟩

end Frame

end LanglandsTheory

end
