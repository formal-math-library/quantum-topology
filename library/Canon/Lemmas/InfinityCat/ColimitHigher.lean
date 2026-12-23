import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.EmptyColimit
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyInitialExtension
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Colimit cocones and higher coherence

* `InfinityCat.isColimitCocone_comp_iff_of_trivialFibration`: trivial fibrations preserve and
  reflect colimit cocones.
* `InfinityCat.isColimitCocone_of_trivialFibrations_toUnit`: in a contractible simplicial set
  every cocone is a colimit cocone.
* `InfinityCat.trivialFibrations_toUnit_colimitVertices`: the colimit cocones under a diagram
  span a contractible simplicial set, if there is one.
* `InfinityCat.isColimitCocone_of_comp_fullSubcomplex_ι`: a colimit that lies in a full
  simplicial subset is a colimit there.
* `InfinityCat.isColimitCocone_of_kanComplex`: in a Kan complex every cocone on a point is a
  colimit cocone.
* `InfinityCat.IsStronglyInitial.isHomInitial`, `InfinityCat.IsColimitCocone.sset`: strongly
  initial vertices have contractible mapping spaces, so colimit cocones are colimit cocones in
  the sense of mapping spaces.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.modelCategoryQuillen

namespace InfinityCat

variable {K C D : SSet.{u}}

/-- Along a trivial fibration a vertex is strongly initial exactly when its image is. -/
theorem isStronglyInitial_app_iff_of_trivialFibration {φ : C ⟶ D} (hφ : trivialFibrations φ)
    (x : C _⦋0⦌) : IsStronglyInitial (φ.app _ x) ↔ IsStronglyInitial x := by
  constructor
  · intro h n σ hσ
    obtain ⟨τ, hτ⟩ := h n (σ ≫ φ) (congrArg (φ.app _) hσ)
    have := hφ ∂Δ[n + 1].ι (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq σ ∂Δ[n + 1].ι φ τ := ⟨hτ.symm⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h n σ hσ
    have hm : Mono ((const (boundaryVertex n 0) :
        (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}))) := by
      rw [NatTrans.mono_iff_mono_app]
      intro d
      rw [mono_iff_injective]
      intro a b _
      apply stdSimplex.objEquiv.injective
      exact SimplexCategory.isTerminalZero.hom_ext _ _
    have := hφ _ (MorphismProperty.monomorphisms.infer_property
      (const (boundaryVertex n 0) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u})))
    have sq : CommSq (const x) (const (boundaryVertex n 0) :
        (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u})) φ σ := ⟨by
      rw [const_comp, const_comp, hσ]⟩
    have hlift : sq.lift.app _ (boundaryVertex n 0) = x := by
      have h' := congrArg yonedaEquiv sq.fac_left
      rwa [const_comp, yonedaEquiv_const, yonedaEquiv_const] at h'
    obtain ⟨τ, hτ⟩ := h n sq.lift hlift
    exact ⟨τ ≫ φ, by rw [← Category.assoc, hτ, sq.fac_right]⟩

/-- A trivial fibration preserves and reflects colimit cocones, for cocones that end at a
vertex. -/
theorem isColimitCocone_comp_iff_of_trivialFibration {F : C ⟶ D} (hF : trivialFibrations F)
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hx : ι₁ ≫ h = const x) :
    IsColimitCocone (h ≫ F) (F.app _ x) ↔ IsColimitCocone h x := by
  have hpost := altSlice.trivialFibrations_postcomp hF (Category.assoc (ι₀ (X := K)) h F)
  have key : ∀ hx' : ι₁ ≫ h ≫ F = const (F.app _ x),
      IsStronglyInitial (altSlice.coconeVertex (h ≫ F) (F.app _ x) hx') ↔
        IsStronglyInitial (altSlice.coconeVertex h x hx) := fun hx' ↦ by
    rw [← altSlice.postcomp_app_coconeVertex F h x hx hx']
    exact isStronglyInitial_app_iff_of_trivialFibration hpost _
  constructor
  · rintro ⟨hx', hi⟩
    exact ⟨hx, (key hx').1 hi⟩
  · rintro ⟨_, hi⟩
    exact ⟨ι₁_comp_comp_eq_const F hx, (key _).2 hi⟩

/-- A trivial fibration preserves the colimits of every shape. -/
theorem preservesColimitsOfShape_of_trivialFibration {F : C ⟶ D} (hF : trivialFibrations F)
    (K : SSet.{u}) : PreservesColimitsOfShape K F := fun h x hh ↦ by
  obtain ⟨hx, -⟩ := id hh
  exact (isColimitCocone_comp_iff_of_trivialFibration hF hx).2 hh

/-- In a contractible simplicial set every cocone is a colimit cocone. -/
theorem isColimitCocone_of_trivialFibrations_toUnit (hC : trivialFibrations (toUnit C))
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hx : ι₁ ≫ h = const x) : IsColimitCocone h x :=
  (isColimitCocone_comp_iff_of_trivialFibration hC hx).1
    (isColimitCocone_of_subsingleton_hom (fun _ f g ↦ toUnit_unique f g) _ _)

/-- A contractible simplicial set has the colimits of every shape. -/
theorem hasColimitsOfShape_of_trivialFibrations_toUnit (hC : trivialFibrations (toUnit C))
    (K : SSet.{u}) : HasColimitsOfShape K C := by
  intro p
  obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit hC
  let x := yonedaEquiv v
  obtain ⟨f, hf₀, hf₁, -⟩ := exists_glueEnds (⊥ : K.Subcomplex)
    (fst _ _ ≫ (⊥ : K.Subcomplex).ι ≫ p) p (const x)
    (by rw [ι₀_fst_assoc])
    (by
      ext d b
      exact absurd b.2 (by simp))
  have := hC ((⊥ : K.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq f ((⊥ : K.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
      (toUnit C) (toUnit _) := ⟨toUnit_unique _ _⟩
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d) (j : Fin 2), (k, endSimplex d j) ∈
      ((⊥ : K.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d k j ↦
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨sq.lift, x, ?_, isColimitCocone_of_trivialFibrations_toUnit hC ?_⟩
  · ext d k
    exact (congrArg (fun φ ↦ φ.app d ⟨(k, endSimplex d 0), hends d k 0⟩) sq.fac_left).trans
      (hf₀ d _ rfl)
  · ext d k
    exact (congrArg (fun φ ↦ φ.app d ⟨(k, endSimplex d 1), hends d k 1⟩) sq.fac_left).trans
      (hf₁ d _ rfl)

/-- The vertices of the slice that are strongly initial are the colimit cocones. -/
theorem isColimitCocone_iff_mem_colimitVertices (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hx : ι₁ ≫ h = const x) :
    IsColimitCocone h x ↔ altSlice.coconeVertex h x hx ∈
      (fullSubcomplex (altSlice (ι₀ ≫ h)) {s | IsStronglyInitial s}).obj (op ⦋0⦌) := by
  rw [vertex_mem_fullSubcomplex_iff]
  exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨hx, hi⟩⟩

/-- The colimit cocones under a diagram span a contractible simplicial subset of the slice as
soon as there is one. -/
theorem trivialFibrations_toUnit_colimitVertices {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) :
    trivialFibrations (toUnit
      (fullSubcomplex (altSlice (ι₀ ≫ h)) {s | IsStronglyInitial s} : SSet.{u})) := by
  obtain ⟨hx, hi⟩ := hh
  rw [trivialFibrations_toUnit_iff_boundary]
  rintro (_ | n) σ
  · refine ⟨yonedaEquiv.symm ⟨altSlice.coconeVertex h x hx,
      (vertex_mem_fullSubcomplex_iff _).2 hi⟩, ?_⟩
    ext
  · exact exists_boundary_extension_stronglyInitial _ n σ

/-- A cocone in a full simplicial subset that is a colimit cocone of the ambient simplicial
set is a colimit cocone of the full simplicial subset. -/
theorem isColimitCocone_of_comp_fullSubcomplex_ι {P : Set (C _⦋0⦌)}
    (h : K ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}))
    (x : (fullSubcomplex C P : SSet.{u}) _⦋0⦌)
    (hh : IsColimitCocone (h ≫ (fullSubcomplex C P).ι) x.1) : IsColimitCocone h x := by
  obtain ⟨hx', hi⟩ := hh
  have hx : ι₁ ≫ h = const x := by
    rw [← cancel_mono (fullSubcomplex C P).ι, Category.assoc, hx', const_comp]
    rfl
  refine ⟨hx, fun n σ hσ ↦ ?_⟩
  let J := altSlice.postcomp (fullSubcomplex C P).ι (Category.assoc ι₀ h (fullSubcomplex C P).ι)
  obtain ⟨τ, hτ⟩ := hi n (σ ≫ J) (by
    change J.app _ (σ.app _ (boundaryVertex n 0)) = _
    rw [hσ]
    exact altSlice.postcomp_app_coconeVertex _ h x hx hx')
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq τ
  obtain ⟨G', v', k₀, k₁, rfl⟩ := altSlice.exists_lift_eq σ
  rw [altSlice.lift_postcomp, altSlice.comp_lift] at hτ
  obtain ⟨hG, hv⟩ := altSlice.eq_of_lift_eq hτ
  have hvP : ∀ a, v.app _ a ∈ P := fun a ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    have e := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C ↦
      φ.app (op ⦋0⦌) (boundaryVertex n i)) hv
    exact e ▸ (vertex_mem_fullSubcomplex_iff _).1 (v'.app _ (boundaryVertex n i)).2
  have hGP : ∀ a, G.app _ a ∈ P := by
    rintro ⟨⟨k, a⟩, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : K ⊗ Δ[n + 1] ⟶ C ↦ φ.app (op ⦋0⦌) (k, a)) h₀).symm ▸
        (vertex_mem_fullSubcomplex_iff _).1 ((ι₀ ≫ h).app _ k).2
    · exact (congrArg (fun φ : K ⊗ Δ[n + 1] ⟶ C ↦ φ.app (op ⦋0⦌) (k, a)) h₁).symm ▸ hvP a
  refine ⟨altSlice.lift (Subcomplex.lift G (range_le_fullSubcomplex G hGP))
    (Subcomplex.lift v (range_le_fullSubcomplex v hvP)) ?_ ?_, ?_⟩
  · rw [← cancel_mono (fullSubcomplex C P).ι, Category.assoc, Subcomplex.lift_ι, h₀]
    simp only [Category.assoc]
  · rw [← cancel_mono (fullSubcomplex C P).ι, Category.assoc, Subcomplex.lift_ι, h₁,
      Category.assoc, Subcomplex.lift_ι]
  · rw [altSlice.comp_lift]
    congr 1
    · rw [← cancel_mono (fullSubcomplex C P).ι, Category.assoc, Subcomplex.lift_ι, hG]
    · rw [← cancel_mono (fullSubcomplex C P).ι, Category.assoc, Subcomplex.lift_ι, hv]

/-- In a Kan complex every cocone on a diagram with a single vertex and its degeneracies is a
colimit cocone: the pushout-product of a monomorphism with the inclusion of the vertex `0` of
`Δ[1]` is anodyne. -/
theorem isColimitCocone_of_kanComplex [KanComplex C] (h : Δ[0] ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hx : ι₁ ≫ h = const x) : IsColimitCocone h x := by
  refine ⟨hx, fun n σ _ ↦ ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  let p : (Δ[0] : SSet.{u}) ⟶ C := ι₀ ≫ h
  let S : (Δ[0] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    Subcomplex.range ((Δ[0] : SSet.{u}) ◁ ∂Δ[n + 1].ι)
  have hmono : Mono ((Δ[0] : SSet.{u}) ◁ ∂Δ[n + 1].ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    rintro ⟨k, z⟩ ⟨k', z'⟩ e
    exact Prod.ext (show k = k' from congrArg Prod.fst e)
      (Subtype.ext (show z.1 = z'.1 from congrArg Prod.snd e))
  let e := asIso (Subcomplex.toRange ((Δ[0] : SSet.{u}) ◁ ∂Δ[n + 1].ι))
  have he : e.inv ≫ ((Δ[0] : SSet.{u}) ◁ ∂Δ[n + 1].ι) = S.ι :=
    (congrArg (e.inv ≫ ·) (Subcomplex.toRange_ι ((Δ[0] : SSet.{u}) ◁ ∂Δ[n + 1].ι)).symm).trans
      (e.inv_hom_id_assoc _)
  let L : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 0]
  have hL : anodyneExtensions L.ι := anodyneExtensions.horn_ι (n := 1) 0
  have hLend : ∀ d (t : (L : SSet.{u}).obj d), t.1 = endSimplex d 0 := by
    intro d t
    obtain ⟨⟨m⟩⟩ := d
    refine stdSimplex.ext _ _ fun j ↦ ?_
    change t.1 j = 0
    by_contra hj
    refine t.2 ?_
    rw [Set.eq_univ_iff_forall]
    intro a
    rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl ⟨j, (show ∀ a : Fin 2, a ≠ 0 → a = 1 by decide) _ hj⟩
  let g₁ : (S : SSet.{u}) ⊗ Δ[1] ⟶ C := (e.inv ▷ Δ[1]) ≫ G
  let g₀ : (Δ[0] ⊗ Δ[n + 1]) ⊗ (L : SSet.{u}) ⟶ C := fst _ _ ≫ fst _ _ ≫ p
  have hw : (S.ι ▷ (L : SSet.{u})) ≫ g₀ = ((S : SSet.{u}) ◁ L.ι) ≫ g₁ := by
    ext d ⟨s, t⟩
    change p.app d (s.1.1) = G.app d (e.inv.app d s, t.1)
    rw [hLend d t]
    refine Eq.trans ?_ (congrArg (fun φ ↦ φ.app d (e.inv.app d s)) h₀).symm
    exact congrArg (fun φ : (S : SSet.{u}) ⟶ Δ[0] ⊗ Δ[n + 1] ↦ p.app d (φ.app d s).1) he.symm
  let f : (S.unionProd L : SSet.{u}) ⟶ C := (Subcomplex.unionProd.isPushout S L).desc g₀ g₁ hw
  have sq : CommSq f (S.unionProd L).ι (Limits.terminal.from C) (Limits.terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  have := anodyneExtensions_unionProd_ι S L hL (Limits.terminal.from C)
    ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have hG : (S.ι ▷ Δ[1]) ≫ sq.lift = g₁ := by
    rw [← Subcomplex.unionProd.ι₂_ι S L, Category.assoc, sq.fac_left]
    exact (Subcomplex.unionProd.isPushout S L).inr_desc _ _ _
  have hG₀ : ((Δ[0] ⊗ Δ[n + 1]) ◁ L.ι) ≫ sq.lift = g₀ := by
    rw [← Subcomplex.unionProd.ι₁_ι S L, Category.assoc, sq.fac_left]
    exact (Subcomplex.unionProd.isPushout S L).inl_desc _ _ _
  have hG' : ((Δ[0] : SSet.{u}) ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ sq.lift = G := by
    have e₀ : ((Δ[0] : SSet.{u}) ◁ ∂Δ[n + 1].ι) = e.hom ≫ S.ι := (Subcomplex.toRange_ι _).symm
    rw [e₀, comp_whiskerRight, Category.assoc]
    refine (congrArg ((e.hom ▷ Δ[1]) ≫ ·) hG).trans ?_
    change (e.hom ▷ Δ[1]) ≫ (e.inv ▷ Δ[1]) ≫ G = G
    rw [← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp]
  let w : (Δ[n + 1] : SSet.{u}) ⟶ C :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ι₁ ≫ sq.lift
  have hw₁ : ι₁ ≫ sq.lift = snd (Δ[0] : SSet.{u}) Δ[n + 1] ≫ w := by
    have : snd (Δ[0] : SSet.{u}) Δ[n + 1] ≫
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [← Category.assoc (snd _ _), this, Category.id_comp]
  refine ⟨altSlice.lift sq.lift w ?_ hw₁, ?_⟩
  · ext d a
    have hl : endSimplex.{u} d 0 ∈ L.obj d := L.map _ (by
      rw [mem_horn_iff]
      intro hc
      rcases Set.eq_univ_iff_forall.1 hc 1 with ⟨j, hj⟩ | hj
      · exact absurd (show (0 : Fin 2) = 1 from hj) (by decide)
      · exact absurd (show (1 : Fin 2) = 0 from hj) (by decide))
    exact congrArg (fun φ ↦ φ.app d (a, ⟨endSimplex d 0, hl⟩)) hG₀
  · rw [altSlice.comp_lift]
    congr 1
    have hv : snd (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ≫ ∂Δ[n + 1].ι ≫ w =
        snd (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ≫ v := by
      rw [← h₁, ← whiskerLeft_snd_assoc, ← hw₁, ← ι₁_comp_assoc, hG']
    have := congrArg (CartesianMonoidalCategory.lift
      (stdSimplex.isTerminalObj₀.from (∂Δ[n + 1] : SSet.{u})) (𝟙 _) ≫ ·) hv
    simpa using this

/-- A Kan complex has the colimits indexed by the point. -/
theorem hasColimitsOfShape_stdSimplex_zero_of_kanComplex [KanComplex C] :
    HasColimitsOfShape (Δ[0] : SSet.{u}) C := by
  intro p
  refine ⟨fst _ _ ≫ p, yonedaEquiv p, by rw [ι₀_fst_assoc],
    isColimitCocone_of_kanComplex _ _ ?_⟩
  rw [ι₁_fst_assoc]
  exact yonedaEquiv.injective (by rw [yonedaEquiv_const])

/-- A strongly initial vertex has contractible mapping spaces to every vertex. -/
theorem IsStronglyInitial.isHomInitial {x : C _⦋0⦌} (hx : IsStronglyInitial x) :
    IsHomInitial C x := by
  intro y
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n s
  let B : SSet.{u} := Δ[n] ⊗ Δ[1]
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ homSpaceCylinder s) (const x) (const y)
    (by
      rw [comp_const]
      exact lift_const_zero_homSpaceCylinder s)
    (by
      rw [comp_const]
      exact lift_const_one_homSpaceCylinder s)
  obtain ⟨F, hF⟩ := hx.exists_extension (B := B)
    ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))
    (fun b ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    (fun m b _ hb ↦ by
      refine (hf₀ _ _ ?_).trans ?_
      · have hb' : b.2 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m + 1⦌) := fun h ↦
          hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
        obtain ⟨j, hj⟩ := not_not.1 hb' 0
        have h0 : b.2 0 = 0 := le_antisymm
          (hj ▸ stdSimplex.monotone_apply b.2 (Fin.zero_le j)) (Fin.zero_le _)
        exact stdSimplex.ext _ _ fun i ↦ by
          fin_cases i
          exact h0
      · exact SSet.const_app_vertex x _)
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (a : (Δ[n] : SSet.{u}).obj d) (j : Fin 2),
      (a, endSimplex d j) ∈ ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d a j ↦
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (x := x) (y := y)
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ F)
    (by
      ext d a
      exact (congrArg (fun φ ↦ φ.app d ⟨(a, endSimplex d 0), hends d a 0⟩) hF).trans
        (hf₀ d _ rfl))
    (by
      ext d a
      exact (congrArg (fun φ ↦ φ.app d ⟨(a, endSimplex d 1), hends d a 1⟩) hF).trans
        (hf₁ d _ rfl))
  refine ⟨k, homSpaceCylinder_injective ?_⟩
  rw [homSpaceCylinder_comp, hk]
  ext d ⟨t, a⟩
  exact (congrArg (fun φ ↦ φ.app d ⟨(a.1, t),
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)⟩) hF).trans (hfG d _ a.2)

/-- A colimit cocone in the sense of strongly initial vertices is one in the sense of mapping
spaces. -/
theorem IsColimitCocone.sset {p : K ⟶ C} {c : (coconeSpace p) _⦋0⦌}
    (hc : IsColimitCocone (coconeCylinder c) (coconeApex c)) : SSet.IsColimitCocone c := by
  rw [InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (ι₀_coconeCylinder c)
    (ι₁_coconeCylinder c), ← coconeSpaceToAltSlice_app_zero,
    isStronglyInitial_app_iff_of_isIso] at hc
  exact hc.isHomInitial

end InfinityCat
