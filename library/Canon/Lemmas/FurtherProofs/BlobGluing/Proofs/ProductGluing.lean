/-
Gluing on a product field is a quasi-isomorphism.
-/
import Canon.Lemmas.FurtherNotions.BlobComplex.Proofs.Existence
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCategory
import Canon.Lemmas.FurtherProofs.BlobGluing.CylinderCollars
import Canon.Lemmas.FurtherProofs.BlobGluing.EmbeddingsActTrivially
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.CollarReflections
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.GluedExtensions
import Canon.Lemmas.FurtherProofs.BlobGluing.SideFields

/-!
# Gluing on product fields

Gluing a product field on the cylinder `Y × J` to one end of a cylinder on `Y`, or to a manifold
with `Y` in its boundary, is a quasi-isomorphism of blob complexes.  Hence embeddings of intervals
act trivially, and the blob complexes of cylinders and of manifolds with collars form an
A∞ `1`-category and modules over it.

## Main results

* `FurtherProofs.BlobGluing.quasiIso_cylinder_right`,
  `FurtherProofs.BlobGluing.quasiIso_cylinder_left`: gluing product fields to cylinders.
* `FurtherProofs.BlobGluing.nonempty_blobCategory`: the category.
* `FurtherProofs.BlobGluing.nonempty_rightModule`,
  `FurtherProofs.BlobGluing.nonempty_leftModule`: the modules.
-/

open Set PLBlob PLTopology CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

open LocalRelations SystemOfFields OneBall FurtherNotions.BlobComplex

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] {U : LocalRelations S K}

section Extension

variable {X X' W : Manifold (n + 1)} {i : X → W} {i' : X' → W} {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field X'.boundary)} {D : Set (S.Field W.boundary)} {b : S.Field X.boundary}
  {φ : S.Field X → S.Field W} (h : IsExtension S i b φ) {c : S.Field W.boundary}
  (hc : ∀ x, S.bd x = b → S.bd (φ x) = c)
include h hc

/-- Gluing on a fixed field at the right is a quasi-isomorphism if extending fields by it is one. -/
theorem IsExtension.quasiIso_right (hq : QuasiIso (h.hom U hc)) (hC : C = {b}) (hD : D = {c})
    {m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D} (hm : U.IsGluingMap i i' m)
    {e : S.Field X'} (he : S.bd e ∈ C') (hφ : ∀ x, S.bd x = b → S.Restricts i' (φ x) e) :
    QuasiIso ((ρ_ _).inv ≫ _ ◁ U.ofField C' e ≫ m) := by
  subst hC hD
  rwa [h.hom_eq_right hm he hφ hc, Iso.inv_hom_id_assoc]

/-- Gluing on a fixed field at the left is a quasi-isomorphism if extending fields by it is one. -/
theorem IsExtension.quasiIso_left (hq : QuasiIso (h.hom U hc)) (hC : C = {b}) (hD : D = {c})
    {m : U.blobComplex C' ⊗ U.blobComplex C ⟶ U.blobComplex D} (hm : U.IsGluingMap i' i m)
    {e : S.Field X'} (he : S.bd e ∈ C') (hφ : ∀ x, S.bd x = b → S.Restricts i' (φ x) e) :
    QuasiIso ((λ_ _).inv ≫ U.ofField C' e ▷ _ ≫ m) := by
  subst hC hD
  rwa [h.hom_eq_left hm he hφ hc, Iso.inv_hom_id_assoc]

end Extension

/-- Extending fields, followed by a homeomorphism. -/
theorem IsExtension.quasiIso_comp {V V' W : Manifold (n + 1)} {i : V → V'} {b : S.Field V.boundary}
    {φ : S.Field V → S.Field V'} (h : IsExtension S i b φ) {b' : S.Field V'.boundary}
    (hb : ∀ x, S.bd x = b → S.bd (φ x) = b') (hq : QuasiIso (h.hom U hb)) (κ : V'.Homeo W)
    (hc : ∀ x, S.bd x = b → S.bd ((S.map κ ∘ φ) x) = S.map κ.boundary b') :
    QuasiIso ((h.comp (isExtension_map κ b') hb).hom U hc) := by
  have hκ (x) (hx : S.bd x = b') : S.bd (S.map κ x) = S.map κ.boundary b' :=
    hx ▸ S.bd_map κ x
  have := isIso_hom_map κ U rfl hκ
  rw [← hom_comp_hom h (isExtension_map κ b') _ U hb hκ hc rfl fun _ _ => rfl]
  infer_instance

/-- Blob complexes without fields are zero. -/
theorem isZero_blobComplex {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)}
    (h : ∀ x, S.bd x ∉ C) : Limits.IsZero (U.blobComplex C) :=
  (Limits.IsZero.iff_id_eq_zero _).2 (blobComplex_hom_ext fun _ x _ hx => absurd hx.1.2 (h x))

section Cylinder

variable {Y : Manifold n} {d : S.Field Y.bdry} {x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}}
  {a b c : ℝ} {hab : a < b} {hbc : b < c}

/-- If there are no fields on one cylinder, then there are none on the others. -/
theorem isZero_cylinderComplex {J : OneBall} (h : ¬∃ u : S.Field (Y.cylinder J), S.bd u ∈
      S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J) (Y.cylinderSide J) x.1 y.1 d)
    (J' : OneBall) : Limits.IsZero ((U.cylinderComplex d x y).obj J') := by
  obtain ⟨f⟩ := nonempty_hom J' J
  exact isZero_blobComplex fun w hw => h ⟨S.map (Y.cylinderHomeo f) w,
    S.bd_map (Y.cylinderHomeo f) w ▸ Y.map_mem_boundaryConditions f hw⟩

/-- **Gluing on a product field** at the second end of a cylinder is a quasi-isomorphism. -/
theorem quasiIso_cylinder_right {m : (U.cylinderComplex d x y).obj (.mk hab) ⊗
      (U.cylinderComplex d y y).obj (.mk hbc) ⟶ (U.cylinderComplex d x y).obj (.mk (hab.trans hbc))}
    (hm : U.IsGluingMap (Y.cylinderIncl (subset_left hab hbc))
      (Y.cylinderIncl (subset_right hab hbc)) m) {e : S.Field (Y.cylinder (.mk hbc))}
    (he : S.Restricts (Y.cylinderProj (.mk hbc)) y.1 e) :
    QuasiIso ((ρ_ _).inv ≫ _ ◁ U.ofField _ e ≫ m) := by
  by_cases hu : ∃ u : S.Field (Y.cylinder (.mk hab)), S.bd u ∈ S.boundaryConditions _
    (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _) x.1 y.1 d
  · obtain ⟨u, hu⟩ := hu
    obtain ⟨p, r, hp, hr⟩ := exists_restricts_endPart hu
    have hy : S.Restricts p.incl (S.bd u) y := by
      obtain ⟨g, hg, h⟩ := hu.2.1
      exact (Manifold.incl_injective _).comp_left (hg.trans hp.symm) ▸ h
    obtain ⟨ι, hιPL, -, hιp⟩ := p.exists_corner
    have hι (z) : p.restIncl (ι z) = p.incl (Y.bdryIncl z) := (hιp _ _).2 ⟨z, rfl, rfl⟩
    have hrd : S.Restricts ι r d := S.restricts_of_comp hιPL hr
      ((funext hι : p.restIncl ∘ ι = p.incl ∘ Y.bdryIncl) ▸ S.restricts_comp hy y.2)
    obtain ⟨b', hb', -⟩ := existsUnique_collar_right p (J := .mk hbc) hι hrd y.2 (by omega)
    obtain ⟨φ, h, hb, hφ, hq⟩ := exists_quasiIso_collar_right U p (.mk hbc) hr hy y.2 hb'
    obtain ⟨κ, hκ, hκ'⟩ := exists_homeo_collar_end hab hbc hp
    have hc (v) (hv : S.bd v = S.bd u) : S.bd ((S.map κ ∘ φ) v) = S.map κ.boundary b' :=
      (S.bd_map κ _).trans (congrArg _ (hb v hv))
    have hφ' (v) (hv : S.bd v = S.bd u) :
        S.Restricts (Y.cylinderIncl (subset_right hab hbc)) (S.map κ (φ v)) e := by
      obtain ⟨z, hz, hφz⟩ := hφ v hv
      obtain rfl := S.restricts_unique hz he
      exact hκ' ▸ S.restricts_comp (S.restricts_map κ _) hφz
    have hsub {J : OneBall} : (S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J)
        (Y.cylinderSide J) x.1 y.1 d).Subsingleton :=
      subsingleton_boundaryConditions (fun q => ((isBoundaryCover_cylinder Y J).mem_iff q).1) _ _ _
    have hD := hm.bd_mem hu (bd_product_mem he)
      (hκ ▸ S.restricts_comp (S.restricts_map κ _) (h.restricts u rfl)) (hφ' u rfl)
    have hq' := h.quasiIso_comp hb hq κ hc
    have h' := h.comp (isExtension_map κ b') hb
    rw [← hκ] at hm
    exact h'.quasiIso_right hc hq' (hsub.eq_singleton_of_mem hu)
      (hsub.eq_singleton_of_mem (hc u rfl ▸ hD)) hm (bd_product_mem he) hφ'
  · have := (isZero_cylinderComplex hu _).isIso (isZero_cylinderComplex hu _)
      ((ρ_ _).inv ≫ _ ◁ U.ofField _ e ≫ m)
    infer_instance

/-- **Gluing on a product field** at the first end of a cylinder is a quasi-isomorphism. -/
theorem quasiIso_cylinder_left {m : (U.cylinderComplex d x x).obj (.mk hab) ⊗
      (U.cylinderComplex d x y).obj (.mk hbc) ⟶ (U.cylinderComplex d x y).obj (.mk (hab.trans hbc))}
    (hm : U.IsGluingMap (Y.cylinderIncl (subset_left hab hbc))
      (Y.cylinderIncl (subset_right hab hbc)) m) {e : S.Field (Y.cylinder (.mk hab))}
    (he : S.Restricts (Y.cylinderProj (.mk hab)) x.1 e) :
    QuasiIso ((λ_ _).inv ≫ U.ofField _ e ▷ _ ≫ m) := by
  by_cases hu : ∃ u : S.Field (Y.cylinder (.mk hbc)), S.bd u ∈ S.boundaryConditions _
    (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _) x.1 y.1 d
  · obtain ⟨u, hu⟩ := hu
    obtain ⟨p, r, hp, hr⟩ := exists_restricts_startPart hu
    have hx : S.Restricts p.incl (S.bd u) x := by
      obtain ⟨g, hg, h⟩ := hu.1
      exact (Manifold.incl_injective _).comp_left (hg.trans hp.symm) ▸ h
    obtain ⟨ι, hιPL, -, hιp⟩ := p.exists_corner
    have hι (z) : p.restIncl (ι z) = p.incl (Y.bdryIncl z) := (hιp _ _).2 ⟨z, rfl, rfl⟩
    have hrd : S.Restricts ι r d := S.restricts_of_comp hιPL hr
      ((funext hι : p.restIncl ∘ ι = p.incl ∘ Y.bdryIncl) ▸ S.restricts_comp hx x.2)
    obtain ⟨b', hb', -⟩ := existsUnique_collar_left p (J := .mk hab) hι hrd x.2 (by omega)
    obtain ⟨φ, h, hb, hφ, hq⟩ := exists_quasiIso_collar_left U p (.mk hab) hr hx x.2 hb'
    obtain ⟨κ, hκ, hκ'⟩ := exists_homeo_collar_start hab hbc hp
    have hc (v) (hv : S.bd v = S.bd u) : S.bd ((S.map κ ∘ φ) v) = S.map κ.boundary b' :=
      (S.bd_map κ _).trans (congrArg _ (hb v hv))
    have hφ' (v) (hv : S.bd v = S.bd u) :
        S.Restricts (Y.cylinderIncl (subset_left hab hbc)) (S.map κ (φ v)) e := by
      obtain ⟨z, hz, hφz⟩ := hφ v hv
      obtain rfl := S.restricts_unique hz he
      exact hκ' ▸ S.restricts_comp (S.restricts_map κ _) hφz
    have hsub {J : OneBall} : (S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J)
        (Y.cylinderSide J) x.1 y.1 d).Subsingleton :=
      subsingleton_boundaryConditions (fun q => ((isBoundaryCover_cylinder Y J).mem_iff q).1) _ _ _
    have hD := hm.bd_mem (bd_product_mem he) hu (hφ' u rfl)
      (hκ ▸ S.restricts_comp (S.restricts_map κ _) (h.restricts u rfl))
    have hq' := h.quasiIso_comp hb hq κ hc
    have h' := h.comp (isExtension_map κ b') hb
    rw [← hκ] at hm
    exact h'.quasiIso_left hc hq' (hsub.eq_singleton_of_mem hu)
      (hsub.eq_singleton_of_mem (hc u rfl ▸ hD)) hm (bd_product_mem he) hφ'
  · have := (isZero_cylinderComplex hu _).isIso (isZero_cylinderComplex hu _)
      ((λ_ _).inv ≫ U.ofField _ e ▷ _ ≫ m)
    infer_instance

variable (U d) in
/-- The blob complexes of cylinders form an A∞ `1`-category. -/
theorem nonempty_blobCategory : Nonempty (U.BlobCategory d) := by
  refine U.nonempty_blobCategory d (fun C => (exists_homeoAction U _ C).imp fun _ h => h.2)
    fun x y m m' u u' hm hm' hu hu' a b ha hab hb f => ?_
  choose comp hcomp using fun (x y z : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (a b c : ℝ)
    (hab : a < b) (hbc : b < c) => exists_isGluingMap_cylinder U x y z hab hbc
  choose e he using fun (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (J : OneBall) =>
    S.exists_restricts_product (Nat.lt_succ_self n) (.inl (Y.isProduct_cylinderProj J)) x.1
  have hu {x u} (hu : U.IsProductMorphism d x u) : u = fun J => U.ofField _ (e x J) :=
    funext fun J => by
      obtain ⟨e', he', h⟩ := hu J
      rw [h, S.restricts_unique he' (he x J)]
  obtain rfl := hu hu'
  obtain rfl := hu ‹U.IsProductMorphism d y u›
  obtain rfl : m = comp x y y := by
    funext a b c hab hbc
    exact (hm hab hbc).unique (hcomp x y y a b c hab hbc)
  obtain rfl : m' = comp x x y := by
    funext a b c hab hbc
    exact (hm' hab hbc).unique (hcomp x x y a b c hab hbc)
  refine nonempty_homotopy_id_of_quasiIso (hom := U.cylinderComplex d) comp
    (fun x y z => isNatural_cylinder (hcomp x y z _ _ _))
    (fun x y z t _ _ _ _ hab hbc hcd => by
      apply IsGluingMap.assoc
      exacts [hcomp x y z _ _ _ hab hbc, hcomp x z t _ _ _ _ hcd, hcomp y z t _ _ _ hbc hcd,
        hcomp x y t _ _ _ hab _, rfl, rfl, rfl])
    (fun x J => U.ofField _ (e x J)) (fun x _ _ f => U.ofField_product_map (he x _) (he x _) f)
    (fun x _ _ _ hab hbc => ofField_product_comp hab hbc (hcomp x x x _ _ _ hab hbc) (he x _)
      (he x _) (he x _)) (fun x y a b c hab hbc => ?_) (fun x y a b c hab hbc => ?_) x y ha hab hb f
  · exact (congrArg (fun g => QuasiIso g) (GluingMap.padAbove_of_lt hab hbc)).mpr
      (quasiIso_cylinder_right (hcomp x y y _ _ _ hab hbc) (he y _))
  · exact (congrArg (fun g => QuasiIso g) (GluingMap.padBelow_of_lt hab hbc)).mpr
      (quasiIso_cylinder_left (hcomp x x y _ _ _ hab hbc) (he x _))

end Cylinder

section Monoidal

variable {V : Type*} [Category V] [MonoidalCategory V] {P A B F G H : V} {a : 𝟙_ V ⟶ A}
  {b : 𝟙_ V ⟶ B}

theorem glue_right_glue_right {f : P ⊗ A ⟶ F} {f' : F ⊗ B ⟶ H} {g : A ⊗ B ⟶ G} {g' : P ⊗ G ⟶ H}
    (h : f ▷ B ≫ f' = (α_ P A B).hom ≫ P ◁ g ≫ g') :
    ((ρ_ P).inv ≫ P ◁ a ≫ f) ≫ (ρ_ F).inv ≫ F ◁ b ≫ f' =
      (ρ_ P).inv ≫ P ◁ ((λ_ _).inv ≫ (a ⊗ₘ b) ≫ g) ≫ g' := by
  rw [Category.assoc, Category.assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h,
    MonoidalCategory.tensorHom_def]
  monoidal

theorem glue_left_glue_left {f : B ⊗ P ⟶ F} {f' : A ⊗ F ⟶ H} {g : A ⊗ B ⟶ G} {g' : G ⊗ P ⟶ H}
    (h : g ▷ P ≫ g' = (α_ A B P).hom ≫ A ◁ f ≫ f') :
    ((λ_ P).inv ≫ b ▷ P ≫ f) ≫ (λ_ F).inv ≫ a ▷ F ≫ f' =
      (λ_ P).inv ≫ ((λ_ _).inv ≫ (a ⊗ₘ b) ≫ g) ▷ P ≫ g' := by
  rw [Category.assoc, Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← (Iso.inv_comp_eq _).2 h, MonoidalCategory.tensorHom_def']
  monoidal

end Monoidal

section Module

open BlobCategory

variable {M : Manifold (n + 1)} {Y : Manifold n} {d : S.Field Y.bdry} {p : BoundaryPart M Y}
  {r : S.Field p.rest} {x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}}

variable (U) in
/-- A manifold and a cylinder on a part of its boundary have a gluing map. -/
theorem exists_isGluingMap_base {β : S.Field M.boundary} (hr : S.Restricts p.restIncl β r)
    (hx : S.Restricts p.incl β x) (J : OneBall) :
    ∃ m : U.blobComplex {β} ⊗ (U.cylinderComplex d x x).obj J ⟶ (rightComplex U d p r x).obj J,
      U.IsGluingMap (p.base J (.inl rfl)) (p.collarCylinder J (.inl rfl)) m := by
  obtain ⟨e, he, h⟩ := p.exists_isCover_base J
  refine U.exists_isGluingMap h (fun u v hu hv => ⟨x.1, ?_, ?_⟩) fun w u v hwu hwv hu hv => ?_
  · obtain rfl : S.bd u = β := hu
    exact S.restricts_comp (S.restricts_bd u) hx
  · exact he ▸ hv.1.restricts
  · obtain ⟨-, hve, z, hz, hvz⟩ := bd_mem_cylinder_iff.1 hv
    obtain rfl : S.bd u = β := hu
    exact (bd_mem_collar_right_iff p).2 ⟨S.restricts_comp hwu (S.restricts_comp (S.restricts_bd u)
      hr), S.restricts_comp hwv hve, z, hz, S.restricts_comp hwv hvz⟩

variable (U p) in
/-- The blob complexes of a manifold with a collar at the right form a right module. -/
theorem nonempty_rightModule (A : U.BlobCategory d) {ι : Y.bdry → p.rest}
    (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y)) (hr : S.Restricts ι r d) :
    Nonempty (A.RightModule p r) := by
  refine LocalRelations.nonempty_rightModule p r A
    (fun C => (exists_homeoAction U _ C).imp fun _ h => h.2)
    fun x m u hm hu b hb hb' f => ?_
  obtain ⟨β, hβr, hβx⟩ := p.exists_restricts hι hr x.2
  choose g hg using exists_isGluingMap_base U hβr hβx
  refine nonempty_homotopy_id_right (m := m) (v := u)
    (fun {b} hb => (ρ_ _).inv ≫ _ ◁ u (.mk hb) ≫ g (.mk hb)) ?_ (fun {b c} hb hc f => ?_)
    (fun {b c} hb hbc => ?_) hb hb' f
  · obtain ⟨e, he, hue⟩ := hu (.mk one_pos)
    obtain ⟨b', hb', hb''⟩ := existsUnique_collar_right p (J := .mk one_pos) hι hr x.2 (by omega)
    obtain ⟨φ, h, hb, hφ, hq⟩ := exists_quasiIso_collar_right U p (.mk one_pos) hβr hβx x.2 hb'
    rw [hue]
    refine h.quasiIso_right hb hq rfl (eq_singleton_iff_unique_mem.2 ⟨hb', hb''⟩) (hg _)
      (bd_product_mem he) fun v hv => ?_
    obtain ⟨z, hz, hφz⟩ := hφ v hv
    exact S.restricts_unique hz he ▸ hφz
  · obtain ⟨e, he, hue⟩ := hu (.mk hb)
    obtain ⟨e', he', hue'⟩ := hu (.mk hc)
    have h := (hg (.mk hb)).natural (hg (.mk hc)) (f := .homeo (.refl _))
      (g := .homeo (Y.cylinderHomeo f)) (e := .homeo (p.rightHomeo f))
      (funext fun q => Subtype.ext <| congrArg (fun t : (OneBall.mk hc).carrier =>
        (Fin.cons t.1 q.1 : Fin (M.ambientDim + 1) → ℝ)) (map_first f)) rfl
      (fun v hv => ⟨v, S.restricts_id v, hv⟩)
      (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f)
      (exists_splits_homeo _ fun _ => p.map_rightHomeo_mem f)
    rw [push_eq_id rfl, id_tensorHom] at h
    have h' : u (.mk hb) ≫ (U.cylinderComplex d x x).map f = u (.mk hc) := by
      rw [hue, hue']
      exact U.ofField_product_map he he' f
    rw [← h']
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    exact congrArg (fun g => (ρ_ _).inv ≫ _ ◁ u (.mk hb) ≫ g) h
  · obtain ⟨e, he, hue⟩ := hu (.mk hb)
    obtain ⟨e', he', hue'⟩ := hu (.mk hbc)
    obtain ⟨e'', he'', hue''⟩ := hu (.mk (hb.trans hbc))
    have hcomp := A.isGluingMap_comp x x x hb hbc
    have h' : (λ_ _).inv ≫ (u (.mk hb) ⊗ₘ u (.mk hbc)) ≫ A.comp x x x hb hbc =
        u (.mk (hb.trans hbc)) := by
      rw [hue, hue', hue'']
      exact ofField_product_comp hb hbc hcomp he he' he''
    rw [GluingMap.padAbove_of_lt hb hbc, ← h']
    refine glue_right_glue_right ?_
    apply IsGluingMap.assoc
    exacts [hg (.mk hb), hm hb hbc, hcomp, hg (.mk (hb.trans hbc)), rfl, rfl, rfl]

variable (U) in
/-- A cylinder on a part of the boundary of a manifold and the manifold have a gluing map. -/
theorem exists_isGluingMap_base_left {β : S.Field M.boundary} (hr : S.Restricts p.restIncl β r)
    (hx : S.Restricts p.incl β x) (J : OneBall) :
    ∃ m : (U.cylinderComplex d x x).obj J ⊗ U.blobComplex {β} ⟶ (leftComplex U d p r x).obj J,
      U.IsGluingMap (p.collarCylinder J (.inr rfl)) (p.base J (.inr rfl)) m := by
  obtain ⟨e, he, h⟩ := p.exists_isCover_base_left J
  refine U.exists_isGluingMap h.symm (fun v u hv hu => ⟨x.1, ?_, ?_⟩) fun w v u hwv hwu hv hu => ?_
  · exact he ▸ hv.2.1.restricts
  · obtain rfl : S.bd u = β := hu
    exact S.restricts_comp (S.restricts_bd u) hx
  · obtain ⟨hvs, -, z, hz, hvz⟩ := bd_mem_cylinder_iff.1 hv
    obtain rfl : S.bd u = β := hu
    exact (bd_mem_collar_left_iff p).2 ⟨S.restricts_comp hwu (S.restricts_comp (S.restricts_bd u)
      hr), S.restricts_comp hwv hvs, z, hz, S.restricts_comp hwv hvz⟩

variable (U p) in
/-- The blob complexes of a manifold with a collar at the left form a left module. -/
theorem nonempty_leftModule (A : U.BlobCategory d) {ι : Y.bdry → p.rest}
    (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y)) (hr : S.Restricts ι r d) :
    Nonempty (A.LeftModule p r) := by
  refine LocalRelations.nonempty_leftModule p r A
    (fun C => (exists_homeoAction U _ C).imp fun _ h => h.2)
    fun x m u hm hu a ha ha' f => ?_
  obtain ⟨β, hβr, hβx⟩ := p.exists_restricts hι hr x.2
  choose g hg using exists_isGluingMap_base_left U hβr hβx
  refine nonempty_homotopy_id_left (m := m) (v := u)
    (fun {a} ha => (λ_ _).inv ≫ u (.mk ha) ▷ _ ≫ g (.mk ha)) ?_ (fun {a c} ha hc f => ?_)
    (fun {a b} hab hb => ?_) ha ha' f
  · obtain ⟨e, he, hue⟩ := hu (.mk zero_lt_one)
    obtain ⟨b', hb', hb''⟩ := existsUnique_collar_left p (J := .mk zero_lt_one) hι hr x.2 (by omega)
    obtain ⟨φ, h, hb, hφ, hq⟩ := exists_quasiIso_collar_left U p (.mk zero_lt_one) hβr hβx x.2 hb'
    rw [hue]
    refine h.quasiIso_left hb hq rfl (eq_singleton_iff_unique_mem.2 ⟨hb', hb''⟩) (hg _)
      (bd_product_mem he) fun v hv => ?_
    obtain ⟨z, hz, hφz⟩ := hφ v hv
    exact S.restricts_unique hz he ▸ hφz
  · obtain ⟨e, he, hue⟩ := hu (.mk ha)
    obtain ⟨e', he', hue'⟩ := hu (.mk hc)
    have h := (hg (.mk ha)).natural (hg (.mk hc)) (f := .homeo (Y.cylinderHomeo f))
      (g := .homeo (.refl _)) (e := .homeo (p.leftHomeo f)) rfl
      (funext fun q => Subtype.ext <| congrArg (fun t : (OneBall.mk hc).carrier =>
        (Fin.cons t.1 q.1 : Fin (M.ambientDim + 1) → ℝ)) (map_last f))
      (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f)
      (fun v hv => ⟨v, S.restricts_id v, hv⟩)
      (exists_splits_homeo _ fun _ => p.map_leftHomeo_mem f)
    rw [push_eq_id rfl, tensorHom_id] at h
    have h' : u (.mk ha) ≫ (U.cylinderComplex d x x).map f = u (.mk hc) := by
      rw [hue, hue']
      exact U.ofField_product_map he he' f
    rw [← h']
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    exact congrArg (fun g => (λ_ _).inv ≫ u (.mk ha) ▷ _ ≫ g) h
  · obtain ⟨e, he, hue⟩ := hu (.mk hab)
    obtain ⟨e', he', hue'⟩ := hu (.mk hb)
    obtain ⟨e'', he'', hue''⟩ := hu (.mk (hab.trans hb))
    have hcomp := A.isGluingMap_comp x x x hab hb
    have h' : (λ_ _).inv ≫ (u (.mk hab) ⊗ₘ u (.mk hb)) ≫ A.comp x x x hab hb =
        u (.mk (hab.trans hb)) := by
      rw [hue, hue', hue'']
      exact ofField_product_comp hab hb hcomp he he' he''
    rw [GluingMap.padBelow_of_lt hab hb, ← h']
    refine glue_left_glue_left ?_
    apply IsGluingMap.assoc
    exacts [hcomp, hg (.mk (hab.trans hb)), hg (.mk hb), hm hab hb, rfl, rfl, rfl]

end Module

end FurtherProofs.BlobGluing
