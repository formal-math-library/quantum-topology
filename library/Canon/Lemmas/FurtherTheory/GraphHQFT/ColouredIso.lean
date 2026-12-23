/-
Isomorphisms of coloured G-graphs: inverses and composites.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.IsoGroupoid

/-!
# Inverses and composites of isomorphisms of coloured `G`-graphs

The isomorphisms of colours that belong to isomorphisms of coloured `G`-graphs can be inverted and
composed.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.symm`: the inverse of an isomorphism.
* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.trans`: the composite of two isomorphisms.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.exists_refl`: the identity.
* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso.colourIso_between`: the isomorphisms of colours of a
  composite, along any track between.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace GGraph.Iso

variable {P Q R : GGraph X x}

/-- The images under a composite are the images of images. -/
theorem exists_between (f : P.Iso Q) (g : Q.Iso R) {p : P.Point} {r : R.Point}
    {e : P.graph.Stratum} {e'' : R.graph.Stratum} {γ : P.Track p e} {γ'' : R.Track r e''}
    (h : (f.trans g).MapsTrack γ γ'') :
    ∃ (q : Q.Point) (γ' : Q.Track q (e.map f.arc f.coupon)), f.MapsTrack γ γ' ∧
      g.MapsTrack γ' γ'' := by
  obtain ⟨q, hq⟩ := f.exists_point p
  obtain ⟨γ', hγ'⟩ := f.exists_mapsTrack hq γ
  have hr : r.1 = g.mapCompl q.1 :=
    ((f.trans g).eq_of_mapsTrack h).trans (congrArg g.mapCompl hq.symm)
  obtain ⟨γ₁, hγ₁⟩ := g.exists_mapsTrack hr γ'
  have he := (f.trans g).map_eq_of_mapsTrack h
  have he' : (e.map f.arc f.coupon).map g.arc g.coupon = e'' := by
    rw [← he]
    cases e <;> rfl
  subst he'
  rw [(f.trans g).mapsTrack_unique h (f.mapsTrack_comp g hγ' hγ₁)]
  exact ⟨q, γ', hγ', hγ₁⟩

/-- A detour that the inverse carries to another one. -/
theorem mapsDetour_symm_iff (f : P.Iso Q) {p p' : P.Point} {q q' : Q.Point} {β : P.Detour p p'}
    {β' : Q.Detour q q'} : f.symm.MapsDetour β' β ↔ f.MapsDetour β β' := by
  constructor
  · rintro ⟨δ', δ, hδ', hδ, h⟩
    exact ⟨δ, δ', hδ, hδ', fun s => by
      rw [h s]
      exact (f.toDiffeomorph.apply_symm_apply _).symm⟩
  · rintro ⟨δ, δ', hδ, hδ', h⟩
    exact ⟨δ', δ, hδ', hδ, fun s => by
      rw [h s]
      exact (f.toDiffeomorph.symm_apply_apply _).symm⟩

theorem mapsTrack_symm_iff (f : P.Iso Q) {p : P.Point} {q : Q.Point} {e : P.graph.Stratum}
    {e' : Q.graph.Stratum} {γ : P.Track p e} {γ' : Q.Track q e'} :
    f.symm.MapsTrack γ' γ ↔ f.MapsTrack γ γ' :=
  ⟨f.symm.mapsTrack_symm, f.mapsTrack_symm⟩

end GGraph.Iso

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Tensor products of signed identities are identities. -/
theorem tensorIso_signedIso_refl {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ} (e : Fin n → Bool) (A : Fin n → C) :
    tensorIso (𝟭 C) (X := fun i => signed (e i) (A i)) (Y := fun i => signed (e i) (A i)) rfl
      (fun i => signedIso (𝟭 C) (Iso.refl (A i)) rfl) = Iso.refl _ := by
  set E := tensorIso (𝟭 C) (X := fun i => signed (e i) (A i)) (Y := fun i => signed (e i) (A i)) rfl
    fun i => signedIso (𝟭 C) (Iso.refl (A i)) rfl
  have h : E ≪≫ E = E := (transIso_id E E).symm.trans
    ((tensorIso_transIso _ rfl rfl rfl _ _).symm.trans (congrArg (tensorIso _ rfl) (funext fun i =>
      (signedIso_transIso (Functor.leftUnitor (𝟭 C)) _ _ rfl rfl rfl).symm.trans
        (congrArg (signedIso _ · _) ((transIso_id _ _).trans (Iso.trans_refl _))))))
  have h := congrArg (E.symm ≪≫ ·) h
  simpa using h

/-- Inverses of tensor products of signed isomorphisms, for families that are indexed
differently. -/
theorem tensorIso_signedIso_eq_symm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {m n : ℕ} (h : m = n) (h' : n = m) {e : Fin m → Bool}
    {e' : Fin n → Bool} {A : Fin m → C} {B : Fin n → C} (he : ∀ i, e i = e' (i.cast h))
    (he' : ∀ j, e' j = e (j.cast h')) (f : ∀ i, A i ≅ B (i.cast h)) (g : ∀ j, B j ≅ A (j.cast h'))
    (hfg : ∀ i, f i = (g (i.cast h)).symm) :
    tensorIso (𝟭 C) (X := fun i => signed (e i) (A i)) (Y := fun j => signed (e' j) (B j)) h
        (fun i => signedIso (𝟭 C) (f i) (he i)) =
      (tensorIso (𝟭 C) (X := fun j => signed (e' j) (B j)) (Y := fun i => signed (e i) (A i)) h'
        fun j => signedIso (𝟭 C) (g j) (he' j)).symm := by
  subst h
  obtain rfl : e = e' := funext he
  obtain rfl : f = fun i => (g i).symm := funext hfg
  exact tensorIso_signedIso_symm _ g

/-- The identity of a coloured `G`-graph. -/
theorem ColouredXGraph.exists_refl (P : ColouredXGraph S φ) : ∃ F : P.Iso P,
    F.toGraphIso = .refl P.toXGraph ∧ ∀ {p : P.Point} {r : Fin P.graph.arcs}
      (γ : P.Track p (.inl r)) (hr h), F.colourIso hr γ γ h = CategoryTheory.Iso.refl _ := by
  refine exists_iso_of_natural (u := P.colouring) (v := P.colouring) (fun γ => Iso.refl _) ?_ ?_
  · intro p q r β γ γ' hγ b hb
    ext
    simp
  · intro p c γ E
    have hE (top : Bool) : E top = Iso.refl _ := tensorIso_signedIso_refl _ _
    rw [hE, hE]
    simp

namespace ColouredXGraph.Iso

variable {P Q R : ColouredXGraph S φ}

/-- The isomorphisms of colours are compatible with the morphisms of the coupons, read the other way
round. -/
theorem hom_comp' (F : P.Iso Q) {p : P.Point} {q : Q.Point} {c : Fin P.graph.coupons}
    {c' : Fin Q.graph.coupons} (hc : c' = F.coupon c) (γ : P.Track p (.inr c))
    (γ' : Q.Track q (.inr c')) (hγ : F.MapsTrack γ γ')
    (hl : ∀ top, (P.graph.legs c top).length = (Q.graph.legs c' top).length)
    (hs : ∀ top i, ((P.graph.legs c top).get i).2 = ((Q.graph.legs c' top).get (i.cast (hl top))).2)
    (w : ∀ top i, P.colouring.colour (GGraph.leg γ top i) ≅
      Q.colouring.colour (GGraph.leg γ' top (i.cast (hl top))))
    (hw : ∀ top i, ∃ hr h, w top i = F.colourIso hr _ _ h) :
    let E (top : Bool) : P.colouring.base γ top ≅ Q.colouring.base γ' top :=
      tensorIso (𝟭 C) (hl top) fun i => signedIso (𝟭 C) (w top i) (by rw [hs top i])
    (E false).hom ≫ Q.colouring.hom γ' = P.colouring.hom γ ≫ (E true).hom := by
  subst hc
  intro E
  have h := F.hom_comp γ γ' hγ fun top i => F.mapsTrack_leg hγ top i
  extract_lets E' at h
  have hE (top : Bool) : E top = (E' top).symm := by
    exact tensorIso_signedIso_eq_symm (e := fun i => ((P.graph.legs c top).get i).2 != top)
      (e' := fun j => ((Q.graph.legs (F.coupon c) top).get j).2 != top)
      (A := fun i => P.colouring.colour (GGraph.leg γ top i))
      (B := fun j => Q.colouring.colour (GGraph.leg γ' top j)) (hl top)
      (RibbonGraph.length_of_eq_map (F.legs_eq c top)) (fun i => by rw [hs top i])
      (fun i => by rw [RibbonGraph.get_of_eq_map (F.legs_eq c top) i]; rfl) (w top)
      (fun i => (F.colourIso (congrArg Prod.fst (RibbonGraph.get_of_eq_map (F.legs_eq c top) i)) _ _
          (F.mapsTrack_leg hγ top i)).symm) fun i => (hw top i).choose_spec.choose_spec
  rw [hE, hE]
  exact inv_comp_eq_iff.2 h.symm

/-- The inverse of an isomorphism of coloured `G`-graphs. -/
def symm (F : P.Iso Q) : Q.Iso P where
  toGraphIso := F.toGraphIso.symm
  colourIso hr γ' γ h := (F.colourIso (by rw [hr]; exact (F.arc.apply_symm_apply _).symm) γ γ'
    (F.mapsTrack_symm_iff.1 h)).symm
  colourIso_detour hr β' β hβ γ' γ h ρ' ρ hρ' hρ h' b hb' hb := by
    have e := F.colourIso_detour (by rw [hr]; exact (F.arc.apply_symm_apply _).symm) β β'
      (F.mapsDetour_symm_iff.1 hβ) γ γ' (F.mapsTrack_symm_iff.1 h) ρ ρ' hρ hρ'
      (F.mapsTrack_symm_iff.1 h') b hb hb'
    ext
    have e := congrArg Iso.hom e
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv,
      Functor.mapIso_symm] at e ⊢
    rw [Iso.inv_comp_eq, ← Category.assoc, e, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  hom_comp {q p c'} γ' γ hγ h := by
    have hs : ∀ top i, ((P.graph.legs (F.toGraphIso.symm.coupon c') top).get i) =
        Prod.map F.arc.symm id ((Q.graph.legs c' top).get (i.cast (RibbonGraph.length_of_eq_map
          (F.toGraphIso.symm.legs_eq c' top)))) :=
      fun top i => RibbonGraph.get_of_eq_map (F.toGraphIso.symm.legs_eq c' top) i
    have key := F.hom_comp' (F.coupon.apply_symm_apply c').symm γ γ' (F.mapsTrack_symm_iff.1 hγ)
      (fun top => RibbonGraph.length_of_eq_map (F.toGraphIso.symm.legs_eq c' top))
      (fun top i => congrArg Prod.snd (hs top i))
      (fun top i => F.colourIso ((F.arc.apply_symm_apply _).symm.trans
        (congrArg (fun a => F.arc a.1) (hs top i)).symm) _ _ (F.mapsTrack_symm_iff.1 (h top i)))
      fun top i => ⟨_, _, rfl⟩
    exact key

/-- The isomorphisms of colours along two isomorphisms do not depend on the track between. -/
theorem colourIso_between (F : P.Iso Q) (F' : Q.Iso R) {p : P.Point} {q q₁ : Q.Point} {r : R.Point}
    {a : Fin P.graph.arcs} {b b₁ : Fin Q.graph.arcs} {c : Fin R.graph.arcs} {γ : P.Track p (.inl a)}
    {γ' : Q.Track q (.inl b)} {γ₁ : Q.Track q₁ (.inl b₁)} {γ'' : R.Track r (.inl c)} (hb hc h k)
    (hb₁ hc₁ h₁ k₁) : F.colourIso hb γ γ' h ≪≫ F'.colourIso hc γ' γ'' k =
      F.colourIso hb₁ γ γ₁ h₁ ≪≫ F'.colourIso hc₁ γ₁ γ'' k₁ := by
  obtain rfl : q = q₁ := Subtype.ext ((F.eq_of_mapsTrack h).trans (F.eq_of_mapsTrack h₁).symm)
  subst hb
  obtain rfl : b₁ = F.arc a := hb₁
  obtain rfl := F.mapsTrack_unique h h₁
  rfl

/-- Squares beside each other. -/
theorem trans_eq_trans_mapIso {C : Type u} [Category.{v} C] {T : C ⥤ C} {A B D A' B' D' : C}
    {f : A ≅ B} {g : B ≅ D} {i : A ≅ T.obj A'} {j : B ≅ T.obj B'} {k : D ≅ T.obj D'} {f' : A' ≅ B'}
    {g' : B' ≅ D'} (h : f ≪≫ j = i ≪≫ T.mapIso f') (h' : g ≪≫ k = j ≪≫ T.mapIso g') :
    (f ≪≫ g) ≪≫ k = i ≪≫ T.mapIso (f' ≪≫ g') := by
  rw [Iso.trans_assoc, h', ← Iso.trans_assoc, h, Iso.trans_assoc, Functor.mapIso_trans]

/-- Squares beside each other. -/
theorem trans_hom_comp {C : Type u} [Category.{v} C] {A B D A' B' D' : C} {i : A ≅ B} {j : B ≅ D}
    {i' : A' ≅ B'} {j' : B' ≅ D'} {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'}
    (hi : i.hom ≫ g = f ≫ i'.hom) (hj : j.hom ≫ h = g ≫ j'.hom) :
    (i ≪≫ j).hom ≫ h = f ≫ (i' ≪≫ j').hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, hj, ← Category.assoc, hi, Category.assoc]

/-- The composite of two isomorphisms of coloured `G`-graphs. -/
def trans (F : P.Iso Q) (F' : Q.Iso R) : P.Iso R where
  toGraphIso := F.toGraphIso.trans F'.toGraphIso
  colourIso hc γ γ'' h :=
    let H := F.exists_between F'.toGraphIso h
    F.colourIso rfl γ H.choose_spec.choose H.choose_spec.choose_spec.1 ≪≫
      F'.colourIso hc H.choose_spec.choose γ'' H.choose_spec.choose_spec.2
  colourIso_detour {p p' _ _ _ _} hr β β'' hβ γ γ'' h ρ ρ'' hρ hρ'' h' b hb hb'' := by
    obtain ⟨q, γ', hγ, hγ'⟩ := F.exists_between F'.toGraphIso h
    obtain ⟨δ, δ'', rfl, rfl, hδ⟩ := hβ
    obtain ⟨q', hq'⟩ := F.exists_point p'
    let δ' : Path q'.1 q.1 := (δ.map F.mapCompl.continuous).cast hq' (F.eq_of_mapsTrack hγ)
    have hβ : F.MapsDetour (.mk δ) (q := q') (q' := q) (.mk δ') := ⟨δ, δ', rfl, rfl, fun _ => rfl⟩
    have hβ' : F'.MapsDetour (p := q') (p' := q) (.mk δ') (.mk δ'') := ⟨δ', δ'', rfl, rfl, hδ⟩
    subst hρ hρ''
    have hρ := F.mapsTrack_of_mapsDetour hβ hγ
    have hρ' := F'.mapsTrack_of_mapsDetour hβ' hγ'
    have hb' := (F.elem_eq_of_mapsDetour φ hβ).trans hb
    have e₁ := F.colourIso_detour rfl _ _ hβ γ γ' hγ _ _ rfl rfl hρ b hb hb'
    have e₂ := F'.colourIso_detour hr _ _ hβ' γ' γ'' hγ' _ _ rfl rfl hρ' b hb' hb''
    refine (congrArg (· ≪≫ _) (colourIso_between F F' _ _ _ _ rfl hr hρ hρ')).trans (Eq.trans ?_
      (congrArg (_ ≪≫ (S.action.F b).mapIso ·) (colourIso_between F F' rfl hr hγ hγ' _ _ _ _)))
    exact trans_eq_trans_mapIso e₁ e₂
  hom_comp {p r c} γ γ'' hγ h := by
    obtain ⟨q, γ', h₁, h₂⟩ := F.exists_between F'.toGraphIso hγ
    have e₁ := F.hom_comp γ γ' h₁ fun top i => F.mapsTrack_leg h₁ top i
    have e₂ := F'.hom_comp γ' γ'' h₂ fun top i => F'.mapsTrack_leg h₂ top i
    extract_lets E₁ at e₁
    extract_lets E₂ at e₂
    intro E
    have hE (top : Bool) : E top = E₂ top ≪≫ E₁ top := by
      refine Eq.trans ?_ (transIso_id _ _)
      refine Eq.trans (congrArg (tensorIso _ _) (funext fun i => ?_))
        (tensorIso_transIso (Functor.leftUnitor (𝟭 C))
          (RibbonGraph.length_of_eq_map (F'.legs_eq (F.coupon c) top))
          (RibbonGraph.length_of_eq_map (F.legs_eq c top))
          (RibbonGraph.length_of_eq_map ((F.toGraphIso.trans F'.toGraphIso).legs_eq c top)) _ _)
      refine Eq.trans (congrArg (signedIso _ · _) ?_)
        (signedIso_transIso (Functor.leftUnitor (𝟭 C)) _ _ _ _ _)
      exact (congrArg CategoryTheory.Iso.symm (colourIso_between F F' _ _ _ _ _ _
        (F.mapsTrack_leg h₁ top _) (F'.mapsTrack_leg h₂ top i))).trans
          ((CategoryTheory.Iso.trans_symm _ _).trans (transIso_id _ _).symm)
    rw [hE, hE]
    exact trans_hom_comp e₂ e₁

end ColouredXGraph.Iso

end FurtherTheory.GraphHQFT
