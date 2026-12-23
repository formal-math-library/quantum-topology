/-
Isomorphisms of coloured G-graphs: detours and the identity.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageLeg
import Canon.Lemmas.HQFT.OrientationPreserving

/-!
# Isomorphisms of coloured `G`-graphs

An isomorphism of `G`-graphs carries detours to detours with the same elements.  The isomorphisms of
the colourings of one graph over the identity are the strong isomorphisms.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.Iso.refl`: the identity.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.Iso.exists_equiv_track`: images of tracks.
* `FurtherTheory.GraphHQFT.GGraph.Iso.elem_eq_of_mapsDetour`: elements of detours are kept.
* `FurtherTheory.GraphHQFT.exists_iso_refl_iff`: strong isomorphisms.
-/

open Set CategoryTheory Limits MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x}

namespace GGraph.Iso

variable (f : P.Iso Q)

/-- The image of a base point. -/
theorem exists_point (p : P.Point) : ∃ q : Q.Point, q.1 = f.mapCompl p.1 := by
  refine ⟨⟨f.mapCompl p.1, ?_⟩, rfl⟩
  rcases p.2 with h | h
  · exact .inl (f.image_boundaryPoints ▸ mem_image_of_mem _ h)
  · exact .inr (f.image_points ▸ mem_image_of_mem _ h)

theorem eq_of_mapsTrack {p : P.Point} {q : Q.Point} {e : P.graph.Stratum} {e' : Q.graph.Stratum}
    {γ : P.Track p e} {γ' : Q.Track q e'} (h : f.MapsTrack γ γ') : q.1 = f.mapCompl p.1 := by
  obtain ⟨_, _, δ, δ', _, _, _, _, hδ, -⟩ := h
  exact Subtype.ext (by have := hδ 0; rwa [Path.source, Path.source] at this)

theorem mapsDetour_iff {p p' : P.Point} {q q' : Q.Point} (hp : q.1 = f.mapCompl p.1)
    (hp' : q'.1 = f.mapCompl p'.1) {β : P.Detour p p'} {β' : Q.Detour q q'} :
    f.MapsDetour β β' ↔ β' = (β.map f.mapCompl).cast hp hp' := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨q', hq'⟩ := q'
  obtain rfl : q = f.mapCompl p.1 := hp
  obtain rfl : q' = f.mapCompl p'.1 := hp'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  constructor
  · rintro ⟨δ, δ', rfl, rfl, h⟩
    obtain rfl : δ' = δ.map f.mapCompl.continuous := Path.ext (funext fun s => Subtype.ext (h s))
    rfl
  · rintro rfl
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
    exact ⟨δ, δ.map f.mapCompl.continuous, rfl, rfl, fun _ => rfl⟩

/-- The inverse of the map of the points off the graph. -/
def symmCompl : C(↥Q.graph.supportᶜ, ↥P.graph.supportᶜ) :=
  ⟨fun w => ⟨f.toDiffeomorph.symm w, fun h => w.2 (by
    have := f.mem_support_iff.2 h
    rwa [Diffeomorph.apply_symm_apply] at this)⟩,
    (f.toDiffeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem symmCompl_mapCompl (w : ↥P.graph.supportᶜ) : f.symmCompl (f.mapCompl w) = w :=
  Subtype.ext (f.toDiffeomorph.symm_apply_apply _)

theorem mapCompl_symmCompl (w : ↥Q.graph.supportᶜ) : f.mapCompl (f.symmCompl w) = w :=
  Subtype.ext (f.toDiffeomorph.apply_symm_apply _)

/-- Every base point is the image of one. -/
theorem exists_point' (q : Q.Point) :
    ∃ p : P.Point, q.1 = f.mapCompl p.1 := by
  refine ⟨⟨f.symmCompl q.1, ?_⟩, (f.mapCompl_symmCompl _).symm⟩
  have key : ∀ p : P.space.W, f.toDiffeomorph p = q.1 → (f.symmCompl q.1 : P.space.W) = p :=
    fun p hp => by
      change f.toDiffeomorph.symm q.1 = p
      rw [← hp, Diffeomorph.symm_apply_apply]
  rcases q.2 with h | h
  · obtain ⟨p, hp, hpq⟩ := f.image_boundaryPoints.ge h
    exact .inl (key p hpq ▸ hp)
  · obtain ⟨p, hp, hpq⟩ := f.image_points.ge h
    exact .inr (key p hpq ▸ hp)

/-- **The images of tracks** give a bijection between the tracks of a stratum and those of its
image. -/
theorem exists_equiv_track {p : P.Point} {q : Q.Point} (hpq : q.1 = f.mapCompl p.1)
    (e : P.graph.Stratum) : ∃ E : P.Track p e ≃ Q.Track q (e.map f.arc f.coupon),
      ∀ γ γ', f.MapsTrack γ γ' ↔ E γ = γ' := by
  obtain ⟨q, hq⟩ := q
  obtain rfl : q = f.mapCompl p.1 := hpq
  choose F hF using fun γ : P.Track p e => f.exists_mapsTrack (q := ⟨f.mapCompl p.1, hq⟩) rfl γ
  obtain ⟨w, ρ, ρ', H⟩ := f.exists_close e
  have hb : Function.Bijective F := by
    constructor
    · intro γ₁ γ₂ h
      have key : ∀ γ : P.Track p e, ∃ δ : Path p.1 w, γ = .mk (δ.trans ρ) ∧
          F γ = .mk (((δ.map f.mapCompl.continuous).cast rfl rfl).trans ρ') := by
        intro γ
        obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
        have e : Path.Homotopic.Quotient.mk γ = .mk ((γ.trans ρ.symm).trans ρ) := by
          simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
            Path.Homotopic.Quotient.trans_assoc]
        exact ⟨γ.trans ρ.symm, e, f.mapsTrack_unique (hF _)
          (e ▸ H (q := ⟨f.mapCompl p.1, hq⟩) rfl (γ.trans ρ.symm))⟩
      obtain ⟨δ₁, rfl, h₁⟩ := key γ₁
      obtain ⟨δ₂, rfl, h₂⟩ := key γ₂
      rw [h₁, h₂, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h
      have h := congrArg (fun γ => Path.Homotopic.Quotient.trans γ (.symm (.mk ρ'))) h
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl] at h
      have h := ((Path.Homotopic.Quotient.eq.1 h).map f.symmCompl).pathCast
        (f.symmCompl_mapCompl _).symm (f.symmCompl_mapCompl _).symm
      have hδ : ∀ δ : Path p.1 w, (((δ.map f.mapCompl.continuous).cast rfl rfl).map
          f.symmCompl.continuous).cast (f.symmCompl_mapCompl _).symm
            (f.symmCompl_mapCompl _).symm = δ :=
        fun δ => Path.ext (funext fun s => f.symmCompl_mapCompl _)
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
      rw [show Path.Homotopic.Quotient.mk δ₁ = .mk δ₂ from
        Path.Homotopic.Quotient.eq.2 (hδ δ₁ ▸ hδ δ₂ ▸ h)]
    · intro γ'
      obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ'
      let δ : Path p.1 w := ((γ'.trans ρ'.symm).map f.symmCompl.continuous).cast
        (f.symmCompl_mapCompl _).symm (f.symmCompl_mapCompl _).symm
      have hδ : (δ.map f.mapCompl.continuous).cast rfl rfl = γ'.trans ρ'.symm :=
        Path.ext (funext fun s => f.mapCompl_symmCompl _)
      have h := H (q := ⟨f.mapCompl p.1, hq⟩) rfl δ
      refine ⟨_, (f.mapsTrack_unique (hF _) h).trans ?_⟩
      rw [hδ]
      simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
  exact ⟨.ofBijective F hb, fun γ γ' => ⟨f.mapsTrack_unique (hF γ), fun h => h ▸ hF γ⟩⟩

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

theorem _root_.FurtherTheory.GraphHQFT.GGraph.elem_eq_of_rep (g : P.mapClass.Rep) {p q : P.Point}
    (β : P.Detour p q) : elem φ β = φ (.op (FundamentalGroup.fromPath
      ((β.map g.1.1).cast (g.1.2 p.1 p.2).symm (g.1.2 q.1 q.2).symm))) := by
  exact congrArg (Quotient.lift _ _) g.2.symm

/-- **The image of a detour** has the same element. -/
theorem elem_eq_of_mapsDetour {p p' : P.Point} {q q' : Q.Point} {β : P.Detour p p'}
    {β' : Q.Detour q q'} (h : f.MapsDetour β β') : elem φ β' = elem φ β := by
  obtain ⟨δ, δ', rfl, rfl, h⟩ := h
  obtain ⟨g, g', H⟩ := f.mapClass_eq
  rw [elem_eq_of_rep φ g, elem_eq_of_rep φ g']
  exact congrArg (fun δ => φ (.op (FundamentalGroup.fromPath (.mk δ))))
    (Path.ext (funext fun s => H _ _ (h s)) :
      (δ'.map g'.1.1.continuous).cast (g'.1.2 q.1 q.2).symm (g'.1.2 q'.1 q'.2).symm =
        (δ.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm (g.1.2 p'.1 p'.2).symm)

/-- The image of a detour followed by a track is the composite of the images. -/
theorem mapsTrack_of_mapsDetour {p p' : P.Point} {q q' : Q.Point} {e : P.graph.Stratum}
    {e' : Q.graph.Stratum} {β : P.Detour p' p} {β' : Q.Detour q' q} (hβ : f.MapsDetour β β')
    {γ : P.Track p e} {γ' : Q.Track q e'} (h : f.MapsTrack γ γ') :
    f.MapsTrack (p := p') (q := q') (β.trans γ) (β'.trans γ') := by
  obtain ⟨ε, ε', rfl, rfl, hε⟩ := hβ
  obtain ⟨w, w', δ, δ', ρ, ρ', rfl, rfl, hδ, H⟩ := h
  refine ⟨w, w', ε.trans δ, ε'.trans δ', ρ, ρ', ?_, ?_, fun s => ?_, H⟩
  · simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  · simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hε _, hδ _]

end GGraph.Iso

/-- The identity of a `G`-graph. -/
def GGraph.Iso.refl (P : GGraph X x) : P.Iso P where
  toDiffeomorph := Diffeomorph.refl _ _ _
  isPreserving := ManifoldOrientation.isPreserving_id _
  image_boundaryPoints := image_id _
  image_points := image_id _
  arc := .refl _
  coupon := .refl _
  legs_eq c top := by simp
  image_face e := by
    rw [Equiv.coe_refl, Equiv.coe_refl, Sum.map_id_id]
    exact image_id _
  framing_eq e p hp q hq h := by
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have key : ∀ e' : P.graph.Stratum, e' = e → q ∈ P.graph.face e' →
        P.graph.rise e p 0 = P.graph.rise e' q 0 → (∀ b, p.2 = level b ↔ q.2 = level b) ∧
          SameRay ℝ (velocity (P.graph.rise e p)) (velocity (P.graph.rise e' q)) := by
      rintro e' rfl hq h
      have := P.graph.injOn_thick e' (P.graph.face_subset e' hp h0) (P.graph.face_subset e' hq h0) h
      obtain rfl : p = q := Prod.ext (congrArg (·.1) this) (congrArg (·.2.1) this)
      exact ⟨fun _ => Iff.rfl, .refl _⟩
    exact key _ (by simp) hq h
  mapClass_eq := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep P.mapClass
    exact ⟨⟨g, hg⟩, ⟨g, hg⟩, fun w w' h => congrArg g.1 (Subtype.ext h)⟩

/-- Every track is its own image under the identity. -/
theorem GGraph.Iso.mapsTrack_refl {p : P.Point} {e : P.graph.Stratum} (γ : P.Track p e) :
    (GGraph.Iso.refl P).MapsTrack γ γ := by
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  refine ⟨_, _, δ, δ, .refl _, .refl _, ?_, ?_, fun _ => rfl,
    fun _ => ⟨P.graph.copy_mem_above e, P.graph.copy_mem_above e⟩, (1 / 2, 1 / 2),
    P.graph.centre_mem_face e, 1, by norm_num, rfl, rfl,
    fun z hz => P.graph.rise_mem_above e (P.graph.centre_mem_face e) hz⟩ <;>
  simp [Path.Homotopic.Quotient.mk_trans]

theorem GGraph.Iso.mapsTrack_refl_iff {p : P.Point} {e : P.graph.Stratum} {γ γ' : P.Track p e} :
    (GGraph.Iso.refl P).MapsTrack γ γ' ↔ γ' = γ :=
  ⟨fun h => (GGraph.Iso.refl P).mapsTrack_unique h (GGraph.Iso.mapsTrack_refl γ),
    fun h => h ▸ GGraph.Iso.mapsTrack_refl γ⟩

theorem GGraph.Iso.mapsDetour_refl_iff {p q : P.Point} {β β' : P.Detour p q} :
    (GGraph.Iso.refl P).MapsDetour β β' ↔ β' = β := by
  constructor
  · rintro ⟨δ, δ', rfl, rfl, h⟩
    obtain rfl : δ' = δ := Path.ext (funext fun s => Subtype.ext (h s))
    rfl
  · rintro rfl
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β'
    exact ⟨δ, δ, rfl, rfl, fun _ => rfl⟩

/-- Inverses of tensor products of signed isomorphisms. -/
theorem tensorIso_signedIso_symm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ} (e : Fin n → Bool) {X Y : Fin n → C} (f : ∀ i, X i ≅ Y i) :
    tensorIso (𝟭 C) (X := fun i => signed (e i) (Y i)) (Y := fun i => signed (e i) (X i)) rfl
        (fun i => signedIso (𝟭 C) (f i).symm rfl) =
      (tensorIso (𝟭 C) (X := fun i => signed (e i) (X i)) (Y := fun i => signed (e i) (Y i)) rfl
        fun i => signedIso (𝟭 C) (f i) rfl).symm := by
  have key : ∀ {X Y Z : Fin n → C} (f : ∀ i, X i ≅ Y i) (g : ∀ i, Y i ≅ Z i),
      tensorIso (𝟭 C) (X := fun i => signed (e i) (X i)) (Y := fun i => signed (e i) (Y i)) rfl
          (fun i => signedIso (𝟭 C) (f i) rfl) ≪≫
        tensorIso (𝟭 C) (X := fun i => signed (e i) (Y i)) (Y := fun i => signed (e i) (Z i)) rfl
          (fun i => signedIso (𝟭 C) (g i) rfl) =
      tensorIso (𝟭 C) (X := fun i => signed (e i) (X i)) (Y := fun i => signed (e i) (Z i)) rfl
          fun i => signedIso (𝟭 C) (f i ≪≫ g i) rfl := by
    intro X Y Z f g
    refine (transIso_id _ _).symm.trans ((tensorIso_transIso _ rfl rfl rfl _ _).symm.trans
      (congrArg (tensorIso _ rfl) (funext fun i => ?_)))
    refine (signedIso_transIso (Functor.leftUnitor (𝟭 C)) (f i) (g i) rfl rfl rfl).symm.trans ?_
    exact congrArg (signedIso _ · _) (transIso_id _ _)
  have h₁ : ∀ X : Fin n → C, tensorIso (𝟭 C) (X := fun i => signed (e i) (X i))
      (Y := fun i => signed (e i) (X i)) rfl (fun i => signedIso (𝟭 C) (Iso.refl (X i)) rfl) =
        Iso.refl _ := by
    intro X
    have h := key (fun i => Iso.refl (X i)) fun i => Iso.refl (X i)
    simp only [Iso.trans_refl] at h
    ext
    have h := congrArg Iso.hom h
    rw [Iso.trans_hom] at h
    exact (cancel_epi _).1 (h.trans (Category.comp_id _).symm)
  have h := key (fun i => (f i).symm) f
  simp only [Iso.symm_self_id] at h
  rw [h₁] at h
  ext
  have h := congrArg Iso.hom h
  exact (Iso.comp_hom_eq_id _).1 h

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

theorem inv_comp_eq_iff {C : Type u} [Category.{v} C] {A B A' B' : C} {E : A ≅ B} {E' : A' ≅ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} : E.inv ≫ f = g ≫ E'.inv ↔ f ≫ E'.hom = E.hom ≫ g := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]

/-- A strong isomorphism of colourings is an isomorphism over the identity. -/
theorem exists_iso_of_natural {u v : Colouring S φ P}
    (w : ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)), u.colour γ ≅ v.colour γ)
    (hw : ∀ {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour q p) (γ : P.Track p (.inl r))
      (γ' : P.Track q (.inl r)) (hγ : β.trans γ = γ') (b : G) (hb : GGraph.elem φ β = b),
      u.iso β γ γ' hγ b hb ≪≫ (S.action.F b).mapIso (w γ) = w γ' ≪≫ v.iso β γ γ' hγ b hb)
    (hh : ∀ {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)),
      let E (top : Bool) : u.base γ top ≅ v.base γ top :=
        tensorIso (𝟭 C) rfl fun i => signedIso (𝟭 C) (w (GGraph.leg γ top i)) rfl
      u.hom γ ≫ (E true).hom = (E false).hom ≫ v.hom γ) :
    ∃ F : ColouredXGraph.Iso (S := S) (φ := φ) ⟨P, u⟩ ⟨P, v⟩, F.toGraphIso = .refl P ∧
      ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) hr h,
        F.colourIso hr γ γ h = w γ := by
  have hpq : ∀ {p q : P.Point} {e e' : P.graph.Stratum} {γ : P.Track p e} {γ' : P.Track q e'},
      (GGraph.Iso.refl P).MapsTrack γ γ' → q = p := fun h =>
    Subtype.ext ((GGraph.Iso.refl P).eq_of_mapsTrack h)
  let cI {p q : P.Point} {r r' : Fin P.graph.arcs} (hr : r' = r) (γ : P.Track p (.inl r))
      (γ' : P.Track q (.inl r')) (h : (GGraph.Iso.refl P).MapsTrack γ γ') :
      u.colour γ ≅ v.colour γ' := by
    obtain rfl := hpq h
    subst hr
    obtain rfl := GGraph.Iso.mapsTrack_refl_iff.1 h
    exact w γ'
  have hcI {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r = r)
      (h : (GGraph.Iso.refl P).MapsTrack γ γ) : cI hr γ γ h = w γ := rfl
  refine ⟨⟨.refl P, cI, ?_, ?_⟩, rfl, hcI⟩
  · intro p p' q q' r r' hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' b hb hb'
    obtain rfl := hpq h
    obtain rfl := hpq h'
    obtain rfl : r' = r := hr
    obtain rfl := GGraph.Iso.mapsTrack_refl_iff.1 h
    obtain rfl := GGraph.Iso.mapsTrack_refl_iff.1 h'
    obtain rfl := GGraph.Iso.mapsDetour_refl_iff.1 hβ
    exact (hw β' γ' ρ' hρ b hb).symm
  · intro p q c γ γ' h h' E
    obtain rfl := hpq h
    obtain rfl := GGraph.Iso.mapsTrack_refl_iff.1 h
    have hE (top : Bool) : E top = (tensorIso (𝟭 C) rfl fun i =>
        signedIso (𝟭 C) (w (GGraph.leg γ' top i)) rfl : u.base γ' top ≅ v.base γ' top).symm := by
      refine Eq.trans ?_ (tensorIso_signedIso_symm _ fun i => w (GGraph.leg γ' top i))
      exact congrArg (tensorIso (𝟭 C) rfl) (funext fun i => congrArg
        (fun F => signedIso (𝟭 C) (Iso.symm F) rfl) (hcI (GGraph.leg γ' top i) rfl (h' top i)))
    rw [hE, hE]
    exact inv_comp_eq_iff.2 (hh γ')


/-- **Strong isomorphisms** of colourings of a `G`-graph are the isomorphisms over the identity. -/
theorem exists_iso_refl_iff (u v : Colouring S φ P) :
    (∃ F : ColouredXGraph.Iso (S := S) (φ := φ) ⟨P, u⟩ ⟨P, v⟩, F.toGraphIso = .refl P) ↔
      ∃ w : ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)),
          u.colour γ ≅ v.colour γ,
        (∀ {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour q p) (γ : P.Track p (.inl r))
          (γ' : P.Track q (.inl r)) (hγ : β.trans γ = γ') (b : G) (hb : GGraph.elem φ β = b),
          u.iso β γ γ' hγ b hb ≪≫ (S.action.F b).mapIso (w γ) = w γ' ≪≫ v.iso β γ γ' hγ b hb) ∧
        ∀ {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)),
          let E (top : Bool) : u.base γ top ≅ v.base γ top :=
            tensorIso (𝟭 C) rfl fun i => signedIso (𝟭 C) (w (GGraph.leg γ top i)) rfl
          u.hom γ ≫ (E true).hom = (E false).hom ≫ v.hom γ := by
  constructor
  · rintro ⟨⟨F, cI, cD, hc⟩, hF⟩
    obtain rfl : F = .refl P := hF
    refine ⟨fun γ => cI rfl γ γ (GGraph.Iso.mapsTrack_refl γ), fun β γ γ' hγ b hb => ?_,
      fun γ => ?_⟩
    · exact (cD rfl β β (GGraph.Iso.mapsDetour_refl_iff.2 rfl) γ γ (GGraph.Iso.mapsTrack_refl γ)
        γ' γ' hγ hγ (GGraph.Iso.mapsTrack_refl γ') b hb hb).symm
    · intro E
      have h := hc γ γ (GGraph.Iso.mapsTrack_refl γ) fun top i => GGraph.Iso.mapsTrack_refl _
      extract_lets E' at h
      have hE (top : Bool) : E' top = (E top).symm := tensorIso_signedIso_symm _ _
      rw [hE, hE] at h
      exact inv_comp_eq_iff.1 h
  · rintro ⟨w, hw, hh⟩
    obtain ⟨F, h, -⟩ := exists_iso_of_natural w hw hh
    exact ⟨F, h⟩

namespace ColouredXGraph.Iso

variable {P Q : ColouredXGraph S φ} (F F' : P.Iso Q)

/-- The isomorphisms of colours are determined by one along one track of each arc. -/
theorem colourIso_eq (hF : F.toGraphIso = F'.toGraphIso) {p p' : P.Point} {q q' : Q.Point}
    {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} {γ : P.Track p (.inl r)}
    {γ' : Q.Track q (.inl r')} (hr hr' h h')
    (H : F.colourIso hr γ γ' h = F'.colourIso hr' γ γ' h') {ρ : P.Track p' (.inl r)}
    {ρ' : Q.Track q' (.inl r')} (k k') : F.colourIso hr ρ ρ' k = F'.colourIso hr' ρ ρ' k' := by
  let β : P.Detour p' p := ρ.trans γ.symm
  let β' : Q.Detour q' q := ρ'.trans γ'.symm
  have hβ : β.trans γ = ρ := by simp [β]
  have hβ' : β'.trans γ' = ρ' := by simp [β']
  have hm : F.MapsDetour β β' := by
    have hm := (F.mapsDetour_iff (F.eq_of_mapsTrack k) (F.eq_of_mapsTrack h)).2 (rfl :
      _ = (β.map F.mapCompl).cast (F.eq_of_mapsTrack k) (F.eq_of_mapsTrack h))
    have e := F.mapsTrack_unique (hβ ▸ F.mapsTrack_of_mapsDetour hm h) k
    convert hm
    simp [β', ← e]
  have e := F.colourIso_detour hr β β' hm γ γ' h ρ ρ' hβ hβ' k _ rfl
    (F.elem_eq_of_mapsDetour φ hm)
  have e' := F'.colourIso_detour hr' β β' (hF ▸ hm) γ γ' h' ρ ρ' hβ hβ' k' _ rfl
    (F.elem_eq_of_mapsDetour φ hm)
  rw [← H] at e'
  ext
  exact (cancel_mono _).1 (congrArg Iso.hom (e.trans e'.symm))

/-- The morphism of a coupon vanishes exactly if that of its image does. -/
theorem hom_eq_zero_iff {p : P.Point} {q : Q.Point} {c : Fin P.graph.coupons}
    {γ : P.Track p (.inr c)} {γ' : Q.Track q (.inr (F.coupon c))} (h : F.MapsTrack γ γ') :
    P.colouring.hom γ = 0 ↔ Q.colouring.hom γ' = 0 := by
  have e := F.hom_comp γ γ' h fun top i => F.mapsTrack_leg h top i
  extract_lets E at e
  constructor <;> intro h
  · rw [h, comp_zero] at e
    exact (cancel_mono _).1 (e.symm.trans zero_comp.symm)
  · rw [h, zero_comp] at e
    exact (cancel_epi _).1 (e.trans comp_zero.symm)

/-- The morphisms of the coupons are determined by the isomorphism. -/
theorem colouring_eq {P : ColouredXGraph S φ} {Q : GGraph X x} {u : Precolouring S φ Q}
    {m m' h h'} (F : P.Iso ⟨Q, { u with hom := m, hom_natural := h }⟩)
    (F' : P.Iso ⟨Q, { u with hom := m', hom_natural := h' }⟩) (hF : F.toGraphIso = F'.toGraphIso)
    (H : ∀ {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
      (γ : P.Track p (.inl r)) (γ' : Q.Track q (.inl r')) hr hr' k k',
        F.colourIso hr γ γ' k = F'.colourIso hr' γ γ' k') :
    ({ u with hom := m, hom_natural := h } : Colouring S φ Q) =
      { u with hom := m', hom_natural := h' } := by
  congr 1
  funext q c' γ'
  obtain ⟨c, rfl⟩ := F.coupon.surjective c'
  obtain ⟨p, hp⟩ := F.exists_point' q
  obtain ⟨E, hE⟩ := F.exists_equiv_track hp (.inr c)
  have hγ := (hE (E.symm γ') γ').2 (E.apply_symm_apply γ')
  have hl := fun top i => F.mapsTrack_leg hγ top i
  obtain ⟨f, cI, cD, hc⟩ := F
  obtain ⟨f', cI', cD', hc'⟩ := F'
  obtain rfl : f = f' := hF
  have e := hc _ γ' hγ hl
  have e' := hc' _ γ' hγ hl
  obtain rfl : @cI = @cI' := by
    funext p q r r' hr γ γ' k
    exact H γ γ' hr hr k k
  have key : ∀ {A B D : C} (E : B ≅ D) {f g : A ⟶ B}, f ≫ E.hom = g ≫ E.hom → f = g :=
    fun E _ _ h => (cancel_mono E.hom).1 h
  exact key _ (e.symm.trans e')

end ColouredXGraph.Iso

end FurtherTheory.GraphHQFT
