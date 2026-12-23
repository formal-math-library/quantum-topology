/-
Colourings of marked surfaces from one colour for every marked point.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.IsoOnto
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Images

/-!
# Colourings given by systems of tracks

The loops at a base point act simply transitively on the tracks of a marked point.  So a colouring
of a marked surface is given by the colours of one track of every marked point.

## Main definitions

* `MarkedSurface.Track.quot`: the loop by which two tracks of a marked point differ.

## Main results

* `MarkedSurface.Track.existsUnique_comp`: loops act simply transitively on tracks.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MarkedSurface

variable {M : MarkedSurface X x} {p q : M.Point} {a : M.marks}

namespace Track

theorem comp_trans (β δ : M.Loop p) (γ : M.Track p a) :
    γ.comp (β.trans δ) = (γ.comp δ).comp β := by
  obtain ⟨r, hr⟩ := exists_isSmall a
  have hε : r / 2 ∈ Ioo 0 r := ⟨half_pos hr.1, half_lt_self hr.1⟩
  obtain ⟨γ, rfl⟩ := (ofPath_bijective hr hε).2 γ
  rw [← ofPath_trans, ← ofPath_trans, ← ofPath_trans, Path.Homotopic.Quotient.trans_assoc]

theorem comp_refl (γ : M.Track p a) : γ.comp (.refl p.1) = γ := by
  obtain ⟨r, hr⟩ := exists_isSmall a
  have hε : r / 2 ∈ Ioo 0 r := ⟨half_pos hr.1, half_lt_self hr.1⟩
  obtain ⟨γ, rfl⟩ := (ofPath_bijective hr hε).2 γ
  rw [← ofPath_trans, Path.Homotopic.Quotient.refl_trans]

/-- The loops at a base point act simply transitively on the tracks of a marked point. -/
theorem existsUnique_comp (γ γ' : M.Track p a) : ∃! β : M.Loop p, γ.comp β = γ' := by
  obtain ⟨r, hr⟩ := exists_isSmall a
  have hε : r / 2 ∈ Ioo 0 r := ⟨half_pos hr.1, half_lt_self hr.1⟩
  obtain ⟨γ, rfl⟩ := (ofPath_bijective hr hε).2 γ
  obtain ⟨γ', rfl⟩ := (ofPath_bijective hr hε).2 γ'
  refine ⟨γ'.trans γ.symm, ?_, fun β h => ?_⟩
  · change _ = _
    rw [← ofPath_trans, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  · change _ = _ at h
    rw [← ofPath_trans] at h
    rw [← (ofPath_bijective hr hε).1 h, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- All tracks of a marked point begin in the same base point. -/
theorem point_eq (γ : M.Track p a) (γ' : M.Track q a) : p = q := by
  have h : ∀ {p : M.Point}, M.Track p a → (p.1 : M.M) ∈ connectedComponent (a : M.M) := fun γ => by
    induction γ using Quot.ind with | mk γ =>
    exact (isPreconnected_range γ.1.continuous).subset_connectedComponent
      ⟨1, γ.1.target⟩ ⟨0, γ.1.source⟩
  exact Subtype.ext (Subtype.ext ((M.existsUnique_basepoint a).unique ⟨p.2, h γ⟩ ⟨q.2, h γ'⟩))

/-- The loop by which the track `γ` differs from the track `t`. -/
def quot (t : M.Track q a) (γ : M.Track p a) : M.Loop p := by
  have e := point_eq t γ
  subst e
  exact (existsUnique_comp t γ).choose

theorem comp_quot (t γ : M.Track p a) : t.comp (t.quot γ) = γ :=
  (existsUnique_comp t γ).choose_spec.1

theorem eq_quot {t γ : M.Track p a} {β : M.Loop p} (h : t.comp β = γ) : β = t.quot γ :=
  (existsUnique_comp t γ).unique h (comp_quot t γ)

theorem quot_self (t : M.Track p a) : t.quot t = .refl p.1 :=
  (eq_quot (comp_refl t)).symm

theorem quot_comp (t : M.Track q a) (β : M.Loop p) (γ : M.Track p a) :
    t.quot (γ.comp β) = β.trans (t.quot γ) := by
  obtain rfl := point_eq t γ
  exact (eq_quot (by rw [comp_trans, comp_quot])).symm

end Track

section Elem

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

theorem elem_trans (β δ : M.Loop p) : elem φ (β.trans δ) = elem φ β * elem φ δ := by
  obtain ⟨g, hg⟩ : ∃ g, BasedMap.HomotopyClass.mk g = M.mapClass := Quotient.exists_rep _
  unfold elem
  rw [← hg]
  change φ _ = φ _ * φ _
  rw [← map_mul]
  refine congrArg φ (congrArg MulOpposite.op ?_)
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
  simp [Path.trans_apply]

theorem elem_refl : elem φ (Path.Homotopic.Quotient.refl p.1 : M.Loop p) = 1 := by
  have h := elem_trans φ (.refl p.1 : M.Loop p) (.refl p.1)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact mul_eq_left.1 h.symm

theorem elem_symm (β : M.Loop p) : elem φ (β.symm : M.Loop p) = (elem φ β)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← elem_trans, Path.Homotopic.Quotient.symm_trans, elem_refl]

/-- The degrees of two tracks are conjugate by the element of the loop by which they differ. -/
theorem elem_meridian (t : M.Track q a) (γ : M.Track p a) : elem φ γ.meridian =
    elem φ (t.quot γ) * elem φ t.meridian * (elem φ (t.quot γ))⁻¹ := by
  obtain rfl := Track.point_eq t γ
  conv_lhs => rw [← Track.comp_quot t γ]
  rw [Track.meridian_comp, elem_trans, elem_trans, elem_symm]

theorem IsoOnto.elem_quot_track {N : MarkedSurface X x} {U : Set N.M} (f : M.IsoOnto N U)
    (t : M.Track q a)
    (γ : M.Track p a) : elem φ ((f.track t).quot (f.track γ)) = elem φ (t.quot γ) := by
  obtain rfl := Track.point_eq t γ
  rw [← f.elem_loop φ]
  exact congrArg (elem φ) (Track.eq_quot (by rw [f.track_comp, Track.comp_quot])).symm

end Elem

end MarkedSurface

open MarkedSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface

/-- The colouring with given colours along one track of every marked point. -/
def ofTracks (M : MarkedSurface X x) {p : M.marks → M.Point} (t : ∀ a, M.Track (p a) a)
    (U : M.marks → C) (hU : ∀ a, S.grading.component (elem φ (t a).meridian) (U a)) :
    ColouredSurface S φ where
  toMarkedSurface := M
  colour {_ a} γ := (S.action.F (elem φ ((t a).quot γ))).obj (U a)
  colour_mem {_ a} γ μ h := by
    rw [← Track.isMeridian_iff.1 h, elem_meridian φ (t a) γ.track]
    exact S.map_component _ _ _ (hU a)
  iso {_ a} β γ γ' hγ b hb :=
    S.action.splitIso (by rw [← hb, ← elem_trans, ← Track.quot_comp, hγ]) (U a)
  iso_refl {p a} γ hγ hb := by
    refine S.action.compIso_left_inj (one_mul _)
      (Iso.refl ((S.action.F (elem φ ((t a).quot γ))).obj (U a))) ?_
    rw [S.action.unitIso_compIso, S.action.compIso_splitIso]
  iso_trans {_ _} _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    (S.action.splitIso_mul _ _ _ _).trans (S.action.compIso_rfl _ _)

variable (M : ColouredSurface S φ) {p q : M.Point} {a : M.marks}

/-- The colour of a track `γ` is given by that of the track `t`, moved by the element by which they
differ. -/
def frame (t : M.Track q a) (γ : M.Track p a) (b : G) (hb : elem φ (t.quot γ) = b) :
    M.colour γ ≅ (S.action.F b).obj (M.colour t) := by
  have e := Track.point_eq t γ
  subst e
  exact M.iso (t.quot γ) t γ (t.comp_quot γ) b hb

theorem frame_self (t : M.Track p a) (hb) : M.frame t t 1 hb = (S.action.unitIso.app _).symm := by
  refine Eq.trans ?_ (M.iso_refl t t.comp_refl (elem_refl φ))
  change M.iso (t.quot t) t t _ _ _ = _
  congr 1
  exact t.quot_self

theorem compIso_frame (t : M.Track q a) (β : M.Loop p) (γ γ' : M.Track p a) (hγ : γ.comp β = γ')
    (b c d : G) (hb : elem φ β = b) (hc : elem φ (t.quot γ) = c) (hd : elem φ (t.quot γ') = d)
    (h : b * c = d) :
    S.action.compIso h (M.iso β γ γ' hγ b hb) (M.frame t γ c hc) = M.frame t γ' d hd := by
  obtain rfl := Track.point_eq t γ
  subst h
  have e : β.trans (t.quot γ) = t.quot γ' := by rw [← Track.quot_comp, hγ]
  have key := M.iso_trans β (t.quot γ) t γ γ' b c hγ (t.comp_quot γ)
    (by rw [e, Track.comp_quot]) hb hc (by rw [e, hd])
  refine (S.action.compIso_rfl _ _).trans (key.symm.trans ?_)
  change _ = M.iso (t.quot γ') t γ' _ _ _
  congr 1

variable {M} {N : ColouredSurface S φ}

/-- An isomorphism of marked surfaces and isomorphisms of the colours of one track of every marked
point give an isomorphism of coloured surfaces. -/
def IsoOnto.ofTracks {U : Set N.M} (f : M.toMarkedSurface.IsoOnto N.toMarkedSurface U)
    {p : M.marks → M.Point} (t : ∀ a, M.Track (p a) a)
    (κ : ∀ a, M.colour (t a) ≅ N.colour (f.track (t a))) : M.IsoOnto N U where
  toMarkedIso := f
  colourIso {_ a} γ γ' h := M.frame (t a) γ _ rfl ≪≫ (S.action.F _).mapIso (κ a) ≪≫
    (N.frame (f.track (t a)) γ' _ (by rw [← h, f.elem_quot_track])).symm
  colourIso_comp {_ a} β β' hβ γ ρ γ' ρ' h h' hρ hρ' b hb hb' := by
    ext
    have hd : b * elem φ ((t a).quot γ) = elem φ ((t a).quot ρ) := by
      rw [← hb, ← elem_trans, ← Track.quot_comp, hρ]
    refine S.action.comp_hom_eq hd (g := M.frame (t a) γ _ rfl)
      (g' := N.frame (f.track (t a)) γ' _ (by rw [← h, f.elem_quot_track])) (m := (κ a).hom)
      (by simp) ?_
    rw [M.compIso_frame _ _ _ _ hρ _ _ _ hb rfl rfl hd, N.compIso_frame _ _ _ _ hρ' _ _ _ hb'
      (by rw [← h, f.elem_quot_track]) (by rw [← h', f.elem_quot_track]) hd]
    simp

/-- An isomorphism of coloured surfaces is given by the isomorphisms of the colours of one track of
every marked point. -/
theorem IsoOnto.colourIso_eq {U : Set N.M} (F : M.IsoOnto N U) (t : M.Track q a) (γ : M.Track p a)
    (γ' : N.Track (F.point p) (F.mark a)) (h : F.track γ = γ') : F.colourIso γ γ' h =
      M.frame t γ _ rfl ≪≫ (S.action.F _).mapIso (F.colourIso t _ rfl) ≪≫
        (N.frame (F.track t) γ' _ (by rw [← h, F.elem_quot_track])).symm := by
  obtain rfl := Track.point_eq t γ
  have e : F.loop (t.quot γ) = (F.track t).quot γ' :=
    Track.eq_quot (by rw [F.track_comp, Track.comp_quot, h])
  have key := F.colourIso_comp (t.quot γ) _ e t γ (F.track t) γ' rfl h (t.comp_quot γ)
    ((F.track t).comp_quot γ') _ rfl (by rw [← e, F.elem_loop])
  have h' : F.colourIso γ γ' h ≪≫ N.frame (F.track t) γ' _ (by rw [← h, F.elem_quot_track]) =
      M.frame t γ _ rfl ≪≫ (S.action.F _).mapIso (F.colourIso t _ rfl) := key
  rw [← Iso.trans_assoc, ← h', Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

theorem IsoOnto.ext_of_tracks {U : Set N.M} {F F' : M.IsoOnto N U}
    (h : F.toMarkedIso = F'.toMarkedIso) {p : M.marks → M.Point} (t : ∀ a, M.Track (p a) a)
    (H : ∀ a, HEq (F.colourIso (t a) _ rfl) (F'.colourIso (t a) _ rfl)) : F = F' := by
  obtain ⟨f, c, hc⟩ := F
  obtain ⟨f', c', hc'⟩ := F'
  obtain rfl : f = f' := h
  have e : @c = @c' := by
    funext p a γ γ' hγ
    refine (IsoOnto.colourIso_eq ⟨f, c, hc⟩ (t a) γ γ' hγ).trans
      ((IsoOnto.colourIso_eq ⟨f, c', hc'⟩ (t a) γ γ' hγ).trans ?_).symm
    rw [eq_of_heq (H a)]
  subst e
  rfl

end ColouredSurface

end FurtherTheory.GraphHQFT
