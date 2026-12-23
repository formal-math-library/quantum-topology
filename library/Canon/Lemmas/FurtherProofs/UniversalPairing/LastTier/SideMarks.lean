/-
The marks of unions of two manifolds, seen in the groups of the parts.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Footprints
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.UnionMarks

/-!
# The marks of two manifolds with the same boundary

The marks of the unions of two manifolds with boundary `S` are seen in the fundamental groups of the
parts by their footprints.  A footprint that is large enough determines the mark.  Let every such
footprint be that of a mark of every other union with this part, too.  Then the visible footprints
are points of the two manifolds that are the marks of all unions.

## Main definitions

* `UniversalPairing.MarksAgree`: the marks of the unions of two manifolds agree on common parts.
* `UniversalPairing.sideMarks`, `UniversalPairing.seamMarks`: the visible footprints in the groups
  of a part and of a component of `S`.
* `UniversalPairing.basedMarks`, `UniversalPairing.unionMarks`: the points of the two manifolds, as
  marks of all unions.
-/

open Function Set MulAction FiniteGauge BordismB FieldTheoryResults.UniversalPairing FundamentalGroup

noncomputable section

namespace UniversalPairing

section Seam

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S}

/-- The elements of the boundary seen from two sides, at base points that are joined through the
boundary. -/
theorem mulEquivOfPath_peripheral {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    {f f' : C(S, X)} (h : f = f') {p p' : X} {s : S} (γ : Path p (f s)) (δ : Path p' (f' s))
    (c : FundamentalGroup S s) :
    fundamentalGroupMulEquivOfPath (γ.trans (δ.symm.cast (congrArg (· s) h) rfl))
      (peripheral f γ c) = peripheral f' δ c := by
  subst h
  have h1 : fundamentalGroupMulEquivOfPath (δ.trans δ.symm) = .refl _ :=
    (mulEquivOfPath_congr ⟨(Path.Homotopy.reflTransSymm δ).symm⟩).trans (mulEquivOfPath_refl p')
  have h2 : ∀ z, fundamentalGroupMulEquivOfPath δ.symm z =
      (fundamentalGroupMulEquivOfPath δ).symm z := fun z => by
    obtain ⟨z, rfl⟩ := (fundamentalGroupMulEquivOfPath δ).surjective z
    rw [MulEquiv.symm_apply_apply, ← MulEquiv.trans_apply, ← mulEquivOfPath_trans, h1]
    rfl
  rw [mulEquivOfPath_trans]
  exact (congrArg (fundamentalGroupMulEquivOfPath δ.symm)
    ((fundamentalGroupMulEquivOfPath γ).apply_symm_apply _)).trans (h2 _)

/-- A mark of a union has the same footprint on `S` from both sides. -/
theorem comap_footprint_union {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
    {p : (A x).carrier} {q : (A y).carrier} {s : S.carrier}
    (γ : Path p (boundaryInclusion (A x) s)) (δ : Path q (boundaryInclusion (A y) s))
    (w : Mark (FundamentalGroup X.carrier (unionLeft h p))) :
    ((w.map (fundamentalGroupMulEquivOfPath ((γ.map (unionLeft h).continuous).trans
      ((δ.map (unionRight h).continuous).symm.cast (unionLeft_boundary h s) rfl)))).footprint
        (FundamentalGroup.map (unionRight h) q)).comap (peripheral (boundaryInclusion (A y)) δ) =
      (w.footprint (FundamentalGroup.map (unionLeft h) p)).comap
        (peripheral (boundaryInclusion (A x)) γ) := by
  have key := fun c => mulEquivOfPath_peripheral (f := (unionLeft h).comp (boundaryInclusion (A x)))
    (f' := (unionRight h).comp (boundaryInclusion (A y)))
    (ContinuousMap.ext (unionLeft_boundary h)) (s := s) (γ.map (unionLeft h).continuous)
    (δ.map (unionRight h).continuous) c
  rw [← Mark.footprint_comp, ← Mark.footprint_comp, ← Mark.footprint_map
    (fundamentalGroupMulEquivOfPath ((γ.map (unionLeft h).continuous).trans
      ((δ.map (unionRight h).continuous).symm.cast (unionLeft_boundary h s) rfl)))]
  congr 1
  ext c
  refine (map_peripheral _ _ _ c).trans ((key c).symm.trans (congrArg _ ?_))
  exact (map_peripheral _ _ _ c).symm

variable (A) in
/-- **The marks of the unions of two manifolds agree on common parts**: a visible footprint
determines the mark, and a visible footprint in the group of one part of a union is that of a mark
of every other union with this part. -/
structure MarksAgree : Prop where
  /-- The group of a part injects in that of a union. -/
  injective_map {x : Bool} {X : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
    (hi : IsPart A x i) (p : (A x).carrier) : Injective (FundamentalGroup.map i p)
  eq_of_footprint_eq {x : Bool} {X : ClosedOrientedManifold (m + 1)}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i) {p : X.carrier} {P : Type} [Group P]
    {f : P →* FundamentalGroup X.carrier p} (hf : Injective f)
    {w w' : Mark (FundamentalGroup X.carrier p)} : (w.footprint f).IsVisible →
      w'.footprint f = w.footprint f → w' = w
  exists_footprint_eq {x : Bool} {X X' : ClosedOrientedManifold (m + 1)}
    {i : C((A x).carrier, X.carrier)} {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i)
    (hi' : IsPart A x i') (p : (A x).carrier) (w : Mark (FundamentalGroup X.carrier (i p))) :
    (w.footprint (FundamentalGroup.map i p)).IsVisible →
      ∃ w' : Mark (FundamentalGroup X'.carrier (i' p)),
        w'.footprint (FundamentalGroup.map i' p) = w.footprint (FundamentalGroup.map i p)

variable (a : ∀ x, (A x).carrier)

/-- The visible footprints of the marks of unions in the group of a part. -/
def sideMarks (x : Bool) : Set (Footprint (FundamentalGroup (A x).carrier (a x))) :=
  {t | t.IsVisible ∧ ∃ (X : ClosedOrientedManifold (m + 1)) (i : C((A x).carrier, X.carrier)),
    IsPart A x i ∧ ∃ w : Mark (FundamentalGroup X.carrier (i (a x))),
      w.footprint (FundamentalGroup.map i (a x)) = t}

instance (x : Bool) : MulAction (FundamentalGroup (A x).carrier (a x)) (sideMarks a x) where
  smul c t := ⟨c • t.1, t.2.1.smul c, by
    obtain ⟨X, i, hi, w, hw⟩ := t.2.2
    exact ⟨X, i, hi, _, (w.footprint_map_conj _ c).trans (congrArg (c • ·) hw)⟩⟩
  one_smul t := Subtype.ext (one_smul _ t.1)
  mul_smul c d t := Subtype.ext (mul_smul c d t.1)

variable {a} (g : ∀ x (k : ConnectedComponents S.carrier),
  Path (a x) (boundaryInclusion (A x) (Quotient.out k)))

/-- The visible footprints on a component of the common boundary. -/
def seamMarks (k : ConnectedComponents S.carrier) :
    Set (Footprint (FundamentalGroup S.carrier (Quotient.out k))) :=
  {u | u.IsVisible ∧ ∃ x, ∃ t ∈ sideMarks a x,
    t.comap (peripheral (boundaryInclusion (A x)) (g x k)) = u}

variable (hA : MarksAgree A) (hinj : ∀ x s, Injective (FundamentalGroup.map
  (boundaryInclusion (A x)) s))
include hA hinj

/-- **A footprint on the common boundary** comes from exactly one in each part. -/
theorem existsUnique_sideMarks {k : ConnectedComponents S.carrier} (u : seamMarks g k) (x : Bool) :
    ∃! t, t ∈ sideMarks a x ∧ t.comap (peripheral (boundaryInclusion (A x)) (g x k)) = u.1 := by
  obtain ⟨u, hu, y, t, ⟨-, X₀, i₀, hi₀, w₀, rfl⟩, rfl⟩ := u
  have hinj' : ∀ x, Injective (peripheral (boundaryInclusion (A x)) (g x k)) := fun x =>
    (peripheral_injective_iff _ _).2 (hinj x _)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨X, a', b', i, j, h⟩ := SigmaManifold.exists_isUnion (A y) (A x)
    obtain ⟨w, hw⟩ := hA.exists_footprint_eq hi₀ (isPart_left h) _ w₀ (hu.of_comap (hinj' y))
    have h1 := comap_footprint_union h (g y k) (g x k) w
    rw [hw] at h1
    exact ⟨_, ⟨.of_comap (hinj' x) (h1 ▸ hu), X, _, isPart_right h, _, rfl⟩, h1⟩
  · rintro _ _ ⟨⟨-, X₁, i₁, hi₁, w₁, rfl⟩, h1⟩ ⟨⟨h2', X₂, i₂, hi₂, w₂, rfl⟩, h2⟩
    obtain ⟨w, hw⟩ := hA.exists_footprint_eq hi₂ hi₁ _ w₂ h2'
    have h3 : w = w₁ := hA.eq_of_footprint_eq hi₁ (f := (FundamentalGroup.map i₁ (a x)).comp
      (peripheral (boundaryInclusion (A x)) (g x k))) ((hA.injective_map hi₁ _).comp (hinj' x)) (by
        rw [Mark.footprint_comp, h1]; exact hu) (by
        rw [Mark.footprint_comp, Mark.footprint_comp, hw, h2, ← h1])
    rw [← hw, h3]

omit hinj in
/-- A visible footprint in the group of a part is that of a mark of every union. -/
theorem exists_mark {x : Bool} {X : ClosedOrientedManifold (m + 1)}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i) (t : sideMarks a x) :
    ∃ w : Mark (FundamentalGroup X.carrier (i (a x))),
      w.footprint (FundamentalGroup.map i (a x)) = t.1 := by
  obtain ⟨ht, X₀, i₀, hi₀, w₀, hw₀⟩ := t.2
  obtain ⟨w, hw⟩ := hA.exists_footprint_eq hi₀ hi _ w₀ (hw₀ ▸ ht)
  exact ⟨w, hw.trans hw₀⟩

end Seam

section Union

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} (g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))) (hA : MarksAgree A)
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))

/-- **The marks of a part** of the unions, as points at a base point. -/
def basedMarks (hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x))
      (sideMarks a x))) {R : Type} {s t : R → ConnectedComponents S.carrier}
    (outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)) (x : Bool) :
    BasedMarks (A x) (Fin 3) (fun k => seamMarks g k) s t where
  base := a x
  arc := g x
  Pt := sideMarks a x
  finite := hfin x
  col t := t.1.colour
  col_smul _ _ := rfl
  mark _ u := ⟨(existsUnique_sideMarks g hA hinj u x).exists.choose,
    (existsUnique_sideMarks g hA hinj u x).exists.choose_spec.1⟩
  outer := outer x


variable {g hA hinj} {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x))
  (sideMarks a x))} {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)}

/-- The mark of a union with a visible footprint in the group of a part. -/
def sideMark (hA : MarksAgree A) {x : Bool} {X : ClosedOrientedManifold (m + 1)}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i) (t : sideMarks a x) :
    Mark (FundamentalGroup X.carrier (i (a x))) :=
  (exists_mark hA hi t).choose

theorem footprint_sideMark (hA : MarksAgree A) {x : Bool} {X : ClosedOrientedManifold (m + 1)}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i) (t : sideMarks a x) :
    (sideMark hA hi t).footprint (FundamentalGroup.map i (a x)) = t.1 :=
  (exists_mark hA hi t).choose_spec

theorem eq_sideMark (hA : MarksAgree A) {x : Bool} {X : ClosedOrientedManifold (m + 1)}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i) {t : sideMarks a x}
    {w : Mark (FundamentalGroup X.carrier (i (a x)))}
    (h : w.footprint (FundamentalGroup.map i (a x)) = t.1) : w = sideMark hA hi t :=
  hA.eq_of_footprint_eq hi (hA.injective_map hi _) (by rw [footprint_sideMark]; exact t.2.1)
    (h.trans (footprint_sideMark hA hi t).symm)

/-- **The marks of two manifolds**: the visible footprints of the marks of their unions.  It is
assumed that equivariant maps on the two parts of a union can be glued. -/
def unionMarks (hglue : ∀ {G E : Type} [Group G] [MulAction G E] {c : E → Fin 3},
      (∀ (g : G) e, c (g • e) = c e) → ∀ {x y a' b' X i j}
      (h : (A x).IsUnionAlong (A y) a' b' X i j) (ρ : PathTransport X.carrier G)
      (f : (basedMarks g hA hinj hfin (s := s) (t := t) outer x).MapOver c
        ((ρ.comap (unionLeft h)).holonomyHom (a x)))
      (f' : (basedMarks g hA hinj hfin (s := s) (t := t) outer y).MapOver c
        ((ρ.comap (unionRight h)).holonomyHom (a y))),
      (∀ k z, ((ρ.comap (unionLeft h)).toFun (g x k))⁻¹ • f.1 ((basedMarks g hA hinj hfin outer x
        (s := s) (t := t)).mark k z) = ((ρ.comap (unionRight h)).toFun (g y k))⁻¹ •
          f'.1 ((basedMarks g hA hinj hfin outer y (s := s) (t := t)).mark k z)) →
      ∃! f₀ : marks.SpaceMap c ρ, (∀ w, f₀.toFun _ (sideMark hA (isPart_left h) w) = f.1 w) ∧
        ∀ w, f₀.toFun _ (sideMark hA (isPart_right h) w) = f'.1 w) :
    UnionMarks marks (basedMarks g hA hinj hfin (s := s) (t := t) outer) where
  mark hi w := sideMark hA hi w
  mark_smul {x _ _} hi c w := (eq_sideMark hA hi ((Mark.footprint_map_conj _ c _).trans
    (congrArg (fun u => (show FundamentalGroup (A x).carrier (a x) from c) • u)
      (footprint_sideMark hA hi w)))).symm
  col_mark hi w := by
    have h := congrArg Footprint.colour (footprint_sideMark hA hi w)
    exact (Mark.colour_toFootprint _).symm.trans h
  map_mark {x X Y i} hi e he w := by
    refine eq_sideMark hA he ?_
    have h : FundamentalGroup.map ((e : C(X.carrier, Y.carrier)).comp i) (a x) =
        (homeomorphEquiv e _).toMonoidHom.comp (FundamentalGroup.map i (a x)) := by
      ext c
      induction c using Quotient.inductionOn with
      | _ γ => rfl
    exact (congrArg ((sideMark hA hi w).map (homeomorphEquiv e _)).footprint h).trans
      ((Mark.footprint_map _ _ _).trans (footprint_sideMark hA hi w))
  map_path {x y _ _ _ _ _} h k z := by
    have hx := (existsUnique_sideMarks g hA hinj z x).exists.choose_spec
    have hy := (existsUnique_sideMarks g hA hinj z y).exists.choose_spec
    have h2 := (congrArg (Footprint.comap (peripheral (boundaryInclusion (A y)) (g y k)))
      (footprint_sideMark hA (isPart_right h) ⟨_, hy.1⟩)).trans hy.2
    refine hA.eq_of_footprint_eq (isPart_right h) (f := (FundamentalGroup.map (unionRight h)
      (a y)).comp (peripheral (boundaryInclusion (A y)) (g y k)))
      ((hA.injective_map (isPart_right h) _).comp
        ((peripheral_injective_iff _ _).2 (hinj y _))) ?_ ?_
    · rw [Mark.footprint_comp]
      exact h2.symm ▸ z.2.1
    · refine (comap_footprint_union h (g x k) (g y k) _).trans (Eq.trans ?_ h2.symm)
      exact (congrArg (Footprint.comap (peripheral (boundaryInclusion (A x)) (g x k)))
        (footprint_sideMark hA (isPart_left h) ⟨_, hx.1⟩)).trans hx.2
  existsUnique hc _ _ _ _ _ _ _ h ρ f f' hf := hglue hc h ρ f f' hf

end Union

end UniversalPairing
