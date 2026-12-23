/-
The marks of the unions of two manifolds agree on common parts.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.ClosedUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.MarkPartners
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.OuterArcs
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.SideMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.CommonPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.BoundaryClasses

/-!
# The marks of unions agree on common parts

Two three-manifolds have the same incompressible boundary, and look the same from it: the path
classes in the pieces that meet it correspond, and so do the classes at its tori.  Then a mark of a
union that is visible in the group of one part has the same footprint there as a mark of any other
union with this part.

## Main definitions

* `UniversalPairing.HasPartners`: the visible marks of a space are marks of another one.

## Main results

* `UniversalPairing.IsPart.exists_right`: every part of a union is the second part of a union.
* `UniversalPairing.marksAgree`: the statement above.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing FundamentalGroup Topology
open Canon (Piece)
open NormalSurfaces.TorusUniqueness (TopBandFamily)

noncomputable section

namespace UniversalPairing

section Partners

variable {Y X X' X'' : Type} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X'']

/-- The marks of a space that are visible in a part have the footprints of marks of another space
with this part. -/
def HasPartners (i : C(Y, X)) (i' : C(Y, X')) : Prop :=
  ∀ (p : Y) (w : Mark (FundamentalGroup X (i p))),
    (w.footprint (FundamentalGroup.map i p)).IsVisible →
      ∃ w' : Mark (FundamentalGroup X' (i' p)),
        w'.footprint (FundamentalGroup.map i' p) = w.footprint (FundamentalGroup.map i p)

theorem HasPartners.trans {i : C(Y, X)} {i' : C(Y, X')} {i'' : C(Y, X'')} (h : HasPartners i i')
    (h' : HasPartners i' i'') : HasPartners i i'' := fun p w hw => by
  obtain ⟨w', e⟩ := h p w hw
  obtain ⟨w'', e'⟩ := h' p w' (e ▸ hw)
  exact ⟨w'', e'.trans e⟩

/-- Homeomorphisms carry marks to marks. -/
theorem hasPartners_comp (i : C(Y, X)) (e : X ≃ₜ X') : HasPartners i ((e : C(X, X')).comp i) :=
  fun p w _ => ⟨w.map (homeomorphEquiv e _), by
    have h : FundamentalGroup.map ((e : C(X, X')).comp i) p =
        (homeomorphEquiv e _).toMonoidHom.comp (FundamentalGroup.map i p) := by
      ext c
      induction c using Quotient.inductionOn with
      | _ γ => rfl
    rw [h]
    exact Mark.footprint_map _ _ _⟩

theorem hasPartners_symm (i : C(Y, X)) (e : X ≃ₜ X') : HasPartners ((e : C(X, X')).comp i) i := by
  have h := hasPartners_comp ((e : C(X, X')).comp i) e.symm
  have h' : (e.symm : C(X', X)).comp ((e : C(X, X')).comp i) = i :=
    ContinuousMap.ext fun y => e.symm_apply_apply (i y)
  rwa [h'] at h

/-- **Marks that are visible in a common part** are marks of both spaces. -/
theorem hasPartners_of_models {S : Type} [TopologicalSpace S] {σ : C(S, Y)} (hσ : IsEmbedding σ)
    (hinj : ∀ s, Injective (FundamentalGroup.map σ s)) {i : C(Y, X)} {i' : C(Y, X')}
    (hH : ∀ p, ∃ (H : Type) (_ : Group H) (k : FundamentalGroup Y p →* H)
      (f : H →* FundamentalGroup X (i p)) (f' : H →* FundamentalGroup X' (i' p)),
      f.comp k = FundamentalGroup.map i p ∧ f'.comp k = FundamentalGroup.map i' p ∧
        (∃ (V : Type) (_ : MulAction (FundamentalGroup X (i p)) V) (T : SimpleGraph V) (v : V),
          IsVertexMap T v f) ∧
        ∃ (V : Type) (_ : MulAction (FundamentalGroup X' (i' p)) V) (T : SimpleGraph V) (v : V),
          IsVertexMap T v f')
    (hi : ∀ p, ∃ (U : Type) (_ : MulAction (FundamentalGroup X (i p)) U) (R : SimpleGraph U) (u : U)
      (ε : Piece p (range σ) → U), IsSurfaceTree (FundamentalGroup X (i p)) R ∧
        IsVertexModel R u (peripheral i (.refl (i p))) ε)
    (hi' : ∀ p, ∃ (U : Type) (_ : MulAction (FundamentalGroup X' (i' p)) U) (R : SimpleGraph U)
      (u : U) (ε : Piece p (range σ) → U), IsSurfaceTree (FundamentalGroup X' (i' p)) R ∧
        IsVertexModel R u (peripheral i' (.refl (i' p))) ε)
    (hS : ∀ s, IsTorusGroup (⊤ : Subgroup (FundamentalGroup S s)) → ∀ l : FundamentalGroup S s,
      IsFibreClass (.mk (FundamentalGroup.map (i.comp σ) s l)) ↔
        IsFibreClass (.mk (FundamentalGroup.map (i'.comp σ) s l))) :
    HasPartners i i' := fun p w hw => by
  obtain ⟨H, _, k, f, f', e, e', ⟨V, _, T, v, hf⟩, V', _, T', v', hf'⟩ := hH p
  obtain ⟨U, _, R, u, ε, hR, h⟩ := hi p
  obtain ⟨U', _, R', u', ε', hR', h'⟩ := hi' p
  have hrefl : ∀ {Z : Type} [TopologicalSpace Z] (g : C(Y, Z)),
      peripheral g (.refl (g p)) = FundamentalGroup.map g p := fun {Z} _ g => by
    rw [peripheral, mulEquivOfPath_refl]
    rfl
  rw [hrefl] at h h'
  have hstab : ∀ a : Piece p (range σ), ∃ (s : S) (γ : Path p (σ s)),
      stabilizer (FundamentalGroup Y p) a = (peripheral σ γ).range := fun a => by
    obtain ⟨_, ⟨s, rfl⟩, γ, rfl⟩ := a.exists_of
    induction γ using Path.Homotopic.Quotient.ind with
    | mk γ => exact ⟨s, γ, stabilizer_of_range hσ s γ⟩
  have key : ∀ {Z : Type} [TopologicalSpace Z] (g : C(Y, Z)) {s : S} (γ : Path p (σ s))
      (l : FundamentalGroup S s), IsFibreClass ((PowerClass.mk (peripheral σ γ l)).map
        (FundamentalGroup.map g p)) ↔ IsFibreClass (.mk (FundamentalGroup.map (g.comp σ) s l)) :=
    fun {Z} _ g {s} γ l => by
      rw [PowerClass.map_mk, map_peripheral]
      exact isFibreClass_map_equiv_iff (c := .mk _) (fundamentalGroupMulEquivOfPath _).symm
  rw [← e] at h hw ⊢
  rw [← e'] at h' ⊢
  refine Mark.exists_footprint_eq hR hR' hf hf' h h' (fun a ha c hc => ?_) hw
  obtain ⟨s, γ, hγ⟩ := hstab a
  rw [hγ] at ha hc
  obtain ⟨c, rfl⟩ := PowerClass.meets_range.1 hc
  obtain ⟨l, rfl⟩ := PowerClass.mk_surjective c
  rw [e, e', PowerClass.map_mk, key, key]
  refine hS s ?_ l
  rwa [← isTorusGroup_map_iff ((peripheral_injective_iff σ γ).2 (hinj s)),
    ← MonoidHom.range_eq_map]

end Partners

section Flip

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S}

/-- Every part of a union is the second part of a union, up to a homeomorphism. -/
theorem IsPart.exists_right {x : Bool} {X : ClosedOrientedManifold (m + 1)}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i) :
    ∃ (y : Bool) (X' : ClosedOrientedManifold (m + 1)) (a : _) (b : _) (i' : _) (j' : _)
      (h : (A y).IsUnionAlong (A x) a b X' i' j') (e : X.carrier ≃ₜ X'.carrier),
      (e : C(X.carrier, X'.carrier)).comp i = unionRight h := by
  obtain ⟨y, j, ⟨a, b, h⟩ | ⟨a, b, h⟩⟩ := hi
  · obtain ⟨X', a', b', i', j', h'⟩ := SigmaManifold.exists_isUnion (A y) (A x)
    obtain ⟨-, -, hi, hj, hii, hjj, hcov, hmeet, -⟩ := id h
    obtain ⟨-, -, hi', hj', hii', hjj', hcov', hmeet', -⟩ := id h'
    obtain ⟨e, he, -⟩ := exists_homeomorph_of_covers hi.continuous hj.continuous hj'.continuous
      hi'.continuous hii hjj hjj' hii' hcov ((union_comm _ _).trans hcov') fun v w => by
        rw [hmeet, eq_comm (a := j' v), hmeet']
        exact exists_congr fun _ => and_comm
    exact ⟨y, X', a', b', i', j', h', e, ContinuousMap.ext he⟩
  · exact ⟨y, X, a, b, j, i, h, .refl _, rfl⟩

/-- It is enough to compare unions with a common second part. -/
theorem IsPart.hasPartners
    (H : ∀ {x y y' a b a' b' X X' i i' j j'} (h : (A y).IsUnionAlong (A x) a b X i j)
      (h' : (A y').IsUnionAlong (A x) a' b' X' i' j'), HasPartners (unionRight h) (unionRight h'))
    {x : Bool} {X X' : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
    {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i) (hi' : IsPart A x i') :
    HasPartners i i' := by
  obtain ⟨y, Y, a, b, k, l, h, e, he⟩ := hi.exists_right
  obtain ⟨y', Y', a', b', k', l', h', e', he'⟩ := hi'.exists_right
  have h1 := hasPartners_comp i e
  have h2 := hasPartners_symm i' e'
  rw [he] at h1
  rw [he'] at h2
  exact (h1.trans (H h h')).trans h2

end Flip

section Surface

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}

/-- **The marks of the unions of two manifolds agree on common parts.** -/
theorem marksAgree [Nonempty S.carrier] [∀ x, ConnectedSpace (A x).carrier]
    (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
    (htoral : ∀ {x : Bool} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)},
      IsPart A x i → IsToral X)
    (htree : ∀ {x y a b X i j}, (A x).IsUnionAlong (A y) a b X i j → ∀ x₀,
      IsSurfaceTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀))
    {F : ∀ x, TopBandFamily (A x).carrier}
    (φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true)))
    (hcount : ∀ s, IsTorusGroup (⊤ : Subgroup (FundamentalGroup S.carrier s)) →
      boundaryClasses (A false) s = boundaryClasses (A true) s) :
    MarksAgree A where
  injective_map {x X i} hi p := by
    obtain ⟨y, j, ⟨a, b, h⟩ | ⟨a, b, h⟩⟩ := hi
    · exact (injective_map_union h (hinj _) (hinj _)).1 p
    · exact (injective_map_union h (hinj _) (hinj _)).2 p
  eq_of_footprint_eq hi _ _ _ _ hf _ _ := (htoral hi).eq_of_footprint_eq _ hf
  exists_footprint_eq hi hi' := IsPart.hasPartners (fun {x y y' a b a' b' X X' i i' j j'} h h' => by
    have := connectedSpace_union ⟨a, b, i, j, h⟩
    have := connectedSpace_union ⟨a', b', i', j', h'⟩
    refine hasPartners_of_models (σ := boundaryInclusion (A x)) (A x).isBoundary_boundaryMap.2.1
      (hinj x) (fun p => ?_) (fun p => ?_) (fun p => ?_) fun s hs l => ?_
    · obtain ⟨H, _, k, f, f', e, e', hf, hf', -⟩ := exists_commonPart h h'
        (injective_map_union h (hinj y) (hinj x)).1 (injective_map_union h' (hinj y') (hinj x)).1
        (φ.between y y') p
      exact ⟨H, _, k, f, f', e, e', hf, hf'⟩
    · exact ⟨_, _, _, _, _, htree h _, isVertexModel_right h (hinj y) (hinj x) (.refl _)⟩
    · exact ⟨_, _, _, _, _, htree h' _, isVertexModel_right h' (hinj y') (hinj x) (.refl _)⟩
    · have hc : ∀ y, boundaryClasses (A y) s = boundaryClasses (A x) s := fun y => by
        cases x <;> cases y <;> simp [hcount s hs]
      rw [isFibreClass_seam_iff h (hinj y) (hinj x) (htree h) hs,
        isFibreClass_seam_iff h' (hinj y') (hinj x) (htree h') hs, hc y, hc y']) hi hi'

end Surface

end UniversalPairing
