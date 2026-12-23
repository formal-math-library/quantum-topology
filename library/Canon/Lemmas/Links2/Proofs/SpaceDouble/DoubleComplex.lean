/-
The double of a barycentric subdivision along a subcomplex, and its space.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Published2.SpaceDouble
import Canon.Surface.ConjugacyProblem.Proofs.Double.Complex

/-!
# The double of a simplicial complex along a subcomplex

For a finite complex `F` and a subcomplex `A` the proofs write the double of the barycentric
subdivision of `F` with the faces of `F` on two sides as vertices.  It is the official double of the
barycentric subdivision along the faces of `A`, and its space is the official double of the space of
`F` along that of `A`, with the same fold map and the same two copies of the space.

## Main definitions

* `Published2.Links.SpaceDouble.toVertex`: the vertices of the proofs as official ones.
* `Published2.Links.SpaceDouble.homeomorph`: the comparison of the spaces.

## Main results

* `Published2.Links.SpaceDouble.map_doubleComplex`: the complexes are the same.
* `Published2.Links.SpaceDouble.doubleFold_homeomorph`: the fold maps agree.
* `Published2.Links.SpaceDouble.homeomorph_inl`, `homeomorph_inr`: the copies of the space agree.
-/

open AbstractSimplicialComplex Set NormalSurfaces.Conjugacy
open DefectTQFT (barycentricSubdivision)

noncomputable section

namespace Published2.Links.SpaceDouble

/-- The two copies of a point are equal exactly for the points of the subspace. -/
theorem inl_eq_inr_iff {X : Type*} {A : Set X} {x y : X} :
    SpaceDouble.inl A x = SpaceDouble.inr A y ↔ x = y ∧ x ∈ A := by
  refine ⟨fun h => ?_, fun ⟨h, hx⟩ => h ▸ Quot.sound ⟨x, hx, rfl, rfl⟩⟩
  obtain rfl : x = y := congrArg (SpaceDouble.fold A) h
  let f : SpaceDouble A → Prop := Quot.lift (Sum.elim (fun _ => True) (· ∈ A))
    fun _ _ ⟨_, hx, hp, hq⟩ => by rw [hp, hq]; exact (eq_true hx).symm
  exact ⟨rfl, (congrArg f h).mp trivial⟩

variable {V : Type*} (F A : PreAbstractSimplicialComplex V)

/-- A vertex of the double of the proofs, a face of `F` on one of two sides, as an official
vertex. -/
def toVertex (v : DoubleVertex F A) : SpaceDouble A.faces :=
  bif v.1.1 then SpaceDouble.inr _ v.1.2 else SpaceDouble.inl _ v.1.2

/-- Different vertices of the proofs are different official vertices. -/
theorem toVertex_injective : Function.Injective (toVertex F A) := by
  rintro ⟨⟨_ | _, s⟩, hs⟩ ⟨⟨_ | _, t⟩, ht⟩ h
  · exact Subtype.ext (congrArg (Prod.mk false) (congrArg (SpaceDouble.fold _) h))
  · obtain ⟨rfl, hA⟩ := inl_eq_inr_iff.1 h
    exact absurd (ht.2 hA) (by simp)
  · obtain ⟨rfl, hA⟩ := inl_eq_inr_iff.1 h.symm
    exact absurd (hs.2 hA) (by simp)
  · exact Subtype.ext (congrArg (Prod.mk true) (congrArg (SpaceDouble.fold _) h))

variable {F A} in
/-- A vertex on a side is the copy of its face in the copy of the complex for that side. -/
private theorem toVertex_of_onSide {k : Bool} {v : DoubleVertex F A} (h : OnSide F A k v) :
    toVertex F A v = (bif k then SpaceDouble.inr A.faces else SpaceDouble.inl A.faces) v.1.2 := by
  obtain ⟨⟨l, s⟩, hs⟩ := v
  rcases h with h | rfl
  · obtain rfl : l = false := hs.2 h
    cases k
    · rfl
    · exact inl_eq_inr_iff.2 ⟨rfl, h⟩
  · cases l <;> rfl

variable [Fintype V]

open Classical in
/-- **The double of the proofs is the official double** of the barycentric subdivision of `F` along
the faces of `A`. -/
theorem map_doubleComplex :
    (doubleComplex F A).toPreAbstractSimplicialComplex.map (toVertex F A) =
      SpaceDouble.complex (barycentricSubdivision F) A.faces := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  have key : s ∈ (SpaceDouble.complex (barycentricSubdivision F) A.faces).faces ↔
      ∃ k : Bool, ∃ c ∈ (barycentricSubdivision F).faces,
        c.image (bif k then SpaceDouble.inr A.faces else SpaceDouble.inl A.faces) = s := by
    rw [Bool.exists_bool]
    exact Iff.rfl
  rw [key]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, ∀ v ∈ t, OnSide F A k v := by
      by_cases h : ∀ v ∈ t, v.1.2 ∈ A.faces
      · exact ⟨false, fun v hv => .inl (h v hv)⟩
      · push Not at h
        obtain ⟨u, hu, huA⟩ := h
        exact ⟨u.1.1, fun v hv => (ht.2 v hv u hu).2.imp_right fun h => h.resolve_left huA⟩
    refine ⟨k, t.image fun v => v.1.2, ⟨ht.1.image _, ?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨v, -, rfl⟩
      exact v.2.1
    · intro x hx y hy _
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      exact (ht.2 u hu v hv).1
    · rw [Finset.image_image]
      exact Finset.image_congr fun v hv => (toVertex_of_onSide (hk v hv)).symm
  · rintro ⟨k, c, hc, rfl⟩
    have hv : ∀ x ∈ F.faces, ∃ v : DoubleVertex F A, OnSide F A k v ∧ v.1.2 = x := fun x hx => by
      by_cases h : x ∈ A.faces
      · exact ⟨⟨(false, x), hx, fun _ => rfl⟩, .inl h, rfl⟩
      · exact ⟨⟨(k, x), hx, fun h' => absurd h' h⟩, .inr rfl, rfl⟩
    refine ⟨Finset.univ.filter fun v => OnSide F A k v ∧ v.1.2 ∈ c, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := hc.1
      obtain ⟨v, h, rfl⟩ := hv x (hc.2.1 x hx)
      exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, h, hx⟩⟩
    · intro u hu v hv
      obtain ⟨-, hu, hu'⟩ := Finset.mem_filter.1 hu
      obtain ⟨-, hv, hv'⟩ := Finset.mem_filter.1 hv
      refine ⟨hc.2.2.total hu' hv', ?_⟩
      rcases hu with h | h
      · exact .inl h
      · exact .inr (hv.imp_right fun h' => h.trans h'.symm)
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, ⟨h, hvc⟩, rfl⟩
        exact ⟨v.1.2, hvc, (toVertex_of_onSide h).symm⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨v, h, rfl⟩ := hv x (hc.2.1 x hx)
        exact ⟨v, ⟨h, hx⟩, toVertex_of_onSide h⟩

variable [DecidableEq V]

/-- The space of a finite complex is compact. -/
private theorem compactSpace_faceSpace : CompactSpace (faceSpace F) :=
  have : CompactSpace (doubleSide F F false) :=
    isCompact_iff_compactSpace.1 (isClosed_doubleSide false).isCompact
  (sideHomeomorph F F false).compactSpace

/-- **The space of the double is the official double** of the space of `F` along that of `A`. -/
def homeomorph : SpaceDouble {x : faceSpace F | x.1 ∈ faceSpace A} ≃ₜ DoubleSpace F A :=
  haveI := compactSpace_faceSpace F
  haveI : CompactSpace (SpaceDouble {x : faceSpace F | x.1 ∈ faceSpace A}) :=
    inferInstanceAs (CompactSpace (Quot _))
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (Quot.lift (Sum.elim (doubleEmb F A false) (doubleEmb F A true)) fun _ _ ⟨x, hx, hp, hq⟩ => by
      rw [hp, hq]
      exact doubleEmb_eq_iff.2 ⟨rfl, .inr hx⟩)
    ⟨by
      rintro ⟨p⟩ ⟨q⟩ h
      rcases p with x | x <;> rcases q with y | y
      · obtain ⟨rfl, -⟩ := doubleEmb_eq_iff.1 h
        rfl
      · obtain ⟨rfl, h' | h'⟩ := doubleEmb_eq_iff.1 h
        · cases h'
        · exact inl_eq_inr_iff.2 ⟨rfl, h'⟩
      · obtain ⟨rfl, h' | h'⟩ := doubleEmb_eq_iff.1 h
        · cases h'
        · exact Eq.symm (inl_eq_inr_iff.2 ⟨rfl, h'⟩)
      · obtain ⟨rfl, -⟩ := doubleEmb_eq_iff.1 h
        rfl, fun y => by
      obtain ⟨_ | _, x, rfl⟩ := doubleEmb_surjective y
      exacts [⟨SpaceDouble.inl _ x, rfl⟩, ⟨SpaceDouble.inr _ x, rfl⟩]⟩)
    (continuous_quot_lift _ (continuous_sumElim.2
      ⟨(doubleEmb F A false).continuous, (doubleEmb F A true).continuous⟩))

/-- The first copies of the space agree. -/
theorem homeomorph_inl (x : faceSpace F) :
    homeomorph F A (SpaceDouble.inl _ x) = doubleEmb F A false x :=
  rfl

/-- The second copies of the space agree. -/
theorem homeomorph_inr (x : faceSpace F) :
    homeomorph F A (SpaceDouble.inr _ x) = doubleEmb F A true x :=
  rfl

/-- **The fold map of the proofs is the official fold map.** -/
theorem doubleFold_homeomorph (p : SpaceDouble {x : faceSpace F | x.1 ∈ faceSpace A}) :
    doubleFold F A (homeomorph F A p) = SpaceDouble.fold _ p := by
  obtain ⟨x | x⟩ := p
  · exact doubleFold_doubleEmb false x
  · exact doubleFold_doubleEmb true x

end Published2.Links.SpaceDouble

end
