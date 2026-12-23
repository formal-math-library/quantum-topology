/-
The lists of crossings of the two framed points and of their identities.
-/
import Canon.Bordism.Higher.SignedPoint
import Canon.CobordismLow.DimensionOne.Proofs.Open.Equivalence
import Canon.CobordismLow.DimensionOne.Proofs.Open.ToListsPoint
import Canon.Lemmas.Bordism.Higher.LinearAction
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.GroupoidNerve

/-!
# The lists of the framed points

The proofs describe a framed bordism in dimension one, without closed components, by the lists of
its crossings with the centres of its intervals.  Two such bordisms are joined by a path exactly
when their lists are isomorphic.  The official `+` point and `−` point of the framed bordisms are
the open interval with its two framings, and the lists isomorphic to a single crossing are those of
the bordisms joined to one of these points by a path.

## Main results

* `Published2.Links.CrossingLists.mk_eq_mk_iff`: open framed bordisms and their lists.
* `Published2.Links.CrossingLists.listsOf_signedPoint`: the list of a framed point.
* `Published2.Links.CrossingLists.listsOf_iso_singlePoint_iff`: single crossings are framed points.
* `Published2.Links.CrossingLists.listsOf_iso_singleStrand_iff`: strands are identities of framed
  points.
-/

open Canon.Bordism CategoryTheory HigherBord Opposite Simplicial
open BraidedDualizability.BrTensModel.Universe (π₀_mk_eq_iff_nonempty_iso)
open CobordismLow.DimensionOne

noncomputable section

namespace Published2.Links.CrossingLists

/-! ### The signed points without compact pieces -/

/-- The signed point, as a tuple of framed bordisms. -/
abbrev signedTuple (ε : ℤˣ) : FramedTuple 1 1 (fun _ ↦ 0) 0 :=
  PBordFrGamma.signedPoint 1 ε

/-- The framing of the point of sign `ε` moves the time in the direction of `ε`. -/
theorem vec_signedTuple (ε : ℤˣ) (q : (signedTuple ε).forget.toFamily.total) :
    ((signedTuple ε).vec q 0).2 0 = ((ε : ℤ) : ℝ) := by
  obtain ⟨β, hβ⟩ := ((signedTuple ε).existsUnique_vector q.2 0).exists.choose_spec
  obtain rfl : β = 0 := Subsingleton.elim _ _
  have h := ((PBordFrGamma.mem_reframe_point_graph 1 (firstSignMatrix 1 ε) _).1 hβ).2.2.2
  have h' := congrArg (fun e : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) ↦ e.2 0) h
  have h₁ : (1 : ℝ) = ((ε : ℤ) : ℝ) * ((signedTuple ε).vec q 0).2 0 := by
    refine Eq.trans (by simp) (h'.trans ?_)
    show (Matrix.diagonal _).mulVec _ (0 : Fin 1) = _
    rw [Matrix.mulVec_diagonal, if_pos rfl]
    rfl
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at h₁ ⊢ <;> linarith

/-- The family of the signed point over topological simplices is the unit interval. -/
theorem family_signedTuple (ε : ℤˣ) :
    (FramedTuple.toOfDim (a := ⦋0⦌) (signedTuple ε)).1 = BordismFamily.point 1 0 := by
  refine Eq.trans (bordismFamily_toOfDim_injective ?_) (congrArg Sigma.fst (toOfDim_point 1))
  exact congrArg StablePBordTuple.toOfDim (StableStrTuple.forget_reframe _ (PBordFrGamma.point 1))

/-- The official point of sign `ε`, read over topological simplices, as a framed bordism without
compact pieces. -/
def signedPoint (ε : ℤˣ) : (openBord.obj (Index.mk 1 0)) _⦋0⦌ :=
  ⟨FramedTuple.toOfDim (a := ⦋0⦌) (signedTuple ε),
    show HasNoCompactPiece (FramedTuple.toOfDim (a := ⦋0⦌) (signedTuple ε)).1 from
      family_signedTuple ε ▸ hasNoCompactPiece_point 0⟩

/-- The signed point without compact pieces is the image of the official one. -/
theorem toContBord_signedPoint (ε : ℤˣ) :
    (toContBord.app (Index.mk 1 0)).app (op ⦋0⦌) (PBordFrGamma.signedPoint 1 ε) =
      (openBordι.app (Index.mk 1 0)).app (op ⦋0⦌) (signedPoint ε) :=
  rfl

/-! ### Open bordisms and lists -/

/-- The family of lists of a framed bordism without compact pieces. -/
abbrev listsOf {d : Index} (x : (openBord.obj d) _⦋0⦌) : Lists.listsCat.obj d :=
  ComposableArrows.left ((toListBord.app d).app (op ⦋0⦌) x)

/-- **Open bordisms and lists.**  Two framed bordisms of dimension one without compact pieces are
joined by a path of such bordisms exactly when their families of lists are isomorphic. -/
theorem mk_eq_mk_iff {d : Index} {x y : (openBord.obj d) _⦋0⦌} :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ Nonempty (listsOf x ≅ listsOf y) := by
  rw [← (isWeakEquivalence_toListBord_app d).bijective_mapπ₀.1.eq_iff, SSet.mapπ₀_mk,
    SSet.mapπ₀_mk]
  have : IsGroupoid (Lists.listsCat.obj d) := inferInstanceAs (IsGroupoid (Lists.Family _ _))
  exact π₀_mk_eq_iff_nonempty_iso _ _

/-! ### Points -/

/-- **The lists of the framed points.**  The official point of sign `ε` has the list of a single
crossing at the origin, upward for the `+` point and downward for the `−` point. -/
theorem listsOf_signedPoint (ε : ℤˣ) :
    listsOf (signedPoint ε) = Lists.singlePoint (decide (ε = 1)) Lists.posName := by
  have key : ∀ (σ : StructuredFamily (framingStructure 1) 1 (fun _ ↦ 0) ⦋0⦌) (b : Bool)
      (h : HasNoCompactPiece σ.1), σ.1 = BordismFamily.point 1 0 → (∀ q, isPositive σ.2 q = b) →
        crossingFamily h σ.2 (stdSimplex.vertex 0) = Lists.singlePoint b Lists.posName := by
    rintro ⟨σ, φ⟩ b h rfl hb
    exact crossingFamily_point_of_isPositive _ φ hb _
  refine key _ _ (signedPoint ε).2 (family_signedTuple ε) fun q ↦ ?_
  refine decide_eq_decide.2 ((iff_of_eq (congrArg (0 < ·) (vec_signedTuple ε ⟨_,
    FramedParamFamily.mem_total_of_mem_pull (g := stdIncl 0) q.2⟩))).trans ?_)
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The map to lists takes the official point of sign `ε` to a single crossing at the origin. -/
theorem toListBord_signedPoint (ε : ℤˣ) :
    (toListBord.app (Index.mk 1 0)).app (op ⦋0⦌) (signedPoint ε) =
      Lists.familyVertex (Lists.singlePoint (decide (ε = 1)) Lists.posName) :=
  ComposableArrows.ext₀ (listsOf_signedPoint ε)

/-- A single crossing is renamed to any other with the same direction. -/
theorem nonempty_singlePoint_iso (s : Bool) (a b : Lists.Name) :
    Nonempty (Lists.singlePoint s a ≅ Lists.singlePoint s b) := by
  classical
  refine ⟨(Groupoid.isoEquivHom _ _).symm
    { toFun := fun p ↦ if p ∈ (Lists.singlePoint s a).points then (p.1, b) else p
      mark_eq := fun p ↦ by split_ifs <;> rfl
      outside := fun p hp ↦ if_neg hp
      image_lists := fun β ↦ ?_
      injOn := fun p hp q hq e ↦ ?_ }⟩
  · simp [Lists.singlePoint, Lists.Family.points]
  · obtain ⟨β, l, hl, hp⟩ := hp
    obtain ⟨β', l', hl', hq⟩ := hq
    simp only [Lists.singlePoint, Lists.Family.ofVec_lists, Finset.mem_singleton,
      Matrix.cons_val_fin_one] at hl hl'
    subst hl hl'
    rw [List.mem_singleton.1 hp, List.mem_singleton.1 hq]

/-- **Single crossings are framed points.**  The lists of an object of the framed bordisms are
isomorphic to a single crossing, upward for `ε = 1` and downward for `ε = -1`, exactly when a path
joins the object to the official point of sign `ε`. -/
theorem listsOf_iso_singlePoint_iff (x : (openBord.obj (Index.mk 1 0)) _⦋0⦌) (ε : ℤˣ)
    (a : Lists.Name) :
    Nonempty (listsOf x ≅ Lists.singlePoint (decide (ε = 1)) a) ↔
      SSet.π₀.mk x = SSet.π₀.mk (signedPoint ε) := by
  rw [mk_eq_mk_iff]
  obtain ⟨e⟩ := nonempty_singlePoint_iso (decide (ε = 1)) Lists.posName a
  exact ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ e.symm ≪≫ eqToIso (listsOf_signedPoint ε).symm⟩,
    fun ⟨i⟩ ↦ ⟨i ≪≫ eqToIso (listsOf_signedPoint ε) ≪≫ e⟩⟩

/-! ### Strands -/

/-- The map of indices from one interval to two, which sends objects to their identities. -/
abbrev toIdentity : Index.mk 1 0 ⟶ Index.mk 1 1 :=
  (𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.σ (0 : Fin 1))

/-- Maps of diagrams are natural on vertices. -/
theorem app_map_apply {F G : Diagram} (t : F ⟶ G) {d d' : Index} (u : d ⟶ d')
    (x : (F.obj d) _⦋0⦌) :
    (t.app d').app (op ⦋0⦌) ((F.map u).app (op ⦋0⦌) x) =
      (G.map u).app (op ⦋0⦌) ((t.app d).app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (t.naturality u) (op ⦋0⦌)) x

/-- **Strands are identities.**  The lists of a morphism of the framed bordisms are isomorphic to a
straight component, upward for `ε = 1` and downward for `ε = -1`, exactly when a path joins the
morphism to the identity of the official point of sign `ε`. -/
theorem listsOf_iso_singleStrand_iff (x : (openBord.obj (Index.mk 1 1)) _⦋0⦌) (ε : ℤˣ)
    (a a' : Lists.Name) :
    Nonempty (listsOf x ≅ Lists.singleStrand (decide (ε = 1)) a a') ↔
      SSet.π₀.mk x = SSet.π₀.mk ((openBord.map toIdentity).app (op ⦋0⦌) (signedPoint ε)) := by
  have h : (toListBord.app (Index.mk 1 1)).app (op ⦋0⦌)
      ((openBord.map toIdentity).app (op ⦋0⦌) (signedPoint ε)) = Lists.familyVertex
        (Lists.singleStrand (decide (ε = 1)) Lists.posName Lists.posName) := by
    refine (app_map_apply toListBord toIdentity (signedPoint ε)).trans ?_
    refine (congrArg ((Lists.listsDiagram.map toIdentity).app (op ⦋0⦌))
      (toListBord_signedPoint ε)).trans ((Lists.map_familyVertex _ _).trans ?_)
    rw [Lists.labelMap_id]
    exact congrArg Lists.familyVertex (Lists.singlePoint_pull_degLevels _)
  have e : Lists.singleStrand (decide (ε = 1)) a a' ≅
      Lists.singleStrand (decide (ε = 1)) Lists.posName Lists.posName :=
    (Groupoid.isoEquivHom _ _).symm (Lists.renameStrand _ a a' _ _)
  have h' : listsOf ((openBord.map toIdentity).app (op ⦋0⦌) (signedPoint ε)) =
      Lists.singleStrand (decide (ε = 1)) Lists.posName Lists.posName :=
    congrArg ComposableArrows.left h
  rw [mk_eq_mk_iff, h']
  exact ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ e⟩, fun ⟨i⟩ ↦ ⟨i ≪≫ e.symm⟩⟩

end Published2.Links.CrossingLists
