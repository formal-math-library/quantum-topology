import Canon.Lemmas.Links.Proofs.WKnot.LongWKnot

/-!
# Singular long w-knot diagrams and the Vassiliev filtration

A singular diagram is a diagram of a long w-knot some of whose crossings are semi-virtual. The
library has these diagrams with named arrows and with numbered arrows. The two kinds correspond
under the numbering of the arrows by the order of their tails, and so do their resolutions with
rational coefficients and the Vassiliev filtrations of the spans of the long w-knots.

## Main results

* `Published.Links.WKnot.singularDiagramEquiv`: singular diagrams with named arrows, up to renaming,
  are in bijection with singular diagrams with numbered arrows.
* `Published.Links.WKnot.mapDomain_resolution`: their resolutions agree.
* `Published.Links.WKnot.map_vassilievFiltration`: the Vassiliev filtrations agree.
-/

namespace Published.Links.WKnot

open Canon.FiniteType.WKnot (ArrowEnd EndPoint GaussDiagram)
open _root_.WKnot (LongGaussDiagram resW eraseArrows)

theorem number_lt_crossings {D : GaussDiagram} {a : ℕ} (ha : a ∈ D.arrows) :
    number D a < (toLong D).crossings := by
  rw [GaussDiagram.arrows, List.mem_toFinset] at ha
  rw [LongGaussDiagram.crossings, toLong,
    LongGaussDiagram.word_ofWord (valid_signedWord D), _root_.WKnot.tails_renumberSigned,
    List.length_map, signedWord, tails_map_letter, List.length_map]
  exact List.idxOf_lt_length_of_mem ha

/-- The tails of a diagram with numbered arrows are numbered in order. -/
theorem tails_ends_ofLong (G : LongGaussDiagram) :
    Canon.FiniteType.WKnot.tails (ofLong G).ends = List.range G.crossings := by
  have h := tails_map_letter (signOf G) (ofLong G).ends
  change _root_.WKnot.tails (signedWord (ofLong G)) = _ at h
  rw [signedWord_ofLong] at h
  rw [LongGaussDiagram.crossings, ← G.isGaussWord.1, h, List.map_map]
  exact (List.map_id _).symm

theorem mem_arrows_ofLong {G : LongGaussDiagram} {i : ℕ} :
    i ∈ (ofLong G).arrows ↔ i < G.crossings := by
  rw [GaussDiagram.arrows, List.mem_toFinset, tails_ends_ofLong, List.mem_range]

theorem number_ofLong {G : LongGaussDiagram} {i : ℕ} (hi : i < G.crossings) :
    number (ofLong G) i = i := by
  rw [number, tails_ends_ofLong, _root_.WKnot.idxOf_range hi]

/-! ### Singular diagrams -/

/-- The singular diagram with numbered arrows of a singular diagram with named arrows. -/
def toSingular (S : Canon.FiniteType.WKnot.SingularDiagram) : _root_.WKnot.SingularDiagram where
  diagram := toLong S.diagram
  semivirtual := S.semiVirtual.image (number S.diagram)
  subset _ hi := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (number_lt_crossings (S.subset_arrows ha))

/-- A singular diagram with numbered arrows, its numbers being taken as names. -/
def ofSingular (K : _root_.WKnot.SingularDiagram) : Canon.FiniteType.WKnot.SingularDiagram where
  diagram := ofLong K.diagram
  semiVirtual := K.semivirtual
  subset_arrows _ hi := mem_arrows_ofLong.2 (Finset.mem_range.1 (K.subset hi))

theorem singularDiagram_ext {K K' : _root_.WKnot.SingularDiagram} (h : K.diagram = K'.diagram)
    (h' : K.semivirtual = K'.semivirtual) : K = K' := by
  cases K
  cases K'
  simp only at h h'
  subst h h'
  rfl

/-- Every singular diagram with numbered arrows comes from one with named arrows. -/
@[simp] theorem toSingular_ofSingular (K : _root_.WKnot.SingularDiagram) :
    toSingular (ofSingular K) = K := by
  refine singularDiagram_ext (toLong_ofLong K.diagram) ?_
  change K.semivirtual.image (number (ofLong K.diagram)) = K.semivirtual
  conv_rhs => rw [← Finset.image_id (s := K.semivirtual)]
  exact Finset.image_congr fun i hi => number_ofLong (Finset.mem_range.1 (K.subset hi))

/-- The singular diagram `S'` arises from `S` by renaming the arrows. -/
def IsSingularRenaming (S S' : Canon.FiniteType.WKnot.SingularDiagram) : Prop :=
  ∃ f : ℕ → ℕ, IsRenaming f S.diagram S'.diagram ∧ S'.semiVirtual = S.semiVirtual.image f

theorem isSingularRenaming_ofSingular_toSingular (S : Canon.FiniteType.WKnot.SingularDiagram) :
    IsSingularRenaming S (ofSingular (toSingular S)) :=
  ⟨number S.diagram, isRenaming_ofLong_toLong S.diagram, rfl⟩

theorem IsSingularRenaming.toSingular_eq {S S' : Canon.FiniteType.WKnot.SingularDiagram}
    (h : IsSingularRenaming S S') : toSingular S = toSingular S' := by
  obtain ⟨f, hf, e⟩ := h
  refine singularDiagram_ext hf.toLong_eq.symm ?_
  change S.semiVirtual.image (number S.diagram) = S'.semiVirtual.image (number S'.diagram)
  rw [e, Finset.image_image]
  refine Finset.image_congr fun a ha => ?_
  have hD : Canon.FiniteType.WKnot.tails S'.diagram.ends =
      (Canon.FiniteType.WKnot.tails S.diagram.ends).map f := by
    rw [hf.ends_eq, Canon.FiniteType.WKnot.tails_rename]
  rw [Function.comp_apply, number, number, hD]
  refine (_root_.WKnot.idxOf_map_of_injOn fun b hb e => ?_).symm
  exact hf.injOn (S.subset_arrows ha) (List.mem_toFinset.2 hb) e

/-- The singular diagrams `Canon.FiniteType.WKnot.SingularDiagram`, up to renaming their arrows,
are in bijection with the singular diagrams `WKnot.SingularDiagram`, whose arrows are numbered. -/
def singularDiagramEquiv : Quot IsSingularRenaming ≃ _root_.WKnot.SingularDiagram where
  toFun := Quot.lift toSingular fun _ _ h => h.toSingular_eq
  invFun K := Quot.mk _ (ofSingular K)
  left_inv := by
    rintro ⟨S⟩
    exact (Quot.sound (isSingularRenaming_ofSingular_toSingular S)).symm
  right_inv := toSingular_ofSingular

/-! ### Resolutions -/

/-- The semi-virtual arrows of a singular diagram, with their signs. -/
def signedArrows (S : Canon.FiniteType.WKnot.SingularDiagram) : Finset (ℕ × ℤˣ) :=
  S.semiVirtual.image fun a => (a, S.diagram.sign a)

theorem resolution_toSingular (S : Canon.FiniteType.WKnot.SingularDiagram) :
    (toSingular S).resolution = resW (signedWord S.diagram) (signedArrows S) := by
  have hM : ∀ a ∈ signedArrows S, a ∈ _root_.WKnot.tails (signedWord S.diagram) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    rw [signedWord, tails_map_letter, List.mem_map]
    exact ⟨b, List.mem_toFinset.1 (S.subset_arrows hb), rfl⟩
  have e : (signedArrows S).image (fun a => (_root_.WKnot.tails (signedWord S.diagram)).idxOf a) =
      S.semiVirtual.image (number S.diagram) := by
    rw [signedArrows, Finset.image_image]
    exact Finset.image_congr fun a _ => idxOf_tails_signedWord S.diagram a
  obtain ⟨-, -, h⟩ := _root_.WKnot.resW_eq_sum (valid_signedWord S.diagram) hM
  rw [h, e]
  rfl

/-- Making arrows virtual removes them from the signed word. -/
theorem signedWord_deleteArrows (D : GaussDiagram) (T : Finset ℕ) :
    signedWord (D.deleteArrows T) =
      eraseArrows (T.image fun a => (a, D.sign a)) (signedWord D) := by
  change (D.ends.filter fun e => decide (e.1 ∉ T)).map (letter D.sign) = _
  rw [eraseArrows, signedWord, List.filter_map]
  congr 1
  refine List.filter_congr fun e _ => ?_
  simp only [Function.comp_apply, arrowOf_letter, Finset.mem_image, Prod.mk.injEq,
    decide_eq_decide, not_iff_not]
  exact ⟨fun h => ⟨e.1, h, rfl, rfl⟩, fun ⟨a, ha, h, _⟩ => h ▸ ha⟩

/-- The resolution `Canon.FiniteType.WKnot.SingularDiagram.resolution` with rational coefficients
is the resolution `WKnot.SingularDiagram.resolution`. -/
theorem mapDomain_resolution (S : Canon.FiniteType.WKnot.SingularDiagram) :
    Finsupp.mapDomain longWKnotEquiv (S.resolution ℚ) = (toSingular S).resolution := by
  have hp : Function.Injective fun a : ℕ => (a, S.diagram.sign a) :=
    fun a b e => congrArg Prod.fst e
  rw [resolution_toSingular, resW, signedArrows, Finset.powerset_image,
    Finset.sum_image fun T _ T' _ e => Finset.image_injective hp e,
    Canon.FiniteType.WKnot.SingularDiagram.resolution, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_bij' (fun T _ => S.semiVirtual \ T) (fun T _ => S.semiVirtual \ T)
    (fun T _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun T _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun T hT => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT))
    (fun T hT => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT)) fun T hT => ?_
  have hT' := Finset.mem_powerset.1 hT
  rw [Finsupp.mapDomain_single, longWKnotEquiv_knot, toLong, signedWord_deleteArrows,
    ← Finset.image_sdiff _ _ hp, Finset.sdiff_sdiff_eq_self hT', Finsupp.smul_single,
    Finset.prod_image fun a _ b _ e => hp e, Finset.prod_image fun a _ b _ e => hp e]
  congr 1
  rw [Finset.prod_neg, ← Finset.prod_sdiff hT', smul_eq_mul, mul_one]
  simp only [_root_.WKnot.sgn]
  ring

/-- Over any commutative ring, the resolution `Canon.FiniteType.WKnot.SingularDiagram.resolution`
is the image of the resolution over the integers, so the one with rational coefficients determines
the others. -/
theorem resolution_eq_mapRange (R : Type*) [CommRing R]
    (S : Canon.FiniteType.WKnot.SingularDiagram) :
    S.resolution R = Finsupp.mapRange (Int.cast : ℤ → R) Int.cast_zero (S.resolution ℤ) := by
  refine Eq.trans ?_ (Finsupp.mapRange_finsetSum (Int.castAddHom R) _ _).symm
  refine Finset.sum_congr rfl fun T _ => ?_
  simp

/-! ### The Vassiliev filtration -/

theorem card_semivirtual_toSingular (S : Canon.FiniteType.WKnot.SingularDiagram) :
    (toSingular S).semivirtual.card = S.semiVirtual.card :=
  Finset.card_image_of_injOn ((number_injOn S.diagram).mono (Finset.coe_subset.2 S.subset_arrows))

/-- The isomorphism between the rational spans of the two kinds of long w-knots that the bijection
`longWKnotEquiv` induces. -/
noncomputable def spanEquiv :
    (Canon.FiniteType.WKnot.LongWKnot →₀ ℚ) ≃ₗ[ℚ] (_root_.WKnot.LongWKnot →₀ ℚ) :=
  Finsupp.domLCongr longWKnotEquiv

theorem spanEquiv_resolution (S : Canon.FiniteType.WKnot.SingularDiagram) :
    spanEquiv (S.resolution ℚ) = (toSingular S).resolution := by
  rw [← mapDomain_resolution, ← Finsupp.equivMapDomain_eq_mapDomain]
  rfl

/-- The Vassiliev filtration `Canon.FiniteType.WKnot.vassilievFiltration` with rational
coefficients is the Vassiliev filtration `WKnot.vassilievFiltration`: the bijection
`longWKnotEquiv` of the two kinds of long w-knots carries each step of one to the same step of the
other. -/
theorem map_vassilievFiltration (m : ℕ) :
    (Canon.FiniteType.WKnot.vassilievFiltration ℚ m).map spanEquiv.toLinearMap =
      _root_.WKnot.vassilievFiltration m := by
  rw [Canon.FiniteType.WKnot.vassilievFiltration, Submodule.map_span,
    _root_.WKnot.vassilievFiltration]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    exact ⟨toSingular S, by rwa [card_semivirtual_toSingular], spanEquiv_resolution S⟩
  · rintro ⟨K, hK, rfl⟩
    refine ⟨_, ⟨ofSingular K, hK, rfl⟩, (spanEquiv_resolution _).trans ?_⟩
    rw [toSingular_ofSingular]

end Published.Links.WKnot
