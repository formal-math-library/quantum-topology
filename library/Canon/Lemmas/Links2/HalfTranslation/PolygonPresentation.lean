import Canon.Lemmas.Links2.PlanePolygon.JordanBoundary
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Published2.HalfTranslation.PolygonPresentation

/-!
# The gluing relation of a polygonal presentation

The surface of a polygonal presentation is the quotient of a compact space by a closed equivalence
relation with finite classes: apart from points of glued sides that correspond to each other, only
corners of the polygons have the same image.
-/

open Set Topology

namespace Published2.HalfTranslation.PolygonPresentation

variable (P : PolygonPresentation)

instance : Finite P.Face :=
  P.finite_face

theorem isQuotientMap_toSurface : IsQuotientMap P.toSurface :=
  isQuotientMap_quot_mk

variable {P}

/-- The set of corners of the polygons. -/
def corners (P : PolygonPresentation) : Set (Σ f, P.region f) :=
  range fun s => P.sidePoint s 0

theorem finite_corners : P.corners.Finite :=
  finite_range _

theorem sidePoint_one (s : Σ f, Fin (P.numSides f)) :
    P.sidePoint s 1 = P.sidePoint ⟨s.1, finRotate _ s.2⟩ 0 :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext ((AffineMap.lineMap_apply_one _ _).trans
    (AffineMap.lineMap_apply_zero _ _).symm)))

theorem sidePoint_mem_corners {s : Σ f, Fin (P.numSides f)} {t : unitInterval}
    (ht : t = 0 ∨ t = 1) : P.sidePoint s t ∈ P.corners := by
  rcases ht with rfl | rfl
  · exact ⟨s, rfl⟩
  · exact ⟨_, (sidePoint_one s).symm⟩

theorem continuous_sidePoint (s : Σ f, Fin (P.numSides f)) : Continuous (P.sidePoint s) :=
  continuous_sigmaMk.comp (Continuous.subtype_mk
    (((P.polygon s.1).edgePath ℝ s.2).continuous_of_finiteDimensional.comp
      continuous_subtype_val) _)

theorem sidePoint_injective (s : Σ f, Fin (P.numSides f)) : Function.Injective (P.sidePoint s) :=
  fun _ _ h => Subtype.ext ((P.isSimple s.1).edgePath_injective s.2
    (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)))

/-- Two points of sides coincide only if they are the same point of the same side, or both are
corners. -/
theorem sidePoint_eq {s s' : Σ f, Fin (P.numSides f)} {t t' : unitInterval}
    (h : P.sidePoint s t = P.sidePoint s' t') :
    s = s' ∧ t = t' ∨ (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  obtain ⟨f, i⟩ := s
  obtain ⟨f', j⟩ := s'
  obtain rfl : f = f' := congrArg Sigma.fst h
  have h1 : (P.polygon f).edgePath ℝ i t = (P.polygon f).edgePath ℝ j t' :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
  rcases (P.isSimple f).eq_or_of_edgePath_eq t.2 t'.2 h1 with ⟨rfl, h2⟩ | ⟨h2, h3⟩
  · exact Or.inl ⟨rfl, Subtype.ext h2⟩
  · exact Or.inr ⟨h2.imp Subtype.ext Subtype.ext, h3.imp Subtype.ext Subtype.ext⟩

theorem symm_eq_zero_or_one {t : unitInterval}
    (h : unitInterval.symm t = 0 ∨ unitInterval.symm t = 1) : t = 0 ∨ t = 1 := by
  rcases h with h | h
  · exact .inr (unitInterval.symm_eq_zero.1 h)
  · exact .inl (unitInterval.symm_eq_one.1 h)

theorem eq_zero_or_one_of_mem_corners {s : Σ f, Fin (P.numSides f)} {t : unitInterval}
    (h : P.sidePoint s t ∈ P.corners) : t = 0 ∨ t = 1 := by
  obtain ⟨s', h⟩ := h
  rcases sidePoint_eq h with ⟨-, h⟩ | ⟨-, h⟩
  exacts [.inl h.symm, h]

/-- Two points of polygons with the same image in the surface are equal, or correspond to each other
on paired sides, or are both corners. -/
theorem eq_or_of_toSurface_eq {a b : Σ f, P.region f} (h : P.toSurface a = P.toSurface b) :
    a = b ∨ (∃ s t, a = P.sidePoint s t ∧ b = P.sidePoint (P.pair s) (unitInterval.symm t)) ∨
      a ∈ P.corners ∧ b ∈ P.corners := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel a b h => exact .inr (.inl h)
  | refl a => exact .inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨s, t, rfl, rfl⟩ | ⟨ha, hb⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨P.pair s, unitInterval.symm t, rfl, by
        rw [P.pair_pair, unitInterval.symm_symm]⟩)
    · exact .inr (.inr ⟨hb, ha⟩)
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨s, t, rfl, rfl⟩ | ⟨ha, hb⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨s', t', h, rfl⟩ | ⟨hb, hc⟩
      · exact .inr (.inl ⟨s, t, rfl, rfl⟩)
      · rcases sidePoint_eq h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
        · rw [P.pair_pair, unitInterval.symm_symm]
          exact .inl rfl
        · refine .inr (.inr ⟨sidePoint_mem_corners (symm_eq_zero_or_one h1),
            sidePoint_mem_corners (symm_eq_zero_or_one ?_)⟩)
          rwa [unitInterval.symm_symm]
      · exact .inr (.inr ⟨sidePoint_mem_corners (symm_eq_zero_or_one
          (eq_zero_or_one_of_mem_corners hb)), hc⟩)
    · rcases ih₂ with rfl | ⟨s, t, rfl, rfl⟩ | ⟨-, hc⟩
      · exact .inr (.inr ⟨ha, hb⟩)
      · refine .inr (.inr ⟨ha, sidePoint_mem_corners (symm_eq_zero_or_one ?_)⟩)
        rw [unitInterval.symm_symm]
        exact eq_zero_or_one_of_mem_corners hb
      · exact .inr (.inr ⟨ha, hc⟩)

theorem toSurface_pair (s : Σ f, Fin (P.numSides f)) (t : unitInterval) :
    P.toSurface (P.sidePoint (P.pair s) (unitInterval.symm t)) = P.toSurface (P.sidePoint s t) :=
  (Quot.sound ⟨s, t, rfl, rfl⟩).symm

/-- The gluing relation is closed. -/
theorem isClosed_setOf_toSurface_eq :
    IsClosed {x : (Σ f, P.region f) × Σ f, P.region f | P.toSurface x.1 = P.toSurface x.2} := by
  have h : {x : (Σ f, P.region f) × Σ f, P.region f | P.toSurface x.1 = P.toSurface x.2} =
      diagonal _ ∪ ((⋃ s, range fun t => (P.sidePoint s t, P.sidePoint (P.pair s)
        (unitInterval.symm t))) ∪
      {x | P.toSurface x.1 = P.toSurface x.2 ∧ x ∈ P.corners ×ˢ P.corners}) := by
    ext ⟨a, b⟩
    constructor
    · intro h
      rcases eq_or_of_toSurface_eq h with h1 | ⟨s, t, rfl, rfl⟩ | h1
      · exact .inl h1
      · exact .inr (.inl (mem_iUnion.2 ⟨s, t, rfl⟩))
      · exact .inr (.inr ⟨h, h1⟩)
    · rintro (h | h | h)
      · exact congrArg P.toSurface h
      · obtain ⟨s, t, h⟩ := mem_iUnion.1 h
        rw [← h]
        exact (toSurface_pair s t).symm
      · exact h.1
  rw [h]
  refine isClosed_diagonal.union ((isClosed_iUnion_of_finite fun s => ?_).union ?_)
  · exact (isCompact_range ((continuous_sidePoint s).prodMk
      ((continuous_sidePoint _).comp unitInterval.continuous_symm))).isClosed
  · exact ((finite_corners.prod finite_corners).subset fun x h => h.2).isClosed

/-- Every point of the surface comes from finitely many points of polygons. -/
theorem finite_setOf_toSurface_eq (x : P.Surface) : {a | P.toSurface a = x}.Finite := by
  rcases {a | P.toSurface a = x}.eq_empty_or_nonempty with h | ⟨a, rfl⟩
  · rw [h]
    exact finite_empty
  refine ((finite_singleton a).union ((finite_iUnion (f := fun s : Σ f, Fin (P.numSides f) =>
    {b | ∃ t, a = P.sidePoint s t ∧ b = P.sidePoint (P.pair s) (unitInterval.symm t)}) fun s =>
    Subsingleton.finite ?_).union P.finite_corners)).subset fun b hb => ?_
  · rintro _ ⟨t, rfl, rfl⟩ _ ⟨t', h, rfl⟩
    rw [sidePoint_injective s h]
  · rcases eq_or_of_toSurface_eq (Eq.symm hb) with rfl | ⟨s, t, rfl, rfl⟩ | h1
    · exact .inl rfl
    · exact .inr (.inl (mem_iUnion.2 ⟨s, t, rfl, rfl⟩))
    · exact .inr (.inr h1.2)

theorem isCompact_region (f : P.Face) : IsCompact (P.region f) := by
  have h : IsCompact ((P.polygon f).boundary ℝ) := isCompact_iUnion fun i =>
    isCompact_Icc.image ((P.polygon f).edgePath ℝ i).continuous_of_finiteDimensional
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Jordan.isBounded_inside h).union h.isBounded)
  have h1 : P.region f = (Jordan.outside ((P.polygon f).boundary ℝ))ᶜ := by
    ext a
    simp only [region, Jordan.inside, Jordan.outside, mem_union, mem_ofPred_eq, mem_compl_iff]
    tauto
  rw [h1]
  exact (Jordan.isOpen_outside h.isClosed).isClosed_compl

instance (f : P.Face) : CompactSpace (P.region f) :=
  isCompact_iff_compactSpace.1 (isCompact_region f)

instance : CompactSpace P.Surface :=
  inferInstanceAs (CompactSpace (Quot _))

instance : T2Space P.Surface :=
  P.isQuotientMap_toSurface.t2Space_of_isClosed_ker isClosed_setOf_toSurface_eq

end Published2.HalfTranslation.PolygonPresentation
