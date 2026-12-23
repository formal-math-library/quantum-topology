import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.Links.Proofs.BarNatan.ArcCode
import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction
import Canon.Other.Proofs.Lemmas.Knot.Tangle.GluedClasses

/-!
# Composition of codes and of wiring diagrams

Codes `Canon.ArcCode` and wiring diagrams `BarNatan.ArcDiagram` are composed by placing them into
the holes of another: the arcs are joined at the marked points of the holes, and the closed curves
that appear are counted with the closed arcs. The wiring diagram of the composite code
`Canon.ArcCode.comp` is the composite `BarNatan.ArcDiagram.subst` of the wiring diagrams.

## Main results

* `Published.Links.PlanarArcDiagram.wiring_comp`: the composites agree.
* `Published.Links.PlanarArcDiagram.onSubstLoop_iff`: so do the closed curves that appear.
-/

open Function Canon BarNatan.ArcDiagram

namespace Published.Links.PlanarArcDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

/-- The marked points of a diagram together with those of the diagrams placed into its holes. -/
def placeEquiv (k : Fin d → ℕ) (l : ℕ) (k' : ∀ i, Fin (d' i) → ℕ) :
    ArcCode.GluePlace k l (fun i => Σ j, Fin (k' i j)) ≃
      SubstEnd (Fin d) k l (fun i => Fin (d' i)) k' :=
  (Equiv.sumComm _ _).trans
    ((pointEquiv k l).sumCongr (Equiv.sigmaCongrRight fun i => pointEquiv (k' i) (k i)))

/-- The marked points that remain after diagrams have been placed into the holes. -/
def remainingEquiv (l : ℕ) (k' : ∀ i, Fin (d' i) → ℕ) :
    ArcCode.Remaining l (fun i => Σ j, Fin (k' i j)) ≃
      BarNatan.ArcEnd (Σ i, Fin (d' i)) (fun x => k' x.1 x.2) l :=
  (Equiv.sumComm _ _).trans
    ((Equiv.refl _).sumCongr (Equiv.sigmaAssoc fun i j => Fin (k' i j)).symm)

theorem placeEquiv_remainingIncl (a : ArcCode.Remaining l (fun i => Σ j, Fin (k' i j))) :
    placeEquiv k l k' (ArcCode.remainingIncl k a) = substIncl (remainingEquiv l k' a) := by
  rcases a with ⟨i, j, r⟩ | o <;> rfl

/-- The marked points of a composite, before and after the holes are numbered in one row. -/
theorem reindexEnd_remainingEquiv (a : ArcCode.Remaining l (fun i => Σ j, Fin (k' i j))) :
    reindexEnd finSigmaFinEquiv (remainingEquiv l k' a) =
      pointEquiv (ArcCode.compHoles k') l (ArcCode.compPointEquiv k' l a) := by
  obtain ⟨y, rfl⟩ := (ArcCode.compPointEquiv k' l).symm.surjective a
  rw [Equiv.apply_symm_apply]
  refine Eq.trans (congrArg _ ?_) (reindexEnd_reindexEndSymm
    (ks := fun x : Σ i, Fin (d' i) => k' x.1 x.2) finSigmaFinEquiv (pointEquiv _ l y))
  rcases y with ⟨p, r⟩ | o <;> rfl

theorem placeEquiv_glueSwap (x : ArcCode.GluePlace k l (fun i => Σ j, Fin (k' i j))) :
    placeEquiv k l k' (ArcCode.glueSwap x) = substSeam (placeEquiv k l k' x) := by
  rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o <;> rfl

variable (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))

theorem placeEquiv_glueArc (x : ArcCode.GluePlace k l (fun i => Σ j, Fin (k' i j))) :
    placeEquiv k l k' (D.glueArc (fun i => (E i).arc) x) =
      substArc (wiring D) (fun i => wiring (E i)) (placeEquiv k l k' x) := by
  rcases x with ⟨i, x⟩ | x
  · exact congrArg (fun y => (.inr ⟨i, y⟩ : SubstEnd (Fin d) k l (fun i => Fin (d' i)) k'))
      (wiring_pair (E i) x).symm
  · exact congrArg Sum.inl (wiring_pair D x).symm

/-- The curves made of arcs of a diagram and of those placed into its holes, as classes of marked
points. -/
abbrev substCurve : Setoid (SubstEnd (Fin d) k l (fun i => Fin (d' i)) k') :=
  BarNatan.curveSetoid (substArc_involutive (wiring D) fun i => wiring (E i)) substSeam_involutive

/-- Two marked points lie on one curve for the codes exactly when they do for the wiring
diagrams. -/
theorem glueSetoid_iff (x y : ArcCode.GluePlace k l (fun i => Σ j, Fin (k' i j))) :
    D.glueSetoid (fun i => (E i).arc) x y ↔
      substCurve D E (placeEquiv k l k' x) (placeEquiv k l k' y) := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · rw [placeEquiv_glueArc]
        exact (substCurve D E).symm (BarNatan.curveSetoid_arc _ _ _)
      · rw [placeEquiv_glueSwap]
        exact (substCurve D E).symm (BarNatan.curveSetoid_seam _ _ _)
    | refl a => exact (substCurve D E).refl _
    | symm a b _ ih => exact (substCurve D E).symm ih
    | trans a b c _ _ ih ih' => exact (substCurve D E).trans ih ih'
  · intro h
    have h1 := BarNatan.apply_eq_of_curveSetoid
      (substArc_involutive (wiring D) fun i => wiring (E i)) substSeam_involutive
      (fun z => (Quotient.mk (D.glueSetoid fun i => (E i).arc) ((placeEquiv k l k').symm z)))
      (fun w => ?_) (fun w => ?_) h
    · simpa only [Equiv.symm_apply_apply] using Quotient.exact h1
    · obtain ⟨x, rfl⟩ := (placeEquiv k l k').surjective w
      rw [← placeEquiv_glueArc, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))
    · obtain ⟨x, rfl⟩ := (placeEquiv k l k').surjective w
      rw [← placeEquiv_glueSwap, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl)))

/-- The arcs of the composite code are those of the composite wiring diagram. -/
theorem remainingEquiv_pathPartner (a : ArcCode.Remaining l (fun i => Σ j, Fin (k' i j))) :
    remainingEquiv l k' (D.pathPartner (e := fun i => (E i).arc) (fun i => (E i).arc_arc)
      (fun i => (E i).arc_ne) a) =
      ((wiring D).subst fun i => wiring (E i)).pair (remainingEquiv l k' a) := by
  have ha := substArc_involutive (wiring D) fun i => wiring (E i)
  have h1 := D.pathJoins_pathPartner (e := fun i => (E i).arc) (fun i => (E i).arc_arc)
    (fun i => (E i).arc_ne) a
  have h2 := (glueSetoid_iff D E _ _).1 ((D.mem_glueClass_iff fun i => (E i).arc_arc).1 h1.2)
  rw [placeEquiv_remainingIncl, placeEquiv_remainingIncl] at h2
  have hinj : Injective (substIncl (ks := k) : BarNatan.ArcEnd (Σ i, Fin (d' i))
      (fun x => k' x.1 x.2) l → SubstEnd (Fin d) k l (fun i => Fin (d' i)) k') := fun x y h => by
    rw [← substProj_substIncl (ks := k) x x, h, substProj_substIncl]
  rcases BarNatan.eq_or_eq_through_of_curveSetoid ha substSeam_involutive
    (substSeam_substIncl _) (substSeam_substIncl _) h2 with h3 | h3
  · exact absurd ((remainingEquiv l k').injective (hinj h3)).symm h1.1
  · exact hinj (h3.trans (substIncl_subst_pair _ _ _).symm)

/-- The curve through a marked point is closed for the codes exactly when it is for the wiring
diagrams. -/
theorem glueClass_mem_loops_iff (x : ArcCode.GluePlace k l (fun i => Σ j, Fin (k' i j))) :
    D.glueClass (fun i => (E i).arc) x ∈ D.loops (fun i => (E i).arc) ↔
      ∀ z, substCurve D E (placeEquiv k l k' x) z → substSeam z ≠ z := by
  have h1 (y) := D.mem_glueClass_iff (e := fun i => (E i).arc) (fun i => (E i).arc_arc)
    (x := x) (y := y)
  refine (@Finset.mem_filter _ _ (_) _ _).trans ⟨?_, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rintro ⟨-, h⟩ z hz hs
    obtain ⟨y, rfl⟩ := (placeEquiv k l k').surjective z
    rw [← placeEquiv_glueSwap, (placeEquiv k l k').apply_eq_iff_eq,
      ArcCode.glueSwap_eq_self_iff] at hs
    obtain ⟨a, rfl⟩ := hs
    exact h a ((h1 _).2 ((glueSetoid_iff D E _ _).2 hz))
  · exact (@Finset.mem_image _ _ (_) _ _ _).2 ⟨x, Finset.mem_univ _, rfl⟩
  · refine h _ ((glueSetoid_iff D E _ _).1 ((h1 _).1 ha)) ?_
    rw [placeEquiv_remainingIncl, substSeam_substIncl]

/-- A marked point of a hole lies on a closed curve for the wiring diagrams exactly when it does for
the codes. -/
theorem onSubstLoop_iff (i : Fin d) (p : Fin (k i)) :
    BarNatan.PlanarArcCode.OnSubstLoop (wiring D) (fun i => wiring (E i)) i p ↔
      ∃ S ∈ D.loops (fun i => (E i).arc), .inr (.inl ⟨i, p⟩) ∈ S := by
  have he : ∀ i x, (E i).arc ((E i).arc x) = x := fun i => (E i).arc_arc
  refine (glueClass_mem_loops_iff D E (.inr (.inl ⟨i, p⟩))).symm.trans
    ⟨fun h => ⟨_, h, (D.mem_glueClass_iff he).2 (.refl _)⟩, fun ⟨S, hS, h⟩ => ?_⟩
  have h1 : S = D.glueClass (fun i => (E i).arc) (.inr (.inl ⟨i, p⟩)) :=
    Finset.ext fun _ => (D.mem_loop_iff he hS h).trans (D.mem_glueClass_iff he).symm
  exact h1 ▸ hS

/-- There are as many closed curves for the codes as for the wiring diagrams. -/
theorem card_loops : (D.loops fun i => (E i).arc).card =
    Fintype.card (SubstLoop (wiring D) fun i => wiring (E i)) := by
  have h1 (x y) : D.glueClass (fun i => (E i).arc) x = D.glueClass (fun i => (E i).arc) y ↔
      substCurve D E (placeEquiv k l k' x) (placeEquiv k l k' y) := by
    have h2 (x y) := D.mem_glueClass_iff (e := fun i => (E i).arc) (fun i => (E i).arc_arc)
      (x := x) (y := y)
    rw [← glueSetoid_iff]
    refine ⟨fun h => (h2 _ _).1 (h ▸ (h2 _ _).2 (.refl _)), fun h => Finset.ext fun z => ?_⟩
    rw [h2, h2]
    exact ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩
  let f (c : SubstLoop (wiring D) fun i => wiring (E i)) :=
    D.glueClass (fun i => (E i).arc) ((placeEquiv k l k').symm c.1.out)
  have hf : Injective f := fun c c' h => by
    have h2 := (h1 _ _).1 h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    exact Subtype.ext (Quotient.out_equiv_out.1 h2)
  classical
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hf]
  refine congrArg _ (Finset.ext fun S => Iff.trans ?_ Finset.mem_image.symm)
  constructor
  · intro hS
    obtain ⟨x, -, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).1
      ((@Finset.mem_filter _ _ (_) _ _).1 hS).1
    have h2 := (glueClass_mem_loops_iff D E x).1 hS
    refine ⟨⟨Quotient.mk _ (placeEquiv k l k' x), fun z hz => h2 z ?_⟩, Finset.mem_univ _, ?_⟩
    · exact (substCurve D E).symm (Quotient.exact hz)
    · refine (h1 _ _).2 ?_
      rw [Equiv.apply_symm_apply]
      exact Quotient.mk_out _
  · rintro ⟨c, -, rfl⟩
    refine (glueClass_mem_loops_iff D E _).2 fun z hz => c.2 z ?_
    rw [Equiv.apply_symm_apply] at hz
    exact (Quotient.sound ((substCurve D E).symm hz)).trans (Quotient.out_eq _)

/-- The wiring diagram of the composite code `Canon.ArcCode.comp` is the composite
`BarNatan.ArcDiagram.subst` of the wiring diagrams, its holes being numbered in one row. -/
theorem wiring_comp :
    wiring (D.comp E) = ((wiring D).subst fun i => wiring (E i)).reindex finSigmaFinEquiv := by
  refine BarNatan.ArcDiagram.ext (fun x => ?_)
    (congrArg (D.numFreeCircles + ∑ i, (E i).numFreeCircles + ·) (card_loops D E))
  obtain ⟨x, rfl⟩ := (pointEquiv _ l).surjective x
  obtain ⟨a, rfl⟩ := (ArcCode.compPointEquiv k' l).surjective x
  rw [wiring_pair]
  refine (congrArg _ (D.compArc_apply E a)).trans ?_
  rw [← reindexEnd_remainingEquiv, ← reindexEnd_remainingEquiv, remainingEquiv_pathPartner]
  exact congrArg (fun y => reindexEnd finSigmaFinEquiv
    (((wiring D).subst fun i => wiring (E i)).pair y)) (reindexEndSymm_reindexEnd _ _).symm

end Published.Links.PlanarArcDiagram
