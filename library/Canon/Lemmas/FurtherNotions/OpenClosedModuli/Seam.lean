/-
The cohomology of the seam of a composite surface.
-/
import Canon.Lemmas.RefinedNotions.DeterminantSequence.MayerVietorisComposite
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.UnionSplitting
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.OutgoingValues
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.SimplyConnected

/-!
# The cohomology of the seam of a composite surface

The outgoing collars of a surface are where the next surface is sewn to it.  They are annuli around
the `C` outgoing circles and half annuli around the `O` outgoing intervals.  So their cohomology is
`ℤ ^ (C + O)` in degree `0` and `ℤ ^ C` in degree `1`, by values at points and on circles.

## Main definitions

* `FurtherNotions.OpenClosedModuli.seamZero`, `seamOne`: these isomorphisms.
* `FurtherNotions.OpenClosedModuli.openZero`: the isomorphism for the open ends alone.
* `FurtherNotions.OpenClosedModuli.IsCircleOrientation`: the orientation of the circles.

## Main results

* `FurtherNotions.OpenClosedModuli.hasPart_outgoingEnds`
* `FurtherNotions.OpenClosedModuli.exists_seamOrientation`: the orientation of the seam.
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set Topology
open RefinedNotions.DeterminantSequence StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} (X : OpenClosedFamily α β n)

/-- An outgoing collar as a part of the seam. -/
def endPart (k : Fin β.numClosed ⊕ Fin β.numOpen) :
    C(ExtendedSimplex n × collar k, outgoingEnds X) :=
  ⟨fun p => ⟨endMap X k p, mem_outgoingEnds.2 ⟨k, p, rfl⟩⟩, by fun_prop⟩

open FurtherNotions in
/-- The integer cocycles of the outgoing collars extend to the surface. -/
theorem hasPart_outgoingEnds : HasPart (outgoingEnds X) where
  left := .id
  right := (isOpen_outgoingEnds X).isOpenEmbedding_subtypeVal
  mem_range z := .inl ⟨z, rfl⟩
  isOpen := isOpen_empty
  mem_left x := ⟨fun hx => .inr ⟨⟨x, hx⟩, rfl⟩, fun hx => hx.elim False.elim fun ⟨y, hy⟩ =>
    (show y.1 = x from hy) ▸ y.2⟩
  mem_right _ := .rfl
  exists_cocycle c := by
    obtain ⟨e, he⟩ := X.exists_cocycle_outgoing fun k =>
      (relRestrict (endPart X k) (mapsTo_empty _ ∅)).φ₁ c
    refine ⟨⟨e.1, e.2.trans, e.2.homotopic, fun p hp => (hp 0).elim⟩, fun p q hpq => ?_⟩
    obtain ⟨k, hk⟩ := exists_forall_mem_range p fun t => (hpq t).symm ▸ (q t).2
    let r := liftPath (isOpenEmbedding_endMap X k) p hk
    have hr : ∀ t, endMap X k (r t) = p t := apply_liftPath (isOpenEmbedding_endMap X k) p hk
    exact (VanKampen.congr_of_forall_eq e.1 p (r.map (endMap X k).continuous)
      fun t => (hr t).symm).trans ((he k r).trans (VanKampen.congr_of_forall_eq c.1 _ q
        fun t => Subtype.ext ((hr t).trans (hpq t))))

/-- The value of a class of degree `0` at a point. -/
def pointValue {S : Type} [TopologicalSpace S] (x : S) : relativeCohomology ℤ S ℤ ∅ 0 →ₗ[ℤ] ℤ where
  toFun c := (relH0Equiv ∅ c).1.1 x
  map_add' c c' := by simp
  map_smul' r c := by simp

/-- The value of the restriction of a class along a map. -/
theorem pointValue_map {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (f : C(S, T)) (x : S)
    (c : relativeCohomology ℤ T ℤ ∅ 0) :
    pointValue x (relativeCohomology.map ℤ ℤ 0 f (mapsTo_empty f ∅) c) = pointValue (f x) c :=
  congrFun (congrArg Subtype.val (relH0Equiv_map c)) x

/-- A class of degree `0` of a path connected space is determined by its value at a point. -/
theorem bijective_pointValue {S : Type} [TopologicalSpace S] [PathConnectedSpace S] (x : S) :
    Bijective (pointValue x) := by
  constructor
  · refine fun c c' h => (relH0Equiv ∅).injective (Subtype.ext (Subtype.ext (funext fun y => ?_)))
    have p := PathConnectedSpace.somePath x y
    exact (eq_of_relCoboundary_eq_zero (relH0Equiv ∅ c).2 p).trans
      (Eq.trans h (eq_of_relCoboundary_eq_zero (relH0Equiv ∅ c').2 p).symm)
  · intro r
    let g : LinearMap.ker (relCoboundary (∅ : Set S)) := ⟨⟨fun _ => r, fun _ h => h.elim⟩,
      Subtype.ext (funext fun _ => funext fun _ => funext fun _ => sub_self r)⟩
    exact ⟨(relH0Equiv ∅).symm g,
      congrFun (congrArg (fun c => c.1.1) ((relH0Equiv ∅).apply_symm_apply g)) x⟩

/-- The cohomology of the seam is the product of that of the collars. -/
theorem bijective_map_endPart {i : ℕ} (hi : i < 2) :
    Bijective fun (c : relativeCohomology ℤ (outgoingEnds X) ℤ ∅ i) k =>
      relativeCohomology.map ℤ ℤ i (endPart X k) (mapsTo_empty _ ∅) c := by
  let f : C(Σ k : Fin β.numClosed ⊕ Fin β.numOpen, ExtendedSimplex n × collar k, outgoingEnds X) :=
    ⟨fun p => endPart X p.1 p.2, continuous_sigma fun k => (endPart X k).continuous⟩
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap f.continuous ?_ (isOpenMap_sigma.2 fun k =>
      (IsOpenEmbedding.of_comp (endPart X k) (isOpen_outgoingEnds X).isOpenEmbedding_subtypeVal
        (isOpenEmbedding_endMap X k)).isOpenMap)
    rintro ⟨k, p⟩ ⟨l, q⟩ h
    have h' : endMap X k p = endMap X l q := congrArg Subtype.val h
    obtain rfl : k = l := by
      by_contra hkl
      exact endMap_ne X _ _ hkl p q h'
    exact congrArg (Sigma.mk k) ((isOpenEmbedding_endMap X _).injective h')
  have hs : Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨k, p, rfl⟩ := mem_outgoingEnds.1 hq
    exact ⟨⟨k, p⟩, rfl⟩
  have hb := bijective_map_of_isQuis (isQuis_relRestrict (A := ∅) (B := ∅) hf hs
    fun _ => Iff.rfl) i hi
  have h := (bijective_map_sigmaMk i).comp hb
  refine (iff_of_eq (congrArg Bijective (funext fun c => funext fun k => ?_))).1 h
  exact relativeCohomology.map_map ℤ ℤ i f (.sigmaMk k) _ _ c (mapsTo_empty _ _)

/-- A point of an outgoing collar. -/
def seamPoint (k : Fin β.numClosed ⊕ Fin β.numOpen) : outgoingEnds X :=
  ⟨endMap X k (Classical.arbitrary _), mem_outgoingEnds.2 ⟨k, _, rfl⟩⟩

/-- A point of an outgoing open collar. -/
def openPoint (k : Fin β.numOpen) : X.outgoingPart :=
  ⟨X.outgoingMap k (Classical.arbitrary _), (X.mem_outgoingPart _).2 ⟨k, _, rfl⟩⟩

/-- A closed collar as a part of the seam. -/
def circlePart (k : Fin β.numClosed) : C(ClosedCollar β n k, outgoingEnds X) :=
  endPart X (.inl k)

/-- A class of degree `0` of the seam consists of one number for each collar. -/
theorem bijective_seamZero : Bijective fun (c : relativeCohomology ℤ (outgoingEnds X) ℤ ∅ 0) k =>
    pointValue (seamPoint X k) c := by
  have h := (Bijective.piMap fun k => bijective_pointValue (Classical.arbitrary
    (ExtendedSimplex n × collar (k : Fin β.numClosed ⊕ Fin β.numOpen)))).comp
      (bijective_map_endPart X two_pos)
  refine (iff_of_eq (congrArg Bijective (funext fun c => funext fun k => ?_))).1 h
  exact pointValue_map (endPart X k) _ c

/-- A class of degree `0` of the open collars consists of one number for each of them. -/
theorem bijective_openZero : Bijective fun (c : relativeCohomology ℤ X.outgoingPart ℤ ∅ 0) k =>
    pointValue (openPoint X k) c := by
  obtain ⟨e, he⟩ := exists_collarEquiv X.isOpenEmbedding_outgoingMap X.outgoingMap_ne
    X.mem_outgoingPart
  refine (iff_of_eq (congrArg Bijective (funext fun c => funext fun k => ?_))).1 e.bijective
  exact he c k _ _

/-- A class of degree `1` of the seam consists of one number for each circle. -/
theorem bijective_seamOne (b : ExtendedSimplex n) :
    Bijective fun (c : relativeCohomology ℤ (outgoingEnds X) ℤ ∅ 1) k =>
      relativeCohomology.evalLoop ℤ ℤ ∅ ((circlePath k b).map (circlePart X k).continuous) c := by
  have he (c : relativeCohomology ℤ (outgoingEnds X) ℤ ∅ 1) (k : Fin β.numClosed) :
      relativeCohomology.evalLoop ℤ ℤ ∅ ((circlePath k b).map (circlePart X k).continuous) c =
        relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k b)
          (relativeCohomology.map ℤ ℤ 1 (endPart X (.inl k)) (mapsTo_empty _ ∅) c) :=
    (relativeCohomology.evalLoop_map ..).symm
  have h := bijective_map_endPart X one_lt_two
  constructor
  · refine fun c c' hc => h.1 (funext fun k => ?_)
    rcases k with k | k
    · exact (bijective_evalLoop_circlePath k b).1 ((he c k).symm.trans
        ((congrFun hc k).trans (he c' k)))
    · have : SimplyConnectedSpace (ExtendedSimplex n × collar (.inr k : Fin β.numClosed ⊕ _)) :=
        inferInstanceAs (SimplyConnectedSpace (ExtendedSimplex n × halfAnnulus))
      exact (subsingleton_cohomology_one (K := Unit) (a := fun _ => .id _) (fun _ => .id)
        (fun _ _ h => (h rfl).elim) fun x => ⟨(), x, rfl⟩).elim _ _
  · intro r
    choose x hx using fun k => (bijective_evalLoop_circlePath k b).2 (r k)
    obtain ⟨c, hc⟩ := h.2 fun k => k.rec x fun _ => 0
    exact ⟨c, funext fun k => (he c k).trans ((congrArg _ (congrFun hc (.inl k))).trans (hx k))⟩

/-- The classes of degree `0` of the seam are the elements of `ℤ ^ (C + O)`, by their values at
points of the collars. -/
def seamZero : relativeCohomology ℤ (outgoingEnds X) ℤ ∅ 0 ≃ₗ[ℤ]
    (Fin β.numClosed ⊕ Fin β.numOpen → ℤ) :=
  .ofBijective (LinearMap.pi fun k => pointValue (seamPoint X k)) (bijective_seamZero X)

/-- The classes of degree `0` of the outgoing open collars are the elements of `ℤ ^ O`. -/
def openZero : relativeCohomology ℤ X.outgoingPart ℤ ∅ 0 ≃ₗ[ℤ] (Fin β.numOpen → ℤ) :=
  .ofBijective (LinearMap.pi fun k => pointValue (openPoint X k)) (bijective_openZero X)

/-- The classes of degree `1` of the seam are the elements of `ℤ ^ C`, by their values on the
anticlockwise circles `circlePath`.  The collars leave the surface as `|z|` grows, so these circles
have the orientation of its boundary. -/
def seamOne : relativeCohomology ℤ (outgoingEnds X) ℤ ∅ 1 ≃ₗ[ℤ] (Fin β.numClosed → ℤ) :=
  .ofBijective (LinearMap.pi fun k => relativeCohomology.evalLoop ℤ ℤ ∅
    ((circlePath k (Classical.arbitrary (ExtendedSimplex n))).map (circlePart X k).continuous))
      (bijective_seamOne X _)

/-- The seam consists of the closed collars and the open ones. -/
theorem exists_isPairGluing_ends : ∃ (p : C(Σ k, ClosedCollar β n k, outgoingEnds X))
    (q : C(X.outgoingPart, outgoingEnds X)), (∀ x, (p x).1 = circleMap X x) ∧ (∀ x, (q x).1 = x.1) ∧
      IsPairGluing (∅ : Set (Σ k, ClosedCollar β n k)) (∅ : Set X.outgoingPart)
        (∅ : Set (outgoingEnds X)) p q := by
  have h := isPairGluing_circleMap X
  have ho := (isOpen_outgoingEnds X).isOpenEmbedding_subtypeVal
  have hm (x) : circleMap X x ∈ outgoingEnds X := (h.mem_left _).2 (.inr ⟨x, rfl⟩)
  have hm' {x} (hx : x ∈ X.outgoingPart) : x ∈ outgoingEnds X := (h.mem_left _).2 (.inl hx)
  let p : C(Σ k, ClosedCollar β n k, outgoingEnds X) :=
    ⟨fun x => ⟨_, hm x⟩, (circleMap X).continuous.subtype_mk _⟩
  let q : C(X.outgoingPart, outgoingEnds X) :=
    ⟨fun x => ⟨_, hm' x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hne (x y) : p x ≠ q y := fun hxy => (h.mem_right x).2 (by
    rw [show circleMap X x = y.1 from congrArg Subtype.val hxy]
    exact y.2)
  refine ⟨p, q, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, isOpen_empty, fun x => ?_, fun _ => .rfl,
    fun c => ⟨0, fun p q hpq => (hne _ _ (hpq 0)).elim⟩⟩
  · exact .of_comp _ ho h.right
  · exact .of_comp _ ho h.isOpen.isOpenEmbedding_subtypeVal
  · rintro ⟨z, hz⟩
    rcases (h.mem_left z).1 hz with hz' | ⟨x, rfl⟩
    · exact .inr ⟨⟨z, hz'⟩, rfl⟩
    · exact .inl ⟨x, rfl⟩
  · exact ⟨False.elim, fun hx => hx.elim id fun ⟨y, hy⟩ => hne x y hy.symm⟩

theorem pointValue_unitClass {S : Type} [TopologicalSpace S] (x : S) :
    pointValue x (relativeCohomology.unitClass ℤ rfl) = 1 := rfl

variable (β n) in
/-- Bases of the groups of the closed collars, by values at points and on circles. -/
theorem exists_circleBases : ∃ (x : Basis (Fin β.numClosed) ℤ
      (relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 0))
    (y : Basis (Fin β.numClosed) ℤ (relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 1)),
    (∀ k, AreDual (x k) (y k)) ∧
    (∀ c k u, x.equivFun c k = pointValue ⟨k, u⟩ c) ∧
    ∀ c k b, y.equivFun c k = relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k b)
      (restrictCollar 1 k c) := by
  choose f hf using fun k : Fin β.numClosed => exists_collarValue (n := n) k
  let b : ExtendedSimplex n := Classical.arbitrary _
  let e : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 0 ≃ₗ[ℤ] (Fin β.numClosed → ℤ) :=
    .ofBijective (LinearMap.pi fun k => (f k).toLinearMap ∘ₗ restrictCollar 0 k)
      ((Bijective.piMap fun k => (f k).bijective).comp (bijective_map_sigmaMk 0))
  let g : relativeCohomology ℤ (Σ k, ClosedCollar β n k) ℤ ∅ 1 ≃ₗ[ℤ] (Fin β.numClosed → ℤ) :=
    .ofBijective (LinearMap.pi fun k =>
        relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k b) ∘ₗ restrictCollar 1 k)
      ((Bijective.piMap fun k => bijective_evalLoop_circlePath k b).comp (bijective_map_sigmaMk 1))
  have hg (c k p) : g c k = relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k p)
      (restrictCollar 1 k c) := LinearMap.congr_fun (evalLoop_circlePath_eq k b p) _
  refine ⟨.ofEquivFun e, .ofEquivFun g, fun k l p => (hf l _ _).2 ?_, fun c k u => ?_,
    fun c k p => ?_⟩
  · rw [← hg]
    change e _ l = g _ l
    simp
  · have hc := congrArg (pointValue u) ((hf k (restrictCollar 0 k c) _).2 rfl)
    rw [pointValue_map, map_smul, pointValue_unitClass, smul_eq_mul, mul_one] at hc
    rw [Basis.equivFun_ofEquivFun]
    exact hc.symm
  · rw [Basis.equivFun_ofEquivFun, hg]

/-- The value of a class of the seam on a circle is that of its restriction to the circles. -/
theorem evalLoop_circlePart {p : C(Σ k, ClosedCollar β n k, outgoingEnds X)}
    (hp : ∀ x, (p x).1 = circleMap X x) (hp' : MapsTo p ∅ ∅)
    (c : relativeCohomology ℤ (outgoingEnds X) ℤ ∅ 1) (k : Fin β.numClosed)
    (b : ExtendedSimplex n) :
    relativeCohomology.evalLoop ℤ ℤ ∅ ((circlePath k b).map (circlePart X k).continuous) c =
      relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k b)
        (restrictCollar 1 k (relativeCohomology.map ℤ ℤ 1 p hp' c)) := by
  have e : circlePart X k = p.comp (.sigmaMk k) :=
    ContinuousMap.ext fun u => Subtype.ext (hp ⟨k, u⟩).symm
  refine (relativeCohomology.evalLoop_map (circlePart X k) (mapsTo_empty _ ∅) _ c).symm.trans ?_
  refine congrArg _ (Eq.trans ?_ (relativeCohomology.map_map ℤ ℤ 1 p (.sigmaMk k) hp'
    (mapsTo_empty _ ∅) c (mapsTo_empty _ ∅)).symm)
  exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 1 _ _ e) c

/-- The orientation `κ` of the closed collars is that of the circles: it has the value `1` at dual
bases. -/
def IsCircleOrientation (κ : Orient (∅ : Set (Σ k, ClosedCollar β n k))) : Prop :=
  ∀ (m : ℕ) (x : Basis (Fin m) ℤ _) (y : Basis (Fin m) ℤ _), (∀ i, AreDual (x i) (y i)) →
    κ.toPair.1 m m x y = 1

variable {X}

/-- The orientation of the seam, in terms of that of the open ends. -/
theorem exists_seamOrientation {P : Orient (outgoingEnds X)}
    {κ : Orient (∅ : Set (Σ k, ClosedCollar β n k))} {P' : Orient X.outgoingPart}
    {ω : Orient (∅ : Set X.outgoingPart)} {σ : Orient (∅ : Set (ExtendedSimplex n × X.carrier))}
    (hκ : IsCircleOrientation κ)
    (hP : IsProduct (isPairGluing_circleMap X).extension
      (relRestrict (circleMap X) (isPairGluing_circleMap X).mapsTo_right) P.toLine κ.toLine
        P'.toLine)
    (hσ : IsProduct (hasPart_outgoingPart X).extension
      (relRestrict ((ContinuousMap.id _).restrict X.outgoingPart)
        (hasPart_outgoingPart X).mapsTo_right) P'.toLine ω.toLine σ.toLine) :
    ∃ α : Orient (∅ : Set (outgoingEnds X)),
      IsProduct (hasPart_outgoingEnds X).extension
        (relRestrict ((ContinuousMap.id _).restrict (outgoingEnds X))
          (hasPart_outgoingEnds X).mapsTo_right) P.toLine α.toLine σ.toLine ∧
      α.toPair.1 _ _ ((Basis.ofEquivFun (seamZero X)).reindex finSumFinEquiv)
          (.ofEquivFun (seamOne X)) =
        (-1) ^ (β.numClosed * β.numOpen) *
          ω.toPair.1 _ 0 (.ofEquivFun (openZero X)) (.empty _) := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_isPairGluing_ends X
  have hd (x y) : p x ≠ q y := fun hxy => (h.mem_left x).2 (.inr ⟨y, hxy.symm⟩)
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_circleBases (β := β) n
  obtain ⟨α, hα⟩ := Orientation.exists_isProduct h.isShortExact κ ω
  refine ⟨α, (isPairGluing_circleMap X).assoc (hasPart_outgoingPart X) h (hasPart_outgoingEnds X)
    hp hq hP hσ hα, ?_⟩
  have h₀ : h.joinBasis hd two_pos x (.ofEquivFun (openZero X)) =
      (Basis.ofEquivFun (seamZero X)).reindex finSumFinEquiv := by
    have hl (c k) : seamZero X c (.inl k) =
        x.equivFun (relativeCohomology.map ℤ ℤ 0 p (h.symm hd).mapsTo_right c) k := by
      rw [hx _ k (Classical.arbitrary _), pointValue_map]
      exact congrArg (pointValue · c) (Subtype.ext (hp ⟨k, Classical.arbitrary _⟩).symm)
    have hr (c k) : seamZero X c (.inr k) =
        openZero X (relativeCohomology.map ℤ ℤ 0 q h.mapsTo_right c) k :=
      (congrArg (pointValue · c) (Subtype.ext (hq (openPoint X k)).symm)).trans
        (pointValue_map q _ c).symm
    refine Basis.eq_of_apply_eq fun i => (seamZero X).injective ?_
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    have hi := h.restrictParts_joinBasis hd two_pos x (.ofEquivFun (openZero X)) i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.coe_ofEquivFun,
      LinearEquiv.apply_symm_apply]
    funext k
    rcases k with k | k
    · rw [hl]
      refine (congrArg (fun c => x.equivFun c.1 k) hi).trans ?_
      rcases i with i | i <;> simp [Pi.single_apply, eq_comm]
    · rw [hr]
      refine (congrArg (fun c => openZero X c.2 k) hi).trans ?_
      rcases i with i | i <;> simp [Pi.single_apply, eq_comm]
  have h₁ : h.joinBasis (q := 0) hd one_lt_two y (.empty _) = Basis.ofEquivFun (seamOne X) := by
    refine Basis.eq_of_apply_eq fun (i : Fin β.numClosed) =>
      (seamOne X).injective (funext fun k => ?_)
    have hi := h.restrictParts_joinBasis (q := 0) hd one_lt_two y (.empty _) (.inl i)
    rw [Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    have hl (c) : seamOne X c k =
        y.equivFun (relativeCohomology.map ℤ ℤ 1 p (h.symm hd).mapsTo_right c) k := by
      rw [hy _ k (Classical.arbitrary _)]
      exact evalLoop_circlePart X hp _ c k _
    rw [hl]
    refine (congrArg (fun c => y.equivFun c.1 k) hi).trans ?_
    simp [Pi.single_apply, eq_comm]
  rw [← h₀, ← h₁]
  have ra : Res (relCoboundary (∅ : Set (Σ k, ClosedCollar β n k))) := basesRes x y
  have rb : Res (relCoboundary (∅ : Set X.outgoingPart)) :=
    basesRes (n := 0) (.ofEquivFun (openZero X)) (.empty _)
  have rc : Res (relCoboundary (∅ : Set (outgoingEnds X))) := basesRes
    (h.joinBasis hd two_pos x (.ofEquivFun (openZero X)))
      (h.joinBasis (q := 0) hd one_lt_two y (.empty _))
  have key := h.apply_eq_of_isGlued ra rb rc (h.isGlued_toPair_iff.2 hα)
    (h.isAdapted_joinBasis (e := 0) hd x y (.ofEquivFun (openZero X)) (.empty _))
  refine key.trans ?_
  have h₂ := κ.toPair.apply_reindex rfl (zero_add β.numClosed).symm x y
  have h₃ := ω.toPair.apply_reindex (zero_add β.numOpen).symm (n := 0) rfl
    (.ofEquivFun (openZero X)) (.empty _)
  rw [finCongr_refl, Basis.reindex_refl] at h₂ h₃
  rw [h₂, h₃, hκ _ _ _ hxy, mul_one, add_zero]

end FurtherNotions.OpenClosedModuli
