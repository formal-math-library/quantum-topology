/-
Isotopies act trivially on the transitive systems of the complexes of families of circles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Fragmentation
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.RestingPaths
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.FreeJoined
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.PointsJoined
import Canon.Lemmas.FurtherProofs.LightFloer.Lasagna.SphereSquare.Position.Isotopy
import Canon.Lemmas.FurtherProofs.LightFloer.Lasagna.SphereSquare.Puncture.Homogeneity

/-!
# Isotopies and transitive systems

Let every diffeomorphism of the surface of a diagram that is isotopic to the identity with the
basepoints at rest carry a transitive system of complexes of families of circles to itself.  Then
its isomorphisms are the identifications of the system.  An isotopy is a composite of isotopies that
move only points of small sets.  There is a vertex whose circles miss such a set, and over a marked
surface the isotopy changes nothing but the marking away from these circles.

## Main definition

* `FurtherProofs.FloerNaturality.SurfaceMotion.IsTrivial`: isotopic to the identity.

## Main results

* `FurtherProofs.FloerNaturality.CircleVertex.exists_notMem`: circles that miss a point.
* `FurtherProofs.FloerNaturality.moveIso_eq_of_transport`: diffeomorphisms that fix the circles.
* `FurtherProofs.FloerNaturality.moveIso_eq_vertexIso`: isotopies act as the identifications.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram}

/-- The diffeomorphism is isotopic to the identity, with the basepoints at rest. -/
def SurfaceMotion.IsTrivial (X : SurfaceMotion E) : Prop :=
  ∃ Φ, IsIsotopyOn univ (range E.w) Φ ∧ Φ 1 = X.map

/-- The end of an isotopy with the basepoints at rest. -/
theorem exists_motion {K : Set E.Surface} {Φ : ℝ → E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
    (hΦ : IsIsotopyOn K (range E.w) Φ) : ∃ X : SurfaceMotion E, X.map = Φ 1 ∧ X.IsTrivial :=
  ⟨⟨Φ 1, FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy Φ hΦ.contMDiff hΦ.apply_zero 1,
    funext fun k => hΦ.eq_of_mem 1 _ (mem_range_self k)⟩, rfl, Φ,
    ⟨hΦ.contMDiff, hΦ.apply_zero, fun _ _ h => (h (mem_univ _)).elim, hΦ.eq_of_mem⟩, rfl⟩

/-- One isotopy after another. -/
theorem SurfaceMotion.IsTrivial.trans {X X' : SurfaceMotion E} (h : X.IsTrivial)
    (h' : X'.IsTrivial) : (X.trans X').IsTrivial := by
  obtain ⟨Φ, hΦ, hX⟩ := h
  obtain ⟨Φ', hΦ', hX'⟩ := h'
  refine ⟨fun t => (Φ t).trans (Φ' t), ⟨hΦ'.contMDiff.comp (contMDiff_fst.prodMk hΦ.contMDiff),
    fun x => ?_, fun _ _ h => (h (mem_univ _)).elim, fun t x hx => ?_⟩, ?_⟩
  · exact (congrArg _ (hΦ.apply_zero x)).trans (hΦ'.apply_zero x)
  · exact (congrArg _ (hΦ.eq_of_mem t x hx)).trans (hΦ'.eq_of_mem t x hx)
  · exact congrArg₂ Diffeomorph.trans hX hX'

variable {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E} [Fact (1 ≤ (3 : ℝ≥0∞))] (hQ : IsSidedClass m S Q)
  (hR : HasReferences m Q a₀ b₀)

include hQ hR in
/-- With a vertex there is one whose circles are a setting for the minus flavour. -/
theorem CircleVertex.exists_minus (v : CircleVertex m f S Q a₀ b₀) :
    ∃ u : CircleVertex m f S Q a₀ b₀, Q .minus ![u.lower, u.upper] {0} {1} := by
  have := hR.choose_spec.1
  obtain ⟨p, ⟨hp, hp'⟩, h⟩ := (hR.choose_spec.2.1.and ((hR.choose_spec.2.2 f v.lower v.lower v.upper
    v.upper v.related_lower v.related_upper).1 v.isSetting)).exists
  have H := (hQ.isSided h.2).choose
  have hs : Q .minus ![p.1, p.2] {0} {1} := hQ.pair h.2 (i := 0) (j := 2) (by decide) (by simp)
    (by simp)
  obtain ⟨t⟩ : Nonempty (CirclePath S (H.isDiagramFamily 0) (H.isDiagramFamily 2)
    (H.crosses 0 2 (by decide)) v.surface) := nonempty_pathDatum _ _
  exact ⟨⟨p.1, p.2, _, _, _, hp, hp', hQ.of_minus hs, v.surface, t⟩, hs⟩

include hQ hR in
/-- There are such vertices whose circles miss a given point. -/
theorem CircleVertex.exists_notMem (v : CircleVertex m f S Q a₀ b₀)
    (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀) (p : E.Surface) :
    ∃ u : CircleVertex m f S Q a₀ b₀, Q .minus ![u.lower, u.upper] {0} {1} ∧
      (∀ i t, u.lower i t ≠ p) ∧ ∀ i t, u.upper i t ≠ p := by
  obtain ⟨u, hu⟩ := v.exists_minus hQ hR
  by_cases hp : p ∈ range E.w
  · obtain ⟨k, rfl⟩ := hp
    exact ⟨u, hu, fun i t h => u.isLower.w_notMem k (mem_iUnion.2 ⟨i, t, h⟩),
      fun i t h => u.isUpper.w_notMem k (mem_iUnion.2 ⟨i, t, h⟩)⟩
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  have hw : IsOpen (range E.w)ᶜ := (finite_range E.w).isClosed.isOpen_compl
  obtain ⟨q, hq, hqm⟩ := (INV.dense_compl_marks'
    (withCircles u.isLower u.isUpper u.crosses)).inter_open_nonempty _ (hw.connectedComponentIn
      (x := p)) ⟨p, mem_connectedComponentIn hp⟩
  obtain ⟨ψ, hψ, hoff, hqp⟩ := Lasagna.exists_isFixingIsotopy_apply_eq' (I := 𝓘(ℝ, ℂ))
    hw.connectedComponentIn isPreconnected_connectedComponentIn
    (fun x _ => BoundarylessManifold.isInteriorPoint) hq (mem_connectedComponentIn hp)
  obtain ⟨X, hX, hX'⟩ := exists_motion (E := E) (K := univ) (Φ := ψ) ⟨hψ.contMDiff, hψ.apply_zero,
    fun _ _ h => (h (mem_univ _)).elim,
    fun t x hx => hoff t x fun h => connectedComponentIn_subset _ _ h hx⟩
  obtain ⟨M, -⟩ := MovedPath.exists_surface_eq (H X hX') (v := u) u.surface
  have key : ∀ x, X.map x = p → x = q := fun x hx => (ψ 1).injective ((hX ▸ hx).trans hqp.symm)
  exact ⟨M.target (H X hX'), (H X hX').setting_pair hu,
    fun i t h => hqm (.inl (.inl (mem_iUnion.2 ⟨i, t, key _ h⟩))),
    fun i t h => hqm (.inl (.inr (mem_iUnion.2 ⟨i, t, key _ h⟩)))⟩

/-- **Diffeomorphisms that fix the circles** of a vertex act as the identifications, when one path
is a path over a marked surface and over the same surface, marked by the diffeomorphism first, and
the identification of the two is the identity of the chains. -/
theorem moveIso_eq_of_transport {X : SurfaceMotion E} (hX : X.Carries m S Q a₀ b₀ S Q a₀ b₀)
    {u : CircleVertex m f S Q a₀ b₀} (hu : Q .minus ![u.lower, u.upper] {0} {1})
    (hl : ∀ i t, X.map (u.lower i t) = u.lower i t) (hu' : ∀ i t, X.map (u.upper i t) = u.upper i t)
    {Y : MarkedSurface E.Surface} {r : CirclePath S u.isLower u.isUpper u.crosses Y}
    {q : CirclePath S u.isLower u.isUpper u.crosses (X.marked Y)} (hqr : q.2.1 = r.2.1) {hk hS hord}
    (htr : ∃ h,
      (transport (D := withCircles u.isLower u.isUpper u.crosses) m f hk hS hord q r).hom =
        VariableComplex.homMk (C := circleComplex m f q) (C' := circleComplex m f r)
          (LinearMap.id (R := ZMod 2) (M := {x : (withCircles u.isLower u.isUpper
            u.crosses).Generator | x.1 ∈ S u.lower u.upper} × f.levels →₀ ZMod 2)) h)
    (v v' : CircleVertex m f S Q a₀ b₀) :
    moveIso hX hQ hR hQ hR v v' = vertexIso hQ hR v v' := by
  obtain ⟨h, htr⟩ := htr
  let u₁ : CircleVertex m f S Q a₀ b₀ := { u with surface := X.marked Y, path := q }
  have h₁ := ((isEdgeRelation_vertexIso hQ hR).transport u₁ r (hk := hk) (hS := hS) (hord := hord)
    hu).trans htr
  have key : ∀ (a b : CircleFamily E) (_ : a = u.lower) (_ : b = u.upper)
      (ha : IsDiagramFamily E a) (hb : IsDiagramFamily E b) (hx : CurveFamily.Crosses a b)
      (ra rb hab), ∃ r' : CirclePath S ha hb hx Y, q.2.1 = r'.2.1 ∧
        ∀ (e : {x : (withCircles u.isLower u.isUpper u.crosses).Generator |
            x.1 ∈ S u.lower u.upper} ≃ {x : (withCircles ha hb hx).Generator | x.1 ∈ S a b})
          (_ : ∀ x, (e x).1.1 = x.1.1) h,
          VariableComplex.homMk (C := circleComplex m f q) (C' := circleComplex m f r')
            (relabel (ZMod 2) f.levels e) h =
              (vertexIso hQ hR u₁ ⟨a, b, ha, hb, hx, ra, rb, hab, Y, r'⟩).hom := by
    rintro _ _ rfl rfl _ _ _ _ _ _
    refine ⟨r, hqr, fun e he h' => ?_⟩
    obtain rfl : e = .refl _ := Equiv.ext fun x => Subtype.ext (Subtype.ext (he x))
    have hid : relabel (ZMod 2) f.levels (.refl {x : (withCircles u.isLower u.isUpper
      u.crosses).Generator | x.1 ∈ S u.lower u.upper}) = LinearMap.id := Finsupp.lmapDomain_id _ _
    refine Eq.trans ?_ h₁.symm
    congr 1
  obtain ⟨r', hr', hiso⟩ := key (X.family u.lower) (X.family u.upper)
    (funext fun i => funext fun t => hl i t) (funext fun i => funext fun t => hu' i t)
    (X.isDiagramFamily u.isLower) (X.isDiagramFamily u.isUpper)
    (X.crosses u.isLower u.isUpper u.crosses) (hX.lower u.related_lower) (hX.upper u.related_upper)
    (hX.setting_pair u.isSetting)
  let M : MovedPath X S u := ⟨Y, r', q, hr'⟩
  have hM : M.iso hX = vertexIso hQ hR M.source (M.target hX) := by
    refine Iso.ext (hiso (hX.equiv u) (fun x => ?_) _)
    obtain ⟨p, hp, hpx⟩ := x.1.2.1
    refine ((congrArg (symmetricHomeomorph X.map) hpx.symm).trans
      (SymFamily.symmetricMap_mk _ p)).trans ((congrArg _ (funext fun k => ?_)).trans hpx)
    obtain ⟨t, ht⟩ := hp k
    exact ht ▸ hl k t
  rw [moveIso_eq hX hQ hR hQ hR v v' M, hM, vertexIso_trans, vertexIso_trans]

include hQ hR in
/-- **Isotopies off the circles** of a vertex act as the identifications. -/
theorem moveIso_eq_of_isIsotopyOn {X : SurfaceMotion E} (hX : X.Carries m S Q a₀ b₀ S Q a₀ b₀)
    {K : Set E.Surface} (hK : IsCompact K)
    {Φ : ℝ → E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} (hΦ : IsIsotopyOn K (range E.w) Φ)
    (hXΦ : X.map = Φ 1) {u : CircleVertex m f S Q a₀ b₀} (hu : Q .minus ![u.lower, u.upper] {0} {1})
    (hl : ∀ i t, u.lower i t ∉ K) (hu' : ∀ i t, u.upper i t ∉ K)
    (v v' : CircleVertex m f S Q a₀ b₀) :
    moveIso hX hQ hR hQ hR v v' = vertexIso hQ hR v v' := by
  have hs := hQ.isSided hu
  have hst := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  obtain ⟨X, hor, hw⟩ := X
  obtain rfl : X = Φ 1 := hXΦ
  obtain ⟨r, q, hqr, htr⟩ := exists_transport_eq_of_isIsotopyOn
    (D := withCircles u.isLower u.isUpper u.crosses) (S := {x | x.1 ∈ S u.lower u.upper}) m f
      hs.choose_spec.one hst.1 hst.2 hK hl hu' hΦ hor u.surface
  exact moveIso_eq_of_transport hQ hR hX hu (fun i t => hΦ.eq_of_notMem 1 _ (hl i t))
    (fun i t => hΦ.eq_of_notMem 1 _ (hu' i t)) hqr htr v v'

/-- **Isotopies act as the identifications** on a transitive system that they carry to itself. -/
theorem moveIso_eq_vertexIso
    (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀) {X : SurfaceMotion E}
    (hX : X.IsTrivial) (v v' : CircleVertex m f S Q a₀ b₀) :
    moveIso (H X hX) hQ hR hQ hR v v' = vertexIso hQ hR v v' := by
  obtain ⟨Φ, hΦ, hX'⟩ := id hX
  choose u hu hl hu' using v.exists_notMem hQ hR H
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real E.Surface
  let O : E.Surface → Set E.Surface := fun p =>
    ((⋃ i, range ((u p).lower i)) ∪ ⋃ i, range ((u p).upper i))ᶜ
  have hO : ∀ p, IsOpen (O p) := fun p => by
    have hc := (withCircles (u p).isLower (u p).isUpper (u p).crosses).isClosed_circles
    exact ((isClosed_iUnion_of_finite fun i => (hc i).1).union
      (isClosed_iUnion_of_finite fun i => (hc i).2)).isOpen_compl
  have hcov : ⋃ p, O p = univ := eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, by
    rintro (h | h) <;> obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exacts [hl p i t ht, hu' p i t ht]⟩
  let C : (E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) → Prop := fun g =>
    ∃ Y : SurfaceMotion E, Y.map = g ∧ ∃ hY : Y.IsTrivial, ∀ v v' : CircleVertex m f S Q a₀ b₀,
      moveIso (H Y hY) hQ hR hQ hR v v' = vertexIso hQ hR v v'
  have hfrag : ∀ p, ∀ K ⊆ O p, IsCompact K → ∀ Ψ, IsIsotopyOn K (range E.w) Ψ → C (Ψ 1) := by
    intro p K hK hKc Ψ hΨ
    obtain ⟨Y, hYΨ, hY⟩ := exists_motion hΨ
    exact ⟨Y, hYΨ, hY, moveIso_eq_of_isIsotopyOn hQ hR (H Y hY) hKc hΨ hYΨ (hu p)
      (fun i t h => hK h (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
      fun i t h => hK h (.inr (mem_iUnion.2 ⟨i, t, rfl⟩))⟩
  have htrans : ∀ g g', C g → C g' → C (g.trans g') := by
    rintro _ _ ⟨Y, rfl, hY, h⟩ ⟨Y', rfl, hY', h'⟩
    refine ⟨Y.trans Y', rfl, hY.trans hY', fun v v' => ?_⟩
    rw [← moveIso_trans (H Y hY) (H Y' hY') hQ hR hQ hR hQ hR v v v', h, h', vertexIso_trans]
  have hrefl : C (.refl _ _ _) := hfrag (E.w m) ∅ (empty_subset _) isCompact_empty
    (fun _ => .refl _ _ _) ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨Y, hYX, hY, h⟩ := isotopy_induction hO hcov hrefl htrans hfrag hΦ
  obtain rfl : Y = X := by
    cases X
    cases Y
    congr 1
    exact hYX.trans hX'
  exact h v v'

end FurtherProofs.FloerNaturality
