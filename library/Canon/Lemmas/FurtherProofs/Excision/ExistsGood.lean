/-
Good data of an excision cobordism with other perturbations on the ends.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismLifts
import Canon.Lemmas.FurtherProofs.Excision.CobordismWindows
import Canon.Lemmas.FurtherProofs.Excision.ExistsEquation
import Canon.Lemmas.FurtherProofs.Excision.GoodCobordism
import Canon.Lemmas.FurtherProofs.Excision.NonSeparatingTori
import Canon.Lemmas.FurtherProofs.Excision.OddSurfaces
import Canon.Lemmas.FurtherProofs.Excision.OrbitClasses
import Canon.Lemmas.FurtherProofs.Excision.ReducibleConnections
import Canon.Lemmas.FurtherProofs.Excision.RegularSlices
import Canon.Lemmas.FurtherProofs.Excision.StandardTopology
import Canon.Lemmas.FurtherProofs.Excision.TwistedSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Irreducible
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OddSurface
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StrataPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwinSigns
import Canon.Lemmas.FurtherProofs.Orbifold.RegularStratum
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Window.SeveralComponents

/-!
# Good data of an excision cobordism

The data of the cobordism of an excision become good with additional perturbations on the ends.
They are cylinder functions of twin traces over a part of the manifolds of the ends off some of the
tori, so they descend to the quotients by the duals of the tori.

## Main definition

* `FarTopology.Excision.CobordismData.withTerms`: the data with other perturbations on the ends.

## Main result

* `FarTopology.Excision.CobordismData.exists_isGood_withTerms`
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace InstantonWeb
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

section Strata

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)
  {A : BifoldAtlas 4 (𝓡 4) S.W S.surface}

/-- Each set which is open and closed in the strata contains a line of the first piece. -/
private theorem exists_forall_body_mem {Z : Set (Bifold A)}
    (hZ : IsClopenOnStrata 𝓘(ℝ, Coord 4) Z) (h : Z.Nonempty) :
    ∃ y ∉ D.tori, ∀ t, S.body (t, y) ∈ (Z : Set S.W) := by
  have key {t y} (hy : y ∉ D.tori) (h : S.body (t, y) ∈ (Z : Set S.W)) (s : ℝ) :
      S.body (s, y) ∈ (Z : Set S.W) :=
    (BifoldAtlas.mem_iff_of_chart hZ S.firstPart (B := X.link)
      (fun q hq => body_mem_surface_iff S hq.2) isPreconnected_univ (fun s _ => ⟨trivial, hy⟩)
        (mem_univ t) (mem_univ s)).1 h
  obtain ⟨m, hm⟩ := h
  rcases S.cover.superset (mem_univ (m : S.W)) with ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨⟨θ, z⟩, rfl⟩
  · exact ⟨y, hy, key hy hm⟩
  · -- the points of the neck are regular
    have h1 : IsLocallyConstant fun w : ℂ => S.neck (θ, w) ∈ (Z : Set S.W) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun w => by
        have h2 := (hZ (S.neck (θ, w))).eventually_mem_iff
          ((lift_mem_regular_iff_notMem _).2 (neck_notMem_surface S (θ, w)))
        have h3 : Continuous fun w : ℂ => S.neck (θ, w) :=
          S.isLocalDiffeomorph_neck.contMDiff.continuous.comp (Continuous.prodMk_right θ)
        exact (h3.continuousAt.eventually h2).mono fun _ h => propext h
    have h2 : ((⟨1, 1⟩ : ℂ) ^ 2).im ≠ 0 := by norm_num [sq]
    have h3 := (h1.apply_eq_of_preconnectedSpace z ⟨1, 1⟩).mp hm
    rw [S.neck_eq θ _ h2] at h3
    exact ⟨_, D.isCollarPair.notMem_coreTori _ θ h2, key (D.isCollarPair.notMem_coreTori _ θ h2) h3⟩

end Strata

section Region

open RegularPart

/-- Gauge transformations over a larger set are symmetries, too. -/
private theorem isSymmetryGroup_innerOver {N : SliceDatum (𝓡 3)} {O O' : Set N.Slice}
    (h : N.IsSymmetryGroup (N.bundle.innerOver O)) (hO : O ⊆ O') :
    N.IsSymmetryGroup (N.bundle.innerOver O') :=
  ⟨fun _ hu => hu.1, QuaternionBundle.innerAutomorphisms_le_innerOver _ _, fun hc hu =>
    h.isFreeSymmetry hc ⟨hu.1, hu.2.imp fun _ hv x hx => hv x (hO hx)⟩⟩

/-- A regular slice with a region where twin traces act.  Connections which are reducible over the
region have automorphisms which are symmetries of the slice. -/
private structure TwinRegion (N : SliceDatum (𝓡 3)) where
  isNearlyDouble : IsNearlyDouble (𝓡 3) N.Slice
  isSmoothTerm : N.term.IsSmoothTerm
  isLocal : N.term.IsLocal
  isRegular : N.term.IsRegular
  nonempty_class : Nonempty N.CriticalClass
  isRegularTo (l x) : (N.component l).perturbation.problem.IsRegularTo
    {z | z.2 ∈ (N.component l).cylinder.withLimits x} 2
  /-- The part where the bundle is trivial. -/
  part : Opens (RegularPart (𝓡 3) N.Slice)
  orientation : Manifold.Orientation (𝓡 3) part
  frame : OrientedFrame orientation
  trivialization : N.bundle.Trivialization frame
  region : Set N.Slice
  /-- The set over which the symmetries are gauge transformations. -/
  outside : Set N.Slice
  /-- The signs by which the trivialisation and the bundle of the slice differ. -/
  sign : (ℝ → part) → ℝ
  isSign : IsSign {y : part | y.1.1 ∈ region} sign
  isFull : IsFull part
  exists_ne (x) : ∃ y ∈ connectedComponent x, ∀ z : part, z.1.1 ≠ y
  isOpen : IsOpen region
  isPreconnected (x) : IsPreconnected (region ∩ connectedComponent x)
  nonempty (x) : (region ∩ connectedComponent x).Nonempty
  isIrreducibleOver (l a) : (0 : SliceTerm (N.component l).bundle).IsCritical a →
    (N.component l).bundle.IsIrreducibleOver {y | N.inclusion l y ∈ region} a
  isSymmetryGroup : N.IsSymmetryGroup (N.bundle.innerOver outside)
  subset : region ⊆ outside
  exists_carry_eq (a) : N.bundle.IsConnection a → ∀ x,
    ¬N.bundle.IsIrreducibleOver (region ∩ connectedComponent x) a →
      ∃ u ∈ N.bundle.innerOver outside, u x ≠ 1 ∧
        ∃ c, ∃ h : N.bundle.IsTurn N.bundle u c, h.carry a = a

variable {X X' : TwistedLink} {D : TorusExcision X X'}

/-- **Connections which are flat over a component** are irreducible there off tori which do not
separate it. -/
private theorem isIrreducibleOver_inter (h : D.IsNonIntegralAway)
    (p : PositiveAtlas X.orientation X.link) (hp : ∀ i, Convex ℝ (p.atlas.domain i))
    (g : BifoldMetric p.atlas) (c : MarkedConnection p.atlas univ X.curve) {T : Set X.Y}
    (hT : T ⊆ D.tori) (hTc : IsClosed T) {x : X.Y} (hx : IsPreconnected (connectedComponent x \ T))
    {a : X.Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g p.isOriented hp c.isConnection).IsConnection a)
    (h0 : ∀ y ∈ connectedComponent x, ∀ i j,
      (quaternionBundle g p.isOriented hp c.isConnection).curvature a i j y = 0) :
    (quaternionBundle g p.isOriented hp c.isConnection).IsIrreducibleOver
      ((X.link ∪ X.curve ∪ T)ᶜ ∩ connectedComponent x) a := by
  have hd := isSlight_of_isLinkLocus p.atlas X.isLinkLocus
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.Y
  obtain ⟨U, hUD, -, -, S, hSU, hS⟩ := h.exists_surface x
  refine fun f hf y hy => eq_zero_of_odd g p.isOriented hp X.isClosed_link hd
    (isOpen_connectedComponent.sdiff hTc) hx (fun z hz => ⟨(hUD (hSU hz)).1, fun h =>
      (hUD (hSU hz)).2 (hT h)⟩) ha (fun y hy => h0 y hy.1) hS (fun z hz => hf z ?_) ?_
  · exact ⟨fun h => h.elim hz.2 hz.1.2, hz.1.1⟩
  · exact ⟨⟨hy.2, fun h => hy.1 (.inr h)⟩, fun h => hy.1 (.inl h)⟩

variable {a : TwistedFloerData X (dualClasses D.tori)} (hA : ∀ i, Convex ℝ (a.atlas.domain i))
  (c : MarkedConnection a.atlas univ X.curve)

/-- **Twin traces off a surface** are functions of perturbations which descend to the quotient by
its dual classes. -/
private theorem exists_perturbation [MeasurableSpace X.Y] [BorelSpace X.Y] {T : Set X.Y}
    (hT : IsClosed T) {U : Opens (RegularPart (𝓡 3) (Bifold a.atlas))}
    {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
    (V : (quaternionBundle a.metric a.bifold.isOriented hA c.isConnection).Trivialization e) :
    ∃ χ hχ, ∀ π : List (ℝ × TwinData {y : U | y.1.1 ∈ ((X.link ∪ X.curve ∪ T)ᶜ : Set X.Y)}),
      ∃ ρ : InstantonWeb.Perturbation a.atlas univ X.curve,
        IsInvariantPerturbation (dualClasses T) ρ ∧
          ∃ R : SliceTerm (quaternionBundle a.metric a.bifold.isOriented hA c.isConnection),
            TwinBundle.IsTerm ⟨_, V, χ, hχ⟩ π R ∧
              IsTermOf a.metric a.bifold.isOriented hA ρ c.spin c.isConnection R := by
  have hR (z : U) (hz : z.1.1 ∈ ((X.link ∪ X.curve ∪ T)ᶜ : Set X.Y)) :
      ((toRegular a.atlas).symm z.1 : X.Y) ∈ univ \ X.curve :=
    ⟨trivial, fun h => hz (.inl (.inr h))⟩
  obtain ⟨χ, hχ, h⟩ := exists_isSign a.metric a.bifold.isOriented hA c.isConnection c.spin V
    (R := {y : U | y.1.1 ∈ ((X.link ∪ X.curve ∪ T)ᶜ : Set X.Y)}) hR
  refine ⟨χ, hχ, fun π => ⟨π.map fun t => (4 * t.1, t.2.datum a.metric a.bifold.isOriented hA hR),
    isInvariantPerturbation_dualClasses hT fun t ht j hj τ y hy hyT => ?_, ?_⟩⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    obtain ⟨⟨l, i⟩, rfl⟩ := t.2.pair.surjective j
    obtain rfl : i = 1 := by simpa [TwinData.datum] using hj
    exact t.2.mem_q l τ y hy (.inr hyT)
  · obtain ⟨R, hR'⟩ := TwinBundle.exists_isTerm ⟨_, V, χ, hχ⟩ π
    refine ⟨R, hR', fun B hB => ?_⟩
    have h1 := isTermOf_smul a.metric a.bifold.isOriented hA
      (π.map fun t => (4 * t.1, t.2.datum a.metric a.bifold.isOriented hA hR)) c.spin c.isConnection
      (Q := (4 : ℝ) • R) (fun b hb => ?_) B hB
    · refine Eq.trans ?_ h1
      show _ = (1 / 4 : ℝ) • (4 : ℝ) • _
      rw [smul_smul, one_div_mul_cancel four_ne_zero, one_smul]
    · refine (SliceTerm.smul_function _ _ _).trans ((congrArg _ (hR'.function_eq hb)).trans ?_)
      show 4 * (π.map fun t => t.1 * t.2.eval e χ (V.connection b)).sum =
        ((π.map fun t => (4 * t.1, t.2.datum a.metric a.bifold.isOriented hA hR)).map fun t =>
          t.1 * t.2.eval c.spin (c.form + ofForm a.metric hA c.bundle b)).sum
      rw [List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      simp only [Function.comp_apply, h t.2 b hb, mul_assoc]

variable [Nonempty X.Y]

/-- **Twin traces off the tori** are perturbations which descend to the quotient by the duals. -/
private theorem exists_twinRegion (h : D.IsNonIntegralAway)
    (hc : c.form ∈ criticalForms a.metric a.perturbation c.spin) :
    ∃ S : SliceTerm (a.bundleSlice hA c).quaternions, TwistedFloerData.IsTerm S ∧
      ∃ r : TwinRegion ((a.bundleSlice hA c).datum S),
        ∀ π : List (ℝ × TwinData {y : r.part | y.1.1 ∈ r.region}),
          ∃ ρ : InstantonWeb.Perturbation a.atlas univ X.curve,
            IsInvariantPerturbation (dualClasses D.tori) ρ ∧
              ∃ R : SliceTerm ((a.bundleSlice hA c).datum S).bundle,
                TwinBundle.IsTerm ⟨_, r.trivialization, r.sign, r.isSign⟩ π R ∧
                  (a.bundleSlice hA c).IsTermOf R (ρ.gradient a.metric c.spin) := by
  obtain ⟨S, hS, hs, hl, hr, hN⟩ := a.exists_isTerm hA c
  have h0 : Nonempty ((a.bundleSlice hA c).datum S).CriticalClass :=
    ⟨⟦⟨_, (isCritical_toForm_iff _ _ _ _ hS c.isConnection).2 hc⟩⟧⟩
  let : MeasurableSpace X.Y := borel X.Y
  have : BorelSpace X.Y := ⟨rfl⟩
  have : Nonempty (Bifold a.atlas) := ‹Nonempty X.Y›
  have : Finite (ConnectedComponents X.Y) :=
    inferInstanceAs (Finite (ConnectedComponents ((a.bundleSlice hA c).datum S).Slice))
  obtain ⟨J, hJ, hJD⟩ := D.exists_dualClasses_eq
  set T : Set X.Y := ⋃ k ∈ J, range fun p => D.collar k (p, 0) with hT
  have hTD : T ⊆ D.tori := iUnion₂_subset fun k _ =>
    subset_iUnion (fun k => range fun p => D.collar k (p, 0)) k
  have hTc : IsClosed T := (toFinite J).isClosed_biUnion fun k _ => (isCompact_range
    ((D.isCollarPair.1 k).1.continuous.comp (Continuous.prodMk_left 0))).isClosed
  have hK : IsClosed (X.link ∪ X.curve) := X.isClosed_link.union X.isLinkLocus.1
  have hd := isSlight_of_isLinkLocus a.atlas X.isLinkLocus
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.Y
  have hO (x : X.Y) : IsOpen (connectedComponent x \ T) := isOpen_connectedComponent.sdiff hTc
  have hne (x : X.Y) : (connectedComponent x \ T).Nonempty := by
    obtain ⟨U, hU, -, hU', -⟩ := h.exists_surface x
    exact hU'.nonempty.mono fun y hy => ⟨(hU hy).1, fun h => (hU hy).2 (hTD h)⟩
  have hR (x : X.Y) : (X.link ∪ X.curve ∪ T)ᶜ ∩ connectedComponent x =
      (connectedComponent x \ T) ∩ (X.link ∪ X.curve)ᶜ := by
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_union, Set.mem_sdiff]
    tauto
  obtain ⟨U, o, e, hU, hU', hV⟩ := exists_trivialization_notMem
    (isSlight_compl_regular a.atlas) (finite_range fun x : ConnectedComponents X.Y => x.out)
      fun _ : Unit => (a.bundleSlice hA c).quaternions
  obtain ⟨χ, hχ, hχ'⟩ := exists_perturbation hA c hTc (hV ()).some
  rw [hJD] at hχ'
  have h1 := SliceDatum.isIrreducibleOver_component (N := (a.bundleSlice hA c).datum S)
    (R := ((X.link ∪ X.curve ∪ T)ᶜ : Set X.Y)) fun b hb x =>
      isIrreducibleOver_inter h a.bifold hA a.metric c hTD hTc (hJ x) hb
  have h2 := isSymmetryGroup_innerOver hS.isSymmetryGroup (O' := (Tᶜ : Set X.Y))
    (compl_subset_compl.2 hTD)
  refine ⟨S, hS, {
    isNearlyDouble := ⟨isSharp a.atlas, fun y =>
      (hasOrder_two_iff.2 a.field.isLocallyDouble y).of_dvd (by norm_num), ∅, finite_empty,
        fun y _ => a.field.isLocallyDouble y⟩
    isSmoothTerm := hs
    isLocal := hl
    isRegular := hr
    nonempty_class := h0
    isRegularTo := hN h0
    part := U
    orientation := o
    frame := e
    trivialization := (hV ()).some
    region := ((X.link ∪ X.curve ∪ T)ᶜ : Set X.Y)
    outside := (Tᶜ : Set X.Y)
    sign := χ
    isSign := hχ
    isFull := hU
    exists_ne := fun (x : X.Y) => ⟨(x : ConnectedComponents X.Y).out,
      ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _), fun z hz => hU' z ⟨_, hz.symm⟩⟩
    isOpen := (hK.union hTc).isOpen_compl
    isPreconnected := fun (x : X.Y) => (hR x).symm ▸
      isPreconnected_of_isSlight (X := Bifold a.atlas) hd (hO x) (hJ x)
    nonempty := fun (x : X.Y) => (hR x).symm ▸
      (dense_of_isSlight (X := Bifold a.atlas) hd).inter_open_nonempty _ (hO x) (hne x)
    isIrreducibleOver := fun l _ hb => h1 l hb
    isSymmetryGroup := h2
    subset := fun y hy h => hy (.inr h)
    exists_carry_eq := fun b hb x h => D.exists_carry_eq a.bifold hA a.metric c hT (hJ x) hb h },
      hχ'⟩

end Region

namespace CobordismData

attribute [local instance] borel

variable {X X' : TwistedLink} {D : TorusExcision X X'} {a : TwistedFloerData X (dualClasses D.tori)}
  {a' : TwistedFloerData X' (dualClasses D.symm.tori)} {S : D.StandardCobordism}

/-- The data of a cobordism with other terms on its ends. -/
def withTerms (E : CobordismData a a' S.left S.right S.surface S.curve (dualClasses S.slices))
    (l : EndTerm a.atlas X.curve) (r : EndTerm a'.atlas X'.curve)
    (hl : IsInvariantPerturbation (dualClasses D.tori) l.auxiliary)
    (hr : IsInvariantPerturbation (dualClasses D.symm.tori) r.auxiliary) :
    CobordismData a a' S.left S.right S.surface S.curve (dualClasses S.slices) :=
  { E with
    leftTerm := l
    rightTerm := r
    isInvariant_left := hl
    isInvariant_right := hr }

/-- The perturbation `ρ` in a window at the beginning of an end. -/
private def windowTerm {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K} {φ b : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (h : ∀ t ≤ (3 / 4 : ℝ), φ t = 0 ∧ b t = 0)
    (h' : ∀ t, (3 / 2 : ℝ) ≤ t → φ t = 1 ∧ b t = 0) (ρ : InstantonWeb.Perturbation A univ w) :
    EndTerm A w where
  cutoff t := φ (t + 1 / 2)
  bump t := b (t + 1 / 2)
  auxiliary := ρ
  contDiff := ⟨hφ.comp (by fun_prop), hb.comp (by fun_prop)⟩
  cutoff_near := ⟨1 / 4, by norm_num, fun s hs => (h _ (by linarith)).1⟩
  bump_near s hs := (h _ (by linarith)).2
  far s hs := h' _ (by linarith)

local instance : BorelSpace S.W := ⟨rfl⟩

section Window

variable [Nonempty X.Y] [Nonempty X'.Y]
  {E : CobordismData a a' S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection a'.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ S.curve} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (a'.bundleSlice E.convex_right β).quaternions} {δ : ℝ}

/-- **Windows at the ends** make the equation over the orbifold regular. -/
private theorem exists_isRegularTo (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ)
    (r : ∀ k, TwinRegion ((E.slices α β k).datum (sliceTerms Q Q' k))) :
    ∃ (φ b : ℝ → ℝ) (π : ∀ k, List (ℝ × TwinData {y : (r k).part | y.1.1 ∈ (r k).region})),
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ b ∧ (∀ t ≤ (3 / 4 : ℝ), φ t = 0 ∧ b t = 0) ∧
        (∀ t, (3 / 2 : ℝ) ≤ t → φ t = 1 ∧ b t = 0) ∧
          ∀ S : ∀ k, SliceTerm ((E.slices α β k).datum (sliceTerms Q Q' k)).bundle,
            (∀ k, TwinBundle.IsTerm ⟨_, (r k).trivialization, (r k).sign, (r k).isSign⟩ (π k)
              (S k)) → ∀ P : Family m.bundle Unit, m.ends.HasWindow φ b S P →
                ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m.ends.withLimits x} 1 := by
  have := fun k => (r k).isNearlyDouble
  have : SigmaCompactSpace (Bifold E.atlas) := inferInstanceAs (SigmaCompactSpace S.W)
  refine exists_isRegularTo_of_innerOver (fun k => (r k).isRegular) (fun k => (r k).nonempty_class)
    (fun k => (r k).isSmoothTerm) (fun k => (r k).isLocal) (fun k => (r k).isRegularTo)
    (fun Z hZ h => ?_) (isSharp E.atlas) (E.complexField.isLocallyDouble.hasIndexStep.of_dvd ?_)
    (fun x hx => ?_) (hasSignChart E.atlas) (fun k => (r k).trivialization) (fun k => (r k).isSign)
    (fun k => (r k).isFull) (fun k => (r k).exists_ne) (fun k => (r k).isOpen)
    (fun k => (r k).isPreconnected) (fun k => (r k).nonempty) (fun k => (r k).isIrreducibleOver)
    (fun k => (r k).isSymmetryGroup) (fun k => (r k).subset) (fun k => (r k).exists_carry_eq)
    (by norm_num) (by norm_num)
  · obtain ⟨y, hy, h1⟩ := exists_forall_body_mem S hZ h
    refine ⟨_, h1 (-3), ?_⟩
    rw [← left_of_off S (-3) hy]
    refine (m.time_collar_pos_iff hδ (.inl 0) (p := (-3, y)) ?_).2 ?_
    · show (1 : ℝ) < -1 * -3
      norm_num
    · show 1 + δ < -1 * -3
      linarith
  · norm_num
  · obtain ⟨y, hy, h1⟩ := exists_forall_body_mem S hx (singleton_nonempty x)
    have h2 (t : ℝ) : (t, y) ∈ (univ : Set ℝ) ×ˢ D.toriᶜ := ⟨trivial, hy⟩
    exact zero_ne_one (congrArg Prod.fst (S.injOn_body (h2 0) (h2 1) ((h1 0).trans (h1 1).symm)))

end Window

/-- **Good data** of an excision cobordism exist: only the terms on its ends are changed. -/
theorem exists_isGood_withTerms (h : D.IsNonIntegralAway)
    (E : CobordismData a a' S.left S.right S.surface S.curve (dualClasses S.slices)) :
    ∃ l r hl hr, (E.withTerms l r hl hr).IsGood 1 := by
  have : Nonempty X.Y := ⟨D.collar 0 (1, 0)⟩
  have : Nonempty X'.Y := ⟨D.collar' 0 (1, 0)⟩
  by_cases h0 : ∃ (α : MarkedConnection a.atlas univ X.curve)
    (β : MarkedConnection a'.atlas univ X'.curve) (c : MarkedConnection E.atlas univ S.curve),
      α.form ∈ criticalForms a.metric a.perturbation α.spin ∧
        β.form ∈ criticalForms a'.metric a'.perturbation β.spin ∧
          E.leftEnd.IsAsymptotic c α (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c β (Ici 2)
  swap
  · exact ⟨E.leftTerm, E.rightTerm, E.isInvariant_left, E.isInvariant_right,
      fun α β c hα hβ hc => (h0 ⟨α, β, c, hα, hβ, hc.1, hc.2.1⟩).elim⟩
  obtain ⟨α, β, c, hα, hβ, hcα, hcβ⟩ := h0
  obtain ⟨Q, hQ, r, hr⟩ := exists_twinRegion E.convex_left α h hα
  obtain ⟨Q', hQ', r', hr'⟩ := exists_twinRegion E.convex_right β h.symm hβ
  obtain ⟨m⟩ := (E.bifoldEnds hcα hcβ).nonempty_model
    (ho := E.isOriented) (hA := E.isConvex) (S := sliceTerms Q Q') c.isConnection
      (δ := 1 / 2) (by norm_num)
  obtain ⟨φ, b, π, hφ, hb, h1, h2, h3⟩ := exists_isRegularTo (by norm_num) (by norm_num) m
    fun | .inl _ => r | .inr _ => r'
  obtain ⟨ρ, hρ, R, hR, hR'⟩ := hr (π (.inl 0))
  obtain ⟨ρ', hρ', R', hR₁, hR₁'⟩ := hr' (π (.inr 0))
  refine ⟨windowTerm hφ hb h1 h2 ρ, windowTerm hφ hb h1 h2 ρ', hρ, hρ', ?_⟩
  let E' := E.withTerms (windowTerm hφ hb h1 h2 ρ) (windowTerm hφ hb h1 h2 ρ') hρ hρ'
  let m' : (E'.bifoldEnds hcα hcβ).Model E'.isOriented E'.isConvex (sliceTerms Q Q') (1 / 2) := m
  obtain ⟨P, hP, -⟩ := exists_isEquation m' (by norm_num) (by norm_num)
    (Sum.rec (fun _ => hQ) fun _ => hQ')
  have h4 (f : ℝ → ℝ) : (fun t => f (t + 1 / 2 - 1 + 1 / 2)) = f := funext fun t =>
    congrArg f (by ring)
  have h5 : m.ends.HasWindow (fun t => φ (t + 1 / 2 - 1 + 1 / 2))
      (fun t => b (t + 1 / 2 - 1 + 1 / 2)) (sliceTerms R R') P :=
    hP.hasWindow (by norm_num) hQ hQ' hR' hR₁' rfl rfl
  rw [h4, h4] at h5
  refine hP.isGood (by norm_num) (by norm_num) hQ hQ' fun x y =>
    h3 (sliceTerms R R') (fun k => ?_) P h5 _
  rcases k with k | k <;> obtain rfl := Subsingleton.elim 0 k
  exacts [hR, hR₁]

end CobordismData

end FarTopology.Excision
