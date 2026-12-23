/-
The action of a field on a bordism in the proofs and the official classical theory.
-/
import Canon.Lemmas.FiniteGauge.BundlePoints
import Canon.Lemmas.Links2.Proofs.Bordism.FundamentalChain
import Canon.Lemmas.Links2.Proofs.FiniteGauge.BoundaryField
import Canon.Lemmas.Links2.Proofs.FiniteGauge.ClassicalLine
import Canon.Lemmas.Links2.Proofs.FiniteGauge.Line

/-!
# The action of a field with prescribed boundary values

In the proofs the exponentiated action of a field on a bordism is a number that depends on choices
over the two ends: an equivariant labelling of the boundary value and a fundamental cycle.  In the
official classical theory it is a linear map from the line of the bundle over the incoming end to
the line over the outgoing end.  The choices trivialise these lines, and the number is the matrix
element of the official map, to the power `(-1) ^ d` for ends of dimension `d`: the collars of the
proofs have the half line as the second factor, which changes the orientation by this sign.

## Main definitions

* `Published2.Links.FiniteGauge.lineValue`: the trivialisation of the official line of a bundle by a
  point in every fibre and a fundamental cycle.

## Main results

* `Published2.Links.FiniteGauge.isAction_iff_exists`: the action is a value of the official
  pull-back of the cocycle on an official fundamental chain of the bordism.
* `Published2.Links.FiniteGauge.isAction_iff`: the action is the official map of lines.
-/

open AlgebraicTopology BordismB FiniteGauge FiniteGauge.PrincipalBundleB groupCohomology
open Canon.FiniteGauge (BoundaryField inInclusion outInclusion)
open Published2.Bordism (boundaryInclusion)
open Published2.Links.Bordism hiding official

noncomputable section

namespace Published2.Links.FiniteGauge

variable {d : ℕ} {X Y : Canon.ClosedOrientedManifold d} {G : Type} [Group G]

/-! ### Points over the ends -/

/-- The labelling of a choice of points restricts to the labelling of a second choice along a map of
bundles exactly when the map carries the chosen points to the chosen points. -/
theorem label_map_iff {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {P : Canon.FiniteGauge.PrincipalBundle G M} {Q : Canon.FiniteGauge.PrincipalBundle G N}
    {j : N → M} (Φ : Q.Map P j) (S : ∀ x, P.proj ⁻¹' {x}) (S' : ∀ x, Q.proj ⁻¹' {x}) :
    (∀ q, label P S (Φ q) = label Q S' q) ↔ ∀ x, (S (j x)).1 = Φ (S' x).1 := by
  constructor
  · intro h x
    have h1 : label Q S' (S' x).1 = 1 := (label_eq_iff Q S' (S' x).2 1).2 (one_smul _ _)
    have h2 := (label_eq_iff P S ((Φ.proj_apply' _).trans (congrArg j (S' x).2)) 1).1
      ((h _).trans h1)
    exact (one_smul _ _).symm.trans h2
  · intro h q
    refine (label_eq_iff P S (Φ.proj_apply' q) _).2 ?_
    rw [h]
    exact (Φ.map_smul' _ _).symm.trans (congrArg Φ (op_label_smul Q S' rfl))

variable {W : Canon.Bordism X Y} {Qin : Canon.FiniteGauge.PrincipalBundle G X.carrier}
  {Qout : Canon.FiniteGauge.PrincipalBundle G Y.carrier} (A : BoundaryField W Qin Qout)
  (S₀ : ∀ x, Qin.proj ⁻¹' {x}) (S₁ : ∀ y, Qout.proj ⁻¹' {y})

/-- The restriction of the bundle of a field to the incoming end has the chosen points of the
boundary value. -/
def inPoints : ∀ x, ((fieldBundle A).pullback (Bordism.official W).inEnd).proj ⁻¹' {x} := fun x =>
  ⟨⟨(x, A.inMap (S₀ x).1), (inEnd_official W x).trans (((A.inMap.proj_apply' _).trans
    (congrArg (inInclusion W) (S₀ x).2)).symm)⟩, rfl⟩

/-- The restriction of the bundle of a field to the outgoing end has the chosen points of the
boundary value. -/
def outPoints : ∀ y, ((fieldBundle A).pullback (Bordism.official W).outEnd).proj ⁻¹' {y} := fun y =>
  ⟨⟨(y, A.outMap (S₁ y).1), (outEnd_official W y).trans (((A.outMap.proj_apply' _).trans
    (congrArg (outInclusion W) (S₁ y).2)).symm)⟩, rfl⟩

/-- The inclusion of the whole boundary of a bordism is injective. -/
theorem injective_ends {M N : BordismB.ClosedOrientedManifold d} (V : BordismB M N) :
    Function.Injective (boundaryInclusion V) :=
  Function.Injective.sumElim (fun _ _ h => (Prod.mk.inj (V.injective_inCollar h)).2)
    (fun _ _ h => (Prod.mk.inj (V.injective_outCollar h)).2)
    fun _ _ h => Set.disjoint_left.1 V.disjoint_range ⟨_, h⟩ ⟨_, rfl⟩

/-- There is a choice of a point in every fibre of the bundle of a field that restricts to the
chosen points over both ends. -/
theorem exists_points : ∃ S : ∀ w, (fieldBundle A).proj ⁻¹' {w},
    (fieldBundle A).pullbackPoints (Bordism.official W).inEnd S = inPoints A S₀ ∧
      (fieldBundle A).pullbackPoints (Bordism.official W).outEnd S = outPoints A S₁ := by
  obtain ⟨S, hS⟩ := (fieldBundle A).exists_pullbackPoints_eq (injective_ends (Bordism.official W))
    fun z => match z with
      | .inl x => ⟨⟨(.inl x, (inPoints A S₀ x).1.1.2), (inPoints A S₀ x).1.2⟩, rfl⟩
      | .inr y => ⟨⟨(.inr y, (outPoints A S₁ y).1.1.2), (outPoints A S₁ y).1.2⟩, rfl⟩
  have h := fun z => congrArg (fun q => q.1.1.2) (congrFun hS z)
  exact ⟨S, funext fun x => Subtype.ext (Subtype.ext (Prod.ext rfl (h (.inl x)))),
    funext fun y => Subtype.ext (Subtype.ext (Prod.ext rfl (h (.inr y))))⟩

/-- A labelling of the bundle of a field extends the given labelling over the incoming end exactly
when its points extend the given ones. -/
theorem label_inMap_iff (S : ∀ w, A.bundle.proj ⁻¹' {w}) :
    (∀ q, label A.bundle S (A.inMap q) = label Qin S₀ q) ↔
      (fieldBundle A).pullbackPoints (Bordism.official W).inEnd S = inPoints A S₀ := by
  rw [label_map_iff A.inMap, funext_iff]
  refine forall_congr' fun x => ?_
  have e : (S ((Bordism.official W).inEnd x)).1 = (S (inInclusion W x)).1 :=
    congrArg (fun w : W.carrier => (S w).1) (inEnd_official W x)
  exact ⟨fun h => Subtype.ext (Subtype.ext (Prod.ext rfl (e.trans h))),
    fun h => e.symm.trans (congrArg (fun q => q.1.1.2) h)⟩

/-- A labelling of the bundle of a field extends the given labelling over the outgoing end exactly
when its points extend the given ones. -/
theorem label_outMap_iff (S : ∀ w, A.bundle.proj ⁻¹' {w}) :
    (∀ q, label A.bundle S (A.outMap q) = label Qout S₁ q) ↔
      (fieldBundle A).pullbackPoints (Bordism.official W).outEnd S = outPoints A S₁ := by
  rw [label_map_iff A.outMap, funext_iff]
  refine forall_congr' fun y => ?_
  have e : (S ((Bordism.official W).outEnd y)).1 = (S (outInclusion W y)).1 :=
    congrArg (fun w : W.carrier => (S w).1) (outEnd_official W y)
  exact ⟨fun h => Subtype.ext (Subtype.ext (Prod.ext rfl (e.trans h))),
    fun h => e.symm.trans (congrArg (fun q => q.1.1.2) h)⟩

/-! ### The action -/

variable {A S₀ S₁} {y₀ : FundamentalCycle (ClosedOrientedManifold.ofOther X)}
  {y₁ : FundamentalCycle (ClosedOrientedManifold.ofOther Y)} {α : (Fin (d + 1) → G) → Circle}

/-- The value of the pulled back cochain on a chain of a bordism is the official one. -/
theorem chainPhase_officialChain (S : ∀ w, A.bundle.proj ⁻¹' {w})
    (c : Canon.singularChains W.carrier (d + 1)) :
    chainPhase ((fieldBundle A).transportCochain S α) (officialChain W (d + 1) c) =
      (A.bundle.pullbackEval (fun g => Additive.ofMul (α g)) (label A.bundle S) c).toMul := by
  have h := transportCochain_eq_singularCochainMap (fieldBundle A) (principalBundle A.bundle)
    (officialMap W) (F := id) continuous_id (fun _ _ => rfl) (fun _ => rfl) S S (fun _ => rfl) α
  obtain ⟨z, rfl⟩ := (otherChainEquiv W.carrier (d + 1)).surjective c
  have hz : officialChain W (d + 1) (otherChainEquiv W.carrier (d + 1) z) =
      singularChainPush (d + 1) (officialMap W) z :=
    congrArg (singularChainPush (d + 1) (officialMap W))
      ((otherChainEquiv W.carrier (d + 1)).symm_apply_apply z)
  rw [pullbackEval_eq, hz, ← chainPhase_singularCochainMap, ← h]
  rfl

/-- The sign `(-1) ^ d` is its own inverse. -/
theorem sign_mul_self (d : ℕ) : (-1 : ℤ) ^ d * (-1) ^ d = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The chains of a bordism between two cycles, up to the sign `(-1) ^ d`, are the official ones. -/
theorem boundary_iff {c : Canon.singularChains W.carrier (d + 1)} :
    Canon.singularBoundary W.carrier d c = (-1 : ℤ) ^ d •
        (Canon.pushChain (outInclusion W) d (otherChainEquiv Y.carrier d y₁.chain) -
          Canon.pushChain (inInclusion W) d (otherChainEquiv X.carrier d y₀.chain)) ↔
      singularChainBoundary (Bordism.official W).carrier (d + 1)
          (officialChain W (d + 1) ((-1 : ℤ) ^ d • c)) =
        singularChainPush d (Bordism.official W).outEnd y₁.chain -
          singularChainPush d (Bordism.official W).inEnd y₀.chain := by
  have hin : (officialMap W).comp (inInclusion W) = (Bordism.official W).inEnd :=
    ContinuousMap.ext fun x => (inEnd_official W x).symm
  have hout : (officialMap W).comp (outInclusion W) = (Bordism.official W).outEnd :=
    ContinuousMap.ext fun y => (outEnd_official W y).symm
  have hin' : singularChainPush d (Bordism.official W).inEnd y₀.chain = officialChain W d
      (Canon.pushChain (inInclusion W) d (otherChainEquiv X.carrier d y₀.chain)) := by
    rw [officialChain_pushChain, hin, AddEquiv.symm_apply_apply]
  have hout' : singularChainPush d (Bordism.official W).outEnd y₁.chain = officialChain W d
      (Canon.pushChain (outInclusion W) d (otherChainEquiv Y.carrier d y₁.chain)) := by
    rw [officialChain_pushChain, hout, AddEquiv.symm_apply_apply]
  rw [officialChain_boundary, map_zsmul, hin', hout', ← map_sub,
    (officialChain W d).injective.eq_iff]
  constructor
  · intro h
    rw [h, smul_smul, sign_mul_self, one_smul]
  · intro h
    rw [← h, smul_smul, sign_mul_self, one_smul]

/-- **The action of a field** with given boundary values is a value of the official pull-back of
the cocycle on an official fundamental chain of the bordism, for points in the fibres that extend
the given ones over both ends; the sign `(-1) ^ d` is that of the orientation. -/
theorem isAction_iff_exists {u : Circle} :
    A.IsAction (fun g => Additive.ofMul (α g)) (choiceEquiv Qin (S₀, y₀))
        (choiceEquiv Qout (S₁, y₁)) u ↔
      ∃ (S : ∀ w, (fieldBundle A).proj ⁻¹' {w}) (x : (Bordism.official W).FundamentalChain y₀ y₁),
        (fieldBundle A).pullbackPoints (Bordism.official W).inEnd S = inPoints A S₀ ∧
          (fieldBundle A).pullbackPoints (Bordism.official W).outEnd S = outPoints A S₁ ∧
            u ^ ((-1 : ℤ) ^ d) = chainPhase ((fieldBundle A).transportCochain S α) x.chain := by
  constructor
  · rintro ⟨ψ, c, hψ, hin, hout, hc, hb, rfl⟩
    obtain ⟨S, hS⟩ := (labelEquiv A.bundle).surjective ⟨ψ, hψ⟩
    obtain rfl : label A.bundle S = ψ := congrArg Subtype.val hS
    refine ⟨S, ⟨⟨officialChain W (d + 1) ((-1 : ℤ) ^ d • c), boundary_iff.1 hb⟩, ?_⟩,
      (label_inMap_iff A S₀ S).1 hin, (label_outMap_iff A S₁ S).1 hout, ?_⟩
    · rw [isFundamentalCycle_officialChain_iff, smul_smul, sign_mul_self, one_smul]
      exact hc
    · rw [chainPhase_officialChain, map_zsmul, toMul_zsmul]
  · rintro ⟨S, x, hin, hout, hu⟩
    obtain ⟨c, hc⟩ := (officialChain W (d + 1)).surjective x.chain
    have hc' : (-1 : ℤ) ^ d • (-1 : ℤ) ^ d • c = c := by rw [smul_smul, sign_mul_self, one_smul]
    refine ⟨label A.bundle S, (-1 : ℤ) ^ d • c, isLabelling_label A.bundle S,
      (label_inMap_iff A S₀ S).2 hin, (label_outMap_iff A S₁ S).2 hout, ?_, boundary_iff.2 ?_, ?_⟩
    · exact (isFundamentalCycle_officialChain_iff W).1 (hc ▸ x.isFundamentalCycle)
    · rw [hc', hc]
      exact x.boundary_eq
    · rw [map_zsmul, toMul_zsmul, ← chainPhase_officialChain (A := A) S c, hc]
      refine Eq.trans ?_ (congrArg (· ^ ((-1 : ℤ) ^ d)) hu)
      rw [← zpow_mul, sign_mul_self, zpow_one]

/-! ### The official map of lines -/

section Universal

variable {B : Type} [TopologicalSpace B] {E : PrincipalBundleB G B} [ContractibleSpace E.TotalSpace]
  (T : ∀ b, E.proj ⁻¹' {b}) (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)

omit [ContractibleSpace E.TotalSpace] in
include hα in
/-- On the base of a universal bundle a cocycle of the group gives a cocycle. -/
theorem coboundary_transportCochain :
    singularCoboundary ℤ B (Additive Circle) (d + 1) (E.transportCochain T α) = 0 :=
  E.transportCochain_mem_singularCocycles T hα

/-- The official line of a bundle over a closed manifold for a cocycle of the group, through a
universal bundle. -/
abbrev officialLine {Z : ClosedOrientedManifold d} (Q : PrincipalBundleB G Z.carrier) :
    Submodule ℂ (ClassifyingMap E Q → FundamentalCycle Z → ℂ) :=
  DijkgraafWitten.classicalLine E _ (coboundary_toUnits (coboundary_transportCochain T hα)) Q

/-- The value of an element of the official line in the trivialisation by a point in every fibre and
a fundamental cycle. -/
def lineValue {Z : ClosedOrientedManifold d} {Q : PrincipalBundleB G Z.carrier}
    (S : ∀ z, Q.proj ⁻¹' {z}) (y : FundamentalCycle Z) (l : officialLine T hα Q) : ℂ :=
  Checks.GaugeTheory.lineEquiv Q (coboundary_transportCochain T hα) hα T 0
    (toMetrizedLine _ Q l) S y

/-- For the points that a classifying map induces, the trivialisation is the evaluation at this
classifying map. -/
theorem lineValue_of_isInduced {Z : ClosedOrientedManifold d} {Q : PrincipalBundleB G Z.carrier}
    {F : ClassifyingMap E Q} {S : ∀ z, Q.proj ⁻¹' {z}} (hS : Checks.GaugeTheory.IsInduced T F S)
    (y : FundamentalCycle Z) (l : officialLine T hα Q) : lineValue T hα S y l = l.1 F y := by
  have hβ : E.transportCochain T α =
      E.transportCochain T α + singularCoboundary ℤ B (Additive Circle) d 0 := by
    rw [map_zero, add_zero]
  rw [lineValue, Checks.GaugeTheory.lineEquiv_apply _ T 0 hβ _ hS, map_zero,
    chainPhase_zero_left, Circle.coe_one, inv_one, one_mul]
  rfl

/-- **The action of a field is the official map of lines.**  For a field on a bordism with given
boundary values and all choices that trivialise the lines of the two boundary values, a number `u`
of the circle is the action exactly when the official map of lines of the bundle over the bordism is
the multiplication by `u ^ (-1) ^ d` in the trivialisations by the two choices. -/
theorem isAction_iff {u : Circle} :
    A.IsAction (fun g => Additive.ofMul (α g)) (choiceEquiv Qin (S₀, y₀))
        (choiceEquiv Qout (S₁, y₁)) u ↔
      ∀ l : officialLine T hα ((fieldBundle A).pullback (Bordism.official W).inEnd),
        lineValue T hα (outPoints A S₁) y₁
            (DijkgraafWitten.classicalAmplitude E _ _ (Bordism.official W) (fieldBundle A) l) =
          ((u ^ ((-1 : ℤ) ^ d) : Circle) : ℂ) * lineValue T hα (inPoints A S₀) y₀ l := by
  have hβ : E.transportCochain T α =
      E.transportCochain T α + singularCoboundary ℤ B (Additive Circle) d 0 := by
    rw [map_zero, add_zero]
  have key : ∀ (S : ∀ w, (fieldBundle A).proj ⁻¹' {w})
      (x : (Bordism.official W).FundamentalChain y₀ y₁)
      (l : officialLine T hα ((fieldBundle A).pullback (Bordism.official W).inEnd)),
      lineValue T hα ((fieldBundle A).pullbackPoints (Bordism.official W).outEnd S) y₁
          (DijkgraafWitten.classicalAmplitude E _ _ (Bordism.official W) (fieldBundle A) l) =
        (chainPhase ((fieldBundle A).transportCochain S α) x.chain : ℂ) *
          lineValue T hα ((fieldBundle A).pullbackPoints (Bordism.official W).inEnd S) y₀ l :=
    fun S x l => by
      rw [lineValue, toMetrizedLine_classicalAmplitude]
      exact Checks.GaugeTheory.lineEquiv_boundaryAction _ T 0 hβ _ S x
  constructor
  · intro h l
    obtain ⟨S, x, hin, hout, hu⟩ := isAction_iff_exists.1 h
    rw [← hin, ← hout, hu]
    exact key S x l
  · intro h
    obtain ⟨S, hin, hout⟩ := exists_points A S₀ S₁
    obtain ⟨z, hz, hb⟩ := (Bordism.official W).exists_isFundamentalCycle_boundary_eq
      y₀.isFundamentalCycle y₁.isFundamentalCycle
    obtain ⟨l, hl⟩ : ∃ l, lineValue T hα (inPoints A S₀) y₀ l = 1 :=
      (((toMetrizedLine (coboundary_transportCochain T hα) _).trans
        (Checks.GaugeTheory.lineEquiv _ _ hα T 0)).trans
          (nerveBundleLine.evalEquiv (inPoints A S₀) y₀)).surjective 1
    have h' := key S ⟨⟨z, hb⟩, hz⟩ l
    rw [hin, hout, h l, hl, mul_one, mul_one] at h'
    exact isAction_iff_exists.2 ⟨S, ⟨⟨z, hb⟩, hz⟩, hin, hout, Circle.ext h'⟩

end Universal

end Published2.Links.FiniteGauge

end
