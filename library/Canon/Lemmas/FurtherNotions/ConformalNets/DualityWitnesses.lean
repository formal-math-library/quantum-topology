/-
The duality equations of nets do not depend on the auxiliary choices.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect
import Canon.Lemmas.ConformalNet.Dual.ZigzagRelabel
import Canon.Lemmas.ConformalNet.TensorAssociated
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.Lemmas.ConformalNet.TensorNet
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionExists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorDefectAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence

/-!
# The duality equations do not depend on the auxiliary choices

A duality equation speaks of a threefold tensor product of nets, of two tensor products of defects
and of a fusion of these two. Each of these is determined up to isomorphism, so all composites are
isomorphic defects, and the equation holds for one choice exactly when it holds for every choice.

## Main definitions

* `FurtherNotions.DualityWitnesses.IsZigzag`, `FurtherNotions.DualityWitnesses.IsZigzag'`: a defect is the
  composite in the first or in the second duality equation, for some auxiliary choices.

## Main results

* `FurtherNotions.DualityWitnesses.isDefect_of_iso`: a defect stays one along an isomorphism.
* `FurtherNotions.DualityWitnesses.isAssociated_unique`: the second bracketing is determined.
* `FurtherNotions.DualityWitnesses.IsZigzag.nonempty_iso`: the composite is unique.
* `FurtherNotions.DualityWitnesses.exists_isZigzag`: it exists.
* `FurtherNotions.DualityWitnesses.isDuality_iff_forall`: one choice or all choices.
-/

open VonNeumannAlgebra ConformalNet TopologicalSpace

noncomputable section

namespace FurtherNotions.DualityWitnesses

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B C T T' U P : Net}

/-! ### Defects along isomorphisms -/

/-- Generators of an algebra are carried to generators by an isomorphism. -/
theorem isGeneratedBy_of_hom {M N : VonNeumannAlgCat.{0}} (e : NormalStarAlgHom M.alg N.alg)
    (he : Function.Bijective e.toStarAlgHom) {s : Set (M.space →L[ℂ] M.space)}
    {t : Set (N.space →L[ℂ] N.space)} (hs : M.alg.IsGeneratedBy s)
    (hst : ∀ x : M.Elements, x.1 ∈ s → (e x).1 ∈ t) (ht : t ⊆ N.alg) :
    N.alg.IsGeneratedBy t := by
  refine ⟨ht, fun R hR y hy => ?_⟩
  obtain ⟨x, hx⟩ := he.2 ⟨y, hy⟩
  rw [show y = ((e x : N.Elements) : N.space →L[ℂ] N.space) from (congrArg Subtype.val hx).symm]
  exact IsNormalMap.apply_mem_of_generators (hs.2 (subset_generated _)) e.rep e.isNormalMap_rep R
    (fun z hz => ⟨⟨z, hs.1 hz⟩, rfl, hR (hst ⟨z, hs.1 hz⟩ hz)⟩) x

/-- An extension to the double is carried along an isomorphism. -/
theorem extendsToDouble_of_hom {M N : VonNeumannAlgCat.{0}} (e : NormalStarAlgHom N.alg M.alg)
    (he : Function.Bijective e.toStarAlgHom) {J D : Interval}
    {j : (A.alg J).Elements → M.Elements} {k : (A.alg J).Elements → N.Elements}
    (hk : ∀ x, e (k x) = j x) {σ τ : Interval.Emb J D} (h : A.ExtendsToDouble M j σ τ) :
    A.ExtendsToDouble N k σ τ := by
  obtain ⟨S, Φ, hΦ, h₁, h₂⟩ := h
  refine ⟨S.pullback e he, Φ, hΦ, fun x => (h₁ x).trans ?_, fun x => (h₂ x).trans ?_⟩
  · exact congrArg S.rep (hk x).symm
  · exact congrArg (fun y => (S.right y).unop) (hk x).symm

/-- **A defect stays one along an isomorphism.** -/
theorem isDefect_of_iso {D E : BicolouredNet A B} (hD : D.IsDefect) (κ : DefectIso D E) :
    E.IsDefect where
  locality_white {_ J _} f g hd x y := by
    obtain ⟨x, rfl⟩ := (κ.bijective _).2 x
    have h := congrArg (κ.hom J).toStarAlgHom (hD.locality_white f g hd x y)
    rw [map_mul, map_mul] at h
    exact (congrArg₂ (· * ·) (κ.natural f x).symm (κ.natural_white g y).symm).trans
      (h.trans (congrArg₂ (· * ·) (κ.natural_white g y) (κ.natural f x)))
  locality_black {_ J _} f g hd x y := by
    obtain ⟨x, rfl⟩ := (κ.bijective _).2 x
    have h := congrArg (κ.hom J).toStarAlgHom (hD.locality_black f g hd x y)
    rw [map_mul, map_mul] at h
    exact (congrArg₂ (· * ·) (κ.natural f x).symm (κ.natural_black g y).symm).trans
      (h.trans (congrArg₂ (· * ·) (κ.natural_black g y) (κ.natural f x)))
  locality_white_white {_ _ J} f g hd x y := by
    have h := congrArg (κ.hom J).toStarAlgHom (hD.locality_white_white f g hd x y)
    rw [map_mul, map_mul] at h
    exact (congrArg₂ (· * ·) (κ.natural_white f x).symm (κ.natural_white g y).symm).trans
      (h.trans (congrArg₂ (· * ·) (κ.natural_white g y) (κ.natural_white f x)))
  locality_black_black {_ _ J} f g hd x y := by
    have h := congrArg (κ.hom J).toStarAlgHom (hD.locality_black_black f g hd x y)
    rw [map_mul, map_mul] at h
    exact (congrArg₂ (· * ·) (κ.natural_black f x).symm (κ.natural_black g y).symm).trans
      (h.trans (congrArg₂ (· * ·) (κ.natural_black g y) (κ.natural_black f x)))
  locality_white_black {_ _ J} f g x y := by
    have h := congrArg (κ.hom J).toStarAlgHom (hD.locality_white_black f g x y)
    rw [map_mul, map_mul] at h
    exact (congrArg₂ (· * ·) (κ.natural_white f x).symm (κ.natural_black g y).symm).trans
      (h.trans (congrArg₂ (· * ·) (κ.natural_black g y) (κ.natural_white f x)))
  additivity {I J K} f g hc := by
    refine isGeneratedBy_of_hom (κ.hom K) (κ.bijective K) (hD.additivity f g hc) ?_
      (Set.union_subset (Set.range_subset_iff.2 fun x => Subtype.prop _)
        (Set.range_subset_iff.2 fun x => Subtype.prop _))
    rintro z (⟨x, hx⟩ | ⟨x, hx⟩)
    · obtain rfl := Subtype.ext hx
      exact Or.inl ⟨κ.hom I x, congrArg Subtype.val (κ.natural f x).symm⟩
    · obtain rfl := Subtype.ext hx
      exact Or.inr ⟨κ.hom J x, congrArg Subtype.val (κ.natural g x).symm⟩
  additivity_white {I K _} f g hc := by
    refine isGeneratedBy_of_hom (κ.hom K) (κ.bijective K) (hD.additivity_white f g hc) ?_
      (Set.union_subset (Set.range_subset_iff.2 fun x => Subtype.prop _)
        (Set.range_subset_iff.2 fun x => Subtype.prop _))
    rintro z (⟨x, hx⟩ | ⟨x, hx⟩)
    · obtain rfl := Subtype.ext hx
      exact Or.inl ⟨κ.hom I x, congrArg Subtype.val (κ.natural f x).symm⟩
    · obtain rfl := Subtype.ext hx
      exact Or.inr ⟨x, congrArg Subtype.val (κ.natural_white g x).symm⟩
  additivity_black {I K _} f g hc := by
    refine isGeneratedBy_of_hom (κ.hom K) (κ.bijective K) (hD.additivity_black f g hc) ?_
      (Set.union_subset (Set.range_subset_iff.2 fun x => Subtype.prop _)
        (Set.range_subset_iff.2 fun x => Subtype.prop _))
    rintro z (⟨x, hx⟩ | ⟨x, hx⟩)
    · obtain rfl := Subtype.ext hx
      exact Or.inl ⟨κ.hom I x, congrArg Subtype.val (κ.natural f x).symm⟩
    · obtain rfl := Subtype.ext hx
      exact Or.inr ⟨x, congrArg Subtype.val (κ.natural_black g x).symm⟩
  vacuumSectorLo I {m} h h' hp :=
    extendsToDouble_of_hom (κ.symm.hom I) (κ.symm.bijective I)
      (fun x => κ.symm.natural_white (I.initialWhite h h') x) (hD.vacuumSectorLo I h h' hp)
  vacuumSectorHi I {m} h h' hp :=
    extendsToDouble_of_hom (κ.symm.hom I) (κ.symm.bijective I)
      (fun x => κ.symm.natural_black (I.finalBlack h h') x) (hD.vacuumSectorHi I h h' hp)

/-! ### Tensor products of nets are determined by their identifications -/

/-- A tensor product of nets is determined by its identification. -/
theorem tensorProduct_ext {τ σ : Net.TensorProduct A B T} (h : ∀ I z, τ.iso I z = σ.iso I z) :
    τ = σ := by
  have hi : τ.iso = σ.iso := funext fun I => NormalStarAlgHom.ext (h I)
  cases τ
  cases σ
  cases hi
  rfl

/-- **The second bracketing of a threefold tensor product is determined by the first.** -/
theorem isAssociated_unique {τ : Net.TensorProduct A B T} {σ : Net.TensorProduct B C U}
    {π : Net.TensorProduct T C P} {π₁ π₂ : Net.TensorProduct A U P}
    (h₁ : τ.IsAssociated σ π π₁) (h₂ : τ.IsAssociated σ π π₂) : π₁ = π₂ := by
  refine tensorProduct_ext fun I => ?_
  obtain ⟨l₁, m₁, r₁⟩ := h₁ I
  obtain ⟨l₂, m₂, r₂⟩ := h₂ I
  let e₁ : NormalStarAlgHom (P.alg I).alg (tensorAlg (A.alg I) (U.alg I)).alg := π₁.iso I
  let e₂ : NormalStarAlgHom (P.alg I).alg (tensorAlg (A.alg I) (U.alg I)).alg := π₂.iso I
  obtain ⟨ι, -, hι⟩ := (π.iso I).exists_inverse (π.bijective I)
  have hι' : ∀ w, π.iso I (ι w) = w := fun w => congrArg (fun f => f w) hι
  refine LinearMap.congr_fun (π.hom_ext (N := tensorAlg (A.alg I) (U.alg I))
    (IsOrientedHom.of_hom e₁) (IsOrientedHom.of_hom e₂) (fun z a hz => ?_) fun z y hz => ?_)
  · let k : NormalStarAlgHom (T.alg I).alg (P.alg I).alg :=
      ι.comp (leftFactorHom (T.alg I).alg (C.alg I).alg)
    have hk : ∀ a, π.iso I (k a) = leftFactor _ a := fun a => hι' _
    obtain rfl : z = k a := (π.bijective I).1 (hz.trans (hk a).symm)
    refine LinearMap.congr_fun (τ.hom_ext (N := tensorAlg (A.alg I) (U.alg I))
      (IsOrientedHom.of_hom (M := T.alg I) (N := tensorAlg (A.alg I) (U.alg I)) (e₁.comp k))
      (IsOrientedHom.of_hom (M := T.alg I) (N := tensorAlg (A.alg I) (U.alg I)) (e₂.comp k))
      (fun a x ha => ?_) fun a y ha => ?_) a
    · exact (l₁ x a _ ha (hk a)).trans (l₂ x a _ ha (hk a)).symm
    · obtain ⟨b, hb⟩ := (σ.bijective I).2 (leftFactor _ y)
      exact (m₁ y a _ b ha (hk a) hb).trans (m₂ y a _ b ha (hk a) hb).symm
  · obtain ⟨b, hb⟩ := (σ.bijective I).2 (rightFactor _ y)
    exact (r₁ y z b hz hb).trans (r₂ y z b hz hb).symm

/-- A bracketing read on an isomorphic net. -/
theorem isAssociated_along {P₀ : Net} {τ : Net.TensorProduct A B T} {σ : Net.TensorProduct B C U}
    {π : Net.TensorProduct T C P} {π₀ : Net.TensorProduct T C P₀} {π' : Net.TensorProduct A U P}
    (h : τ.IsAssociated σ π π') (θ : NetHom P₀ P)
    (hθ : ∀ K, Function.Bijective (θ.hom K).toStarAlgHom)
    (he : ∀ I z, π.iso I (θ.hom I z) = π₀.iso I z) :
    τ.IsAssociated σ π₀ (π'.along θ hθ) := fun I => by
  obtain ⟨h₁, h₂, h₃⟩ := h I
  exact ⟨fun x a p ha hp => h₁ x a _ ha ((he I p).trans hp),
    fun y a p b ha hp hb => h₂ y a _ b ha ((he I p).trans hp) hb,
    fun z p b hp hb => h₃ z _ b ((he I p).trans hp) hb⟩

/-- Two nets that are tensor products of the same nets are isomorphic. -/
theorem exists_netHom (π : Net.TensorProduct A B P) (π₀ : Net.TensorProduct A B T) :
    ∃ θ : NetHom T P, (∀ K, Function.Bijective (θ.hom K).toStarAlgHom) ∧
      ∀ I z, π.iso I (θ.hom I z) = π₀.iso I z := by
  obtain ⟨t, ht, htn, hte⟩ := π₀.exists_iso π
  exact ⟨⟨t, fun f x => htn f x⟩, ht, fun I z => hte I z⟩

/-- A tensor product of two conformal nets is isomorphic to a conformal one. -/
theorem exists_conformal_tensorProduct (hA : A.IsConformal) (hB : B.IsConformal) :
    ∃ P : Net, P.IsConformal ∧ Nonempty (Net.TensorProduct A B P) := by
  obtain ⟨P, hP, ⟨π⟩⟩ := Net.exists_tensorProduct_alg A B
  refine ⟨P, π.isConformal hA hB fun I => ?_, ⟨π⟩⟩
  have := hA.separable I
  have := hB.separable I
  rw [hP]
  exact HilbertTensor.separableSpace

/-! ### The composites of the duality equations -/

section Zigzag

variable (τ : Net.TensorProduct A B T) (τ' : Net.TensorProduct B A T')
  (r : BicolouredNet T Net.trivial) (s : BicolouredNet Net.trivial T')

/-- `F` is the composite in the first duality equation: for some choice of the threefold tensor
product and of the tensor products of defects, the fusion of `1 ⊗ s` with `r ⊗ 1`. -/
def IsZigzag (F : BicolouredNet A A) : Prop :=
  ∃ (P : Net) (ρ : Net.TensorProduct A Net.trivial A) (κ : Net.TensorProduct Net.trivial A A)
    (π : Net.TensorProduct T A P) (π' : Net.TensorProduct A T' P) (X : BicolouredNet A P)
    (Y : BicolouredNet P A),
    Nonempty (BicolouredNet.TensorProduct ρ π' (BicolouredNet.identity A) s X) ∧
      Nonempty (BicolouredNet.TensorProduct π κ r (BicolouredNet.identity A) Y) ∧
      Nonempty (BicolouredNet.Fusion X Y F) ∧ (∀ I x, ρ.iso I x = leftFactor _ x) ∧
      (∀ I x, κ.iso I x = rightFactor _ x) ∧ τ.IsAssociated τ' π π'

/-- `F` is the composite in the second duality equation: for some choice of the threefold tensor
product and of the tensor products of defects, the fusion of `s ⊗ 1` with `1 ⊗ r`. -/
def IsZigzag' (F : BicolouredNet B B) : Prop :=
  ∃ (P : Net) (κ : Net.TensorProduct Net.trivial B B) (ρ : Net.TensorProduct B Net.trivial B)
    (π : Net.TensorProduct T' B P) (π' : Net.TensorProduct B T P) (X : BicolouredNet B P)
    (Y : BicolouredNet P B),
    Nonempty (BicolouredNet.TensorProduct κ π s (BicolouredNet.identity B) X) ∧
      Nonempty (BicolouredNet.TensorProduct π' ρ (BicolouredNet.identity B) r Y) ∧
      Nonempty (BicolouredNet.Fusion X Y F) ∧ (∀ I x, κ.iso I x = rightFactor _ x) ∧
      (∀ I x, ρ.iso I x = leftFactor _ x) ∧ τ'.IsAssociated τ π π'

/-- The first duality equation says that some composite is a defect with an invertible sector to
the identity defect. -/
theorem satisfiesZigzag_iff_exists : Net.SatisfiesZigzag τ τ' r s ↔
    ∃ F, IsZigzag τ τ' r s F ∧ F.IsDefect ∧
      ∃ H : Sector F (BicolouredNet.identity A), H.IsInvertible := by
  constructor
  · rintro ⟨P, ρ, κ, π, π', X, Y, tX, tY, F, φ, H, hρ, hκ, hass, hF, hH⟩
    exact ⟨F, ⟨P, ρ, κ, π, π', X, Y, ⟨tX⟩, ⟨tY⟩, ⟨φ⟩, hρ, hκ, hass⟩, hF, H, hH⟩
  · rintro ⟨F, ⟨P, ρ, κ, π, π', X, Y, ⟨tX⟩, ⟨tY⟩, ⟨φ⟩, hρ, hκ, hass⟩, hF, H, hH⟩
    exact ⟨P, ρ, κ, π, π', X, Y, tX, tY, F, φ, H, hρ, hκ, hass, hF, hH⟩

/-- The second duality equation says that some composite is a defect with an invertible sector to
the identity defect. -/
theorem satisfiesZigzag'_iff_exists : Net.SatisfiesZigzag' τ τ' r s ↔
    ∃ F, IsZigzag' τ τ' r s F ∧ F.IsDefect ∧
      ∃ H : Sector F (BicolouredNet.identity B), H.IsInvertible := by
  constructor
  · rintro ⟨P, κ, ρ, π, π', X, Y, tX, tY, F, φ, H, hκ, hρ, hass, hF, hH⟩
    exact ⟨F, ⟨P, κ, ρ, π, π', X, Y, ⟨tX⟩, ⟨tY⟩, ⟨φ⟩, hκ, hρ, hass⟩, hF, H, hH⟩
  · rintro ⟨F, ⟨P, κ, ρ, π, π', X, Y, ⟨tX⟩, ⟨tY⟩, ⟨φ⟩, hκ, hρ, hass⟩, hF, H, hH⟩
    exact ⟨P, κ, ρ, π, π', X, Y, tX, tY, F, φ, H, hκ, hρ, hass, hF, hH⟩

variable {τ τ' r s}

/-- **The composite of the first duality equation is unique up to isomorphism.** -/
theorem IsZigzag.nonempty_iso (hA : A.IsConformal) (hT : T.IsConformal) {F F' : BicolouredNet A A}
    (h : IsZigzag τ τ' r s F) (h' : IsZigzag τ τ' r s F') : Nonempty (DefectIso F F') := by
  obtain ⟨P, ρ, κ, π, π', X, Y, ⟨tX⟩, ⟨tY⟩, ⟨φ⟩, hρ, hκ, hass⟩ := h
  obtain ⟨P₂, ρ₂, κ₂, π₂, π₂', X₂, Y₂, ⟨tX₂⟩, ⟨tY₂⟩, ⟨φ₂⟩, hρ₂, hκ₂, hass₂⟩ := h'
  obtain rfl : ρ = ρ₂ := tensorProduct_ext fun I z => (hρ I z).trans (hρ₂ I z).symm
  obtain rfl : κ = κ₂ := tensorProduct_ext fun I z => (hκ I z).trans (hκ₂ I z).symm
  obtain ⟨P₀, hP₀, ⟨π₀⟩⟩ := exists_conformal_tensorProduct hT hA
  obtain ⟨θ, hθ, hθe⟩ := exists_netHom π π₀
  obtain ⟨θ₂, hθ₂, hθ₂e⟩ := exists_netHom π₂ π₀
  have hπ' : π'.along θ hθ = π₂'.along θ₂ hθ₂ :=
    isAssociated_unique (isAssociated_along hass θ hθ hθe) (isAssociated_along hass₂ θ₂ hθ₂ hθ₂e)
  obtain ⟨δ⟩ := (tX.blackAlong θ (σ' := π'.along θ hθ) fun _ _ => rfl).nonempty_iso
    (tX₂.blackAlong θ₂ (σ' := π'.along θ hθ) fun K z => by rw [hπ']; rfl)
  obtain ⟨ε⟩ := (tY.whiteAlong θ (τ' := π₀) fun K z => (hθe K z).symm).nonempty_iso
    (tY₂.whiteAlong θ₂ (τ' := π₀) fun K z => (hθ₂e K z).symm)
  obtain ⟨i, -, -⟩ := (φ.middleAlong θ (hθ _)).exists_iso hP₀
    ((φ₂.middleAlong θ₂ (hθ₂ _)).congr δ ε (DefectIso.refl F'))
  exact ⟨i⟩

/-- **The composite of the second duality equation is unique up to isomorphism.** -/
theorem IsZigzag'.nonempty_iso (hB : B.IsConformal) (hT' : T'.IsConformal)
    {F F' : BicolouredNet B B} (h : IsZigzag' τ τ' r s F) (h' : IsZigzag' τ τ' r s F') :
    Nonempty (DefectIso F F') := by
  obtain ⟨P, κ, ρ, π, π', X, Y, ⟨tX⟩, ⟨tY⟩, ⟨φ⟩, hκ, hρ, hass⟩ := h
  obtain ⟨P₂, κ₂, ρ₂, π₂, π₂', X₂, Y₂, ⟨tX₂⟩, ⟨tY₂⟩, ⟨φ₂⟩, hκ₂, hρ₂, hass₂⟩ := h'
  obtain rfl : ρ = ρ₂ := tensorProduct_ext fun I z => (hρ I z).trans (hρ₂ I z).symm
  obtain rfl : κ = κ₂ := tensorProduct_ext fun I z => (hκ I z).trans (hκ₂ I z).symm
  obtain ⟨P₀, hP₀, ⟨π₀⟩⟩ := exists_conformal_tensorProduct hT' hB
  obtain ⟨θ, hθ, hθe⟩ := exists_netHom π π₀
  obtain ⟨θ₂, hθ₂, hθ₂e⟩ := exists_netHom π₂ π₀
  have hπ' : π'.along θ hθ = π₂'.along θ₂ hθ₂ :=
    isAssociated_unique (isAssociated_along hass θ hθ hθe) (isAssociated_along hass₂ θ₂ hθ₂ hθ₂e)
  obtain ⟨δ⟩ := (tX.blackAlong θ (σ' := π₀) fun K z => (hθe K z).symm).nonempty_iso
    (tX₂.blackAlong θ₂ (σ' := π₀) fun K z => (hθ₂e K z).symm)
  obtain ⟨ε⟩ := (tY.whiteAlong θ (τ' := π'.along θ hθ) fun _ _ => rfl).nonempty_iso
    (tY₂.whiteAlong θ₂ (τ' := π'.along θ hθ) fun K z => by rw [hπ']; rfl)
  obtain ⟨i, -, -⟩ := (φ.middleAlong θ (hθ _)).exists_iso hP₀
    ((φ₂.middleAlong θ₂ (hθ₂ _)).congr δ ε (DefectIso.refl F'))
  exact ⟨i⟩

/-- An isomorphic defect has an invertible sector to the same defects. -/
theorem exists_isInvertible_of_iso {F F' G : BicolouredNet A B} (i : DefectIso F F')
    (h : ∃ H : Sector F' G, H.IsInvertible) : ∃ H : Sector F G, H.IsInvertible :=
  let ⟨_, hH⟩ := h
  ⟨_, hH.congr i (DefectIso.refl G)⟩

/-- **The first duality equation holds for one choice exactly when it holds for every choice.** -/
theorem satisfiesZigzag_iff_forall (hA : A.IsConformal) (hT : T.IsConformal)
    (hex : ∃ F, IsZigzag τ τ' r s F) : Net.SatisfiesZigzag τ τ' r s ↔
      ∀ F, IsZigzag τ τ' r s F → F.IsDefect ∧
        ∃ H : Sector F (BicolouredNet.identity A), H.IsInvertible := by
  refine (satisfiesZigzag_iff_exists τ τ' r s).trans ⟨?_, fun h => hex.imp fun F hF => ⟨hF, h F hF⟩⟩
  rintro ⟨F, hF, hd, hH⟩ G hG
  obtain ⟨i⟩ := hF.nonempty_iso hA hT hG
  exact ⟨isDefect_of_iso hd i, exists_isInvertible_of_iso i.symm hH⟩

/-- **The second duality equation holds for one choice exactly when it holds for every choice.** -/
theorem satisfiesZigzag'_iff_forall (hB : B.IsConformal) (hT' : T'.IsConformal)
    (hex : ∃ F, IsZigzag' τ τ' r s F) : Net.SatisfiesZigzag' τ τ' r s ↔
      ∀ F, IsZigzag' τ τ' r s F → F.IsDefect ∧
        ∃ H : Sector F (BicolouredNet.identity B), H.IsInvertible := by
  refine (satisfiesZigzag'_iff_exists τ τ' r s).trans
    ⟨?_, fun h => hex.imp fun F hF => ⟨hF, h F hF⟩⟩
  rintro ⟨F, hF, hd, hH⟩ G hG
  obtain ⟨i⟩ := hF.nonempty_iso hB hT' hG
  exact ⟨isDefect_of_iso hd i, exists_isInvertible_of_iso i.symm hH⟩

/-! ### Composites exist -/

/-- A defect between conformal nets on a separable space has a vacuum sector. -/
theorem exists_isVacuum (hA : A.IsConformal) (hB : B.IsConformal) {D : BicolouredNet A B}
    (hD : D.IsDefect) (hs : SeparableSpace (D.alg BiInterval.standard).space) :
    ∃ V : Sector D D, V.IsVacuum := by
  obtain ⟨S⟩ := nonempty_standardForm (D.alg BiInterval.standard).alg
  obtain ⟨V, u, hu⟩ := FieldTheoryResults.ConformalNets.exists_vacuumSector hA hB hD S
  obtain ⟨U, hU⟩ := FieldTheoryResults.ConformalNets.exists_unitary_of_iso u hu
  exact ⟨V, S, U, fun x v => by rw [hU, hU]; exact DFunLike.congr_fun (u.hom.comp_left x) v,
    fun y v => by rw [hU, hU]; exact DFunLike.congr_fun (u.hom.comp_right y) v⟩

/-- The tensor product of two defects on separable spaces can be taken to be a defect with vacuum
sectors. -/
theorem exists_defect_tensorProduct {A' B' Q : Net} (τ : Net.TensorProduct A A' P)
    (σ : Net.TensorProduct B B' Q) (hP : P.IsConformal) (hQ : Q.IsConformal)
    {D : BicolouredNet A B} {E : BicolouredNet A' B'} (hD : D.IsDefect) (hE : E.IsDefect)
    (hDs : ∀ I, SeparableSpace (D.alg I).space) (hEs : ∀ I, SeparableSpace (E.alg I).space) :
    ∃ F : BicolouredNet P Q, F.IsDefect ∧ (∃ V : Sector F F, V.IsVacuum) ∧
      Nonempty (BicolouredNet.TensorProduct τ σ D E F) := by
  obtain ⟨F, hF, ⟨t⟩⟩ := BicolouredNet.exists_tensorProduct_alg τ σ D E
  have hd := t.isDefect hD hE hDs hEs
  refine ⟨F, hd, exists_isVacuum hP hQ hd ?_, ⟨t⟩⟩
  have := hDs BiInterval.standard
  have := hEs BiInterval.standard
  rw [hF]
  exact HilbertTensor.separableSpace

/-- **Defects on separable spaces have a composite in the first duality equation.** -/
theorem exists_isZigzag (hA : A.IsConformal) (hT : T.IsConformal) (hr : r.IsDefect)
    (hs : s.IsDefect) (hrs : ∀ I, SeparableSpace (r.alg I).space)
    (hss : ∀ I, SeparableSpace (s.alg I).space) : ∃ F, IsZigzag τ τ' r s F := by
  obtain ⟨P, hP, ⟨π⟩⟩ := exists_conformal_tensorProduct hT hA
  obtain ⟨π', hass⟩ := Net.TensorProduct.exists_isAssociated τ τ' π
  obtain ⟨X, hX, ⟨V, hV⟩, tX⟩ := exists_defect_tensorProduct (TensorUnit.unitRight A) π' hA hP
    hA.isDefect_identity hs (fun I => hA.separable I.oriented) hss
  obtain ⟨Y, hY, ⟨W, hW⟩, tY⟩ := exists_defect_tensorProduct π (TensorUnit.unitLeft A) hP hA hr
    hA.isDefect_identity hrs fun I => hA.separable I.oriented
  obtain ⟨F, hF⟩ := FieldTheoryResults.ConformalNets.exists_fusion hA hP hA hX hY hV hW
  exact ⟨F, P, _, _, π, π', X, Y, tX, tY, hF, fun _ _ => rfl, fun _ _ => rfl, hass⟩

/-- **Defects on separable spaces have a composite in the second duality equation.** -/
theorem exists_isZigzag' (hB : B.IsConformal) (hT' : T'.IsConformal) (hr : r.IsDefect)
    (hs : s.IsDefect) (hrs : ∀ I, SeparableSpace (r.alg I).space)
    (hss : ∀ I, SeparableSpace (s.alg I).space) : ∃ F, IsZigzag' τ τ' r s F := by
  obtain ⟨P, hP, ⟨π⟩⟩ := exists_conformal_tensorProduct hT' hB
  obtain ⟨π', hass⟩ := Net.TensorProduct.exists_isAssociated τ' τ π
  obtain ⟨X, hX, ⟨V, hV⟩, tX⟩ := exists_defect_tensorProduct (TensorUnit.unitLeft B) π hB hP hs
    hB.isDefect_identity hss fun I => hB.separable I.oriented
  obtain ⟨Y, hY, ⟨W, hW⟩, tY⟩ := exists_defect_tensorProduct π' (TensorUnit.unitRight B) hP hB
    hB.isDefect_identity hr (fun I => hB.separable I.oriented) hrs
  obtain ⟨F, hF⟩ := FieldTheoryResults.ConformalNets.exists_fusion hB hP hB hX hY hV hW
  exact ⟨F, P, _, _, π, π', X, Y, tX, tY, hF, fun _ _ => rfl, fun _ _ => rfl, hass⟩

/-- **Duality does not depend on the auxiliary choices**: defects `r` and `s` between conformal
nets on separable spaces exhibit a duality exactly when every composite of either duality equation
is a defect with an invertible sector to the identity defect. -/
theorem isDuality_iff_forall (hA : A.IsConformal) (hB : B.IsConformal) (hT : T.IsConformal)
    (hT' : T'.IsConformal) (hr : r.IsDefect) (hs : s.IsDefect)
    (hrs : ∀ I, SeparableSpace (r.alg I).space) (hss : ∀ I, SeparableSpace (s.alg I).space) :
    Net.IsDuality τ τ' r s ↔
      (∀ F, IsZigzag τ τ' r s F → F.IsDefect ∧
        ∃ H : Sector F (BicolouredNet.identity A), H.IsInvertible) ∧
      ∀ F, IsZigzag' τ τ' r s F → F.IsDefect ∧
        ∃ H : Sector F (BicolouredNet.identity B), H.IsInvertible := by
  have h₁ := satisfiesZigzag_iff_forall hA hT
    (exists_isZigzag (τ := τ) (τ' := τ') hA hT hr hs hrs hss)
  have h₂ := satisfiesZigzag'_iff_forall hB hT'
    (exists_isZigzag' (τ := τ) (τ' := τ') hB hT' hr hs hrs hss)
  exact ⟨fun h => ⟨h₁.1 h.1, h₂.1 h.2.1⟩, fun h => ⟨h₁.2 h.1, h₂.2 h.2, hr, hs⟩⟩

end Zigzag

end FurtherNotions.DualityWitnesses
