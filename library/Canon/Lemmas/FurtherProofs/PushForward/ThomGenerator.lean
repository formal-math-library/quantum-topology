/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.KTheory.SplitAugmentation
import Canon.Lemmas.KTheory.TwistingClasses
import Canon.Lemmas.FurtherProofs.PushForward.RepMultiples
import Canon.Lemmas.FurtherProofs.PushForward.ThomImage

/-!
# Thom classes are free generators

The classes of functions on a representation of a power of a simply connected compact group are the
multiples of the Thom class by classes of representations, each in one way.

## Main definitions

* `KTheory.IsFreeGenerator`: the classes with this property.

## Main results

* `KTheory.IsFreeGenerator.mul_thomClass`, `KTheory.isFreeGenerator_thomClass`: **Thom classes are
  free generators**, and so are their products with free generators.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

open CompactOperatorBundle FurtherProofs.CoherentStates

/-- Every class is a multiple of `u` by exactly one class of representations. -/
def IsFreeGenerator {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] (u : ScalarK G V) :
    Prop :=
  u ∈ (trivialTwisting G V ℂ).twistedK ∧
    ∀ z ∈ (trivialTwisting G V ℂ).twistedK, ∃! r, repAct r u = z

/-- Multiplying with the trivial representation changes nothing. -/
theorem repAct_repOne_right {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) : repAct r (repOne G) = r :=
  equivariantK0.eq_of_character_eq fun g => (character_k0Product _ g r (repOne G)).trans (by
    rw [character_repOne, mul_one])

section point

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Y] [Unique Y] [CompactSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **The unit of a point** is a free generator. -/
theorem isFreeGenerator_unitClass : IsFreeGenerator (trivialTwisting G Y ℂ).unitClass := by
  let σ := trivialTwisting G Y ℂ
  let p : (trivialProjectiveRep G ℂ).Frames Y := unitFrame G default
  have hp : ∀ g : G, g • σ.proj p = σ.proj p := fun g => Subsingleton.elim _ _
  let c : Unitization ℂ σ.sectionAlgebra := σ.unitSection
  have hcc : c * c = c :=
    (Unitization.inr_mul ℂ _ _).symm.trans (congrArg _ (Subtype.ext (funext fun _ => mul_one _)))
  have hc : ∀ g, σ.action g c = c := fun g => (σ.action_inr g σ.unitSection).trans rfl
  have hv : σ.valueAt p c = 1 := by simp [c, valueAt_apply, unitSection]
  have hsec : ∀ s : σ.sectionAlgebra, s = s.1 p 1 • σ.unitSection := fun s =>
    Subtype.ext (funext fun q => (σ.apply_eq_of_proj_eq s (q := p) (Subsingleton.elim _ _)).trans
      (ContinuousLinearMap.ext_ring (mul_one (s.1 p 1)).symm))
  obtain ⟨e, -, he⟩ := equivariantK0.exists_addEquiv_ker (σ.valueAt p) (σ.valueAt_action hp)
    (equivariantK0.smulIdempotent c hcc)
    (fun g a => (by rw [map_smul, hc] : a • c = σ.action g (a • c)))
    (Unitization.fstHom ℂ σ.sectionAlgebra) σ.fstHom_action
    (fun a => (by rw [map_smul, hv, smul_eq_mul, mul_one] : σ.valueAt p (a • c) = a))
    (fun a => (by simp [c] : Unitization.fstHom ℂ σ.sectionAlgebra (a • c) = 0)) fun r => by
      change r = σ.valueAt p r • c + r.fst • (1 - (1 : ℂ) • c)
      refine Unitization.ext (by simp [c, sub_eq_add_neg]) (Eq.trans (hsec r.snd) ?_)
      rw [valueAt_apply, sub_eq_add_neg]
      simp only [c, Unitization.snd_add, Unitization.snd_smul, Unitization.snd_neg,
        Unitization.snd_one, Unitization.snd_inr]
      module
  have hmem : σ.unitClass ∈ σ.twistedK := (equivariantK0.map_of _ _ _).trans
    (equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun _ _ =>
      Unitization.fst_inr ℂ σ.unitSection))
  let B := σ.restrictPoint p hp
  have hB : ∀ r z, B (repAct r z) = repAct r (B z) := fun r z => map_repAct _ _ r z
  have h1 : B σ.unitClass = repOne G := equivariantK0.eq_of_character_eq fun g => by
    rw [character_repOne]
    refine (congrArg (equivariantK0.character g) (equivariantK0.map_of _ _ _)).trans
      ((equivariantK0.character_of g _).trans ((Fin.sum_univ_one _).trans (Eq.trans ?_ hv)))
    exact congrFun (congrFun (Matrix.one_mul (Matrix.of fun _ _ : Fin 1 => σ.valueAt p c)) 0) 0
  have hinj : ∀ z ∈ σ.twistedK, ∀ z' ∈ σ.twistedK, B z = B z' → z = z' := fun z hz z' hz' h =>
    congrArg Subtype.val (e.symm.injective (((he ⟨z, hz⟩).trans h).trans (he ⟨z', hz'⟩).symm))
  refine ⟨hmem, fun z hz => ⟨B z, hinj _ (repAct_mem_twistedK hmem _) z hz ?_, fun r hr => ?_⟩⟩
  · rw [hB, h1, repAct_repOne_right]
  · rw [← hr, hB, h1, repAct_repOne_right]

end point

/-- **Isomorphic twistings** have isomorphic groups. -/
theorem CompactOperatorBundle.IsBundleMap.exists_pushEquiv {G X H P P' : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
    [MulAction G P'] {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X H P'}
    {F : P → P'} {F' : P' → P} (hb : IsBundleMap τ τ' id F) (hb' : IsBundleMap τ' τ id F')
    (h : ∀ p, F' (F p) = p) (h' : ∀ p, F (F' p) = p) :
    ∃ e : equivariantK0 τ.action ≃+ equivariantK0 τ'.action, (∀ z, e z = hb.push .id z) ∧
      ∀ z, e z ∈ τ'.twistedK ↔ z ∈ τ.twistedK := by
  have e₁ : ∀ z, hb'.push .id (hb.push .id z) = z := fun z =>
    (hb'.push_push .id hb .id z).trans ((hb'.comp hb).push_eq_self _ h z)
  have e₂ : ∀ z, hb.push .id (hb'.push .id z) = z := fun z =>
    (hb.push_push .id hb' .id z).trans ((hb.comp hb').push_eq_self _ h' z)
  refine ⟨{ hb.push .id with invFun := hb'.push .id, left_inv := e₁, right_inv := e₂ },
    fun _ => rfl, fun z => ⟨fun hz => ?_, hb.push_mem_twistedK .id⟩⟩
  exact e₁ z ▸ hb'.push_mem_twistedK .id hz

section product

variable {K X V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [T2Space X] [MulAction K X] [ContinuousSMul K X] [AddCommGroup V]
  [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction K V] [ContinuousSMul K V] {q : V → ℝ}
  (S : SpinorModule K V q)

/-- Products of functions and Thom images of classes of functions. -/
theorem exists_push_isThomImage : ∃ (f : EquivariantMap K X X)
    (p₁ : ScalarK K X ≃+ equivariantK0 ((trivialTwisting K X ℂ).pullback f).action)
    (p : ScalarK K (X × V) ≃+
      equivariantK0 ((trivialTwisting K X ℂ).pullback (compFst (V := V) f)).action),
    (∀ x, p₁ x ∈ ((trivialTwisting K X ℂ).pullback f).twistedK ↔
      x ∈ (trivialTwisting K X ℂ).twistedK) ∧
    (∀ z, p z ∈ ((trivialTwisting K X ℂ).pullback (compFst (V := V) f)).twistedK ↔
      z ∈ (trivialTwisting K (X × V) ℂ).twistedK) ∧
    ∀ {x z}, (trivialPairing K X V).IsProduct x S.thomClass z →
      (trivialTwisting K X ℂ).IsThomImage f S (p₁ x) (p z) := by
  let τ := trivialTwisting K X ℂ
  let f : EquivariantMap K X X := ⟨ContinuousMap.id X, fun _ _ => rfl⟩
  have hb₁ : IsBundleMap τ (τ.pullback f) id
      fun p : (trivialProjectiveRep K ℂ).Frames X => ⟨(p.1, p), rfl⟩ :=
    ⟨by fun_prop, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hb₁' : IsBundleMap (τ.pullback f) τ id fun p => p.1.2 :=
    ⟨continuous_snd.comp continuous_subtype_val, fun p => p.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩
  have hb : IsBundleMap (trivialTwisting K (X × V) ℂ) (τ.pullback (compFst (V := V) f)) id
      fun p : (trivialProjectiveRep K ℂ).Frames (X × V) => ⟨(p.1, (p.1.1, p.2)), rfl⟩ :=
    ⟨by fun_prop, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hb' : IsBundleMap (τ.pullback (compFst (V := V) f)) (trivialTwisting K (X × V) ℂ) id
      fun p => (p.1.1, p.1.2.2) :=
    ⟨by fun_prop, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hb₂ : IsBundleMap (trivialTwisting K V ℂ) (trivialTwisting K V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨p₁, hp₁, hp₁'⟩ := hb₁.exists_pushEquiv hb₁' (fun _ => rfl)
    fun p => Subtype.ext (Prod.ext p.2.symm rfl)
  obtain ⟨p, hp, hp'⟩ := hb.exists_pushEquiv hb' (fun _ => rfl)
    fun p => Subtype.ext (Prod.ext rfl (Prod.ext p.2 rfl))
  refine ⟨f, p₁, p, hp₁', hp', fun {x z} h => ?_⟩
  have h' := h.push (μ' := τ.scalarPairing f) hb₁ hb₂ hb .id .id .id rfl rfl (fun _ _ => rfl)
    (Homeomorph.refl _).isHomeomorph fun _ => rfl
  rw [hb₂.push_eq_self _ fun _ => rfl] at h'
  rwa [hp₁, hp]

/-- **The Thom isomorphism of functions**: every class on `X × V` is the product of exactly one
class on `X` with the Thom class. -/
theorem existsUnique_isProduct_thomClass
    (h : ∀ (f : EquivariantMap K X X)
      (z : ((trivialTwisting K X ℂ).pullback (compFst (V := V) f)).twistedK),
      ∃! y : ((trivialTwisting K X ℂ).pullback f).twistedK,
        (trivialTwisting K X ℂ).IsThomImage f S y z)
    {z : ScalarK K (X × V)} (hz : z ∈ (trivialTwisting K (X × V) ℂ).twistedK) :
    ∃! x, x ∈ (trivialTwisting K X ℂ).twistedK ∧
      (trivialPairing K X V).IsProduct x S.thomClass z := by
  obtain ⟨f, p₁, p, hp₁, hp, hS⟩ := exists_push_isThomImage (X := X) S
  obtain ⟨y, hy, hy'⟩ := h f ⟨p z, (hp z).2 hz⟩
  have hx : p₁.symm y.1 ∈ (trivialTwisting K X ℂ).twistedK :=
    (hp₁ _).1 ((p₁.apply_symm_apply y.1).symm ▸ y.2)
  refine ⟨p₁.symm y.1, ⟨hx, ?_⟩, fun x hx => ?_⟩
  · obtain ⟨w, hw, -⟩ := (trivialPairing K X V).existsUnique_isProduct IsHomeomorph.id hx
      S.augmentation_thomClass_eq_zero
    have h := hS hw
    rw [p₁.apply_symm_apply] at h
    exact p.injective (Pairing.IsProduct.unique h hy) ▸ hw
  · have e := congrArg Subtype.val (hy' ⟨p₁ x, (hp₁ x).2 hx.1⟩ (hS hx.2))
    exact (p₁.symm_apply_apply x).symm.trans (congrArg p₁.symm e)

variable {S} in
/-- **Products with the Thom class** of free generators are free generators. -/
theorem IsFreeGenerator.of_isProduct_thomClass {u₁ : ScalarK K X} (hu₁ : IsFreeGenerator u₁)
    (h : ∀ (f : EquivariantMap K X X)
      (z : ((trivialTwisting K X ℂ).pullback (compFst (V := V) f)).twistedK),
      ∃! y : ((trivialTwisting K X ℂ).pullback f).twistedK,
        (trivialTwisting K X ℂ).IsThomImage f S y z)
    {u : ScalarK K (X × V)} (hu : (trivialPairing K X V).IsProduct u₁ S.thomClass u) :
    IsFreeGenerator u := by
  refine ⟨hu.augmentation_product, fun z hz => ?_⟩
  obtain ⟨x, hx, hx'⟩ := existsUnique_isProduct_thomClass S h hz
  obtain ⟨r, rfl, hr'⟩ := hu₁.2 x hx.1
  refine ⟨r, (hu.repAct r).unique hx.2, fun r' h' => ?_⟩
  exact hr' r' (hx' _ ⟨repAct_mem_twistedK hu₁.1 r', h' ▸ hu.repAct r'⟩)

end product

section transport

variable {K V V' : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace V] [T2Space V] [MulAction K V] [ContinuousSMul K V]
  [TopologicalSpace V'] [T2Space V'] [MulAction K V'] [ContinuousSMul K V']

/-- Free generators correspond along homeomorphisms. -/
theorem IsFreeGenerator.of_scalarPush {e : EquivariantMap K V V'} {e' : EquivariantMap K V' V}
    (he : IsOpenEmbedding e.1) (he' : IsOpenEmbedding e'.1) (h : ∀ v, e'.1 (e.1 v) = v)
    {u : ScalarK K V} (hu : IsFreeGenerator (scalarPush e he u)) : IsFreeGenerator u := by
  have hinv : ∀ z, scalarPush e' he' (scalarPush e he z) = z := fun z =>
    (scalarPush_scalarPush he he' (J'' := e'.compMap e) (he'.comp he) (fun _ => rfl) z).trans
      (scalarPush_id _ h z)
  refine ⟨hinv u ▸ scalarPush_mem_twistedK e' he' hu.1, fun z hz => ?_⟩
  obtain ⟨r, hr, hr'⟩ := hu.2 _ (scalarPush_mem_twistedK e he hz)
  refine ⟨r, ?_, fun r' h' => hr' r' ?_⟩
  · rw [← hinv z, ← hr, scalarPush_repAct, hinv]
  · rw [← h', scalarPush_repAct]

/-- The product with the unit of a point. -/
theorem isProduct_unitClass_scalarPush {Y : Type*} [TopologicalSpace Y] [Unique Y] [CompactSpace Y]
    [T2Space Y] [MulAction K Y] [ContinuousSMul K Y] [AddCommGroup V] [Module ℝ V] {q : V → ℝ}
    (S : SpinorModule K V q) {e : EquivariantMap K V (Y × V)} (he : IsHomeomorph e.1)
    (he' : ∀ v, (e.1 v).2 = v) :
    (trivialPairing K Y V).IsProduct (trivialTwisting K Y ℂ).unitClass S.thomClass
      (scalarPush e he.isOpenEmbedding S.thomClass) := by
  refine Pairing.isProduct_unitClass (trivialPairing K Y V) IsHomeomorph.id (sectionUnitMap
      ((isBundleMap_scalar e).extendSection he.isOpenEmbedding)) (sectionUnitMap_action _
        ((isBundleMap_scalar e).extendSection_translate he.isOpenEmbedding)) (fun y => ?_)
    (fun p r y => ?_) S.graphIdempotent S.oddIdempotent (Equiv.refl _) ?_ fun _ => rfl
  · simp [sectionUnitMap, Unitization.lift_apply, Unitization.algebraMap_eq_inl]
  · have hr : ((trivialPairing K Y V).frame p r : (trivialProjectiveRep K ℂ).Frames (Y × V)) =
        Prod.map e.1 id ((r.1, p.2) : (trivialProjectiveRep K ℂ).Frames V) :=
      Prod.ext (Prod.ext (Subsingleton.elim _ _) (he' r.1).symm) rfl
    have h1 : ∀ s : (trivialTwisting K V ℂ).sectionAlgebra,
        ((isBundleMap_scalar e).extendSection he.isOpenEmbedding s).1
          ((trivialPairing K Y V).frame p r) = s.1 r := fun s => by
      rw [hr]
      exact ((isBundleMap_scalar e).extend_apply_map he.isOpenEmbedding _ _).trans
        ((trivialTwisting K V ℂ).apply_eq_of_proj_eq s rfl)
    have h2 : (sectionUnitMap ((isBundleMap_scalar e).extendSection he.isOpenEmbedding) y).fst =
        y.fst := by
      simp [sectionUnitMap, Unitization.lift_apply, Unitization.algebraMap_eq_inl]
    have h3 : (sectionUnitMap ((isBundleMap_scalar e).extendSection he.isOpenEmbedding) y).snd =
        (isBundleMap_scalar e).extendSection he.isOpenEmbedding y.snd := by
      simp [sectionUnitMap, Unitization.lift_apply, Unitization.algebraMap_eq_inl]
    rw [valueAt_apply, valueAt_apply, h2, h3]
    exact congrArg (fun T : ℂ →L[ℂ] ℂ => y.fst + T 1) (h1 y.snd)
  · show (S.oddProj.map (algebraMap ℂ (Unitization ℂ (trivialTwisting K V ℂ).sectionAlgebra))).map
      (Unitization.fstHom ℂ _) = S.graphMatrix.map (Unitization.fstHom ℂ _)
    rw [S.graphMatrix_map_fst]
    ext a b
    simp

/-- **The Thom class is a free generator** when exterior multiplication by it is bijective over a
point. -/
theorem SpinorModule.isFreeGenerator_thomClass [AddCommGroup V] [Module ℝ V] {q : V → ℝ}
    (S : SpinorModule K V q) (h : ∀ (f : EquivariantMap K (WithTrivialAction K PUnit.{1})
        (WithTrivialAction K PUnit.{1}))
      (z : ((trivialTwisting K _ ℂ).pullback (compFst (V := V) f)).twistedK),
      ∃! y : ((trivialTwisting K _ ℂ).pullback f).twistedK,
        (trivialTwisting K _ ℂ).IsThomImage f S y z) : IsFreeGenerator S.thomClass := by
  let Y := WithTrivialAction K PUnit.{1}
  let e : EquivariantMap K V (Y × V) :=
    ⟨⟨fun v => (default, v), by fun_prop⟩, fun _ _ => Prod.ext (Subsingleton.elim _ _) rfl⟩
  let e' : EquivariantMap K (Y × V) V := ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩
  have he : IsHomeomorph e.1 := (Homeomorph.uniqueProd Y V).symm.isHomeomorph
  have he' : IsHomeomorph e'.1 := (Homeomorph.uniqueProd Y V).isHomeomorph
  exact .of_scalarPush he.isOpenEmbedding he'.isOpenEmbedding (fun _ => rfl)
    (isFreeGenerator_unitClass.of_isProduct_thomClass h
      (isProduct_unitClass_scalarPush S he fun _ => rfl))

end transport

section power

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {k : ℕ} {V : Type} [AddCommGroup V]
  [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction (Fin k → G) V]
  [ContinuousSMul (Fin k → G) V] {q : V → ℝ}

open LieAlgebra.IsKilling in
/-- **Products with a Thom class are free generators**, for a power of a simply connected compact
group. -/
theorem IsFreeGenerator.mul_thomClass (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {X : Type} [TopologicalSpace X] [T2Space X] [MulAction (Fin k → G) X]
    [ContinuousSMul (Fin k → G) X] {u₁ : ScalarK (Fin k → G) X} (hu₁ : IsFreeGenerator u₁)
    {S : SpinorModule (Fin k → G) V q} {u : ScalarK (Fin k → G) (X × V)}
    (hu : (trivialPairing (Fin k → G) X V).IsProduct u₁ S.thomClass u) : IsFreeGenerator u := by
  classical
  obtain ⟨_, _, _, _, _, -, -, hF⟩ := LieStrata.exists_isCompactFrame hG
  exact hu₁.of_isProduct_thomClass (fun f z => existsUnique_isThomImage_pi hF _ f S z) hu

open LieAlgebra.IsKilling in
/-- **The Thom class is a free generator.** -/
theorem isFreeGenerator_thomClass (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (S : SpinorModule (Fin k → G) V q) : IsFreeGenerator S.thomClass := by
  classical
  obtain ⟨_, _, _, _, _, -, -, hF⟩ := LieStrata.exists_isCompactFrame hG
  exact S.isFreeGenerator_thomClass fun f z => existsUnique_isThomImage_pi hF _ f S z

end power

end KTheory
