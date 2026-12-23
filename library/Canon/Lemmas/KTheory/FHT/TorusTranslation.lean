/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveTranslates
import Canon.Lemmas.KTheory.FHT.WeylTranslations
import Canon.Lemmas.KTheory.Sections.WallSigns

/-!
# The Weyl groups acting on the extended classes of the open alcove

An element that normalises the torus translates the groups of the twisting over the torus and
moves those of a part with coordinates in a set to those of the part over the preimage.  Let
homomorphisms from the weights to the classes of the open alcove be, up to a sign on each wall
through the origin, the boundaries of classes of the facets that the simple reflections move as
they move the weights.  Then each tuple of elements of the Weyl groups is realised by a
translation that sends the extension of the class of `e^y` to that of `det w • e^(w y)`.

## Main definitions

* `LieStrata.IsCompactFrame.translateTop`: the translation of the groups of the torus.
* `LieStrata.IsCompactFrame.translatePull`: the translation of the groups of a part.
* `LieStrata.IsFactorFrame.wallBoundary`: the boundary from a facet to the open alcove.

## Main results

* `LieStrata.IsFactorFrame.exists_translateTop_pushTop`: the action of the Weyl groups.
-/

open Topology Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000

namespace IsCompactFrame

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) K P)
  {g g' : G} {A A' : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
  (hg : ∀ y, hF.torusElement (A y) = g * hF.torusElement y * g⁻¹)
  (hg' : ∀ y, hF.torusElement (A' y) = g' * hF.torusElement y * g'⁻¹)

include hg

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The translation by a normalising element, as a map of twistings over the homeomorphism. -/
theorem isBundleMapAlong_translateHomeomorph :
    IsBundleMapAlong (hF.conjHom (hF.conj_mem_torusGroup hg)) (hF.torusTwisting τ)
      (hF.torusTwisting τ) (hF.translateHomeomorph hg)
      (fun p => ⟨g • p.1, show τ.proj (g • p.1) ∈ hF.torusPart by
        rw [τ.proj_smul]
        exact hF.conj_mem_torusGroup hg _ p.2⟩) :=
  hF.isBundleMapAlong_translate τ (hF.conj_mem_torusGroup hg)

/-- **The translation of the groups of the torus.** -/
def translateTop (d : ℕ) :
    (hF.torusTwisting τ).PartK ⊤ d →+ (hF.torusTwisting τ).PartK ⊤ d :=
  (hF.isBundleMapAlong_translateHomeomorph τ hg).translateK (hF.continuous_conjHom _) d

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A translation maps the part over the preimage to the part. -/
theorem mapsTo_translateHomeomorph {s t : Set (ι → ℝ)} (hst : A ⁻¹' s = t) :
    Set.MapsTo (hF.translateHomeomorph hg) (hF.torusImage t : Set hF.torusPart)
      (hF.torusImage s) := fun _ hx =>
  (hF.translateHomeomorph_mem_iff hg).2 (hst.symm ▸ hx)

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- Only the part over the preimage is mapped to the part. -/
theorem mem_of_translateHomeomorph_mem {s t : Set (ι → ℝ)} (hst : A ⁻¹' s = t) (x : hF.torusPart)
    (hx : hF.translateHomeomorph hg x ∈ hF.torusImage s) : x ∈ hF.torusImage t :=
  hst ▸ (hF.translateHomeomorph_mem_iff hg).1 hx

/-- **The translation of the groups of a part with coordinates in a set.** -/
def translatePull {s t : Set (ι → ℝ)} (hst : A ⁻¹' s = t) (d : ℕ) :
    (hF.torusTwisting τ).PartK (hF.torusImage s) d →+
      (hF.torusTwisting τ).PartK (hF.torusImage t) d :=
  (hF.isBundleMapAlong_translateHomeomorph τ hg).pullK (hF.continuous_conjHom _)
    (hF.mapsTo_translateHomeomorph hg hst)
    (isProperMap_restrict_homeomorph _ _ (hF.mem_of_translateHomeomorph_mem hg hst)) d

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
include hg' in
/-- The product induces the composite. -/
theorem torusElement_mul_apply (y : ι → ℝ) :
    hF.torusElement ((A * A') y) = g * g' * hF.torusElement y * (g * g')⁻¹ := by
  rw [LinearEquiv.mul_apply, hg, hg']
  group

omit [DecidableEq ι] in
include hg' in
/-- **Translations compose.** -/
private theorem translateTop_translateTop (d : ℕ) (x : (hF.torusTwisting τ).PartK ⊤ d) :
    hF.translateTop τ hg' d (hF.translateTop τ hg d x) =
      hF.translateTop τ (hF.torusElement_mul_apply hg hg') d x := by
  refine (IsBundleMapAlong.translateK_translateK _ _ _ _ d x).trans
    (IsBundleMapAlong.translateK_congr _ _ _ _ ?_ ?_ ?_ d x)
  · refine MonoidHom.ext fun k => Subtype.ext ?_
    show g * (g' * (k : G) * g'⁻¹) * g⁻¹ = g * g' * (k : G) * (g * g')⁻¹
    group
  · exact Homeomorph.ext fun z => Subtype.ext (mul_smul g g' z.1).symm
  · exact funext fun p => Subtype.ext (mul_smul g g' p.1).symm

omit hg [DecidableEq ι] in
/-- The translation by the identity is the identity. -/
private theorem translateTop_one (h1 : ∀ y, hF.torusElement ((1 : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) y) =
    1 * hF.torusElement y * 1⁻¹) (d : ℕ) (x : (hF.torusTwisting τ).PartK ⊤ d) :
    hF.translateTop τ h1 d x = x := by
  have hid : IsBundleMapAlong (MonoidHom.id hF.torusGroup) (hF.torusTwisting τ)
      (hF.torusTwisting τ) (Homeomorph.refl hF.torusPart) id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine (IsBundleMapAlong.translateK_congr _ hid _ continuous_id ?_ ?_ ?_ d x).trans
    (hid.translateK_refl d x)
  · refine MonoidHom.ext fun k => Subtype.ext ?_
    show (1 : G) * (k : G) * 1⁻¹ = (k : G)
    group
  · exact Homeomorph.ext fun z => Subtype.ext (one_smul G z.1)
  · exact funext fun p => Subtype.ext (one_smul G p.1)

end IsCompactFrame

/-- Operators that act on the simple reflections with their signs give such operators for every
tuple of elements of the Weyl groups. -/
private theorem exists_signed {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*}
    [∀ j, DecidableEq (I j)] [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {M : Type*}
    [AddCommGroup M] (e : ((∀ j, I j → ℤ) →₀ ℤ) →+ M)
    (p : (∀ j, (C j).weylGroup) → (M → M) → Prop) (h1 : p 1 id)
    (hstep : ∀ (j : J) (i : I j), ∃ T : M → M,
      (∀ f, T (e f) =
          -e (f.mapDomain fun y => Function.update y j ((C j).simpleReflection i (y j)))) ∧
        ∀ w R, p w R → p (Pi.mulSingle j ⟨_, (C j).simpleReflectionEquiv_mem i⟩ * w) (T ∘ R))
    (w : ∀ j, (C j).weylGroup) :
    ∃ R, p w R ∧
      ∀ y, R (e (Finsupp.single y 1)) = e (Finsupp.single (weylApply C w y) (weylSign C w)) := by
  revert w
  refine weylTuple_induction (C := C) ⟨id, h1, fun y => ?_⟩ fun j i w hw => ?_
  · rw [show weylApply C 1 y = y from funext fun _ => rfl,
      show weylSign C 1 = 1 by simp [weylSign], id]
  · obtain ⟨R, hR, hval⟩ := hw
    obtain ⟨T, hT, hp⟩ := hstep j i
    refine ⟨T ∘ R, hp w R hR, fun y => ?_⟩
    rw [Function.comp_apply, hval, hT, Finsupp.mapDomain_single, ← map_neg, ← Finsupp.single_neg,
      weylApply_mulSingle_mul, weylSign_mulSingle_mul]

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L}
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P]

namespace IsFactorFrame

variable (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)
  (τ : CompactOperatorBundle G (Conjugation G) K P)

include h

/-- A facet is fixed by the reflection in its wall. -/
theorem preimage_facet (j : J) (i : I j) :
    h.simpleReflection j i ⁻¹' h.cellSet {⟨j, some i⟩} = h.cellSet {⟨j, some i⟩} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h0 := h.wallForm_eq_zero_of_mem_facet hx
    rw [h.wallForm_simpleReflection, neg_eq_zero] at h0
    rwa [Set.mem_preimage, h.simpleReflection_apply_of_eq h0] at hx
  · rwa [Set.mem_preimage, h.simpleReflection_apply_of_eq (h.wallForm_eq_zero_of_mem_facet hx)]

/-- The alcove, its mirror image and their facet form an open part of the torus. -/
theorem isOpen_torusImage_union (j : J) (i : I j) :
    IsOpen ((h.toIsCompactFrame.torusImage (h.cellSet ∅) ⊔
      h.toIsCompactFrame.torusImage (h.simpleReflection j i ⁻¹' h.cellSet ∅) ⊔
      h.toIsCompactFrame.torusImage (h.cellSet {⟨j, some i⟩}) :
        SubMulAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.torusPart) :
      Set h.toIsCompactFrame.torusPart) := by
  have := h.toIsCompactFrame.isOpen_torusImage (h.isOpen_union_facet j i)
  convert this using 1
  show _ ∪ _ ∪ _ = h.toIsCompactFrame.torusMap '' _
  rw [Set.image_union, Set.image_union]
  rfl

/-- The open preimage of the open alcove under a reflection. -/
theorem isOpen_preimage_cellSet_empty (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)) :
    IsOpen (A ⁻¹' h.cellSet ∅) :=
  h.isOpen_cellSet_empty.preimage A.toLinearMap.continuous_of_finiteDimensional

/-- The two sides of a facet are apart. -/
theorem disjoint_sides (j : J) (i : I j) :
    Disjoint (h.toIsCompactFrame.torusImage (h.cellSet ∅) : Set h.toIsCompactFrame.torusPart)
      (h.toIsCompactFrame.torusImage (h.simpleReflection j i ⁻¹' h.cellSet ∅)) := by
  have := h.disjoint_translates (one_mem _) (h.toIsCompactFrame.alcoveSystem.reflection_mem _
    (h.toIsCompactFrame.alcoveSystem.simple_mem ⟨j, i⟩)) (h.simpleReflection_ne_one j i).symm
  rwa [LinearEquiv.coe_one, Set.preimage_id] at this

/-- A side of a facet is locally closed with it. -/
theorem locallyCompactSpace_facet (j : J) (i : I j) :
    LocallyCompactSpace (h.toIsCompactFrame.torusImage (h.cellSet ∅) ⊔
      h.toIsCompactFrame.torusImage (h.cellSet {⟨j, some i⟩}) :
        SubMulAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.torusPart) :=
  (isLocallyClosed_side
    (h.toIsCompactFrame.isOpen_torusImage (h.isOpen_preimage_cellSet_empty _))
    (h.isOpen_torusImage_union j i)
    (h.disjoint_sides j i) (h.disjoint_facet j i).2).locallyCompactSpace

/-- **The boundary from a facet on a wall through the origin to the open alcove.** -/
def wallBoundary (j : J) (i : I j) (d : ℕ) :
    (h.toIsCompactFrame.torusTwisting τ).PartK
        (h.toIsCompactFrame.torusImage (h.cellSet {⟨j, some i⟩})) (d + 1) →+
      (h.toIsCompactFrame.torusTwisting τ).PartK
        (h.toIsCompactFrame.torusImage (h.cellSet ∅)) d :=
  have := h.locallyCompactSpace_facet j i
  (isCut_side (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty)
    (h.disjoint_facet j i).1).boundary d

/-- **The simple reflection at a wall.** -/
private theorem translateTop_pushTop_simple {d : ℕ}
    (c : ((∀ j, I j → ℤ) →₀ ℤ) →+ (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet ∅)) d)
    (j : J) (i : I j) {g : G}
    (hg : ∀ y, h.toIsCompactFrame.torusElement (h.simpleReflection j i y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (z : ((∀ j, I j → ℤ) →₀ ℤ) →+ (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet {⟨j, some i⟩})) (d + 1))
    (ε : ℤ) (hc : ∀ f, c f = ε • h.wallBoundary τ j i d (z f))
    (hz : ∀ f, h.toIsCompactFrame.translatePull τ hg (h.preimage_facet j i) (d + 1) (z f) =
      z (f.mapDomain fun y => Function.update y j ((C j).simpleReflection i (y j))))
    (f : (∀ j, I j → ℤ) →₀ ℤ) :
    h.toIsCompactFrame.translateTop τ hg d ((h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d (c f)) =
      -(h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
        (c (f.mapDomain fun y => Function.update y j ((C j).simpleReflection i (y j)))) := by
  have hd := h.disjoint_sides j i
  have := h.locallyCompactSpace_facet j i
  have : LocallyCompactSpace
      (h.toIsCompactFrame.torusImage (h.simpleReflection j i ⁻¹' h.cellSet ∅) ⊔
        h.toIsCompactFrame.torusImage (h.cellSet {⟨j, some i⟩}) :
          SubMulAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.torusPart) :=
    (isLocallyClosed_side (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty)
      (by rw [sup_comm (h.toIsCompactFrame.torusImage (h.simpleReflection j i ⁻¹' h.cellSet ∅))]
          exact h.isOpen_torusImage_union j i)
      hd.symm (h.disjoint_facet j i).1).locallyCompactSpace
  exact (h.toIsCompactFrame.isBundleMapAlong_translateHomeomorph τ hg).translateK_pushTop_eq_neg
    (h.toIsCompactFrame.continuous_conjHom _)
    (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty)
    (h.toIsCompactFrame.isOpen_torusImage (h.isOpen_preimage_cellSet_empty _))
    (h.isOpen_torusImage_union j i) hd (h.disjoint_facet j i).1 (h.disjoint_facet j i).2
    (h.toIsCompactFrame.mapsTo_translateHomeomorph hg rfl)
    (h.toIsCompactFrame.mem_of_translateHomeomorph_mem hg rfl)
    (h.toIsCompactFrame.mapsTo_translateHomeomorph hg (h.preimage_facet j i))
    (h.toIsCompactFrame.mem_of_translateHomeomorph_mem hg (h.preimage_facet j i)) d c z ε hc
    (Finsupp.mapDomain.addMonoidHom fun y =>
      Function.update y j ((C j).simpleReflection i (y j))) hz f

/-- The classes are, up to a sign on each wall through the origin, boundaries of classes of the
facet which the simple reflection moves as it moves the weights. -/
def AreWallBoundaries {d : ℕ}
    (c : ((∀ j, I j → ℤ) →₀ ℤ) →+ (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet ∅)) d) : Prop :=
  ∀ (j : J) (i : I j), ∃ (g : G)
    (hg : ∀ y, h.toIsCompactFrame.torusElement (h.simpleReflection j i y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (z : ((∀ j, I j → ℤ) →₀ ℤ) →+ (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet {⟨j, some i⟩})) (d + 1))
    (ε : ℤ), (∀ f, c f = ε • h.wallBoundary τ j i d (z f)) ∧
      ∀ f, h.toIsCompactFrame.translatePull τ hg (h.preimage_facet j i) (d + 1) (z f) =
        z (f.mapDomain fun y => Function.update y j ((C j).simpleReflection i (y j)))

/-- Translations realise every tuple of elements of the Weyl groups and move the extensions of
the classes as it moves the weights, times its sign. -/
def ActsWithSigns {d : ℕ}
    (c : ((∀ j, I j → ℤ) →₀ ℤ) →+ (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet ∅)) d) : Prop :=
  ∀ w : ∀ j, (C j).weylGroup,
    ∃ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
      (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
        g * h.toIsCompactFrame.torusElement y * g⁻¹),
      A ∈ h.toIsCompactFrame.torusNormalizer ∧ IsWeylTranspose w A ∧
        ∀ y, h.toIsCompactFrame.translateTop τ hg d
          ((h.toIsCompactFrame.torusTwisting τ).pushTop
            (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
            (c (Finsupp.single y 1))) =
          (h.toIsCompactFrame.torusTwisting τ).pushTop
            (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
            (c (Finsupp.single (weylApply C w y) (weylSign C w)))

/-- **The Weyl groups act on the extended classes with their signs.** -/
theorem exists_translateTop_pushTop {d : ℕ}
    {c : ((∀ j, I j → ℤ) →₀ ℤ) →+ (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet ∅)) d}
    (hwall : h.AreWallBoundaries τ c) : h.ActsWithSigns τ c := by
  intro w
  have key := exists_signed (C := C)
    (((h.toIsCompactFrame.torusTwisting τ).pushTop
      (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d).comp c)
    (fun w R => ∃ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
      (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
        g * h.toIsCompactFrame.torusElement y * g⁻¹),
      A ∈ h.toIsCompactFrame.torusNormalizer ∧ IsWeylTranspose w A ∧
        ⇑(h.toIsCompactFrame.translateTop τ hg d) = R)
    ⟨1, 1, fun y => by simp, one_mem _, isWeylTranspose_one,
      funext fun x => h.toIsCompactFrame.translateTop_one τ _ d x⟩
  have hstep := key fun j i => (hwall j i).elim fun s h₁ => h₁.elim fun hs h₂ =>
    h₂.elim fun z h₃ => h₃.elim fun ε hcz =>
      ⟨h.toIsCompactFrame.translateTop τ hs d,
        fun f => h.translateTop_pushTop_simple τ c j i hs z ε hcz.1 hcz.2 f,
        fun _ R hR => hR.elim fun g h₄ => h₄.elim fun A h₅ => h₅.elim fun hg h₆ =>
          ⟨g * s, A * h.simpleReflection j i, h.toIsCompactFrame.torusElement_mul_apply hg hs,
            mul_mem h₆.1 (h.toIsCompactFrame.alcoveSystem.reflection_mem _
              (h.toIsCompactFrame.alcoveSystem.simple_mem ⟨j, i⟩)),
            (isWeylTranspose_reflection h j i).mul h₆.2.1,
            funext fun x => (h.toIsCompactFrame.translateTop_translateTop τ hg hs d x).symm.trans
              (congrArg (h.toIsCompactFrame.translateTop τ hs d) (congrFun h₆.2.2 x))⟩⟩
  exact (hstep w).elim fun R h' => h'.1.imp fun g => Exists.imp fun A => Exists.imp fun hg h₆ =>
    ⟨h₆.1, h₆.2.1, fun y => (congrFun h₆.2.2 _).trans (h'.2 y)⟩

end IsFactorFrame

end LieStrata
