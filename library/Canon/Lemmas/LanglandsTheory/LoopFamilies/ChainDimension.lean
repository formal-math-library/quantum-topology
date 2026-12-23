import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.ChainMoves.Steps
import Canon.Lemmas.LanglandsTheory.LoopFamilies.ChainCuts
import Canon.Lemmas.LanglandsTheory.LoopFamilies.ChainSteps
import Canon.Lemmas.LanglandsTheory.LoopFamilies.NodeTransport
import Canon.Lemmas.LanglandsTheory.LoopFamilies.SectionImages

/-!
# Semismallness on families of chains of two steps from their specialisations

Let a family of chains at a constant point have sections at the first and last cuts with a constant
loop `g₀` between them, steps of positions `a` and `c` at every rational point, and no isomorphism
of two specialisations that keeps the first section.  Its dimension is at most half of
`⟨2ρ, a + c - ν⟩` for `ν` the position of `g₀`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 5.1.4.

## Main definitions

* `LanglandsTheory.LoopFamilies.HasStepPosition`: the position of the step between two cuts.

## Main results

* `LanglandsTheory.LoopFamilies.exists_ringKrullDim_le_of_specialisations`: semismallness.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode)
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

section Moves

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : ChainPoint.{u, u + 1} X G}
  {n m n' m' N N' : ChainNode C.operation}

/-- Moves read at restricted nodes. -/
theorem isMove_sectionAt {hn : n ≤ N} {hm : m ≤ N} {s : Disc C n ⟶ (C.torsor n).tot}
    {hs : s ≫ (C.torsor n).proj = 𝟙 _} {t : Disc C m ⟶ (C.torsor m).tot}
    {ht : t ≫ (C.torsor m).proj = 𝟙 _} {b : Disc C N ⟶ G} (hb : IsMove hn hm hs ht b)
    (an : n ≤ n') (am : m ≤ m') (aN : N ≤ N') (hn' : n' ≤ N') (hm' : m' ≤ N') :
    IsMove hn' hm' (sectionAt_proj an s hs) (sectionAt_proj am t ht) (discMap aN ≫ b) := by
  have key : ∀ {p q : ChainNode C.operation} (hp : p ≤ q) (hq : q ≤ N')
      (σ : Disc C p ⟶ (C.torsor p).tot) (hσ : σ ≫ (C.torsor p).proj = 𝟙 _),
      sectionAt hq (sectionAt hp σ hσ) (sectionAt_proj hp σ hσ) = sectionAt (hp.trans hq) σ hσ :=
    fun hp hq σ hσ => eq_sectionAt _ _ hσ (sectionAt_proj _ _ _) (by
      rw [← C.restrict_trans hp hq, ← Category.assoc, sectionAt_restrict, Category.assoc,
        sectionAt_restrict, ← Category.assoc, discMap_comp])
  have h := hb.restrict aN
  rw [IsMove] at h ⊢
  rw [key an hn', key am hm']
  exact h

end Moves

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}
  (hC : ∀ i, C.points i = constantPoint x (C.algebra : Type u))
  [Nonempty (FactorisationOperation.Label C.operation)]

/-- The step between two cuts of a chain over the field has position `l`: the loops of the moves
between sections there lie over the orbit of `l`. -/
def HasStepPosition (e : C.algebra ≅ CommAlgCat.of k k) (c c' : ChainNode C.operation)
    (l : Λ →+ ℤ) : Prop :=
  ∀ (h : (FactorisationOperation.colour C.operation).isHecke = true)
    (s : Disc C (aroundAll c ∅) ⟶ (C.torsor (aroundAll c ∅)).tot)
    (hs : s ≫ (C.torsor (aroundAll c ∅)).proj = 𝟙 _)
    (s' : Disc C (aroundAll c' ∅) ⟶ (C.torsor (aroundAll c' ∅)).tot)
    (hs' : s' ≫ (C.torsor (aroundAll c' ∅)).proj = 𝟙 _)
    (b : Disc C (topNode h) ⟶ hopfGroup k H),
    IsMove (le_topNode h c ∅) (le_topNode h c' ∅) hs hs' b →
      loopQuotientPoint k H (CommAlgCat.of k k) (pointMap
        ((groundLaurentSeries e).toAlgHom.comp (topCoordinates hC ht h).toAlgHom) b) ∈ P.arcOrbit l

omit [IsAlgClosed k] [Nonempty (FactorisationOperation.Label C.operation)] in
/-- Coefficients changed to the field and back. -/
theorem pointsMap_ground (z : C.algebra ⟶ CommAlgCat.of k k) (g : LoopGroup k H k) :
    pointsMap k H (LaurentSeries.mapCoeffAlgHom z.hom)
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k C.algebra)) g) = g := by
  rw [← pointsMap_comp, ← LaurentSeries.mapCoeffAlgHom_comp,
    show z.hom.comp (Algebra.ofId k C.algebra) = AlgHom.id k k from Subsingleton.elim _ _,
    LaurentSeries.mapCoeffAlgHom_id]
  rfl

section Specialisations

variable {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
  (hA : ∀ i, A.points i = constantPoint x (A.algebra : Type u))
  (hB : ∀ i, B.points i = constantPoint x (B.algebra : Type u))
  [Nonempty (FactorisationOperation.Label A.operation)]
  [Nonempty (FactorisationOperation.Label B.operation)]

/-- Along a morphism the moves in coordinates change by the map of algebras. -/
theorem pointMap_imageMap (f : ChainPoint.Hom A B)
    {h : (FactorisationOperation.colour A.operation).isHecke = true}
    {h' : (FactorisationOperation.colour B.operation).isHecke = true}
    (hT : topNode h ≤ (topNode h').lift f.operation) {c : ChainNode A.operation}
    {d : ChainNode B.operation} (hc : aroundAll c ∅ ≤ (aroundAll d ∅).lift f.operation)
    {S : CommAlgCat.{u} k} (w : B.algebra ⟶ S) (b : Disc A (topNode h) ⟶ hopfGroup k H) :
    pointMap ((LaurentSeries.mapCoeffAlgHom w.hom).comp (topCoordinates hB ht h').toAlgHom)
        (imageMap f hT ≫ b) =
      pointsMap k H (LaurentSeries.mapCoeffAlgHom (f.map ≫ w).hom)
        (pointMap (topCoordinates hA ht h).toAlgHom b) := by
  refine (pointMap_comp_testHom _ _ _).trans ?_
  rw [AlgHom.comp_assoc, topCoordinates_comp hA ht hB (imageHom f hT)
      (imageHom f hc : cutDisc A ⟶ cutDisc B) ((imageHom_map _ _).trans (imageHom_map _ _).symm),
    ← AlgHom.comp_assoc, imageHom_map, ← LaurentSeries.mapCoeffAlgHom_comp, ← pointMap_comp]
  rfl

/-- Over the field the coordinates of the isomorphism are those of its map. -/
theorem groundLaurentSeries_comp (e : A.algebra ≅ CommAlgCat.of k k)
    {h : (FactorisationOperation.colour A.operation).isHecke = true} :
    ((topCoordinates hA ht h).trans (groundLaurentSeries e)).toAlgHom =
      (LaurentSeries.mapCoeffAlgHom e.hom.hom).comp (topCoordinates hA ht h).toAlgHom :=
  rfl

/-- Restriction in the coordinates over the field. -/
theorem groundCoordinates_restrict (e : A.algebra ≅ CommAlgCat.of k k)
    {h : (FactorisationOperation.colour A.operation).isHecke = true} (c : ChainNode A.operation)
    (q : functionsFunctor.obj ((aroundAll c ∅).disc A.points)) :
    ((topCoordinates hA ht h).trans (groundLaurentSeries e))
        ((functionsFunctor.map (ChainNode.discHom A.disjoint (le_topNode h c ∅))).hom q) =
      LaurentSeries.ofPowerSeriesAlgHom k k
        (((cutCoordinates hA ht c).trans (groundPowerSeries e)) q) := by
  have h₁ : topCoordinates hA ht h
      ((functionsFunctor.map (ChainNode.discHom A.disjoint (le_topNode h c ∅))).hom q) =
      LaurentSeries.ofPowerSeriesAlgHom k A.algebra (cutCoordinates hA ht c q) :=
    DFunLike.congr_fun (topCoordinates_restrict hA ht) q
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h₁]
  exact DFunLike.congr_fun (ofPowerSeriesAlgHom_mapAlgHom k e.hom) _

include hA ht in
/-- The bundle at a cut of a chain over the field has a section. -/
theorem exists_cutSection [CharZero k] [Algebra.FiniteType k H] (e : A.algebra ≅ CommAlgCat.of k k)
    (c : ChainNode A.operation) :
    ∃ σ : Disc A (aroundAll c ∅) ⟶ (A.torsor (aroundAll c ∅)).tot,
      σ ≫ (A.torsor (aroundAll c ∅)).proj = 𝟙 _ :=
  exists_torsor_section ((cutCoordinates hA ht c).trans (groundPowerSeries e))
    (A.torsor (aroundAll c ∅))

/-- **Chains over the field with one class of the first loop and one whole are related** by a
morphism that takes the first section to the first. -/
theorem exists_chainHom_of_step_class {eA : A.algebra ≅ CommAlgCat.of k k}
    {eB : B.algebra ≅ CommAlgCat.of k k} {o : A.operation ⟶ B.operation}
    {h : (FactorisationOperation.colour A.operation).isHecke = true}
    {h' : (FactorisationOperation.colour B.operation).isHecke = true}
    (hT : (topNode h').lift o = topNode h) {c₀ c₁ c₂ : ChainNode A.operation}
    {d₀ d₁ d₂ : ChainNode B.operation} (e₀ : (aroundAll d₀ ∅).lift o = aroundAll c₀ ∅)
    (e₁ : (aroundAll d₁ ∅).lift o = aroundAll c₁ ∅) (e₂ : (aroundAll d₂ ∅).lift o = aroundAll c₂ ∅)
    (hcuts : ∀ c, aroundAll c ∅ = aroundAll d₀ ∅ ∨ aroundAll c ∅ = aroundAll d₁ ∅ ∨
      aroundAll c ∅ = aroundAll d₂ ∅)
    {sA : Disc A (aroundAll c₀ ∅) ⟶ (A.torsor (aroundAll c₀ ∅)).tot}
    {hsA : sA ≫ (A.torsor (aroundAll c₀ ∅)).proj = 𝟙 _}
    {tA : Disc A (aroundAll c₁ ∅) ⟶ (A.torsor (aroundAll c₁ ∅)).tot}
    {htA : tA ≫ (A.torsor (aroundAll c₁ ∅)).proj = 𝟙 _}
    {rA : Disc A (aroundAll c₂ ∅) ⟶ (A.torsor (aroundAll c₂ ∅)).tot}
    {hrA : rA ≫ (A.torsor (aroundAll c₂ ∅)).proj = 𝟙 _}
    {sB : Disc B (aroundAll d₀ ∅) ⟶ (B.torsor (aroundAll d₀ ∅)).tot}
    {hsB : sB ≫ (B.torsor (aroundAll d₀ ∅)).proj = 𝟙 _}
    {tB : Disc B (aroundAll d₁ ∅) ⟶ (B.torsor (aroundAll d₁ ∅)).tot}
    {htB : tB ≫ (B.torsor (aroundAll d₁ ∅)).proj = 𝟙 _}
    {rB : Disc B (aroundAll d₂ ∅) ⟶ (B.torsor (aroundAll d₂ ∅)).tot}
    {hrB : rB ≫ (B.torsor (aroundAll d₂ ∅)).proj = 𝟙 _}
    {b₁ b : Disc A (topNode h) ⟶ hopfGroup k H} {b₁' b' : Disc B (topNode h') ⟶ hopfGroup k H}
    (hA₁ : IsMove (le_topNode h c₀ ∅) (le_topNode h c₁ ∅) hsA htA b₁)
    (hA₂ : IsMove (le_topNode h c₀ ∅) (le_topNode h c₂ ∅) hsA hrA b)
    (hB₁ : IsMove (le_topNode h' d₀ ∅) (le_topNode h' d₁ ∅) hsB htB b₁')
    (hB₂ : IsMove (le_topNode h' d₀ ∅) (le_topNode h' d₂ ∅) hsB hrB b')
    (hclass : loopQuotientPoint k H (CommAlgCat.of k k)
        (pointMap ((topCoordinates hA ht h).trans (groundLaurentSeries eA)).toAlgHom b₁) =
      loopQuotientPoint k H (CommAlgCat.of k k)
        (pointMap ((topCoordinates hB ht h').trans (groundLaurentSeries eB)).toAlgHom b₁'))
    (hwhole : pointMap ((topCoordinates hA ht h).trans (groundLaurentSeries eA)).toAlgHom b =
      pointMap ((topCoordinates hB ht h').trans (groundLaurentSeries eB)).toAlgHom b') :
    ∃ χ : ChainPoint.Hom A B, χ.operation = o ∧ χ.map = eA.hom ≫ eB.inv ∧
      ∀ hχ : aroundAll c₀ ∅ ≤ (aroundAll d₀ ∅).lift χ.operation,
        imageSection χ hχ sA hsA = sB := by
  let g : A.algebra ⟶ B.algebra := eA.hom ≫ eB.inv
  have hp : ∀ i, B.points i =
      testHom g ≫ A.points (FactorisationOperation.labelMap o i) := fun i => by
    rw [hA, hB, testHom_constantPoint]
  let D : (topNode h).disc A.points ⟶ (topNode h').disc B.points :=
    ChainNode.discHom A.disjoint hT.ge ≫ ChainPoint.liftDiscHom o g hp _
  let D₁ : cutDisc A ⟶ cutDisc B :=
    ChainNode.discHom A.disjoint e₀.ge ≫ ChainPoint.liftDiscHom o g hp _
  have hD : D.map = g := Category.id_comp _
  let ψ := (topCoordinates hB ht h').trans (groundLaurentSeries eB)
  have hψ : ∀ v : Disc A (topNode h) ⟶ hopfGroup k H,
      pointMap ψ.toAlgHom (topMap h' hp ≫ discMap hT.ge ≫ v) =
        pointMap ((topCoordinates hA ht h).trans (groundLaurentSeries eA)).toAlgHom v := fun v => by
    rw [← Category.assoc (topMap h' hp),
      show topMap h' hp ≫ discMap hT.ge = functionsTestHom X D from
        ChainPoint.functionsTestHom_comp _ _ D rfl]
    refine (pointMap_comp_testHom _ _ _).trans (congrArg (pointMap · v) ?_)
    rw [groundLaurentSeries_comp ht hB eB, AlgHom.comp_assoc,
      topCoordinates_comp hA ht hB D D₁ rfl, ← AlgHom.comp_assoc, hD,
      ← LaurentSeries.mapCoeffAlgHom_comp, groundLaurentSeries_comp ht hA eA]
    refine congrArg (fun w => (LaurentSeries.mapCoeffAlgHom (CommAlgCat.Hom.hom w)).comp _)
      (?_ : g ≫ eB.hom = eA.hom)
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) eB.inv_hom_id).trans (Category.comp_id _))
  have hsame : topMap h' hp ≫ discMap hT.ge ≫ b = b' := by
    refine (testPointsEquiv ψ).injective ?_
    rw [← pointMap_toAlgHom, ← pointMap_toAlgHom, hψ]
    exact hwhole
  obtain ⟨χ, hχm, hχo, hχ, -⟩ := exists_chainHom_of_middle_class hcuts
    ((cutCoordinates hB ht d₁).trans (groundPowerSeries eB)) ψ
    (groundCoordinates_restrict ht hB eB d₁)
    (isMove_sectionAt hA₁ e₀.ge e₁.ge hT.ge
      (ChainNode.lift_monotone o (le_topNode h' d₀ ∅))
      (ChainNode.lift_monotone o (le_topNode h' d₁ ∅)))
    (isMove_sectionAt hA₂ e₀.ge e₂.ge hT.ge
      (ChainNode.lift_monotone o (le_topNode h' d₀ ∅))
      (ChainNode.lift_monotone o (le_topNode h' d₂ ∅)))
    hB₁ (hsame.symm ▸ hB₂) ((congrArg _ (hψ b₁)).trans hclass)
  refine ⟨χ, hχo, hχm, fun hle => (eq_imageSection χ hsB ?_).symm⟩
  rw [← A.restrict_trans e₀.ge (congrArg (ChainNode.lift · _) hχo.symm).le,
    ← Category.assoc (χ.torsor _).hom, ← Category.assoc, hχ, Category.assoc, sectionAt_restrict,
    ← Category.assoc]
  exact congrArg (· ≫ _) (ChainPoint.functionsTestHom_comp _ _ _
    (show 𝟙 _ ≫ g = (imageHom χ hle).map by rw [imageHom_map, hχm, Category.id_comp]))

end Specialisations

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  [Algebra.FiniteType k C.algebra] [Nontrivial C.algebra]

include hG in
/-- **Semismallness from specialisations.** -/
theorem exists_ringKrullDim_le_of_specialisations
    (h : (FactorisationOperation.colour C.operation).isHecke = true)
    {c₀ c₁ c₂ : ChainNode C.operation}
    (hcuts : ∀ c, aroundAll c ∅ = aroundAll c₀ ∅ ∨ aroundAll c ∅ = aroundAll c₁ ∅ ∨
      aroundAll c ∅ = aroundAll c₂ ∅)
    {s : Disc C (aroundAll c₀ ∅) ⟶ (C.torsor (aroundAll c₀ ∅)).tot}
    (hs : s ≫ (C.torsor (aroundAll c₀ ∅)).proj = 𝟙 _)
    {r : Disc C (aroundAll c₂ ∅) ⟶ (C.torsor (aroundAll c₂ ∅)).tot}
    (hr : r ≫ (C.torsor (aroundAll c₂ ∅)).proj = 𝟙 _)
    {b : Disc C (topNode h) ⟶ hopfGroup k H}
    (hb : IsMove (le_topNode h c₀ ∅) (le_topNode h c₂ ∅) hs hr b) {g₀ : LoopGroup k H k}
    (hwhole : pointMap (topCoordinates hC ht h).toAlgHom b =
      pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k C.algebra)) g₀)
    {a c ν : Λ →+ ℤ} (ha : P.IsDominant a) (hc : P.IsDominant c) (hν : P.IsDominant ν)
    (hg₀ : loopQuotientPoint k H (CommAlgCat.of k k) g₀ ∈ P.arcOrbit ν)
    (C' : (C.algebra ⟶ CommAlgCat.of k k) → ChainPoint.{u, u + 1} X (hopfGroup k H))
    (f : ∀ z, ChainPoint.Hom C (C' z)) (hop : ∀ z, C.operation = (C' z).operation)
    (hfop : ∀ z, (f z).operation = eqToHom (hop z))
    (hC' : ∀ z i, (C' z).points i = constantPoint x ((C' z).algebra : Type u))
    [∀ z, Nonempty (FactorisationOperation.Label (C' z).operation)]
    (e : ∀ z, (C' z).algebra ≅ CommAlgCat.of k k) (he : ∀ z, (f z).map ≫ (e z).hom = z)
    (hpa : ∀ z, HasStepPosition ht P (hC' z) (e z) (nodeAt (hop z) c₀) (nodeAt (hop z) c₁) a)
    (hpc : ∀ z, HasStepPosition ht P (hC' z) (e z) (nodeAt (hop z) c₁) (nodeAt (hop z) c₂) c)
    (hiso : ∀ z z' (φ : ChainPoint.Hom (C' z) (C' z')),
      φ.operation = eqToHom ((hop z).symm.trans (hop z')) → φ.map = (e z).hom ≫ (e z').inv →
      ∀ hφ : aroundAll (nodeAt (hop z) c₀) ∅ ≤
          (aroundAll (nodeAt (hop z') c₀) ∅).lift φ.operation,
        imageSection φ hφ (imageSection (f z) (lift_nodeAt (hop z) (hfop z) c₀).ge s hs)
            (imageSection_proj (f z)) =
          imageSection (f z') (lift_nodeAt (hop z') (hfop z') c₀).ge s hs →
        z = z') :
    ∃ d : ℕ, 2 * (d : ℤ) ≤ (a + c - ν) P.twoRho ∧ ringKrullDim C.algebra ≤ d := by
  have := hG.1
  have h' : ∀ z, (FactorisationOperation.colour (C' z).operation).isHecke = true :=
    fun z => hop z ▸ h
  have n₀ := fun z => lift_nodeAt (hop z) (hfop z) c₀
  have n₂ := fun z => lift_nodeAt (hop z) (hfop z) c₂
  have hN := fun z => lift_topNode (hop z) (hfop z) h (h' z)
  have hsec := fun z => exists_cutSection ht (hC' z) (e z) (nodeAt (hop z) c₁)
  choose t' ht' using hsec
  have hmove := fun z => (existsUnique_isMove (le_topNode (h' z) (nodeAt (hop z) c₀) ∅)
    (le_topNode (h' z) (nodeAt (hop z) c₁) ∅)
    (imageSection_proj (f z) (h := (n₀ z).ge) (s := s) (hs := hs)) (ht' z)).exists
  choose b₁ hb₁ using hmove
  have hwz := fun z => isMove_image (hm₀ := le_topNode (h' z) (nodeAt (hop z) c₀) ∅)
    (hm₁ := le_topNode (h' z) (nodeAt (hop z) c₂) ∅) (f z) (n₀ z).ge (n₂ z).ge (hN z).ge hb
  have hval : ∀ z, pointMap
      ((topCoordinates (hC' z) ht (h' z)).trans (groundLaurentSeries (e z))).toAlgHom
      (imageMap (f z) (hN z).ge ≫ b) = g₀ := fun z => by
    rw [groundLaurentSeries_comp ht (hC' z) (e z),
      pointMap_imageMap ht hC (hC' z) (f z) (hN z).ge (n₀ z).ge (e z).hom b, hwhole, he z,
      pointsMap_ground]
  refine exists_ringKrullDim_le_of_chains P hG (ht := ht) (h := h) (c₁ := c₁) hC hs ha hc hν hg₀
    (fun z => pointMap
      ((topCoordinates (hC' z) ht (h' z)).trans (groundLaurentSeries (e z))).toAlgHom (b₁ z))
    (fun z => ⟨?_, ?_⟩) fun z z' hzz' => ?_
  · exact ⟨C' z, f z, inferInstance, hC' z, e z, h' z, nodeAt (hop z) c₀, nodeAt (hop z) c₁,
      n₀ z, imageHom (f z) (n₀ z).ge, _, _, t' z, ht' z, b₁ z,
      lift_nodeAt (hop z) (hfop z) c₁, hN z, he z, imageHom_map _ _, imageSection_hom (f z),
      hb₁ z, rfl⟩
  · obtain ⟨b₂, hb₂, -⟩ := existsUnique_isMove (le_topNode (h' z) (nodeAt (hop z) c₁) ∅)
      (le_topNode (h' z) (nodeAt (hop z) c₂) ∅) (ht' z)
      (imageSection_proj (f z) (h := (n₂ z).ge) (s := r) (hs := hr))
    exact steps_mem_fibre P _ (hb₁ z) hb₂ (hwz z) (congrArg _ (hval z))
      (hpa z (h' z) _ _ _ _ _ (hb₁ z)) (hpc z (h' z) _ _ _ _ _ hb₂)
  have hnode : ∀ d : ChainNode C.operation, (aroundAll (nodeAt (hop z') d) ∅).lift
      (eqToHom ((hop z).symm.trans (hop z'))) = aroundAll (nodeAt (hop z) d) ∅ := fun d => by
    have key : ∀ {ρ₁ ρ₂ : FactorisationOperation.{u + 1}} (e₁ : C.operation = ρ₁)
        (e₂ : C.operation = ρ₂), (aroundAll (nodeAt e₂ d) ∅).lift (eqToHom (e₁.symm.trans e₂)) =
          aroundAll (nodeAt e₁ d) ∅ := by
      rintro _ _ rfl rfl
      exact ChainNode.lift_id _
    exact key (hop z) (hop z')
  obtain ⟨χ, hχo, hχm, hχ⟩ := exists_chainHom_of_step_class ht (hC' z) (hC' z')
    (lift_topNode ((hop z).symm.trans (hop z')) rfl (h' z) (h' z')) (hnode c₀) (hnode c₁)
    (hnode c₂) (cuts_nodeAt (hop z') hcuts) (hb₁ z) (hwz z) (hb₁ z') (hwz z') hzz'
    ((hval z).trans (hval z').symm)
  exact hiso z z' χ hχo hχm ((hnode c₀).ge.trans (congrArg (ChainNode.lift · _) hχo.symm).le)
    (hχ _)

end LanglandsTheory.LoopFamilies

end
