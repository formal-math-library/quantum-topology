/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellClass
import Canon.Lemmas.KTheory.FHT.CellOrigin
import Canon.Lemmas.KTheory.FHT.PointWeights

/-!
# The weights of the classes of the coordinate space

The shifts of degree take the classes of the origin to all classes of the coordinate space.  The
pull-back of a generator for the trivial group comes from a class of the origin with constant
character `1` or `-1`.  So a combination of its multiples by characters, carried along a field of
projections that is the line of an eigenvector, is the shift of a class of the origin whose
character is the combination of the characters times the weight of the vector.

## Main definitions

* `KTheory.CompactOperatorBundle.coordClass`: the class of the whole space of a virtual
  representation.

## Main results

* `KTheory.CompactOperatorBundle.bijective_coordClass`: all classes are of this form.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.exists_coordPull_eq_coordClass`: a generator for
  the trivial group.
* `KTheory.CompactOperatorBundle.exists_origin_weights`: the weights.
-/

open InnerProductSpace LieStrata Topology Function Set
open scoped ZeroAtInfty Matrix.Norms.Operator

noncomputable section

namespace KTheory

/-- The character at the unit is the rank. -/
theorem character_one_eq_rankHom {G : Type*} [Group G] [TopologicalSpace G]
    (x : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    equivariantK0.character 1 x = equivariantK0.rankHom (AlgHom.id ℂ ℂ) x := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := equivariantK0.character (1 : G))
    (ψ := equivariantK0.rankHom (AlgHom.id ℂ ℂ)) fun P => ?_) x
  simp [equivariantK0.character_of, equivariantK0.rankHom_of]

/-- The characters of a class after a change of group. -/
theorem character_scalarClass_k0Restrict {G K : Type*} [Group G] [TopologicalSpace G] [Group K]
    [TopologicalSpace K] {φ : K →* G} (hφ : Continuous φ) (k : K)
    (z : (AlgAction.scalarMatrixAction G).k0) :
    equivariantK0.character k (AlgAction.scalarClass K
        ((AlgAction.scalarMatrixAction G).k0Restrict φ hφ z :
          (AlgAction.scalarMatrixAction K).k0).1) =
      equivariantK0.character (φ k) (AlgAction.scalarClass G
        (z : equivariantK0 (AlgAction.scalarMatrixAction G).unitAction)) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := ((equivariantK0.character k).comp (equivariantK0.map (Unitization.lift AlgAction.entryHom)
      (((AlgAction.scalarMatrixAction G).comap φ hφ).lift_unitAction AlgAction.entryHom
        (σ := (1 : K →* (ℂ →ₐ[ℂ] ℂ))) fun _ _ => rfl))).comp
      ((AlgAction.scalarMatrixAction G).unitK0Restrict φ hφ))
    (ψ := (equivariantK0.character (φ k)).comp (AlgAction.scalarClass G)) fun P => ?_)
    (z : equivariantK0 (AlgAction.scalarMatrixAction G).unitAction)
  simp only [AddMonoidHom.comp_apply, AlgAction.scalarClass, AlgAction.unitK0Restrict,
    equivariantK0.map, equivariantK0.lift_of, equivariantK0.character_of]
  rfl

namespace CompactOperatorBundle

section Origin

variable {G X Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G X ℂ Q) (S : SubMulAction G X) [Subsingleton S]

/-- The class of a point in a degree that is even. -/
def originClassOf {n m : ℕ} (hn : n = 2 * m) :
    (AlgAction.scalarMatrixAction G).k0 →+ σ.PartK S n :=
  hn ▸ σ.originClass S m

theorem bijective_originClassOf (x : S) {n m : ℕ} (hn : n = 2 * m) :
    Bijective (σ.originClassOf S hn) := by
  subst hn
  exact σ.bijective_originClass S x m

theorem twistPart_originClassOf {ν : G →* ℂ} (hν : Continuous ν) {n m : ℕ} (hn : n = 2 * m)
    (z : (AlgAction.scalarMatrixAction G).k0) :
    twistPart hν σ S n (σ.originClassOf S hn z) =
      σ.originClassOf S hn (AlgAction.twistK0 hν z) := by
  subst hn
  exact σ.twistPart_originClass S hν m z

variable {H P ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {E : P → H →L[ℂ] H} [T2Space G] [Fintype ι] {a : (ι → ℝ) → G}

theorem character_lineK_originClassOf (hE : τ.IsInvariantProjection E) (hsurj : Surjective a)
    (T : (τ.restrict S).TorusSplitting a) {v : H} (hv : ‖v‖ = 1) {μ : ι → ℤ}
    (heig : ∀ y, (T.rep y : H →L[ℂ] H) v = (weightExp μ y : ℂ) • v)
    (hEv : E T.frame.1 = rankOne ℂ v v) {n m : ℕ} (hn : n = 2 * m)
    (z : (AlgAction.scalarMatrixAction G).k0) (y : ι → ℝ) :
    equivariantK0.character (T.lift y) ((τ.restrict S).pointEquiv T.frame hn
        (hE.lineK σ S n (σ.originClassOf S hn z)) :
      equivariantK0 (1 : (τ.restrict S).FrameExtension T.frame →* (ℂ →ₐ[ℂ] ℂ))) =
    (weightExp μ y : ℂ) * equivariantK0.character (a y) (AlgAction.scalarClass G
      (z : equivariantK0 (AlgAction.scalarMatrixAction G).unitAction)) := by
  subst hn
  exact σ.character_lineK_originClass S hE hsurj T hv heig hEv m z y

variable {K X' Q' : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X'] [TopologicalSpace Q']
  [MulAction K Q'] {σ' : CompactOperatorBundle K X' ℂ Q'} {φ : K →* G} {f : X' → X} {F : Q' → Q}
  (S' : SubMulAction K X') [Subsingleton S']

variable {σ S} in
omit [T2Space G] [Fintype ι] in
theorem IsBundleMapAlong.pullK_originClassOf (hb : IsBundleMapAlong φ σ' σ f F)
    (hφ : Continuous φ) (h : Set.MapsTo f S' S) (hp : IsProperMap (h.restrict f S' S)) {n m : ℕ}
    (hn : n = 2 * m) (z : (AlgAction.scalarMatrixAction G).k0) :
    hb.pullK hφ h hp n (σ.originClassOf S hn z) =
      σ'.originClassOf S' hn ((AlgAction.scalarMatrixAction G).k0Restrict φ hφ z) := by
  subst hn
  exact hb.pullK_originClass S' hφ h hp m z

end Origin

section Coord

variable {G ι Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Q] [MulAction G Q] [Fintype ι] [DecidableEq ι]
  (σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) ℂ Q)
  {l : List ι} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) {j m : ℕ} (hj : j + l.length = 2 * m)

/-- **The class of the coordinate space of a virtual representation.** -/
def coordClass : (AlgAction.scalarMatrixAction G).k0 →+
    σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j :=
  haveI := subsingleton_coordBox_axisBox (G := G) (Z := l.toFinset) fun i =>
    List.mem_toFinset.2 (hmem i)
  (σ.shiftsDown l hl j).comp (σ.originClassOf _ hj)

/-- **All classes of the coordinate space are classes of virtual representations.** -/
theorem bijective_coordClass (hσ : σ.HalfBoxesVanish) :
    Bijective (σ.coordClass hl hmem hj) := by
  have := subsingleton_coordBox_axisBox (G := G) (Z := l.toFinset) fun i =>
    List.mem_toFinset.2 (hmem i)
  refine (σ.bijective_shiftsDown hσ l hl j).comp (σ.bijective_originClassOf _
    ⟨WithTrivialAction.mk 0, fun i => ?_⟩ hj)
  simp [axisBox, hmem i]
  rfl

/-- Multiplication by a character is multiplication of the virtual representation. -/
theorem twistPart_coordClass {ν : G →* ℂ} (hν : Continuous ν)
    (z : (AlgAction.scalarMatrixAction G).k0) :
    twistPart hν σ _ j (σ.coordClass hl hmem hj z) =
      σ.coordClass hl hmem hj (AlgAction.twistK0 hν z) := by
  have := subsingleton_coordBox_axisBox (G := G) (Z := l.toFinset) fun i =>
    List.mem_toFinset.2 (hmem i)
  exact (σ.shiftsDown_twistPart hν l hl j _).symm.trans
    (congrArg (σ.shiftsDown l hl j) (σ.twistPart_originClassOf _ hν hj z))

end Coord

namespace IsBundleMapAlong

variable {G K ι Q Q' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Subsingleton G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Fintype ι] [DecidableEq ι] [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q']
  [MulAction K Q'] {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) ℂ Q}
  {σ' : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) ℂ Q'} {φ : K →* G} {F : Q' → Q}
  (hb : IsBundleMapAlong φ σ' σ
    (fun y : WithTrivialAction K (ι → ℝ) => WithTrivialAction.mk y.out) F) (hφ : Continuous φ)
  {l : List ι} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) {j m : ℕ} (hj : j + l.length = 2 * m)
include hb hφ

/-- **A generator for the trivial group comes from a class with constant character a sign.** -/
theorem exists_coordPull_eq_coordClass
    (ψ : σ.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j ≃+ ℤ) :
    ∃ (ε : ℤ) (z : (AlgAction.scalarMatrixAction K).k0), (ε = 1 ∨ ε = -1) ∧
      (∀ k, equivariantK0.character k (AlgAction.scalarClass K
        (z : equivariantK0 (AlgAction.scalarMatrixAction K).unitAction)) = (ε : ℂ)) ∧
      hb.coordPull hφ (axisBox ∅ univ) j (ψ.symm 1) = σ'.coordClass hl hmem hj z := by
  obtain ⟨e, he⟩ := equivariantK0.exists_addEquiv_int G
  let r : (AlgAction.scalarMatrixAction G).k0 →+ equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
    (AlgAction.scalarClass G).comp (AlgAction.scalarMatrixAction G).k0.subtype
  have hr : Bijective r := (AlgAction.scalarMatrixAction G).bijective_map_k0
    AlgAction.entryHom (σ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (fun _ _ => rfl)
    ⟨fun M N h => Matrix.ext fun a b => by
      obtain rfl := Subsingleton.elim a 0
      obtain rfl := Subsingleton.elim b 0
      exact h, fun c => ⟨Matrix.of fun _ _ => c, rfl⟩⟩
  have hc := σ.bijective_coordClass hl hmem hj σ.halfBoxesVanish
  obtain ⟨z, hz⟩ := hc.2 (ψ.symm 1)
  have hsign : e (r z) = 1 ∨ e (r z) = -1 := by
    have hg : Bijective (ψ.toAddMonoidHom.comp (σ.coordClass hl hmem hj)) := ψ.bijective.comp hc
    have hf : Bijective (e.toAddMonoidHom.comp r) := e.bijective.comp hr
    have h1 : ψ.toAddMonoidHom.comp (σ.coordClass hl hmem hj) z = 1 :=
      (congrArg ψ hz).trans (ψ.apply_symm_apply 1)
    rcases eq_or_eq_neg_of_bijective ⟨AddEquiv.ofBijective _ hf⟩ hf hg with h | h
    · exact Or.inl ((DFunLike.congr_fun h z).trans h1)
    · exact Or.inr ((DFunLike.congr_fun h z).trans (congrArg Neg.neg h1))
  refine ⟨e (r z), (AlgAction.scalarMatrixAction G).k0Restrict φ hφ z, hsign, fun k => ?_, ?_⟩
  · rw [character_scalarClass_k0Restrict, Subsingleton.elim (φ k) 1, character_one_eq_rankHom]
    exact he _
  · have := subsingleton_coordBox_axisBox (G := G) (Z := l.toFinset) fun i =>
      List.mem_toFinset.2 (hmem i)
    have := subsingleton_coordBox_axisBox (G := K) (Z := l.toFinset) fun i =>
      List.mem_toFinset.2 (hmem i)
    refine (congrArg (hb.coordPull hφ (axisBox ∅ univ) j) hz.symm).trans ?_
    exact (hb.coordPull_shiftsDown hφ l hl j _).trans (congrArg (σ'.shiftsDown l hl j)
      (hb.pullK_originClassOf _ hφ _ _ hj z))

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction K P]
  {τ : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) H P} {E : P → H →L[ℂ] H}
  [T2Space K] {κ : Type*} [Fintype κ] {a : (κ → ℝ) → K}

end IsBundleMapAlong

section Weights

variable {K ι Q H P : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Fintype ι] [DecidableEq ι] [TopologicalSpace Q] [MulAction K Q]
  (σ : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) ℂ Q)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction K P]
  {τ : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) H P} {E : P → H →L[ℂ] H}
  [T2Space K] {κ : Type*} [Fintype κ] {a : (κ → ℝ) → K}
  {l : List ι} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) {j m : ℕ} (hj : j + l.length = 2 * m)

/-- **The weights of the classes of the coordinate space.**  A combination of the multiples by
characters of a class with constant character `ε`, carried along the field of a line, is the shift
of a class of the origin with `ε` times the combination of the characters times the weight of the
line as character. -/
theorem exists_origin_weights (hE : τ.IsInvariantProjection E) (hsurj : Surjective a) {ε : ℤ}
    {z : (AlgAction.scalarMatrixAction K).k0}
    (hz : ∀ k, equivariantK0.character k (AlgAction.scalarClass K
      (z : equivariantK0 (AlgAction.scalarMatrixAction K).unitAction)) = (ε : ℂ))
    {A : Type*} [Fintype A] (c : A → ℤ) (χ : A → (K →* ℂ)) (hχ : ∀ t, Continuous (χ t)) :
    haveI := subsingleton_coordBox_axisBox (G := K) (Z := l.toFinset) fun i =>
      List.mem_toFinset.2 (hmem i)
    ∃ u : τ.PartK (coordBox (axisBox l.toFinset univ)) (j + l.length),
      hE.lineK σ _ j (∑ t, c t • twistPart (hχ t) σ _ j (σ.coordClass hl hmem hj z)) =
          τ.shiftsDown l hl j u ∧
      ∀ (T : (τ.restrict (coordBox (axisBox l.toFinset univ))).TorusSplitting a) {v : H},
        ‖v‖ = 1 → ∀ {μ : κ → ℤ},
          (∀ y, (T.rep y : H →L[ℂ] H) v = (weightExp μ y : ℂ) • v) →
          E T.frame.1 = rankOne ℂ v v → ∀ y,
          equivariantK0.character (T.lift y)
              ((τ.restrict (coordBox (axisBox l.toFinset univ))).pointEquiv T.frame hj u :
                equivariantK0 (1 : (τ.restrict (coordBox
                  (axisBox l.toFinset univ))).FrameExtension T.frame →* (ℂ →ₐ[ℂ] ℂ))) =
            ε * ∑ t, (c t : ℂ) * ((weightExp μ y : ℂ) * χ t (a y)) := by
  have := subsingleton_coordBox_axisBox (G := K) (Z := l.toFinset) fun i =>
    List.mem_toFinset.2 (hmem i)
  refine ⟨hE.lineK σ (coordBox (axisBox l.toFinset univ)) (j + l.length)
    (σ.originClassOf (coordBox (axisBox l.toFinset univ)) hj
      (∑ t, c t • AlgAction.twistK0 (hχ t) z)), ?_, ?_⟩
  · refine Eq.trans (congrArg (hE.lineK σ _ j) ?_) (hE.lineK_shiftsDown l hl j _)
    show _ = σ.coordClass hl hmem hj _
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_zsmul, twistPart_coordClass]
  · intro T v hv μ heig hEv y
    rw [character_lineK_originClassOf σ _ hE hsurj T hv heig hEv hj,
      AddSubmonoidClass.coe_finsetSum]
    simp only [map_sum, map_zsmul, AddSubgroup.coe_zsmul, scalarClass_twistK0,
      character_twistClass, hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [zsmul_eq_mul]; ring

end Weights

end CompactOperatorBundle

end KTheory
