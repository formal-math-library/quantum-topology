import Canon.Lemmas.HQFT.Cover.Lifts

/-!
# Lifts on a disjoint union

A lift of a map on a space that is the union of two disjoint open pieces is the same as a pair of
lifts on the pieces. For a disjoint union of X-manifolds this identifies the free module on the
lifts on the union with the tensor product of the free modules on the lifts on the pieces,
naturally in X-homeomorphisms, and the free module on the lifts on an empty X-manifold with the
ground ring, with the two unit laws.

## Main results

* `HQFT.Model.Lifts.bijective_pullPair`: pasting of lifts on two complementary open pieces.
* `HQFT.Model.liftsProdEquiv`, `HQFT.Model.liftsProdEquivCob`: lifts on a disjoint union of
  X-manifolds, of X-cobordisms, are the pairs of lifts on the pieces.
* `HQFT.Model.coverTensorIso`, `HQFT.Model.coverUnitIso`: the tensor and unit isomorphisms of
  the free modules on lifts, with `coverTensorIso_natural`, `coverTensorIso_unit_right` and
  `coverTensorIso_unit_left`.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace HQFT.Model

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}
  {p : C(E, X)}

/-- A lift on a space that is the union of two disjoint open pieces is the same as a pair of
lifts on the pieces. -/
theorem Lifts.bijective_pullPair {Z A B : Type} [TopologicalSpace Z] [TopologicalSpace A]
    [TopologicalSpace B] {g : C(Z, X)} {gA : C(A, X)} {gB : C(B, X)} (i : C(A, Z)) (j : C(B, Z))
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (hc : IsCompl (range i) (range j)) (hA : ∀ a, g (i a) = gA a) (hB : ∀ b, g (j b) = gB b) :
    Function.Bijective fun G : Lifts p g => (G.pull i hA, G.pull j hB) := by
  have hunion : range i ∪ range j = univ := hc.sup_eq_top
  have hcover : ∀ z : Z, z ∈ range i ∨ z ∈ range j := fun z =>
    (mem_union z _ _).1 (hunion.symm ▸ mem_univ z)
  have hdisj : ∀ a b, i a ≠ j b := fun a b h =>
    Set.disjoint_left.1 hc.disjoint ⟨a, rfl⟩ ⟨b, h.symm⟩
  constructor
  · intro G G' h
    refine Lifts.ext fun z => ?_
    rcases hcover z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (fun F : Lifts p gA => F.1 a) (Prod.ext_iff.1 h).1
    · exact congrArg (fun F : Lifts p gB => F.1 b) (Prod.ext_iff.1 h).2
  · rintro ⟨GA, GB⟩
    have hbij : Function.Bijective (Sum.elim i j) := by
      constructor
      · rintro (a | b) (a' | b') h
        · exact congrArg Sum.inl (hi.injective h)
        · exact (hdisj a b' h).elim
        · exact (hdisj a' b h.symm).elim
        · exact congrArg Sum.inr (hj.injective h)
      · intro z
        rcases hcover z with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact ⟨Sum.inl a, rfl⟩
        · exact ⟨Sum.inr b, rfl⟩
    let e : A ⊕ B ≃ₜ Z := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
      (i.continuous.sumElim j.continuous) (hi.isOpenMap.sumElim hj.isOpenMap)
    have he_inl : ∀ a, e.symm (i a) = Sum.inl a := fun a => e.symm_apply_eq.2 rfl
    have he_inr : ∀ b, e.symm (j b) = Sum.inr b := fun b => e.symm_apply_eq.2 rfl
    let F : C(Z, E) := ⟨Sum.elim GA.1 GB.1 ∘ e.symm,
      (GA.1.continuous.sumElim GB.1.continuous).comp e.symm.continuous⟩
    refine ⟨⟨F, fun z => ?_⟩, Prod.ext (Lifts.ext fun a => ?_) (Lifts.ext fun b => ?_)⟩
    · rcases hcover z with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · show p (Sum.elim GA.1 GB.1 (e.symm (i a))) = g (i a)
        rw [he_inl, Sum.elim_inl, GA.2, hA]
      · show p (Sum.elim GA.1 GB.1 (e.symm (j b))) = g (j b)
        rw [he_inr, Sum.elim_inr, GB.2, hB]
    · show Sum.elim GA.1 GB.1 (e.symm (i a)) = GA.1 a
      rw [he_inl, Sum.elim_inl]
    · show Sum.elim GA.1 GB.1 (e.symm (j b)) = GB.1 b
      rw [he_inr, Sum.elim_inr]

/-- A lift on a disjoint union of X-manifolds is the same as a pair of lifts on the pieces. -/
theorem bijective_liftsProdMap {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) :
    Function.Bijective (liftsProdMap (p := p) D) :=
  Lifts.bijective_pullPair ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩
    ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩
    (.of_continuous_injective_isOpenMap D.isLocalDiffeomorph_i.contMDiff.continuous D.injective_i
      D.isLocalDiffeomorph_i.isOpenMap)
    (.of_continuous_injective_isOpenMap D.isLocalDiffeomorph_j.contMDiff.continuous D.injective_j
      D.isLocalDiffeomorph_j.isOpenMap)
    D.isCompl_range D.charMap_i D.charMap_j

/-- A lift on a disjoint union of X-cobordisms is the same as a pair of lifts on the pieces. -/
theorem bijective_liftsProdMapCob {W₁ W₂ W : XCobordism.{0} X x n} (D : W₁.DisjointUnion W₂ W) :
    Function.Bijective (liftsProdMapCob (p := p) D) :=
  Lifts.bijective_pullPair ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩
    ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩
    (.of_continuous_injective_isOpenMap D.isLocalDiffeomorph_i.contMDiff.continuous D.injective_i
      D.isLocalDiffeomorph_i.isOpenMap)
    (.of_continuous_injective_isOpenMap D.isLocalDiffeomorph_j.contMDiff.continuous D.injective_j
      D.isLocalDiffeomorph_j.isOpenMap)
    D.isCompl_range D.charMap_i D.charMap_j

variable (p)

/-- The lifts on a disjoint union of X-manifolds are the pairs of lifts on the pieces. -/
def liftsProdEquiv {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) :
    Lifts p L.charMap ≃ Lifts p M.charMap × Lifts p N.charMap :=
  Equiv.ofBijective _ (bijective_liftsProdMap D)

/-- The lifts on a disjoint union of X-cobordisms are the pairs of lifts on the pieces. -/
def liftsProdEquivCob {W₁ W₂ W : XCobordism.{0} X x n} (D : W₁.DisjointUnion W₂ W) :
    Lifts p W.charMap ≃ Lifts p W₁.charMap × Lifts p W₂.charMap :=
  Equiv.ofBijective _ (bijective_liftsProdMapCob D)

variable (K : Type w) [CommRing K]

/-- The free module on the lifts on a disjoint union of X-manifolds is the tensor product of the
free modules on the lifts on the pieces: the basis vector of a lift goes to the tensor product of
the basis vectors of its two restrictions. -/
def coverTensorIso {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) :
    CoverSpace p K L ≃ₗ[K] CoverSpace p K M ⊗[K] CoverSpace p K N :=
  (Finsupp.domLCongr (liftsProdEquiv p D)).trans (finsuppTensorFinsupp' K _ _).symm

variable {p K}

theorem coverTensorIso_single {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (G : Lifts p L.charMap) (r : K) :
    coverTensorIso p K D (Finsupp.single G r) =
      Finsupp.single (liftsProdMap D G).1 1 ⊗ₜ Finsupp.single (liftsProdMap D G).2 r := by
  rw [coverTensorIso, LinearEquiv.trans_apply, Finsupp.domLCongr_single,
    finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]
  rfl

/-- The identification of the module of a disjoint union with the tensor product is natural in
X-homeomorphisms of the pieces. -/
theorem coverTensorIso_natural {M N L M' N' L' : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') (f : M.XHomeomorph M') (g : N.XHomeomorph N')
    (h : L.XHomeomorph L') (hi : ∀ m, h.toDiffeomorph (D.i m) = D'.i (f.toDiffeomorph m))
    (hj : ∀ m, h.toDiffeomorph (D.j m) = D'.j (g.toDiffeomorph m)) :
    (coverTensorIso p K D').toLinearMap ∘ₗ (coverAct p K h).toLinearMap =
      TensorProduct.map (coverAct p K f).toLinearMap (coverAct p K g).toLinearMap ∘ₗ
        (coverTensorIso p K D).toLinearMap := by
  refine Finsupp.lhom_ext fun G r => ?_
  have h₁ : (liftsProdMap D' (liftsCongr p h G)).1 = liftsCongr p f (liftsProdMap D G).1 := by
    refine Lifts.ext fun z => ?_
    obtain ⟨m, rfl⟩ : ∃ m, f.toDiffeomorph m = z :=
      ⟨f.toDiffeomorph.symm z, f.toDiffeomorph.apply_symm_apply z⟩
    rw [liftsCongr_apply]
    show (liftsCongr p h G).1 (D'.i (f.toDiffeomorph m)) = G.1 (D.i m)
    rw [← hi, liftsCongr_apply]
  have h₂ : (liftsProdMap D' (liftsCongr p h G)).2 = liftsCongr p g (liftsProdMap D G).2 := by
    refine Lifts.ext fun z => ?_
    obtain ⟨m, rfl⟩ : ∃ m, g.toDiffeomorph m = z :=
      ⟨g.toDiffeomorph.symm z, g.toDiffeomorph.apply_symm_apply z⟩
    rw [liftsCongr_apply]
    show (liftsCongr p h G).1 (D'.j (g.toDiffeomorph m)) = G.1 (D.j m)
    rw [← hj, liftsCongr_apply]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, coverAct_single,
    coverTensorIso_single, TensorProduct.map_tmul, h₁, h₂]

/-- Exchanging the pieces of a disjoint union exchanges the factors of `coverTensorIso`. -/
theorem coverTensorIso_swap {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (D' : N.DisjointUnion M L) (hi : ∀ m, D'.i m = D.j m) (hj : ∀ m, D'.j m = D.i m) :
    (coverTensorIso p K D').toLinearMap =
      (TensorProduct.comm K (CoverSpace p K M) (CoverSpace p K N)).toLinearMap ∘ₗ
        (coverTensorIso p K D).toLinearMap := by
  refine Finsupp.lhom_ext fun G r => ?_
  have h₁ : (liftsProdMap D' G).1 = (liftsProdMap D G).2 :=
    Lifts.ext fun m => congrArg G.1 (hi m)
  have h₂ : (liftsProdMap D' G).2 = (liftsProdMap D G).1 :=
    Lifts.ext fun m => congrArg G.1 (hj m)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, coverTensorIso_single,
    h₁, h₂, TensorProduct.comm_tmul]
  rw [← Finsupp.smul_single_one _ r, ← Finsupp.smul_single_one _ r, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

/-- The two ways of splitting a threefold disjoint union agree under `coverTensorIso`. -/
theorem coverTensorIso_assoc {M N P MN NP L : XManifold.{0} X x n} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P L) (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L)
    (h₁ : ∀ m, D₂.i (D₁.i m) = E₂.i m) (h₂ : ∀ m, D₂.i (D₁.j m) = E₂.j (E₁.i m))
    (h₃ : ∀ m, D₂.j m = E₂.j (E₁.j m)) :
    (TensorProduct.assoc K (CoverSpace p K M) (CoverSpace p K N) (CoverSpace p K P)).toLinearMap ∘ₗ
        TensorProduct.map (coverTensorIso p K D₁).toLinearMap LinearMap.id ∘ₗ
          (coverTensorIso p K D₂).toLinearMap =
      TensorProduct.map LinearMap.id (coverTensorIso p K E₁).toLinearMap ∘ₗ
        (coverTensorIso p K E₂).toLinearMap := by
  refine Finsupp.lhom_ext fun G r => ?_
  have e₁ : (liftsProdMap D₁ (liftsProdMap D₂ G).1).1 = (liftsProdMap E₂ G).1 :=
    Lifts.ext fun m => congrArg G.1 (h₁ m)
  have e₂ : (liftsProdMap D₁ (liftsProdMap D₂ G).1).2 = (liftsProdMap E₁ (liftsProdMap E₂ G).2).1 :=
    Lifts.ext fun m => congrArg G.1 (h₂ m)
  have e₃ : (liftsProdMap D₂ G).2 = (liftsProdMap E₁ (liftsProdMap E₂ G).2).2 :=
    Lifts.ext fun m => congrArg G.1 (h₃ m)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, coverTensorIso_single,
    TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.assoc_tmul, e₁, e₂, e₃]

/-- The lift on an empty X-manifold: the empty map. -/
def liftOfIsEmpty (p : C(E, X)) (M : XManifold.{0} X x n) (h : IsEmpty M.M) :
    Lifts p M.charMap :=
  ⟨⟨fun m => (h.false m).elim, continuous_iff_continuousAt.2 fun m => (h.false m).elim⟩,
    fun m => (h.false m).elim⟩

/-- On an empty X-manifold there is at most one lift. -/
theorem subsingleton_lifts_of_isEmpty (M : XManifold.{0} X x n) (h : IsEmpty M.M) :
    Subsingleton (Lifts p M.charMap) :=
  ⟨fun _ _ => Lifts.ext fun m => (h.false m).elim⟩

variable (p K) in
/-- The free module on the lifts on an empty X-manifold is `K`: there is one lift, the empty
map. -/
def coverUnitIso (M : XManifold.{0} X x n) (h : IsEmpty M.M) : CoverSpace p K M ≃ₗ[K] K :=
  @Finsupp.uniqueLinearEquiv K _ K _ _ _ (subsingleton_lifts_of_isEmpty M h) (liftOfIsEmpty p M h)

theorem coverUnitIso_single (M : XManifold.{0} X x n) (h : IsEmpty M.M) (G : Lifts p M.charMap)
    (r : K) : coverUnitIso p K M h (Finsupp.single G r) = r := by
  rw [coverUnitIso, Finsupp.uniqueLinearEquiv_apply,
    (subsingleton_lifts_of_isEmpty M h).elim (liftOfIsEmpty p M h) G, Finsupp.single_eq_same]

/-- Right unit law for `coverTensorIso` and `coverUnitIso`. -/
theorem coverTensorIso_unit_right {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (hN : IsEmpty N.M) (e : M.XHomeomorph L) (he : ∀ m, e.toDiffeomorph m = D.i m) :
    (TensorProduct.rid K (CoverSpace p K M)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (coverUnitIso p K N hN).toLinearMap ∘ₗ
          (coverTensorIso p K D).toLinearMap =
      (coverAct p K e).symm.toLinearMap := by
  refine Finsupp.lhom_ext fun G r => ?_
  have h₁ : (liftsProdMap D G).1 = (liftsCongr p e).symm G := by
    refine Lifts.ext fun m => ?_
    rw [liftsCongr_symm_apply, he]
    rfl
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, coverTensorIso_single,
    TensorProduct.map_tmul, LinearMap.id_coe, id_eq, coverUnitIso_single, TensorProduct.rid_tmul,
    Finsupp.smul_single, smul_eq_mul, mul_one, h₁]
  rw [coverAct, Finsupp.domLCongr_symm, Finsupp.domLCongr_single]

/-- Left unit law for `coverTensorIso` and `coverUnitIso`. -/
theorem coverTensorIso_unit_left {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (hM : IsEmpty M.M) (e : N.XHomeomorph L) (he : ∀ m, e.toDiffeomorph m = D.j m) :
    (TensorProduct.lid K (CoverSpace p K N)).toLinearMap ∘ₗ
        TensorProduct.map (coverUnitIso p K M hM).toLinearMap LinearMap.id ∘ₗ
          (coverTensorIso p K D).toLinearMap =
      (coverAct p K e).symm.toLinearMap := by
  refine Finsupp.lhom_ext fun G r => ?_
  have h₂ : (liftsProdMap D G).2 = (liftsCongr p e).symm G := by
    refine Lifts.ext fun m => ?_
    rw [liftsCongr_symm_apply, he]
    rfl
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, coverTensorIso_single,
    TensorProduct.map_tmul, LinearMap.id_coe, id_eq, coverUnitIso_single, TensorProduct.lid_tmul,
    Finsupp.smul_single, smul_eq_mul, one_mul, h₂]
  rw [coverAct, Finsupp.domLCongr_symm, Finsupp.domLCongr_single]

end HQFT.Model
