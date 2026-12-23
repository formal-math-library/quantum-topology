import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Series
import Canon.FurtherTheorems.PlumbedSurgery

/-!
# The self-conjugate labels of a plumbed knot

Let a unimodular plumbing tree get a leaf, the vertex of a knot.  A label of the tree with one more
edge at the vertex of the leaf extends to the leaf in one way, by the power of `x^{1/2}` to which it
belongs.  These extensions are the labels of the self-conjugate relative spinᶜ structure, so the
series of the knot is a sum over the labels of the tree with one more edge.

The signs of a label can be changed in the series of a closed plumbed manifold as well.

## Main definitions

* `FurtherTheorems.PlumbedSurgery.leafLabel Γ v l`: the extension of the label `l`.

## Main results

* `FurtherTheorems.PlumbedSurgery.complementCoeff_eq`: the coefficients of the series of the knot.
* `FurtherTheorems.PlumbedSurgery.exists_selfConjugate`: self-conjugate labels exist.
* `Plumbing.Graph.zhatCoeff_neg`: the q-series of the opposite label.
-/

open Matrix Plumbing

namespace FurtherTheorems.PlumbedSurgery

variable {s : ℕ} {Γ : Plumbing.Graph s} {v : Fin s} {m : ℤ}

variable (Γ v) in
/-- The label `l` of the tree `Γ` with one more edge at `v`, extended to a leaf at `v`. -/
noncomputable def leafLabel (l : Fin s → ℤ) : Fin (s + 1) → ℤ :=
  Fin.snoc l (Γ.knotPower v l)

/-- The extended label is the image of a vector which vanishes on the leaf. -/
theorem mulVec_eq_leafLabel (hdet : IsUnit Γ.linkingMatrix.det) (l : Fin s → ℤ) :
    (Γ.attachChain v ![m]).linkingMatrix *ᵥ
      (Fin.snoc (Γ.linkingMatrix⁻¹ *ᵥ l) 0 : Fin (s + 1) → ℤ) = leafLabel Γ v l := by
  rw [mulVec_snoc_zero, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  rfl

/-- All vectors whose images are the extended label give the same exponent. -/
theorem isExponent_leafLabel (hdet : IsUnit Γ.linkingMatrix.det) (l : Fin s → ℤ) (e : ℚ) :
    IsExponent (Γ.attachChain v ![m]) (leafLabel Γ v l) e ↔
      Γ.knotExponent l + (3 * (((Γ.attachChain v ![m]).linkingMatrix.map
        (Int.cast : ℤ → ℝ)).signature : ℚ) -
          ∑ i, ((Γ.attachChain v ![m]).weight i : ℚ)) / 4 = e := by
  set M := (Γ.attachChain v ![m]).linkingMatrix with hM
  set z : Fin (s + 1) → ℤ := Fin.snoc (Γ.linkingMatrix⁻¹ *ᵥ l) 0 with hz
  have hMz : M.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (z i : ℚ)) =
      fun i => (leafLabel Γ v l i : ℚ) := by
    rw [← mulVec_eq_leafLabel (m := m) hdet l]
    funext i
    exact ((Int.castRingHom ℚ).map_mulVec M z i).symm
  have hsymm : (M.map (Int.cast : ℤ → ℚ))ᵀ = M.map (Int.cast : ℤ → ℚ) := by
    rw [← transpose_map, hM, (Graph.linkingMatrix_isSymm _).eq]
  have hzl : (fun i => (z i : ℚ)) ⬝ᵥ (fun i => (leafLabel Γ v l i : ℚ)) =
      ((l ⬝ᵥ Γ.linkingMatrix⁻¹ *ᵥ l : ℤ) : ℚ) := by
    rw [dotProduct_comm l]
    simp [dotProduct, Fin.sum_univ_castSucc, hz, leafLabel]
  have key (y : Fin (s + 1) → ℚ) (hy : M.map (Int.cast : ℤ → ℚ) *ᵥ y =
      fun i => (leafLabel Γ v l i : ℚ)) :
      y ⬝ᵥ (fun i => (leafLabel Γ v l i : ℚ)) = ((l ⬝ᵥ Γ.linkingMatrix⁻¹ *ᵥ l : ℤ) : ℚ) := by
    rw [← hzl, ← hMz, dotProduct_mulVec, ← mulVec_transpose, hsymm, hy, hMz, dotProduct_comm]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [key y hy, Graph.knotExponent]
    ring
  · rintro rfl
    refine ⟨_, hMz, ?_⟩
    rw [key _ hMz, Graph.knotExponent]
    ring

/-- **The labels of the self-conjugate relative structure** are the extended ones. -/
theorem exists_eq_add_iff (hdet : IsUnit Γ.linkingMatrix.det) {a : Fin (s + 1) → ℤ}
    (ha : (Γ.attachChain v ![m]).IsSpinCLabel a)
    (ha' : SameRelativeLabel (Γ.attachChain v ![m]) (Fin.last s) a (-a)) (b : Fin (s + 1) → ℤ) :
    (∃ w : Fin (s + 1) → ℤ, w (Fin.last s) = 0 ∧
        b = a + 2 • (Γ.attachChain v ![m]).linkingMatrix *ᵥ w) ↔
      ∃ l, Γ.IsKnotLabel v l ∧ leafLabel Γ v l = b := by
  have hinv (z : Fin s → ℤ) : Γ.linkingMatrix⁻¹ *ᵥ (Γ.linkingMatrix *ᵥ z) = z := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  -- a vector which vanishes on the leaf and has a label as its image
  have himage {y : Fin (s + 1) → ℤ} (hy : y (Fin.last s) = 0)
      (h : (Γ.attachChain v ![m]).IsSpinCLabel ((Γ.attachChain v ![m]).linkingMatrix *ᵥ y)) :
      ∃ l, Γ.IsKnotLabel v l ∧
        leafLabel Γ v l = (Γ.attachChain v ![m]).linkingMatrix *ᵥ y := by
    have hy' : y = Fin.snoc (Fin.init y) 0 := by rw [← hy, Fin.snoc_init_self]
    refine ⟨Γ.linkingMatrix *ᵥ Fin.init y, (isSpinCLabel_iff hdet _).1 (hy' ▸ h), ?_⟩
    rw [← mulVec_eq_leafLabel (m := m) hdet, hinv, ← hy']
  obtain ⟨u, hu, hau⟩ := ha'
  have ha₀ : a = (Γ.attachChain v ![m]).linkingMatrix *ᵥ (-u) := by
    rw [mulVec_neg]
    funext i
    have h := congrFun hau i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h ⊢
    linarith
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h : a + 2 • (Γ.attachChain v ![m]).linkingMatrix *ᵥ w =
        (Γ.attachChain v ![m]).linkingMatrix *ᵥ (-u + 2 • w) := by
      rw [mulVec_add, ← ha₀, mulVec_smul]
    rw [h]
    refine himage (by simp [hu, hw]) (h ▸ fun i => ?_)
    refine Int.ModEq.trans ?_ (ha i)
    simp [Int.modEq_iff_dvd]
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨l₀, hl₀, h₀⟩ := himage (y := -u) (by simp [hu]) (ha₀ ▸ ha)
    -- the two labels have the same parities
    choose d hd using fun i => ((hl₀ i).trans (hl i).symm).dvd
    have hd' : l = l₀ + 2 • d := funext fun i => by
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← hd i, add_sub_cancel]
    refine ⟨Fin.snoc (Γ.linkingMatrix⁻¹ *ᵥ d) 0, Fin.snoc_last _ _, ?_⟩
    rw [ha₀, ← h₀, mulVec_eq_leafLabel hdet]
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [leafLabel, Pi.add_apply, Pi.smul_apply, Fin.snoc_last, Graph.knotPower, hd',
        mulVec_add, mulVec_smul]
    | cast i => simp [leafLabel, hd']

/-- **Self-conjugate labels** exist. -/
theorem exists_selfConjugate (hdet : IsUnit Γ.linkingMatrix.det) :
    ∃ a, (Γ.attachChain v ![m]).IsSpinCLabel a ∧
      SameRelativeLabel (Γ.attachChain v ![m]) (Fin.last s) a (-a) := by
  set y : Fin (s + 1) → ℤ := Fin.snoc (Γ.linkingMatrix⁻¹ *ᵥ fun i => (Γ.knotDegree v i : ℤ)) 0
  refine ⟨(Γ.attachChain v ![m]).linkingMatrix *ᵥ y, (isSpinCLabel_iff hdet _).2 ?_, -y, ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    exact fun i => rfl
  · simp [y]
  · rw [mulVec_neg]
    module

/-- **The coefficients of the series of a knot** as sums over the labels of the tree with one more
edge. -/
theorem complementCoeff_eq (hdet : IsUnit Γ.linkingMatrix.det) {a : Fin (s + 1) → ℤ}
    (ha : (Γ.attachChain v ![m]).IsSpinCLabel a)
    (ha' : SameRelativeLabel (Γ.attachChain v ![m]) (Fin.last s) a (-a)) (k : ℤ) (e : ℚ) :
    complementCoeff (Γ.attachChain v ![m]) (Fin.last s) a 0 k e =
      -(-1) ^ ((Γ.attachChain v ![m]).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
        ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧ Γ.knotPower v l = k ∧
          Γ.knotExponent l + (3 * (((Γ.attachChain v ![m]).linkingMatrix.map
            (Int.cast : ℤ → ℝ)).signature : ℚ) -
              ∑ i, ((Γ.attachChain v ![m]).weight i : ℚ)) / 4 = e}, Γ.knotWeight v l := by
  classical
  set d₀ : ℚ := (3 * (((Γ.attachChain v ![m]).linkingMatrix.map
    (Int.cast : ℤ → ℝ)).signature : ℚ) - ∑ i, ((Γ.attachChain v ![m]).weight i : ℚ)) / 4
  have hinj : Set.InjOn (leafLabel Γ v) {l | Γ.IsKnotLabel v l ∧ Γ.knotExponent l + d₀ = e} :=
    fun l _ l' _ h => (Fin.snoc_injective2 h).1
  have hset : {b : Fin (s + 1) → ℤ | (∃ w : Fin (s + 1) → ℤ, w (Fin.last s) = 0 ∧
      b = a + 2 • (Γ.attachChain v ![m]).linkingMatrix *ᵥ w) ∧
        IsExponent (Γ.attachChain v ![m]) b e} =
      leafLabel Γ v '' {l | Γ.IsKnotLabel v l ∧ Γ.knotExponent l + d₀ = e} := by
    ext b
    refine (and_congr_left' (exists_eq_add_iff hdet ha ha' b)).trans ?_
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, he⟩
      exact ⟨l, ⟨hl, (isExponent_leafLabel hdet l e).1 he⟩, rfl⟩
    · rintro ⟨l, ⟨hl, he⟩, rfl⟩
      exact ⟨⟨l, hl, rfl⟩, (isExponent_leafLabel hdet l e).2 he⟩
  have hterm (l : Fin s → ℤ) : vertexCoeff ((Γ.attachChain v ![m]).degree (Fin.last s) + 1)
      (k - leafLabel Γ v l (Fin.last s)) * ∏ i ∈ Finset.univ.erase (Fin.last s),
        vertexCoeff ((Γ.attachChain v ![m]).degree i) (-leafLabel Γ v l i) =
      if Γ.knotPower v l = k then -Γ.knotWeight v l else 0 := by
    have h1 : (Γ.attachChain v ![m]).degree (Fin.last s) = 1 :=
      (Graph.degree_attachChain_natAdd Γ v ![m] 0).trans (if_pos rfl)
    have h2 (i : Fin s) : (Γ.attachChain v ![m]).degree i.castSucc = Γ.knotDegree v i :=
      Graph.degree_attachChain_castAdd Γ v ![m] i
    rw [h1, vertexCoeff_two, Fin.univ_castSuccEmb, Finset.erase_cons, Finset.prod_map]
    simp only [Fin.coe_castSuccEmb, h2, leafLabel, Fin.snoc_last, Fin.snoc_castSucc,
      vertexCoeff_neg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      (Graph.sum_knotDegree_odd Γ v).neg_one_pow, neg_one_mul, sub_eq_zero, ite_mul, one_mul,
      zero_mul, Graph.knotWeight, eq_comm (a := k)]
  rw [complementCoeff, hset, finsum_mem_image hinj, neg_mul, ← mul_neg, finsum_mem_def,
    finsum_mem_def, ← finsum_neg_distrib]
  refine congrArg (_ * ·) (finsum_congr fun l => ?_)
  by_cases hl : l ∈ {l | Γ.IsKnotLabel v l ∧ Γ.knotExponent l + d₀ = e}
  · rw [Set.indicator_of_mem hl, hterm]
    by_cases hk : Γ.knotPower v l = k
    · rw [if_pos hk, Set.indicator_of_mem]
      exact ⟨hl.1, hk, hl.2⟩
    · rw [if_neg hk, Set.indicator_of_notMem fun h => hk h.2.1, neg_zero]
  · rw [Set.indicator_of_notMem hl, Set.indicator_of_notMem fun h => hl ⟨h.1, h.2.2⟩, neg_zero]

/-- **The q-series of the opposite label** is the same: the numbers of edges at the vertices add up
to an even number. -/
theorem _root_.Plumbing.Graph.zhatCoeff_neg (Γ : Plumbing.Graph s) (a : Fin s → ℤ) (e : ℚ) :
    Γ.zhatCoeff (-a) e = Γ.zhatCoeff a e := by
  classical
  have hdeg : Even (∑ i, Γ.degree i) := by
    have h (i : Fin s) : Γ.degree i = Γ.graph.degree i := by
      rw [Graph.degree, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        SimpleGraph.card_neighborSet_eq_degree]
    simp only [h, SimpleGraph.sum_degrees_eq_twice_card_edges, even_two_mul]
  have hexp (l : Fin s → ℤ) : Γ.zhatExponent (-l) = Γ.zhatExponent l := by
    have h : (fun i => ((-l) i : ℚ)) = -fun i => (l i : ℚ) := funext fun i => by simp
    rw [Graph.zhatExponent, h, mulVec_neg, neg_dotProduct_neg, Graph.zhatExponent]
  have hprod (l : Fin s → ℤ) : ∏ i, vertexCoeff (Γ.degree i) ((-l) i) =
      ∏ i, vertexCoeff (Γ.degree i) (l i) := by
    simp only [Pi.neg_apply, vertexCoeff_neg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      hdeg.neg_one_pow, one_mul]
  rw [Graph.zhatCoeff, Graph.zhatCoeff, ← finsum_comp_equiv (Equiv.neg _)]
  refine congrArg (_ * ·) (finsum_congr fun n => ?_)
  have h : -a + 2 • Γ.linkingMatrix.mulVec (Equiv.neg _ n) =
      -(a + 2 • Γ.linkingMatrix.mulVec n) := by
    rw [Equiv.neg_apply, mulVec_neg]
    module
  rw [h, hexp, hprod]

end FurtherTheorems.PlumbedSurgery
