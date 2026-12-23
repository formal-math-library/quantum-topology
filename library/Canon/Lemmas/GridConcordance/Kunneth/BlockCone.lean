/-
The block states carry the hat complex, up to filtered homotopy equivalence.
-/
import Canon.Lemmas.Grid.Torsion.BlockSumComplex
import Canon.Lemmas.GridConcordance.Kunneth.Matching
import Canon.Lemmas.GridConcordance.Kunneth.MonomialHat
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Mathlib.Algebra.Order.Sub.Prod

/-!
# The block states and the hat complex

Let `G` be a diagram of a knot with a block in the upper right corner whose two corner squares
carry `O`s, `c` the column of the lower one and `t` that of the upper one.  The monomial
multiples free of `U_c` and `U_t` of the block states form a complex, and the count of the
rectangles through the `O` of the column `t` maps it to `Ĉ(G) = C⁻(G) / U_c`, raising grading and
level by one.  The cone of this map is matched, so the map is a filtered homotopy equivalence.

## Main definitions

* `GridConcordance.gensDiff`: the count of all empty rectangles on the monomial basis.
* `GridConcordance.blockDiff`, `GridConcordance.hatDiff`, `GridConcordance.blockPhi`: the complex
  of the block states, `Ĉ(G)` in coordinates, and the map.

## Main results

* `GridConcordance.hatBasis_repr_differential`: the coordinates of the differential of `Ĉ(G)`.
* `GridConcordance.exists_homotopyInverse_blockPhi`: the map is a filtered homotopy equivalence.
-/

open Fin Grid Grid.Diagram MonomialGenerators

namespace GridConcordance

variable {n : ℕ}

/-- The count of all empty rectangles on the monomial basis of the grid complex. -/
noncomputable abbrev gensDiff (G : Diagram n) : Gens n →ₗ[ZMod 2] Gens n :=
  G.rectOp (ZMod 2) (fun _ => 1) ∅

/-- The coefficients of the count of all rectangles from one family of monomials to another. -/
noncomputable def restrictDiff (G : Diagram n) {ι κ : Type*}
    (f : ι → Equiv.Perm (Fin n) × (Fin n → ℕ)) (g : κ → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (hg : Function.Injective g) : (ι →₀ ZMod 2) →ₗ[ZMod 2] κ →₀ ZMod 2 :=
  Finsupp.lcomapDomain g hg ∘ₗ gensDiff G ∘ₗ Finsupp.lmapDomain (ZMod 2) (ZMod 2) f

/-- The coefficients of a restricted count are those of the count. -/
theorem restrictDiff_apply (G : Diagram n) {ι κ : Type*}
    (f : ι → Equiv.Perm (Fin n) × (Fin n → ℕ)) (g : κ → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (hg : Function.Injective g) (z : ι →₀ ZMod 2) (q : κ) :
    restrictDiff G f g hg z q = gensDiff G (Finsupp.mapDomain f z) (g q) :=
  rfl

/-- The restricted count on a basis vector. -/
theorem restrictDiff_single_apply (G : Diagram n) {ι κ : Type*}
    (f : ι → Equiv.Perm (Fin n) × (Fin n → ℕ)) (g : κ → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (hg : Function.Injective g) (p : ι) (q : κ) :
    restrictDiff G f g hg (Finsupp.single p 1) q = gensDiff G (Finsupp.single (f p) 1) (g q) := by
  rw [restrictDiff_apply, Finsupp.mapDomain_single]

/-- The differential of `Ĉ(G)` in the coordinates of its basis. -/
noncomputable def hatDiff (G : Diagram n) (i : Fin n) :
    (HatIndex i →₀ ZMod 2) →ₗ[ZMod 2] HatIndex i →₀ ZMod 2 :=
  restrictDiff G Subtype.val Subtype.val Subtype.val_injective

/-- A coefficient of the count of all rectangles, as a sum over rectangles. -/
theorem gensDiff_single_apply (G : Diagram n) (p q : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    gensDiff G (Finsupp.single p 1) q =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = p.1),
        if (r.tgt, p.2 + G.chainExponent r.rect.chain) = q then 1 else 0 := by
  classical
  rw [gensDiff, rectOp_empty_single, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun r _ => by simp [Finsupp.single_apply]

/-- A rectangle behind a coefficient that does not vanish. -/
theorem exists_of_gensDiff_ne_zero {G : Diagram n} {p q : Equiv.Perm (Fin n) × (Fin n → ℕ)}
    (h : gensDiff G (Finsupp.single p 1) q ≠ 0) :
    ∃ a b, a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (p.1 a) (p.1 b) (p.1 i)) ∧
      q.1 = p.1 * Equiv.swap a b ∧ ∀ i, (q.2 i : ℤ) = p.2 i + rectVec G.O p.1 a b i := by
  rw [gensDiff_single_apply] at h
  obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨x, m⟩ := p
  obtain rfl : r.src = x := (Finset.mem_filter.1 hr).2
  obtain rfl := (ite_ne_right_iff.1 hne).1
  refine ⟨r.rect.left, r.rect.right, r.rect.left_ne_right, r.emptyAt, r.tgt_eq, fun i => ?_⟩
  simp only [Pi.add_apply, Nat.cast_add, coe_chainExponent_chain]
  refine congrArg ((m i : ℤ) + ·) ?_
  conv_lhs => rw [← EmptyRectB.ofCols_eq r]
  rfl

/-- Exponents do not decrease along a rectangle. -/
theorem le_of_gensDiff_ne_zero {G : Diagram n} {p q : Equiv.Perm (Fin n) × (Fin n → ℕ)}
    (h : gensDiff G (Finsupp.single p 1) q ≠ 0) (i : Fin n) : p.2 i ≤ q.2 i := by
  obtain ⟨a, b, -, -, -, hexp⟩ := exists_of_gensDiff_ne_zero h
  have hi := hexp i
  rw [rectVec] at hi
  split_ifs at hi <;> omega

/-- The count of all rectangles squares to zero. -/
theorem gensDiff_gensDiff (G : Diagram n) (z : Gens n) : gensDiff G (gensDiff G z) = 0 := by
  refine (monomialEquiv n (ZMod 2)).injective ?_
  rw [monomialEquiv_rectOp, monomialEquiv_rectOp, map_zero]
  exact LinearMap.congr_fun
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) fun _ => 1) _

/-- A chain that vanishes off the monomials with `U_i` has an image of the same kind. -/
theorem gensDiff_apply_eq_zero {G : Diagram n} {i : Fin n} {z : Gens n}
    (hz : ∀ w, w.2 i = 0 → z w = 0) {q : Equiv.Perm (Fin n) × (Fin n → ℕ)} (hq : q.2 i = 0) :
    gensDiff G z q = 0 := by
  classical
  rw [← z.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_contra h
  have := le_of_gensDiff_ne_zero (right_ne_zero_of_mul h) i
  exact Finsupp.mem_support_iff.1 hw (hz w (by omega))

/-- **The differential of `Ĉ(G)` in coordinates.** -/
theorem hatBasis_repr_differential (G : Diagram n) (i : Fin n)
    (z : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples n i) :
    (hatBasis i).repr (Diagram.IsHatTau.differential G i z) =
      hatDiff G i ((hatBasis i).repr z) := by
  have key : ((hatBasis i).repr.toLinearMap ∘ₗ
      (Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2)) =
      hatDiff G i ∘ₗ (hatBasis i).repr.toLinearMap := by
    refine (hatBasis i).ext fun p => Finsupp.ext fun q => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply,
      Module.Basis.repr_self, hatDiff, restrictDiff_single_apply]
    rw [hatBasis_apply, differential_mkQ, hatBasis_repr_mkQ, ← monomialEquiv_single,
      ← monomialEquiv_rectOp, coeff_monomialEquiv]
    rfl
  exact LinearMap.congr_fun key z

section Block

variable {o k : ℕ}

/-- A block state with exponents free of the variables of the two corner columns. -/
abbrev BlockIndex (o k : ℕ) :=
  {p : Equiv.Perm (Fin (o + 1 + k)) × (Fin (o + 1 + k) → ℕ) //
    IsBlockState p.1 ∧ p.2 (castAdd k (last o)) = 0 ∧ p.2 (blockTop o k) = 0}

/-- The differential of the complex of the block states. -/
noncomputable def blockDiff (G : Diagram (o + 1 + k)) :
    (BlockIndex o k →₀ ZMod 2) →ₗ[ZMod 2] BlockIndex o k →₀ ZMod 2 :=
  restrictDiff G Subtype.val Subtype.val Subtype.val_injective

/-- A monomial times the variable of the top column. -/
def shiftTop (q : HatIndex (castAdd k (last o) : Fin (o + 1 + k))) :
    Equiv.Perm (Fin (o + 1 + k)) × (Fin (o + 1 + k) → ℕ) :=
  (q.1.1, q.1.2 + Pi.single (blockTop o k) 1)

/-- Multiplying by the variable of the top column is injective. -/
theorem shiftTop_injective : Function.Injective (shiftTop (o := o) (k := k)) :=
  (injective_addSingle (blockTop o k)).comp Subtype.val_injective

/-- The map from the block states to `Ĉ(G)`: the count of the rectangles through the `O` of the
top column. -/
noncomputable def blockPhi (G : Diagram (o + 1 + k)) :
    (BlockIndex o k →₀ ZMod 2) →ₗ[ZMod 2]
      HatIndex (castAdd k (last o) : Fin (o + 1 + k)) →₀ ZMod 2 :=
  restrictDiff G Subtype.val shiftTop shiftTop_injective

variable {G : Diagram (o + 1 + k)}

/-- The two corner columns differ. -/
theorem corner_ne_top (hk : k ≠ 0) : (castAdd k (last o) : Fin (o + 1 + k)) ≠ blockTop o k := by
  simp only [ne_eq, Fin.ext_iff, val_castAdd, val_last, val_blockTop]
  omega

/-- A rectangle from a block state without the two corner `O`s ends at a block state. -/
theorem isBlockState_swap_of_rectVec (hG : (swapMarks G).IsInsertion)
    {x : Equiv.Perm (Fin (o + 1 + k))} (hx : IsBlockState x) {a b : Fin (o + 1 + k)}
    (hc : rectVec G.O x a b (castAdd k (last o)) = 0)
    (ht : rectVec G.O x a b (blockTop o k) = 0) : IsBlockState (x * Equiv.swap a b) := by
  have hX : (swapMarks G).X = G.O := rfl
  have hcorner := hX ▸ hG.X_corner
  have htop := hX ▸ hG.X_top
  rw [rectVec, hcorner] at hc
  rw [rectVec, htop] at ht
  simp only [ite_eq_right_iff, one_ne_zero, imp_false] at hc ht
  have hle : (a : ℕ) ≤ o ↔ (b : ℕ) ≤ o := by
    constructor
    · intro ha
      by_contra hb
      refine hc ?_
      have := hx.le_of_le ha
      have := hx b (not_le.1 hb)
      simp only [InArc, Fin.lt_def, Fin.le_def, val_castAdd, val_last]
      omega
    · intro hb
      by_contra ha
      refine ht ?_
      have := hx.le_of_le hb
      have := hx a (not_le.1 ha)
      have := a.isLt
      have := (x a).isLt
      simp only [InArc, Fin.lt_def, Fin.le_def, val_blockTop]
      omega
  intro i hi
  rw [Equiv.Perm.mul_apply]
  refine hx _ ?_
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; omega
  · subst h2; omega
  · exact hi

/-- Where the count of all rectangles leads from a block state without a corner variable, the
state is again a block state. -/
theorem isBlockState_of_gensDiff_ne_zero (hG : (swapMarks G).IsInsertion) (p : BlockIndex o k)
    {q : Equiv.Perm (Fin (o + 1 + k)) × (Fin (o + 1 + k) → ℕ)}
    (h : gensDiff G (Finsupp.single p.1 1) q ≠ 0) (hc : q.2 (castAdd k (last o)) = 0)
    (ht : q.2 (blockTop o k) = 0) : IsBlockState q.1 := by
  obtain ⟨a, b, -, -, htgt, hexp⟩ := exists_of_gensDiff_ne_zero h
  rw [htgt]
  refine isBlockState_swap_of_rectVec hG p.2.1 ?_ ?_
  · have := hexp (castAdd k (last o))
    rw [hc, p.2.2.1] at this
    omega
  · have := hexp (blockTop o k)
    rw [ht, p.2.2.2] at this
    omega

/-- The differential of the block states squares to zero and the map commutes with the
differentials. -/
theorem blockDiff_spec (hG : (swapMarks G).IsInsertion) (z : BlockIndex o k →₀ ZMod 2) :
    blockDiff G (blockDiff G z) = 0 ∧
      blockPhi G (blockDiff G z) = hatDiff G (castAdd k (last o)) (blockPhi G z) := by
  classical
  have hct := corner_ne_top (o := o) hG.k_ne_zero
  set c : Fin (o + 1 + k) := castAdd k (last o)
  set t := blockTop o k
  set y : Gens (o + 1 + k) := gensDiff G (Finsupp.mapDomain Subtype.val z) with hy
  set yB : Gens (o + 1 + k) := Finsupp.mapDomain Subtype.val (blockDiff G z)
  set yP : Gens (o + 1 + k) :=
    mulVar (ZMod 2) _ t (Finsupp.mapDomain Subtype.val (blockPhi G z))
  have hrest : ∀ w, w.2 c = 0 → (y - yB - yP) w = 0 := by
    intro w hw
    rw [Finsupp.sub_apply, Finsupp.sub_apply]
    by_cases ht : w.2 t = 0
    · have hP : yP w = 0 := by
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨v, hv⟩
        have := congrFun (congrArg Prod.snd hv) t
        simp [ht] at this
      rw [hP, sub_zero, sub_eq_zero]
      by_cases hbw : IsBlockState w.1
      · exact (Finsupp.mapDomain_apply Subtype.val_injective (blockDiff G z)
          ⟨w, hbw, hw, ht⟩).symm
      · rw [show yB w = 0 from Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨v, hv⟩
          exact hbw (hv ▸ v.2.1))]
        by_contra hne
        rw [hy, ← z.sum_single, Finsupp.sum, Finsupp.mapDomain_finsetSum, map_sum,
          Finsupp.finsetSum_apply] at hne
        obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [Finsupp.mapDomain_single, ← Finsupp.smul_single_one, map_smul,
          Finsupp.smul_apply, smul_eq_mul] at hp
        exact hbw (isBlockState_of_gensDiff_ne_zero hG p (right_ne_zero_of_mul hp) hw ht)
    · have hB : yB w = 0 := by
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨v, hv⟩
        exact ht (hv ▸ v.2.2.2)
      set v : Fin (o + 1 + k) → ℕ := Function.update w.2 t (w.2 t - 1)
      have hv : v + Pi.single t 1 = w.2 := by
        funext i
        by_cases hi : i = t
        · subst hi
          simp [v]
          omega
        · simp [v, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
      have hvc : v c = 0 := by simp [v, Function.update_of_ne hct, hw]
      have hP : yP w = blockPhi G z ⟨(w.1, v), hvc⟩ := by
        have h := MonomialGenerators.injective_addSingle (σ := Equiv.Perm (Fin (o + 1 + k))) t
        have hw' : w = (w.1, v + Pi.single t 1) := by rw [hv]
        conv_lhs => rw [hw']
        exact (Finsupp.mapDomain_apply h _ (w.1, v)).trans
          (Finsupp.mapDomain_apply Subtype.val_injective (blockPhi G z) ⟨(w.1, v), hvc⟩)
      rw [hP, hB, sub_zero, sub_eq_zero, blockPhi, restrictDiff_apply, shiftTop, hv]
  have hdy : gensDiff G y = 0 := gensDiff_gensDiff G _
  have hsplit : ∀ q, q.2 c = 0 → gensDiff G yB q + gensDiff G yP q = 0 := by
    intro q hq
    have h0 := gensDiff_apply_eq_zero (G := G) hrest hq
    rw [map_sub, map_sub, hdy, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.zero_apply,
      zero_sub] at h0
    rw [← neg_eq_zero, neg_add, ← sub_eq_add_neg]
    exact h0
  refine ⟨Finsupp.ext fun q => ?_, Finsupp.ext fun q => ?_⟩
  · have h := hsplit q.1 q.2.2.1
    have hz : gensDiff G yP q.1 = 0 := by
      rw [show gensDiff G yP = mulVar (ZMod 2) _ t (gensDiff G _) from
        (LinearMap.congr_fun (mulVar_comp_rectOp G t) _).symm]
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨v, hv⟩
      have := congrFun (congrArg Prod.snd hv) t
      simp [show q.1.2 t = 0 from q.2.2.2] at this
    rw [hz, add_zero] at h
    exact h
  · have h := hsplit (shiftTop q) (by
      simp only [shiftTop, Pi.add_apply]
      rw [Pi.single_eq_of_ne hct, q.2, add_zero])
    rw [show gensDiff G yP = mulVar (ZMod 2) _ t (gensDiff G _) from
        (LinearMap.congr_fun (mulVar_comp_rectOp G t) _).symm] at h
    have h2 : mulVar (ZMod 2) _ t (gensDiff G (Finsupp.mapDomain Subtype.val (blockPhi G z)))
        (shiftTop q) = hatDiff G c (blockPhi G z) q :=
      Finsupp.mapDomain_apply (injective_addSingle t) _ q.1
    rw [h2] at h
    exact CharTwo.add_eq_zero.1 h

/-- The differential of `Ĉ(G)` in coordinates squares to zero. -/
theorem hatDiff_hatDiff (G : Diagram n) (i : Fin n) (z : HatIndex i →₀ ZMod 2) :
    hatDiff G i (hatDiff G i z) = 0 := by
  obtain ⟨z, rfl⟩ := (hatBasis i).repr.surjective z
  rw [← hatBasis_repr_differential, ← hatBasis_repr_differential, differential_differential,
    map_zero]

/-- The place of a basis vector of the cone among the monomials. -/
def conePlace : BlockIndex o k ⊕ HatIndex (castAdd k (last o) : Fin (o + 1 + k)) →
    Equiv.Perm (Fin (o + 1 + k)) × (Fin (o + 1 + k) → ℕ) :=
  Sum.elim Subtype.val shiftTop

/-- The pairs of the cone by state and weight: a monomial of a non-block state loses the
variable of the top column. -/
def coneKey (hk : k ≠ 0) : BlockIndex o k ⊕ HatIndex (castAdd k (last o) : Fin (o + 1 + k)) ≃
    HatIndex (castAdd k (last o) : Fin (o + 1 + k)) where
  toFun u := u.elim (fun p => ⟨p.1, p.2.2.1⟩) fun q =>
    if IsBlockState q.1.1 then ⟨shiftTop q, by
      simp only [shiftTop, Pi.add_apply]
      rw [Pi.single_eq_of_ne (corner_ne_top hk), q.2, add_zero]⟩ else q
  invFun q :=
    if h : IsBlockState q.1.1 then
      if ht : q.1.2 (blockTop o k) = 0 then Sum.inl ⟨q.1, h, q.2, ht⟩
      else Sum.inr ⟨(q.1.1, q.1.2 - Pi.single (blockTop o k) 1), by simp [q.2]⟩
    else Sum.inr q
  left_inv u := by
    rcases u with p | q
    · simp [p.2.1, p.2.2.2]
    · by_cases h : IsBlockState q.1.1
      · simp [h, shiftTop]
      · simp [h]
  right_inv q := by
    by_cases h : IsBlockState q.1.1
    · by_cases ht : q.1.2 (blockTop o k) = 0
      · simp [h, ht]
      · simp only [h, ht, dif_pos, dif_neg, not_false_eq_true, Sum.elim_inr, if_pos]
        refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
        by_cases hi : i = blockTop o k
        · subst hi
          simp [shiftTop]
          omega
        · simp [shiftTop, Pi.single_eq_of_ne hi]
    · simp [h]

/-- State and exponents of a place, from the key. -/
theorem conePlace_eq (hk : k ≠ 0)
    (u : BlockIndex o k ⊕ HatIndex (castAdd k (last o) : Fin (o + 1 + k))) :
    (conePlace u).1 = (coneKey hk u).1.1 ∧ ∀ i, (conePlace u).2 i = (coneKey hk u).1.2 i +
      if IsBlockState (coneKey hk u).1.1 then 0
      else (Pi.single (blockTop o k) 1 : Fin (o + 1 + k) → ℕ) i := by
  rcases u with p | q
  · simp [conePlace, coneKey, p.2.1]
  · by_cases h : IsBlockState q.1.1 <;> simp [conePlace, coneKey, h, shiftTop]

/-- The cone is the count of all rectangles among its places. -/
theorem coneMap_single_apply
    (u v : BlockIndex o k ⊕ HatIndex (castAdd k (last o) : Fin (o + 1 + k))) :
    coneMap (blockDiff G) (hatDiff G (castAdd k (last o))) (blockPhi G) (Finsupp.single u 1) v =
      gensDiff G (Finsupp.single (conePlace u) 1) (conePlace v) := by
  rcases u with p | q
  · rw [← Finsupp.mapDomain_single, coneMap_inl, Finsupp.add_apply, Finsupp.neg_apply,
      ZMod.neg_eq_self_mod_two]
    rcases v with p' | q'
    · rw [Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, blockDiff,
        restrictDiff_single_apply]
      rfl
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add,
        Finsupp.mapDomain_apply Sum.inr_injective, blockPhi, restrictDiff_single_apply]
      rfl
  · rw [← Finsupp.mapDomain_single, coneMap_inr]
    rcases v with p' | q'
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), eq_comm]
      by_contra h
      have := le_of_gensDiff_ne_zero h (blockTop o k)
      simp [conePlace, shiftTop, p'.2.2.2] at this
    · rw [Finsupp.mapDomain_apply Sum.inr_injective, hatDiff, restrictDiff_single_apply]
      have h1 : gensDiff G _ = _ :=
        (LinearMap.congr_fun (mulVar_comp_rectOp G (blockTop o k)) (Finsupp.single q.1 1)).symm
      rw [mulVar_single] at h1
      exact ((congrFun (congrArg DFunLike.coe h1) (conePlace (Sum.inr q'))).trans
        (Finsupp.mapDomain_apply (injective_addSingle (blockTop o k)) _ q'.1)).symm

/-- The rank on the cone: the total exponent of the key, downwards, then the rank of the state. -/
noncomputable def coneRank (hk : k ≠ 0) (w : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ)
    (u : BlockIndex o k ⊕ HatIndex (castAdd k (last o) : Fin (o + 1 + k))) :
    ℤ ×ₗ ℤ ×ₗ ℤ :=
  toLex (-∑ i, ((coneKey hk u).1.2 i : ℤ), blockRank w (coneKey hk u).1.1)

/-- Along a rectangle of the cone the rank goes down, but for the matched exchanges. -/
theorem coneRank_lt (hG : (swapMarks G).IsInsertion)
    {w : Fin (o + 1 + k) → Fin (o + 1 + k) → ℤ} (hw : IsStripWeight (swapMarks G) w)
    {u v : BlockIndex o k ⊕ HatIndex (castAdd k (last o) : Fin (o + 1 + k))}
    {a b : Fin (o + 1 + k)} (hab : a ≠ b)
    (hv1 : (coneKey hG.k_ne_zero v).1.1 = (coneKey hG.k_ne_zero u).1.1 * Equiv.swap a b)
    (hexp : ∀ i, ((conePlace v).2 i : ℤ) =
      (conePlace u).2 i + rectVec G.O (coneKey hG.k_ne_zero u).1.1 a b i) :
    (IsLower (coneKey hG.k_ne_zero u).1.1 ∧
        (a, b) = lastTwo (stripLines (coneKey hG.k_ne_zero u).1.1) ∧
        (coneKey hG.k_ne_zero v).1.2 = (coneKey hG.k_ne_zero u).1.2) ∨
      coneRank hG.k_ne_zero w v < coneRank hG.k_ne_zero w u := by
  classical
  have hk := hG.k_ne_zero
  obtain ⟨-, huexp⟩ := conePlace_eq hk u
  obtain ⟨-, hvexp⟩ := conePlace_eq hk v
  have hMu : (coneKey hk u).1.2 (castAdd k (last o)) = 0 := (coneKey hk u).2
  have hMv : (coneKey hk v).1.2 (castAdd k (last o)) = 0 := (coneKey hk v).2
  set M := (coneKey hk u).1.2
  set M' := (coneKey hk v).1.2
  set x := (coneKey hk u).1.1
  set y := (coneKey hk v).1.1
  set r := rectVec G.O x a b
  set t := blockTop o k
  have hr01 : ∀ i, 0 ≤ r i := fun i => by
    simp only [r, rectVec]
    split_ifs <;> omega
  have hr : ∀ i, (M' i : ℤ) + (if IsBlockState y then 0 else
      (Pi.single t 1 : Fin (o + 1 + k) → ℤ) i) =
      M i + (if IsBlockState x then 0 else (Pi.single t 1 : Fin (o + 1 + k) → ℤ) i) + r i := by
    intro i
    have h := hexp i
    rw [huexp, hvexp] at h
    push_cast at h
    by_cases hi : i = t
    · subst hi
      split_ifs at h ⊢ <;> simpa using h
    · split_ifs at h ⊢ <;> simpa [Pi.single_eq_of_ne hi] using h
  have hsum : (∑ i, (M' i : ℤ)) + (if IsBlockState y then 0 else 1) =
      (∑ i, (M i : ℤ)) + (if IsBlockState x then 0 else 1) + ∑ i, r i := by
    have h := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin (o + 1 + k)))) => hr i
    simp only [Finset.sum_add_distrib] at h
    split_ifs at h ⊢ <;> simpa [Finset.sum_pi_single'] using h
  -- a rectangle from the block states to the others contains the top `O`
  have htop : IsBlockState x → ¬ IsBlockState y → 1 ≤ r t := by
    intro hx hy
    have hrc : r (castAdd k (last o)) = 0 := by
      have h := hr (castAdd k (last o))
      simp only [hy, hx, if_true, if_false, t, Pi.single_eq_of_ne (corner_ne_top hk)] at h
      omega
    have hrt : r t ≠ 0 := fun h => hy (hv1 ▸ isBlockState_swap_of_rectVec hG hx hrc h)
    have := hr01 t
    omega
  have hrsum : r t ≤ ∑ i, r i :=
    Finset.single_le_sum (fun i _ => hr01 i) (Finset.mem_univ t)
  rcases lt_trichotomy (∑ i, (M' i : ℤ)) (∑ i, (M i : ℤ)) with hlt | heq | hgt
  · exfalso
    have : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => hr01 i
    by_cases hx : IsBlockState x <;> by_cases hy : IsBlockState y <;>
      simp only [hx, hy, if_true, if_false] at hsum
    all_goals first | omega | (have := htop hx hy; omega)
  · have hcls : IsBlockState x ∨ ¬ IsBlockState y := by
      by_contra h
      push Not at h
      simp only [h.1, h.2, if_true, if_false] at hsum
      have : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => hr01 i
      omega
    have hvec : r = coneVec x y := by
      funext i
      rw [coneVec]
      by_cases hb : IsBlockState x ∧ ¬ IsBlockState y
      · rw [if_pos hb]
        simp only [hb.1, hb.2, if_true, if_false] at hsum
        have h1 := htop hb.1 hb.2
        rw [← Finset.add_sum_erase _ r (Finset.mem_univ t)] at hsum
        have h0 : ∀ j ∈ Finset.univ.erase t, 0 ≤ r j := fun j _ => hr01 j
        have h2 := Finset.sum_nonneg h0
        by_cases hi : i = t
        · subst hi
          rw [Pi.single_eq_same]
          omega
        · rw [Pi.single_eq_of_ne hi]
          have h3 := Finset.single_le_sum h0 (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
          have := hr01 i
          omega
      · rw [if_neg hb, Pi.zero_apply]
        have h2 : ∑ j, r j = 0 := by
          by_cases hx : IsBlockState x <;> by_cases hy : IsBlockState y <;>
            simp only [hx, hy, if_true, if_false] at hsum
          all_goals first | omega | tauto
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hr01 j).1 h2 i (Finset.mem_univ i)
    rcases hG.blockRank_lt hw hab (hv1 ▸ hcls) (hv1 ▸ hvec) with ⟨h1, h2⟩ | h
    · refine Or.inl ⟨h1, h2, funext fun i => ?_⟩
      have h := hr i
      rw [hvec, coneVec] at h
      rcases hcls with hx | hy
      · by_cases hy : IsBlockState y <;>
          simp only [hx, hy, if_true, if_false, and_self, true_and, not_true,
            not_false_eq_true, Pi.zero_apply, t] at h <;> omega
      · by_cases hx : IsBlockState x <;>
          simp only [hx, hy, if_true, if_false, and_self, and_true,
            not_false_eq_true, Pi.zero_apply, t] at h <;> omega
    · refine Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨?_, ?_⟩))
      · change -∑ i, (M' i : ℤ) = -∑ i, (M i : ℤ)
        rw [heq]
      · change blockRank w y < blockRank w x
        rwa [hv1]
  · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl (by
      change -∑ i, (M' i : ℤ) < -∑ i, (M i : ℤ)
      omega)))

/-- **The block states carry the hat complex.**  For a knot with a block in the upper right
corner whose corners carry `O`s, the count of the rectangles through the top `O` is a filtered
homotopy equivalence from the block states, one degree and one level up, to `Ĉ(G)`. -/
theorem exists_homotopyInverse_blockPhi (hG : (swapMarks G).IsInsertion)
    (hknot : ∀ i j, G.next.SameCycle i j) :
    (∀ p q, blockPhi G (Finsupp.single p 1) q ≠ 0 →
      hatDegree G q.1 = hatDegree G p.1 + 1 ∧ hatLevel G q.1 ≤ hatLevel G p.1 + 1) ∧
    (∀ z, blockPhi G (blockDiff G z) = hatDiff G (castAdd k (last o)) (blockPhi G z)) ∧
    ∃ (g : (HatIndex (castAdd k (last o) : Fin (o + 1 + k)) →₀ ZMod 2) →ₗ[ZMod 2]
        BlockIndex o k →₀ ZMod 2)
      (a : (BlockIndex o k →₀ ZMod 2) →ₗ[ZMod 2] BlockIndex o k →₀ ZMod 2)
      (e : (HatIndex (castAdd k (last o) : Fin (o + 1 + k)) →₀ ZMod 2) →ₗ[ZMod 2]
        HatIndex (castAdd k (last o) : Fin (o + 1 + k)) →₀ ZMod 2),
      (∀ q p, g (Finsupp.single q 1) p ≠ 0 →
        hatDegree G p.1 + 1 = hatDegree G q.1 ∧ hatLevel G p.1 + 1 ≤ hatLevel G q.1) ∧
      (∀ p p', a (Finsupp.single p 1) p' ≠ 0 →
        hatDegree G p'.1 = hatDegree G p.1 + 1 ∧ hatLevel G p'.1 ≤ hatLevel G p.1) ∧
      (∀ q q', e (Finsupp.single q 1) q' ≠ 0 →
        hatDegree G q'.1 = hatDegree G q.1 + 1 ∧ hatLevel G q'.1 ≤ hatLevel G q.1) ∧
      (∀ z, g (hatDiff G (castAdd k (last o)) z) = blockDiff G (g z)) ∧
      (∀ z, g (blockPhi G z) = z + blockDiff G (a z) + a (blockDiff G z)) ∧
      ∀ z, blockPhi G (g z) + hatDiff G (castAdd k (last o)) (e z) +
        e (hatDiff G (castAdd k (last o)) z) = z := by
  classical
  have hk := hG.k_ne_zero
  set c : Fin (o + 1 + k) := castAdd k (last o) with hc
  set t := blockTop o k with ht
  have hknot' : ∀ i j, (swapMarks G).next.SameCycle i j := fun i j => by
    rw [swapMarks_next]
    exact Equiv.Perm.sameCycle_inv.2 (hknot i j)
  obtain ⟨w, hw⟩ := hG.exists_isStripWeight hknot'
  have hsumt : ∀ q : HatIndex c, hatDegree G (shiftTop q) = hatDegree G q.1 - 2 ∧
      hatLevel G (shiftTop q) = hatLevel G q.1 - 1 := fun q => hatDegree_hatLevel_add_single q.1 t
  have hphi : ∀ p q, blockPhi G (Finsupp.single p 1) q ≠ 0 →
      hatDegree G q.1 = hatDegree G p.1 + 1 ∧ hatLevel G q.1 ≤ hatLevel G p.1 + 1 := by
    intro p q h
    rw [blockPhi, restrictDiff_single_apply] at h
    have h1 := hatDegree_hatLevel_of_rectOp_ne_zero h
    have h2 := hsumt q
    omega
  refine ⟨hphi, fun z => (blockDiff_spec hG z).2, ?_⟩
  -- the degree and level of a place
  let degB : BlockIndex o k → ℤ := fun p => hatDegree G p.1 + 1
  let levB : BlockIndex o k → ℤ := fun p => hatLevel G p.1 + 1
  let degC : HatIndex c → ℤ := fun q => hatDegree G q.1
  let levC : HatIndex c → ℤ := fun q => hatLevel G q.1
  have hdeg : ∀ u, Sum.elim (fun p => degB p + 1) degC u = hatDegree G (conePlace u) + 2 ∧
      Sum.elim levB levC u = hatLevel G (conePlace u) + 1 := by
    rintro (p | q)
    · simp [degB, levB, conePlace, add_assoc]
    · have := hsumt q
      simp only [Sum.elim_inr, degC, levC, conePlace]
      omega
  let σ := fun u => (coneKey (o := o) hk).symm
    ⟨(stripPartner (coneKey hk u).1.1, (coneKey hk u).1.2), (coneKey hk u).2⟩
  have hσkey : ∀ u, (coneKey hk (σ u)).1 =
      (stripPartner (coneKey hk u).1.1, (coneKey hk u).1.2) :=
    fun u => by simp [σ]
  have hσrect : ∀ u, IsLower (coneKey hk u).1.1 → ∃ r : EmptyRectB (o + 1 + k),
      r.src = (conePlace u).1 ∧ (r.rect.left, r.rect.right) = lastTwo (stripLines r.src) ∧
        ∑ i, r.rect.chain (i, G.X i) = 0 ∧
        conePlace (σ u) = (r.tgt, (conePlace u).2 + G.chainExponent r.rect.chain) := by
    intro u hlow
    -- the matched rectangle lies in the strip, so it contains no `X`
    obtain ⟨hab, hempty, hcell⟩ := rect_of_isLower hk hlow
    set x := (coneKey hk u).1.1
    set a := (lastTwo (stripLines x)).1
    set b := (lastTwo (stripLines x)).2
    have hy := hG.not_isBlockState_stripPartner hlow
    have hin := hG.inArc_blockTop_iff hlow
    obtain ⟨hu1, hu2⟩ := conePlace_eq hk u
    refine ⟨EmptyRectB.ofCols x a b hab hempty, hu1.symm, rfl, Finset.sum_eq_zero fun i _ =>
      if_neg fun h => hG.not_isStripCell_O i (hcell i _ h.1 h.2),
      Prod.ext ?_ (funext fun i => ?_)⟩
    · rw [(conePlace_eq hk (σ u)).1, hσkey]
      rfl
    · rw [(conePlace_eq hk (σ u)).2, hσkey, if_neg hy]
      simp only [Pi.add_apply]
      rw [hu2]
      have hch : ((G.chainExponent (EmptyRectB.ofCols x a b hab hempty).rect.chain i : ℕ) : ℤ) =
          rectVec G.O x a b i := by
        rw [coe_chainExponent_chain]
        rfl
      by_cases hi : i = t
      · subst hi
        rw [rectVec, show G.O t = t from hG.X_top, if_congr hin rfl rfl] at hch
        rw [Pi.single_eq_same]
        by_cases hx : IsBlockState x <;> simp [hx, x] at hch ⊢ <;> omega
      · rw [rectVec, if_neg fun h => hi (hG.eq_blockTop_of_isStripCell (hcell i _ h.1 h.2))]
          at hch
        rw [Pi.single_eq_of_ne hi]
        split_ifs <;> omega
  have hσdeg : ∀ u, IsLower (coneKey hk u).1.1 →
      Sum.elim (fun p => degB p + 1) degC (σ u) = Sum.elim (fun p => degB p + 1) degC u - 1 ∧
        Sum.elim levB levC (σ u) = Sum.elim levB levC u := by
    intro u hlow
    -- the matched rectangle keeps the level and lowers the degree
    obtain ⟨r, hsrc, -, hX0, heq⟩ := hσrect u hlow
    obtain ⟨h1, h2⟩ := hatDegree_hatLevel_tgt (G := G) r (conePlace u).2
      (G.chainExponent r.rect.chain) 0 (by simp [coe_chainExponent_chain])
    rw [← heq, hsrc, Prod.mk.eta] at h1 h2
    obtain ⟨d1, l1⟩ := hdeg u
    obtain ⟨d2, l2⟩ := hdeg (σ u)
    omega
  have hσone : ∀ u, IsLower (coneKey hk u).1.1 →
      coneMap (blockDiff G) (hatDiff G c) (blockPhi G) (Finsupp.single u 1) (σ u) = 1 := by
    intro u hlow
    obtain ⟨r₀, hsrc₀, hcols, -, heq₀⟩ := hσrect u hlow
    obtain ⟨hu1, hu2⟩ := conePlace_eq hk u
    set x := (coneKey hk u).1.1
    rw [coneMap_single_apply, gensDiff_single_apply, Finset.sum_eq_single r₀]
    · exact if_pos heq₀.symm
    · intro r hr hne
      refine if_neg fun heq => hne ?_
      have hsrc : r.src = x := ((Finset.mem_filter.1 hr).2).trans hu1
      have htgt : x * Equiv.swap r.rect.left r.rect.right = stripPartner x := by
        have h := congrArg Prod.fst heq
        rw [(conePlace_eq hk (σ u)).1, hσkey] at h
        simp only at h
        rw [← hsrc, ← r.tgt_eq, h, hsrc]
      rcases coneRank_lt (u := u) (v := σ u) hG hw r.rect.left_ne_right
          (by rw [hσkey]; exact htgt.symm) (fun i => by
            rw [← congrArg Prod.snd heq]
            change ((_ + G.chainExponent r.rect.chain) i : ℤ) = _
            rw [Pi.add_apply, Nat.cast_add, coe_chainExponent_chain]
            refine congrArg (((conePlace u).2 i : ℤ) + ·) ?_
            conv_lhs => rw [← EmptyRectB.ofCols_eq r]
            exact congrArg (fun z => rectVec G.O z r.rect.left r.rect.right i) hsrc)
        with ⟨-, h, -⟩ | h
      · rw [hsrc₀, hu1] at hcols
        exact EmptyRectB.ext_cols (hsrc.trans (hsrc₀.trans hu1).symm)
          (congrArg Prod.fst (h.trans hcols.symm)) (congrArg Prod.snd (h.trans hcols.symm))
      · exfalso
        simp only [coneRank, hσkey] at h
        rw [(hG.matched_spec hw hlow).1] at h
        exact lt_irrefl _ h
    · intro h
      exact absurd (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsrc₀) h
  have hσlt : ∀ u v,
      coneMap (blockDiff G) (hatDiff G c) (blockPhi G) (Finsupp.single u 1) v ≠ 0 →
      (IsLower (coneKey hk u).1.1 ∧ v = σ u) ∨ coneRank hk w v < coneRank hk w u := by
    intro u v h
    rw [coneMap_single_apply] at h
    obtain ⟨a, b, hab, -, htgt, hexp⟩ := exists_of_gensDiff_ne_zero h
    rw [(conePlace_eq hk u).1, (conePlace_eq hk v).1] at htgt
    rw [(conePlace_eq hk u).1] at hexp
    refine (coneRank_lt hG hw hab htgt hexp).imp_left fun ⟨hlow, hl, hM⟩ => ⟨hlow, ?_⟩
    refine (coneKey hk).injective (Subtype.ext ?_)
    rw [hσkey]
    refine Prod.ext ?_ hM
    rw [htgt, stripPartner, ← hl]
  obtain ⟨g, a, e, hg, ha, he, hgd, hgφ, hφg⟩ := exists_homotopyInverse_of_matching
    (degB := degB) (levB := levB) (degC := degC) (levC := levC) (rank := coneRank hk w)
    (fun d => ((finite_setOf_hatDegree_eq G c (d - 1)).preimage
      (f := fun p : BlockIndex o k => (⟨p.1, p.2.2.1⟩ : HatIndex c))
      (fun p _ q _ h => Subtype.ext (congrArg Subtype.val h :))).subset fun p hp => by
        simp only [degB, Set.mem_ofPred_eq, Set.mem_preimage] at hp ⊢
        omega)
    (finite_setOf_hatDegree_eq G c) (blockDiff G) (hatDiff G c) (blockPhi G)
    (fun z => (blockDiff_spec hG z).1) (hatDiff_hatDiff G c) (fun z => (blockDiff_spec hG z).2)
    (fun p q h => by
      rw [blockDiff, restrictDiff_single_apply] at h
      have := hatDegree_hatLevel_of_rectOp_ne_zero h
      simp only [degB, levB]
      omega)
    (fun p q h => by
      rw [hatDiff, restrictDiff_single_apply] at h
      exact hatDegree_hatLevel_of_rectOp_ne_zero h)
    hphi σ
    (fun u => (coneKey hk).injective (Subtype.ext (by
      rw [hσkey, hσkey, stripPartner_stripPartner hk])))
    (fun u => IsLower (coneKey hk u).1.1)
    (fun u => by rw [hσkey]; exact isLower_stripPartner hk _)
    (fun u => by
      simp only [coneRank, hσkey]
      by_cases hlow : IsLower (coneKey hk u).1.1
      · rw [(hG.matched_spec hw hlow).1]
      · have h := (hG.matched_spec hw ((isLower_stripPartner hk _).2 hlow)).1
        rw [stripPartner_stripPartner hk] at h
        rw [h])
    hσdeg hσone hσlt
  exact ⟨g, a, e, fun q p h => hg q p h, fun p q h => by
    have := ha p q h
    simp only [degB, levB] at this
    omega, fun q q' h => he q q' h, hgd, hgφ, hφg⟩

end Block

end GridConcordance
