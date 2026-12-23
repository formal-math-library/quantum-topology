/-
Cluster families after a birth.
-/
import Canon.Lemmas.Grid.Concordance.ClusterCount
import Canon.Lemmas.Grid.Concordance.FamilyMap
import Canon.Lemmas.Grid.Concordance.InsertMaps
import Canon.Lemmas.Grid.Concordance.SplitUnknot

/-!
# Births

A small unknot below and to the right of an `X`, with its `O`s on the falling diagonal, forms a
new cluster and raises the level of a cluster family by one: the composite of two embeddings of
`Grid.Diagram.BlockTwo.exists_insertEmbed` carries the members to those that contain the new
component, and the others are zero.

## Main results

* `Grid.Diagram.card_component_splitUnknot`: a small unknot adds one component.
* `Grid.Diagram.conjMonomial`: maps given on the generators `U^m x`.
* `Grid.Diagram.exists_familyMap_splitUnknot_false`: the birth.
-/

open MonomialGenerators

namespace Grid

variable {n l : ℕ}

/-- A set of the components other than `u`, with the component `u` added. -/
theorem eq_insert_map_succAbove (u : Fin (l + 1)) {T : Finset (Fin (l + 1))} (h : u ∈ T) :
    insert u ((Finset.univ.filter fun t => u.succAbove t ∈ T).map u.succAboveEmb) = T := by
  ext i
  induction i using Fin.succAboveCases u with
  | x => simp [h]
  | p i => simp [Fin.succAbove_ne]

/-- With a new cluster of one component the transversals are those of the other clusters with
the new component added. -/
theorem isTransversal_insert_iff_of_ne {cl : Fin l → ℕ} {cl' : Fin (l + 1) → ℕ}
    (u : Fin (l + 1)) (hcl : ∀ t, cl' (u.succAbove t) = cl t) (hu : ∀ t, cl t ≠ cl' u)
    (S : Finset (Fin l)) :
    IsTransversal cl' (insert u (S.map u.succAboveEmb)) ↔ IsTransversal cl S := by
  constructor
  · intro h i
    obtain ⟨t, ⟨ht, ht'⟩, htu⟩ := h (u.succAbove i)
    rcases Fin.eq_self_or_eq_succAbove u t with rfl | ⟨s, rfl⟩
    · exact absurd (ht'.trans (hcl i)).symm (hu i)
    · refine ⟨s, ⟨?_, by rw [← hcl, ht', hcl]⟩, fun s' hs' => ?_⟩
      · simpa [Fin.succAbove_ne] using ht
      · exact Fin.succAbove_right_injective (htu _ ⟨by simp [hs'.1], by rw [hcl, hcl, hs'.2]⟩)
  · intro h i
    induction i using Fin.succAboveCases u with
    | x =>
      refine ⟨u, ⟨Finset.mem_insert_self _ _, rfl⟩, fun t ht => ?_⟩
      rcases Fin.eq_self_or_eq_succAbove u t with rfl | ⟨s, rfl⟩
      · rfl
      · exact absurd ((hcl s).symm.trans ht.2) (hu s)
    | p i =>
      obtain ⟨s, ⟨hs, hs'⟩, hsu⟩ := h i
      refine ⟨u.succAbove s, ⟨by simp [hs], by rw [hcl, hcl, hs']⟩, fun t ht => ?_⟩
      rcases Fin.eq_self_or_eq_succAbove u t with rfl | ⟨s', rfl⟩
      · exact absurd (ht.2.trans (hcl i)).symm (hu i)
      · rw [hsu s' ⟨by simpa [Fin.succAbove_ne] using ht.1, by rw [← hcl, ht.2, hcl]⟩]

namespace Diagram

/-- A small unknot adds one component. -/
theorem card_component_splitUnknot (G : Diagram n) (p r : Fin (n + 1)) (b : Bool) :
    Fintype.card (G.splitUnknot p r b).Component = Fintype.card G.Component + 1 := by
  set G' := G.splitUnknot p r b with hG'
  set e : Fin n → Fin (n + 2) := fun i => p.succ.succAbove (p.succAbove i) with he
  have hei : Function.Injective e :=
    Fin.succAbove_right_injective.comp Fin.succAbove_right_injective
  have hne₁ : ∀ i, e i ≠ p.succ := fun i => Fin.succAbove_ne _ _
  have hcase : ∀ x : Fin (n + 2), x = p.succ ∨ x = p.castSucc ∨ ∃ i, x = e i := fun x => by
    rcases Fin.eq_self_or_eq_succAbove p.succ x with h | ⟨y, rfl⟩
    · exact Or.inl h
    rcases Fin.eq_self_or_eq_succAbove p y with rfl | ⟨i, rfl⟩
    · exact Or.inr (Or.inl (Fin.succAbove_succ_self _))
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  have hstep : ∀ i, G'.next (e i) = e (G.next i) := fun i => by
    have hrow : ∀ v, v ≠ r → r.succ.succAbove v = r.castSucc.succAbove v := fun v hv => by
      unfold Fin.succAbove
      simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ne_eq] at *
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
    rw [Diagram.next_apply, Diagram.next_apply, Equiv.symm_apply_eq]
    cases b <;> simp [hG', splitUnknot, he, hrow _ (Fin.succAbove_ne r _)]
  have hu : G'.next p.succ = p.castSucc := by
    rw [Diagram.next_apply, Equiv.symm_apply_eq]
    simp only [hG', splitUnknot]
    rw [insertPoint_apply_self, show p.castSucc = p.succ.succAbove p from
      (Fin.succAbove_succ_self p).symm, insertPoint_apply_succAbove, insertPoint_apply_self]
    cases b <;> simp
  have hpow : ∀ (k : ℕ) i, (G'.next ^ k) (e i) = e ((G.next ^ k) i) := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, hstep]; rfl
  have hiff : ∀ i k, G.next.SameCycle i k ↔ G'.next.SameCycle (e i) (e k) := fun i k => by
    constructor
    · intro h
      obtain ⟨a, -, ha⟩ := h.exists_pow_eq'
      rw [← ha, ← hpow]
      exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
    · intro h
      obtain ⟨a, -, ha⟩ := h.exists_pow_eq'
      rw [hpow] at ha
      rw [← hei ha]
      exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  let f : Option G.Component → G'.Component := fun o => o.elim (G'.comp p.succ)
    (Quotient.map (sa := Equiv.Perm.SameCycle.setoid G.next)
      (sb := Equiv.Perm.SameCycle.setoid G'.next) e fun i k h => (hiff i k).1 h)
  have hsome : ∀ i, f (some (G.comp i)) = G'.comp (e i) := fun i => rfl
  have hout : ∀ i, G'.comp p.succ ≠ G'.comp (e i) := fun i h => by
    have h' : G'.next.SameCycle (e i) p.succ := (Quotient.exact h).symm
    obtain ⟨a, -, ha⟩ := h'.exists_pow_eq'
    exact hne₁ _ ((hpow a i).symm.trans ha)
  have hbij : Function.Bijective f := by
    constructor
    · rintro (_ | a) (_ | b) h
      · rfl
      · obtain ⟨i, rfl⟩ := G.comp_surjective b
        exact absurd (h.trans (hsome i)) (hout i)
      · obtain ⟨i, rfl⟩ := G.comp_surjective a
        exact absurd (h.symm.trans (hsome i)) (hout i)
      · obtain ⟨i, rfl⟩ := G.comp_surjective a
        obtain ⟨k, rfl⟩ := G.comp_surjective b
        rw [hsome, hsome] at h
        exact congrArg some (Quotient.sound ((hiff i k).2 (Quotient.exact h)))
    · intro y
      obtain ⟨x, rfl⟩ := G'.comp_surjective y
      rcases hcase x with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨none, rfl⟩
      · refine ⟨none, ?_⟩
        rw [← hu, G'.comp_next]
        rfl
      · exact ⟨some (G.comp i), hsome i⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_option]

/-- A linear map on the generators `U^m x` as a map of grid complexes. -/
noncomputable def conjMonomial {n' : ℕ}
    (f : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ ZMod 2)) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)) :=
  (((monomialEquiv n' (ZMod 2)).toLinearMap ∘ₗ f) ∘ₗ
    (monomialEquiv n (ZMod 2)).symm.toLinearMap).toAddMonoidHom

section Conjugate

variable {n' : ℕ} {G : Diagram n} {G' : Diagram n'}
  {f : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
    ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ ZMod 2)}

/-- The map on the image of a combination of generators. -/
theorem conjMonomial_monomialEquiv (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    conjMonomial f (monomialEquiv n (ZMod 2) v) = monomialEquiv n' (ZMod 2) (f v) := by
  simp [conjMonomial]

/-- A map that commutes with the counts of rectangles gives a chain map. -/
theorem differential_conjMonomial
    (hf : ∀ z, G'.rectOp (ZMod 2) (fun _ => 1) ∅ (f z) =
      f (G.rectOp (ZMod 2) (fun _ => 1) ∅ z))
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G'.differential (ZMod 2) (fun _ => 1) (conjMonomial f c) =
      conjMonomial f (G.differential (ZMod 2) (fun _ => 1) c) := by
  obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective c
  rw [← monomialEquiv_rectOp, conjMonomial_monomialEquiv, conjMonomial_monomialEquiv,
    ← monomialEquiv_rectOp, hf]

/-- A map that commutes with two variables gives one that does. -/
theorem conjMonomial_X_smul {i : Fin n} {i' : Fin n'}
    (hf : ∀ z, f (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i' (f z))
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    conjMonomial f ((MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • c) =
      (MvPolynomial.X i' : MvPolynomial (Fin n') (ZMod 2)) • conjMonomial f c := by
  obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective c
  rw [← monomialEquiv_mulVar, conjMonomial_monomialEquiv, conjMonomial_monomialEquiv,
    ← monomialEquiv_mulVar, hf]

/-- The coefficient at the top state of an image. -/
theorem topCoeff_conjMonomial (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G'.topCoeff (conjMonomial f c) = f ((monomialEquiv n (ZMod 2)).symm c) (G'.topState, 0) :=
  G'.topCoeff_monomialEquiv _

variable {a b : ℤ}

/-- A map that shifts the degrees shifts the Maslov grading. -/
theorem conjMonomial_mem_maslovPiece
    (hf : ShiftsPlacement (placementDegree G.O G.X) (placementDegree G'.O G'.X) f a b) {d d' : ℤ}
    (hd : d + a = d') {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c ∈ G.maslovPiece (ZMod 2) d) : conjMonomial f c ∈ G'.maslovPiece (ZMod 2) d' := by
  obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective c
  rw [monomialEquiv_mem_maslovPiece_iff] at hc
  rw [conjMonomial_monomialEquiv, monomialEquiv_mem_maslovPiece_iff]
  refine map_mem_supported_of_forall_single f (fun x hx => ?_) hc
  refine Finsupp.supported_mono (fun x' hx' => ?_) (hf x)
  have h1 : (G.generatorDegree x).1 = d := hx
  show (G'.generatorDegree x').1 = d'
  rw [← G'.placementDegree_fst G'.X, hx'.1, G.placementDegree_fst G.X, h1, hd]

/-- A map that shifts the degrees shifts the total levels. -/
theorem conjMonomial_mem_totalLevel
    (hf : ShiftsPlacement (placementDegree G.O G.X) (placementDegree G'.O G'.X) f a b) {K K' : ℤ}
    (hK : 2 * K + ((n : ℤ) - Fintype.card G.Component) + b ≤
      2 * K' + ((n' : ℤ) - Fintype.card G'.Component))
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hc : c ∈ G.totalLevel K) : conjMonomial f c ∈ G'.totalLevel K' := by
  obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective c
  have hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {g | (placementDegree G.O G.X g).2 ≤
      2 * K + ((n : ℤ) - Fintype.card G.Component)} := by
    rw [Finsupp.mem_supported]
    rintro ⟨x, m⟩ hg
    have hm : Finsupp.equivFunOnFinite.symm m ∈ (monomialEquiv n (ZMod 2) v x).support := by
      rw [MvPolynomial.mem_support_iff, coeff_monomialEquiv]
      exact Finsupp.mem_support_iff.1 hg
    have h3 := G.mem_totalLevel_iff.1 hc x _ hm
    have h4 := G.two_mul_totalAlexander_add x
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h3
    simp only [Set.mem_ofPred_eq, placementDegree]
    linarith
  rw [conjMonomial_monomialEquiv, mem_totalLevel_iff]
  intro x m hm
  have hx : (x, ⇑m) ∈ (f v).support := by
    rw [Finsupp.mem_support_iff, ← coeff_monomialEquiv]
    exact MvPolynomial.mem_support_iff.1 hm
  have h5 := map_mem_supported_of_forall_single f
    (T' := {g | (placementDegree G'.O G'.X g).2 ≤
      2 * K' + ((n' : ℤ) - Fintype.card G'.Component)}) (fun y hy => ?_) hv
  · have h6 := (Finsupp.mem_supported _ _).1 h5 hx
    have h4 := G'.two_mul_totalAlexander_add x
    simp only [Set.mem_ofPred_eq, placementDegree] at h6
    linarith
  refine Finsupp.supported_mono (fun y' hy' => ?_) (hf y)
  have h7 : (placementDegree G.O G.X y).2 ≤ 2 * K + ((n : ℤ) - Fintype.card G.Component) := hy
  exact hy'.2.trans (by linarith)

end Conjugate

/-- **A birth.**  A small unknot below and to the right of the `X` of the column `c`, in a
cluster of its own and with the `O`s on the falling diagonal, is a map of families that raises
the level by one. -/
theorem exists_familyMap_splitUnknot_false (G : Diagram n) {m : Fin l → Fin n} {cl : Fin l → ℕ}
    (c : Fin n) {m' : Fin (l + 1) → Fin (n + 2)}
    {cl' : Fin (l + 1) → ℕ} (u : Fin (l + 1))
    (hm : ∀ t, m' (u.succAbove t) = c.succ.succ.succAbove (c.succ.succAbove (m t)))
    (hcl : ∀ t, cl' (u.succAbove t) = cl t) (hu : ∀ t, cl t ≠ cl' u) :
    ∃ Φ, IsFamilyMap G (G.splitUnknot c.succ (G.X c).castSucc false) m m' cl cl' 1 Φ := by
  obtain ⟨G₁, hO₁, hB₁⟩ := G.exists_blockTwo c
  set G₂ := G.splitUnknot c.succ (G.X c).castSucc false with hG₂
  set X₁ := insertPoint c.succ (G.X c).castSucc G.X with hX₁
  have hB₂ : G₂.BlockTwo c.succ.succ c.succ (G.X c).castSucc := by
    refine ⟨?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · rw [← Fin.succAbove_succ_self c.succ]
      simp only [hG₂, splitUnknot]
      rw [insertPoint_apply_succAbove, insertPoint_apply_self]
      exact Fin.succAbove_succ_self _
    · simp [hG₂, splitUnknot]
    · simp [hG₂, splitUnknot]
  have hO₂ : G₂.O = insertPoint c.succ.succ (G.X c).castSucc.castSucc G₁.O := by
    rw [hO₁]
    rfl
  obtain ⟨f, hfd, hfV, hfs, -, hft⟩ :=
    hB₁.exists_insertEmbed hO₁ (X := G.X) rfl (t := (G.X c).castSucc) (Or.inl rfl)
  obtain ⟨g, hgd, hgV, hgs, -, hgt⟩ := hB₂.exists_insertEmbed hO₂ (X := X₁)
    (insertPoint_apply_self _ _ _) (t := (G.X c).castSucc.succ) (Or.inr rfl)
  have hsh : ShiftsPlacement (placementDegree G.O G.X) (placementDegree G₂.O G₂.X) (g ∘ₗ f)
      0 1 :=
    (hgs.comp hfs).mono (add_zero 0) (by rw [if_neg Fin.castSucc_lt_succ.ne, if_pos rfl]; simp)
  set F := conjMonomial (g ∘ₗ f) with hF
  have hFd : ∀ z, G₂.differential (ZMod 2) (fun _ => 1) (F z) =
      F (G.differential (ZMod 2) (fun _ => 1) z) :=
    differential_conjMonomial fun z => by simp only [LinearMap.comp_apply, hgd, hfd]
  have hFV : ∀ t z, F ((MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) • z) =
      (MvPolynomial.X (m' (u.succAbove t)) : MvPolynomial (Fin (n + 2)) (ZMod 2)) • F z := fun t =>
    conjMonomial_X_smul fun z => by simp only [LinearMap.comp_apply, hfV, hgV, hm]
  set S : Finset (Fin (l + 1)) → Finset (Fin l) :=
    fun T => Finset.univ.filter fun t => u.succAbove t ∈ T with hS
  have hST : ∀ T, u ∈ T → insert u ((S T).map u.succAboveEmb) = T := fun T hT =>
    eq_insert_map_succAbove u hT
  have hcard : ∀ T, u ∈ T → (T.card : ℤ) = (S T).card + 1 := fun T hT => by
    conv_lhs => rw [← hST T hT]
    rw [Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map, Nat.cast_succ]
  refine ⟨fun v T => if u ∈ T then F (v (S T)) else 0, ⟨fun v v' => ?_, fun v v₀ T => ?_,
    fun v L hl T => ?_, fun v e hd T => ?_, fun v L hv T => ?_⟩⟩
  · funext T
    simp only [Pi.add_apply]
    split_ifs with hT
    · exact map_add F _ _
    · rw [add_zero]
  · simp only [familyDiff, familySum]
    by_cases hT : u ∈ T
    · rw [if_pos hT, if_pos hT, map_add, hFd, ← familySum, map_familySum F hFV, familySum,
        ← Finset.add_sum_erase _ _ hT,
        if_neg (Finset.notMem_erase u T), if_neg (Finset.notMem_erase u T), smul_zero, add_zero,
        zero_add]
      refine congrArg _ (Eq.symm ?_)
      refine Finset.sum_bij (fun t _ => u.succAbove t) (fun t ht => ?_)
        (fun t _ t' _ htt => Fin.succAbove_right_injective htt) (fun t ht => ?_) (fun t ht => ?_)
      · exact Finset.mem_erase.2 ⟨Fin.succAbove_ne u t, (Finset.mem_filter.1 ht).2⟩
      · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.1 ht).1
        exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_erase.1 ht).2⟩, rfl⟩
      · have hS' : S (T.erase (u.succAbove t)) = (S T).erase t := by
          ext s
          simp [hS, Finset.mem_erase]
        rw [if_pos (Finset.mem_erase.2 ⟨(Fin.succAbove_ne u t).symm, hT⟩),
          if_pos (Finset.mem_erase.2 ⟨(Fin.succAbove_ne u t).symm, hT⟩), hS']
    · rw [if_neg hT, if_neg hT, map_zero, zero_add]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg fun h' => hT (Finset.mem_of_mem_erase h'),
        if_neg fun h' => hT (Finset.mem_of_mem_erase h'), smul_zero, add_zero]
  · split_ifs with hT
    · refine conjMonomial_mem_totalLevel hsh ?_ (hl (S T))
      rw [hG₂, G.card_component_splitUnknot, hcard T hT]
      push_cast
      linarith
    · exact zero_mem _
  · split_ifs with hT
    · refine conjMonomial_mem_maslovPiece hsh ?_ (hd (S T))
      rw [show cl' = Fin.insertNth (α := fun _ => ℕ) u (cl' u) cl from
        Fin.eq_insertNth_iff.2 ⟨rfl, funext hcl⟩, numClusters_insertNth u hu, hcard T hT]
      push_cast
      ring
    · exact zero_mem _
  · by_cases hT : u ∈ T
    · rw [if_pos hT, hF, topCoeff_conjMonomial, LinearMap.comp_apply, hgt, hft,
        ← topCoeff_monomialEquiv, LinearEquiv.apply_symm_apply]
      have := isTransversal_insert_iff_of_ne u hcl hu (S T)
      rw [hST T hT] at this
      rw [this]
      exact hv.topCoeff_eq _
    · rw [if_neg hT, map_zero]
      refine ⟨fun h' => ?_, fun _ => rfl⟩
      obtain ⟨t, ⟨ht, ht'⟩, -⟩ := h' u
      rcases Fin.eq_self_or_eq_succAbove u t with rfl | ⟨s, rfl⟩
      · exact absurd ht hT
      · exact absurd ((hcl s).symm.trans ht') (hu s)

end Diagram

end Grid
