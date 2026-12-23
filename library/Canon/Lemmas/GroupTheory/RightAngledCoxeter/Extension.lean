import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Splitting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Set.Finite.Lattice

/-!
# Tori in extensions of right-angled Coxeter groups

A group `P` acting on a graph extends the right-angled Coxeter group of the graph. Baumslag–Solitar
relations in the extension come from `P`. If the free abelian subgroups of rank two of `P` act
freely, then two commuting independent elements are either conjugate to their images in `P`, or
some product of their powers is conjugate to a Coxeter element `e` of infinite order attached to
two nonadjacent vertices in one of two ways: an element of `P` of infinite order fixes both and
commutes with `e`, or both are adjacent to the support of `e` and commute with it. For the
reflection group of a piece of a three-manifold with a pattern of lifted faces these are the tori
of annular cusps and of ideal vertices, so the doubled pieces acquire no other tori or annuli.

## Main results

* `SimpleGraph.exists_conj_inr_or_exists_commute_pair`: the kinds of `ℤ²`.
* `SimpleGraph.natAbs_eq_of_isConj_zpow_ext`: no new Baumslag–Solitar relations.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open SemidirectProduct

namespace SimpleGraph

variable {V P : Type*} [Group P] [MulAction P V]

/-- If no positive power of `p` fixes a point of a finite set, large powers move the set off
itself. -/
theorem exists_forall_pow_smul_notMem {p : P} {F : Set V} (hF : F.Finite)
    (hp : ∀ v ∈ F, ∀ n : ℕ, p ^ n • v = v → n = 0) :
    ∃ N, ∀ n ≥ N, ∀ w ∈ F, p ^ n • w ∉ F := by
  have hfin : {n : ℕ | ∃ w ∈ F, p ^ n • w ∈ F}.Finite := by
    refine Set.Finite.subset (hF.biUnion fun w _ => hF.preimage (f := fun n : ℕ => p ^ n • w) ?_) ?_
    · intro i _ j _ hij
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := (le_total i j).imp Nat.exists_eq_add_of_le
        Nat.exists_eq_add_of_le
      · have := hp w ‹_› k (smul_left_cancel (p ^ i) (by rw [← mul_smul, ← pow_add]; exact
          hij.symm))
        omega
      · have := hp w ‹_› k (smul_left_cancel (p ^ j) (by rw [← mul_smul, ← pow_add]; exact hij))
        omega
    · rintro n ⟨w, hw, hnw⟩
      exact Set.mem_biUnion hw hnw
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn w hw h => ?_⟩
  have := hN (show n ∈ {n : ℕ | ∃ w ∈ F, p ^ n • w ∈ F} from ⟨w, hw, h⟩)
  omega

/-- Some positive power of `p` fixes every point of a finite set that it does not move out of
the set. -/
theorem exists_pos_forall_pow_smul_eq (p : P) {F : Set V} (hF : F.Finite) :
    ∃ n > 0, ∀ v ∈ F, p ^ n • v ∈ F → p ^ n • v = v := by
  classical
  let m (v : V) : ℕ := if h : ∃ k > 0, p ^ k • v = v then h.choose else 1
  have hm : ∀ v, 0 < m v := fun v => by
    simp only [m]; split_ifs with h
    exacts [h.choose_spec.1, one_pos]
  obtain ⟨N, hN⟩ := exists_forall_pow_smul_notMem
    (hF.subset (Set.sep_subset F fun v => ∀ k : ℕ, p ^ k • v = v → k = 0)) fun _ hv => hv.2
  refine ⟨(∏ v ∈ hF.toFinset, m v) * (N + 1),
    Nat.mul_pos (Finset.prod_pos fun v _ => hm v) N.succ_pos, fun v hv hmem => ?_⟩
  by_cases h : ∃ k > 0, p ^ k • v = v
  · obtain ⟨c, hc⟩ : m v ∣ (∏ v ∈ hF.toFinset, m v) * (N + 1) :=
      (Finset.dvd_prod_of_mem m (hF.mem_toFinset.2 hv)).mul_right _
    rw [hc, pow_mul, ← MulAction.mem_stabilizer_iff]
    refine Subgroup.pow_mem _ (MulAction.mem_stabilizer_iff.2 ?_) _
    simp only [m, dif_pos h]
    exact h.choose_spec.2
  · have hk : ∀ k : ℕ, p ^ k • v = v → k = 0 := fun k e => by
      by_contra hk0; exact h ⟨k, by omega, e⟩
    set n := (∏ v ∈ hF.toFinset, m v) * (N + 1)
    have hn : N ≤ n :=
      N.le_succ.trans (Nat.le_mul_of_pos_left _ (Finset.prod_pos fun v _ => hm v))
    refine absurd ⟨hmem, fun k e => hk k (smul_left_cancel (p ^ n) ?_)⟩ (hN n hn v ⟨hv, hk⟩)
    rwa [← mul_smul, ← pow_add, add_comm, pow_add, mul_smul]

variable (D : SimpleGraph V) (hD : CoxeterExtension.IsInvariant P D)
include hD

/-- The Coxeter coordinate of a power is supported in every set that supports the coordinate and
is invariant under the image. -/
theorem coxeterRetraction_left_pow {R : Set V} {g : (CoxeterExtension.Ext hD)}
    (hg : D.coxeterRetraction R g.left = g.left) (hR : ∀ w ∈ R, g.right • w ∈ R) (n : ℕ) :
    D.coxeterRetraction R (g ^ n).left = (g ^ n).left := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_left, map_mul, hg, coxeterRetraction_autHom,
      coxeterRetraction_eq_self_of_subset (U' := (g.right • ·) ⁻¹' R) hR ih]

/-- The image of a power is the power of the image. -/
theorem ext_right_pow (g : (CoxeterExtension.Ext hD)) (n : ℕ) : (g ^ n).right = g.right ^ n :=
  map_pow rightHom g n

variable {D hD}

/-- **Rigidity of lifts.** Commuting lifts of two elements which generate freely a free action
of `ℤ²` are simultaneously conjugate to those elements. -/
theorem exists_conj_inr_of_commute_of_free {g h : (CoxeterExtension.Ext hD)} (hgh : Commute g h)
    (hfree : ∀ (i j : ℤ) (v : V), (g.right ^ i * h.right ^ j) • v = v → i = 0 ∧ j = 0) :
    ∃ a, g = inl a * inr g.right * (inl a)⁻¹ ∧ h = inl a * inr h.right * (inl a)⁻¹ := by
  classical
  set x := g.right with hx
  set y := h.right with hy
  have hxfree : ∀ (v : V) (n : ℕ), x ^ n • v = v → n = 0 := fun v n e => by
    have := hfree n 0 v (by simpa using e)
    omega
  have hyfree : ∀ (v : V) (n : ℕ), y ^ n • v = v → n = 0 := fun v n e => by
    have := hfree 0 n v (by simpa using e)
    omega
  obtain ⟨S₁, hS₁⟩ := D.exists_finset_coxeterRetraction_eq_self g.left
  obtain ⟨S₂, hS₂⟩ := D.exists_finset_coxeterRetraction_eq_self h.left
  -- the rows and the columns
  let Row : Set V := {w | ∃ i : ℤ, ∃ s ∈ S₁, x ^ i • s = w}
  let Col : Set V := {w | ∃ j : ℤ, ∃ t ∈ S₂, y ^ j • t = w}
  let L := Row ∩ Col
  have hRow : ∀ (i : ℤ), ∀ w ∈ Row, x ^ i • w ∈ Row := by
    rintro i w ⟨k, s, hs, rfl⟩
    exact ⟨i + k, s, hs, by rw [zpow_add, mul_smul]⟩
  have hCol : ∀ w ∈ Col, y • w ∈ Col := by
    rintro w ⟨k, t, ht, rfl⟩
    exact ⟨1 + k, t, ht, by rw [zpow_add, mul_smul, zpow_one]⟩
  have hc : ∀ n, D.coxeterRetraction Row (g ^ n).left = (g ^ n).left :=
    D.coxeterRetraction_left_pow hD
      (coxeterRetraction_eq_self_of_subset
        (show ↑S₁ ⊆ Row from fun s hs => ⟨0, s, hs, by simp⟩) hS₁)
      fun w hw => by simpa [hx] using hRow 1 w hw
  have hd : ∀ n, D.coxeterRetraction Col (h ^ n).left = (h ^ n).left :=
    D.coxeterRetraction_left_pow hD
      (coxeterRetraction_eq_self_of_subset
        (show ↑S₂ ⊆ Col from fun s hs => ⟨0, s, hs, by simp⟩) hS₂) hCol
  have hLfin : L.Finite := by
    refine Set.Finite.subset (s := ⋃ s ∈ (S₁ : Set V), ⋃ t ∈ (S₂ : Set V),
      {w | (∃ i : ℤ, x ^ i • s = w) ∧ ∃ j : ℤ, y ^ j • t = w})
      (S₁.finite_toSet.biUnion fun s _ => S₂.finite_toSet.biUnion fun t _ =>
        Set.Subsingleton.finite ?_) ?_
    · rintro w ⟨⟨i, rfl⟩, j, hj⟩ w' ⟨⟨i', rfl⟩, j', hj'⟩
      have e : (y ^ (-j) * x ^ i) • s = (y ^ (-j') * x ^ i') • s := by
        rw [mul_smul, mul_smul, ← hj, ← hj', zpow_neg, zpow_neg, inv_smul_smul, inv_smul_smul]
      have hxy : Commute x y := hgh.map (rightHom : (CoxeterExtension.Ext hD) →* P)
      have h0 : (x ^ (i - i') * y ^ (j' - j)) • s = s := by
        have heq : (y ^ (-j') * x ^ i')⁻¹ * (y ^ (-j) * x ^ i) = x ^ (i - i') * y ^ (j' - j) := by
          rw [(hxy.symm.zpow_zpow (-j) i).eq]
          calc (y ^ (-j') * x ^ i')⁻¹ * (x ^ i * y ^ (-j))
              = x ^ (-i') * (y ^ j' * x ^ i) * y ^ (-j) := by group
            _ = x ^ (-i') * (x ^ i * y ^ j') * y ^ (-j) := by rw [(hxy.zpow_zpow i j').eq]
            _ = x ^ (i - i') * y ^ (j' - j) := by group
        rw [← heq, mul_smul, e, inv_smul_smul]
      rw [sub_eq_zero.1 (hfree _ _ _ h0).1]
    · rintro w ⟨⟨i, s, hs, hi⟩, j, t, ht, hj⟩
      exact Set.mem_biUnion hs (Set.mem_biUnion ht ⟨⟨i, hi⟩, j, hj⟩)
  -- the coordinates of the powers of `g` live on two translates of `L`
  have hsupp : ∀ n : ℕ, D.coxeterRetraction (L ∪ (x ^ n • ·) '' L) (g ^ n).left = (g ^ n).left := by
    intro n
    obtain ⟨F, hF⟩ := D.exists_finset_coxeterRetraction_eq_self (g ^ n).left
    obtain ⟨m, hm⟩ := exists_forall_pow_smul_notMem (p := y) F.finite_toSet fun v _ => hyfree v
    have he := congrArg SemidirectProduct.left (hgh.pow_pow n m).eq
    simp only [mul_left, ext_right_pow, ← hx, ← hy] at he
    set U := Col ∪ (y ^ m • ·) '' (F : Set V) ∪ (x ^ n • ·) '' Col
    have hU : D.coxeterRetraction U (g ^ n).left = (g ^ n).left := by
      rw [eq_mul_inv_of_mul_eq he, map_mul, map_mul, map_inv]
      congr 2
      · exact coxeterRetraction_eq_self_of_subset
          (Set.subset_union_left.trans Set.subset_union_left) (hd m)
      · exact coxeterRetraction_eq_self_of_subset
          (Set.subset_union_right.trans Set.subset_union_left)
          (D.coxeterRetraction_image_autHom hD _ hF)
      · exact coxeterRetraction_eq_self_of_subset Set.subset_union_right
          (D.coxeterRetraction_image_autHom hD _ (hd m))
    refine coxeterRetraction_eq_self_of_subset ?_
      (coxeterRetraction_inter_eq_self (coxeterRetraction_inter_eq_self hF (hc n)) hU)
    rintro w ⟨⟨hwF, hwR⟩, (hw | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩⟩
    · exact Or.inl ⟨hwR, hw⟩
    · exact absurd hwF (hm m le_rfl v hv)
    · exact Or.inr ⟨v, ⟨by simpa [← mul_smul] using hRow (-n) _ hwR, hv⟩, rfl⟩
  -- the stable coordinate on `L`
  obtain ⟨N, hN⟩ := exists_forall_pow_smul_notMem (p := x) hLfin fun v _ => hxfree v
  set ρ := D.coxeterRetraction L
  set a := ρ (g ^ N).left with ha
  have haL : D.coxeterRetraction L a = a := by
    simp [a, ρ, coxeterRetraction_coxeterRetraction]
  have hstable : ∀ n ≥ N, ρ (g ^ n).left = a := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, mul_left, map_mul, ext_right_pow, ← hx, ← ha]
    simp only [ρ, coxeterRetraction_autHom]
    rw [coxeterRetraction_eq_one_of_disjoint ?_ (hsupp m), map_one, mul_one]
    rw [Set.disjoint_left]
    rintro w (hw | ⟨v, hv, rfl⟩) hw'
    · exact hN N le_rfl w hw hw'
    · refine hN (N + m) (Nat.le_add_right _ _) v hv ?_
      rw [pow_add, mul_smul]; exact hw'
  -- normalise it away
  set g' : (CoxeterExtension.Ext hD) := (inl a)⁻¹ * g * inl a with hg'
  set h' : (CoxeterExtension.Ext hD) := (inl a)⁻¹ * h * inl a with hh'
  have hr : g'.right = x := by simp [hg', hx]
  have hgn : ∀ n, (g' ^ n).left = a⁻¹ * (g ^ n).left * (CoxeterExtension.autHom hD) (x ^ n) a := by
    intro n
    have : g' ^ n = (inl a)⁻¹ * g ^ n * inl a := by
      simpa [hg'] using conj_pow (a := (inl a : (CoxeterExtension.Ext hD))⁻¹) (b := g) (i := n)
    rw [this]
    simp [ext_right_pow, ← hx]
  have hsupp' : ∀ n, D.coxeterRetraction (L ∪ (x ^ n • ·) '' L) (g' ^ n).left = (g' ^ n).left := by
    intro n
    rw [hgn, map_mul, map_mul, map_inv, hsupp,
      coxeterRetraction_eq_self_of_subset Set.subset_union_left haL,
      coxeterRetraction_eq_self_of_subset Set.subset_union_right
        (D.coxeterRetraction_image_autHom hD _ haL)]
  have hL' : ∀ n ≥ N, ρ (g' ^ n).left = 1 := by
    intro n hn
    have hdis : Disjoint ((x ^ n • ·) '' L) L := by
      rw [Set.disjoint_left]
      rintro w ⟨v, hv, rfl⟩ hw
      exact hN n hn v hv hw
    rw [hgn, map_mul, map_mul, map_inv, hstable n hn, show ρ a = a from haL,
      coxeterRetraction_eq_one_of_disjoint hdis (D.coxeterRetraction_image_autHom hD _ haL),
      mul_one, inv_mul_cancel]
  have hadd : ∀ n m : ℕ, (g' ^ (n + m)).left = (g' ^ n).left * (CoxeterExtension.autHom hD) (x ^ n)
      (g' ^ m).left := by
    intro n m
    rw [pow_add, mul_left, ext_right_pow, hr]
  let b (m : ℕ) := D.coxeterRetraction ((x ^ m • ·) '' L) (g' ^ m).left
  have hshift : ∀ n ≥ N, ∀ m ≥ N, (g' ^ (n + m)).left = (CoxeterExtension.autHom hD) (x ^ n) (b m)
      := by
    intro n hn m hm
    rw [← hsupp' (n + m), hadd, map_mul]
    conv_lhs => rw [← hsupp' n, ← hsupp' m]
    rw [coxeterRetraction_autHom, coxeterRetraction_coxeterRetraction,
      coxeterRetraction_coxeterRetraction]
    have e1 : (L ∪ (x ^ (n + m) • ·) '' L) ∩ (L ∪ (x ^ n • ·) '' L) = L := by
      refine subset_antisymm ?_ fun w hw => ⟨Or.inl hw, Or.inl hw⟩
      rintro w ⟨hw | ⟨v, hv, rfl⟩, hw' | ⟨u, hu, hu'⟩⟩
      · exact hw
      · exact hw
      · exact absurd hw' (hN _ (le_add_right hn) v hv)
      · refine absurd ?_ (hN m hm v hv)
        simp only [pow_add, mul_smul, smul_left_cancel_iff] at hu'
        exact hu' ▸ hu
    have e2 : ((x ^ n • ·) ⁻¹' (L ∪ (x ^ (n + m) • ·) '' L)) ∩ (L ∪ (x ^ m • ·) '' L) =
        (x ^ m • ·) '' L := by
      refine subset_antisymm ?_ ?_
      · rintro w ⟨hw, hw' | hw'⟩
        · rcases hw with hw | ⟨v, hv, hv'⟩
          · exact absurd hw (hN n hn w hw')
          · simp only [pow_add, mul_smul, smul_left_cancel_iff] at hv'
            exact ⟨v, hv, hv'⟩
        · exact hw'
      · rintro w ⟨v, hv, rfl⟩
        exact ⟨Or.inr ⟨v, hv, by simp [pow_add, mul_smul]⟩, Or.inr ⟨v, hv, rfl⟩⟩
    rw [e1, e2, show D.coxeterRetraction L (g' ^ n).left = 1 from hL' n hn, one_mul]
  have hbig : ∀ n ≥ 2 * N, (g' ^ n).left = 1 := by
    intro n hn
    have h1 := hshift (n - N) (by omega) N le_rfl
    have h2 := hshift (n - N + n) (by omega) N le_rfl
    rw [show n - N + N = n by omega] at h1
    rw [show n - N + n + N = n + n by omega, hadd] at h2
    rw [h1, ← MulAut.mul_apply, ← map_mul, ← pow_add, show n + (n - N) = n - N + n by omega,
      mul_eq_right] at h2
    rw [h1, h2]
  have hg1 : g'.left = 1 := by
    have := hadd (2 * N) 1
    rw [hbig _ le_rfl, hbig _ (by omega), pow_one, one_mul] at this
    exact ((CoxeterExtension.autHom hD) (x ^ (2 * N))).map_eq_one_iff.1 this.symm
  have hg'' : g' = inr x := SemidirectProduct.ext (by simp [hg1]) (by simp [hr])
  -- the second element
  have hcomm : Commute g' h' := by
    have := hgh.map (MulAut.conj (inl a : (CoxeterExtension.Ext hD))⁻¹).toMonoidHom
    simpa [hg', hh'] using this
  obtain ⟨F, hF⟩ := D.exists_finset_coxeterRetraction_eq_self h'.left
  obtain ⟨k, hk⟩ := exists_forall_pow_smul_notMem (p := x) F.finite_toSet fun v _ => hxfree v
  have hfix : (CoxeterExtension.autHom hD) (x ^ k) h'.left = h'.left := by
    have := congrArg SemidirectProduct.left ((hcomm.pow_left k)).eq
    simpa [hg'', ext_right_pow, ← map_pow] using this
  have hh1 : h'.left = 1 := by
    have : D.coxeterRetraction (F : Set V) ((CoxeterExtension.autHom hD) (x ^ k) h'.left) = 1 := by
      refine coxeterRetraction_eq_one_of_disjoint ?_ (D.coxeterRetraction_image_autHom hD _ hF)
      rw [Set.disjoint_left]
      rintro w ⟨v, hv, rfl⟩ hw
      exact hk k le_rfl v hv hw
    rwa [hfix, hF] at this
  have hh'' : h' = inr y := SemidirectProduct.ext (by simp [hh1]) (by simp [hh', hy])
  exact ⟨a, by rw [← hg'', hg']; group, by rw [← hh'', hh']; group⟩

/-- A relation between two powers of a Coxeter element under conjugation can be iterated. -/
theorem conj_inl_zpow_pow {t : (CoxeterExtension.Ext hD)} {c : D.coxeterMatrix.Group} {p q : ℤ}
    (h : t * inl (c ^ p) * t⁻¹ = inl (c ^ q)) (n : ℕ) :
    t ^ n * inl (c ^ (p ^ n)) * (t ^ n)⁻¹ = inl (c ^ (q ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc t ^ (n + 1) * inl (c ^ (p ^ (n + 1))) * (t ^ (n + 1))⁻¹
        = t ^ n * (t * inl (c ^ p) * t⁻¹) ^ (p ^ n) * (t ^ n)⁻¹ := by
          rw [conj_zpow, ← map_zpow, ← zpow_mul, ← pow_succ', pow_succ]
          group
      _ = (t ^ n * inl (c ^ (p ^ n)) * (t ^ n)⁻¹) ^ q := by
          rw [h, ← map_zpow, ← zpow_mul, conj_zpow, ← map_zpow, ← zpow_mul, mul_comm]
      _ = inl (c ^ (q ^ (n + 1))) := by rw [ih, ← map_zpow, ← zpow_mul, pow_succ]

/-- An element supported in vertices fixed by `p` is fixed by `p`. -/
theorem autHom_eq_self_of_fixed {p : P} {F : Set V} (hF : ∀ v ∈ F, p • v = v)
    {c : D.coxeterMatrix.Group} (hc : D.coxeterRetraction F c = c) : (CoxeterExtension.autHom hD) p
        c = c := by
  suffices ((CoxeterExtension.autHom hD) p).toMonoidHom.comp (D.coxeterRetraction F) =
      D.coxeterRetraction F by
    simpa [hc] using DFunLike.congr_fun this c
  refine D.coxeterMatrix.toCoxeterSystem.ext_simple fun v => ?_
  by_cases hv : v ∈ F
  · simp [coxeterRetraction_simple_of_mem, hv, hF v hv]
  · simp [coxeterRetraction_simple_of_notMem, hv]

/-- If `t` conjugates a power of a Coxeter element to another one, a later pair of powers is
related by a Coxeter element through a retraction to vertices fixed by a power of the image. -/
theorem exists_fixed_of_conj_zpow {t : (CoxeterExtension.Ext hD)} {c : D.coxeterMatrix.Group} {p q
    : ℤ}
    (h : t * inl (c ^ p) * t⁻¹ = inl (c ^ q)) :
    ∃ n > 0, ∃ (F : Set V) (d : D.coxeterMatrix.Group),
      (∀ v ∈ F, t.right ^ n • v = v) ∧
        d * D.coxeterRetraction F c ^ (p ^ n) * d⁻¹ = c ^ (q ^ n) := by
  obtain ⟨F₀, hF₀⟩ := D.exists_finset_coxeterRetraction_eq_self c
  obtain ⟨n, hn, hfix⟩ := exists_pos_forall_pow_smul_eq t.right F₀.finite_toSet
  set F : Set V := ((t.right ^ n • ·) ⁻¹' ↑F₀) ∩ ↑F₀ with hFdef
  have hFfix : ∀ v ∈ F, t.right ^ n • v = v := fun v hv => hfix v hv.2 hv.1
  refine ⟨n, hn, F, D.coxeterRetraction (F₀ : Set V) (t ^ n).left, hFfix, ?_⟩
  have e := congrArg SemidirectProduct.left (conj_inl_zpow_pow h n)
  simp only [mul_left, mul_right, inv_left, left_inl, right_inl, mul_one, ext_right_pow] at e
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at e
  replace e := congrArg (D.coxeterRetraction (F₀ : Set V)) e
  rw [map_mul, map_mul, map_inv, coxeterRetraction_autHom] at e
  conv_lhs at e => rw [← hF₀, map_zpow, map_zpow, coxeterRetraction_coxeterRetraction, ← hFdef,
    autHom_eq_self_of_fixed hFfix
      (by rw [coxeterRetraction_coxeterRetraction, Set.inter_self])]
  rw [e, map_zpow, hF₀]

/-- An element with trivial image lies in the Coxeter group. -/
theorem eq_inl_left_of_right {g : (CoxeterExtension.Ext hD)} (h : g.right = 1) : g = inl g.left :=
  SemidirectProduct.ext (by simp) (by simp [h])

/-- **The kinds of tori.** Suppose that the free abelian subgroups of rank two of `P` act freely.
Then two commuting elements of the extension with no relation between their powers are
simultaneously conjugate to their images, or a product of their powers is conjugate to a Coxeter
element `e` of infinite order for which there are distinct nonadjacent vertices `u` and `v` such
that an element of `P` of infinite order fixes both and commutes with `e`, or `e` is supported in
their common neighbours and so commutes with both reflections. -/
theorem exists_conj_inr_or_exists_commute_pair
    (hP : ∀ x y : P, Commute x y → (∀ i j : ℤ, x ^ i * y ^ j = 1 → i = 0 ∧ j = 0) →
      ∀ (i j : ℤ) (v : V), (x ^ i * y ^ j) • v = v → i = 0 ∧ j = 0)
    {g h : (CoxeterExtension.Ext hD)} (hgh : Commute g h)
    (hind : ∀ i j : ℤ, g ^ i * h ^ j = 1 → i = 0 ∧ j = 0) :
    (∃ a, g = inl a * inr g.right * (inl a)⁻¹ ∧ h = inl a * inr h.right * (inl a)⁻¹) ∨
      ∃ (a e : D.coxeterMatrix.Group) (i j : ℤ) (u v : V),
        g ^ i * h ^ j = inl a * inl e * (inl a)⁻¹ ∧ ¬IsOfFinOrder e ∧ u ≠ v ∧ ¬D.Adj u v ∧
          ((∃ x : P, ¬IsOfFinOrder x ∧ Commute (inr x : (CoxeterExtension.Ext hD)) (inl e) ∧ x • u
              = u ∧ x • v = v) ∨
            (D.coxeterRetraction (D.neighborSet u ∩ D.neighborSet v) e = e ∧
              Commute (CoxeterExtension.gen hD u) (inl e) ∧
              Commute (CoxeterExtension.gen hD v) (inl e))) := by
  by_cases hr : ∀ i j : ℤ, g.right ^ i * h.right ^ j = 1 → i = 0 ∧ j = 0
  · exact Or.inl (exists_conj_inr_of_commute_of_free hgh
      (hP _ _ (hgh.map (rightHom : (CoxeterExtension.Ext hD) →* P)) hr))
  obtain ⟨i, j, hij, hne⟩ : ∃ i j : ℤ, g.right ^ i * h.right ^ j = 1 ∧ ¬(i = 0 ∧ j = 0) := by
    by_contra hcon
    exact hr fun i j e => by_contra fun hne => hcon ⟨i, j, e, hne⟩
  set n := g ^ i * h ^ j with hn
  have hn' : n = inl n.left := eq_inl_left_of_right (by
    rw [hn]; change rightHom (g ^ i * h ^ j) = 1
    rwa [map_mul, map_zpow, map_zpow])
  have hninf : ¬IsOfFinOrder n.left := fun e => by
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_zpow_eq_one.1 e
    have : n ^ k = 1 := by rw [hn', ← map_zpow, hk1, map_one]
    rw [hn, (hgh.zpow_zpow i j).mul_zpow, ← zpow_mul, ← zpow_mul] at this
    have := hind _ _ this
    simp only [mul_eq_zero, hk, or_false] at this
    exact hne this
  by_cases hfin : IsOfFinOrder g.right ∧ IsOfFinOrder h.right
  · obtain ⟨k, hk, hkg⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin.1
    obtain ⟨l, hl, hlh⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin.2
    rw [← ext_right_pow] at hkg hlh
    obtain ⟨p, q, u, v, e, hne, hadj, he, heL, hconj⟩ := exists_isConj_common_neighbours
      (a := (g ^ k).left) (b := (h ^ l).left)
      (by
        have := (hgh.pow_pow k l).eq
        rw [eq_inl_left_of_right hkg, eq_inl_left_of_right hlh, ← map_mul, ← map_mul,
          inl_inj] at this
        exact this)
      fun p q e => by
        have e' : (g ^ k) ^ p * (h ^ l) ^ q = 1 := by
          rw [eq_inl_left_of_right hkg, eq_inl_left_of_right hlh, ← map_zpow, ← map_zpow,
            ← map_mul, e, map_one]
        have := hind (k * p) (l * q) (by simpa [zpow_mul] using e')
        simpa [hk.ne', hl.ne'] using this
    obtain ⟨a, ha⟩ := isConj_iff.1 hconj
    have hcomm : ∀ w, D.coxeterRetraction (D.neighborSet w) e = e →
        Commute (CoxeterExtension.gen hD w) (inl e) := fun w hw =>
      (hw ▸ D.commute_simple_coxeterRetraction_neighborSet w e).map inl
    refine Or.inr ⟨a, e, k * p, l * q, u, v, ?_, he, hne, hadj, Or.inr ⟨heL,
      hcomm u (coxeterRetraction_eq_self_of_subset Set.inter_subset_left heL),
      hcomm v (coxeterRetraction_eq_self_of_subset Set.inter_subset_right heL)⟩⟩
    rw [zpow_mul, zpow_natCast, zpow_mul, zpow_natCast, eq_inl_left_of_right hkg,
      eq_inl_left_of_right hlh, ← map_zpow, ← map_zpow, ← map_mul, ← map_inv, ← map_mul,
      ← map_mul, ha]
  obtain ⟨t, htn, ht⟩ : ∃ t : (CoxeterExtension.Ext hD), Commute t n ∧ ¬IsOfFinOrder t.right := by
    rcases not_and_or.1 hfin with ht | ht
    · exact ⟨g, ((Commute.refl g).zpow_right i).mul_right (hgh.zpow_right j), ht⟩
    · exact ⟨h, (hgh.symm.zpow_right i).mul_right ((Commute.refl h).zpow_right j), ht⟩
  obtain ⟨k, hk, F, a, hF, ha⟩ := exists_fixed_of_conj_zpow (t := t) (c := n.left) (p := 1)
    (q := 1) (by rw [zpow_one, ← hn', htn.eq, mul_inv_cancel_right])
  rw [one_pow, zpow_one, zpow_one] at ha
  set e := D.coxeterRetraction F n.left
  have heF : D.coxeterRetraction F e = e := by
    rw [coxeterRetraction_coxeterRetraction, Set.inter_self]
  have heinf : ¬IsOfFinOrder e := fun he => hninf (ha ▸ (by
    simpa [MulAut.conj_apply] using MonoidHom.isOfFinOrder (MulAut.conj a).toMonoidHom he))
  obtain ⟨u, hu, v, hv, huv, hadj⟩ : ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ ¬D.Adj u v := by
    by_contra hcon
    refine heinf (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩)
    rw [pow_two]
    refine mul_self_eq_one_of_isClique (fun u hu v hv huv => ?_) heF
    by_contra hadj
    exact hcon ⟨u, hu, v, hv, huv, hadj⟩
  refine Or.inr ⟨a, e, i, j, u, v, ?_, heinf, huv, hadj,
    Or.inl ⟨t.right ^ k, fun hx => ht (hx.of_pow hk.ne'), ?_, hF u hu, hF v hv⟩⟩
  · rw [← hn, ← map_inv, ← map_mul, ← map_mul, ha, ← hn']
  · refine SemidirectProduct.ext ?_ (by simp)
    rw [mul_left, mul_left, left_inr, right_inr, left_inl, right_inl, map_one,
      one_mul, mul_one, autHom_eq_self_of_fixed hF heF]

/-- **No new Baumslag–Solitar relations.** If in `P` conjugate nonzero powers of an element of
infinite order have exponents equal up to sign, then so it is in the extension. -/
theorem natAbs_eq_of_isConj_zpow_ext
    (hP : ∀ (r : P) (p q : ℤ), ¬IsOfFinOrder r → p ≠ 0 → q ≠ 0 → IsConj (r ^ p) (r ^ q) →
      p.natAbs = q.natAbs)
    {g : (CoxeterExtension.Ext hD)} (hg : ¬IsOfFinOrder g) {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : IsConj (g ^ p) (g ^ q)) : p.natAbs = q.natAbs := by
  by_cases hgr : IsOfFinOrder g.right
  swap
  · refine hP _ p q hgr hp hq ?_
    have := (rightHom : (CoxeterExtension.Ext hD) →* P).map_isConj h
    rwa [map_zpow, map_zpow] at this
  obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 hgr
  rw [← ext_right_pow] at hk1
  set c := (g ^ k).left
  have hgk : g ^ k = inl c := eq_inl_left_of_right hk1
  have hc : ¬IsOfFinOrder c := fun e =>
    hg (IsOfFinOrder.of_pow (n := k) (hgk ▸ MonoidHom.isOfFinOrder (inl : _ →*
        (CoxeterExtension.Ext hD)) e) hk.ne')
  obtain ⟨t, ht⟩ := isConj_iff.1 h
  have ht' : t * inl (c ^ p) * t⁻¹ = inl (c ^ q) := by
    rw [map_zpow, map_zpow, ← hgk, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul,
      mul_comm (k : ℤ), zpow_mul, ← conj_zpow, ht]
  obtain ⟨n, hn, F, d, -, hd⟩ := exists_fixed_of_conj_zpow ht'
  set e := D.coxeterRetraction F c with he
  have heinf : ¬IsOfFinOrder e := fun hfin => by
    obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_zpow_eq_one.1 hfin
    refine hc (isOfFinOrder_iff_zpow_eq_one.2 ⟨q ^ n * m, mul_ne_zero (pow_ne_zero n hq) hm, ?_⟩)
    rw [zpow_mul, ← hd, conj_zpow, ← zpow_mul, mul_comm, zpow_mul, hm1, one_zpow, mul_one,
      mul_inv_cancel]
  have := congrArg (D.coxeterRetraction F) hd
  rw [map_mul, map_mul, map_inv, map_zpow, map_zpow,
    show D.coxeterRetraction F e = e by rw [he, coxeterRetraction_coxeterRetraction,
        Set.inter_self],
    ← he] at this
  have := natAbs_eq_of_isConj_zpow heinf (pow_ne_zero n hp) (pow_ne_zero n hq)
    (isConj_iff.2 ⟨_, this⟩)
  rw [Int.natAbs_pow, Int.natAbs_pow] at this
  exact Nat.pow_left_injective hn.ne' this

end SimpleGraph
