import Canon.Lemmas.Cluster.Positivity.TopNumber
import Canon.Lemmas.Links3.Proofs.Cluster.ElementaryAutomorphism
import Canon.Published3.Cluster.TwoWallScattering

/-!
# The scattering of two walls in the proof of positivity

The proof of positivity expands a product of two elementary maps in rank two, in the wrong order,
into the product of the swapped pair with maps of intermediate slope between them. These maps are
the rays of the official scattering of two walls.

## Main results

* `Published3.Links.TwoWallScattering.powerProduct_eq_prodMap`: the composites agree.
* `Published3.Links.TwoWallScattering.isTwoWallScattering_iff`: what the official rays are in terms
  of the proof.
* `Published3.Links.TwoWallScattering.expands_iff`: the expansions to an order exist exactly when
  the official rays to this order do.
-/

open Finset Cluster.Positivity

namespace Published3.Links.TwoWallScattering

section Products

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- The degree and the number of the elementary map of a wall with the function
`(1 + z ^ p*(n)) ^ c`. -/
noncomputable def elementary (x : (ex →₀ ℕ) × ℕ) : (ex →₀ ℕ) × ℚ :=
  (x.1, (x.2 : ℚ) / (univ.gcd ⇑x.1 : ℕ))

/-- The composite of the crossings of a list of walls is a product of elementary maps. -/
theorem powerProduct_eq_prodMap (hB : ∀ i j : ex, B i j = -B j i) (l : List ((ex →₀ ℕ) × ℕ)) :
    Published3.Cluster.powerProduct ℚ B l =
      ((classicalForm hB).prodMap (l.map elementary)).toFun := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have h : Published3.Cluster.powerProduct ℚ B (l ++ [x]) =
        Cluster.crossingComp B ((classicalForm hB).elem (elementary x)).toFun
          (Published3.Cluster.powerProduct ℚ B l) := by
      rw [elementary, ElementaryAutomorphism.elem_classicalForm]
      simp [Published3.Cluster.powerProduct]
    rw [h, ih, List.map_append, SkewForm.prodMap_append, List.map_singleton, SkewForm.prodMap_cons,
      SkewForm.prodMap_nil, mul_one]
    funext m
    ext ν
    rw [MonomialMap.coeff_mul_toFun, Cluster.coeff_crossingComp]
    simp only [classicalForm_expo]

end Products

/-- The exchange matrix of rank two with the entries `1` and `-1`. -/
def matrix : Matrix (Fin 2) (univ : Finset (Fin 2)) ℤ :=
  (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix id (↑)

/-- The matrix is skew-symmetric. -/
theorem matrix_skew : ∀ i j : (univ : Finset (Fin 2)), matrix i j = -matrix j i := by
  decide

/-- The degrees of the proofs are indexed by two numbers, the official ones by the mutable
indices. -/
def degrees : (Fin 2 →₀ ℕ) ≃+ ((univ : Finset (Fin 2)) →₀ ℕ) :=
  Finsupp.domCongr (Equiv.subtypeUnivEquiv mem_univ).symm

/-- The two ways to write a degree have the same entries. -/
theorem degrees_apply (u : Fin 2 →₀ ℕ) (i : (univ : Finset (Fin 2))) : degrees u i = u i :=
  rfl

/-- Official exponents are pairs of integers, those of the proofs pairs of rational numbers. -/
def exponents : (Fin 2 → ℤ) →+ ℚ × ℚ :=
  ((Int.castAddHom ℚ).comp (Pi.evalAddMonoidHom _ 0)).prod
    ((Int.castAddHom ℚ).comp (Pi.evalAddMonoidHom _ 1))

/-- The pair of an exponent. -/
theorem exponents_apply (m : Fin 2 → ℤ) : exponents m = ((m 0 : ℚ), (m 1 : ℚ)) :=
  rfl

/-- A sum over the two mutable indices. -/
theorem sum_univ (f : ↥(univ : Finset (Fin 2)) → ℤ) :
    ∑ i, f i = f ⟨0, mem_univ 0⟩ + f ⟨1, mem_univ 1⟩ := by
  rw [← Fin.sum_univ_two fun i => f ⟨i, mem_univ i⟩]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv mem_univ) _ _ fun _ => rfl

/-- The exponents of the degrees agree. -/
theorem exponents_expo (u : Fin 2 →₀ ℕ) :
    exponents ((classicalForm matrix_skew).expo (degrees u)) = RankTwo.form.expo u := by
  rw [classicalForm_expo, RankTwo.form_expo, exponents_apply, Cluster.wallExponent]
  simp [Matrix.mulVec, dotProduct, matrix, degrees_apply]

/-- The linear forms of the degrees agree. -/
theorem normal_degrees (u : Fin 2 →₀ ℕ) (m : Fin 2 → ℤ) :
    (classicalForm matrix_skew).normal (degrees u) m = RankTwo.form.normal u (exponents m) := by
  rw [classicalForm_normal, RankTwo.form_normal, exponents_apply, Cluster.wallHeight,
    Cluster.dotProduct_wallNormal_eq, sum_univ]
  simp [degrees_apply, mul_comm]

/-- Products of elementary maps have the same coefficients for both ways to write the degrees. -/
theorem coeff_prodMap_degrees (l : List ((Fin 2 →₀ ℕ) × ℚ)) (m : Fin 2 → ℤ) (u : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff (degrees u) (((classicalForm matrix_skew).prodMap
        (l.map fun e => (degrees e.1, e.2))).toFun m) =
      MvPowerSeries.coeff u ((RankTwo.form.prodMap l).toFun (exponents m)) := by
  have hπ : Function.Injective degrees.toAddMonoidHom := degrees.injective
  have h : (RankTwo.form.prodMap l).pull (S := classicalForm matrix_skew) hπ exponents =
      (classicalForm matrix_skew).prodMap (l.map fun e => (degrees e.1, e.2)) := by
    unfold SkewForm.prodMap
    rw [MonomialMap.pull_list_prod hπ exponents exponents_expo, List.map_map]
    exact congrArg _ (List.map_congr_left fun e _ =>
      SkewForm.pull_elem _ hπ exponents e.1 fun m => by rw [← normal_degrees]; rfl)
  rw [← h]
  exact coeff_pushDegree hπ _ u

/-- Series with constant term one agree on a lower set when some of their powers do. -/
theorem seriesAgree_of_pow {σ : Type*} {D : Set (σ →₀ ℕ)} (hD : IsLowerSet D)
    {f g : MvPowerSeries σ ℚ} (hf : MvPowerSeries.constantCoeff f = 1)
    (hg : MvPowerSeries.constantCoeff g = 1) {n : ℕ} (hn : n ≠ 0)
    (h : SeriesAgree D (f ^ n) (g ^ n)) : SeriesAgree D f g := by
  set s := ∑ i ∈ range n, f ^ i * g ^ (n - 1 - i)
  have hs : MvPowerSeries.constantCoeff s ≠ 0 := by
    simp [s, hf, hg, hn]
  have h0 : SeriesAgree D (f ^ n - g ^ n) 0 := fun ν hν => by
    rw [map_sub, h ν hν, sub_self, map_zero]
  have e : f - g = s⁻¹ * (f ^ n - g ^ n) := by
    rw [← (Commute.all f g).geom_sum₂_mul, ← mul_assoc, MvPowerSeries.inv_mul_cancel s hs, one_mul]
  intro ν hν
  rw [← sub_eq_zero, ← map_sub, e, SeriesAgree.mul hD (.refl s⁻¹) h0 ν hν, mul_zero, map_zero]

/-- Monomial maps agree on a lower set when they do at the integer exponents. -/
theorem agree_of_exponents {D : Set (Fin 2 →₀ ℕ)} (hD : IsLowerSet D)
    {F G : MonomialMap RankTwo.form}
    (h : ∀ m, SeriesAgree D (F.toFun (exponents m)) (G.toFun (exponents m))) :
    MonomialMap.Agree D F G := fun m => by
  have hpow (H : MonomialMap RankTwo.form) (n : ℕ) : H.toFun (n • m) = H.toFun m ^ n := by
    induction n with
    | zero => rw [zero_smul, H.map_zero', pow_zero]
    | succ n ih => rw [add_smul, one_smul, H.map_add', ih, pow_succ]
  have hm : (m.1.den * m.2.den) • m = exponents ![m.1.num * m.2.den, m.2.num * m.1.den] := by
    have h₁ := Rat.mul_den_eq_num m.1
    have h₂ := Rat.mul_den_eq_num m.2
    refine Prod.ext ?_ ?_ <;> simp [exponents_apply, nsmul_eq_mul]
    · linear_combination (m.2.den : ℚ) * h₁
    · linear_combination (m.1.den : ℚ) * h₂
  refine seriesAgree_of_pow hD (F.constantCoeff' m) (G.constantCoeff' m)
    (mul_ne_zero m.1.den_ne_zero m.2.den_ne_zero) ?_
  rw [← hpow, ← hpow, hm]
  exact h _

/-- The greatest number that divides a degree. -/
theorem gcd_degrees (u : Fin 2 →₀ ℕ) : univ.gcd ⇑(degrees u) = (u 0).gcd (u 1) := by
  have h (i : ↥(univ : Finset (Fin 2))) : univ.gcd ⇑(degrees u) ∣ u i := gcd_dvd (mem_univ i)
  refine Nat.dvd_antisymm (Nat.dvd_gcd (h ⟨0, mem_univ 0⟩) (h ⟨1, mem_univ 1⟩))
    (Finset.dvd_gcd fun ⟨i, _⟩ _ => ?_)
  fin_cases i
  exacts [Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _]

open RankTwo (fst snd)

/-- The degree and the number of the elementary map of a ray `(a, b, c)`. -/
noncomputable def ray (x : ℕ × ℕ × ℕ) : (Fin 2 →₀ ℕ) × ℚ :=
  (x.2.1 • fst + x.1 • snd, (x.2.2 : ℚ) / (x.2.1.gcd x.1 : ℕ))

/-- The first entry of the degree of a ray. -/
theorem ray_zero (x : ℕ × ℕ × ℕ) : (ray x).1 0 = x.2.1 := by
  simp [ray]

/-- The second entry of the degree of a ray. -/
theorem ray_one (x : ℕ × ℕ × ℕ) : (ray x).1 1 = x.1 := by
  simp [ray]

/-- The elementary map of a ray in both ways to write the degrees. -/
theorem elementary_ray (x : ℕ × ℕ × ℕ) :
    elementary (x.1 • degrees snd + x.2.1 • degrees fst, x.2.2) =
      (degrees (ray x).1, (ray x).2) := by
  have h : x.1 • degrees snd + x.2.1 • degrees fst = degrees (ray x).1 := by
    rw [ray, map_add, map_nsmul, map_nsmul, add_comm]
  rw [elementary, h, gcd_degrees, ray_zero, ray_one]
  rfl

/-- The elementary map of one of the two walls in both ways to write the degrees. -/
theorem elementary_basic (i : Fin 2) (c : ℕ) :
    elementary (degrees (Finsupp.single i 1), c) = (degrees (Finsupp.single i 1), (c : ℚ)) := by
  rw [elementary, gcd_degrees]
  fin_cases i <;> simp

/-- The official order of a term is the weight of its degree. -/
theorem degree_degrees (u : Fin 2 →₀ ℕ) : (degrees u).degree = RankTwo.slope.weight u := by
  rw [RankTwo.slope_weight, Finsupp.degree_eq_sum, ← Fin.sum_univ_two]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv mem_univ) _ _ fun _ => rfl

/-- The official order of the rays is the order of the slopes. -/
theorem sorted_map_ray {l : List (ℕ × ℕ × ℕ)} : RankTwo.slope.Sorted (l.map ray) ↔
    l.Pairwise fun x y => y.2.1 * x.1 ≤ x.2.1 * y.1 := by
  rw [Slope.Sorted, List.pairwise_map]
  refine List.Pairwise.iff fun x y => ?_
  change ((ray x).1 1 : ℚ) * ((ray y).1 0 + (ray y).1 1 : ℕ) ≤
    ((ray y).1 1 : ℚ) * ((ray x).1 0 + (ray x).1 1 : ℕ) ↔ _
  rw [ray_zero, ray_zero, ray_one, ray_one, ← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

/-- **The rays of two walls.** For the two basic degrees, with the exponents `q` and `p`, a list of
positive triples gives the official rays to the order `N` exactly when its elementary maps are
sorted by slope and lie between the swapped pair in a product equal to the wrong one to this
order. -/
theorem isTwoWallScattering_iff {p q N : ℕ} {l : List (ℕ × ℕ × ℕ)} :
    Published3.Cluster.IsTwoWallScattering ℚ matrix (degrees snd) (degrees fst) q p N l ↔
      (∀ x ∈ l, 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2) ∧ RankTwo.slope.Sorted (l.map ray) ∧
        MonomialMap.Agree (RankTwo.slope.level N)
          (RankTwo.form.prodMap [(snd, (q : ℚ)), (fst, (p : ℚ))])
          (RankTwo.form.prodMap ((fst, (p : ℚ)) :: l.map ray ++ [(snd, (q : ℚ))])) := by
  set φ : (Fin 2 →₀ ℕ) × ℚ → (↥(univ : Finset (Fin 2)) →₀ ℕ) × ℚ := fun e => (degrees e.1, e.2)
  have h₁ : [(degrees snd, q), (degrees fst, p)].map elementary =
      [(snd, (q : ℚ)), (fst, (p : ℚ))].map φ := by
    simp [elementary_basic, φ]
  set l' := l.map fun x => (x.1 • degrees snd + x.2.1 • degrees fst, x.2.2) with hl'
  have h₂ : ((degrees fst, p) :: l' ++ [(degrees snd, q)]).map elementary =
        ((fst, (p : ℚ)) :: l.map ray ++ [(snd, (q : ℚ))]).map φ := by
    simp [hl', elementary_basic, elementary_ray, φ, Function.comp_def]
  have key : (∀ m ν, ν.degree ≤ N →
      MvPowerSeries.coeff ν (Published3.Cluster.powerProduct ℚ matrix
        [(degrees snd, q), (degrees fst, p)] m) =
      MvPowerSeries.coeff ν (Published3.Cluster.powerProduct ℚ matrix
        ((degrees fst, p) :: l' ++ [(degrees snd, q)]) m)) ↔
      MonomialMap.Agree (RankTwo.slope.level N)
          (RankTwo.form.prodMap [(snd, (q : ℚ)), (fst, (p : ℚ))])
          (RankTwo.form.prodMap ((fst, (p : ℚ)) :: l.map ray ++ [(snd, (q : ℚ))])) := by
    rw [powerProduct_eq_prodMap matrix_skew, powerProduct_eq_prodMap matrix_skew, h₁, h₂]
    refine ⟨fun h => agree_of_exponents (RankTwo.slope.isLowerSet_level N) fun m u hu => ?_,
      fun h m ν hν => ?_⟩
    · rw [← coeff_prodMap_degrees, ← coeff_prodMap_degrees]
      exact h m (degrees u) ((degree_degrees u).trans_le hu)
    · obtain ⟨u, rfl⟩ := degrees.surjective ν
      rw [coeff_prodMap_degrees, coeff_prodMap_degrees]
      exact h _ u ((degree_degrees u).symm.trans_le hν)
  rw [sorted_map_ray, ← key]
  exact ⟨fun h => ⟨h.pos, h.pairwise_slope, h.coeff_eq⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Along the two axes the elementary maps of mixed degrees do not matter, and the two basic ones
commute. -/
theorem agree_axes {p q : ℚ} {l : List ((Fin 2 →₀ ℕ) × ℚ)}
    (hl : ∀ e ∈ l, e.1 0 ≠ 0 ∧ e.1 1 ≠ 0) :
    MonomialMap.Agree {u | u 0 = 0 ∨ u 1 = 0} (RankTwo.form.prodMap [(snd, q), (fst, p)])
      (RankTwo.form.prodMap ((fst, p) :: l ++ [(snd, q)])) := by
  classical
  have hD : IsLowerSet {u : Fin 2 →₀ ℕ | u 0 = 0 ∨ u 1 = 0} := fun a b hba ha =>
    Or.imp (fun h => Nat.le_zero.1 ((hba 0).trans_eq h))
      (fun h => Nat.le_zero.1 ((hba 1).trans_eq h)) ha
  have h₁ : MonomialMap.Agree {u | u 0 = 0 ∨ u 1 = 0} (RankTwo.form.prodMap l) 1 := by
    refine (RankTwo.form.agree_prodMap_filter hD l).trans ?_
    rw [List.filter_eq_nil_iff.2 fun e he => by simpa using hl e he]
    exact .refl _
  simp only [List.cons_append, SkewForm.prodMap_cons, SkewForm.prodMap_append, SkewForm.prodMap_nil,
    mul_one]
  refine (RankTwo.form.agree_elem_comm hD (snd, q) (fst, p) (by simp)).trans ?_
  refine (MonomialMap.Agree.refl _).mul hD ?_
  have h₂ := h₁.symm.mul hD (.refl (RankTwo.form.elem (snd, q)))
  rwa [one_mul] at h₂

/-- A positive number at a mixed degree that has integer exponents is that of a ray. -/
theorem exists_ray_eq {e : (Fin 2 →₀ ℕ) × ℚ} (h0 : e.1 0 ≠ 0) (h1 : e.1 1 ≠ 0) (he : e.2 ≠ 0)
    (h : RankTwo.slope.Good RankTwo.lattice e) :
    ∃ x : {x : ℕ × ℕ × ℕ // 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2}, ray x = e := by
  obtain ⟨u, c⟩ := e
  obtain ⟨-, -, hc, hI⟩ := h
  have hg : 0 < (u 0).gcd (u 1) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h0)
  obtain ⟨k, hk⟩ := hI (exponents ![(u 0).gcdA (u 1), (u 0).gcdB (u 1)]) ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hb : ((u 0).gcd (u 1) : ℚ) = u 0 * (u 0).gcdA (u 1) + u 1 * (u 0).gcdB (u 1) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab (u 0) (u 1)
  replace hk : c * ((u 0).gcd (u 1) : ℕ) = k := by
    rw [hb, ← hk, RankTwo.form_normal, exponents_apply]
    simp
  have hg' : (0 : ℚ) < ((u 0).gcd (u 1) : ℕ) := Nat.cast_pos.2 hg
  have hk0 : (0 : ℚ) < k := hk ▸ mul_pos (lt_of_le_of_ne hc he.symm) hg'
  lift k to ℕ using by exact_mod_cast hk0.le
  refine ⟨⟨(u 1, u 0, k), Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h0, by exact_mod_cast hk0⟩,
    Prod.ext ?_ ?_⟩
  · ext i
    fin_cases i
    · exact ray_zero _
    · exact ray_one _
  · exact (div_eq_iff hg'.ne').2 (by exact_mod_cast hk.symm)

/-- **The expansion of two walls.** The expansions of the proof of positivity exist to the order `N`
exactly when there are official rays to this order, for the two basic degrees of the exchange matrix
of rank two with the entries `1` and `-1` and all exponents. -/
theorem expands_iff {N : ℕ} : RankTwo.Expands N ↔ ∀ p q : ℕ, ∃ l,
    Published3.Cluster.IsTwoWallScattering ℚ matrix (degrees snd) (degrees fst) q p N l := by
  have hcat (a b : (Fin 2 →₀ ℕ) × ℚ) (l : List ((Fin 2 →₀ ℕ) × ℚ)) :
      RankTwo.form.prodMap (a :: l ++ [b]) =
        RankTwo.form.elem a * (RankTwo.form.prodMap l * RankTwo.form.prodMap [b]) := by
    rw [List.cons_append, SkewForm.prodMap_cons, SkewForm.prodMap_append]
  simp only [isTwoWallScattering_iff]
  refine ⟨fun h p q => ?_, fun h p q => ?_⟩
  · have hgood (i : Fin 2) (n : ℕ) :
        RankTwo.slope.Good RankTwo.lattice (Finsupp.single i 1, (n : ℚ)) := by
      have hi : Finsupp.single i 1 ≠ (0 : Fin 2 →₀ ℕ) := by simp
      refine ⟨AddSubmonoid.mem_top _, hi, Nat.cast_nonneg n, fun m hm => ?_⟩
      obtain ⟨k, hk⟩ := (RankTwo.good_one hi).2.2.2 m hm
      exact ⟨n * k, by rw [one_mul] at hk; push_cast; rw [hk]⟩
    have hw (i : Fin 2) : RankTwo.slope.weight (Finsupp.single i 1) = 1 := by
      rw [RankTwo.slope_weight]
      fin_cases i <;> simp
    obtain hN | hN := lt_or_ge N 2
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      have h₂ : snd + fst ∉ RankTwo.slope.level N := fun h₂ => by
        have h₃ : RankTwo.slope.weight (snd + fst) ≤ N := h₂
        rw [map_add, hw, hw] at h₃
        omega
      simpa [SkewForm.prodMap_cons, SkewForm.prodMap_nil] using RankTwo.form.agree_elem_comm
        (RankTwo.slope.isLowerSet_level N) (snd, (q : ℚ)) (fst, (p : ℚ)) h₂
    · obtain ⟨l, hl, hs, ha⟩ := RankTwo.slope.exists_pair RankTwo.expo_mem_lattice h
        (hgood 1 q) (hgood 0 p) (N := N) (fun h => by
          change ((Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 : ℚ) * RankTwo.slope.weight fst ≤
            ((Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 : ℚ) * _ at h
          rw [hw] at h
          norm_num at h) (by rwa [hw, hw]) (by rw [hw, hw])
      obtain ⟨l', hl'⟩ : l.filter (fun e => e.2 ≠ 0) ∈ Set.range (List.map
          fun x : {x : ℕ × ℕ × ℕ // 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2} => ray x) := by
        rw [Set.range_list_map]
        intro e he
        obtain ⟨he, he'⟩ := List.mem_filter.1 he
        obtain ⟨hg, ⟨i, j, hi, hj, hij⟩, -⟩ := hl e he
        refine exists_ray_eq ?_ ?_ (by simpa using he') hg <;> simpa [hij]
      refine ⟨l'.map Subtype.val, fun x hx => ?_, ?_, ?_⟩
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact y.2
      · rw [List.map_map]
        exact hl' ▸ hs.filter _
      · rw [hcat] at ha ⊢
        rwa [List.map_map, show l'.map (ray ∘ Subtype.val) = _ from hl',
          RankTwo.form.prodMap_filter_ne_zero l]
  · obtain ⟨l, hpos, hs, ha⟩ := h p q
    obtain ⟨l', hl', hs', hn, he⟩ := RankTwo.slope.exists_nodup
      (P := fun e => e.1 0 ≠ 0 ∧ e.1 1 ≠ 0 ∧ 0 ≤ e.2)
      (fun _ _ _ h h' => ⟨h.1, h.2.1, add_nonneg h.2.2 h'.2.2⟩)
      (fun e _ => AddSubmonoid.mem_top e.1) hs fun e he => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        rw [ray_zero, ray_one]
        exact ⟨(hpos x hx).2.1.ne', (hpos x hx).1.ne', by unfold ray; positivity⟩
    refine ⟨l', fun e he => (hl' e he).1, hs', hn, fun m ν hν => ?_⟩
    rcases hν with hν | hν
    · rw [ha m ν hν, hcat, hcat, he]
    · exact agree_axes (fun e he => ⟨(hl' e he).1.1, (hl' e he).1.2.1⟩) m ν hν

end Published3.Links.TwoWallScattering
