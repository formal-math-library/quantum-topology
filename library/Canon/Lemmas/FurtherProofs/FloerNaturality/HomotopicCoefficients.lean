/-
Homotopies between coefficients of maps of one flavour.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Corners
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.FlavourMaps
import Canon.Lemmas.FloerAnalysis.Flavours.SpinBlocks
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Homotopic coefficients

Two families of coefficients are homotopic in a flavour when they agree modulo two up to the
coefficients of a homotopy that acts in this flavour.  This is an equivalence relation, and the maps
of homotopic coefficients are chain homotopic over the polynomials in `U`.  It is enough to have one
homotopy for each bound on the multiplicities.  Homotopies come from coefficients with a third
corner, against a cycle in this corner, and from boundaries in it.

## Main definitions

* `FurtherProofs.FloerNaturality.AreHomotopicCoefficients`: the relation.

## Main results

* `FurtherProofs.FloerNaturality.AreHomotopicCoefficients.exists_sub_eq`: the maps are chain
  homotopic.
* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_of_truncated`: one homotopy for each
  bound.
* `FurtherProofs.FloerNaturality.cornerSum_homotopy`: a cycle in the corner.
* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_of_homologous`: homologous cycles in the
  corner.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerTheory.TriangleEdges
open FurtherTheory.FloerNaturality.Associativity (HasFlavour convolve_cornerSum_left
  convolve_cornerSum_right cornerSum_levelMap)
open FloerAnalysis.FlavourLevels (convolve RespectsBlock restrictCoeff)

noncomputable section

namespace FurtherProofs.FloerNaturality

section Flavour

variable {R : Type*} [CommRing R] {G G' : Type*} {f : Flavour} {F F' F'' : G → G' → ℤ → R}
  {a : G → G → ℤ → R} {b : G' → G' → ℤ → R}

/-- The coefficients `F` and `F'` agree, modulo two, up to those of a homotopy of the flavour `f`
between the complexes with the coefficients `a` and `b`. -/
def AreHomotopicCoefficients (f : Flavour) (a : G → G → ℤ → R) (b : G' → G' → ℤ → R)
    (F F' : G → G' → ℤ → R) : Prop :=
  ∃ h : G → G' → ℤ → R, HasFlavour f h ∧
    ∀ x y n, F x y n + F' x y n + convolve a h x y n + convolve h b x y n = 0

/-- Convolutions are additive on the right. -/
theorem convolve_add_right [Finite G] (h h' : G → G' → ℤ → R) (x : G) (y : G') (n : ℤ) :
    convolve a (h + h') x y n = convolve a h x y n + convolve a h' x y n := by
  have := Fintype.ofFinite G
  simp only [convolve, finsum_eq_sum_of_fintype, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Convolutions are additive on the left. -/
theorem convolve_add_left [Finite G'] (h h' : G → G' → ℤ → R) (x : G) (y : G') (n : ℤ) :
    convolve (h + h') b x y n = convolve h b x y n + convolve h' b x y n := by
  have := Fintype.ofFinite G'
  simp only [convolve, finsum_eq_sum_of_fintype, Pi.add_apply, add_mul, Finset.sum_add_distrib]

namespace AreHomotopicCoefficients

/-- The relation does not depend on the names of the second generators. -/
protected theorem congr_right {G'' : Type*} (e : G' ≃ G'') {b' : G'' → G'' → ℤ → R}
    {E E' : G → G'' → ℤ → R} (h : AreHomotopicCoefficients f a b F F')
    (hb : ∀ y z n, b' (e y) (e z) n = b y z n) (hE : ∀ x y n, E x (e y) n = F x y n)
    (hE' : ∀ x y n, E' x (e y) n = F' x y n) : AreHomotopicCoefficients f a b' E E' := by
  obtain ⟨h, hf, he⟩ := h
  refine ⟨fun x z => h x (e.symm z), ⟨fun x z n hn => hf.neg x _ n hn, fun hm x z =>
    hf.finite hm x _⟩, fun x z n => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective z
  rw [← he x y n, hE, hE']
  refine congrArg₂ (· + ·) (congrArg _ ?_) ?_
  · exact finsum_congr fun p => by simp only [e.symm_apply_apply]
  · exact ((finsum_comp_equiv e).symm.trans
      (finsum_congr fun p => by simp only [e.symm_apply_apply, hb]))

/-- The relation is symmetric. -/
protected theorem symm (h : AreHomotopicCoefficients f a b F F') :
    AreHomotopicCoefficients f a b F' F :=
  h.imp fun _ h => ⟨h.1, fun x y n => by rw [add_comm (F' x y n)]; exact h.2 x y n⟩

variable [CharP R 2] [Finite G] [Finite G']

/-- The relation is transitive. -/
protected theorem trans (h : AreHomotopicCoefficients f a b F F')
    (h' : AreHomotopicCoefficients f a b F' F'') : AreHomotopicCoefficients f a b F F'' := by
  obtain ⟨h, hf, he⟩ := h
  obtain ⟨h', hf', he'⟩ := h'
  refine ⟨h + h', hf.add hf', fun x y n => ?_⟩
  rw [convolve_add_right, convolve_add_left]
  linear_combination he x y n + he' x y n - F' x y n * (CharTwo.two_eq_zero (R := R))

/-- **The maps of homotopic coefficients are chain homotopic** over the polynomials in `U`. -/
theorem exists_sub_eq (h : AreHomotopicCoefficients f a b F F') (hF' : HasFlavour f F')
    (ha : HasFlavour f a) (hb : HasFlavour f b) :
    ∃ H : (G × f.levels →₀ R) →ₗ[R] (G' × f.levels →₀ R),
      H ∘ₗ lowerLevel R G f.levels = lowerLevel R G' f.levels ∘ₗ H ∧
        levelMap F f.levels - levelMap F' f.levels =
          levelDifferential b f.levels ∘ₗ H + H ∘ₗ levelDifferential a f.levels := by
  obtain ⟨h, hf, he⟩ := h
  exact ⟨levelMap h f.levels, hf.levelMap_lowerLevel, hF'.levelMap_homotopy hf ha hb he⟩

/-- **Homotopic coefficients** take a cycle to homologous cycles. -/
theorem sub_mem_range (h : AreHomotopicCoefficients f a b F F') (hF' : HasFlavour f F')
    (ha : HasFlavour f a) (hb : HasFlavour f b) {v : G × f.levels →₀ R}
    (hv : levelDifferential a f.levels v = 0) :
    levelMap F f.levels v - levelMap F' f.levels v ∈
      LinearMap.range (levelDifferential b f.levels) := by
  obtain ⟨H, -, hH⟩ := h.exists_sub_eq hF' ha hb
  refine ⟨H v, ?_⟩
  rw [← LinearMap.sub_apply, hH, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hv, map_zero, add_zero]

end AreHomotopicCoefficients

/-- **One homotopy for each bound on the multiplicities** is enough, over a finite ring and, for a
flavour with negative levels, if the multiplicities of these homotopies have a common bound. -/
theorem areHomotopicCoefficients_of_truncated [Finite R] [Finite G] [Finite G'] (B : ℤ)
    (hh : ∀ N : ℕ, ∃ h : G → G' → ℤ → R, (∀ x y n, n < 0 → h x y n = 0) ∧
      ((-1 : ℤ) ∈ f.levels → ∀ x y n, B < n → h x y n = 0) ∧ ∀ x y, ∀ n ≤ (N : ℤ),
        F x y n + F' x y n + convolve a h x y n + convolve h b x y n = 0) :
    AreHomotopicCoefficients f a b F F' := by
  choose h hneg hB heq using hh
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hlim : ∀ x y n, ∃ r, ∀ᶠ N in U, h N x y n = r := fun x y n => by
    obtain ⟨r, hr⟩ := Ultrafilter.eq_pure_of_finite (U.map fun N => h N x y n)
    exact ⟨r, show {r} ∈ U.map fun N => h N x y n by rw [hr]; exact rfl⟩
  choose H hH using hlim
  have hzero : ∀ {x y n}, (∀ N, h N x y n = 0) → H x y n = 0 := fun {x y n} h0 => by
    obtain ⟨N, hN⟩ := (hH x y n).exists
    rw [← hN, h0]
  refine ⟨H, ⟨fun x y n hn => hzero fun N => hneg N x y n hn, fun hm x y =>
    (finite_Icc 0 B).subset fun n hn => ?_⟩, fun x y n => ?_⟩
  · by_contra hno
    rw [mem_Icc, not_and_or, not_le, not_le] at hno
    exact hn (hzero fun N => hno.elim (hneg N x y n) (hB N hm x y n))
  · have hge : ∀ᶠ N : ℕ in U, n ≤ (N : ℤ) := Filter.Eventually.filter_mono
      (Ultrafilter.of_le atTop) ((eventually_ge_atTop n.toNat).mono fun N hN => by omega)
    have hall : ∀ᶠ N : ℕ in U, ∀ x y, ∀ k ∈ Finset.Icc 0 n, h N x y k = H x y k :=
      eventually_all.2 fun x => eventually_all.2 fun y =>
        (Finset.Icc 0 n).eventually_all.2 fun k _ => hH x y k
    obtain ⟨N, hN, he⟩ := (hge.and hall).exists
    rw [← heq N x y n hN]
    refine congrArg₂ (· + ·) (congrArg _ (finsum_congr fun p => Finset.sum_congr rfl fun k hk =>
      congrArg _ (he p y _ ?_).symm)) (finsum_congr fun p => Finset.sum_congr rfl fun k hk =>
        congrArg (· * _) (he x p k hk).symm)
    rw [Finset.mem_Icc] at hk ⊢
    omega

/-- A homotopy of all generators gives one between parts that the differentials respect. -/
theorem areHomotopicCoefficients_restrict {S : Set G} {S' : Set G'} {h : G → G' → ℤ → R}
    (hS : RespectsBlock a S S) (hS' : RespectsBlock b S' S')
    (hh : HasFlavour f (restrictCoeff h S S')) (heq : ∀ x ∈ S, ∀ y ∈ S', ∀ n,
      F x y n + F' x y n + convolve a h x y n + convolve h b x y n = 0) :
    AreHomotopicCoefficients f (restrictCoeff a S S) (restrictCoeff b S' S')
      (restrictCoeff F S S') (restrictCoeff F' S S') := by
  refine ⟨_, hh, fun x y n => ?_⟩
  rw [← heq x x.2 y y.2 n]
  refine congrArg₂ (· + ·) (congrArg _ ?_) ?_
  · exact congrFun₃ (FlavourLevels.convolve_restrictCoeff (S'' := S') hS h) x y n
  · exact (convolve_subtype (G := S') (a := fun (x : S) v => h x.1 v)
      (b := fun v (y : S') => b v y.1) x y
      (fun v hv => Or.inr fun k => hS'.eq_zero_of_notMem k hv y.2) n).symm

end Flavour

section Corner

/-- Only the coefficients at the generators of a chain matter for its image. -/
theorem levelMap_congr {R : Type*} [CommRing R] {G G' : Type*} {L : Set ℤ} {c c' : G → G' → ℤ → R}
    {v : G × L →₀ R} (h : ∀ p ∈ v.support, c p.1 = c' p.1) : levelMap c L v = levelMap c' L v := by
  simp only [levelMap, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun p hp => by rw [h p hp]

variable {R : Type*} [CommRing R] {A B V : Type*} [Finite A] [Finite B] [Finite V]
  {c h : A → B → V → ℤ → R} {dA : A → A → ℤ → R} {dB : B → B → ℤ → R} {dV : V → V → ℤ → R}
  (hh : ∀ x q v n, n < 0 → h x q v n = 0) (hA : ∀ x x' n, n < 0 → dA x x' n = 0)
  (hB : ∀ q q' n, n < 0 → dB q q' n = 0) (hV : ∀ v v' n, n < 0 → dV v v' n = 0)
  (θ : B × ↥(Iic (0 : ℤ)) →₀ R) {x : A} {v : V}

include hh hA hB hV

/-- **A homotopy with three corners against a cycle in the middle one.** -/
theorem cornerSum_homotopy
    (hθ : ∀ q' (l : ℤ), l ≤ 0 → θ.sum (fun q r => r * dB q.1 q' ((q.2 : ℤ) - l)) = 0) {N : ℤ}
    (heq : ∀ q ∈ θ.support, ∀ n ≤ N, convolve dA (fun x' v => h x' q.1 v) x v n +
      convolve dB (fun q' v => h x q' v) q.1 v n + convolve (fun x v' => h x q.1 v') dV x v n +
        c x q.1 v n = 0) {n : ℤ} (hn : n ≤ N) :
    cornerSum c θ x v n + convolve dA (cornerSum h θ) x v n +
      convolve (cornerSum h θ) dV x v n = 0 := by
  rw [convolve_cornerSum_right hA hh, convolve_cornerSum_left hh hV]
  refine ((add_zero _).symm.trans
    (congrArg (_ + ·) (sum_corner_eq_zero (c := h) θ hB hθ x v n).symm)).trans ?_
  simp only [cornerSum, ← Finsupp.sum_add, ← mul_add]
  refine Finset.sum_eq_zero fun q hq => mul_eq_zero_of_right _ ?_
  have hq' : (q.2 : ℤ) ≤ 0 := q.2.2
  rw [← heq q hq (n + (q.2 : ℤ)) (by omega)]
  ring

/-- **A boundary in the corner gives a null homotopic map.** -/
theorem cornerSum_boundary (hs : ∀ q ∈ θ.support, ∀ q', {n | dB q.1 q' n ≠ 0}.Finite)
    (heq : ∀ q ∈ θ.support, ∀ n, convolve dA (fun x' v => h x' q.1 v) x v n +
      convolve dB (fun q' v => h x q' v) q.1 v n + convolve (fun x v' => h x q.1 v') dV x v n = 0)
    (n : ℤ) :
    cornerSum h (levelDifferential dB (Iic 0) θ) x v n + convolve dA (cornerSum h θ) x v n +
      convolve (cornerSum h θ) dV x v n = 0 := by
  classical
  let d : B → B → ℤ → R := fun q => if ∃ k, (q, k) ∈ θ.support then dB q else 0
  have hd : ∀ q ∈ θ.support, dB q.1 = d q.1 := fun q hq => (if_pos ⟨q.2, hq⟩).symm
  have e : cornerSum h (levelMap d (Iic 0) θ) x v n = _ := cornerSum_levelMap (T := d) θ
    (fun q q' n hn => by
      simp only [d]
      split_ifs
      exacts [hB q q' n hn, rfl])
    (FlavourLevels.isSummable_of_finite (fun q q' => by
      by_cases hq : ∃ k, (q, k) ∈ θ.support
      · obtain ⟨k, hk⟩ := hq
        exact hd (q, k) hk ▸ hs (q, k) hk q'
      · have h0 : d q = 0 := if_neg hq
        simp [h0]) _) hh x v n
  rw [show levelDifferential dB (Iic 0) θ = levelMap d (Iic 0) θ from levelMap_congr hd, e,
    convolve_cornerSum_right hA hh, convolve_cornerSum_left hh hV]
  simp only [← Finsupp.sum_add, ← mul_add]
  refine Finset.sum_eq_zero fun q hq => mul_eq_zero_of_right _ ?_
  rw [← heq q hq (n + (q.2 : ℤ))]
  simp only [convolve, hd q hq]
  ring

/-- **Homologous cycles in the corner** give homotopic maps. -/
theorem areHomotopicCoefficients_of_homologous [CharP R 2] {f : Flavour} {S : Set A} {S' : Set V}
    (hS : RespectsBlock dA S S) (hS' : RespectsBlock dV S' S') {θ₀ θ₁ : B × ↥(Iic (0 : ℤ)) →₀ R}
    (hθ : levelDifferential dB (Iic 0) θ = θ₀ - θ₁)
    (hs : ∀ q ∈ θ.support, ∀ q', {n | dB q.1 q' n ≠ 0}.Finite)
    (heq : ∀ x ∈ S, ∀ q ∈ θ.support, ∀ v ∈ S', ∀ n, convolve dA (fun x' v => h x' q.1 v) x v n +
      convolve dB (fun q' v => h x q' v) q.1 v n + convolve (fun x v' => h x q.1 v') dV x v n = 0)
    (hfin : (-1 : ℤ) ∈ f.levels → ∀ x ∈ S, ∀ q ∈ θ.support, ∀ v ∈ S',
      {n | h x q.1 v n ≠ 0}.Finite) :
    AreHomotopicCoefficients f (restrictCoeff dA S S) (restrictCoeff dV S' S')
      (restrictCoeff (cornerSum h θ₀) S S') (restrictCoeff (cornerSum h θ₁) S S') := by
  refine areHomotopicCoefficients_restrict (h := cornerSum h θ) hS hS' ?_ fun x hx v hv n => ?_
  · exact HasFlavour.cornerSum (t := fun (x : S) q (v : S') => h x q v) θ
      (fun x q v n hn => hh x q v n hn) fun hm x v q hq => hfin hm x x.2 q hq v v.2
  · have e := cornerSum_boundary hh hA hB hV θ hs (fun q hq => heq x hx q hq v hv) n
    have hsub : cornerSum h (θ₀ - θ₁) x v n = cornerSum h θ₀ x v n - cornerSum h θ₁ x v n :=
      Finsupp.sum_sub_index fun q r r' => sub_mul r r' _
    rw [hθ, hsub] at e
    linear_combination e + cornerSum h θ₁ x v n * (CharTwo.two_eq_zero (R := R))

end Corner

end FurtherProofs.FloerNaturality
