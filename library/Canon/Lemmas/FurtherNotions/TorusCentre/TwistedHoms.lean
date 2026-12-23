/-
Homomorphisms between two vector bundles on a projective scheme with values in a high twist.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartHoms
import Canon.Lemmas.StatementNotions.GenusOne.ChartRegular
import Canon.Lemmas.StatementNotions.GenusOne.ChartSpan

/-!
# Homomorphisms into a high twist

Two vector bundles on a projective scheme with the homogeneous coordinates `x i` are given by their
sections on the charts `x i ≠ 0`.  The homomorphisms from the first one to a high twist of the
second one generate the homomorphisms on all charts, and their depth is the one of the charts.

## Main definitions

* `FurtherNotions.TorusCentre.IsVectorBundle`: the sections of a vector bundle on the charts.
* `FurtherNotions.TorusCentre.IsTwistedHom`: the homomorphisms into the twists.

## Main results

* `FurtherNotions.TorusCentre.exists_twistedHoms`
-/

universe u

open RingTheory.Sequence StatementNotions.GenusOne

namespace FurtherNotions.TorusCentre

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {ι : Type} {x : ι → K}
  {V W : Type u} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

/-- The submodules `C i` are the sections on the charts `x i ≠ 0` of a vector bundle with the
generic fibre `V`. -/
structure IsVectorBundle (x : ι → K) (C : ∀ i, Submodule (chartRing R x i) V) : Prop where
  isChartFamily : IsChartFamily x fun i => (C i).restrictScalars R
  fg : ∀ i, (C i).FG
  projective : ∀ i, Module.Projective (chartRing R x i) (C i)
  span_eq_top : ∀ i, Submodule.span K (C i : Set V) = ⊤

/-- The linear map `f` is a homomorphism from the bundle `C` to the `n`-th twist of `C'`. -/
def IsTwistedHom (x : ι → K) (C : ∀ i, Submodule (chartRing R x i) V)
    (C' : ∀ i, Submodule (chartRing R x i) W) (n : ℕ) (f : V →ₗ[K] W) : Prop :=
  ∀ i, ∀ v ∈ C i, (x i ^ n)⁻¹ • f v ∈ C' i

variable {C : ∀ i, Submodule (chartRing R x i) V}

/-- The global sections of a high twist of a bundle generate it on all charts. -/
theorem exists_forall_eq_span [Fintype ι] (hC : IsChartFamily x fun i => (C i).restrictScalars R)
    (hfg : ∀ i, (C i).FG) : ∃ (k : ℕ) (T : Finset V), ∀ i,
      C i = Submodule.span (chartRing R x i) ((fun v => (x i ^ k)⁻¹ • v) '' (T : Set V)) := by
  classical
  have hx := hC.ne_zero
  choose s hs using hfg
  have h1 (i j : ι) (v : V) (hv : v ∈ s i) : ∃ k : ℕ, (x i / x j) ^ k • v ∈ C j :=
    hC.exists_smul_mem i j v (hs i ▸ Submodule.subset_span hv)
  choose! k hk using h1
  let n := Finset.univ.sup fun i => Finset.univ.sup fun j => (s i).sup (k i j)
  have hn (i j : ι) (v : V) (hv : v ∈ s i) : (x i / x j) ^ n • v ∈ C j := by
    have h2 : k i j v ≤ n := (Finset.le_sup (f := k i j) hv).trans <|
      (Finset.le_sup (f := fun j => (s i).sup (k i j)) (Finset.mem_univ j)).trans <|
        Finset.le_sup (f := fun i => Finset.univ.sup fun j => (s i).sup (k i j)) (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel h2, pow_add, mul_smul]
    exact hC.pow_div_smul_mem (Submodule.subset_span ⟨i, rfl⟩) j _ (hk i j v hv)
  refine ⟨n, Finset.univ.biUnion fun i => (s i).image (x i ^ n • ·), fun i => le_antisymm ?_ ?_⟩
  · rw [← hs i, Submodule.span_le]
    intro v hv
    refine Submodule.subset_span ⟨x i ^ n • v, ?_, inv_smul_smul₀ (pow_ne_zero n (hx i)) v⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hv⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, -, hw⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hw)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have h2 := hn j i v hv
    rwa [div_pow, div_eq_inv_mul, mul_smul] at h2

variable {B : Type u} [Ring B] [Algebra R B] [Module B W] [SMulCommClass K B W]
  [IsScalarTower R B W]

/-- A finite set generates a graded module over `B`, and its lattices on the charts, if these are
stable under `B`. -/
theorem exists_graded [Fintype ι] [Module.Finite R B] (hx : ∀ i, x i ≠ 0)
    {P : ∀ i, Submodule (chartRing R x i) W} (hPB : ∀ i (b : B), ∀ w ∈ P i, b • w ∈ P i)
    (T : Finset W) (hT : ∀ i, P i = Submodule.span (chartRing R x i) (T : Set W)) :
    ∃ Z : ℕ → Submodule B W, (∀ i n, ∀ w ∈ Z n, x i • w ∈ Z (n + 1)) ∧
      ((Z 0).restrictScalars R).FG ∧
      (∀ n, ∀ w ∈ Z (n + 1), ∃ v : ι → W, (∀ i, v i ∈ Z n) ∧ w = ∑ i, x i • v i) ∧
      ∀ i w, w ∈ P i ↔ ∃ l, x i ^ l • w ∈ Z l := by
  have : SMulCommClass B K W := .symm _ _ _
  let s : (ι → W) →ₗ[B] W := ∑ i, x i • LinearMap.proj i
  have hs (v : ι → W) : s v = ∑ i, x i • v i := by simp [s]
  let Z (n : ℕ) : Submodule B W :=
    Nat.rec (Submodule.span B T) (fun _ N => (Submodule.pi Set.univ fun _ => N).map s) n
  have hZ (n : ℕ) (w : W) :
      w ∈ Z (n + 1) ↔ ∃ v : ι → W, (∀ i, v i ∈ Z n) ∧ w = ∑ i, x i • v i := by
    change w ∈ (Submodule.pi Set.univ fun _ => Z n).map s ↔ _
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, true_imp_iff, hs, eq_comm]
  have hup (i : ι) (n : ℕ) (w : W) (hw : w ∈ Z n) : x i • w ∈ Z (n + 1) := by
    classical
    refine (hZ n _).2 ⟨Pi.single i w, fun j => ?_, ?_⟩
    · obtain rfl | hj := eq_or_ne j i
      · simpa using hw
      · simp [hj]
    · simp [Pi.single_apply]
  refine ⟨Z, hup, ?_, fun n w => (hZ n w).1, fun i w => ⟨fun hw => ?_, ?_⟩⟩
  · let N := Submodule.span B (T : Set W)
    have : Module.Finite B N := .span_finset B T
    have : Module.Finite R N := .trans B N
    have h : Module.Finite R (N.restrictScalars R) :=
      .equiv ((Submodule.restrictScalarsEquiv R B W N).symm.restrictScalars R)
    exact Module.Finite.iff_fg.1 h
  · have hup' {l : ℕ} {w : W} (hw : x i ^ l • w ∈ Z l) (m : ℕ) (hm : l ≤ m) :
        x i ^ m • w ∈ Z m := by
      induction m, hm using Nat.le_induction with
      | base => exact hw
      | succ m _ ih =>
        rw [pow_succ', mul_smul]
        exact hup i m _ ih
    have hadd {v w : W} (hv : ∃ l, x i ^ l • v ∈ Z l) (hw : ∃ l, x i ^ l • w ∈ Z l) :
        ∃ l, x i ^ l • (v + w) ∈ Z l := by
      obtain ⟨l, hl⟩ := hv
      obtain ⟨m, hm⟩ := hw
      exact ⟨max l m, smul_add (x i ^ max l m) v w ▸
        add_mem (hup' hl _ (le_max_left _ _)) (hup' hm _ (le_max_right _ _))⟩
    rw [hT] at hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact ⟨0, by rw [pow_zero, one_smul]; exact Submodule.subset_span hw⟩
    | zero => exact ⟨0, by rw [smul_zero]; exact zero_mem _⟩
    | add v w _ _ hv hw => exact hadd hv hw
    | smul a w hw' hw =>
      obtain ⟨a, ha⟩ := a
      clear hw'
      change ∃ l, x i ^ l • a • w ∈ Z l
      induction ha using Algebra.adjoin_induction generalizing w with
      | mem a ha =>
        obtain ⟨j, rfl⟩ := ha
        obtain ⟨l, hl⟩ := hw
        refine ⟨l + 1, ?_⟩
        rw [smul_smul, pow_succ, mul_assoc, mul_div_cancel₀ _ (hx i), mul_comm, mul_smul]
        exact hup j l _ hl
      | algebraMap r =>
        obtain ⟨l, hl⟩ := hw
        refine ⟨l, ?_⟩
        rw [algebraMap_smul, smul_comm]
        exact Submodule.smul_of_tower_mem _ r hl
      | add a b _ _ ha hb =>
        rw [add_smul]
        exact hadd (ha w hw) (hb w hw)
      | mul a b _ _ ha hb =>
        rw [mul_smul]
        exact ha _ (hb w hw)
  · have h (l : ℕ) : ∀ w ∈ Z l, (x i ^ l)⁻¹ • w ∈ P i := by
      induction l with
      | zero =>
        intro w hw
        rw [pow_zero, inv_one, one_smul]
        induction hw using Submodule.span_induction with
        | mem w hw => exact hT i ▸ Submodule.subset_span hw
        | zero => exact zero_mem _
        | add v w _ _ hv hw => exact add_mem hv hw
        | smul b w _ hw => exact hPB i b w hw
      | succ l ih =>
        intro w hw
        obtain ⟨v, hv, rfl⟩ := (hZ l w).1 hw
        rw [Finset.smul_sum]
        refine sum_mem fun j _ => ?_
        have h1 : (x i ^ (l + 1))⁻¹ • x j • v j = (x j / x i) • (x i ^ l)⁻¹ • v j := by
          rw [smul_smul, smul_smul, pow_succ, mul_inv, div_eq_mul_inv]
          ring_nf
        rw [h1]
        exact (P i).smul_mem ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ (ih _ (hv j))
    rintro ⟨l, hl⟩
    have h1 := h l _ hl
    rwa [inv_smul_smul₀ (pow_ne_zero l (hx i))] at h1

/-- **Homomorphisms into a high twist** are a finite module that generates the homomorphisms on the
charts, and sequences that are regular on the charts are regular on it. -/
theorem exists_twistedHoms [IsDomain R] [IsNoetherianRing R] [FaithfulSMul R K]
    [Algebra.IsAlgebraic R K] [Fintype ι] [Nonempty ι] [Module.Finite R B]
    (hO : ∀ i, integralClosure R K ≤ chartRing R x i)
    {C' : ∀ i, Submodule (chartRing R x i) W} (hC : IsVectorBundle x C) (hC' : IsVectorBundle x C')
    (hB : ∀ i (b : B), ∀ w ∈ C' i, b • w ∈ C' i) (d : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∃ Y : Submodule B (V →ₗ[K] W), (∀ f, f ∈ Y ↔ IsTwistedHom x C C' n f) ∧
      Module.Finite R Y ∧
      (∀ i (f : V →ₗ[K] W), (∀ v ∈ C i, f v ∈ C' i) ↔ f ∈ Submodule.span (chartRing R x i)
        ((fun g => (x i ^ n)⁻¹ • g) '' (Y : Set (V →ₗ[K] W)))) ∧
      ∀ (ξ : Ideal R) [ξ.IsPrime] (rs : List R), rs.length ≤ d →
        (∀ i, IsWeaklyRegular (LocalizedModule ξ.primeCompl (chartRing R x i)) rs) →
          IsWeaklyRegular (LocalizedModule ξ.primeCompl Y) rs := by
  have hx := hC.isChartFamily.ne_zero
  have hx' (i : ι) (n : ℕ) : x i ^ n ≠ 0 := pow_ne_zero n (hx i)
  have : SMulCommClass B K W := .symm _ _ _
  obtain ⟨k, T, hT⟩ := exists_forall_eq_span hC.isChartFamily hC.fg
  obtain ⟨k', T', hT'⟩ := exists_forall_eq_span hC'.isChartFamily hC'.fg
  -- the twist of the second bundle that `T'` generates
  let P (i : ι) : Submodule (chartRing R x i) W := Submodule.span (chartRing R x i) T'
  have hP (i : ι) (w : W) : w ∈ P i ↔ (x i ^ k')⁻¹ • w ∈ C' i := by
    let c : W →ₗ[chartRing R x i] W := (x i ^ k')⁻¹ • LinearMap.id
    have h : C' i = (P i).map c := by rw [hT', Submodule.map_span]; rfl
    rw [h]
    exact (Function.Injective.mem_set_image (f := c)
      (smul_right_injective W (inv_ne_zero (hx' i k')))).symm
  obtain ⟨Z, hZ, hZfg, hZgen, hZP⟩ := exists_graded (B := B) hx (P := P) (fun i b w hw => by
    rw [hP] at hw ⊢
    rw [smul_comm]
    exact hB i b _ hw) T' fun i => rfl
  -- the homomorphisms with values in the graded module
  let Q := Submodule.span R (T : Set V)
  let N (m : ℕ) : Submodule B (V →ₗ[K] W) := homLattice K Q (Z m)
  have hN (m : ℕ) (f : V →ₗ[K] W) : f ∈ N m ↔ ∀ v ∈ T, f v ∈ Z m :=
    Submodule.span_le (p := ((Z m).restrictScalars R).comap (f.restrictScalars R))
  have hNx (i : ι) (m : ℕ) (f : V →ₗ[K] W) (hf : f ∈ N m) : x i • f ∈ N (m + 1) :=
    (hN _ _).2 fun v hv => hZ i m _ ((hN m f).1 hf v hv)
  -- it is finitely generated
  let e : (V →ₗ[K] W) →ₗ[K] T → W := LinearMap.pi fun v => LinearMap.applyₗ (v : V)
  have he : Function.Injective e := fun f g h => by
    let i := Classical.arbitrary ι
    have h1 : Submodule.span K (T : Set V) = ⊤ := by
      rw [eq_top_iff, ← hC.span_eq_top i, Submodule.span_le, hT i]
      refine (Submodule.span_le (p := (Submodule.span K (T : Set V)).restrictScalars
        (chartRing R x i))).2 ?_
      rintro _ ⟨v, hv, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
    exact LinearMap.ext_on h1 fun v hv => congrFun h ⟨v, hv⟩
  obtain ⟨m₀, hfg, hgen⟩ : ∃ m₀, ((N m₀).restrictScalars R).FG ∧ ∀ m ≥ m₀, ∀ f ∈ N (m + 1),
      ∃ g : ι → V →ₗ[K] W, (∀ i, g i ∈ N m) ∧ f = ∑ i, x i • g i := by
    let A (m : ℕ) : Submodule R (T → W) := Submodule.pi Set.univ fun _ => (Z m).restrictScalars R
    let A' (m : ℕ) : Submodule R (T → W) := ((N m).restrictScalars R).map (e.restrictScalars R)
    have hle (m : ℕ) : A' m ≤ A m := by
      rintro _ ⟨f, hf, rfl⟩ v -
      exact (hN m f).1 hf v v.2
    have hA' (i : ι) (m : ℕ) (u : T → W) (hu : u ∈ A' m) : x i • u ∈ A' (m + 1) := by
      obtain ⟨f, hf, rfl⟩ := hu
      exact ⟨x i • f, hNx i m f hf, map_smul e _ _⟩
    have hA (m : ℕ) (u : T → W) (hu : u ∈ A (m + 1)) :
        ∃ v : ι → T → W, (∀ i, v i ∈ A m) ∧ u = ∑ i, x i • v i := by
      choose v hv h using fun t => hZgen m (u t) (hu t trivial)
      exact ⟨fun i t => v t i, fun i t _ => hv t i, funext fun t => by simpa using h t⟩
    obtain ⟨m₀, hfg, hgen⟩ := exists_fg_of_le x hle hA' (m := 0) (Submodule.fg_pi fun _ => hZfg)
      fun m _ => hA m
    refine ⟨m₀, Submodule.fg_of_fg_map_injective (e.restrictScalars R) he hfg, fun m hm f hf => ?_⟩
    obtain ⟨v, hv, h⟩ := hgen m hm (e f) ⟨f, hf, rfl⟩
    choose g hg hgv using hv
    refine ⟨g, hg, he (h.trans ?_)⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← hgv]; rfl
  -- its members are tested on the charts
  have hZup (i : ι) {m l : ℕ} {w : W} (hw : x i ^ l • w ∈ Z (m + l)) (l' : ℕ) (hl : l ≤ l') :
      x i ^ l' • w ∈ Z (m + l') := by
    induction l', hl using Nat.le_induction with
    | base => exact hw
    | succ l' _ ih =>
      rw [pow_succ', mul_smul]
      exact hZ i _ _ ih
  have hZ' (i : ι) (m : ℕ) (w : W) : (x i ^ m)⁻¹ • w ∈ P i ↔ ∃ l, x i ^ l • w ∈ Z (m + l) := by
    have h (l : ℕ) : x i ^ (m + l) • (x i ^ m)⁻¹ • w = x i ^ l • w := by
      rw [add_comm, pow_add, mul_smul, smul_inv_smul₀ (hx' i m)]
    refine (hZP i _).trans ⟨fun ⟨l, hl⟩ => ⟨l, ?_⟩, fun ⟨l, hl⟩ => ⟨m + l, h l ▸ hl⟩⟩
    have h1 := hZup i (m := 0) (by rwa [zero_add]) (m + l) (Nat.le_add_left l m)
    rwa [zero_add, h] at h1
  have hchart (i : ι) {n m : ℕ} (h : m + k' = n + k) (f : V →ₗ[K] W) :
      (∃ l, x i ^ l • f ∈ N (m + l)) ↔ ∀ v ∈ C i, (x i ^ n)⁻¹ • f v ∈ C' i := by
    have h1 (v : V) : (x i ^ n)⁻¹ • f ((x i ^ k)⁻¹ • v) ∈ C' i ↔
        ∃ l, x i ^ l • f v ∈ Z (m + l) := by
      rw [← hZ', hP, map_smul, smul_smul, smul_smul, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add,
        ← h, add_comm m]
    constructor
    · rintro ⟨l, hl⟩ v hv
      rw [hT] at hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨v, hv, rfl⟩ := hv
        exact (h1 v).2 ⟨l, (hN _ _).1 hl v hv⟩
      | zero => simp
      | add v w _ _ hv hw =>
        rw [map_add, smul_add]
        exact add_mem hv hw
      | smul a v _ hv =>
        have h2 : f (a • v) = a • f v := f.map_smul (a : K) v
        rw [h2, smul_comm]
        exact (C' i).smul_mem a hv
    · intro hf
      have h2 (v : V) (hv : v ∈ T) : ∃ l, x i ^ l • f v ∈ Z (m + l) :=
        (h1 v).1 (hf _ (hT i ▸ Submodule.subset_span ⟨v, hv, rfl⟩))
      choose! l hl using h2
      exact ⟨T.sup l, (hN _ _).2 fun v hv => hZup i (hl v hv) _ (Finset.le_sup hv)⟩
  have hfg' (m : ℕ) (hm : m₀ ≤ m) : ((N m).restrictScalars R).FG := by
    induction m, hm using Nat.le_induction with
    | base => exact hfg
    | succ m hm ih => exact fg_of_eq_sum_smul ih (fun i f hf => hNx i m f hf) (hgen m hm)
  obtain ⟨n₁, h₁⟩ := exists_forall_mem_of_pow_smul_mem hx
    (N := fun m => (N m).restrictScalars R) hNx hfg hgen
  obtain ⟨n₂, h₂⟩ := exists_forall_isWeaklyRegular hx (fun m => (N m).restrictScalars R) hNx hfg
    hgen d
  refine ⟨n₁ + n₂ + m₀ + k', fun n hn => ?_⟩
  obtain ⟨m, h, hm₀, hm₁, hm₂⟩ : ∃ m, m + k' = n + k ∧ m₀ ≤ m ∧ n₁ ≤ m ∧ n₂ ≤ m :=
    ⟨n + k - k', by omega, by omega, by omega, by omega⟩
  refine ⟨N m, fun f => ⟨fun hf i => (hchart i h f).1 ⟨0, by simpa using hf⟩,
    fun hf => h₁ m hm₁ f fun i => (hchart i h f).2 (hf i)⟩, ?_, fun i f => ?_,
    fun ξ _ rs hrs hr => ?_⟩
  · have := Module.Finite.iff_fg.2 (hfg' m hm₀)
    exact .equiv ((Submodule.restrictScalarsEquiv R B _ (N m)).restrictScalars R)
  · have h3 : C i =
        Submodule.span (chartRing R x i) ((fun v => (x i ^ k)⁻¹ • v) '' (Q : Set V)) := by
      refine le_antisymm ((hT i).trans_le
        (Submodule.span_mono (Set.image_mono Submodule.subset_span))) (Submodule.span_le.2 ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact (Submodule.span_le (p := ((C i).restrictScalars R).comap
        ((x i ^ k)⁻¹ • LinearMap.id : V →ₗ[R] V))).2
        (fun v hv => hT i ▸ Submodule.subset_span ⟨v, hv, rfl⟩) hv
    have h4 := forall_mem_iff_mem_span_homLattice hx (Submodule.fg_span T.finite_toSet) hZ
      (fun l hl => hgen l (hm₀.trans hl)) h3 (hZP i) (x i ^ k' • f)
    simp only [hP, LinearMap.smul_apply, inv_smul_smul₀ (hx' i k')] at h4
    rw [h4]
    let c : (V →ₗ[K] W) →ₗ[chartRing R x i] V →ₗ[K] W := x i ^ k' • LinearMap.id
    have h5 : (fun g : V →ₗ[K] W => (x i ^ k / x i ^ m) • g) =
        c ∘ fun g : V →ₗ[K] W => (x i ^ n)⁻¹ • g := funext fun g => by
      have h6 : x i ^ k / x i ^ m = x i ^ k' * (x i ^ n)⁻¹ := by
        rw [div_eq_iff (hx' i m), mul_assoc, inv_mul_eq_div, mul_div_assoc', ← pow_add, add_comm k',
          h, pow_add, mul_div_cancel_left₀ _ (hx' i n)]
      exact (congrArg (· • g) h6).trans (mul_smul _ _ g)
    rw [h5, Set.image_comp, ← Submodule.map_span]
    exact (Function.Injective.mem_set_image (f := c) (smul_right_injective _ (hx' i k')))
  · have h3 := h₂ m hm₂ ξ rs hrs fun i D hD => by
      have := hC.projective i
      have := hC'.projective i
      exact isWeaklyRegular_atPrime_hom (hO i) (hC.fg i) (hC.span_eq_top i) (hC'.fg i)
        (hC'.span_eq_top i) (hr i) (inv_ne_zero (hx' i n)) fun f => (hD f).trans (hchart i h f)
    have := isLocalizedModule_atPrime (K := K) ξ ((N m).restrictScalars R)
    exact ((IsLocalizedModule.iso ξ.primeCompl (Submodule.inclusion
      (le_atPrime ξ ((N m).restrictScalars R)))).isWeaklyRegular_congr rs).2 h3

end FurtherNotions.TorusCentre
