/-
The truncations of the completed Čech complex of series.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.Cech
import Canon.Lemmas.FurtherNotions.CompletedDescent.FilteredMap

/-!
# Truncations of the completed Čech complex

For an algebra of formal series that is complete for the filtration by degree, the quotients of the
completed Čech complex of a cover by the steps of the filtration are the Čech complexes, with plain
direct sums, of the truncated series.

* `FurtherNotions.PrefactorizationAlgebra.isCompleteTower_cech`, `isCompleteTower_open`: the truncations
  of the complexes of a cover and of an open.
* `FurtherNotions.PrefactorizationAlgebra.truncate_cechAugmentation`: the map between them.
-/

open TopologicalSpace WeissDescent

universe u v v' w

namespace FurtherNotions.PrefactorizationAlgebra

section Truncate

variable {P : ℕ → Type v'} [∀ j, AddCommGroup (P j)]

/-- The truncation, as a homomorphism. -/
def truncateHom (k : ℕ) : (∀ j, P j) →+ ∀ j, P j where
  toFun := truncate k
  map_zero' := funext fun j => by simp [truncate]
  map_add' x y := funext fun j => by
    by_cases hj : j < k <;> simp [truncate, hj]

theorem truncateHom_apply (k : ℕ) (x : ∀ j, P j) : truncateHom k x = truncate k x := rfl

theorem truncate_eq_iff {k : ℕ} {x y : ∀ j, P j} :
    truncate k x = truncate k y ↔ ∀ j < k, x j = y j := by
  refine ⟨fun h j hj => by simpa [truncate, hj] using congrFun h j, fun h => funext fun j => ?_⟩
  by_cases hj : j < k <;> simp [truncate, hj, h j]

theorem truncate_eq_zero_iff {k : ℕ} {x : ∀ j, P j} : truncate k x = 0 ↔ ∀ j < k, x j = 0 := by
  rw [← (truncateHom k).map_zero, truncateHom_apply, truncate_eq_iff]
  rfl

theorem truncate_truncate (k : ℕ) (x : ∀ j, P j) : truncate k (truncate k x) = truncate k x :=
  truncate_eq_iff.2 fun j hj => by simp [truncate, hj]

end Truncate

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X]
  {P : ℕ → Type v'} [∀ j, AddCommGroup (P j)] [Module R (∀ j, P j)]
  {F : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] ∀ j, P j}
  {S : Opens X → ℤ → Set (∀ j, P j)} {one : ∀ j, P j}
  {mul : (∀ j, P j) → (∀ j, P j) → ∀ j, P j} {d : (∀ j, P j) → ∀ j, P j}

/-- Truncated series add up as plain sums. -/
theorem truncate_filteredSum (hS : IsCompleteFiltration F fun k U p => {x | ∀ j < k, e U p x j = 0})
    {U : Opens X} {p : ℤ} {ι : Type*} {f : ι → (F.obj U).X p}
    (hf : ∀ k, {i | ¬ ∀ j < k, e U p (f i) j = 0}.Finite) (k : ℕ) :
    truncate k (e U p (filteredSum (fun k => {x | ∀ j < k, e U p x j = 0}) f)) =
      ∑ᶠ i, truncate k (e U p (f i)) := by
  have hk : (Function.support fun i => truncate k (e U p (f i))).Finite :=
    (hf k).subset fun i hi h => hi (truncate_eq_zero_iff.2 h)
  funext j
  rw [show (∑ᶠ i, truncate k (e U p (f i))) j = ∑ᶠ i, truncate k (e U p (f i)) j from
    (Pi.evalAddMonoidHom P j).map_finsum hk]
  by_cases hj : j < k
  · simp only [truncate, hj, if_true]
    exact filteredSum_apply (wt := fun j => j) hS hf j
  · simp [truncate, hj]

section Open

variable (hS : IsCompleteFiltration F fun k U p => {x | ∀ j < k, e U p x j = 0})
  (hF : F.IsAlgebraOfElements e S one mul d)
  (htr : ∀ U q, ∀ x ∈ S U q, ∀ k, truncate k x ∈ S U q)
include hS hF htr

/-- Terms of low degree of a differential depend only on terms of low degree. -/
theorem truncate_differential {U : Opens X} {q : ℤ} {x : ∀ j, P j} (hx : x ∈ S U q) (k : ℕ) :
    truncate k (d x) = truncate k (d (truncate k x)) := by
  have hx' := htr U q x hx k
  rw [← hF.range_eq] at hx hx'
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, hb⟩ := hx'
  rw [← hb, ← hF.map_d, ← hF.map_d, truncate_eq_iff]
  intro j hj
  have := hS.d_mem k U q (a - b) (fun j hj => by simp [hb, truncate, hj]) j hj
  rwa [map_sub, map_sub, Pi.sub_apply, sub_eq_zero] at this

/-- The complex of an open, with its truncations. -/
theorem isCompleteTower_open (U : Opens X) :
    IsCompleteTower (fun k m => {b : ∀ q, (F.obj U).X q | (∀ q, q ≠ m → b q = 0) ∧
        ∀ q, b q ∈ {x | ∀ j < k, e U q x j = 0}})
      (fun _ b q => (F.obj U).d (q - 1) q (b (q - 1))) (fun k m => truncate k '' S U m)
      (fun k _ x => truncate k (d x)) (fun k m => (truncateHom k).comp (degreeSeries e U m)) where
  zero_mem m := ⟨fun _ _ => rfl, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  sub_mem m a ha b hb := ⟨(isComplexIso_degreeSeries hF U).sub_mem m a ha.1 b hb.1,
    fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  d_mem m a ha := ⟨(isComplexIso_degreeSeries hF U).d_mem m a ha.1,
    fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  image_eq k m := by
    rw [← ((isComplexIso_degreeSeries hF U).bijOn m).image_eq, Set.image_image]
    refine congrArg _ (Set.ext fun b => ⟨And.left, fun hb => ⟨hb, fun _ _ hj => ?_⟩⟩)
    exact absurd hj (Nat.not_lt_zero _)
  mem_iff k m b := by
    refine ⟨fun hb => ⟨⟨hb.1, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩,
      truncate_eq_zero_iff.2 (hb.2 m)⟩, fun hb => ⟨hb.1.1, fun q j hj => ?_⟩⟩
    by_cases hq : q = m
    · subst hq
      exact truncate_eq_zero_iff.1 hb.2 j hj
    · rw [hb.1.1 q hq, map_zero]
      rfl
  map_d k m b hb := by
    change truncate k (degreeSeries e U (m + 1) _) =
      truncate k (d (truncate k (degreeSeries e U m b)))
    rw [(isComplexIso_degreeSeries hF U).map_d m b hb.1]
    exact truncate_differential hS hF htr (((isComplexIso_degreeSeries hF U).bijOn m).mapsTo hb.1) k
  anti k m b hb := ⟨hb.1, fun q j hj => hb.2 q j (hj.trans (Nat.lt_succ_self k))⟩
  eq_zero m b hb := funext fun q => hS.eq_zero U q _ fun k => (hb k).2 q
  exists_limit m b hb hb' := by
    choose c hc using fun q => hS.exists_limit U q (fun k => b k q) fun k => (hb' k).2 q
    refine ⟨c, fun k => ⟨fun q hq => ?_, fun q => hc q k⟩⟩
    rw [Pi.sub_apply, (hb k).1 q hq, sub_zero]
    exact hS.eq_zero U q _ fun k => by simpa only [(hb k).1 q hq, sub_zero] using hc q k

end Open

section Cech

/-- The differential of a finite family is finite. -/
theorem finite_cechDifferential {A ι : Type*} [AddCommGroup A] {d : A → A} (hd : d 0 = 0)
    (m : ℤ) {c : WeissDescent.CechFamily A ι}
    (hc : {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 ≠ 0}.Finite) :
    {σ : Σ p : ℕ, Fin (p + 1) → ι | WeissDescent.cechDifferential d m c σ.1 σ.2 ≠ 0}.Finite := by
  have hface (τ : Σ p : ℕ, Fin (p + 1) → ι) : {σ : Σ p : ℕ, Fin (p + 1) → ι | ∃ r j,
      (⟨σ.1 + 1, Fin.insertNth r j σ.2⟩ : Σ p : ℕ, Fin (p + 1) → ι) = τ}.Finite := by
    obtain ⟨_ | n, i⟩ := τ
    · refine Set.finite_empty.subset ?_
      rintro σ ⟨r, j, h⟩
      exact Nat.succ_ne_zero _ (congrArg Sigma.fst h)
    · refine (Set.finite_range fun r : Fin (n + 2) => (⟨n, i ∘ r.succAbove⟩ :
        Σ p : ℕ, Fin (p + 1) → ι)).subset ?_
      rintro ⟨p, i'⟩ ⟨r, j, h⟩
      obtain rfl : p = n := Nat.succ_injective (congrArg Sigma.fst h)
      obtain rfl := eq_of_heq (Sigma.mk.inj h).2
      exact ⟨r, congrArg (Sigma.mk p) (funext fun a => by simp)⟩
  refine (hc.union (hc.biUnion fun τ _ => hface τ)).subset fun σ hσ => ?_
  by_contra h
  rw [Set.mem_union, not_or] at h
  have h1 (r : Fin (σ.1 + 2)) (j : ι) : c (σ.1 + 1) (Fin.insertNth r j σ.2) = 0 :=
    not_not.1 fun h2 => h.2 (Set.mem_biUnion (x := ⟨σ.1 + 1, Fin.insertNth r j σ.2⟩) h2 ⟨r, j, rfl⟩)
  exact hσ (by simp [WeissDescent.cechDifferential, h1, show c σ.1 σ.2 = 0 from not_not.1 h.1, hd])

variable {ι : Type w} {V : ι → Opens X}

/-- The series of a family on the intersections of the members, truncated. -/
def truncatedSeries (e : ∀ U p, (F.obj U).X p →ₗ[R] ∀ j, P j) (V : ι → Opens X) (k : ℕ) (m : ℤ) :
    CechFamily F V →+ WeissDescent.CechFamily (∀ j, P j) ι where
  toFun c p i := truncate k (e _ (m + p) (c p i (m + p)))
  map_zero' := funext fun p => funext fun _ => by rw [← truncateHom_apply]; simp
  map_add' _ _ := funext fun p => funext fun _ => by simp only [← truncateHom_apply]; simp

variable (hS : IsCompleteFiltration F fun k U p => {x | ∀ j < k, e U p x j = 0})
  (hF : F.IsAlgebraOfElements e S one mul d)
  (htr : ∀ U q, ∀ x ∈ S U q, ∀ k, truncate k x ∈ S U q)
include hS hF htr

/-- The differential of the completed complex, on truncated series. -/
theorem truncatedSeries_cechDifferential {m : ℤ} {c : CechFamily F V}
    (hc : IsCompletedCechCochain F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V m c) (k : ℕ) :
    truncatedSeries e V k (m + 1) (cechDifferential F
        (fun k U p => {x | ∀ j < k, e U p x j = 0}) V m c) =
      WeissDescent.cechDifferential (fun x => truncate k (d x)) m (truncatedSeries e V k m c) := by
  funext p i
  have h0 : ∀ q, q = m + p → truncate k (e _ q (c p i q)) = truncatedSeries e V k m c p i := by
    rintro _ rfl
    rfl
  have h1 : ∀ q, q = m + (p + 1 : ℕ) → ∀ i', truncate k (e _ q (c (p + 1) i' q)) =
      truncatedSeries e V k m c (p + 1) i' := by
    rintro _ rfl i'
    rfl
  change truncateHom k (e _ (m + 1 + p) _) = _
  rw [cechDifferential, WeissDescent.cechDifferential, map_add, map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [map_d_of_add_one_eq hF (sub_add_cancel _ _), truncateHom_apply,
      truncate_differential hS hF htr (hF.range_eq _ _ ▸ Set.mem_range_self _), h0 _ (by ring)]
  · rw [Units.smul_def, map_zsmul, map_zsmul, ← Units.smul_def, map_sum, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    rw [Units.smul_def, map_zsmul, map_zsmul, ← Units.smul_def, truncateHom_apply,
      truncate_filteredSum hS (finite_faces (wt := fun j => j) hc hF p i r _)]
    refine congrArg _ (finsum_congr fun j => ?_)
    rw [hF.map_extend, h1 _ (by push_cast; ring)]


omit hF htr in
/-- Cochains of the completed complex have limits. -/
theorem exists_limit_cochain {m : ℤ} {c : ℕ → CechFamily F V}
    (hc : ∀ k, IsCompletedCechCochain F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V m (c k))
    (hc' : ∀ k p i q, ∀ j < k, e _ q (c (k + 1) p i q - c k p i q) j = 0) :
    ∃ b : CechFamily F V,
      IsCompletedCechCochain F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V m b ∧
        ∀ k p i q, ∀ j < k, e _ q (b p i q - c k p i q) j = 0 := by
  choose b hb using fun (p : ℕ) (i : Fin (p + 1) → ι) (q : ℤ) =>
    hS.exists_limit _ q (fun k => c k p i q) fun k => hc' k p i q
  refine ⟨b, ⟨fun p i q hq => hS.eq_zero _ q _ fun k => ?_,
    fun k => ((hc k).2 k).subset fun σ hσ h => hσ fun j hj => ?_⟩, fun k p i q => hb p i q k⟩
  · have := hb p i q k
    rwa [(hc k).1 p i q hq, sub_zero] at this
  · have := hb σ.1 σ.2 (m + σ.1) k j hj
    rw [map_sub, Pi.sub_apply, h j hj, sub_zero] at this
    exact this

omit hS hF htr in
/-- Differences of cochains are cochains. -/
theorem isCompletedCechCochain_sub {m : ℤ} {a b : CechFamily F V}
    (ha : IsCompletedCechCochain F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V m a)
    (hb : IsCompletedCechCochain F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V m b) :
    IsCompletedCechCochain F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V m (a - b) := by
  refine ⟨fun p i q hq => ?_, fun k => ((ha.2 k).union (hb.2 k)).subset fun σ hσ => ?_⟩
  · change a p i q - b p i q = 0
    rw [ha.1 p i q hq, hb.1 p i q hq, sub_zero]
  · by_contra h
    rw [Set.mem_union, not_or] at h
    refine hσ fun j hj => ?_
    change e _ _ (a σ.1 σ.2 _ - b σ.1 σ.2 _) j = 0
    rw [map_sub, Pi.sub_apply, not_not.1 h.1 j hj, not_not.1 h.2 j hj, sub_zero]

/-- The completed Čech complex, with its truncations. -/
theorem isCompleteTower_cech (V : ι → Opens X) :
    IsCompleteTower (fun k m => {c | IsCompletedCechCochain F
        (fun k U p => {x | ∀ j < k, e U p x j = 0}) V m c ∧
          ∀ p i q, c p i q ∈ {x | ∀ j < k, e _ q x j = 0}})
      (cechDifferential F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V)
      (fun k m => {c | WeissDescent.IsCechCochain (fun U q => truncate k '' S U q) V m c})
      (fun k => WeissDescent.cechDifferential fun x => truncate k (d x)) (truncatedSeries e V) where
  zero_mem m := by
    refine ⟨⟨fun _ _ _ _ => rfl, fun k => Set.finite_empty.subset fun σ hσ => hσ ?_⟩, ?_⟩
    · exact fun j _ => congrFun (map_zero (e _ _)) j
    · exact fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)
  sub_mem m a ha b hb :=
    ⟨isCompletedCechCochain_sub ha.1 hb.1, fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  d_mem m c hc := by
    have hd : d 0 = 0 := by simpa using (hF.map_d ⊥ 0 0).symm
    refine ⟨⟨fun p i q hq => ?_, fun k => ?_⟩, fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [cechDifferential, hc.1.1 p i (q - 1) (by omega), map_zero, zero_add]
      refine (congrArg _ (Finset.sum_eq_zero fun r _ => ?_)).trans (smul_zero _)
      rw [filteredSum_eq_zero, smul_zero]
      intro j
      rw [hc.1.1 _ _ _ (by push_cast; omega), map_zero]
    · have hk : truncate k (d 0) = 0 := by
        rw [hd]
        exact (truncateHom k).map_zero
      refine (finite_cechDifferential (d := fun x => truncate k (d x)) hk m
        (c := truncatedSeries e V k m c) ((hc.1.2 k).subset fun σ hσ h =>
          hσ (truncate_eq_zero_iff.2 h))).subset fun σ hσ h => hσ ?_
      rw [← truncatedSeries_cechDifferential hS hF htr hc.1] at h
      exact truncate_eq_zero_iff.1 h
  image_eq k m := by
    ext c
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨fun p i => ⟨_, hF.range_eq _ _ ▸ Set.mem_range_self _, rfl⟩,
        (hc.1.2 k).subset fun σ hσ h => hσ (truncate_eq_zero_iff.2 h)⟩
    · rintro ⟨hc, hfin⟩
      have hc' (p : ℕ) (i : Fin (p + 1) → ι) : c p i ∈ S (⨅ j, V (i j)) (m + p) := by
        obtain ⟨x, hx, h⟩ := hc p i
        exact h ▸ htr _ _ x hx k
      obtain ⟨b, hb, rfl⟩ := (bijOn_toSeries hF Set.finite_lt_nat m).surjOn
        ⟨hc', fun a => hfin.subset fun σ hσ h => hσ (congrFun h a)⟩
      refine ⟨b, ⟨hb, fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩, ?_⟩
      funext p i
      obtain ⟨x, -, hx⟩ := hc p i
      exact (congrArg _ hx.symm).trans ((truncate_truncate k x).trans hx)
  mem_iff k m c := by
    refine ⟨fun hc => ⟨⟨hc.1, fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩, ?_⟩, fun hc =>
      ⟨hc.1.1, fun p i q j hj => ?_⟩⟩
    · exact funext fun p => funext fun i => truncate_eq_zero_iff.2 (hc.2 p i _)
    · by_cases hq : q = m + p
      · subst hq
        exact truncate_eq_zero_iff.1 (congrFun (congrFun hc.2 p) i) j hj
      · rw [hc.1.1.1 p i q hq, map_zero]
        rfl
  map_d k m c hc := truncatedSeries_cechDifferential hS hF htr hc.1 k
  anti k m c hc := ⟨hc.1, fun p i q j hj => hc.2 p i q j (hj.trans (Nat.lt_succ_self k))⟩
  eq_zero m c hc := funext fun p => funext fun i => funext fun q =>
    hS.eq_zero _ q _ fun k => (hc k).2 p i q
  exists_limit m c hc hc' := by
    obtain ⟨b, hb, h⟩ := exists_limit_cochain hS (fun k => (hc k).1) fun k p i q => (hc' k).2 p i q
    exact ⟨b, fun k => ⟨isCompletedCechCochain_sub hb (hc k).1, fun p i q => h k p i q⟩⟩

omit htr in
/-- The sum over the single members, on truncated series. -/
theorem truncate_cechAugmentation {U : Opens X} (hV : ∀ i, V i ≤ U) {m : ℤ} {c : CechFamily F V}
    (hc : IsCompletedCechCochain F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V m c) (k : ℕ) :
    truncate k (e U m (cechAugmentation F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V hV c m)) =
      WeissDescent.cechAugmentation (truncatedSeries e V k m c) := by
  have h0 (i : Fin 1 → ι) (q : ℤ) (hq : q = m + (0 : ℕ)) :
      truncate k (e _ q (c 0 i q)) = truncatedSeries e V k m c 0 i := by
    subst hq
    rfl
  refine (truncate_filteredSum hS (fun n => ?_) k).trans (finsum_congr fun j => ?_)
  · refine ((hc.2 n).preimage (f := fun j => (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι))
      fun j _ j' _ h => congrFun (eq_of_heq (Sigma.mk.inj h).2) 0).subset fun j hj h => hj ?_
    have h1 (q : ℤ) (hq : q = m + (0 : ℕ)) : ∀ a < n, e _ q (c 0 (fun _ => j) q) a = 0 := by
      subst hq
      exact h
    rw [hF.map_extend]
    exact h1 m (by simp)
  · rw [hF.map_extend, h0 _ _ (by simp)]

end Cech

end FurtherNotions.PrefactorizationAlgebra
