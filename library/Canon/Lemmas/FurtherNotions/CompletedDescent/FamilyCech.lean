/-
Descent for families of elements of algebras of series.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.Cech

/-!
# Descent for families in algebras of series

Fix a space `K` of functions of a parameter.  The families of elements of an algebra of series whose
values under given linear forms lie in `K` are series of families.  So descent for Weiss covers, for
such families, follows from descent with coefficientwise sums for these series of families, as
descent with completed sums does from that for series.

## Main definitions

* `FurtherNotions.PrefactorizationAlgebra.cechFamilies`, `openFamilies`: the families with values in `K`
  in the completed Čech complex of a cover and in the complex of an open.

## Main results

* `SeriesDescent.cechDifferential_families`, `SeriesDescent.cechAugmentation_families`: the Čech
  complex of series of families, at one member.
* `FurtherNotions.PrefactorizationAlgebra.isQuasiIsoOn_families_of_elements`: the descent.
-/

open TopologicalSpace

universe u v v' w

namespace SeriesDescent

variable {α : Type*} {P : α → Type*} [∀ a, AddCommGroup (P a)] {β ι : Type*}
  {c : WeissDescent.CechFamily (∀ a, β → P a) ι}

/-- A finite sum of families, at one member. -/
theorem finsum_families {A κ : Type*} [AddCommGroup A] {f : κ → β → A} (hf : {j | f j ≠ 0}.Finite)
    (t : β) : (∑ᶠ j, f j) t = ∑ᶠ j, f j t :=
  map_finsum (Pi.evalAddMonoidHom (fun _ => A) t) hf

/-- The differential of the Čech complex of series of families, at one member. -/
theorem cechDifferential_families {d : (∀ a, P a) → ∀ a, P a} {m : ℤ}
    (hc : ∀ a, {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 a ≠ 0}.Finite) (p : ℕ)
    (i : Fin (p + 1) → ι) (a : α) (t : β) :
    cechDifferential (P := fun a => β → P a) (fun x a t => d (fun b => x b t) a) m c p i a t =
      cechDifferential d m (fun p i a => c p i a t) p i a := by
  simp only [cechDifferential, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  congr 2
  refine Finset.sum_congr rfl fun r _ => finsum_families ?_ t
  refine ((hc a).preimage (f := fun j => (⟨p + 1, Fin.insertNth r j i⟩ :
    Σ p : ℕ, Fin (p + 1) → ι)) fun j _ j' _ h => ?_).subset fun j hj h => hj ?_
  · simpa using congrFun (eq_of_heq (Sigma.mk.inj h).2) r
  · rw [h, smul_zero]

/-- The sum over the single members of a cover of series of families, at one member. -/
theorem cechAugmentation_families
    (hc : ∀ a, {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 a ≠ 0}.Finite) (a : α) (t : β) :
    cechAugmentation (P := fun a => β → P a) c a t = cechAugmentation (fun p i a => c p i a t) a :=
  finsum_families ((hc a).preimage (f := fun j => (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι))
    fun _ _ _ _ h => congrFun (eq_of_heq (Sigma.mk.inj h).2) 0) t

end SeriesDescent

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {α : Type u}
  {P : α → Type v'} [∀ a, AddCommGroup (P a)] [Module R (∀ a, P a)]
  {F : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] ∀ a, P a}
  {S₀ : Opens X → ℤ → Set (∀ a, P a)} {one : ∀ a, P a}
  {mul : (∀ a, P a) → (∀ a, P a) → ∀ a, P a} {d : (∀ a, P a) → ∀ a, P a} {wt : α → ℕ}
  {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)} {β : Type*}

variable (F) in
/-- The families of elements of degree `m` of the completed Čech complex of a cover, in the step `k`
of the filtration, with values in `K` under the linear forms: for each step of the filtration all
but finitely many intersections carry only elements of that step. -/
def cechFamilies (S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p))
    (probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)) (K : Set (β → ℝ)) {ι : Type w}
    (V : ι → Opens X) (k : ℕ) (m : ℤ) : Set (β → CechFamily F V) :=
  {c | (∀ t (p : ℕ) i q, q ≠ m + p → c t p i q = 0) ∧
    (∀ j, {σ : Σ p : ℕ, Fin (p + 1) → ι | ∃ t, c t σ.1 σ.2 (m + σ.1) ∉ S j _ _}.Finite) ∧
    (∀ p i q, ∀ φ ∈ probe _ q, (fun t => φ (c t p i q)) ∈ K) ∧ ∀ t p i q, c t p i q ∈ S k _ q}

variable (F) in
/-- The families of elements of degree `m` on an open, in the step `k` of the filtration, with
values in `K` under the linear forms. -/
def openFamilies (S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p))
    (probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)) (K : Set (β → ℝ)) (U : Opens X)
    (k : ℕ) (m : ℤ) : Set (β → ∀ q, (F.obj U).X q) :=
  {b | (∀ t q, q ≠ m → b t q = 0) ∧ (∀ q, ∀ φ ∈ probe U q, (fun t => φ (b t q)) ∈ K) ∧
    ∀ t q, b t q ∈ S k U q}

/-- **Descent for families, from series.**  For the filtration of an algebra of series by the
weights of the coefficients, the families of elements with values in `K` satisfy descent, when those
of each weight and more satisfy it with coefficientwise sums, and finitely many coefficients have a
given weight. -/
theorem isQuasiIsoOn_families_of_elements {K : Set (β → ℝ)} (hK : 0 ∈ K)
    (hP : ∀ U p, ∀ φ ∈ probe U p, φ 0 = 0)
    (hS : IsCompleteFiltration F fun k U p => {x | ∀ a, wt a < k → e U p x a = 0})
    (hF : F.IsAlgebraOfElements e S₀ one mul d) (hfin : ∀ k, {a | wt a < k}.Finite)
    {T : Opens X → ℤ → Set (∀ a, β → P a)}
    (hT : ∀ (U : Opens X) (p : ℤ) (b : β → (F.obj U).X p),
      (fun a t => e U p (b t) a) ∈ T U p ↔ ∀ φ ∈ probe U p, (fun t => φ (b t)) ∈ K)
    (hTS : ∀ U p, ∀ x ∈ T U p, ∀ t, (fun a => x a t) ∈ S₀ U p)
    (h₀ : SatisfiesSeriesDescent S₀ d) {k : ℕ}
    (h : SatisfiesSeriesDescent (P := fun a => β → P a)
      (fun U p => {x ∈ T U p | ∀ a, wt a < k → x a = 0}) fun x a t => d (fun b => x b t) a)
    {U : Opens X} {ι : Type w} {V : ι → Opens X} (hV : U.IsWeissCover V) :
    IsQuasiIsoOn
      (cechFamilies F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) probe K V k)
      (fun m c t => cechDifferential F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V m (c t))
      (openFamilies F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) probe K U k)
      (fun _ b t q => (F.obj U).d (q - 1) q (b t (q - 1)))
      fun c t => cechAugmentation F (fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}) V hV.1
        (c t) := by
  have hk := h U ι V hV
  -- families of the value zero lie in the class
  have hzero (U : Opens X) (p : ℤ) {b : β → (F.obj U).X p} (hb : ∀ t, b t = 0) :
      ∀ φ ∈ probe U p, (fun t => φ (b t)) ∈ K := fun φ hφ => by
    simp only [hb, hP U p φ hφ]
    exact hK
  let S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p) :=
    fun k U p => {x | ∀ a, wt a < k → e U p x a = 0}
  let S' : Opens X → ℤ → Set (∀ a, β → P a) := fun U p =>
    {x ∈ T U p | ∀ a, wt a < k → x a = 0}
  -- the series of families on the intersections and on the whole
  let τ : ℤ → (β → CechFamily F V) →+ WeissDescent.CechFamily (∀ a, β → P a) ι := fun m =>
    { toFun := fun c p i a t => toSeries e V m (c t) p i a
      map_zero' := funext fun p => funext fun i => funext fun a => funext fun t => by
        rw [Pi.zero_apply, map_zero]
        rfl
      map_add' := fun c c' => funext fun p => funext fun i => funext fun a => funext fun t => by
        rw [Pi.add_apply, map_add]
        rfl }
  let σ : ℤ → (β → ∀ q, (F.obj U).X q) →+ ∀ a, β → P a := fun m =>
    { toFun := fun b a t => degreeSeries e U m (b t) a
      map_zero' := funext fun a => funext fun t => by
        rw [Pi.zero_apply, map_zero]
        rfl
      map_add' := fun b b' => funext fun a => funext fun t => by
        rw [Pi.add_apply, map_add]
        rfl }
  have hC (m : ℤ) (c : β → CechFamily F V) :
      c ∈ cechFamilies F S probe K V k m ↔ (∀ t (p : ℕ) i q, q ≠ m + p → c t p i q = 0) ∧
        SeriesDescent.IsCechCochain (P := fun a => β → P a) S' V m (τ m c) := by
    refine ⟨fun hc => ⟨hc.1, fun p i => ⟨(hT _ _ _).2 (hc.2.2.1 p i _), fun a ha => funext fun t =>
      hc.2.2.2 t p i _ a ha⟩, fun a => ?_⟩, fun hc => ⟨hc.1, fun j => ?_, fun p i q => ?_,
        fun t p i q a ha => ?_⟩⟩
    · refine (hc.2.1 (wt a + 1)).subset fun r hr => ?_
      by_contra hne
      simp only [Set.mem_ofPred_eq, not_exists, not_not] at hne
      exact hr (funext fun t => hne t a (Nat.lt_succ_self _))
    · refine ((hfin j).biUnion fun a _ => hc.2.2 a).subset fun r hr => ?_
      obtain ⟨t, ht⟩ := hr
      simp only [S, Set.mem_ofPred_eq, not_forall] at ht
      obtain ⟨a, ha, hne⟩ := ht
      exact Set.mem_biUnion ha fun h0 => hne (congrFun h0 t)
    · by_cases hq : q = m + p
      · subst hq
        exact (hT _ _ _).1 (hc.2.1 p i).1
      · exact hzero _ _ fun t => hc.1 t p i q hq
    · by_cases hq : q = m + p
      · subst hq
        exact congrFun ((hc.2.1 p i).2 a ha) t
      · rw [hc.1 t p i q hq, map_zero]
        rfl
  have hD (m : ℤ) (b : β → ∀ q, (F.obj U).X q) :
      b ∈ openFamilies F S probe K U k m ↔ (∀ t q, q ≠ m → b t q = 0) ∧ σ m b ∈ S' U m := by
    refine and_congr_right fun hb => ⟨fun hb' => ⟨(hT _ _ _).2 (hb'.1 m), fun a ha => funext
      fun t => hb'.2 t m a ha⟩, fun hb' => ⟨fun q => ?_, fun t q a ha => ?_⟩⟩
    · by_cases hq : q = m
      · subst hq
        exact (hT _ _ _).1 hb'.1
      · exact hzero _ _ fun t => hb t q hq
    · by_cases hq : q = m
      · subst hq
        exact congrFun (hb'.2 a ha) t
      · rw [hb t q hq, map_zero]
        rfl
  -- single members
  have hsingle {m : ℤ} {c : β → CechFamily F V}
      (hc : c ∈ cechFamilies F S probe K V k m) (t : β) : IsCompletedCechCochain F S V m (c t) :=
    ⟨hc.1 t, fun j => (hc.2.1 j).subset fun _ hr => ⟨t, hr⟩⟩
  have hiso := isComplexIso_toSeries hS hF hfin (h₀ U ι V hV).source
  have hτd {m : ℤ} {c : β → CechFamily F V} (hc : c ∈ cechFamilies F S probe K V k m)
      (hc' : SeriesDescent.IsCechCochain (P := fun a => β → P a) S' V m (τ m c)) :
      τ (m + 1) (fun t => cechDifferential F S V m (c t)) =
        SeriesDescent.cechDifferential (P := fun a => β → P a)
          (fun x a t => d (fun b => x b t) a) m (τ m c) :=
    funext fun p => funext fun i => funext fun a => funext fun t =>
      (congrFun (congrFun (congrFun (hiso.map_d m (c t) (hsingle hc t)) p) i) a).trans
        (SeriesDescent.cechDifferential_families hc'.2 p i a t).symm
  have hsource : IsComplexIso (cechFamilies F S probe K V k)
      (fun m c t => cechDifferential F S V m (c t))
      (fun m => {c | SeriesDescent.IsCechCochain (P := fun a => β → P a) S' V m c})
      (fun m => SeriesDescent.cechDifferential (P := fun a => β → P a)
        (fun x a t => d (fun b => x b t) a) m) τ :=
    { bijOn := fun m => by
        refine ⟨fun c hc => ((hC m c).1 hc).2, fun c hc c' hc' hcc => funext fun t => ?_,
          fun x hx => ?_⟩
        · exact (hiso.bijOn m).injOn (hsingle hc t) (hsingle hc' t) (funext fun p => funext
            fun i => funext fun a => congrFun (congrFun (congrFun (congrFun hcc p) i) a) t)
        · choose c hc hcx using fun t => (hiso.bijOn m).surjOn
            (show SeriesDescent.IsCechCochain S₀ V m fun p i a => x p i a t from
              ⟨fun p i => hTS _ _ _ (hx.1 p i).1 t, fun a => (hx.2 a).subset fun r hr h0 =>
                hr (congrFun h0 t)⟩)
          have hτ : τ m c = x := funext fun p => funext fun i => funext fun a => funext fun t =>
            congrFun (congrFun (congrFun (hcx t) p) i) a
          exact ⟨c, (hC m c).2 ⟨fun t => (hc t).1, hτ ▸ hx⟩, hτ⟩
      zero_mem := fun m => (hC m 0).2 ⟨fun _ _ _ _ _ => rfl, by
        rw [map_zero]
        exact hk.source.zero_mem m⟩
      sub_mem := fun m c hc c' hc' => by
        rw [hC] at hc hc' ⊢
        refine ⟨fun t p i q hq => ?_, ?_⟩
        · rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hc.1 t p i q hq,
            hc'.1 t p i q hq, sub_zero]
        · rw [map_sub]
          exact hk.source.sub_mem m _ hc.2 _ hc'.2
      d_mem := fun m c hc => by
        have hc' := ((hC m c).1 hc).2
        refine (hC _ _).2 ⟨fun t => (hiso.d_mem m (c t) (hsingle hc t)).1, ?_⟩
        rw [hτd hc hc']
        exact hk.source.d_mem m _ hc'
      map_d := fun m c hc => hτd hc ((hC m c).1 hc).2 }
  have hdeg := isComplexIso_degreeSeries hF U
  have htarget : IsComplexIso (openFamilies F S probe K U k)
      (fun _ b t q => (F.obj U).d (q - 1) q (b t (q - 1))) (S' U)
      (fun _ x a t => d (fun b => x b t) a) σ :=
    { bijOn := fun m => by
        refine ⟨fun b hb => ((hD m b).1 hb).2, fun b hb b' hb' hbb => funext fun t => ?_,
          fun x hx => ?_⟩
        · exact (hdeg.bijOn m).injOn (hb.1 t) (hb'.1 t)
            (funext fun a => congrFun (congrFun hbb a) t)
        · choose b hb hbx using fun t => (hdeg.bijOn m).surjOn (hTS _ _ _ hx.1 t)
          have hσ : σ m b = x := funext fun a => funext fun t => congrFun (hbx t) a
          exact ⟨b, (hD m b).2 ⟨hb, hσ ▸ hx⟩, hσ⟩
      zero_mem := fun m => (hD m 0).2 ⟨fun _ _ _ => rfl, by
        rw [map_zero]
        exact hk.target.zero_mem m⟩
      sub_mem := fun m b hb b' hb' => by
        rw [hD] at hb hb' ⊢
        refine ⟨fun t q hq => ?_, ?_⟩
        · rw [Pi.sub_apply, Pi.sub_apply, hb.1 t q hq, hb'.1 t q hq, sub_zero]
        · rw [map_sub]
          exact hk.target.sub_mem m _ hb.2 _ hb'.2
      d_mem := fun m b hb => by
        refine (hD _ _).2 ⟨fun t => hdeg.d_mem m (b t) (hb.1 t), ?_⟩
        have h1 := hk.target.d_mem m _ ((hD m b).1 hb).2
        convert h1 using 1
        exact funext fun a => funext fun t => congrFun (hdeg.map_d m (b t) (hb.1 t)) a
      map_d := fun m b hb => funext fun a => funext fun t =>
        congrFun (hdeg.map_d m (b t) (hb.1 t)) a }
  refine hk.of_isComplexIso hsource htarget fun m c hc => ?_
  have hc' := ((hC m c).1 hc).2
  have hsum : σ m (fun t => cechAugmentation F S V hV.1 (c t)) =
      SeriesDescent.cechAugmentation (P := fun a => β → P a) (τ m c) :=
    funext fun a => funext fun t =>
      (congrFun (degreeSeries_cechAugmentation hS hF hV.1 (hsingle hc t)) a).trans
        (SeriesDescent.cechAugmentation_families hc'.2 a t).symm
  refine ⟨(hD m _).2 ⟨fun t q hq => filteredSum_eq_zero _ fun j => ?_, ?_⟩, hsum⟩
  · rw [hc.1 t 0 _ q (by simpa using hq), map_zero]
  · rw [hsum]
    exact hk.map_mem m _ hc'

end FurtherNotions.PrefactorizationAlgebra
