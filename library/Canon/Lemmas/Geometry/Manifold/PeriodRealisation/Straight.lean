/-
Cochains on the straight simplices of a smooth retract and the forms of a partition of unity.
-/
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Manifold.CechDeRham.Nerve

/-!
# Straight simplices and the forms of a partition

Let `r` be a smooth map to `M` from an open set `U` of a normed space `V`.  A tuple of points of `V`
with hull in `U` gives a straight simplex of `M`, and a finite partition of unity `ρ` on `M` with
points `p a` of `V` gives the operator `c ↦ (v ↦ ∫_{[v]} W (c ∘ p))` on cochains of tuples.  It
commutes with the coboundary by Stokes' formula and fixes constants, so coning from the first
vertex gives a homotopy to the identity, which sees only the tuples in a carrier.

## Main definitions

* `Manifold.PeriodRealisation.tupleSimplex`: the straight simplex of a tuple.
* `Manifold.PeriodRealisation.pull`: the operator.
* `Manifold.PeriodRealisation.homotopy`: the homotopy to the identity.

## Main results

* `Manifold.PeriodRealisation.pull_sub_self_eq_coboundary`: the operator moves a cocycle by a
  coboundary.
-/

open Set CechDeRham
open scoped Manifold ContDiff

universe u

noncomputable section

namespace CechDeRham

/-- The coboundary of a coboundary is zero. -/
theorem coboundary_coboundary {A : Type*} {n : ℕ} (c : (Fin n → A) → ℝ) (a : Fin (n + 2) → A) :
    coboundary (coboundary c) a = 0 := by
  induction n with
  | zero =>
    rw [coboundary, Fin.sum_univ_two]
    simp [coboundary_zero]
  | succ n ih =>
    obtain ⟨b, t, rfl⟩ : ∃ b t, Fin.cons b t = a := ⟨a 0, Fin.tail a, Fin.cons_self_tail a⟩
    rw [coboundary_cons, show (fun s => coboundary c (Fin.cons b s)) =
      c - coboundary (fun s => c (Fin.cons b s)) from funext fun s => coboundary_cons c b s,
      coboundary_sub, Pi.sub_apply, ih, sub_zero, sub_self]

/-- The coboundary at a tuple only sees the values on its faces. -/
theorem coboundary_congr {A : Type*} {n : ℕ} {c e : (Fin n → A) → ℝ} {a : Fin (n + 1) → A}
    (h : ∀ i : Fin (n + 1), c (i.removeNth a) = e (i.removeNth a)) :
    coboundary c a = coboundary e a :=
  Finset.sum_congr rfl fun i _ => by rw [h i]

end CechDeRham

namespace Manifold.PeriodRealisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} {r : V → M} {n : ℕ}

/-- The affine map of a tuple sends the standard simplex to the hull of the tuple. -/
theorem sum_smul_mem_convexHull {m : ℕ} (v : Fin m → V) (x : stdSimplex ℝ (Fin m)) :
    ∑ i, x.1 i • v i ∈ convexHull ℝ (range v) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => x.2.1 i) x.2.2
    fun i _ => subset_convexHull ℝ _ (mem_range_self i)

/-- The hull of a face lies in the hull of the tuple. -/
theorem convexHull_removeNth_subset (v : Fin (n + 1) → V) (i : Fin (n + 1)) :
    convexHull ℝ (range (i.removeNth v)) ⊆ convexHull ℝ (range v) :=
  convexHull_mono (range_comp_subset_range i.succAbove v)

/-- The straight simplex of a tuple with hull in the domain of `r`. -/
def tupleSimplex (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) (v : Fin (n + 1) → V)
    (h : convexHull ℝ (range v) ⊆ U) : SmoothSimplex I M n :=
  ⟨fun x => r (∑ i, x.1 i • v i), (fun x : Fin (n + 1) → ℝ => ∑ i, x i • v i) ⁻¹' U,
    fun x => r (∑ i, x i • v i), hU.preimage (by fun_prop),
    fun x hx => h (sum_smul_mem_convexHull v ⟨x, hx⟩),
    hr.comp
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const).contMDiff.contMDiffOn
      fun _ hx => hx, fun _ => rfl⟩

/-- A face of a straight simplex is the straight simplex of the face. -/
theorem comap_tupleSimplex (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U)
    (v : Fin (n + 2) → V) (h : convexHull ℝ (range v) ⊆ U) (i : Fin (n + 2)) :
    (tupleSimplex hU hr v h).comap i.succAbove =
      tupleSimplex hU hr (i.removeNth v) ((convexHull_removeNth_subset v i).trans h) := by
  refine Subtype.ext (funext fun x => congrArg r ?_)
  show ∑ j, FunOnFinite.linearMap ℝ ℝ i.succAbove x.1 j • v j = ∑ j, x.1 j • v (i.succAbove j)
  classical
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ i.succAbove fun j => x.1 j • v (i.succAbove j)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l hl => ?_
  rw [(Finset.mem_filter.1 hl).2]

open Classical in
/-- An additive function of smooth chains read on tuples, zero unless the hull is in the domain. -/
def tupleCochain (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U)
    (c : (SmoothSimplex I M n →₀ ℤ) →+ ℝ) (v : Fin (n + 1) → V) : ℝ :=
  if h : convexHull ℝ (range v) ⊆ U then c (Finsupp.single (tupleSimplex hU hr v h) 1) else 0

variable [IsManifold I ∞ M]

/-- The coboundary of a cochain read on tuples is the cochain on the boundary. -/
theorem coboundary_tupleCochain (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U)
    (c : (SmoothSimplex I M n →₀ ℤ) →+ ℝ) (v : Fin (n + 2) → V)
    (h : convexHull ℝ (range v) ⊆ U) :
    coboundary (tupleCochain hU hr c) v =
      c (chainBoundary n (Finsupp.single (tupleSimplex hU hr v h) 1)) := by
  rw [chainBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, tupleCochain, dif_pos ((convexHull_removeNth_subset v i).trans h),
    comap_tupleSimplex, zsmul_eq_mul]
  simp

/-- A cocycle read on tuples is closed on tuples with hull in the domain. -/
theorem coboundary_tupleCochain_eq_zero (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U)
    {c : (SmoothSimplex I M n →₀ ℤ) →+ ℝ} (hc : ∀ B, c (chainBoundary n B) = 0)
    {v : Fin (n + 2) → V} (h : convexHull ℝ (range v) ⊆ U) :
    coboundary (tupleCochain hU hr c) v = 0 := by
  rw [coboundary_tupleCochain hU hr c v h, hc]

variable {A : Type*} [Fintype A] (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U)
  (ρ : A → M → ℝ) (p : A → V)

/-- The integrals over straight simplices of the form of a cochain read on the points `p`. -/
def pull (n : ℕ) (c : (Fin (n + 1) → V) → ℝ) : (Fin (n + 1) → V) → ℝ :=
  tupleCochain hU hr (chainIntegral I (cochainForm I ρ n fun a => c (p ∘ a))).toAddMonoidHom

/-- The value of the operator on a tuple with hull in the domain. -/
theorem pull_apply (c : (Fin (n + 1) → V) → ℝ) {v : Fin (n + 1) → V}
    (h : convexHull ℝ (range v) ⊆ U) :
    pull hU hr ρ p n c v = chainIntegral I (cochainForm I ρ n fun a => c (p ∘ a))
      (Finsupp.single (tupleSimplex hU hr v h) 1) := by
  rw [pull, tupleCochain, dif_pos h]
  rfl

variable {ρ}

/-- The operator is subtractive. -/
theorem pull_sub (hρ : IsPartition I ρ) (c e : (Fin (n + 1) → V) → ℝ) :
    pull hU hr ρ p n (c - e) = pull hU hr ρ p n c - pull hU hr ρ p n e := by
  funext v
  by_cases h : convexHull ℝ (range v) ⊆ U
  · rw [Pi.sub_apply, pull_apply _ _ _ _ _ h, pull_apply _ _ _ _ _ h, pull_apply _ _ _ _ _ h,
      eq_sub_iff_add_eq, ← chainIntegral_add (hρ.isSmoothForm_cochainForm _)
      (hρ.isSmoothForm_cochainForm _), ← cochainForm_add]
    have hfun : ((fun a => (c - e) (p ∘ a)) + fun a => e (p ∘ a) : (Fin (n + 1) → A) → ℝ) =
        fun a => c (p ∘ a) := funext fun a => by simp
    rw [hfun]
  · simp [pull, tupleCochain, h]

/-- The operator commutes with the coboundary, by Stokes' formula. -/
theorem pull_coboundary (hρ : IsPartition I ρ) (c : (Fin (n + 1) → V) → ℝ)
    {v : Fin (n + 2) → V} (h : convexHull ℝ (range v) ⊆ U) :
    pull hU hr ρ p (n + 1) (coboundary c) v = coboundary (pull hU hr ρ p n c) v := by
  rw [pull_apply _ _ _ _ _ h, pull, coboundary_tupleCochain hU hr _ v h,
    show (fun a : Fin (n + 2) → A => coboundary c (p ∘ a)) = coboundary fun a => c (p ∘ a) from
      funext fun a => (coboundary_comp p c a).symm,
    ← hρ.extDeriv_cochainForm, chainIntegral_extDeriv (hρ.isSmoothForm_cochainForm _)]
  rfl

/-- The operator fixes constants in degree zero. -/
theorem pull_const (hρ : IsPartition I ρ) (e : ℝ) {v : Fin 1 → V}
    (h : convexHull ℝ (range v) ⊆ U) : pull hU hr ρ p 0 (fun _ => e) v = e := by
  rw [pull_apply _ _ _ _ _ h, chainIntegral_single, Int.cast_one, one_mul,
    SmoothSimplex.integral_zero_form]
  simp [cochainForm, tupleForm, functionForm, ← Finset.sum_mul, hρ.sum_eq]

/-- A tuple is carried by a set `S` when it lies in `S`, its hull is in the domain, and the points
of the functions that live at its straight simplex lie in `S`. -/
structure Carried (U : Set V) (r : V → M) (ρ : A → M → ℝ) (p : A → V) (S : Set V) {m : ℕ}
    (v : Fin m → V) : Prop where
  /-- The entries are in the set. -/
  mem : ∀ i, v i ∈ S
  /-- The hull is in the domain. -/
  hull : convexHull ℝ (range v) ⊆ U
  /-- The points of the functions that live at the simplex are in the set. -/
  point : ∀ w ∈ convexHull ℝ (range v), ∀ a, r w ∈ tsupport (ρ a) → p a ∈ S

omit [IsManifold I ∞ M] [Fintype A] in
/-- A face of a carried tuple is carried. -/
theorem Carried.removeNth {S : Set V} {v : Fin (n + 1) → V} (hv : Carried U r ρ p S v)
    (i : Fin (n + 1)) : Carried U r ρ p S (i.removeNth v) :=
  ⟨fun _ => hv.mem _, (convexHull_removeNth_subset v i).trans hv.hull,
    fun w hw => hv.point w (convexHull_removeNth_subset v i hw)⟩

/-- The operator only sees the tuples in a carrier. -/
theorem pull_eq_zero {S : Set V} {c : (Fin (n + 1) → V) → ℝ}
    (hc : ∀ w : Fin (n + 1) → V, (∀ i, w i ∈ S) → c w = 0) {v : Fin (n + 1) → V}
    (hv : Carried U r ρ p S v) : pull hU hr ρ p n c v = 0 := by
  rw [pull_apply _ _ _ _ _ hv.hull, chainIntegral_single, Int.cast_one, one_mul]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have h0 : cochainForm I ρ n (fun a => c (p ∘ a))
      ((tupleSimplex hU hr v hv.hull).affine I x) = 0 := by
    rw [SmoothSimplex.affine_of_mem _ hx]
    exact cochainForm_eq_zero fun a ha => hc _ fun i =>
      hv.point _ (sum_smul_mem_convexHull v _) _ (ha i)
  rw [h0]
  rfl

variable (ρ) in
/-- The homotopy from the identity to the operator, by coning from the first vertex. -/
def homotopy : (n : ℕ) → ((Fin (n + 2) → V) → ℝ) → (Fin (n + 1) → V) → ℝ
  | 0, c, v => pull hU hr ρ p 0 (fun t => c (Fin.cons (v 0) t)) v - c (Fin.cons (v 0) v)
  | n + 1, c, v => pull hU hr ρ p (n + 1) (fun t => c (Fin.cons (v 0) t)) v -
      c (Fin.cons (v 0) v) - coboundary (homotopy n fun t => c (Fin.cons (v 0) t)) v

/-- The homotopy is subtractive. -/
theorem homotopy_sub (hρ : IsPartition I ρ) (c e : (Fin (n + 2) → V) → ℝ) :
    homotopy hU hr ρ p n (c - e) = homotopy hU hr ρ p n c - homotopy hU hr ρ p n e := by
  induction n with
  | zero =>
    funext v
    have h := congrFun (pull_sub hU hr p hρ (fun t => c (Fin.cons (v 0) t))
      fun t => e (Fin.cons (v 0) t)) v
    simp only [homotopy, Pi.sub_apply] at h ⊢
    rw [show (fun t => c (Fin.cons (v 0) t) - e (Fin.cons (v 0) t)) =
      (fun t => c (Fin.cons (v 0) t)) - fun t => e (Fin.cons (v 0) t) from rfl, h]
    ring
  | succ n ih =>
    funext v
    simp only [homotopy, Pi.sub_apply]
    rw [show (fun t => c (Fin.cons (v 0) t) - e (Fin.cons (v 0) t)) =
      (fun t => c (Fin.cons (v 0) t)) - fun t => e (Fin.cons (v 0) t) from rfl,
      pull_sub hU hr p hρ, ih, coboundary_sub, Pi.sub_apply, Pi.sub_apply]
    ring

/-- The homotopy only sees the tuples in a carrier. -/
theorem homotopy_eq_zero {S : Set V} {c : (Fin (n + 2) → V) → ℝ}
    (hc : ∀ w : Fin (n + 2) → V, (∀ i, w i ∈ S) → c w = 0) {v : Fin (n + 1) → V}
    (hv : Carried U r ρ p S v) : homotopy hU hr ρ p n c v = 0 := by
  induction n with
  | zero =>
    rw [homotopy, hc _ (Fin.cases (hv.mem 0) hv.mem),
      pull_eq_zero hU hr p (fun w hw => hc _ (Fin.cases (hv.mem 0) hw)) hv, sub_zero]
  | succ n ih =>
    rw [homotopy, hc _ (Fin.cases (hv.mem 0) hv.mem),
      pull_eq_zero hU hr p (fun w hw => hc _ (Fin.cases (hv.mem 0) hw)) hv, coboundary,
      Finset.sum_eq_zero fun i _ => ?_, sub_zero, sub_zero]
    rw [ih (c := fun t => c (Fin.cons (v 0) t)) (fun w hw => hc _ (Fin.cases (hv.mem 0) hw))
      (Carried.removeNth p hv i), mul_zero]

/-- The homotopy of a coboundary in degree zero. -/
theorem homotopy_zero_coboundary (hρ : IsPartition I ρ) (e : (Fin 1 → V) → ℝ) {u : Fin 1 → V}
    (hu : convexHull ℝ (range u) ⊆ U) :
    homotopy hU hr ρ p 0 (coboundary e) u = pull hU hr ρ p 0 e u - e u := by
  rw [homotopy, show (fun t => coboundary e (Fin.cons (u 0) t)) =
    e - fun _ => e (Fin.cons (u 0) ![]) from funext fun t => by
      rw [coboundary_cons, coboundary_zero]
      rfl, pull_sub hU hr p hρ, Pi.sub_apply, pull_const hU hr p hρ _ hu, coboundary_cons,
    coboundary_zero]
  ring

/-- **The homotopy formula**: `δ h + h δ` is the operator less the identity. -/
theorem coboundary_homotopy (hρ : IsPartition I ρ) (c : (Fin (n + 2) → V) → ℝ)
    {v : Fin (n + 2) → V} (hv : convexHull ℝ (range v) ⊆ U) :
    coboundary (homotopy hU hr ρ p n c) v + homotopy hU hr ρ p (n + 1) (coboundary c) v =
      pull hU hr ρ p (n + 1) c v - c v := by
  induction n with
  | zero =>
    set e := fun t => c (Fin.cons (v 0) t)
    rw [homotopy, show (fun t => coboundary c (Fin.cons (v 0) t)) = c - coboundary e from
      funext fun t => coboundary_cons c (v 0) t, pull_sub hU hr p hρ, homotopy_sub hU hr p hρ,
      coboundary_sub, Pi.sub_apply, Pi.sub_apply, coboundary_cons,
      pull_coboundary hU hr p hρ _ hv, coboundary_congr (c := homotopy hU hr ρ p 0 (coboundary e))
        (e := pull hU hr ρ p 0 e - e) fun i =>
          homotopy_zero_coboundary hU hr p hρ e ((convexHull_removeNth_subset v i).trans hv),
      coboundary_sub, Pi.sub_apply]
    ring
  | succ n ih =>
    set e := fun t => c (Fin.cons (v 0) t)
    rw [homotopy, show (fun t => coboundary c (Fin.cons (v 0) t)) = c - coboundary e from
      funext fun t => coboundary_cons c (v 0) t, pull_sub hU hr p hρ, homotopy_sub hU hr p hρ,
      coboundary_sub, Pi.sub_apply, Pi.sub_apply, coboundary_cons,
      pull_coboundary hU hr p hρ _ hv,
      coboundary_congr (c := homotopy hU hr ρ p (n + 1) (coboundary e))
        (e := pull hU hr ρ p (n + 1) e - e - coboundary (homotopy hU hr ρ p n e)) fun i => by
          have h := ih e ((convexHull_removeNth_subset v i).trans hv)
          simp only [Pi.sub_apply]
          linarith,
      coboundary_sub, coboundary_sub, Pi.sub_apply, Pi.sub_apply, coboundary_coboundary]
    ring

/-- **The operator moves a cocycle of a carrier by a coboundary.** -/
theorem pull_sub_self_eq_coboundary (hρ : IsPartition I ρ) {S : Set V}
    {c : (Fin (n + 2) → V) → ℝ}
    (hc : ∀ w : Fin (n + 3) → V, (∀ i, w i ∈ S) → coboundary c w = 0) {v : Fin (n + 2) → V}
    (hv : Carried U r ρ p S v) :
    pull hU hr ρ p (n + 1) c v - c v = coboundary (homotopy hU hr ρ p n c) v := by
  rw [← coboundary_homotopy hU hr p hρ c hv.hull, homotopy_eq_zero hU hr p hc hv, add_zero]

end Manifold.PeriodRealisation
