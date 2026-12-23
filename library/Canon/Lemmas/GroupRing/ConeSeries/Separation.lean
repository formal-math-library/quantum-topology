import Canon.Lemmas.GroupRing.ConeSeries.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Series are determined by their images in a cone of rank one quotients

Let `L` be a finitely generated free abelian group and `U` a set of homomorphisms `L → ℤ` which
is open in the sense that `N • φ + ψ ∈ U` for `φ ∈ U`, any `ψ` and all large `N` (the integral
points of an open cone of classes).  Two series on `L` which are finite below for every level in
`U` and have the same push-forward along every `φ ∈ U` are equal.  The proof perturbs a level
of `U` until the difference has a single term of least level.
-/

open Filter

namespace GroupRing

variable {L T R : Type*}

/-- A set of homomorphisms to `ℤ` is open as a cone if it contains `N • φ + ψ` for every `φ` in
it, every `ψ` and all large `N`. -/
def IsOpenCone [AddCommGroup L] (U : Set (L →+ ℤ)) : Prop :=
  ∀ φ ∈ U, ∀ ψ : L →+ ℤ, ∀ᶠ N : ℕ in atTop, N • φ + ψ ∈ U

section Cones

variable [AddCommGroup L]

theorem isOpenCone_univ : IsOpenCone (Set.univ : Set (L →+ ℤ)) :=
  fun _ _ _ => Eventually.of_forall fun _ => Set.mem_univ _

theorem IsOpenCone.inter {U V : Set (L →+ ℤ)} (hU : IsOpenCone U) (hV : IsOpenCone V) :
    IsOpenCone (U ∩ V) :=
  fun φ hφ ψ => (hU φ hφ.1 ψ).and (hV φ hφ.2 ψ)

/-- The homomorphisms which are positive on finitely many given elements form an open cone:
this is a chamber of levels. -/
theorem isOpenCone_setOf_forall_pos {ι : Type*} [Finite ι] (g : ι → L) :
    IsOpenCone {φ : L →+ ℤ | ∀ i, 0 < φ (g i)} := by
  intro φ hφ ψ
  refine eventually_all.2 fun i => ?_
  filter_upwards [eventually_gt_atTop (ψ (g i)).natAbs] with N hN
  have h1 : (1 : ℤ) ≤ φ (g i) := hφ i
  have h2 : (N : ℤ) ≤ (N : ℤ) * φ (g i) := le_mul_of_one_le_right (by positivity) h1
  simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  omega

/-- The integral points of an open cone of real classes, read through their values at finitely
many elements, form an open cone. -/
theorem isOpenCone_setOf_mem {ι : Type*} [Finite ι] (g : ι → L) {V : Set (ι → ℝ)}
    (hV : IsOpen V) (hsmul : ∀ c : ℝ, 0 < c → ∀ x ∈ V, c • x ∈ V) :
    IsOpenCone {φ : L →+ ℤ | (fun i => (φ (g i) : ℝ)) ∈ V} := by
  intro φ hφ ψ
  have hlim : Tendsto (fun N : ℕ => fun i => (φ (g i) : ℝ) + (ψ (g i) : ℝ) / N) atTop
      (nhds fun i => (φ (g i) : ℝ)) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (ψ (g i) : ℝ))
  filter_upwards [hlim (hV.mem_nhds hφ), eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  show (fun i => (((N • φ + ψ) (g i) : ℤ) : ℝ)) ∈ V
  convert hsmul N hN' _ hN using 1
  funext i
  simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- A non-empty open cone of real classes in coordinates has an integral point. -/
theorem exists_intCast_mem {ι : Type*} [Finite ι] {V : Set (ι → ℝ)} (hV : IsOpen V)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x ∈ V, c • x ∈ V) {x : ι → ℝ} (hx : x ∈ V) :
    ∃ n : ι → ℤ, (fun i => (n i : ℝ)) ∈ V := by
  have hlim : Tendsto (fun N : ℕ => fun i => (⌊(N : ℝ) * x i⌋ : ℝ) / N) atTop (nhds x) := by
    rw [tendsto_pi_nhds]
    intro i
    have h0 : Tendsto (fun N : ℕ => x i - 1 / (N : ℝ)) atTop (nhds (x i)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    all_goals filter_upwards [eventually_gt_atTop 0] with N hN
    all_goals have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    · rw [le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
      linarith [Int.lt_floor_add_one ((N : ℝ) * x i)]
    · rw [div_le_iff₀ hN']
      linarith [Int.floor_le ((N : ℝ) * x i)]
  have hev := hlim.eventually (hV.mem_nhds hx)
  obtain ⟨N, hN, hN0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  refine ⟨fun i => ⌊(N : ℝ) * x i⌋, ?_⟩
  convert hsmul N hN' _ hN using 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

end Cones

section Free

variable [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]

/-- Some homomorphism to `ℤ` separates finitely many elements of a free abelian group. -/
theorem exists_injOn_addMonoidHom (M : Finset L) :
    ∃ ψ : L →+ ℤ, Set.InjOn ψ M := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  let e := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ L)
  let p : L → Polynomial ℤ := fun d => ∑ i, Polynomial.monomial (e i : ℕ) (b.repr d i)
  have hp : ∀ d, p d = 0 → d = 0 := fun d hd => by
    refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
    have h := congrArg (fun q => Polynomial.coeff q (e i : ℕ)) hd
    simpa [p, Polynomial.coeff_monomial, Fin.val_inj] using h
  obtain ⟨K, hK⟩ := Infinite.exists_notMem_finset
    ((M ×ˢ M).biUnion fun x => (p (x.1 - x.2)).roots.toFinset)
  refine ⟨AddMonoidHom.mk' (fun d => (p d).eval K) fun d d' => ?_, fun x hx y hy hxy => ?_⟩
  · simp [p, map_add, Finset.sum_add_distrib, Polynomial.eval_finsetSum]
  · by_contra hne
    refine hK (Finset.mem_biUnion.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots fun h => hne (sub_eq_zero.1 (hp _ h))]
    have hxy' : (p x).eval K = (p y).eval K := hxy
    have : p (x - y) = p x - p y := by
      simp [p, map_sub, Finset.sum_sub_distrib]
    rw [Polynomial.IsRoot, this, Polynomial.eval_sub, hxy', sub_self]

variable [Zero R] {U : Set (L →+ ℤ)} {f : L → R}

/-- A non-zero series which is finite below on an open cone has, for some level in the cone,
exactly one term of least level. -/
theorem exists_unique_least_term (hU : IsOpenCone U)
    (hf : ∀ φ ∈ U, IsFiniteBelow φ f) {φ₀ : L →+ ℤ} (hφ₀ : φ₀ ∈ U) {g₀ : L}
    (hg₀ : f g₀ ≠ 0) :
    ∃ φ ∈ U, ∃ g, f g ≠ 0 ∧ ∀ g', f g' ≠ 0 → g' ≠ g → φ g < φ g' := by
  classical
  obtain ⟨g₁, hg₁, hmin⟩ := (hf φ₀ hφ₀).exists_min hg₀
  set M := (hf φ₀ hφ₀ (φ₀ g₁)).toFinset with hM
  obtain ⟨ψ, hψ⟩ := exists_injOn_addMonoidHom M
  obtain ⟨N₀, hN₀⟩ := (hU φ₀ hφ₀ ψ).exists_forall_of_atTop
  obtain ⟨B, hB⟩ := (hf _ (hN₀ N₀ le_rfl)).exists_lower_bound
  have hg₁M : g₁ ∈ M := (Set.Finite.mem_toFinset _).2 ⟨hg₁, le_rfl⟩
  obtain ⟨g, hgM, hg⟩ := M.exists_min_image ψ ⟨g₁, hg₁M⟩
  have hgM' := (Set.Finite.mem_toFinset _).1 hgM
  have hgm : φ₀ g = φ₀ g₁ := le_antisymm hgM'.2 (hmin g hgM'.1)
  set D := (φ₀ g₁ * N₀ + ψ g - B).natAbs with hD
  refine ⟨(N₀ + D + 1) • φ₀ + ψ, hN₀ _ (by omega), g, hgM'.1, fun g' hg' hne => ?_⟩
  simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, hgm]
  have hb := hB g' hg'
  simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at hb
  rcases (hmin g' hg').eq_or_lt with heq | hlt
  · have hg'M : g' ∈ M := (Set.Finite.mem_toFinset _).2 ⟨hg', heq.ge⟩
    have h1 : ψ g < ψ g' :=
      lt_of_le_of_ne (hg g' hg'M) fun h => hne (hψ hg'M hgM h.symm)
    rw [← heq]
    linarith
  · have h1 : ((D : ℤ) + 1) * 1 ≤ ((D : ℤ) + 1) * (φ₀ g' - φ₀ g₁) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have h2 : φ₀ g₁ * N₀ + ψ g - B ≤ (D : ℤ) := by rw [hD]; exact Int.le_natAbs
    nlinarith

end Free

section Equality

variable [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] [AddCommGroup R]
  {U : Set (L →+ ℤ)} {f f' : L → R}

/-- A series which is finite below on a non-empty open cone and pushes forward to zero along
every level of the cone is zero. -/
theorem eq_zero_of_forall_mapSeries_eq_zero (hU : IsOpenCone U) (hne : U.Nonempty)
    (hf : ∀ φ ∈ U, IsFiniteBelow φ f) (h : ∀ φ ∈ U, mapSeries φ f = 0) : f = 0 := by
  funext g₀
  by_contra hg₀
  obtain ⟨φ₀, hφ₀⟩ := hne
  obtain ⟨φ, hφ, g, hg, huniq⟩ := exists_unique_least_term hU hf hφ₀ hg₀
  refine hg ?_
  rw [← mapSeries_eq_apply (π := φ) (f := f) (a₀ := g) fun a ha hag => ?_, h φ hφ, Pi.zero_apply]
  by_contra hne'
  exact (huniq a ha hne').ne hag.symm

/-- **Series on an open cone are determined by their rank one images**: two series which are
finite below on a non-empty open cone and have the same push-forward along each of its levels
are equal. -/
theorem eq_of_forall_mapSeries_eq (hU : IsOpenCone U) (hne : U.Nonempty)
    (hf : ∀ φ ∈ U, IsFiniteBelow φ f) (hf' : ∀ φ ∈ U, IsFiniteBelow φ f')
    (h : ∀ φ ∈ U, mapSeries φ f = mapSeries φ f') : f = f' := by
  refine sub_eq_zero.1 (eq_zero_of_forall_mapSeries_eq_zero hU hne
    (fun φ hφ => (hf φ hφ).sub (hf' φ hφ)) fun φ hφ => ?_)
  rw [mapSeries_sub (fun b => (hf φ hφ).finite_fibre_of_factor (ψ := id) b)
    (fun b => (hf' φ hφ).finite_fibre_of_factor (ψ := id) b), h φ hφ, sub_self]

/-- The version with torsion: series on `L × T` are determined by their push-forwards to
`ℤ × T` along the levels of an open cone. -/
theorem eq_of_forall_mapSeries_prodMap_eq (hU : IsOpenCone U) (hne : U.Nonempty)
    {F F' : L × T → R} (hF : ∀ φ ∈ U, IsFiniteBelow (fun x => φ x.1) F)
    (hF' : ∀ φ ∈ U, IsFiniteBelow (fun x => φ x.1) F')
    (h : ∀ φ ∈ U, mapSeries (Prod.map φ id) F = mapSeries (Prod.map φ id) F') : F = F' := by
  classical
  funext ⟨l, t⟩
  have hinj : Function.Injective fun l : L => (l, t) := fun _ _ h => (Prod.mk.inj h).1
  refine congrFun (eq_of_forall_mapSeries_eq hU hne (f := fun l => F (l, t))
    (f' := fun l => F' (l, t)) (fun φ hφ => (hF φ hφ).comp_injective hinj)
    (fun φ hφ => (hF' φ hφ).comp_injective hinj) fun φ hφ => funext fun k => ?_) l
  have key : ∀ G : L × T → R, IsFiniteBelow (fun x => φ x.1) G →
      mapSeries φ (fun l => G (l, t)) k = mapSeries (Prod.map φ id) G (k, t) := by
    intro G hG
    have hfin := (hG.comp_injective hinj).finite_fibre_of_factor (π := φ) (ψ := id) k
    rw [mapSeries_eq_sum hfin.toFinset (fun a ha hk => hfin.mem_toFinset.2 ⟨ha, hk⟩)
        (fun a ha => (hfin.mem_toFinset.1 ha).2),
      mapSeries_eq_sum (hfin.toFinset.image fun l => (l, t)) ?_ ?_,
      Finset.sum_image fun _ _ _ _ h => hinj h]
    · rintro ⟨a, s⟩ ha hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      exact Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨ha, rfl⟩)
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact Prod.ext (hfin.mem_toFinset.1 ha).2 rfl
  rw [key F (hF φ hφ), key F' (hF' φ hφ), h φ hφ]

end Equality

end GroupRing
