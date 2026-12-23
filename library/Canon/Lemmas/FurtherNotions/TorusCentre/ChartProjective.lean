/-
Bundles on a projective scheme over a local ring that are locally free at the special fibre.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.DualLattice
import Canon.Lemmas.FurtherNotions.TorusCentre.SpecialFibre
import Canon.Lemmas.StatementNotions.GenusOne.ChartHoms
import Mathlib.Algebra.Module.Projective

/-!
# Bundles that are locally free at the special fibre

## Main result

* `FurtherNotions.TorusCentre.projective_of_special_fibre`: a coherent sheaf on a projective scheme over
  a local ring, given by lattices on the charts, is a vector bundle, if it is locally free at the
  closed points of the special fibre.
-/

universe u

open Module
open StatementNotions.GenusOne (IsChartFamily chartRing)

namespace FurtherNotions.TorusCentre

section

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] {O : Subalgebra R K}
  [AddCommGroup V] [Module K V]

/-- The endomorphisms of a lattice that factor through a finite free module. -/
def rankOneSpan (C : Submodule O V) : Submodule O (End K V) :=
  Submodule.span O {g | ∃ (l : Dual K V) (e : V), (∀ v ∈ C, l v ∈ O) ∧ e ∈ C ∧ l.smulRight e = g}

/-- **Dual bases**: a lattice is projective, if its identity factors through a free module. -/
theorem projective_of_one_mem_rankOneSpan {C : Submodule O V} (h : 1 ∈ rankOneSpan C) :
    Projective O C := by
  obtain ⟨n, a, g, hg⟩ := Submodule.mem_span_set'.1 h
  choose l e hl he hle using fun j => (g j).2
  let f : C →ₗ[O] Fin n → O :=
    { toFun v j := ⟨l j v, hl j v v.2⟩
      map_add' v w := by ext; simp
      map_smul' a v := by
        ext j
        exact (l j).map_smul_of_tower a (v : V) }
  let g' : (Fin n → O) →ₗ[O] C := ∑ j, (LinearMap.proj j).smulRight (a j • ⟨e j, he j⟩)
  refine Projective.of_split f g' (LinearMap.ext fun v => Subtype.ext ?_)
  refine Eq.trans ?_ (LinearMap.congr_fun hg (v : V))
  simp only [LinearMap.comp_apply, g', LinearMap.sum_apply, Submodule.coe_sum, f, ← hle]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end

variable {R K V : Type u} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [AddCommGroup V]
  [Module R V] [Module K V] [IsScalarTower R K V] {ι : Type} [Finite ι] {x : ι → K}
  {C : ∀ i, Submodule (chartRing R x i) V}

/-- **Bundles that are locally free at the special fibre** are locally free. -/
theorem projective_of_special_fibre (hC : IsChartFamily x fun i => (C i).restrictScalars R)
    (hfg : ∀ i, (C i).FG) (h : ∀ i (z : Ideal (chartRing R x i)), z.IsMaximal →
      z.comap (algebraMap R (chartRing R x i)) = IsLocalRing.maximalIdeal R →
      ∃ (n : ℕ) (b : Basis (Fin n) K V), ∃ u ∉ z, (∀ k, b k ∈ C i) ∧
        ∀ v ∈ C i, ∀ k, (u : K) * b.repr v k ∈ chartRing R x i) (i : ι) :
    Projective (chartRing R x i) (C i) := by
  have hdiv (i j : ι) : x i / x j ∈ chartRing R x j := Algebra.subset_adjoin ⟨i, rfl⟩
  have hO : IsChartFamily x fun i => (1 : Submodule (chartRing R x i) K).restrictScalars R :=
    { ne_zero := hC.ne_zero
      smul_mem := fun i j w hw => (1 : Submodule (chartRing R x i) K).smul_mem ⟨_, hdiv j i⟩ hw
      exists_smul_mem := fun i j w hw => by
        obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hw
        obtain ⟨k, hk⟩ := exists_pow_mul_mem_chartRing hC.ne_zero a.2 j
        exact ⟨k, Submodule.mem_one.2 ⟨⟨_, hk k le_rfl⟩, rfl⟩⟩ }
  have hglue (i j : ι) (g) (hg : g ∈ rankOneSpan (C i)) :
      ∃ k : ℕ, ∀ n ≥ k, (x i / x j) ^ n • g ∈ rankOneSpan (C j) := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨l, e, hl, he, rfl⟩ := hg
      obtain ⟨k, hk⟩ := hC.exists_smul_mem i j e he
      obtain ⟨k', hk'⟩ := (hC.homLattice hfg hO).exists_smul_mem i j l fun v hv =>
        Submodule.mem_one.2 ⟨⟨_, hl v hv⟩, rfl⟩
      refine ⟨k + k', fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [pow_add, mul_smul]
      refine (rankOneSpan (C j)).smul_mem ⟨_, pow_mem (hdiv i j) n⟩ (Submodule.subset_span
        ⟨(x i / x j) ^ k' • l, (x i / x j) ^ k • e, fun v hv => ?_, hk, ?_⟩)
      · obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hk' v hv)
        exact ha ▸ a.2
      · ext v
        simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul, smul_eq_mul]
        rw [pow_add, mul_right_comm, mul_comm (_ ^ k)]
    | zero => exact ⟨0, fun n _ => by rw [smul_zero]; exact zero_mem _⟩
    | add g g' _ _ hg hg' =>
      obtain ⟨k, hk⟩ := hg
      obtain ⟨k', hk'⟩ := hg'
      exact ⟨max k k', fun n hn => by
        rw [smul_add]
        exact add_mem (hk n (le_of_max_le_left hn)) (hk' n (le_of_max_le_right hn))⟩
    | smul a g _ hg =>
      obtain ⟨k, hk⟩ := hg
      obtain ⟨l, hl⟩ := exists_pow_mul_mem_chartRing hC.ne_zero a.2 j
      refine ⟨k + l, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h1 := (rankOneSpan (C j)).smul_mem ⟨_, hl (l + n) (Nat.le_add_right l n)⟩ (hk k le_rfl)
      convert h1 using 1
      change _ • (a : K) • g = ((x i / x j) ^ (l + n) * (a : K)) • (x i / x j) ^ k • g
      rw [smul_smul, smul_smul, add_assoc, pow_add, mul_assoc, mul_comm]
  let I (i : ι) : Ideal (chartRing R x i) :=
    (rankOneSpan (C i)).comap (LinearMap.toSpanSingleton (chartRing R x i) (End K V) 1)
  have hI := forall_eq_top_of_special_fibre hC.ne_zero I (fun i j a ha => by
      obtain ⟨k, hk⟩ := hglue i j _ ha
      obtain ⟨l, hl⟩ := exists_pow_mul_mem_chartRing hC.ne_zero a.2 j
      refine ⟨max k l, ⟨_, hl _ (le_max_right k l)⟩, ?_, rfl⟩
      have h1 := hk _ (le_max_left k l)
      have h2 : (x i / x j) ^ max k l • (a : K) • (1 : End K V) ∈ rankOneSpan (C j) := h1
      rwa [smul_smul] at h2) (fun i z hz hzR hIz => by
      obtain ⟨n, b, u, hu, hb, hbu⟩ := h i z hz hzR
      refine hu (hIz ?_)
      have h1 : (u : K) • (1 : End K V) = ∑ k, ((u : K) • b.coord k).smulRight (b k) := by
        ext v
        rw [LinearMap.smul_apply, Module.End.one_apply, LinearMap.sum_apply]
        nth_rw 1 [← b.sum_repr v]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _
      have h2 : (u : K) • (1 : End K V) ∈ rankOneSpan (C i) := h1 ▸ sum_mem fun k _ =>
        Submodule.subset_span ⟨_, _, fun v hv => hbu v hv k, hb k, rfl⟩
      exact h2) i
  refine projective_of_one_mem_rankOneSpan ?_
  have h1 : (1 : chartRing R x i) ∈ I i := hI ▸ Submodule.mem_top
  simpa [I] using h1

end FurtherNotions.TorusCentre
