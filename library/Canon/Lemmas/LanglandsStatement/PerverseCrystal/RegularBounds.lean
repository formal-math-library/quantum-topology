import Canon.Lemmas.LanglandsTheory.PushAmplitude.CodimFibres
import Canon.Lemmas.RingTheory.RegularLocal.Syzygy

/-!
# Bounds over regular local rings

If a complex of free modules has no homology above `m` with coefficients in a regular local ring of
dimension `d`, then it has none above `m + d` with coefficients in any module over that ring.

## Main results

* `LanglandsTheory.ExactAbove.of_syzygiesFree`: modules whose syzygies are free from some step on.
* `LanglandsTheory.ExactAbove.of_isRegularLocalRing`: the bound over a regular local ring.
-/

universe u w

namespace LanglandsTheory

variable {A : Type u} [CommRing A] {ι : Type w} {c : ι → ι →₀ A} {deg : ι → ℤ} {m : ℤ}
  {N N₁ N₂ N₃ : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N₁]
  [Module A N₁] [AddCommGroup N₂] [Module A N₂] [AddCommGroup N₃] [Module A N₃]

/-- Exactness above a degree passes to finite powers. -/
theorem ExactAbove.pi {J : Type} [Finite J] (h : ExactAbove c deg m N) :
    ExactAbove c deg m (J → N) := by
  classical
  have := Fintype.ofFinite J
  intro n hn z hz hdz
  choose w hw hdw using fun j => h n hn (Finsupp.mapRange.linearMap (LinearMap.proj j) z)
    (mapRange_mem hz) (by rw [coeffDiff_mapRange, hdz, map_zero])
  refine ⟨∑ j, Finsupp.mapRange.linearMap (LinearMap.single A _ j) (w j),
    Submodule.sum_mem _ fun j _ => mapRange_mem (hw j), ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun j _ => (coeffDiff_mapRange _ _).trans (congrArg _ (hdw j))]
  ext i j
  simp

variable (hd : ∀ i, coeffDiff c A (c i) = 0) (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1)

include hd hdeg

/-- Exactness above a degree passes to quotients, one degree up. -/
theorem ExactAbove.quotient {f : N₁ →ₗ[A] N₂} {g : N₂ →ₗ[A] N₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (h₁ : ExactAbove c deg m N₁)
    (h₂ : ExactAbove c deg (m + 1) N₂) : ExactAbove c deg (m + 1) N₃ := by
  intro n hn z hz hdz
  obtain ⟨y, hy, rfl⟩ := exists_mapRange_eq g hz fun i => hg _
  rw [coeffDiff_mapRange] at hdz
  obtain ⟨x, hx, hxy⟩ := exists_mapRange_eq f (coeffDiff_mem hdeg hy) fun i =>
    (hfg _).1 (DFunLike.congr_fun hdz i)
  obtain ⟨u, hu, rfl⟩ := h₁ (n - 1) (by omega) x hx
    (Finsupp.mapRange_injective f (map_zero f) hf (by
      change Finsupp.mapRange.linearMap f _ = Finsupp.mapRange.linearMap f 0
      rw [← coeffDiff_mapRange, hxy, coeffDiff_coeffDiff hd, map_zero]))
  rw [sub_add_cancel] at hu
  obtain ⟨v, hv, hdv⟩ := h₂ n hn (y - Finsupp.mapRange.linearMap f u)
    (sub_mem hy (mapRange_mem hu)) (by rw [map_sub, coeffDiff_mapRange, hxy, sub_self])
  refine ⟨Finsupp.mapRange.linearMap g v, mapRange_mem hv, ?_⟩
  rw [coeffDiff_mapRange, hdv, map_sub, sub_eq_self]
  ext i
  exact hfg.apply_apply_eq_zero _

variable {R : Type u} [CommRing R] [Algebra A R] [Module R N] [IsScalarTower A R N]

/-- **Free syzygies bound exactness**: each step costs one degree. -/
theorem ExactAbove.of_syzygiesFree [IsNoetherianRing R] [Module.Finite R N] {j : ℕ}
    (hN : Module.SyzygiesFree R j N) (h : ExactAbove c deg m R) : ExactAbove c deg (m + j) N := by
  induction j generalizing N with
  | zero =>
    have : Module.Free R N := hN
    rw [Nat.cast_zero, add_zero]
    exact .of_linearEquiv (((Module.Free.chooseBasis R N).reindex
      (Finite.equivFin _)).equivFun.symm.restrictScalars A) h.pi
  | succ j ih =>
    obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' R N
    rw [Nat.cast_succ, ← add_assoc]
    exact .quotient hd hdeg (f := (LinearMap.ker π).subtype.restrictScalars A)
      (g := π.restrictScalars A) (Submodule.subtype_injective _) hπ
      (LinearMap.exact_subtype_ker_map π) (ih (hN r π hπ)) fun n hn => h.pi n (by omega)

/-- **Over a regular local ring** exactness above a degree passes to all modules, up by the
dimension. -/
theorem ExactAbove.of_isRegularLocalRing [IsRegularLocalRing R] {d : ℕ} (hR : ringKrullDim R = d)
    (h : ExactAbove c deg m R) : ExactAbove c deg (m + d) N := by
  intro n hn z hz hdz
  let N' : Submodule R N := Submodule.span R (z.frange : Set N)
  let i : N' →ₗ[A] N := N'.subtype.restrictScalars A
  have hi : Function.Injective i := Submodule.subtype_injective _
  obtain ⟨y, hy, hyz⟩ := exists_mapRange_eq i hz fun j => by
    by_cases hj : z j = 0
    · exact hj ▸ zero_mem _
    · exact ⟨⟨z j, Submodule.subset_span (Finsupp.mem_frange.2 ⟨hj, j, rfl⟩)⟩, rfl⟩
  rw [← hyz, coeffDiff_mapRange] at hdz
  have : Module.Finite R N' := .of_fg ⟨_, rfl⟩
  have hs : (IsLocalRing.maximalIdeal R).spanFinrank = d := by
    exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hR
  obtain ⟨w, hw, rfl⟩ := h.of_syzygiesFree hd hdeg (hs ▸ IsRegularLocalRing.syzygiesFree R N') n hn
    y hy (Finsupp.mapRange_injective i (map_zero i) hi (hdz.trans Finsupp.mapRange_zero.symm))
  exact ⟨_, mapRange_mem hw, (coeffDiff_mapRange _ _).trans hyz⟩

end LanglandsTheory
