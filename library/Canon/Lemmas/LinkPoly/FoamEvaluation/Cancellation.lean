/-
Natural cancellation in complexes indexed by outer and local states.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-!
# Natural cancellation

A family of local complexes over outer states has maps between the local chains of two outer
states, the steps.  Natural maps and homotopies between two families, those commuting with the
steps, give maps and homotopies of the total complexes, whose differential is the signed local one
plus the steps.  So a natural Gaussian elimination needs no correction terms.

* `GlFoam.StateFamily.IsNaturalMap`: natural maps of a degree, closed under the usual operations.
* `GlFoam.StateFamily.Equivalent`: homotopy equivalence by natural maps.
* `GlFoam.StateFamily.equivalent_of_contraction`: cancellation of a natural contraction.
* `GlFoam.StateFamily.Equivalent.exists_total`: the maps of the total complexes.
-/

namespace GlFoam

section Homogeneous

variable {k R : Type} [CommRing k] [CommRing R] {ι κ τ : Type} [DecidableEq ι] [DecidableEq κ]
  {M : ι → Type} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)] [∀ x, Module k (M x)]
  {M' : κ → Type} [∀ x, AddCommGroup (M' x)] [∀ x, Module R (M' x)] [∀ x, Module k (M' x)]
  {M'' : τ → Type} [∀ x, AddCommGroup (M'' x)] [∀ x, Module R (M'' x)] [∀ x, Module k (M'' x)]
  {deg : ι → ℤ} {deg' : κ → ℤ} {deg'' : τ → ℤ} {P : ∀ x, ℤ → Submodule k (M x)}
  {P' : ∀ x, ℤ → Submodule k (M' x)} {P'' : ∀ x, ℤ → Submodule k (M'' x)}

/-- The components of `f` between indices whose degrees do not differ by `n` vanish, and every
component sends parts into parts. -/
def IsHomogeneousMap (deg : ι → ℤ) (deg' : κ → ℤ) (P : ∀ x, ℤ → Submodule k (M x))
    (P' : ∀ x, ℤ → Submodule k (M' x)) (n : ℤ) (f : (∀ x, M x) →ₗ[R] ∀ y, M' y) : Prop :=
  ∀ x y (a : M x), (deg' y ≠ deg x + n → f (Pi.single x a) y = 0) ∧
    ∀ j, a ∈ P x j → f (Pi.single x a) y ∈ P' y j

namespace IsHomogeneousMap

variable {n m l : ℤ} {f g : (∀ x, M x) →ₗ[R] ∀ y, M' y}

omit [DecidableEq κ] in
/-- The zero map is homogeneous of every degree. -/
theorem zero : IsHomogeneousMap deg deg' P P' n (0 : (∀ x, M x) →ₗ[R] ∀ y, M' y) :=
  fun _ _ _ => ⟨fun _ => rfl, fun _ _ => Submodule.zero_mem _⟩

/-- The identity is homogeneous of degree zero. -/
theorem id : IsHomogeneousMap deg deg P P 0 (LinearMap.id : (∀ x, M x) →ₗ[R] ∀ x, M x) := by
  intro x y a
  by_cases h : y = x
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

omit [DecidableEq κ] in
/-- A sum of homogeneous maps of one degree is homogeneous. -/
theorem add (hf : IsHomogeneousMap deg deg' P P' n f) (hg : IsHomogeneousMap deg deg' P P' n g) :
    IsHomogeneousMap deg deg' P P' n (f + g) := fun x y a => by
  refine ⟨fun h => ?_, fun j hj => ?_⟩
  · simp [(hf x y a).1 h, (hg x y a).1 h]
  · exact Submodule.add_mem _ ((hf x y a).2 j hj) ((hg x y a).2 j hj)

omit [DecidableEq κ] in
/-- An integer multiple of a homogeneous map is homogeneous. -/
theorem zsmul (c : ℤ) (hf : IsHomogeneousMap deg deg' P P' n f) :
    IsHomogeneousMap deg deg' P P' n (c • f) := fun x y a => by
  refine ⟨fun h => ?_, fun j hj => ?_⟩
  · simp [(hf x y a).1 h]
  · exact zsmul_mem ((hf x y a).2 j hj) c

/-- A composite of homogeneous maps has the sum of the degrees. -/
theorem comp [Fintype κ] {g : (∀ y, M' y) →ₗ[R] ∀ z, M'' z}
    (hf : IsHomogeneousMap deg deg' P P' n f) (hg : IsHomogeneousMap deg' deg'' P' P'' m g)
    (h : n + m = l) : IsHomogeneousMap deg deg'' P P'' l (g.comp f) := by
  intro x z a
  have e : g (f (Pi.single x a)) z = ∑ y, g (Pi.single y (f (Pi.single x a) y)) z := by
    conv_lhs => rw [← Finset.univ_sum_single (f (Pi.single x a)), map_sum, Finset.sum_apply]
  refine ⟨fun hz => ?_, fun j hj => ?_⟩ <;> rw [LinearMap.comp_apply, e]
  · refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : deg' y = deg x + n
    · exact (hg y z _).1 (by omega)
    · simp [(hf x y a).1 hy]
  · exact Submodule.sum_mem _ fun y _ => (hg y z _).2 j ((hf x y a).2 j hj)

end IsHomogeneousMap

end Homogeneous

/-- Local complexes over outer states: the degree of a local index, the parts of a second degree,
the steps between outer states and the local differentials. -/
structure StateFamily (k R : Type) [CommRing k] [CommRing R] {O Λ : Type} (M : O → Λ → Type)
    [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)] where
  /-- The degree of a local index. -/
  deg : Λ → ℤ
  /-- The parts of a second degree. -/
  part : ∀ o l, ℤ → Submodule k (M o l)
  /-- The steps between outer states. -/
  step : ∀ o o', (∀ l, M o l) →ₗ[R] ∀ l, M o' l
  /-- The differential over an outer state. -/
  diff : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l

namespace StateFamily

variable {k R : Type} [CommRing k] [CommRing R] {O Λ Λ' Λ'' : Type}
  {M : O → Λ → Type} [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)]
  [∀ o l, Module k (M o l)]
  {M' : O → Λ' → Type} [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)]
  [∀ o l, Module k (M' o l)]
  {M'' : O → Λ'' → Type} [∀ o l, AddCommGroup (M'' o l)] [∀ o l, Module R (M'' o l)]
  [∀ o l, Module k (M'' o l)]
  [DecidableEq Λ] [DecidableEq Λ'] [DecidableEq Λ'']

/-- A family of maps of degree `n` that keeps the parts and commutes with the steps. -/
def IsNaturalMap (F : StateFamily k R M) (F' : StateFamily k R M') (n : ℤ)
    (f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l) : Prop :=
  (∀ o, IsHomogeneousMap F.deg F'.deg (F.part o) (F'.part o) n (f o)) ∧
    ∀ o o' a, f o' (F.step o o' a) = F'.step o o' (f o a)

/-- The local differentials are natural of degree one and square to zero. -/
def IsNaturalComplex (F : StateFamily k R M) : Prop :=
  IsNaturalMap F F 1 F.diff ∧ ∀ o a, F.diff o (F.diff o a) = 0

/-- Families related by natural maps of degree zero in both directions that commute with the
local differentials and are inverse up to natural homotopies. -/
def Equivalent (F : StateFamily k R M) (F' : StateFamily k R M') : Prop :=
  ∃ (f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l) (g : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l)
    (u : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l) (v : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M' o l),
    (IsNaturalMap F F' 0 f ∧ IsNaturalMap F' F 0 g ∧ IsNaturalMap F F (-1) u ∧
      IsNaturalMap F' F' (-1) v) ∧
    ((∀ o a, f o (F.diff o a) = F'.diff o (f o a)) ∧
      ∀ o a, g o (F'.diff o a) = F.diff o (g o a)) ∧
    (∀ o a, g o (f o a) = a + F.diff o (u o a) + u o (F.diff o a)) ∧
      ∀ o a, f o (g o a) = a + F'.diff o (v o a) + v o (F'.diff o a)

variable {F : StateFamily k R M} {F' : StateFamily k R M'} {F'' : StateFamily k R M''}

namespace IsNaturalMap

variable {n m l : ℤ} {f g : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l}

omit [DecidableEq Λ'] in
/-- The zero family is natural. -/
theorem zero : IsNaturalMap F F' n fun _ => 0 :=
  ⟨fun _ => .zero, fun o o' a => by simp⟩

/-- The identity family is natural. -/
theorem id : IsNaturalMap F F 0 fun _ => LinearMap.id :=
  ⟨fun _ => .id, fun _ _ _ => rfl⟩

omit [DecidableEq Λ'] in
/-- A sum of natural families is natural. -/
theorem add (hf : IsNaturalMap F F' n f) (hg : IsNaturalMap F F' n g) :
    IsNaturalMap F F' n fun o => f o + g o :=
  ⟨fun o => (hf.1 o).add (hg.1 o), fun o o' a => by simp [hf.2 o o', hg.2 o o']⟩

omit [DecidableEq Λ'] in
/-- The negative of a natural family is natural. -/
theorem neg (hf : IsNaturalMap F F' n f) : IsNaturalMap F F' n fun o => -f o :=
  ⟨fun o => by simpa using (hf.1 o).zsmul (-1), fun o o' a => by simp [hf.2 o o']⟩

omit [DecidableEq Λ'] in
/-- A difference of natural families is natural. -/
theorem sub (hf : IsNaturalMap F F' n f) (hg : IsNaturalMap F F' n g) :
    IsNaturalMap F F' n fun o => f o - g o := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

omit [DecidableEq Λ''] in
/-- A composite of natural families is natural. -/
theorem comp [Fintype Λ'] {g : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M'' o l}
    (hf : IsNaturalMap F F' n f) (hg : IsNaturalMap F' F'' m g) (h : n + m = l) :
    IsNaturalMap F F'' l fun o => (g o).comp (f o) :=
  ⟨fun o => (hf.1 o).comp (hg.1 o) h, fun o o' a => by simp [hf.2 o o', hg.2 o o']⟩

end IsNaturalMap

namespace Equivalent

/-- Equivalence of families is symmetric. -/
theorem symm (h : Equivalent F F') : Equivalent F' F :=
  let ⟨f, g, u, v, ⟨hf, hg, hu, hv⟩, ⟨cf, cg⟩, hgf, hfg⟩ := h
  ⟨g, f, v, u, ⟨hg, hf, hv, hu⟩, ⟨cg, cf⟩, hfg, hgf⟩

/-- The homotopies of a composite are `u + g u' f` and `v' + f' v g'`. -/
theorem trans [Fintype Λ] [Fintype Λ'] [Fintype Λ''] (h : Equivalent F F')
    (h' : Equivalent F' F'') : Equivalent F F'' := by
  obtain ⟨f, g, u, v, ⟨hf, hg, hu, hv⟩, ⟨cf, cg⟩, hgf, hfg⟩ := h
  obtain ⟨f', g', u', v', ⟨hf', hg', hu', hv'⟩, ⟨cf', cg'⟩, hgf', hfg'⟩ := h'
  refine ⟨fun o => (f' o).comp (f o), fun o => (g o).comp (g' o),
    fun o => u o + (g o).comp ((u' o).comp (f o)),
    fun o => v' o + (f' o).comp ((v o).comp (g' o)),
    ⟨hf.comp hf' (add_zero 0), hg'.comp hg (add_zero 0),
      hu.add ((hf.comp hu' (zero_add _)).comp hg (add_zero _)),
      hv'.add ((hg'.comp hv (zero_add _)).comp hf' (add_zero _))⟩,
    ⟨fun o a => ?_, fun o a => ?_⟩, fun o a => ?_, fun o a => ?_⟩ <;>
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
  · rw [cf, cf']
  · rw [cg', cg]
  · rw [hgf' o, map_add, map_add, hgf o, cg o, ← cf o, map_add]
    abel
  · rw [hfg o, map_add, map_add, hfg' o, cf' o, ← cg' o, map_add]
    abel

end Equivalent

/-- **Cancellation of a contraction.**  Let `u` be a natural map of degree `-1` with `u u = 0` and
`u δ u = u`, and let natural `i`, `r` exhibit `M'` as the image of the projection
`p = 1 - δ u - u δ`.  Then the family is equivalent to `M'` with the differential
`r δ i - r δ u δ i`, which is again a natural complex. -/
theorem equivalent_of_contraction [Fintype Λ] [Fintype Λ'] (hF : F.IsNaturalComplex)
    (u : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l) (i : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l)
    (r : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l)
    (hu : IsNaturalMap F F (-1) u) (hi : IsNaturalMap F' F 0 i) (hr : IsNaturalMap F F' 0 r)
    (uu : ∀ o a, u o (u o a) = 0) (udu : ∀ o a, u o (F.diff o (u o a)) = u o a)
    (ui : ∀ o a, u o (i o a) = 0) (ru : ∀ o a, r o (u o a) = 0) (ri : ∀ o a, r o (i o a) = a)
    (hp : ∀ o (p : (∀ l, M o l) →ₗ[R] ∀ l, M o l),
      p = LinearMap.id - (F.diff o).comp (u o) - (u o).comp (F.diff o) →
      ∀ a, p (i o (r o (p a))) = p a)
    (hd : ∀ o a, F'.diff o a =
      r o (F.diff o (i o a)) - r o (F.diff o (u o (F.diff o (i o a))))) :
    Equivalent F F' ∧ F'.IsNaturalComplex := by
  obtain ⟨hδ, dd⟩ := hF
  let p : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l := fun o =>
    LinearMap.id - (F.diff o).comp (u o) - (u o).comp (F.diff o)
  have pap : ∀ o a, p o a = a - F.diff o (u o a) - u o (F.diff o a) := fun o a => rfl
  have pd : ∀ o a, p o (F.diff o a) = F.diff o (p o a) := fun o a => by
    simp [pap, dd, map_sub]
  have pp : ∀ o a, p o (p o a) = p o a := fun o a => by
    simp only [pap, map_sub, dd, udu, uu, map_zero]
    abel
  have rpi : ∀ o a, r o (p o (i o a)) = a := fun o a => by
    simp [pap, ui, ru, ri]
  have ipr : ∀ o a, p o (i o (r o (p o a))) = p o a := fun o a => hp o (p o) rfl a
  have nat_p : IsNaturalMap F F 0 p :=
    (IsNaturalMap.id.sub (hu.comp hδ (by ring))).sub (hδ.comp hu (by ring))
  have nat_f : IsNaturalMap F F' 0 fun o => (r o).comp (p o) := nat_p.comp hr (add_zero 0)
  have nat_g : IsNaturalMap F' F 0 fun o => (p o).comp (i o) := hi.comp nat_p (add_zero 0)
  have hd' : ∀ o a, F'.diff o a = r o (p o (F.diff o (p o (i o a)))) := fun o a => by
    rw [← pd, pp]
    simp [hd, pap, map_sub, dd]
  have cg : ∀ o a, p o (i o (F'.diff o a)) = F.diff o (p o (i o a)) := fun o a => by
    rw [hd', ipr, pd, pp]
  have cf : ∀ o a, r o (p o (F.diff o a)) = F'.diff o (r o (p o a)) := fun o a => by
    rw [hd', ipr, pd o a]
    rw [pd, pp]
  refine ⟨⟨fun o => (r o).comp (p o), fun o => (p o).comp (i o), fun o => -u o, fun _ => 0,
    ⟨nat_f, nat_g, hu.neg, .zero⟩, ⟨cf, cg⟩, fun o a => ?_, fun o a => ?_⟩, ⟨?_, ?_⟩⟩
  · show p o (i o (r o (p o a))) = _
    rw [ipr, pap]
    simp only [LinearMap.neg_apply, map_neg]
    abel
  · simp [pp, rpi]
  · have h : IsNaturalMap F' F' 1 fun o =>
        ((r o).comp (p o)).comp ((F.diff o).comp ((p o).comp (i o))) :=
      (nat_g.comp hδ (zero_add 1)).comp nat_f (add_zero 1)
    have e : F'.diff = fun o => ((r o).comp (p o)).comp ((F.diff o).comp ((p o).comp (i o))) :=
      funext fun o => LinearMap.ext (hd' o)
    rwa [e]
  · intro o a
    rw [hd' o (F'.diff o a), cg, dd, map_zero, map_zero]

section Total

variable [Fintype O]

/-- The maps of a family, applied over each outer state. -/
def diagMap (f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l) :
    (∀ x : O × Λ, M x.1 x.2) →ₗ[R] ∀ x : O × Λ', M' x.1 x.2 where
  toFun a x := f x.1 (fun l => a (x.1, l)) x.2
  map_add' a _ := funext fun x => congrFun ((f x.1).map_add (fun l => a (x.1, l)) _) x.2
  map_smul' c a := funext fun x => congrFun ((f x.1).map_smul c fun l => a (x.1, l)) x.2

/-- The differential of the total complex: the local ones with the signs `s` and the steps. -/
def totalDiff (F : StateFamily k R M) (s : O → ℤ) :
    (∀ x : O × Λ, M x.1 x.2) →ₗ[R] ∀ x : O × Λ, M x.1 x.2 where
  toFun a x := s x.1 • F.diff x.1 (fun l => a (x.1, l)) x.2 +
    ∑ o, F.step o x.1 (fun l => a (o, l)) x.2
  map_add' a b := funext fun x => by
    simp only [Pi.add_apply]
    simp only [← Pi.add_def (fun l => a (_, l)), map_add, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' c a := funext fun x => by
    simp only [Pi.smul_apply]
    simp only [← Pi.smul_def c (fun l => a (_, l)), map_smul, Pi.smul_apply, RingHom.id_apply,
      smul_comm (s x.1) c, Finset.smul_sum, smul_add]

omit [Fintype O] [DecidableEq Λ'] in
/-- A natural map of degree `n` gives one of the total chains, the degree of a pair being a sum. -/
theorem IsNaturalMap.isHomogeneousMap_diagMap [DecidableEq O] {n : ℤ}
    {f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l} (hf : IsNaturalMap F F' n f) (degO : O → ℤ) :
    IsHomogeneousMap (fun x : O × Λ => degO x.1 + F.deg x.2)
      (fun x : O × Λ' => degO x.1 + F'.deg x.2) (fun x => F.part x.1 x.2)
      (fun x => F'.part x.1 x.2) n (diagMap f) := by
  rintro ⟨o, l⟩ ⟨o', l'⟩ a
  have key : diagMap f (Pi.single (M := fun x : O × Λ => M x.1 x.2) (o, l) a) (o', l') =
      f o' (fun m => Pi.single (M := fun x : O × Λ => M x.1 x.2) (o, l) a (o', m)) l' := rfl
  rw [key]
  by_cases ho : o' = o
  · subst ho
    have e : (fun m => Pi.single (M := fun x : O × Λ => M x.1 x.2) (o', l) a (o', m)) =
        Pi.single l a := funext fun m => by
      by_cases hm : m = l
      · subst hm; simp
      · simp [hm]
    rw [e]
    exact ⟨fun h => (hf.1 o' l l' a).1 fun h' => h (by simp [h', add_assoc]),
      fun j hj => (hf.1 o' l l' a).2 j hj⟩
  · have e : (fun m => Pi.single (M := fun x : O × Λ => M x.1 x.2) (o, l) a (o', m)) =
        0 := funext fun m => by simp [ho]
    rw [e, map_zero]
    exact ⟨fun _ => rfl, fun _ _ => Submodule.zero_mem _⟩

/-- **Totalisation.**  If the sign changes along every step, equivalent families have total
complexes with maps and homotopies of the same kind. -/
theorem Equivalent.exists_total [DecidableEq O] (h : Equivalent F F') (degO : O → ℤ) (s : O → ℤ)
    (hs : ∀ o, s o * s o = 1)
    (hstep : ∀ o o', s o' = -s o ∨ F.step o o' = 0)
    (hstep' : ∀ o o', s o' = -s o ∨ F'.step o o' = 0) :
    ∃ (f : (∀ x : O × Λ, M x.1 x.2) →ₗ[R] ∀ x : O × Λ', M' x.1 x.2)
      (g : (∀ x : O × Λ', M' x.1 x.2) →ₗ[R] ∀ x : O × Λ, M x.1 x.2)
      (u : (∀ x : O × Λ, M x.1 x.2) →ₗ[R] ∀ x : O × Λ, M x.1 x.2)
      (v : (∀ x : O × Λ', M' x.1 x.2) →ₗ[R] ∀ x : O × Λ', M' x.1 x.2),
      let deg := fun x : O × Λ => degO x.1 + F.deg x.2
      let deg' := fun x : O × Λ' => degO x.1 + F'.deg x.2
      let P := fun x : O × Λ => F.part x.1 x.2
      let P' := fun x : O × Λ' => F'.part x.1 x.2
      (IsHomogeneousMap deg deg' P P' 0 f ∧ IsHomogeneousMap deg' deg P' P 0 g ∧
        IsHomogeneousMap deg deg P P (-1) u ∧ IsHomogeneousMap deg' deg' P' P' (-1) v) ∧
      ((∀ a, f (F.totalDiff s a) = F'.totalDiff s (f a)) ∧
        ∀ a, g (F'.totalDiff s a) = F.totalDiff s (g a)) ∧
      (∀ a, g (f a) = a + F.totalDiff s (u a) + u (F.totalDiff s a)) ∧
        ∀ a, f (g a) = a + F'.totalDiff s (v a) + v (F'.totalDiff s a) := by
  by_contra hgoal
  obtain ⟨f, g, u, v, ⟨hf, hg, hu, hv⟩, ⟨cf, cg⟩, hgf, hfg⟩ := h
  have smul_natural : ∀ {Λ₁ : Type} {M₁ : O → Λ₁ → Type} [∀ o l, AddCommGroup (M₁ o l)]
      [∀ o l, Module R (M₁ o l)] [∀ o l, Module k (M₁ o l)] [DecidableEq Λ₁]
      (G : StateFamily k R M₁) {w : ∀ o, (∀ l, M₁ o l) →ₗ[R] ∀ l, M₁ o l}
      (_ : IsNaturalMap G G (-1) w),
      IsHomogeneousMap (fun x : O × Λ₁ => degO x.1 + G.deg x.2)
        (fun x : O × Λ₁ => degO x.1 + G.deg x.2) (fun x => G.part x.1 x.2)
        (fun x => G.part x.1 x.2) (-1) (diagMap fun o => s o • w o) := by
    intro Λ₁ M₁ _ _ _ _ G w hw
    have h' := hw.isHomogeneousMap_diagMap degO
    intro x y a
    refine ⟨fun hne => ?_, fun j hj => ?_⟩
    · exact (congrArg (s y.1 • ·) ((h' x y a).1 hne)).trans (smul_zero _)
    · exact zsmul_mem ((h' x y a).2 j hj) (s y.1)
  have comm : ∀ {Λ₁ Λ₂ : Type} {M₁ : O → Λ₁ → Type} [∀ o l, AddCommGroup (M₁ o l)]
      [∀ o l, Module R (M₁ o l)] [∀ o l, Module k (M₁ o l)] {M₂ : O → Λ₂ → Type}
      [∀ o l, AddCommGroup (M₂ o l)] [∀ o l, Module R (M₂ o l)] [∀ o l, Module k (M₂ o l)]
      (G : StateFamily k R M₁) (G' : StateFamily k R M₂)
      (w : ∀ o, (∀ l, M₁ o l) →ₗ[R] ∀ l, M₂ o l)
      (_ : ∀ o o' a, w o' (G.step o o' a) = G'.step o o' (w o a))
      (_ : ∀ o a, w o (G.diff o a) = G'.diff o (w o a)) (a : ∀ x : O × Λ₁, M₁ x.1 x.2),
      diagMap w (G.totalDiff s a) = G'.totalDiff s (diagMap w a) := by
    intro Λ₁ Λ₂ M₁ _ _ _ M₂ _ _ _ G G' w hw cw a
    funext x
    have e : (fun l => G.totalDiff s a (x.1, l)) = s x.1 • G.diff x.1 (fun l => a (x.1, l)) +
        ∑ o, G.step o x.1 (fun l => a (o, l)) := funext fun l => by
      simp [totalDiff, Finset.sum_apply]
    show w x.1 (fun l => G.totalDiff s a (x.1, l)) x.2 = _
    rw [e, map_add, map_zsmul, map_sum, cw]
    simp only [hw, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
    rfl
  have homotopy : ∀ {Λ₁ : Type} {M₁ : O → Λ₁ → Type} [∀ o l, AddCommGroup (M₁ o l)]
      [∀ o l, Module R (M₁ o l)] [∀ o l, Module k (M₁ o l)]
      (G : StateFamily k R M₁) (_ : ∀ o o', s o' = -s o ∨ G.step o o' = 0)
      (w : ∀ o, (∀ l, M₁ o l) →ₗ[R] ∀ l, M₁ o l)
      (_ : ∀ o o' a, w o' (G.step o o' a) = G.step o o' (w o a))
      (a : ∀ x : O × Λ₁, M₁ x.1 x.2) (x : O × Λ₁),
      G.totalDiff s (diagMap (fun o => s o • w o) a) x +
          diagMap (fun o => s o • w o) (G.totalDiff s a) x =
        (G.diff x.1 (w x.1 fun l => a (x.1, l)) + w x.1 (G.diff x.1 fun l => a (x.1, l))) x.2 := by
    intro Λ₁ M₁ _ _ _ G hG w hw a x
    have e : (fun l => G.totalDiff s a (x.1, l)) = s x.1 • G.diff x.1 (fun l => a (x.1, l)) +
        ∑ o, G.step o x.1 (fun l => a (o, l)) := funext fun l => by
      simp [totalDiff, Finset.sum_apply]
    have hz : ∀ o, s o • G.step o x.1 (w o fun l => a (o, l)) +
        s x.1 • w x.1 (G.step o x.1 fun l => a (o, l)) = 0 := fun o => by
      rcases hG o x.1 with h | h
      · rw [hw, h, neg_smul, add_neg_cancel]
      · simp [h]
    have e' : ∀ o, (fun l => diagMap (fun o => s o • w o) a (o, l)) =
        s o • w o fun l => a (o, l) := fun o => rfl
    show s x.1 • G.diff x.1 (fun l => diagMap (fun o => s o • w o) a (x.1, l)) x.2 +
        (∑ o, G.step o x.1 (fun l => diagMap (fun o => s o • w o) a (o, l)) x.2) +
      (s x.1 • w x.1) (fun l => G.totalDiff s a (x.1, l)) x.2 = _
    simp only [e', e, map_zsmul, LinearMap.smul_apply, map_add, map_sum, Pi.smul_apply, smul_smul,
      hs, one_smul, Pi.add_apply, Finset.sum_apply]
    have hsum : (∑ o, s o • G.step o x.1 (w o fun l => a (o, l)) x.2) +
        ∑ o, s x.1 • w x.1 (G.step o x.1 fun l => a (o, l)) x.2 = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun o _ => congrFun (hz o) x.2
    rw [add_add_add_comm, hsum, add_zero]
  refine hgoal ⟨diagMap f, diagMap g, diagMap fun o => s o • u o, diagMap fun o => s o • v o,
    ⟨hf.isHomogeneousMap_diagMap degO, hg.isHomogeneousMap_diagMap degO, smul_natural F hu,
      smul_natural F' hv⟩,
    ⟨comm F F' f hf.2 cf, comm F' F g hg.2 cg⟩, fun a => funext fun x => ?_,
    fun a => funext fun x => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, add_assoc, homotopy F hstep u hu.2 a x]
    show g x.1 (f x.1 fun l => a (x.1, l)) x.2 = _
    rw [hgf, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    abel
  · rw [Pi.add_apply, Pi.add_apply, add_assoc, homotopy F' hstep' v hv.2 a x]
    show f x.1 (g x.1 fun l => a (x.1, l)) x.2 = _
    rw [hfg, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    abel

end Total

end StateFamily

end GlFoam
