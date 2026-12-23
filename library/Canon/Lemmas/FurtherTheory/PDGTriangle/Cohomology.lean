import Canon.Lemmas.PDG.Derived.QuasiIso
import Canon.Lemmas.PDG.Derived.Split
import Canon.Lemmas.PDG.PComplex

/-!
# Quasi-isomorphisms and the cohomologies of p-complexes

The slash cohomology `ker ∂^(j+1) / (im ∂^(p-1-j) + ker ∂^j)` and the backslash cohomology
`(im ∂^j ∩ ker ∂^(p-1-j)) / im ∂^(j+1)`, `j + 2 ≤ p`, of the p-complexes under p-DG modules.
A quasi-isomorphism is bijective on both over any ring of scalars, and over a field a morphism
that is bijective on either is a quasi-isomorphism
(`FurtherTheory.PDGTriangle.isQuasiIso_iff_bijective_slash`,
`FurtherTheory.PDGTriangle.isQuasiIso_iff_bijective_backslash`).
-/

noncomputable section

open CategoryTheory Finset DirectSum PDG

namespace FurtherTheory.PDGTriangle

universe u

variable {k : Type u}

section Ring

variable [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {M N P : Mod A}

/-- The vectors killed by `∂^(j+1)`. -/
def slashCycles (M : Mod A) (j : ℕ) : Submodule k M.carrier :=
  LinearMap.ker (M.d ^ (j + 1))

/-- Among the vectors killed by `∂^(j+1)`, those in `im ∂^(p-1-j) + ker ∂^j`. -/
def slashBoundaries (M : Mod A) (j : ℕ) : Submodule k (slashCycles M j) :=
  (LinearMap.range (M.d ^ (p - 1 - j)) ⊔ LinearMap.ker (M.d ^ j)).comap (slashCycles M j).subtype

/-- The slash cohomology in slash degree `j`. -/
abbrev Slash (M : Mod A) (j : ℕ) :=
  slashCycles M j ⧸ slashBoundaries M j

/-- The vectors in `im ∂^j` killed by `∂^(p-1-j)`. -/
def backslashCycles (M : Mod A) (j : ℕ) : Submodule k M.carrier :=
  LinearMap.range (M.d ^ j) ⊓ LinearMap.ker (M.d ^ (p - 1 - j))

/-- Among them, those in `im ∂^(j+1)`. -/
def backslashBoundaries (M : Mod A) (j : ℕ) : Submodule k (backslashCycles M j) :=
  (LinearMap.range (M.d ^ (j + 1))).comap (backslashCycles M j).subtype

/-- The backslash cohomology in backslash degree `j`. -/
abbrev Backslash (M : Mod A) (j : ℕ) :=
  backslashCycles M j ⧸ backslashBoundaries M j

variable (f : M.carrier →ₗ[k] N.carrier) (hf : ∀ m, f (M.d m) = N.d (f m))

include hf in
/-- A map that commutes with the differentials keeps the kernels of their powers. -/
theorem map_mem_ker {j : ℕ} {m : M.carrier} (hm : m ∈ LinearMap.ker (M.d ^ j)) :
    f m ∈ LinearMap.ker (N.d ^ j) := by
  rw [LinearMap.mem_ker] at hm ⊢
  rw [← Mod.map_d_pow hf, hm, map_zero]

include hf in
/-- A map that commutes with the differentials keeps the images of their powers. -/
theorem map_mem_range {j : ℕ} {m : M.carrier} (hm : m ∈ LinearMap.range (M.d ^ j)) :
    f m ∈ LinearMap.range (N.d ^ j) := by
  obtain ⟨w, rfl⟩ := hm
  exact ⟨f w, (Mod.map_d_pow hf j w).symm⟩

/-- The map on slash cycles. -/
def slashCyclesMap (j : ℕ) : slashCycles M j →ₗ[k] slashCycles N j :=
  f.restrict fun _ hm => map_mem_ker f hf hm

/-- The map on slash cohomology. -/
def slashMap (j : ℕ) : Slash M j →ₗ[k] Slash N j :=
  Submodule.mapQ _ _ (slashCyclesMap f hf j) fun m hm => by
    change f m ∈ LinearMap.range (N.d ^ (p - 1 - j)) ⊔ LinearMap.ker (N.d ^ j)
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.1 (show (m : M.carrier) ∈ _ from hm)
    rw [← he, map_add]
    exact Submodule.add_mem_sup (map_mem_range f hf ha) (map_mem_ker f hf hb)

/-- The map on backslash cycles. -/
def backslashCyclesMap (j : ℕ) : backslashCycles M j →ₗ[k] backslashCycles N j :=
  f.restrict fun _ hm => ⟨map_mem_range f hf hm.1, map_mem_ker f hf hm.2⟩

/-- The map on backslash cohomology. -/
def backslashMap (j : ℕ) : Backslash M j →ₗ[k] Backslash N j :=
  Submodule.mapQ _ _ (backslashCyclesMap f hf j) fun m hm => by
    change f m ∈ LinearMap.range (N.d ^ (j + 1))
    exact map_mem_range f hf hm

/-- A homotopy sum of a linear map takes `ker ∂^(j+1)` into `im ∂^(p-1-j)`. -/
theorem homotopySum_mem_range_of_ker (h : M.carrier →ₗ[k] N.carrier) {j : ℕ} {m : M.carrier}
    (hm : (M.d ^ (j + 1)) m = 0) :
    Mod.homotopySum h m ∈ LinearMap.range (N.d ^ (p - 1 - j)) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases le_or_gt (j + 1) (p - 1 - i) with hle | hlt
  · rw [show (M.d ^ (p - 1 - i)) m = 0 by
      rw [← Nat.sub_add_cancel hle, pow_add M.d, Module.End.mul_apply, hm, map_zero]]
    simp
  · refine ⟨(N.d ^ (i - (p - 1 - j))) (h ((M.d ^ (p - 1 - i)) m)), ?_⟩
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]

/-- A homotopy sum of a linear map takes `ker ∂^(p-1-j)` into `im ∂^(j+1)`. -/
theorem homotopySum_mem_range_succ (h : M.carrier →ₗ[k] N.carrier) {j : ℕ} {m : M.carrier}
    (hm : (M.d ^ (p - 1 - j)) m = 0) :
    Mod.homotopySum h m ∈ LinearMap.range (N.d ^ (j + 1)) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases le_or_gt (p - 1 - j) (p - 1 - i) with hle | hlt
  · rw [show (M.d ^ (p - 1 - i)) m = 0 by
      rw [← Nat.sub_add_cancel hle, pow_add M.d, Module.End.mul_apply, hm, map_zero]]
    simp
  · refine ⟨(N.d ^ (i - (j + 1))) (h ((M.d ^ (p - 1 - i)) m)), ?_⟩
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]

/-- An inverse up to homotopy on one side is one on slash cohomology. -/
theorem slashMap_leftInverse (g : N.carrier →ₗ[k] M.carrier) (hg : ∀ n, g (N.d n) = M.d (g n))
    (h : IsNullHomotopic k (M := M) (N := M) fun m => g (f m) - m) (j : ℕ) :
    Function.LeftInverse (slashMap g hg j) (slashMap f hf j) := by
  obtain ⟨a, -, ha⟩ := h
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    have h0 := homotopySum_mem_range_of_ker a x.2
    rw [Mod.homotopySum, ← ha] at h0
    exact (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left h0)

/-- An inverse up to homotopy on one side is one on backslash cohomology. -/
theorem backslashMap_leftInverse (g : N.carrier →ₗ[k] M.carrier)
    (hg : ∀ n, g (N.d n) = M.d (g n))
    (h : IsNullHomotopic k (M := M) (N := M) fun m => g (f m) - m) (j : ℕ) :
    Function.LeftInverse (backslashMap g hg j) (backslashMap f hf j) := by
  obtain ⟨a, -, ha⟩ := h
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    have h0 := homotopySum_mem_range_succ a x.2.2
    rw [Mod.homotopySum, ← ha] at h0
    exact (Submodule.Quotient.eq _).2 h0

/-- A quasi-isomorphism is bijective on slash cohomology. -/
theorem bijective_slashMap {f : M ⟶ N} (h : IsQuasiIso f) (j : ℕ) :
    Function.Bijective (slashMap (Mod.Hom.base f) f.map_d j) := by
  obtain ⟨g, -, hgd, hl, hr⟩ := h
  exact ⟨(slashMap_leftInverse _ f.map_d g hgd hl j).injective,
    (slashMap_leftInverse g hgd (Mod.Hom.base f) f.map_d hr j).surjective⟩

/-- A quasi-isomorphism is bijective on backslash cohomology. -/
theorem bijective_backslashMap {f : M ⟶ N} (h : IsQuasiIso f) (j : ℕ) :
    Function.Bijective (backslashMap (Mod.Hom.base f) f.map_d j) := by
  obtain ⟨g, -, hgd, hl, hr⟩ := h
  exact ⟨(backslashMap_leftInverse _ f.map_d g hgd hl j).injective,
    (backslashMap_leftInverse g hgd (Mod.Hom.base f) f.map_d hr j).surjective⟩

/-- Every vector killed by `∂^(r+1)` is, up to `im ∂^(p-1-r)`, the image of such a vector: the map
is surjective on `ker ∂^(r+1) / im ∂^(p-1-r)` for all `r < p`. -/
def MayerSurjective : Prop :=
  ∀ r, r < p → ∀ n, (N.d ^ (r + 1)) n = 0 →
    ∃ m, (M.d ^ (r + 1)) m = 0 ∧ f m - n ∈ LinearMap.range (N.d ^ (p - 1 - r))

/-- The image of a power of a differential contains that of a higher power. -/
theorem range_pow_le (N : Mod A) {i j : ℕ} (h : i ≤ j) :
    LinearMap.range (N.d ^ j) ≤ LinearMap.range (N.d ^ i) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨(N.d ^ (j - i)) w, by rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' h]⟩

include hf in
/-- Surjectivity on slash cohomology gives surjectivity on `ker ∂^(r+1) / im ∂^(p-1-r)`. -/
theorem mayerSurjective_of_slash
    (hs : ∀ j, j + 2 ≤ p → Function.Surjective (slashMap f hf j)) : MayerSurjective f := by
  intro r
  induction r with
  | zero =>
    intro hr n hn
    rcases (show p = 1 ∨ 0 + 2 ≤ p by omega) with rfl | h2
    · exact ⟨0, map_zero _, -n, by simp⟩
    obtain ⟨x, hx⟩ := hs 0 h2 (Submodule.Quotient.mk ⟨n, hn⟩)
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.1
        (show f x.1 - n ∈ _ from (Submodule.Quotient.eq (slashBoundaries N 0)).1 hx)
      have hb0 : b = 0 := by simpa using hb
      exact ⟨x.1, x.2, by rwa [← he, hb0, add_zero]⟩
  | succ r ih =>
    intro hr n hn
    rcases (show r + 1 = p - 1 ∨ r + 1 + 2 ≤ p by omega) with he | h2
    · exact ⟨0, map_zero _, -n, by simp [he]⟩
    obtain ⟨x, hx⟩ := hs (r + 1) h2 (Submodule.Quotient.mk ⟨n, hn⟩)
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.1
        (show f x.1 - n ∈ _ from (Submodule.Quotient.eq (slashBoundaries N (r + 1))).1 hx)
      obtain ⟨m, hm, hmb⟩ := ih (by omega) b hb
      refine ⟨x.1 - m, ?_, ?_⟩
      · have hx2 : (M.d ^ (r + 1 + 1)) x.1 = 0 := x.2
        rw [map_sub, hx2, pow_succ', Module.End.mul_apply, hm, map_zero, sub_zero]
      · rw [map_sub, show f x.1 - f m - n = a - (f m - b) by
          rw [sub_right_comm, ← he]; abel]
        exact sub_mem ha (range_pow_le N (by omega) hmb)

/-- Injectivity on backslash cohomology gives injectivity on `ker ∂^(r+1) / im ∂^(p-1-r)`. -/
theorem mem_range_of_backslash
    (hs : ∀ j, j + 2 ≤ p → Function.Injective (backslashMap f hf j)) (c : ℕ) :
    ∀ r, r + c + 1 = p → ∀ m, (M.d ^ (r + 1)) m = 0 →
      f m ∈ LinearMap.range (N.d ^ (p - 1 - r)) → m ∈ LinearMap.range (M.d ^ (p - 1 - r)) := by
  induction c with
  | zero =>
    intro r hr m _ _
    exact ⟨m, by simp [show p - 1 - r = 0 by omega]⟩
  | succ c ih =>
    intro r hr m hm hfm
    have hr1 : p - 1 - r = p - 1 - (r + 1) + 1 := by omega
    have h1 := ih (r + 1) (by omega) m
      (by rw [pow_succ', Module.End.mul_apply, hm, map_zero]) (range_pow_le N (by omega) hfm)
    have hc : m ∈ backslashCycles M (p - 1 - (r + 1)) :=
      ⟨h1, LinearMap.mem_ker.2 (by rw [show p - 1 - (p - 1 - (r + 1)) = r + 1 by omega]; exact hm)⟩
    have h0 : backslashMap f hf _ (Submodule.Quotient.mk ⟨m, hc⟩) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (show f m ∈ LinearMap.range (N.d ^ (p - 1 - (r + 1) + 1)) from hr1 ▸ hfm)
    have := (Submodule.Quotient.mk_eq_zero _).1
      (hs _ (by omega) (h0.trans (map_zero _).symm))
    exact hr1 ▸ this

include hf in
/-- Bijectivity on backslash cohomology gives surjectivity on `ker ∂^(r+1) / im ∂^(p-1-r)`. -/
theorem mayerSurjective_of_backslash
    (hs : ∀ j, j + 2 ≤ p → Function.Bijective (backslashMap f hf j)) : MayerSurjective f := by
  suffices ∀ c r, r + c + 1 = p → ∀ n, (N.d ^ (r + 1)) n = 0 →
      ∃ m, (M.d ^ (r + 1)) m = 0 ∧ f m - n ∈ LinearMap.range (N.d ^ (p - 1 - r)) from
    fun r hr => this (p - 1 - r) r (by omega)
  intro c
  induction c with
  | zero =>
    intro r hr n _
    exact ⟨0, map_zero _, -n, by simp [show p - 1 - r = 0 by omega]⟩
  | succ c ih =>
    intro r hr n hn
    obtain ⟨m, hm, hmn⟩ := ih (r + 1) (by omega) n
      (by rw [pow_succ', Module.End.mul_apply, hn, map_zero])
    obtain ⟨j, hj⟩ : ∃ j, j = p - 1 - (r + 1) := ⟨_, rfl⟩
    rw [← hj] at hmn
    have hf1 : f ((M.d ^ (r + 1)) m) ∈ LinearMap.range (N.d ^ (p - 1)) := by
      obtain ⟨w, hw⟩ := hmn
      refine ⟨w, ?_⟩
      rw [Mod.map_d_pow hf, show p - 1 = r + 1 + j by omega, pow_add, Module.End.mul_apply, hw,
        map_sub, hn, sub_zero]
    obtain ⟨a, ha⟩ := mem_range_of_backslash f hf (fun j hj => (hs j hj).1) (p - 1) 0 (by omega)
      ((M.d ^ (r + 1)) m)
      (by
        rw [← Module.End.mul_apply, ← pow_add, show 0 + 1 + (r + 1) = r + 1 + 1 by omega]
        exact hm)
      (by simpa using hf1)
    rw [Nat.sub_zero] at ha
    have hm' : (M.d ^ (r + 1)) (m - (M.d ^ j) a) = 0 := by
      rw [map_sub, ← Module.End.mul_apply (M.d ^ (r + 1)) (M.d ^ j), ← pow_add,
        show r + 1 + j = p - 1 by omega, ha, sub_self]
    have hx : n - f (m - (M.d ^ j) a) ∈ backslashCycles N j := by
      refine ⟨?_, LinearMap.mem_ker.2 ?_⟩
      · change n - f _ ∈ LinearMap.range (N.d ^ j)
        rw [map_sub, show n - (f m - f ((M.d ^ j) a)) = f ((M.d ^ j) a) - (f m - n) by abel]
        exact sub_mem (map_mem_range f hf ⟨a, rfl⟩) hmn
      · rw [show p - 1 - j = r + 1 by omega, map_sub, hn,
          ← Mod.map_d_pow hf, hm', map_zero, sub_zero]
    obtain ⟨y, hy⟩ := (hs j (by omega)).2 (Submodule.Quotient.mk ⟨_, hx⟩)
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      refine ⟨m - (M.d ^ j) a + y.1, ?_, ?_⟩
      · have hy2 : (M.d ^ (p - 1 - j)) y.1 = 0 := y.2.2
        rw [show p - 1 - j = r + 1 by omega] at hy2
        rw [map_add, hm', hy2, add_zero]
      · have : f y.1 - (n - f (m - (M.d ^ j) a)) ∈ LinearMap.range (N.d ^ (j + 1)) :=
          (Submodule.Quotient.eq (backslashBoundaries N j)).1 hy
        rw [show p - 1 - r = j + 1 by omega, map_add]
        rwa [show f (m - (M.d ^ j) a) + f y.1 - n = f y.1 - (n - f (m - (M.d ^ j) a)) by abel]

end Ring

section Field

variable [Field k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {M N : Mod A}

/-- The components of the image under a map of degree zero are the images of the components. -/
theorem decompose_map_eq [DirectSum.Decomposition M.grading] [DirectSum.Decomposition N.grading]
    {f : M.carrier →ₗ[k] N.carrier} (hf : ∀ i, ∀ m ∈ M.grading i, f m ∈ N.grading i)
    (m : M.carrier) (i : ℤ) :
    (decompose N.grading (f m) i : N.carrier) = f (decompose M.grading m i : M.carrier) := by
  induction m using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | @homogeneous l m =>
    rcases eq_or_ne l i with rfl | h
    · rw [decompose_of_mem_same _ (hf l m m.2), decompose_of_mem_same _ m.2]
    · rw [decompose_of_mem_ne _ (hf l m m.2) h, decompose_of_mem_ne _ m.2 h, map_zero]
  | add x y hx hy => simp [decompose_add, hx, hy]

/-- Over a field a map that is surjective on every `ker ∂^(r+1) / im ∂^(p-1-r)` has a right
inverse up to homotopy. -/
theorem exists_rightInverse (f : M.carrier →ₗ[k] N.carrier)
    (hfm : ∀ i, ∀ m ∈ M.grading i, f m ∈ N.grading i) (hf : ∀ m, f (M.d m) = N.d (f m))
    (hs : MayerSurjective f) :
    ∃ g : N.carrier →ₗ[k] M.carrier, (∀ i, ∀ n ∈ N.grading i, g n ∈ M.grading i) ∧
      (∀ n, g (N.d n) = M.d (g n)) ∧
        IsNullHomotopic k (M := N) (N := N) fun n => f (g n) - n := by
  classical
  let dM := M.isInternal.chooseDecomposition
  let dN := N.isInternal.chooseDecomposition
  obtain ⟨ι, a, e, v, b, hv, hb⟩ :=
    PComplex.exists_string_basis N.grading N.map_mem N.pow_eq_zero
  have hbd : ∀ x, b x ∈ N.grading (e x.1 + (x.2 : ℕ) * δ) := fun x =>
    hb x ▸ PComplex.pow_mem N.map_mem _ (hv x.1).1
  have hmw : ∀ t, ∃ m ∈ M.grading (e t), ∃ w ∈ N.grading (e t - (p - 1 - a t : ℕ) * δ),
      (M.d ^ (a t + 1)) m = 0 ∧ (N.d ^ (p - 1 - a t)) w = f m - v t := fun t => by
    obtain ⟨hvt, hat, hv0⟩ := hv t
    obtain ⟨m, hm, w, hw⟩ := hs (a t) hat (v t) hv0
    refine ⟨_, (decompose M.grading m (e t)).2,
      _, (decompose N.grading w (e t - (p - 1 - a t : ℕ) * δ)).2, ?_, ?_⟩
    · rw [← PComplex.decompose_map M.grading (fun _ _ h => PComplex.pow_mem M.map_mem _ h), hm,
        decompose_zero]
      rfl
    · have h1 := PComplex.decompose_map N.grading
        (fun _ _ h => PComplex.pow_mem N.map_mem (p - 1 - a t) h) w
        (e t - (p - 1 - a t : ℕ) * δ)
      rw [sub_add_cancel, hw, decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
        decompose_of_mem_same _ hvt, decompose_map_eq hfm] at h1
      exact h1.symm
  choose m hmg w hwg hm0 hw using hmw
  let g := b.constr k fun x => (M.d ^ (x.2 : ℕ)) (m x.1)
  let h := b.constr k fun x => if (x.2 : ℕ) = a x.1 then w x.1 else 0
  have hgb : ∀ x, g (b x) = (M.d ^ (x.2 : ℕ)) (m x.1) := fun x => b.constr_basis k _ x
  have hpow : ∀ t (r : ℕ), g ((N.d ^ r) (v t)) = (M.d ^ r) (m t) := fun t r => by
    rcases le_or_gt r (a t) with hle | hlt
    · simpa [hb] using hgb ⟨t, ⟨r, by omega⟩⟩
    · rw [← Nat.sub_add_cancel hlt, pow_add, Module.End.mul_apply, (hv t).2.2, map_zero, map_zero,
        pow_add, Module.End.mul_apply, hm0, map_zero]
  have hhp : ∀ t (r : ℕ), h ((N.d ^ r) (v t)) = if r = a t then w t else 0 := fun t r => by
    rcases le_or_gt r (a t) with hle | hlt
    · have := b.constr_basis k (fun x => if (x.2 : ℕ) = a x.1 then w x.1 else 0)
        ⟨t, ⟨r, by omega⟩⟩
      simpa [hb, h] using this
    · rw [← Nat.sub_add_cancel hlt, pow_add, Module.End.mul_apply, (hv t).2.2, map_zero, map_zero,
        if_neg (by omega)]
  have hspan : ∀ (F : N.carrier →ₗ[k] M.carrier) (c : ℤ),
      (∀ x, F (b x) ∈ M.grading (e x.1 + (x.2 : ℕ) * δ + c)) →
        ∀ n, ∀ y ∈ N.grading n, F y ∈ M.grading (n + c) := fun F c hF n y hy => by
    rw [PComplex.piece_eq_span b _ hbd n] at hy
    refine (Submodule.span_le (p := (M.grading (n + c)).comap F)).2 ?_ hy
    rintro _ ⟨x, rfl, rfl⟩
    exact hF x
  refine ⟨g, fun n y hy => ?_, fun n => ?_, h, fun n y hy => ?_, fun n => ?_⟩
  · have := hspan g 0 (fun x => by
      rw [hgb, add_zero]
      exact PComplex.pow_mem M.map_mem _ (hmg _)) n y hy
    rwa [add_zero] at this
  · refine LinearMap.congr_fun (b.ext (f₁ := g.comp N.d) (f₂ := M.d.comp g) fun x => ?_) n
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hgb, hb, ← Module.End.mul_apply, ← pow_succ',
      hpow, pow_succ', Module.End.mul_apply]
  · rw [PComplex.piece_eq_span b _ hbd n] at hy
    refine (Submodule.span_le
      (p := (N.grading (n - ((p : ℤ) - 1) * δ)).comap h)).2 ?_ hy
    rintro _ ⟨x, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hb, hhp]
    split_ifs with hx
    · have hlt := (hv x.1).2.1
      convert hwg x.1 using 2
      rw [hx, show ((p - 1 - a x.1 : ℕ) : ℤ) = (p : ℤ) - 1 - a x.1 by omega]
      ring
    · exact zero_mem _
  · obtain ⟨S, hS⟩ := Mod.exists_linearMap_homotopySum (M := N) (N := N) h
      (Mod.homotopySum_smul_base h)
    change f (g n) - n = Mod.homotopySum h n
    rw [← hS]
    refine LinearMap.congr_fun (b.ext (f₁ := f.comp g - LinearMap.id) (f₂ := S) fun x => ?_) n
    obtain ⟨t, ⟨r, hr⟩⟩ := x
    have hlt := (hv t).2.1
    rw [hS, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hb]
    dsimp only
    rw [hpow,
      Mod.map_d_pow hf, Mod.homotopySum, sum_eq_single (p - 1 - a t + r)]
    · rw [← Module.End.mul_apply (N.d ^ (p - 1 - (p - 1 - a t + r))), ← pow_add, hhp,
        if_pos (by omega), show p - 1 - a t + r = r + (p - 1 - a t) by omega, pow_add,
        Module.End.mul_apply, hw, map_sub]
    · intro i hi hne
      have := mem_range.1 hi
      rw [← Module.End.mul_apply (N.d ^ (p - 1 - i)), ← pow_add, hhp, if_neg (by omega), map_zero]
    · intro h'
      exact absurd (mem_range.2 (by omega)) h'

/-- A right inverse up to homotopy of a map whose right inverse has one is a left inverse too. -/
theorem isQuasiIso_of_rightInverses {f : M ⟶ N} {g : N.carrier →ₗ[k] M.carrier}
    (hg : ∀ i, ∀ n ∈ N.grading i, g n ∈ M.grading i) (hgd : ∀ n, g (N.d n) = M.d (g n))
    (hr : IsNullHomotopic k (M := N) (N := N) fun n => f.toLinearMap (g n) - n)
    (hs : MayerSurjective g) : IsQuasiIso f := by
  obtain ⟨f', hf', hfd', hr'⟩ := exists_rightInverse g hg hgd hs
  refine ⟨g, hg, hgd, ?_, hr⟩
  have h1 : IsNullHomotopic k (M := M) (N := M) fun m =>
      g (f.toLinearMap (g (f' m) - m)) :=
    (hr'.comp_left (Mod.Hom.base f) f.map_mem f.map_d).comp_left g hg hgd
  have h2 : IsNullHomotopic k (M := M) (N := M) fun m => g (f.toLinearMap (g (f' m)) - f' m) :=
    (hr.comp_right f' hf' hfd').comp_left g hg hgd
  exact ((h2.sub h1).add hr').congr fun m => by simp only [map_sub]; abel

/-- Over a field a morphism is a quasi-isomorphism exactly when it is bijective on the slash
cohomology in every slash degree. -/
theorem isQuasiIso_iff_bijective_slash (f : M ⟶ N) :
    IsQuasiIso f ↔
      ∀ j, j + 2 ≤ p → Function.Bijective (slashMap (Mod.Hom.base f) f.map_d j) := by
  refine ⟨fun h j _ => bijective_slashMap h j, fun hb => ?_⟩
  obtain ⟨g, hg, hgd, hr⟩ := exists_rightInverse (Mod.Hom.base f) f.map_mem f.map_d
    (mayerSurjective_of_slash _ _ fun j hj => (hb j hj).2)
  refine isQuasiIso_of_rightInverses hg hgd hr (mayerSurjective_of_slash g hgd fun j hj x => ?_)
  exact ⟨_, (hb j hj).1 (slashMap_leftInverse g hgd (Mod.Hom.base f) f.map_d hr j
    (slashMap (Mod.Hom.base f) f.map_d j x))⟩

/-- Over a field a morphism is a quasi-isomorphism exactly when it is bijective on the backslash
cohomology in every backslash degree. -/
theorem isQuasiIso_iff_bijective_backslash (f : M ⟶ N) :
    IsQuasiIso f ↔
      ∀ j, j + 2 ≤ p → Function.Bijective (backslashMap (Mod.Hom.base f) f.map_d j) := by
  refine ⟨fun h j _ => bijective_backslashMap h j, fun hb => ?_⟩
  obtain ⟨g, hg, hgd, hr⟩ := exists_rightInverse (Mod.Hom.base f) f.map_mem f.map_d
    (mayerSurjective_of_backslash _ _ hb)
  have hl := fun j => backslashMap_leftInverse g hgd (Mod.Hom.base f) f.map_d hr j
  refine isQuasiIso_of_rightInverses hg hgd hr (mayerSurjective_of_backslash g hgd fun j hj => ?_)
  exact ⟨(hl j).injective, fun x => ⟨_, (hb j hj).1 (hl j
    (backslashMap (Mod.Hom.base f) f.map_d j x))⟩⟩

end Field

end FurtherTheory.PDGTriangle
