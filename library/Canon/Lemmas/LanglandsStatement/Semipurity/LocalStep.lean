import Canon.Lemmas.LanglandsStatement.Semipurity.LocalCohomology
import Canon.Lemmas.LanglandsStatement.Semipurity.WeylTorsion
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# The inductive step of local cohomology along a coordinate subspace

Let the coordinates `y_i` act locally nilpotently on a module `M` with derivations dual to them,
let the vectors killed by all `y_i` be the multiples of `ε`, with annihilator the ideal `I` they
span, and let `x`, killed by those derivations, be regular modulo `I`. Then `x` is regular on `M`,
and in the cokernel `L` of `M → M[1/x]` all `y_i` and `x` act locally nilpotently and the vectors
killed by all of them are the multiples of `ε/x`, with annihilator `I + (x)`.

## Main results

* `Semipurity.CoordinateSocle.isSMulRegular`: `x` is regular.
* `Semipurity.CoordinateSocle.step`: the vectors killed by the coordinates after one more step.
-/

namespace Semipurity

variable {k A M M' L : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [AddCommGroup M]
  [Module k M] [Module A M] [IsScalarTower k A M] [AddCommGroup M'] [Module A M'] [AddCommGroup L]
  [Module A L] {ι : Type*}

/-- The coordinates `y` act locally nilpotently, and the vectors they kill are the multiples of
`ε`, whose annihilator is the ideal of the coordinates. -/
structure CoordinateSocle (y : ι → A) (ε : M) : Prop where
  nilpotent : ∀ i (m : M), ∃ a : ℕ, y i ^ a • m = 0
  smul_eq_zero_iff : ∀ a : A, a • ε = 0 ↔ a ∈ Ideal.span (Set.range y)
  exists_eq_smul : ∀ m : M, (∀ i, y i • m = 0) → ∃ a : A, m = a • ε

omit [CharZero k] [IsScalarTower k A M] [Algebra k A] [Field k] in
/-- A non-zero vector has a non-zero multiple killed by all coordinates. -/
theorem CoordinateSocle.exists_smul_ne_zero {y : ι → A} {ε : M} (h : CoordinateSocle y ε)
    [Finite ι] {m : M} (hm : m ≠ 0) : ∃ a : A, a • m ≠ 0 ∧ ∀ i, y i • a • m = 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ a : A, a • m ≠ 0 ∧ ∀ i ∈ s, y i • a • m = 0 by
    obtain ⟨a, ha, h⟩ := this Finset.univ
    exact ⟨a, ha, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, by simpa using hm, by simp⟩
  | insert i s _ ih =>
    obtain ⟨a, ha, hs⟩ := ih
    have hex := h.nilpotent i (a • m)
    have hpos : Nat.find hex ≠ 0 := fun h0 => ha <| by simpa [h0] using Nat.find_spec hex
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_one_of_ne_zero hpos
    refine ⟨y i ^ b * a, ?_, fun l hl => ?_⟩
    · rw [mul_smul]
      exact Nat.find_min hex (by omega)
    · rw [mul_smul]
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [smul_smul, ← pow_succ', ← hb]
        exact Nat.find_spec hex
      · rw [smul_comm, hs l hl, smul_zero]

variable [Finite ι] {y : ι → A} {x : A} {ε : M}

omit [CharZero k] [IsScalarTower k A M] [Algebra k A] [Field k] in
/-- An element regular modulo the ideal of the coordinates is regular on the module. -/
theorem CoordinateSocle.isSMulRegular (h : CoordinateSocle y ε)
    (hx : IsSMulRegular (A ⧸ Ideal.span (Set.range y)) x) : IsSMulRegular M x := by
  refine IsSMulRegular.of_right_eq_zero_of_smul fun m hm => by_contra fun hne => ?_
  obtain ⟨a, ha, hy⟩ := h.exists_smul_ne_zero hne
  obtain ⟨b, hb⟩ := h.exists_eq_smul _ hy
  refine ha (hb.trans ((h.smul_eq_zero_iff b).2 ?_))
  have h0 : x • b • ε = 0 := by rw [← hb, smul_comm, hm, smul_zero]
  rw [smul_smul, h.smul_eq_zero_iff, ← Ideal.Quotient.eq_zero_iff_mem] at h0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact hx.right_eq_zero_of_smul h0

variable (δ : ι → Derivation k A A) (d : ι → Module.End k M)
  (hleib : ∀ i (a : A) (m : M), d i (a • m) = a • d i m + δ i a • m)
  (hdd : ∀ i j, Commute (d i) (d j)) (hdual : ∀ i, δ i (y i) = 1)
  (hortho : Pairwise fun i j => δ i (y j) = 0) (hδx : ∀ i, δ i x = 0)

include hleib hdd hdual hortho hδx in
/-- A vector sent by all coordinates into `x M` is a multiple of `ε` modulo `x M`. -/
theorem CoordinateSocle.exists_eq_smul_add (h : CoordinateSocle y ε) {m : M}
    (hm : ∀ i, ∃ n, y i • m = x • n) : ∃ (a : A) (n : M), m = a • ε + x • n := by
  classical
  have := Fintype.ofFinite ι
  let P : Submodule k M := LinearMap.range (DistribSMul.toLinearMap k M x)
  let X : ι → Module.End k M := fun i => DistribSMul.toLinearMap k M (y i)
  have hcomm : ∀ i, d i * X i - X i * d i = 1 := fun i => LinearMap.ext fun n => by
    simp [X, hleib, hdual]
  have hxd : Pairwise fun i j => Commute (X i) (d j) := fun i j hij => LinearMap.ext fun n => by
    simp [X, hleib, hortho hij.symm]
  have hX : ∀ i, P ≤ P.comap (X i) := fun i => by
    rintro _ ⟨n, rfl⟩
    exact ⟨y i • n, smul_comm x (y i) n⟩
  have hd : ∀ i, P ≤ P.comap (d i) := fun i => by
    rintro _ ⟨n, rfl⟩
    exact ⟨d i n, by simp [hleib, hδx]⟩
  let X' : ι → Module.End k (M ⧸ P) := fun i => P.mapQ P (X i) (hX i)
  let d' : ι → Module.End k (M ⧸ P) := fun i => P.mapQ P (d i) (hd i)
  have hnil : ∀ i n, ∃ a, (X i ^ a) n = 0 := fun i n => by
    obtain ⟨a, ha⟩ := h.nilpotent i n
    refine ⟨a, ?_⟩
    suffices ∀ (a : ℕ) (n : M), (X i ^ a) n = y i ^ a • n by rw [this, ha]
    intro a
    induction a with
    | zero => simp
    | succ a ih => intro n; rw [pow_succ, Module.End.mul_apply, ih, pow_succ, mul_smul]; rfl
  have hXX : ∀ i j, Commute (X i) (X j) := fun i j => LinearMap.ext fun n => smul_comm (y i) (y j) n
  have hc := WeylTorsion.isCompl_iInf_ker_iSup_range hcomm hxd hXX hdd hnil Finset.univ
  have hc' := WeylTorsion.isCompl_iInf_ker_iSup_range (x := X') (d := d')
    (fun i => Submodule.linearMap_qext _ (LinearMap.ext fun n =>
      congrArg Submodule.Quotient.mk (LinearMap.congr_fun (hcomm i) n)))
    (fun i j hij => Submodule.linearMap_qext _ (LinearMap.ext fun n =>
      congrArg Submodule.Quotient.mk (LinearMap.congr_fun (hxd hij).eq n)))
    (fun i j => Submodule.linearMap_qext _ (LinearMap.ext fun n =>
      congrArg Submodule.Quotient.mk (LinearMap.congr_fun (hXX i j).eq n)))
    (fun i j => Submodule.linearMap_qext _ (LinearMap.ext fun n =>
      congrArg Submodule.Quotient.mk (LinearMap.congr_fun (hdd i j).eq n)))
    (fun i => fun q => by
      obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective P q
      obtain ⟨a, ha⟩ := hnil i n
      refine ⟨a, ?_⟩
      suffices ∀ (a : ℕ) (n : M),
          (X' i ^ a) (Submodule.Quotient.mk n) = Submodule.Quotient.mk ((X i ^ a) n) by
        rw [this, ha, Submodule.Quotient.mk_zero]
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        intro n
        rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
        exact ih _)
    Finset.univ
  simp only [Finset.mem_univ, iInf_pos, iSup_pos] at hc hc'
  obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top :
    m ∈ (⨅ i, LinearMap.ker (X i)) ⊔ ⨆ i, LinearMap.range (d i))
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  obtain ⟨a, rfl⟩ := h.exists_eq_smul u hu
  have hrR : (Submodule.Quotient.mk r : M ⧸ P) ∈ ⨆ i, LinearMap.range (d' i) := by
    have hle : (⨆ i, LinearMap.range (d i)) ≤
        (⨆ i, LinearMap.range (d' i)).comap P.mkQ := iSup_le fun i => by
      rintro _ ⟨n, rfl⟩
      exact Submodule.mem_iSup_of_mem i ⟨Submodule.Quotient.mk n, rfl⟩
    exact hle hr
  have hrK : (Submodule.Quotient.mk r : M ⧸ P) ∈ ⨅ i, LinearMap.ker (X' i) := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro i
    obtain ⟨n, hn⟩ := hm i
    refine (Submodule.Quotient.mk_eq_zero P).2 ⟨n, ?_⟩
    change x • n = y i • r
    rw [← hn, smul_add]
    simp [show y i • a • ε = 0 from hu i]
  obtain ⟨n, hn⟩ := (Submodule.Quotient.mk_eq_zero P).1
    (Submodule.disjoint_def.1 hc'.disjoint _ hrK hrR)
  exact ⟨a, n, by rw [← hn]; rfl⟩

variable (f : M →ₗ[A] M') [IsLocalizedModule (Submonoid.powers x) f] (q : M' →ₗ[A] L)
  (hq : Function.Surjective q) (hqf : LinearMap.ker q = LinearMap.range f)

include hleib hdd hdual hortho hδx hq hqf in
open IsLocalizedModule in
/-- One more coordinate: the cokernel of the localisation at `x` has socle generated by `ε/x`. -/
theorem CoordinateSocle.step (h : CoordinateSocle y ε)
    (hx : IsSMulRegular (A ⧸ Ideal.span (Set.range y)) x) :
    CoordinateSocle (fun o : Option ι => o.elim x y)
      (q (mk' f ε (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x))) := by
  let s : Submonoid.powers x := ⟨x, Submonoid.mem_powers x⟩
  have hreg := h.isSMulRegular hx
  have hinj := injective_of_isSMulRegular f hreg
  have hzero : ∀ z : M', q z = 0 ↔ ∃ n, f n = z := fun z => by
    rw [← LinearMap.mem_ker, hqf]; rfl
  have hsz : ∀ m : M, x • mk' f m s = f m := fun m => mk'_cancel' f m s
  have hspan : Ideal.span (Set.range fun o : Option ι => o.elim x y) =
      Ideal.span {x} ⊔ Ideal.span (Set.range y) := by
    rw [← Ideal.span_union]
    congr 1
    ext z
    simp only [Set.mem_range, Option.exists, Option.elim, Set.mem_union, Set.mem_singleton_iff,
      eq_comm]
  refine ⟨fun o l => ?_, fun a => ?_, fun l hl => ?_⟩
  · obtain ⟨z, rfl⟩ := hq l
    obtain ⟨⟨m, ⟨_, b, rfl⟩⟩, hb⟩ := surj (Submonoid.powers x) f z
    change x ^ b • z = f m at hb
    rcases o with _ | i
    · exact ⟨b, show x ^ b • q z = 0 by
        rw [← map_smul]; exact (hzero _).2 ⟨m, hb.symm⟩⟩
    · obtain ⟨a, ha⟩ := h.nilpotent i m
      refine ⟨a, show y i ^ a • q z = 0 from ?_⟩
      have : y i ^ a • z = 0 := by
        apply IsLocalizedModule.smul_injective (S := Submonoid.powers x) f ⟨x ^ b, b, rfl⟩
        change x ^ b • y i ^ a • z = x ^ b • (0 : M')
        rw [smul_comm, hb, ← map_smul, ha, map_zero, smul_zero]
      rw [← map_smul, this, map_zero]
  · rw [hspan, ← map_smul, hzero, ← mk'_smul]
    constructor
    · rintro ⟨n, hn⟩
      have hn' : a • ε = x • n := hinj <| by rw [map_smul f x n, hn, hsz]
      obtain ⟨b, rfl⟩ := h.exists_eq_smul n fun i => hreg.right_eq_zero_of_smul <| by
        rw [smul_comm, ← hn', smul_comm, show y i • ε = 0 from
          (h.smul_eq_zero_iff _).2 (Ideal.subset_span ⟨i, rfl⟩), smul_zero]
      rw [Submodule.mem_sup]
      refine ⟨x * b, Ideal.mem_span_singleton.2 (dvd_mul_right x b), a - x * b, ?_, by abel⟩
      rw [← h.smul_eq_zero_iff, sub_smul, hn', smul_smul, sub_self]
    · intro ha
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
      refine ⟨c • ε, IsLocalizedModule.smul_injective (S := Submonoid.powers x) f s ?_⟩
      change x • f (c • ε) = x • mk' f ((x * c + v) • ε) s
      rw [hsz, add_smul, (h.smul_eq_zero_iff v).2 hv, add_zero, mul_smul, map_smul f x]
  · obtain ⟨z, rfl⟩ := hq l
    obtain ⟨m, hm⟩ := (hzero (x • z)).1 (by rw [map_smul]; exact hl none)
    have hz : z = mk' f m s :=
      IsLocalizedModule.smul_injective (S := Submonoid.powers x) f s (hm.symm.trans (hsz m).symm)
    obtain ⟨a, n, rfl⟩ := h.exists_eq_smul_add δ d hleib hdd hdual hortho hδx (m := m) fun i => by
      obtain ⟨n, hn⟩ := (hzero (y i • z)).1 (by rw [map_smul]; exact hl (some i))
      exact ⟨n, hinj <| by rw [map_smul, map_smul, hm, hn, smul_comm]⟩
    refine ⟨a, ?_⟩
    rw [← map_smul, ← mk'_smul, ← sub_eq_zero, ← map_sub, hzero]
    refine ⟨n, IsLocalizedModule.smul_injective (S := Submonoid.powers x) f s ?_⟩
    change x • f n = x • (z - mk' f (a • ε) s)
    rw [smul_sub, hz, hsz, hsz, map_add, add_sub_cancel_left, map_smul]

omit [CharZero k] [IsScalarTower k A M] [Module k M] in
open IsLocalizedModule in
/-- An operator extending one killing `ε` along a derivation killing `x` kills `ε/x`. -/
theorem leibniz_mk'_eq_zero (δ₀ : Derivation k A A) (D : M →+ M) (D' : M' →+ M')
    (hf : ∀ m, D' (f m) = f (D m)) (hleib' : ∀ (a : A) (z : M'), D' (a • z) = a • D' z + δ₀ a • z)
    (hδ₀ : δ₀ x = 0) {m : M} (hm : D m = 0) :
    D' (mk' f m (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)) = 0 := by
  let s : Submonoid.powers x := ⟨x, Submonoid.mem_powers x⟩
  have hs : x • mk' f m s = f m := mk'_cancel' f m s
  apply IsLocalizedModule.smul_injective (S := Submonoid.powers x) f s
  change x • D' (mk' f m s) = x • (0 : M')
  have := hleib' x (mk' f m s)
  rw [hs, hf, hm, map_zero, hδ₀, zero_smul, add_zero] at this
  rw [← this, smul_zero]

end Semipurity
