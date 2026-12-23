import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Finite resolutions by right ideals of idempotents

A right submodule of `e z T`, for an idempotent `e z` of a graded algebra `T`, is resolved by a
finite complex of the right ideals `e s T`, shifted, with matrices of homogeneous elements as
differentials. Such resolutions pass along maps of algebras over which the target is free and along
injective maps by cones.

## Main definitions

* `FloerLinks.IdemResolution`: the resolutions.
* `FloerLinks.IsFreeOver`: a map of algebras over which the target is free on some elements.

## Main statements

* `FloerLinks.exists_idemResolution_map`: resolutions pass along free maps.
* `FloerLinks.exists_idemResolution_cone`: the cone of an injective map.
-/

noncomputable section

namespace FloerLinks

open Matrix

universe u v w

variable {k : Type u} {T : Type v} [CommRing k] [Ring T] [Algebra k T] {σ : Type w}

/-- A finite resolution of the right submodule `K` of `e z T` by shifted right ideals of
idempotents, with matrices of homogeneous elements as differentials. -/
structure IdemResolution (e : σ → T) (deg : ℤ → Submodule k T) (z : σ) (K : Set T) where
  /-- The length. -/
  len : ℕ
  /-- The summands of each term. -/
  Term : ℕ → Type
  [fintype : ∀ n, Fintype (Term n)]
  /-- The idempotent of a summand. -/
  seq : ∀ n, Term n → σ
  /-- The shift of a summand. -/
  shift : ∀ n, Term n → ℤ
  /-- The only summand of the term `0`. -/
  root : Term 0
  root_eq : ∀ a : Term 0, a = root
  seq_root : seq 0 root = z
  shift_root : shift 0 root = 0
  isEmpty : ∀ n, len < n → IsEmpty (Term n)
  /-- The differential. -/
  d : ∀ n, Matrix (Term n) (Term (n + 1)) T
  left_d : ∀ n a b, e (seq n a) * d n a b = d n a b
  d_right : ∀ n a b, d n a b * e (seq (n + 1) b) = d n a b
  d_mem : ∀ n a b, d n a b ∈ deg (shift (n + 1) b - shift n a)
  d_comp : ∀ n v, d n *ᵥ (d (n + 1) *ᵥ v) = 0
  exact : ∀ n v, (∀ b, e (seq (n + 1) b) * v b = v b) → d n *ᵥ v = 0 →
    ∃ w, (∀ b, e (seq (n + 2) b) * w b = w b) ∧ d (n + 1) *ᵥ w = v
  mem_iff : ∀ r, r ∈ K ↔ ∃ v, (∀ b, e (seq 1 b) * v b = v b) ∧ (d 0 *ᵥ v) root = r

variable {e : σ → T} {deg : ℤ → Submodule k T} {z : σ} {K : Set T}

/-- Each term has finitely many summands. -/
instance IdemResolution.instFintypeTerm (R : IdemResolution e deg z K) (n : ℕ) :
    Fintype (R.Term n) :=
  R.fintype n

namespace IdemResolution

/-- The differential has entries with the idempotent of their row on the left. -/
theorem left_mulVec (R : IdemResolution e deg z K) (n : ℕ) (v : R.Term (n + 1) → T)
    (a : R.Term n) : e (R.seq n a) * (R.d n *ᵥ v) a = (R.d n *ᵥ v) a := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, R.left_d]

/-- The entries of the first differential lie in the resolved submodule. -/
theorem d_zero_mem (R : IdemResolution e deg z K) (he : ∀ s, e s * e s = e s) (b : R.Term 1) :
    R.d 0 R.root b ∈ K := by
  classical
  refine (R.mem_iff _).2 ⟨Pi.single b (e (R.seq 1 b)), fun c => ?_, ?_⟩
  · rcases eq_or_ne c b with rfl | h
    · rw [Pi.single_eq_same, he]
    · rw [Pi.single_eq_of_ne h, mul_zero]
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b (fun c _ h => by
      rw [Pi.single_eq_of_ne h, mul_zero]) (by simp), Pi.single_eq_same, R.d_right]

end IdemResolution

/-- The resolution of the zero submodule. -/
def IdemResolution.trivial (e : σ → T) (deg : ℤ → Submodule k T) (z : σ) :
    IdemResolution e deg z {0} where
  len := 0
  Term := fun n => PLift (n = 0)
  fintype n := Fintype.ofFinite _
  seq _ _ := z
  shift _ _ := 0
  root := ⟨rfl⟩
  root_eq _ := rfl
  seq_root := rfl
  shift_root := rfl
  isEmpty n hn := ⟨fun a => absurd a.down (by omega)⟩
  d n _ b := absurd b.down n.succ_ne_zero
  left_d n _ b := absurd b.down n.succ_ne_zero
  d_right n _ b := absurd b.down n.succ_ne_zero
  d_mem n _ b := absurd b.down n.succ_ne_zero
  d_comp n v := funext fun a => Finset.sum_eq_zero fun b _ => absurd b.down n.succ_ne_zero
  exact n v _ _ := ⟨fun _ => 0, fun b => absurd b.down (Nat.succ_ne_zero _),
    funext fun b => absurd b.down n.succ_ne_zero⟩
  mem_iff r := by
    refine ⟨fun h => ⟨fun _ => 0, fun _ => mul_zero _, ?_⟩, fun ⟨v, _, hv⟩ => ?_⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact Finset.sum_eq_zero fun b _ => absurd b.down (Nat.succ_ne_zero _)
    · rw [Set.mem_singleton_iff, ← hv]
      exact Finset.sum_eq_zero fun b _ => absurd b.down (Nat.succ_ne_zero _)

section Map

variable {U : Type v} [Ring U] [Algebra k U] {τ : Type w} {e' : τ → U}
  {deg' : ℤ → Submodule k U} (φ : T →ₗ[k] U) (ext : σ → τ)

/-- The elements of `e' (ext w) U` are uniquely `∑ φ (F i) * g i` with `F i` in `e w T e (s i)`. -/
def IsFreeOver (e : σ → T) (e' : τ → U) {ι : Type*} (s : ι → σ) (g : ι → U) : Prop :=
  (∀ w r, e' (ext w) * r = r → ∃ F : ι →₀ T,
    (∀ i, e w * F i = F i ∧ F i * e (s i) = F i) ∧ (F.sum fun i a => φ a * g i) = r) ∧
  ∀ F : ι →₀ T, (∀ i, F i * e (s i) = F i) → (F.sum fun i a => φ a * g i) = 0 → F = 0

/-- **Resolutions pass along free maps.** -/
theorem exists_idemResolution_map (R : IdemResolution e deg z K) (he : ∀ s, e s * e s = e s)
    {ι : Type*} {s : ι → σ} {g : ι → U} (hfree : IsFreeOver φ ext e e' s g)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (hidem : ∀ w, φ (e w) = e' (ext w))
    (hdeg : ∀ n a, a ∈ deg n → φ a ∈ deg' n) :
    ∃ R' : IdemResolution e' deg' (ext z) (Submodule.span k {r | ∃ a ∈ K, ∃ u, r = φ a * u}),
      R'.len = R.len ∧ ∃ σ : ∀ n, R'.Term n ≃ R.Term n, ∀ n a,
        R'.seq n a = ext (R.seq n (σ n a)) ∧ R'.shift n a = R.shift n (σ n a) := by
  classical
  have hsum : ∀ (F : ι →₀ T) (c : T),
      ((F.mapRange (c * ·) (mul_zero c)).sum fun i a => φ a * g i) =
        φ c * F.sum fun i a => φ a * g i := fun F c => by
    rw [Finsupp.sum_mapRange_index (fun i => by rw [map_zero, zero_mul]), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun i _ => by rw [hmul, mul_assoc]
  refine ⟨⟨R.len, R.Term, fun n a => ext (R.seq n a), R.shift, R.root, R.root_eq,
    congrArg ext R.seq_root, R.shift_root, R.isEmpty, fun n => (R.d n).map φ,
    fun n a b => ?_, fun n a b => ?_, fun n a b => hdeg _ _ (R.d_mem n a b),
    fun n v => ?_, fun n v hv h0 => ?_, fun r => ⟨fun hr => ?_, ?_⟩⟩, rfl,
    fun n => Equiv.refl _, fun n a => ⟨rfl, rfl⟩⟩
  · rw [Matrix.map_apply, ← hidem, ← hmul, R.left_d]
  · rw [Matrix.map_apply, ← hidem, ← hmul, R.d_right]
  · refine funext fun a => ?_
    have h : ∀ c, ∑ b, R.d n a b * R.d (n + 1) b c = 0 := fun c => by
      have := congrFun (R.d_comp n (Pi.single c 1)) a
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, ← mul_assoc, ← hmul,
      Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_mul, ← map_sum, h, map_zero, zero_mul]
  · choose F hF hFv using fun b => hfree.1 (R.seq (n + 1) b) (v b) (hv b)
    have hker : ∀ i, R.d n *ᵥ (fun b => F b i) = 0 := fun i => funext fun a => by
      have hz := hfree.2 (∑ b, (F b).mapRange (R.d n a b * ·) (mul_zero _))
        (fun j => by
          simp only [Finsupp.finsetSum_apply, Finsupp.mapRange_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc, (hF b j).2])
        (by
          rw [← Finsupp.sum_finsetSum_index (fun j => by rw [map_zero, zero_mul])
            fun j x y => by rw [map_add, add_mul]]
          refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (congrFun h0 a)
          rw [hsum, hFv]
          rfl)
      have := Finsupp.ext_iff.1 hz i
      simpa [Matrix.mulVec, dotProduct] using this
    choose G hG hGd using fun i => R.exact n (fun b => F b i) (fun b => (hF b i).1) (hker i)
    let S : Finset ι := Finset.univ.biUnion fun b => (F b).support
    refine ⟨fun c => ∑ i ∈ S, φ (G i c * e (s i)) * g i, fun c => ?_, funext fun b => ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hidem, ← mul_assoc, ← hmul, ← mul_assoc, hG]
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← hFv b, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun b => (F b).support) (Finset.mem_univ b)) _
        (fun i _ => by rw [map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← mul_assoc, ← hmul]
      rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_mul]
      exact congrArg (φ · * g i) (show (R.d (n + 1) *ᵥ G i) b * e (s i) = F b i by
        rw [hGd]; exact (hF b i).2)
  · induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨a, ha, u, rfl⟩ := hr
      obtain ⟨v, hv, rfl⟩ := (R.mem_iff a).1 ha
      refine ⟨fun b => φ (v b) * u, fun b => by rw [← mul_assoc, ← hidem, ← hmul, hv], ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finset.sum_mul, hmul,
        mul_assoc]
    | zero => exact ⟨fun _ => 0, fun _ => mul_zero _, by simp [Matrix.mulVec, dotProduct]⟩
    | add r r' _ _ hr hr' =>
      obtain ⟨⟨v, hv, hvr⟩, ⟨v', hv', hvr'⟩⟩ := And.intro hr hr'
      exact ⟨v + v', fun b => by rw [Pi.add_apply, mul_add, hv, hv'],
        by rw [Matrix.mulVec_add, Pi.add_apply, hvr, hvr']⟩
    | smul c r _ hr =>
      obtain ⟨v, hv, hvr⟩ := hr
      exact ⟨c • v, fun b => by rw [Pi.smul_apply, mul_smul_comm, hv],
        by rw [Matrix.mulVec_smul, Pi.smul_apply, hvr]⟩
  · rintro ⟨v, -, rfl⟩
    exact sum_mem fun b _ => Submodule.subset_span ⟨_, R.d_zero_mem he b, v b, rfl⟩

/-- **Resolutions pass along isomorphisms.** -/
theorem exists_idemResolution_equiv (R : IdemResolution e deg z K) (ψ : T ≃ₐ[k] U)
    (hidem : ∀ w, ψ (e w) = e' (ext w)) (hdeg : ∀ n a, a ∈ deg n → ψ a ∈ deg' n) :
    ∃ R' : IdemResolution e' deg' (ext z) (ψ '' K),
      R'.len = R.len ∧ ∃ σ : ∀ n, R'.Term n ≃ R.Term n, ∀ n a,
        R'.seq n a = ext (R.seq n (σ n a)) ∧ R'.shift n a = R.shift n (σ n a) := by
  have hmv : ∀ n (v : R.Term (n + 1) → T),
      (R.d n).map ψ *ᵥ (fun b => ψ (v b)) = fun a => ψ ((R.d n *ᵥ v) a) := fun n v =>
    funext fun a => by simp [Matrix.mulVec, dotProduct]
  have hback : ∀ n (v : R.Term n → U), (fun b => ψ (ψ.symm (v b))) = v := fun n v =>
    funext fun b => ψ.apply_symm_apply _
  have hsymm : ∀ w u, e' (ext w) * u = u → e w * ψ.symm u = ψ.symm u := fun w u h => by
    apply ψ.injective
    rw [map_mul, hidem, ψ.apply_symm_apply, h]
  refine ⟨⟨R.len, R.Term, fun n a => ext (R.seq n a), R.shift, R.root, R.root_eq,
    congrArg ext R.seq_root, R.shift_root, R.isEmpty, fun n => (R.d n).map ψ,
    fun n a b => ?_, fun n a b => ?_, fun n a b => hdeg _ _ (R.d_mem n a b),
    fun n v => ?_, fun n v hv h0 => ?_, fun r => ⟨?_, ?_⟩⟩, rfl, fun n => Equiv.refl _, fun n a => ⟨rfl, rfl⟩⟩
  · rw [Matrix.map_apply, ← hidem, ← map_mul, R.left_d]
  · rw [Matrix.map_apply, ← hidem, ← map_mul, R.d_right]
  · rw [← hback _ v, hmv, hmv, R.d_comp]
    exact funext fun a => map_zero _
  · rw [← hback _ v, hmv] at h0
    obtain ⟨w, hw, hwv⟩ := R.exact n _ (fun b => hsymm _ _ (hv b))
      (funext fun a => ψ.injective ((congrFun h0 a).trans (map_zero ψ).symm))
    exact ⟨fun b => ψ (w b), fun b => by rw [← hidem, ← map_mul, hw],
      by rw [hmv, hwv]; exact hback _ v⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (R.mem_iff a).1 ha
    exact ⟨fun b => ψ (v b), fun b => by rw [← hidem, ← map_mul, hv],
      congrFun (hmv 0 v) R.root⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, (R.mem_iff _).2 ⟨fun b => ψ.symm (v b), fun b => hsymm _ _ (hv b), rfl⟩, ?_⟩
    conv_rhs => rw [← hback _ v, hmv]

end Map

section Cone

variable [GradedAlgebra deg] {z₁ : σ} {K₁ : Set T}

/-- The homogeneous part of a product with a homogeneous element on the left. -/
theorem proj_homogeneous_mul {j : ℤ} {a : T} (ha : a ∈ deg j) (i : ℤ) (b : T) :
    GradedAlgebra.proj deg i (a * b) = a * GradedAlgebra.proj deg (i - j) b := by
  simp only [GradedAlgebra.proj_apply]
  conv_lhs => rw [show i = j + (i - j) by ring]
  exact DirectSum.coe_decompose_mul_add_of_left_mem deg ha

/-- A homogeneous part is homogeneous. -/
theorem proj_mem_deg (i : ℤ) (b : T) : GradedAlgebra.proj deg i b ∈ deg i := by
  rw [GradedAlgebra.proj_apply]
  exact SetLike.coe_mem _

/-- A homogeneous element is its part. -/
theorem proj_of_mem_deg {i : ℤ} {a : T} (ha : a ∈ deg i) : GradedAlgebra.proj deg i a = a :=
  (GradedAlgebra.proj_apply deg i a).trans (DirectSum.decompose_of_mem_same deg ha)

/-- A map between two resolved submodules lifts to the resolutions. -/
theorem exists_idemResolution_lift (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0)
    (R : IdemResolution e deg z K) (R₁ : IdemResolution e deg z₁ K₁) {θ : T} {δ : ℤ}
    (hθl : e z * θ = θ) (hθr : θ * e z₁ = θ) (hθ : θ ∈ deg δ) (hmap : ∀ a ∈ K₁, θ * a ∈ K) :
    ∃ f : ∀ n, Matrix (R.Term n) (R₁.Term n) T,
      f 0 R.root R₁.root = θ ∧
      (∀ n a b, e (R.seq n a) * f n a b = f n a b) ∧
      (∀ n a b, f n a b * e (R₁.seq n b) = f n a b) ∧
      (∀ n a b, f n a b ∈ deg (R₁.shift n b + δ - R.shift n a)) ∧
      ∀ n v, R.d n *ᵥ (f (n + 1) *ᵥ v) = f n *ᵥ (R₁.d n *ᵥ v) := by
  classical
  let Ok : ∀ n, Matrix (R.Term n) (R₁.Term n) T → Prop := fun n f =>
    (∀ a b, e (R.seq n a) * f a b = f a b) ∧ (∀ a b, f a b * e (R₁.seq n b) = f a b) ∧
      ∀ a b, f a b ∈ deg (R₁.shift n b + δ - R.shift n a)
  let f₀ : Matrix (R.Term 0) (R₁.Term 0) T := fun _ _ => θ
  have hf₀ : Ok 0 f₀ := ⟨fun a b => by rw [R.root_eq a, R.seq_root]; exact hθl,
    fun a b => by rw [R₁.root_eq b, R₁.seq_root]; exact hθr,
    fun a b => by rw [R.root_eq a, R₁.root_eq b, R.shift_root, R₁.shift_root]; simpa using hθ⟩
  have step : ∀ n (f : Matrix (R.Term n) (R₁.Term n) T), Ok n f →
      (∀ b, ∃ w, (∀ c, e (R.seq (n + 1) c) * w c = w c) ∧
        R.d n *ᵥ w = fun a => (f * R₁.d n) a b) →
      ∃ g, Ok (n + 1) g ∧ R.d n * g = f * R₁.d n := by
    intro n f hf h
    choose w hw hwd using h
    refine ⟨Matrix.of fun c b => GradedAlgebra.proj deg (R₁.shift (n + 1) b + δ -
      R.shift (n + 1) c) (w b c) * e (R₁.seq (n + 1) b),
      ⟨fun c b => ?_, fun c b => by rw [Matrix.of_apply, mul_assoc, he], fun c b => ?_⟩, ?_⟩
    · rw [Matrix.of_apply, ← mul_assoc]
      conv_rhs => rw [← hw b c, proj_homogeneous_mul (he0 _), sub_zero]
    · simpa using SetLike.GradedMul.mul_mem (proj_mem_deg _ (w b c)) (he0 _)
    · ext a b
      have hsum := congrArg (GradedAlgebra.proj deg (R₁.shift (n + 1) b + δ - R.shift n a))
        (congrFun (hwd b) a)
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, map_sum] at hsum
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_congr rfl fun c _ => proj_of_mem_deg (deg := deg) (a := f a c * R₁.d n c b)
        (i := R₁.shift (n + 1) b + δ - R.shift n a) (by
          convert SetLike.GradedMul.mul_mem (hf.2.2 a c) (R₁.d_mem n c b) using 2
          omega)] at hsum
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, Finset.sum_congr rfl fun c _ => ?_, hsum, Finset.sum_mul]
      · exact Finset.sum_congr rfl fun c _ => by rw [mul_assoc, R₁.d_right]
      · rw [proj_homogeneous_mul (R.d_mem n a c)]
        congr 3
        omega
  have h0 : ∀ b, ∃ w, (∀ c, e (R.seq 1 c) * w c = w c) ∧
      R.d 0 *ᵥ w = fun a => (f₀ * R₁.d 0) a b := fun b => by
    obtain ⟨w, hw, hwd⟩ := (R.mem_iff _).1 (hmap _ (R₁.d_zero_mem he b))
    refine ⟨w, hw, funext fun a => ?_⟩
    rw [R.root_eq a, hwd, Matrix.mul_apply, Finset.sum_eq_single R₁.root
      (fun c _ hc => absurd (R₁.root_eq c) hc) (by simp)]
  have hsucc : ∀ n (f : Matrix (R.Term n) (R₁.Term n) T)
      (g : Matrix (R.Term (n + 1)) (R₁.Term (n + 1)) T), Ok (n + 1) g →
      R.d n * g = f * R₁.d n → ∀ b, ∃ w, (∀ c, e (R.seq (n + 2) c) * w c = w c) ∧
        R.d (n + 1) *ᵥ w = fun a => (g * R₁.d (n + 1)) a b := by
    intro n f g hg hfg b
    refine R.exact n _ (fun a => ?_) ?_
    · rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [← mul_assoc, hg.1]
    · have := R₁.d_comp n (Pi.single b (1 : T))
      rw [show (fun a => (g * R₁.d (n + 1)) a b) = (g * R₁.d (n + 1)) *ᵥ Pi.single b (1 : T) from
        funext fun a => by simp [Matrix.mulVec, dotProduct, Pi.single_apply],
        ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (R.d n), hfg, ← Matrix.mulVec_mulVec, this,
        Matrix.mulVec_zero]
  have all : ∀ n, ∃ p : Matrix (R.Term n) (R₁.Term n) T, Ok n p := fun n => ⟨0,
    fun a b => mul_zero _, fun a b => zero_mul _, fun a b => zero_mem _⟩
  let next : ∀ n, Matrix (R.Term n) (R₁.Term n) T →
      Matrix (R.Term (n + 1)) (R₁.Term (n + 1)) T := fun n f =>
    if h : ∃ g, Ok (n + 1) g ∧ R.d n * g = f * R₁.d n then h.choose else (all (n + 1)).choose
  let F : ∀ n, Matrix (R.Term n) (R₁.Term n) T := fun n => Nat.rec f₀ next n
  have hF : ∀ n, Ok n (F n) ∧ ∀ b, ∃ w, (∀ c, e (R.seq (n + 1) c) * w c = w c) ∧
      R.d n *ᵥ w = fun a => (F n * R₁.d n) a b := by
    intro n
    induction n with
    | zero => exact ⟨hf₀, h0⟩
    | succ n ih =>
      have h := step n (F n) ih.1 ih.2
      have hg : F (n + 1) = h.choose := dif_pos h
      rw [hg]
      exact ⟨h.choose_spec.1, hsucc n _ _ h.choose_spec.1 h.choose_spec.2⟩
  refine ⟨F, rfl, fun n => (hF n).1.1, fun n => (hF n).1.2.1, fun n => (hF n).1.2.2, fun n v => ?_⟩
  have h := step n (F n) (hF n).1 (hF n).2
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show F (n + 1) = h.choose from dif_pos h,
    h.choose_spec.2]

/-- **The cone of an injective map of resolved submodules.** -/
theorem exists_idemResolution_cone (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0)
    (R : IdemResolution e deg z K) (R₁ : IdemResolution e deg z₁ K₁) {θ : T} {δ : ℤ}
    (hθl : e z * θ = θ) (hθr : θ * e z₁ = θ) (hθ : θ ∈ deg δ) (hmap : ∀ a ∈ K₁, θ * a ∈ K)
    (hinj : ∀ v, e z₁ * v = v → θ * v ∈ K → v ∈ K₁) :
    ∃ R' : IdemResolution e deg z {r | ∃ a ∈ K, ∃ v, e z₁ * v = v ∧ r = a + θ * v},
      R'.len = max R.len (R₁.len + 1) ∧
        ∃ σ : ∀ n, R'.Term (n + 1) ≃ R.Term (n + 1) ⊕ R₁.Term n, ∀ n a,
          R'.seq (n + 1) a = Sum.elim (R.seq (n + 1)) (R₁.seq n) (σ n a) ∧
            R'.shift (n + 1) a =
              Sum.elim (R.shift (n + 1)) (fun b => R₁.shift n b + δ) (σ n a) := by
  classical
  obtain ⟨f, hf0, hfl, hfr, hfd, hfc⟩ := exists_idemResolution_lift he he0 R R₁ hθl hθr hθ hmap
  let Term : ℕ → Type := fun n => Nat.casesOn n (R.Term 0) fun m => R.Term (m + 1) ⊕ R₁.Term m
  let inst : ∀ n, Fintype (Term n) := fun n =>
    Nat.casesOn n (R.fintype 0) fun m => (inferInstance : Fintype (R.Term (m + 1) ⊕ R₁.Term m))
  let seq : ∀ n, Term n → σ := fun n =>
    Nat.casesOn n (R.seq 0) fun m => Sum.elim (R.seq (m + 1)) (R₁.seq m)
  let shift : ∀ n, Term n → ℤ := fun n =>
    Nat.casesOn n (R.shift 0) fun m => Sum.elim (R.shift (m + 1)) fun a => R₁.shift m a + δ
  let d : ∀ n, Matrix (Term n) (Term (n + 1)) T := fun n =>
    Nat.casesOn n (fun a => Sum.elim (R.d 0 a) (f 0 a)) fun m =>
      Matrix.fromBlocks (R.d (m + 1)) (f (m + 1)) 0 (-R₁.d m)
  have hd0 : ∀ v : R.Term 1 ⊕ R₁.Term 0 → T,
      d 0 *ᵥ v = R.d 0 *ᵥ (v ∘ Sum.inl) + f 0 *ᵥ (v ∘ Sum.inr) := fun v =>
    funext fun a => Fintype.sum_sum_type _
  have hds : ∀ m (v : R.Term (m + 2) ⊕ R₁.Term (m + 1) → T), d (m + 1) *ᵥ v =
      Sum.elim (R.d (m + 1) *ᵥ (v ∘ Sum.inl) + f (m + 1) *ᵥ (v ∘ Sum.inr))
        (-(R₁.d m *ᵥ (v ∘ Sum.inr))) := fun m v => by
    refine (Matrix.fromBlocks_mulVec _ _ _ _ v).trans ?_
    rw [Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec]
  have hlift : ∀ n v, R.d n *ᵥ (f (n + 1) *ᵥ v) = f n *ᵥ (R₁.d n *ᵥ v) := hfc
  have hf0v : ∀ u, (f 0 *ᵥ u) R.root = θ * u R₁.root := fun u => by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single R₁.root (fun c _ hc => absurd (R₁.root_eq c) hc) (by simp), hf0]
  refine ⟨@IdemResolution.mk _ _ _ _ _ _ e deg z _ (max R.len (R₁.len + 1)) Term inst seq shift
    R.root R.root_eq R.seq_root R.shift_root ?_ d ?_ ?_ ?_ ?_ ?_ ?_, rfl, ?_⟩
  · intro n hn
    rcases n with - | n
    · omega
    · exact ⟨Sum.elim (R.isEmpty _ (by omega)).false (R₁.isEmpty _ (by omega)).false⟩
  · intro n a b
    rcases n with - | n
    · rcases b with b | b
      exacts [R.left_d 0 a b, hfl 0 a b]
    · rcases a with a | a <;> rcases b with b | b
      · exact R.left_d _ a b
      · exact hfl _ a b
      · exact mul_zero _
      · show e (R₁.seq n a) * -R₁.d n a b = -R₁.d n a b
        rw [mul_neg, R₁.left_d]
  · intro n a b
    rcases n with - | n
    · rcases b with b | b
      exacts [R.d_right 0 a b, hfr 0 a b]
    · rcases a with a | a <;> rcases b with b | b
      · exact R.d_right _ a b
      · exact hfr _ a b
      · exact zero_mul _
      · show -R₁.d n a b * e (R₁.seq (n + 1) b) = -R₁.d n a b
        rw [neg_mul, R₁.d_right]
  · intro n a b
    rcases n with - | n
    · rcases b with b | b
      exacts [R.d_mem 0 a b, hfd 0 a b]
    · rcases a with a | a <;> rcases b with b | b
      · exact R.d_mem _ a b
      · exact hfd _ a b
      · exact zero_mem _
      · show -R₁.d n a b ∈ deg (R₁.shift (n + 1) b + δ - (R₁.shift n a + δ))
        rw [add_sub_add_right_eq_sub]
        exact neg_mem (R₁.d_mem n a b)
  · intro n v
    rcases n with - | n
    · rw [hd0, hds]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_add, Matrix.mulVec_neg,
        R.d_comp, hlift]
      abel
    · rw [hds, hds]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_add, Matrix.mulVec_neg,
        R.d_comp, R₁.d_comp, hlift]
      exact funext fun c => by rcases c with c | c <;> simp
  · intro n v hv h0
    suffices key : ∀ y, R₁.d n *ᵥ y = -(v ∘ Sum.inr) → (∀ b, e (R₁.seq (n + 1) b) * y b = y b) →
        R.d n *ᵥ (v ∘ Sum.inl) + f n *ᵥ (v ∘ Sum.inr) = 0 →
          ∃ w, (∀ b, e (seq (n + 2) b) * w b = w b) ∧ d (n + 1) *ᵥ w = v by
      rcases n with - | n
      · rw [hd0] at h0
        have hK : θ * v (Sum.inr R₁.root) ∈ K := by
          refine (R.mem_iff _).2 ⟨fun b => -v (Sum.inl b), fun b => ?_, ?_⟩
          · show e (R.seq 1 b) * -v (Sum.inl b) = _
            rw [mul_neg]
            exact congrArg Neg.neg (hv (Sum.inl b))
          · have h := congrFun h0 R.root
            rw [show (fun b => -v (Sum.inl b)) = -(v ∘ Sum.inl) from rfl, Matrix.mulVec_neg,
              Pi.neg_apply, neg_eq_iff_add_eq_zero]
            rw [Pi.add_apply, hf0v] at h
            exact h
        have hv0 : e z₁ * v (Sum.inr R₁.root) = v (Sum.inr R₁.root) := by
          have : e (R₁.seq 0 R₁.root) * v (Sum.inr R₁.root) = v (Sum.inr R₁.root) :=
            hv (Sum.inr R₁.root)
          rwa [R₁.seq_root] at this
        obtain ⟨y, hy, hyd⟩ := (R₁.mem_iff _).1 (hinj _ hv0 hK)
        refine key (-y) ?_ (fun b => by rw [Pi.neg_apply, mul_neg, hy]) h0
        refine funext fun a => ?_
        rw [R₁.root_eq a, Matrix.mulVec_neg, Pi.neg_apply, hyd]
        rfl
      · rw [hds] at h0
        have h1 : R₁.d n *ᵥ (v ∘ Sum.inr) = 0 := funext fun a => by
          simpa using congrFun h0 (Sum.inr a)
        obtain ⟨y, hy, hyd⟩ := R₁.exact n _ (fun b => hv (Sum.inr b)) h1
        refine key (-y) ?_ (fun b => by rw [Pi.neg_apply, mul_neg, hy])
          (funext fun a => by simpa using congrFun h0 (Sum.inl a))
        rw [Matrix.mulVec_neg, hyd]
        rfl
    intro y hy hye h1
    obtain ⟨x, hx, hxd⟩ := R.exact n (v ∘ Sum.inl - f (n + 1) *ᵥ y) (fun b => by
      rw [Pi.sub_apply, mul_sub, Function.comp_apply,
        show e (R.seq (n + 1) b) * v (Sum.inl b) = v (Sum.inl b) from hv (Sum.inl b),
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      simp only [← mul_assoc, hfl]) (by
      rw [Matrix.mulVec_sub, hlift, hy, Matrix.mulVec_neg, sub_neg_eq_add, h1])
    refine ⟨Sum.elim x y, fun b => by rcases b with b | b <;> [exact hx b; exact hye b], ?_⟩
    rw [hds]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hxd, hy, neg_neg, sub_add_cancel]
    exact Sum.elim_comp_inl_inr v
  · intro r
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (R.mem_iff a).1 ha
      refine ⟨Sum.elim x fun _ => v, fun b => ?_, ?_⟩
      · rcases b with b | b
        · exact hx b
        · show e (R₁.seq 0 b) * v = v
          rw [R₁.root_eq b, R₁.seq_root, hv]
      · rw [hd0, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, hf0v]
    · rintro ⟨v, hv, rfl⟩
      have hv0 : e z₁ * v (Sum.inr R₁.root) = v (Sum.inr R₁.root) := by
        have : e (R₁.seq 0 R₁.root) * v (Sum.inr R₁.root) = v (Sum.inr R₁.root) :=
          hv (Sum.inr R₁.root)
        rwa [R₁.seq_root] at this
      refine ⟨_, (R.mem_iff _).2 ⟨v ∘ Sum.inl, fun b => hv (Sum.inl b), rfl⟩,
        v (Sum.inr R₁.root), hv0, ?_⟩
      rw [hd0, Pi.add_apply, hf0v]
      rfl
  · exact ⟨fun n => Equiv.refl _, fun n a => ⟨rfl, rfl⟩⟩

end Cone

end FloerLinks

end
