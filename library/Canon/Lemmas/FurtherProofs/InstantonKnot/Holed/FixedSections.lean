/-
Homomorphisms between flat connections which are fixed by two translations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.QuarterTurns

/-!
# Homomorphisms between flat connections

Let `f : X → M` be a local homeomorphism from a simply connected space, and let `τ` and `τ'` be
commuting maps of `X` over `M`.  Let the bundle of a flat connection over `M` have anticommuting
parallel sections along `f` with square `-1`, each of which is fixed by one of the maps while the
other one changes its sign.  Then for every other flat connection there is one homomorphism of
length one along `f` which both maps fix, up to the sign.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTwistedAlong`: the two parallel sections.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTwistedAlong.exists_fixed`: the homomorphism.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {X : Type*}
  [TopologicalSpace X] {f : X → M}

omit [FiniteDimensional ℝ E] in
/-- The sum of parallel sections along a map. -/
theorem MetricBundle.IsParallelAlong.add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : MetricBundle T V} {u v : X → V} (hu : F.IsParallelAlong f u) (hv : F.IsParallelAlong f v) :
    F.IsParallelAlong f fun x => u x + v x := fun x => by
  obtain ⟨s, hs, hus⟩ := hu x
  obtain ⟨t, ht, hvt⟩ := hv x
  exact ⟨fun y => s y + t y, hs.mp (ht.mono fun y h1 h2 => h2.add h1),
    hus.mp (hvt.mono fun z h1 h2 => congrArg₂ (· + ·) h2 h1)⟩

omit [FiniteDimensional ℝ E] in
/-- The multiples of a parallel section along a map. -/
theorem MetricBundle.IsParallelAlong.const_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {u : X → V}
    (hu : F.IsParallelAlong f u) (r : ℝ) : F.IsParallelAlong f fun x => r • u x := fun x => by
  obtain ⟨s, hs, hus⟩ := hu x
  exact ⟨fun y => r • s y, hs.mono fun y h => h.const_smul r, hus.mono fun z => congrArg (r • ·)⟩

omit [FiniteDimensional ℝ E] in
/-- The product of parallel sections along a map. -/
theorem IsParallelPairing.isParallelAlong {V V' V'' : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    [FiniteDimensional ℝ V''] {F : MetricBundle T V} {F' : MetricBundle T V'}
    {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    {u : X → V} {v : X → V'} (hu : F.IsParallelAlong f u) (hv : F'.IsParallelAlong f v) :
    F''.IsParallelAlong f fun x => B (u x) (v x) := fun x => by
  obtain ⟨s, hs, hus⟩ := hu x
  obtain ⟨t, ht, hvt⟩ := hv x
  refine ⟨fun y => B (s y) (t y), ?_, ?_⟩
  · filter_upwards [hs, ht] with y h1 h2
    refine ⟨hB.isSmoothAt h1.1 h2.1, PiLp.ext fun i => ?_⟩
    have h3 : F.deriv i s y = 0 := congrArg (fun a : PiLp 2 fun _ : Fin n => V => a i) h1.2
    have h4 : F'.deriv i t y = 0 := congrArg (fun a : PiLp 2 fun _ : Fin n => V' => a i) h2.2
    exact (hB.deriv h1.1.isDiffAt h2.1.isDiffAt i).trans (by simp [h3, h4])
  · filter_upwards [hus, hvt] with z h1 h2
    rw [h1, h2]

/-- The parallel sections `p` and `q` of the bundle along the map `f` are anticommuting square roots
of `-1`, the map `τ` fixes `p` and changes the sign of `q`, and for `τ'` it is the other way
round. -/
structure QuaternionBundle.IsTwistedAlong (F : QuaternionBundle T) (f : X → M) (τ τ' : X → X)
    (p q : X → ℍ[ℝ]) : Prop where
  isParallelAlong_left : F.IsParallelAlong f p
  isParallelAlong_right : F.IsParallelAlong f q
  left_mul_left (x : X) : p x * p x = -1
  right_mul_right (x : X) : q x * q x = -1
  right_mul_left (x : X) : q x * p x = -(p x * q x)
  left_apply (x : X) : p (τ x) = p x
  right_apply (x : X) : q (τ x) = -q x
  left_apply' (x : X) : p (τ' x) = -p x
  right_apply' (x : X) : q (τ' x) = q x

/-- The basis of the quaternions at a point. -/
def QuaternionBundle.IsTwistedAlong.basis {F : QuaternionBundle T} {τ τ' : X → X} {p q : X → ℍ[ℝ]}
    (h : F.IsTwistedAlong f τ τ' p q) (x : X) : QuaternionAlgebra.Basis ℍ[ℝ] (-1 : ℝ) 0 (-1) where
  i := p x
  j := q x
  k := p x * q x
  i_mul_i := by simp [h.left_mul_left]
  j_mul_j := by simp [h.right_mul_right]
  i_mul_j := rfl
  j_mul_i := by simp [h.right_mul_left]

variable {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {hA : F.IsConnection A}
  {hB : F.IsConnection B} {τ τ' : X → X} {p q : X → ℍ[ℝ]}

/-- **The homomorphism** which both translations fix. -/
theorem QuaternionBundle.IsTwistedAlong.exists_fixed [I.Boundaryless] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (h : (F.recentre hB.1).IsTwistedAlong f τ τ' p q)
    (hf : IsLocalHomeomorph f) (hτ : Continuous τ) (hτ' : Continuous τ') (hfτ : ∀ x, f (τ x) = f x)
    (hfτ' : ∀ x, f (τ' x) = f x) (hc : ∀ x, τ (τ' x) = τ' (τ x))
    (hA0 : ∀ i j x, F.curvature A i j x = 0) (hB0 : ∀ i j x, F.curvature B i j x = 0) :
    ∃ u : X → ℍ[ℝ], (F.between hA hB).IsParallelAlong f u ∧ (∀ x, ‖u x‖ = 1) ∧
      ∀ v, (F.between hA hB).IsParallelAlong f v →
        (((∀ x, v (τ x) = v x) ∧ ∀ x, v (τ' x) = v x) ↔ ∃ r : ℝ, v = fun x => r • u x) := by
  set G := F.between hA hB
  have hfc := hf.continuous
  have h0 (x : X) : ∀ᶠ y in 𝓝 (f x), ∀ i j, G.curvatureMap i j y = 0 :=
    .of_forall fun y i j => ContinuousLinearMap.ext fun q => by
      rw [curvatureMap_between, hA0, hB0, zero_mul, mul_zero, sub_zero]
      rfl
  let x₀ : X := Classical.arbitrary X
  choose s hs hs0 using G.exists_isParallelAlong hfc h0 x₀
  have hext {v : X → ℍ[ℝ]} (hv : G.IsParallelAlong f v) {c : ℍ[ℝ]} (h1 : v x₀ = c) : v = s c :=
    hv.ext (hs c) hfc (h1.trans (hs0 c).symm)
  have hcomp {σ : X → X} (hσ : Continuous σ) (hfσ : ∀ x, f (σ x) = f x) {v : X → ℍ[ℝ]}
      (hv : G.IsParallelAlong f v) : G.IsParallelAlong f (v ∘ σ) := by
    have h1 := hv.comp hσ
    rwa [show f ∘ σ = f from funext hfσ] at h1
  let L (x : X) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun v := s v x
      map_add' v w := (congrFun (hext ((hs v).add (hs w)) (by rw [hs0, hs0])) x).symm
      map_smul' r v := (congrFun (hext ((hs v).const_smul r) (by rw [hs0])) x).symm }
  have hmul {q : X → ℍ[ℝ]} (hq : (F.recentre hB.1).IsParallelAlong f q) (v : ℍ[ℝ]) (x : X) :
      s (v * q x₀) x = s v x * q x :=
    (congrFun (hext ((isParallelPairing_between hA hB).isParallelAlong (hs v) hq)
      (by rw [hs0]; rfl)) x).symm
  have hnorm (v : ℍ[ℝ]) (x : X) : ‖s v x‖ = ‖v‖ := ((hs v).norm_eq hf x x₀).trans (by rw [hs0])
  obtain ⟨c, hc1, hc2⟩ := exists_fixed_iff (h.basis x₀) (L := L (τ x₀)) (L' := L (τ' x₀))
    (fun v => hnorm v _) (fun v => hnorm v _)
    (fun v => (hmul h.isParallelAlong_left v _).trans (by rw [h.left_apply]; rfl))
    (fun v => (hmul h.isParallelAlong_right v _).trans (by rw [h.right_apply, mul_neg]; rfl))
    (fun v => (hmul h.isParallelAlong_left v _).trans (by rw [h.left_apply', mul_neg]; rfl))
    (fun v => (hmul h.isParallelAlong_right v _).trans (by rw [h.right_apply']; rfl))
    fun v => by
      have h1 := congrFun (hext (hcomp hτ' hfτ' (hs v)) rfl) (τ x₀)
      have h2 := congrFun (hext (hcomp hτ hfτ (hs v)) rfl) (τ' x₀)
      exact h1.symm.trans ((congrArg (s v) (hc x₀).symm).trans h2)
  refine ⟨s c, hs c, fun x => (hnorm c x).trans hc1, fun v hv => ?_⟩
  have hfix {σ : X → X} (hσ : Continuous σ) (hfσ : ∀ x, f (σ x) = f x) :
      (∀ x, v (σ x) = v x) ↔ L (σ x₀) (v x₀) = v x₀ := by
    have h1 : L (σ x₀) (v x₀) = v (σ x₀) := (congrFun (hext hv rfl) _).symm
    rw [h1]
    exact ⟨fun h => h x₀, fun h => congrFun ((hext (hcomp hσ hfσ hv) h).trans (hext hv rfl).symm)⟩
  rw [hfix hτ hfτ, hfix hτ' hfτ', hc2]
  refine exists_congr fun r => ⟨fun h1 => ?_, fun h1 => h1 ▸ congrArg (r • ·) (hs0 c)⟩
  exact (hext hv h1).trans (hext ((hs c).const_smul r) (congrArg (r • ·) (hs0 c))).symm

end FurtherProofs.InstantonKnot
