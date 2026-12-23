/-
Quasi-isomorphisms on the stalks of sheaves of smooth maps.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.Gluing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Stalks of sheaves of smooth maps

The smooth maps from all manifolds to a real vector space form a sheaf of modules over the smooth
functions, and it is determined near a point by its stalks, the germs at zero of the maps from the
Euclidean spaces.  A map of complexes of such sheaves is a quasi-isomorphism of complexes of sheaves
when it is one on the stalks.  By a partition of unity this is the same as a quasi-isomorphism on
the maps from every manifold.

## Main definitions and statements

* `SmoothStalks.IsSheaf`: sheaves of maps from all manifolds to a real vector space.
* `SmoothStalks.stalk`: their stalks.
* `SmoothStalks.isQuasiIsoOn_iff_stalk`: quasi-isomorphisms on the stalks.
-/

open Set Filter Manifold Topology
open scoped ContDiff

noncomputable section

namespace SmoothStalks

/-- The Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Near zero a smooth map with values in a given neighbourhood is the identity. -/
theorem exists_shrink {d : ℕ} {W : Set (Space d)} (hW : W ∈ 𝓝 0) : ∃ ψ : Space d → Space d,
    ContMDiff (𝓡 d) (𝓡 d) ∞ ψ ∧ (∀ y, ψ y ∈ W) ∧ ∀ᶠ y in 𝓝 0, ψ y = y := by
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  let χ : ContDiffBump (0 : Space d) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  refine ⟨fun y => χ y • y, (χ.contDiff.smul contDiff_id).contMDiff, fun y => hεW ?_, ?_⟩
  · by_cases hy : y ∈ Metric.ball (0 : Space d) (ε / 2)
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
      rw [mem_ball_zero_iff] at hy
      calc χ y * ‖y‖ ≤ 1 * ‖y‖ := by gcongr; exact χ.le_one
        _ < ε := by linarith
    · have : χ y = 0 := by
        rw [← Function.notMem_support, χ.support_eq]
        exact hy
      simpa [this] using hε
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy]
    exact one_smul ℝ y

/-- Smooth maps between a manifold and the Euclidean space that are inverse to each other near a
given point. -/
theorem exists_local_inverse {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Space d) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] (t₀ : N) : ∃ (ψ : Space d → N) (θ : N → Space d),
      ContMDiff (𝓡 d) (𝓡 d) ∞ ψ ∧ ContMDiff (𝓡 d) (𝓡 d) ∞ θ ∧ θ t₀ = 0 ∧
        ∀ᶠ t in 𝓝 t₀, ψ (θ t) = t := by
  let φ := chartAt (Space d) t₀
  have ht₀ : t₀ ∈ φ.source := mem_chart_source _ t₀
  obtain ⟨κ, hκ, hκW, hκ1⟩ := exists_shrink (d := d) (W := {y | φ t₀ + y ∈ φ.target})
    ((continuous_const.add continuous_id).continuousAt.eventually_mem
      (φ.open_target.mem_nhds (by simpa using φ.map_source ht₀)))
  let χ : SmoothBumpFunction (𝓡 d) t₀ := Classical.arbitrary _
  have hφ : ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun t => φ t - φ t₀) φ.source :=
    (contMDiffOn_chart (I := 𝓡 d)).sub contMDiffOn_const
  have hθ := χ.contMDiff_smul hφ
  refine ⟨fun y => φ.symm (φ t₀ + κ y), fun t => χ t • (φ t - φ t₀), ?_, hθ, by simp, ?_⟩
  · exact (contMDiffOn_chart_symm (I := 𝓡 d)).comp_contMDiff (contMDiff_const.add hκ) hκW
  · have h1 : Tendsto (fun t => χ t • (φ t - φ t₀)) (𝓝 t₀) (𝓝 0) := by
      have := hθ.continuous.tendsto t₀
      simpa using this
    filter_upwards [h1.eventually hκ1, χ.eventuallyEq_one, φ.open_source.mem_nhds ht₀]
      with t h2 h3 h4
    have h5 : χ t • (φ t - φ t₀) = φ t - φ t₀ := by rw [h3]; exact one_smul ℝ _
    rw [h2, h5, add_sub_cancel, φ.left_inv h4]

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

/-- The sets `C d N` of maps from the manifolds `N` of dimension `d` to a real vector space form a
**sheaf of modules over the smooth functions**. -/
structure IsSheaf (S : Submodule ℝ A) (C : ∀ (d : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (Space d) N], Set (N → A)) : Prop where
  /-- The values lie in the subspace. -/
  apply_mem : ∀ {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (Space d) N] {c : N → A},
    c ∈ C d N → ∀ t, c t ∈ S
  /-- Smooth maps pull back. -/
  comp_mem : ∀ {d d' : ℕ} {N N' : Type} [TopologicalSpace N] [ChartedSpace (Space d) N]
    [TopologicalSpace N'] [ChartedSpace (Space d') N'] {c : N → A}, c ∈ C d N → ∀ ψ : N' → N,
      ContMDiff (𝓡 d') (𝓡 d) ∞ ψ → (fun t => c (ψ t)) ∈ C d' N'
  /-- Membership is local. -/
  of_eventuallyEq : ∀ {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (Space d) N]
    {c : N → A}, (∀ t₀, ∃ c' ∈ C d N, c =ᶠ[𝓝 t₀] c') → c ∈ C d N
  /-- Zero is a member. -/
  zero_mem : ∀ {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (Space d) N],
    (fun _ => 0) ∈ C d N
  /-- The members form a module over the smooth functions. -/
  smul_add_mem : ∀ {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (Space d) N]
    {c c' : N → A}, c ∈ C d N → c' ∈ C d N → ∀ χ : N → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ χ →
      (fun t => χ t • c t + c' t) ∈ C d N

variable {S : Submodule ℝ A} {S' : Submodule ℝ B}
  {C : ∀ (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Space d) N], Set (N → A)}
  {D : ∀ (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Space d) N], Set (N → B)}

/-- Pairs of members of two sheaves. -/
theorem IsSheaf.prod (hC : IsSheaf S C) (hD : IsSheaf S' D) :
    IsSheaf (S.prod S') fun d N _ _ => {c : N → A × B | (fun t => (c t).1) ∈ C d N ∧
      (fun t => (c t).2) ∈ D d N} where
  apply_mem hc t := ⟨hC.apply_mem hc.1 t, hD.apply_mem hc.2 t⟩
  comp_mem hc ψ hψ := ⟨hC.comp_mem hc.1 ψ hψ, hD.comp_mem hc.2 ψ hψ⟩
  of_eventuallyEq h := by
    constructor
    · refine hC.of_eventuallyEq fun t₀ => ?_
      obtain ⟨c', hc', h⟩ := h t₀
      exact ⟨_, hc'.1, h.mono fun t ht => congrArg Prod.fst ht⟩
    · refine hD.of_eventuallyEq fun t₀ => ?_
      obtain ⟨c', hc', h⟩ := h t₀
      exact ⟨_, hc'.2, h.mono fun t ht => congrArg Prod.snd ht⟩
  zero_mem := ⟨hC.zero_mem, hD.zero_mem⟩
  smul_add_mem hc hc' χ hχ := ⟨hC.smul_add_mem hc.1 hc'.1 χ hχ, hD.smul_add_mem hc.2 hc'.2 χ hχ⟩

section Glue

variable {d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (Space d) N]
  [IsManifold (𝓡 d) ∞ N] [T2Space N] [SecondCountableTopology N]

/-- **Local members with values in convex sets give a global one.** -/
theorem IsSheaf.exists_forall_mem (hC : IsSheaf S C) {T : N → Set A} (hT : ∀ t, Convex ℝ (T t))
    (h : ∀ t₀, ∃ c ∈ C d N, ∀ᶠ t in 𝓝 t₀, c t ∈ T t) : ∃ c ∈ C d N, ∀ t, c t ∈ T t := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (Space d) N
  choose c hc hcT using h
  choose W hW hWo ht using fun t₀ => eventually_nhds_iff.1 (hcT t₀)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 d) isClosed_univ W hWo
    fun t _ => mem_iUnion.2 ⟨t, ht t⟩
  refine ⟨fun t => ∑ᶠ i, ρ i t • c i t, hC.of_eventuallyEq fun t₀ => ?_, fun t => ?_⟩
  · refine ⟨fun t => ∑ i ∈ ρ.fintsupport t₀, ρ i t • c i t, ?_,
      (ρ.eventually_finsupport_subset t₀).mono fun t ht => ?_⟩
    · classical
      induction ρ.fintsupport t₀ using Finset.induction_on with
      | empty => simpa using hC.zero_mem
      | insert i s hi hs =>
        simp only [Finset.sum_insert hi]
        exact hC.smul_add_mem (hc i) hs _ (ρ i).contMDiff
    · refine finsum_eq_sum_of_support_subset _ fun i hi =>
        ht ((ρ.mem_finsupport t).2 fun h0 => hi ?_)
      exact (congrArg (· • c i t) h0).trans (zero_smul ℝ _)
  · exact (hT t).finsum_mem (fun i => ρ.nonneg i t) (ρ.sum_eq_one (mem_univ t)) fun i hi =>
      hW i t (hρ i (subset_tsupport _ hi))

end Glue

/-- The stalk at zero: the germs of the members on the Euclidean space of dimension `d`. -/
def stalk (C : ∀ (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Space d) N], Set (N → A))
    (d : ℕ) : Set (Germ (𝓝 (0 : Space d)) A) :=
  {c | ∃ c' ∈ C d (Space d), c = c'}

variable {S : ℤ → Submodule ℝ A} {S' : ℤ → Submodule ℝ B}
  {C : ℤ → ∀ (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Space d) N], Set (N → A)}
  {D : ℤ → ∀ (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Space d) N], Set (N → B)}

/-- **A quasi-isomorphism on the stalks is one on the maps from every manifold, and conversely.** -/
theorem isQuasiIsoOn_iff_stalk (hC : ∀ m, IsSheaf (S m) (C m)) (hD : ∀ m, IsSheaf (S' m) (D m))
    {dC : ℤ → A → A}
    (hdC : ∀ m (r : ℝ), ∀ a ∈ S m, ∀ a' ∈ S m, dC m (r • a + a') = r • dC m a + dC m a')
    {dD : ℤ → B → B}
    (hdD : ∀ m (r : ℝ), ∀ b ∈ S' m, ∀ b' ∈ S' m, dD m (r • b + b') = r • dD m b + dD m b')
    {f : A → B} (hf : ∀ m (r : ℝ), ∀ a ∈ S m, ∀ a' ∈ S m, f (r • a + a') = r • f a + f a') :
    (∀ (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Space d) N] [IsManifold (𝓡 d) ∞ N]
      [T2Space N] [SecondCountableTopology N],
      IsQuasiIsoOn (fun m => C m d N) (fun m c t => dC m (c t)) (fun m => D m d N)
        (fun m b t => dD m (b t)) fun c t => f (c t)) ↔
    ∀ d, IsQuasiIsoOn (fun m => stalk (C m) d) (fun m => Germ.map (dC m)) (fun m => stalk (D m) d)
      (fun m => Germ.map (dD m)) (Germ.map f) := by
  constructor
  · intro h d
    have h := h d (Space d)
    refine ⟨⟨fun m => ⟨_, h.source.zero_mem m, rfl⟩, ?_, ?_, ?_, ?_⟩,
      ⟨fun m => ⟨_, h.target.zero_mem m, rfl⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨_, h.source.sub_mem m a ha b hb, rfl⟩
    · rintro m _ ⟨a, ha, rfl⟩
      exact ⟨_, h.source.d_mem m a ha, rfl⟩
    · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg _ (h.source.d_sub m a ha b hb)
    · rintro m _ ⟨a, ha, rfl⟩
      exact congrArg _ (h.source.d_d m a ha)
    · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨_, h.target.sub_mem m a ha b hb, rfl⟩
    · rintro m _ ⟨a, ha, rfl⟩
      exact ⟨_, h.target.d_mem m a ha, rfl⟩
    · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg _ (h.target.d_sub m a ha b hb)
    · rintro m _ ⟨a, ha, rfl⟩
      exact congrArg _ (h.target.d_d m a ha)
    · rintro m _ ⟨a, ha, rfl⟩
      exact ⟨_, h.map_mem m a ha, rfl⟩
    · rintro m _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg _ (h.map_sub m a ha b hb)
    · rintro m _ ⟨a, ha, rfl⟩
      exact congrArg _ (h.map_d m a ha)
    · rintro m _ ⟨x, hx, rfl⟩ hx0
      obtain ⟨ψ, hψ, hψW, hψ0⟩ := exists_shrink (Germ.coe_eq.1 hx0)
      obtain ⟨c, hc, hc0, y, hy, e⟩ := h.exists_cocycle m _ ((hD m).comp_mem hx ψ hψ)
        (funext fun t => hψW t)
      refine ⟨_, ⟨c, hc, rfl⟩, congrArg _ hc0, _, ⟨y, hy, rfl⟩, Eq.trans ?_ (congrArg Germ.ofFun e)⟩
      exact Germ.coe_eq.2 (hψ0.mono fun t ht => by simp [ht])
    · rintro m _ ⟨c, hc, rfl⟩ hc0 _ ⟨y, hy, rfl⟩ hcy
      obtain ⟨ψ, hψ, hψW, hψ0⟩ := exists_shrink ((Germ.coe_eq.1 hc0).and (Germ.coe_eq.1 hcy))
      obtain ⟨b, hb, e⟩ := h.exists_primitive m _ ((hC m).comp_mem hc ψ hψ)
        (funext fun t => (hψW t).1) _ ((hD (m - 1)).comp_mem hy ψ hψ) (funext fun t => (hψW t).2)
      refine ⟨_, ⟨b, hb, rfl⟩, (congrArg _ e).trans ?_⟩
      exact Germ.coe_eq.2 (hψ0.mono fun t ht => by simp [ht])
  · intro h d N _ _ _ _ _
    have h := h d
    choose L hL using fun m => FamilyGluing.exists_linear (hdC m)
    choose L' hL' using fun m => FamilyGluing.exists_linear (hdD m)
    choose G hG using fun m => FamilyGluing.exists_linear (hf m)
    choose ψ θ hψ hθ hθ0 hψθ using exists_local_inverse (d := d) (N := N)
    have hev (t₀ : N) {P : Space d → Prop} (hP : ∀ᶠ y in 𝓝 0, P y) : ∀ᶠ t in 𝓝 t₀, P (θ t₀ t) := by
      have h1 := (hθ t₀).continuous.tendsto t₀
      rw [hθ0] at h1
      exact h1.eventually hP
    have hat (t₀ : N) {P : Space d → Prop} (hP : ∀ᶠ y in 𝓝 0, P y) : P (θ t₀ t₀) :=
      (hev t₀ hP).self_of_nhds
    have hst (t₀ : N) : ψ t₀ (θ t₀ t₀) = t₀ := (hψθ t₀).self_of_nhds
    have hpC {m} {c : N → A} (hc : c ∈ C m d N) (t₀ : N) :
        ((fun y => c (ψ t₀ y) : Space d → A) : Germ (𝓝 (0 : Space d)) A) ∈ stalk (C m) d :=
      ⟨_, (hC m).comp_mem hc _ (hψ t₀), rfl⟩
    have hpD {m} {b : N → B} (hb : b ∈ D m d N) (t₀ : N) :
        ((fun y => b (ψ t₀ y) : Space d → B) : Germ (𝓝 (0 : Space d)) B) ∈ stalk (D m) d :=
      ⟨_, (hD m).comp_mem hb _ (hψ t₀), rfl⟩
    refine ⟨⟨fun m => (hC m).zero_mem, fun m a ha b hb => ?_, fun m a ha => ?_,
      fun m a ha b hb => ?_, fun m a ha => ?_⟩, ⟨fun m => (hD m).zero_mem, fun m a ha b hb => ?_,
      fun m a ha => ?_, fun m a ha b hb => ?_, fun m a ha => ?_⟩, fun m a ha => ?_,
      fun m a ha b hb => ?_, fun m a ha => ?_, fun m x hx hx0 => ?_, fun m c hc hc0 y hy hcy => ?_⟩
    · convert (hC m).smul_add_mem hb ha (fun _ => -1) contMDiff_const using 2 with t
      simp [sub_eq_neg_add]
    · refine (hC (m + 1)).of_eventuallyEq fun t₀ => ?_
      obtain ⟨e, he, h1⟩ := h.source.d_mem m _ (hpC ha t₀)
      refine ⟨_, (hC (m + 1)).comp_mem he _ (hθ t₀), ?_⟩
      filter_upwards [hψθ t₀, hev t₀ (Germ.coe_eq.1 h1)] with t h2 h3
      exact (congrArg (fun s => dC m (a s)) h2).symm.trans h3
    · funext t
      have h1 := (hC m).apply_mem ha t
      have h2 := (hC m).apply_mem hb t
      simp only [Pi.sub_apply, hL m _ h1, hL m _ h2, hL m _ ((S m).sub_mem h1 h2), map_sub]
    · funext t
      have h1 := hat t (Germ.coe_eq.1 (h.source.d_d m _ (hpC ha t)))
      exact (congrArg (fun s => dC (m + 1) (dC m (a s))) (hst t)).symm.trans h1
    · convert (hD m).smul_add_mem hb ha (fun _ => -1) contMDiff_const using 2 with t
      simp [sub_eq_neg_add]
    · refine (hD (m + 1)).of_eventuallyEq fun t₀ => ?_
      obtain ⟨e, he, h1⟩ := h.target.d_mem m _ (hpD ha t₀)
      refine ⟨_, (hD (m + 1)).comp_mem he _ (hθ t₀), ?_⟩
      filter_upwards [hψθ t₀, hev t₀ (Germ.coe_eq.1 h1)] with t h2 h3
      exact (congrArg (fun s => dD m (a s)) h2).symm.trans h3
    · funext t
      have h1 := (hD m).apply_mem ha t
      have h2 := (hD m).apply_mem hb t
      simp only [Pi.sub_apply, hL' m _ h1, hL' m _ h2, hL' m _ ((S' m).sub_mem h1 h2), map_sub]
    · funext t
      have h1 := hat t (Germ.coe_eq.1 (h.target.d_d m _ (hpD ha t)))
      exact (congrArg (fun s => dD (m + 1) (dD m (a s))) (hst t)).symm.trans h1
    · refine (hD m).of_eventuallyEq fun t₀ => ?_
      obtain ⟨e, he, h1⟩ := h.map_mem m _ (hpC ha t₀)
      refine ⟨_, (hD m).comp_mem he _ (hθ t₀), ?_⟩
      filter_upwards [hψθ t₀, hev t₀ (Germ.coe_eq.1 h1)] with t h2 h3
      exact (congrArg (fun s => f (a s)) h2).symm.trans h3
    · funext t
      have h1 := (hC m).apply_mem ha t
      have h2 := (hC m).apply_mem hb t
      simp only [Pi.sub_apply, hG m _ h1, hG m _ h2, hG m _ ((S m).sub_mem h1 h2), map_sub]
    · funext t
      have h1 := hat t (Germ.coe_eq.1 (h.map_d m _ (hpC ha t)))
      exact (congrArg (fun s => f (dC m (a s))) (hst t)).symm.trans
        (h1.trans (congrArg (fun s => dD m (f (a s))) (hst t)))
    · have h1 := ((hC m).prod (hD (m - 1))).exists_forall_mem (d := d) (N := N)
        (T := fun t => {p | p.1 ∈ S m ∧ p.2 ∈ S' (m - 1) ∧ dC m p.1 = 0 ∧
          f p.1 - x t = dD (m - 1) p.2}) (fun t p hp q hq r s hr hs hrs => ?_) fun t₀ => ?_
      · obtain ⟨p, ⟨hp, hp'⟩, h2⟩ := h1
        exact ⟨_, hp, funext fun t => (h2 t).2.2.1, _, hp', funext fun t => (h2 t).2.2.2⟩
      · obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
        obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
        have h1 := (S m).add_mem ((S m).smul_mem r hp1) ((S m).smul_mem s hq1)
        have h2 := (S' (m - 1)).add_mem ((S' (m - 1)).smul_mem r hp2) ((S' (m - 1)).smul_mem s hq2)
        refine ⟨h1, h2, ?_, ?_⟩
        · show dC m (r • p.1 + s • q.1) = 0
          rw [hL m _ h1, map_add, map_smul, map_smul, ← hL m _ hp1, ← hL m _ hq1, hp3, hq3]
          simp
        · show f (r • p.1 + s • q.1) - x t = dD (m - 1) (r • p.2 + s • q.2)
          rw [hL' _ _ h2, map_add, map_smul, map_smul, ← hL' _ _ hp2, ← hL' _ _ hq2, ← hp4, ← hq4,
            hG m _ h1, map_add, map_smul, map_smul, ← hG m _ hp1, ← hG m _ hq1]
          conv_lhs => rw [← one_smul ℝ (x t), ← hrs]
          module
      · obtain ⟨_, ⟨c, hc, rfl⟩, hc0, _, ⟨y, hy, rfl⟩, e⟩ := h.exists_cocycle m _ (hpD hx t₀)
          (congrArg Germ.ofFun (funext fun y => congrFun hx0 (ψ t₀ y)))
        refine ⟨fun t => (c (θ t₀ t), y (θ t₀ t)), ⟨(hC m).comp_mem hc _ (hθ t₀),
          (hD (m - 1)).comp_mem hy _ (hθ t₀)⟩, ?_⟩
        filter_upwards [hψθ t₀, hev t₀ (Germ.coe_eq.1 hc0), hev t₀ (Germ.coe_eq.1 e)]
          with t h2 h3 h4
        exact ⟨(hC m).apply_mem hc _, (hD (m - 1)).apply_mem hy _, h3,
          (congrArg (fun s => f (c (θ t₀ t)) - x s) h2).symm.trans h4⟩
    · have h1 := (hC (m - 1)).exists_forall_mem (d := d) (N := N)
        (T := fun t => {b | b ∈ S (m - 1) ∧ dC (m - 1) b = c t})
        (fun t p hp q hq r s hr hs hrs => ?_) fun t₀ => ?_
      · obtain ⟨b, hb, h2⟩ := h1
        exact ⟨b, hb, funext fun t => (h2 t).2⟩
      · have h1 := (S (m - 1)).add_mem ((S (m - 1)).smul_mem r hp.1) ((S (m - 1)).smul_mem s hq.1)
        refine ⟨h1, ?_⟩
        rw [hL _ _ h1, map_add, map_smul, map_smul, ← hL _ _ hp.1, ← hL _ _ hq.1, hp.2, hq.2,
          ← add_smul, hrs, one_smul]
      · obtain ⟨_, ⟨b, hb, rfl⟩, e⟩ := h.exists_primitive m _ (hpC hc t₀)
          (congrArg Germ.ofFun (funext fun y => congrFun hc0 (ψ t₀ y))) _ (hpD hy t₀)
          (congrArg Germ.ofFun (funext fun y => congrFun hcy (ψ t₀ y)))
        refine ⟨_, (hC (m - 1)).comp_mem hb _ (hθ t₀), ?_⟩
        filter_upwards [hψθ t₀, hev t₀ (Germ.coe_eq.1 e)] with t h2 h3
        refine ⟨(hC (m - 1)).apply_mem hb _, h3.trans ?_⟩
        rw [h2]

end SmoothStalks
