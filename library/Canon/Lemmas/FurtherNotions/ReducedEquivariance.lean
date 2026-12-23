/-
A second group acts on a reduced space by symmetries of its atlas.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.FurtherNotions.OrbitPullback
import Canon.Lemmas.FurtherNotions.ReducedAtlas

/-!
# The second factor acts on the reduced orbifold

A space of `G × L` reduces at a value of the moment map of `G` to an orbifold on which `L` acts. In
the charts of a reduced atlas the action is smooth, in the element of `L` and in the point together,
and it preserves the two-forms.

## Main results

* `FurtherNotions.ReducedAtlas.exists_contMDiffOn_smul`: the action is smooth.
* `FurtherNotions.ReducedAtlas.pullback_eq_of_mk_eq`: the form pulled back along a family of points of
  the level set depends only on the family of their orbits.
* `FurtherNotions.ReducedAtlas.pullback_eq_of_symmetry`: maps of charts that come from a symmetry of the
  space preserve the two-forms.
-/

open Set Filter Function LieGroup
open scoped Manifold ContDiff Topology

universe u v w

noncomputable section

namespace FurtherNotions.ReducedAtlas

section Smooth

variable {G : Type*} [Group G] {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M]
  [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M] {Φ : M → G} {μ : G}
  {ν : (p : M) → TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ} {n : ℕ}
  {𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ))}
  {τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}
  {E H L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace L] [ChartedSpace H L] [Group L] [MulAction L M]

/-- A group `L` that commutes with `G` and keeps `Φ` acts on the level set of `Φ`; the action on the
reduced space is smooth in the charts of a reduced atlas. -/
theorem exists_contMDiffOn_smul [SMulCommClass G L M] [ContMDiffSMul I J ∞ L M]
    (h : IsReducedAtlas J Φ μ ν τ) (hΦ : ∀ (l : L) (x : M), Φ (l • x) = Φ x)
    {c d : TopologicalOrbifold.Chart n (reducedSpace Φ μ)} (hc : c ∈ 𝒜) (hd : d ∈ 𝒜) {l : L}
    {w : c.cover} {z z' : {x : M // Φ x = μ}} (hz : Quotient.mk _ z = c.proj w)
    (hl : z'.1 = l • z.1) (hz' : Quotient.mk _ z' ∈ d.domain) :
    ∃ V : Set (L × c.cover), IsOpen V ∧ (l, w) ∈ V ∧ ∃ a : L × c.cover → d.cover,
      ContMDiffOn (I.prod (𝓡 n)) (𝓡 n) ∞ a V ∧ ∀ q ∈ V, ∀ z z' : {x : M // Φ x = μ},
        Quotient.mk _ z = c.proj q.2 → z'.1 = q.1 • z.1 → Quotient.mk _ z' = d.proj (a q) := by
  obtain ⟨f, hf, hfπ, -⟩ := h.exists_lift c hc
  have hmove : ∀ (l : L) (x x' y : {x : M // Φ x = μ}), x'.1 = l • x.1 →
      (Quotient.mk _ x : reducedSpace Φ μ) = Quotient.mk _ y →
      (Quotient.mk _ x' : reducedSpace Φ μ) =
        Quotient.mk _ ⟨l • y.1, (hΦ l y.1).trans y.2⟩ := fun l x x' y hx hxy => by
    obtain ⟨g, hg⟩ := Quotient.exact hxy
    refine Quotient.sound ⟨g, ?_⟩
    show (g : G) • l • y.1 = x'.1
    rw [smul_comm, hx]
    exact congrArg (l • ·) hg
  obtain ⟨U, hU, s, hs, hsp⟩ := h.exists_proj d hd ⟨l • (f w).1, (hΦ l _).trans (f w).2⟩
    (hmove l z z' (f w) hl (hz.trans (hfπ w).symm) ▸ hz')
  have ha : ContMDiff (I.prod (𝓡 n)) J ∞ fun q : L × c.cover => q.1 • (f q.2).1 :=
    contMDiff_fst.smul (hf.comp contMDiff_snd)
  exact ⟨_, isOpen_interior.preimage ha.continuous, mem_interior_iff_mem_nhds.2 hU,
    fun q => s (q.1 • (f q.2).1), (hs.mono interior_subset).comp ha.contMDiffOn fun q hq => hq,
    fun q hq y y' hy hy' => (hmove q.1 y y' (f q.2) hy' (hy.trans (hfπ q.2).symm)).trans
      (hsp ⟨q.1 • (f q.2).1, (hΦ _ _).trans (f q.2).2⟩ (interior_subset hq))⟩

end Smooth

section Forms

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] [TopologicalSpace M]
  [T2Space M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {μ : G} {n : ℕ}
  {𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ))}
  {τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}

/-- Two smooth families of points of a regular level set, over one open set of parameters and in the
same orbits of the centraliser, pull the two-form back to one form. -/
theorem pullback_eq_of_mk_eq (hν : Manifold.IsSmoothForm J ν)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) ν = ν)
    (hΦ : ContMDiff J I ∞ Φ) (hΦs : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hreg : ∀ x, Φ x = μ → Surjective (mfderiv J I Φ x))
    (hfree : ∀ x, Φ x = μ → Injective (infinitesimalAt (G := G) I J x))
    (horb : ∀ x, Φ x = μ → ∀ (ξ : E) (v : TangentSpace J x), momentDeriv I J Φ x v = 0 →
      (ν x).toBilin (infinitesimalAt (G := G) I J x ξ) v = 0)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {p q : U → {x : M // Φ x = μ}}
    {O : Set U} (hO : IsOpen O) (hp : ContMDiffOn (𝓡 n) J ∞ (fun u => (p u).1) O)
    (hq : ContMDiffOn (𝓡 n) J ∞ (fun u => (q u).1) O)
    (hpq : ∀ u ∈ O, (Quotient.mk _ (p u) : reducedSpace Φ μ) = Quotient.mk _ (q u)) {w : U}
    (hw : w ∈ O) :
    Manifold.pullback (𝓡 n) J (fun u => (p u).1) ν w =
      Manifold.pullback (𝓡 n) J (fun u => (q u).1) ν w := by
  classical
  obtain ⟨k, -, hsec⟩ := exists_orbifoldSection hΦ hΦs hreg hfree
  have hS : ∀ g ∈ Subgroup.centralizer ({μ} : Set G), ∀ x ∈ Φ ⁻¹' {μ}, g • x ∈ Φ ⁻¹' {μ} :=
    fun g hg x hx => by
      show Φ (g • x) = μ
      rw [hΦs, show Φ x = μ from hx, Subgroup.mem_centralizer_singleton_iff.1 hg,
        mul_inv_cancel_right]
  -- the two families, extended from the open set
  let e (r : U → M) (z : EuclideanSpace ℝ (Fin n)) : M := if hz : z ∈ U then r ⟨z, hz⟩ else r w
  have he : ∀ r, (fun v : U => e r v) = r := fun r => funext fun v => dif_pos v.2
  have hes : ∀ r, ContMDiffOn (𝓡 n) J ∞ r O → ∀ v ∈ O, ContMDiffAt (𝓡 n) J ∞ (e r) v.1 :=
    fun r hr v hv => contMDiffAt_subtype_iff.1 ((he r).symm ▸ hr.contMDiffAt (hO.mem_nhds hv))
  have hO' : IsOpen (Subtype.val '' O : Set (EuclideanSpace ℝ (Fin n))) :=
    U.isOpen.isOpenMap_subtype_val O hO
  have hcont : ∀ r, ContMDiffOn (𝓡 n) J ∞ r O → ContinuousOn (X := EuclideanSpace ℝ (Fin n))
      (Y := EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) (Manifold.pullback (𝓡 n) J (e r) ν)
        (Subtype.val '' O) := fun r hr z hz =>
    ((contDiffAt_pullback hν (eventually_of_mem (hO'.mem_nhds hz) fun y hy => by
      obtain ⟨v, hv, rfl⟩ := hy
      exact hes r hr v hv)).continuousAt).continuousWithinAt
  obtain ⟨s, v, hv, hsv⟩ := hsec (p w).1 (p w).2
  have key := pullback_eq_of_orbit (killsOrbits_of_level hΦ horb) (killsOrbits_of_level hΦ horb)
    (fun g _ => hinv g) hS s hO'
    (p := e fun v => (p v).1) (q := e fun v => (q v).1)
    (fun z ⟨v, hv, hvz⟩ => hvz ▸ (hes _ hp v hv).contMDiffWithinAt)
    (fun z ⟨v, hv, hvz⟩ => hvz ▸ (hes _ hq v hv).contMDiffWithinAt)
    (fun z ⟨v, hv, hvz⟩ => by
      subst hvz
      rw [congrFun (he fun v => (p v).1) v, congrFun (he fun v => (q v).1) v]
      obtain ⟨g, hg⟩ := Quotient.exact (hpq v hv).symm
      exact ⟨(p v).2, g.1, g.2, hg⟩)
    (hcont _ hp) (hcont _ hq) (mem_image_of_mem _ hw) hv
    (hsv.trans (congrFun (he fun v => (p v).1) w).symm)
  have h₁ := pullback_opens (ν := ν) (v := w) ((hes _ hp w hw).mdifferentiableAt (by simp))
  have h₂ := pullback_opens (ν := ν) (v := w) ((hes _ hq w hw).mdifferentiableAt (by simp))
  rw [he fun v => (p v).1] at h₁
  rw [he fun v => (q v).1] at h₂
  exact h₁.trans (key.trans h₂.symm)

/-- A smooth map `b` from chart to chart of a reduced atlas that covers a map `l` of the level set
which preserves the two-form preserves the forms of the charts. -/
theorem pullback_eq_of_symmetry (h : IsReducedAtlas J Φ μ ν τ) (hν : Manifold.IsSmoothForm J ν)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) ν = ν)
    (hΦ : ContMDiff J I ∞ Φ) (hΦs : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hreg : ∀ x, Φ x = μ → Surjective (mfderiv J I Φ x))
    (hfree : ∀ x, Φ x = μ → Injective (infinitesimalAt (G := G) I J x))
    (horb : ∀ x, Φ x = μ → ∀ (ξ : E) (v : TangentSpace J x), momentDeriv I J Φ x v = 0 →
      (ν x).toBilin (infinitesimalAt (G := G) I J x ξ) v = 0)
    {l : M → M} (hl : ContMDiff J J ∞ l) (hlν : Manifold.pullback J J l ν = ν)
    (hlΦ : ∀ x, Φ x = μ → Φ (l x) = μ) {c d : TopologicalOrbifold.Chart n (reducedSpace Φ μ)}
    (hc : c ∈ 𝒜) (hd : d ∈ 𝒜) {O : Set c.cover} (hO : IsOpen O) {b : c.cover → d.cover}
    (hb : ContMDiffOn (𝓡 n) (𝓡 n) ∞ b O)
    (hlb : ∀ w ∈ O, ∀ z z' : {x : M // Φ x = μ}, Quotient.mk _ z = c.proj w → z'.1 = l z.1 →
      Quotient.mk _ z' = d.proj (b w)) {w : c.cover} (hw : w ∈ O) :
    Manifold.pullback (𝓡 n) (𝓡 n) b (τ ⟨d, hd⟩) w = τ ⟨c, hc⟩ w := by
  obtain ⟨f, hf, hfπ, -⟩ := h.exists_lift c hc
  obtain ⟨f', hf', hfπ', -⟩ := h.exists_lift d hd
  have key := pullback_eq_of_mk_eq hν hinv hΦ hΦs hreg hfree horb
    (p := fun v => ⟨l (f v).1, hlΦ _ (f v).2⟩) (q := fun v => f' (b v)) hO (hl.comp hf).contMDiffOn
    (hf'.comp_contMDiffOn hb)
    (fun v hv => (hlb v hv (f v) _ (hfπ v) rfl).trans (hfπ' (b v)).symm) hw
  have hbw : MDifferentiableAt (𝓡 n) (𝓡 n) b w :=
    (hb.contMDiffAt (hO.mem_nhds hw)).mdifferentiableAt (by simp)
  have hl' := Manifold.pullback_comp_form (hl.mdifferentiable (by simp))
    (hf.mdifferentiable (by simp)) ν
  rw [hlν] at hl'
  refine Eq.trans ?_ (key.symm.trans
    ((congrFun hl' w).trans (congrFun (h.eq_pullback ⟨c, hc⟩ f hf hfπ) w).symm))
  rw [h.eq_pullback ⟨d, hd⟩ f' hf' hfπ']
  refine ContinuousAlternatingMap.ext fun u => ?_
  exact congrArg (ν (f' (b w)).1) (funext fun i =>
    (mfderiv_comp_apply (g := fun w => (f' w).1) w ((hf' _).mdifferentiableAt (by simp)) hbw
      (u i)).symm)

end Forms

end FurtherNotions.ReducedAtlas

end
