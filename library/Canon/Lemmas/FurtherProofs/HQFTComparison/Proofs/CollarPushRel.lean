/-
Collar pushes that are homotopic to the projection relative to the top.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Collar
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Other.Proofs.Manifold.Topological
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension

/-!
# A collar push and a homotopy relative to its top

A polyhedron raised by a low height over part of its boundary is pushed piecewise affinely onto
itself.  When the height is cut into layers, each of them over a small ball, every layer is pushed
within a small ball, and so the whole push is homotopic to the projection by a homotopy which
keeps the top fixed, in every space into which a neighbourhood of the polyhedron maps.

## Main results

* `FieldTheoryResults.HQFTComparison.exists_openExtension`: maps from closed sets to compact manifolds
  extend to neighbourhoods.
* `FieldTheoryResults.HQFTComparison.exists_collarPush_homotopicRel`: the push and the homotopy.
-/

open Set Function Topology Metric
open Geometry (SimplicialComplex)
open Canon (plBoundary IsPiecewiseAffineOn IsPiecewiseAffineBijOn
  IsTopologicalManifoldWithBoundary)
open Canon.Ends (raised IsHeight)
open scoped Manifold unitInterval

noncomputable section

namespace FieldTheoryResults.HQFTComparison

/-- A map from a closed set of a coordinate space to a compact manifold with boundary extends to
an open neighbourhood of the set. -/
theorem exists_openExtension {X : Type} [TopologicalSpace X] [CompactSpace X] {n m : ℕ} [NeZero n]
    (hX : IsTopologicalManifoldWithBoundary n X) {F : Set (Fin m → ℝ)} (hF : IsClosed F)
    {f : (Fin m → ℝ) → X} (hf : ContinuousOn f F) :
    ∃ (U : Set (Fin m → ℝ)) (r : (Fin m → ℝ) → X),
      IsOpen U ∧ F ⊆ U ∧ ContinuousOn r U ∧ EqOn r f F := by
  have hext : ∀ x : X, HomotopyFinite.HasNeighbourhoodExtension (Fin m → ℝ)
      (hX.exists_chart x).choose.source := fun x => by
    have : TietzeExtension.{0} (EuclideanHalfSpace n) :=
      TietzeExtension.of_retract (Z := EuclideanSpace ℝ (Fin n))
        ⟨𝓡∂ n, (𝓡∂ n).continuous⟩ ⟨(𝓡∂ n).symm, (𝓡∂ n).continuous_symm⟩
        (ContinuousMap.ext (𝓡∂ n).left_inv)
    exact HomotopyFinite.hasNeighbourhoodExtension_source _
  have ho : ∀ x : X, IsOpen (hX.exists_chart x).choose.source := fun x =>
    (hX.exists_chart x).choose.open_source
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ ho fun x _ =>
    mem_iUnion.2 ⟨x, (hX.exists_chart x).choose_spec⟩
  obtain ⟨U, r, hU, hFU, -, hr, -, hrf⟩ :=
    HomotopyFinite.hasNeighbourhoodExtension_biUnion t _ ho hext univ isOpen_univ ht univ F f
      isOpen_univ hF (hf.mono inter_subset_left) (mapsTo_univ _ _)
  rw [inter_univ] at hFU hrf
  exact ⟨U, r, hU, hFU, hr, hrf⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {A : Set E}
  {K : SimplicialComplex ℝ E} {Y : Type*} [TopologicalSpace Y] {r : E → Y}

omit [NormedSpace ℝ E] in
/-- The restriction of a map continuous on a set to the base points of a raised set, and the
composite with a push. -/
theorem continuous_comp_raised {X : Set E} {δ : E → ℝ} {U : Set E} (hr : ContinuousOn r U)
    (hXU : X ⊆ U) {g : E × ℝ → E} (hg : ContinuousOn g (raised X δ))
    (hgX : MapsTo g (raised X δ) X) :
    Continuous (fun p : raised X δ => r p.1.1) ∧ Continuous fun p : raised X δ => r (g p) :=
  ⟨hr.comp_continuous (continuous_fst.comp continuous_subtype_val) fun p => hXU p.2.1,
    hr.comp_continuous (continuousOn_iff_continuous_domRestrict.1 hg) fun p => hXU (hgX p.2)⟩



/-- A push of a height supported in a convex open set lying where `r` is continuous is homotopic
to the projection relative to the top. -/
theorem homotopicRel_of_convex {X : Set E} {δ : E → ℝ} {U N : Set E} (hr : ContinuousOn r U)
    (hXU : X ⊆ U) (hNc : Convex ℝ N) (hNU : N ⊆ U) (hδN : ∀ x ∉ N, δ x = 0) {g : E × ℝ → E}
    (hg : IsPiecewiseAffineBijOn g (raised X δ) X)
    (htop : ∀ x ∈ A, g (x, δ x) = x) (hfix : ∀ x ∈ X \ N, g (x, 0) = x)
    (a b : C(raised X δ, Y)) (ha : ∀ p, a p = r (g p)) (hb : ∀ p, b p = r p.1.1) :
    a.HomotopicRel b {p | p.1.1 ∈ A ∧ p.1.2 = δ p.1.1} := by
  have hout : ∀ p ∈ raised X δ, p.1 ∉ N → g p = p.1 := fun p hp hpN => by
    have hp0 : p.2 = 0 := le_antisymm (hδN _ hpN ▸ hp.2.2) hp.2.1
    rw [show p = (p.1, 0) from Prod.ext rfl hp0]
    exact hfix _ ⟨hp.1, hpN⟩
  have hin : ∀ p ∈ raised X δ, p.1 ∈ N → g p ∈ N := fun p hp hpN => by_contra fun hn => by
    have hy : (g p, (0 : ℝ)) ∈ raised X δ :=
      ⟨hg.bijOn.mapsTo hp, le_rfl, (hδN _ hn).ge⟩
    have e : g p = p.1 :=
      congrArg Prod.fst (hg.bijOn.injOn hy hp (hfix _ ⟨hg.bijOn.mapsTo hp, hn⟩))
    exact hn (e ▸ hpN)
  have hseg : ∀ (s : I) (p : raised X δ), (1 - (s : ℝ)) • g p + (s : ℝ) • p.1.1 ∈ U :=
    fun s p => by
      by_cases hpN : p.1.1 ∈ N
      · exact hNU (hNc (hin _ p.2 hpN) hpN (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _))
      · rw [hout _ p.2 hpN, ← add_smul, sub_add_cancel, one_smul]
        exact hXU p.2.1
  refine ⟨{
    toFun := fun q => r ((1 - (q.1 : ℝ)) • g q.2 + (q.1 : ℝ) • q.2.1.1)
    continuous_toFun := hr.comp_continuous ?_ fun q => hseg q.1 q.2
    map_zero_left := fun p => by simp [ha]
    map_one_left := fun p => by simp [hb]
    prop' := fun s p hp => ?_ }⟩
  · have : Continuous fun p : raised X δ => g p :=
      continuousOn_iff_continuous_domRestrict.1 hg.isPiecewiseAffineOn.1
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (this.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  · obtain ⟨hpA, hpt⟩ := hp
    have e : g p = p.1.1 := by
      rw [show (p : E × ℝ) = (p.1.1, δ p.1.1) from Prod.ext rfl hpt]
      exact htop _ hpA
    show r ((1 - (s : ℝ)) • g p + (s : ℝ) • p.1.1) = a p
    rw [ha, e, ← add_smul, sub_add_cancel, one_smul]

/-- Two layers pushed one after the other. -/
theorem exists_stack (hK : K.faces.Finite) (hA : IsCompact A)
    (hAX : A ⊆ plBoundary (n + 1) K.space) {U : Set E} (hr : ContinuousOn r U)
    (hXU : K.space ⊆ U) {δ δ₁ d : E → ℝ} (hδ : IsHeight n K.space A δ)
    (hδ₁ : IsHeight n K.space A δ₁) (hd : IsHeight n K.space A d) (hsum : ∀ x, δ x = δ₁ x + d x)
    {g₁ g₂ : E × ℝ → E} (hg₁ : IsPiecewiseAffineBijOn g₁ (raised K.space δ₁) K.space)
    (htop₁ : ∀ x ∈ A, g₁ (x, δ₁ x) = x)
    (hhom₁ : ∀ a b : C(raised K.space δ₁, Y), (∀ p, a p = r (g₁ p)) → (∀ p, b p = r p.1.1) →
      a.HomotopicRel b {p | p.1.1 ∈ A ∧ p.1.2 = δ₁ p.1.1})
    (hg₂ : IsPiecewiseAffineBijOn g₂ (raised K.space d) K.space)
    (htop₂ : ∀ x ∈ A, g₂ (x, d x) = x)
    (hhom₂ : ∀ a b : C(raised K.space d, Y), (∀ p, a p = r (g₂ p)) → (∀ p, b p = r p.1.1) →
      a.HomotopicRel b {p | p.1.1 ∈ A ∧ p.1.2 = d p.1.1}) :
    ∃ g : E × ℝ → E, IsPiecewiseAffineBijOn g (raised K.space δ) K.space ∧
      (∀ x ∈ A, g (x, δ x) = x) ∧
      ∀ a b : C(raised K.space δ, Y), (∀ p, a p = r (g p)) → (∀ p, b p = r p.1.1) →
        a.HomotopicRel b {p | p.1.1 ∈ A ∧ p.1.2 = δ p.1.1} := by
  classical
  set X := K.space
  have hX : IsCompact X :=
    hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  -- the part above the lower layer
  set P := {p ∈ raised X δ ∩ A ×ˢ univ | δ₁ p.1 ≤ p.2}
  have hδ₁c : ContinuousOn (fun p : E × ℝ => δ₁ p.1) (A ×ˢ univ) :=
    (hδ₁.isPiecewiseAffineOn.1.mono hAX).comp continuousOn_fst fun p hp => hp.1
  have hP : IsClosed P :=
    ((hδ.isCompact_raised hX hA hAX).isClosed.inter (hA.isClosed.prod isClosed_univ)).isClosed_le
      (hδ₁c.mono inter_subset_right) continuousOn_snd
  have hlow : IsClosed (raised X δ₁) := (hδ₁.isCompact_raised hX hA hAX).isClosed
  have hsub : raised X δ₁ ⊆ raised X δ := fun p hp =>
    ⟨hp.1, hp.2.1, hp.2.2.trans (by linarith [hsum p.1, hd.nonneg p.1])⟩
  have hcov : raised X δ₁ ∪ P = raised X δ := by
    refine subset_antisymm (union_subset hsub fun p hp => hp.1.1) fun p hp => ?_
    rcases le_total p.2 (δ₁ p.1) with h | h
    · exact Or.inl ⟨hp.1, hp.2.1, h⟩
    · by_cases hpA : p.1 ∈ A
      · exact Or.inr ⟨⟨hp, hpA, trivial⟩, h⟩
      · exact Or.inl ⟨hp.1, hp.2.1, by
          have := hp.2.2
          rw [hsum, hd.eq_zero _ hpA, add_zero] at this
          exact this⟩
  have hfst : ∀ s : Set (E × ℝ), IsPiecewiseAffineOn (fun p : E × ℝ => p.1) s := fun s =>
    Canon.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap s
  have hsnd : ∀ s : Set (E × ℝ), IsPiecewiseAffineOn (fun p : E × ℝ => p.2) s := fun s =>
    Canon.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap s
  have hlower : IsPiecewiseAffineBijOn (fun p => (g₁ p, (0 : ℝ))) (raised X δ₁) (X ×ˢ {0}) :=
    ⟨hg₁.isPiecewiseAffineOn.prodMk (Canon.Ends.isPiecewiseAffineOn_const 0 _),
      fun p hp => ⟨hg₁.bijOn.mapsTo hp, rfl⟩,
      fun p hp q hq e => hg₁.bijOn.injOn hp hq (congrArg Prod.fst e),
      fun y hy => by
        obtain ⟨p, hp, e⟩ := hg₁.bijOn.surjOn hy.1
        exact ⟨p, hp, Prod.ext e hy.2.symm⟩⟩
  have hupper : IsPiecewiseAffineBijOn (fun p => (p.1, p.2 - δ₁ p.1)) P
      (raised X d ∩ A ×ˢ univ) := by
    refine ⟨(hfst P).prodMk (Canon.Ends.isPiecewiseAffineOn_sub (hsnd P)
      (hδ₁.isPiecewiseAffineOn.comp (hfst P) fun p hp => hAX hp.1.2.1)), ?_⟩
    refine InvOn.bijOn (f' := fun p => (p.1, p.2 + δ₁ p.1))
      ⟨fun p _ => by simp, fun p _ => by simp⟩ (fun p hp => ?_) fun p hp => ?_
    · exact ⟨⟨hp.1.1.1, sub_nonneg.2 hp.2, by linarith [hp.1.1.2.2, hsum p.1]⟩, hp.1.2.1, trivial⟩
    · exact ⟨⟨⟨hp.1.1, add_nonneg hp.1.2.1 (hδ₁.nonneg _), by linarith [hp.1.2.2, hsum p.1]⟩,
        hp.2.1, trivial⟩, le_add_of_nonneg_left hp.1.2.1⟩
  obtain ⟨stk, hstk, hstklow, hstkup⟩ := hlower.exists_union hlow hP hupper
    (fun p hp => by
      have e : p.2 = δ₁ p.1 := le_antisymm hp.1.2.2 hp.2.2
      refine Prod.ext ?_ (sub_eq_zero.2 e).symm
      show g₁ p = p.1
      rw [show p = (p.1, δ₁ p.1) from Prod.ext rfl e]
      exact htop₁ _ hp.2.1.2.1)
    (by
      rintro ⟨x, t⟩ ⟨⟨-, rfl : t = 0⟩, ⟨hx, -⟩, hxA, -⟩
      have hm : (x, δ₁ x) ∈ raised X δ₁ := ⟨hx, hδ₁.nonneg x, le_rfl⟩
      exact ⟨(x, δ₁ x), ⟨hm, ⟨hsub hm, hxA, trivial⟩, le_rfl⟩, Prod.ext (htop₁ x hxA) rfl⟩)
  rw [hcov, show X ×ˢ {(0 : ℝ)} ∪ raised X d ∩ A ×ˢ univ = raised X d from ?_] at hstk
  swap
  · refine subset_antisymm (union_subset ?_ inter_subset_left) fun p hp => ?_
    · rintro ⟨x, t⟩ ⟨hx, rfl : t = 0⟩
      exact ⟨hx, le_rfl, hd.nonneg x⟩
    · by_cases hpA : p.1 ∈ A
      · exact Or.inr ⟨hp, hpA, trivial⟩
      · exact Or.inl ⟨hp.1, le_antisymm (hd.eq_zero _ hpA ▸ hp.2.2) hp.2.1⟩
  have htopStk : ∀ x ∈ A, stk (x, δ x) = (x, d x) := fun x hx => by
    rw [hstkup ⟨⟨⟨(hAX hx).1, hδ.nonneg x, le_rfl⟩, hx, trivial⟩,
      show δ₁ x ≤ δ x by linarith [hsum x, hd.nonneg x]⟩]
    exact Prod.ext rfl (by linarith [hsum x] : δ x - δ₁ x = d x)
  have hgtop : ∀ x ∈ A, g₂ (stk (x, δ x)) = x := fun x hx => by rw [htopStk x hx, htop₂ x hx]
  refine ⟨g₂ ∘ stk, hg₂.comp hstk, hgtop, fun a b ha hb => ?_⟩
  -- the lower layer seen from the whole
  let clamp : E × ℝ → E × ℝ := fun p => (p.1, min p.2 (δ₁ p.1))
  have hclamp : MapsTo clamp (raised X δ) (raised X δ₁) := fun p hp =>
    ⟨hp.1, le_min hp.2.1 (hδ₁.nonneg _), min_le_right _ _⟩
  have hclampc : ContinuousOn clamp (raised X δ) := by
    rw [← hcov]
    refine ContinuousOn.union_of_isClosed (continuousOn_id.congr fun p hp => ?_)
      ((continuousOn_fst.prodMk (hδ₁c.mono fun p hp => hp.1.2)).congr fun p hp => ?_) hlow hP
    · exact Prod.ext rfl (min_eq_left hp.2.2)
    · exact Prod.ext rfl (min_eq_right hp.2)
  let cStk : C(raised X δ, raised X d) := ⟨fun p => ⟨stk p, hstk.bijOn.mapsTo p.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 hstk.isPiecewiseAffineOn.1).subtype_mk _⟩
  let cC : C(raised X δ, raised X δ₁) := ⟨fun p => ⟨clamp p, hclamp p.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 hclampc).subtype_mk _⟩
  obtain ⟨h₁p, h₁g⟩ := continuous_comp_raised (r := r) hr hXU hg₁.isPiecewiseAffineOn.1
    hg₁.bijOn.mapsTo
  obtain ⟨h₂p, h₂g⟩ := continuous_comp_raised (r := r) hr hXU hg₂.isPiecewiseAffineOn.1
    hg₂.bijOn.mapsTo
  obtain ⟨H₂⟩ := hhom₂ ⟨_, h₂g⟩ ⟨_, h₂p⟩ (fun _ => rfl) fun _ => rfl
  obtain ⟨H₁⟩ := hhom₁ ⟨_, h₁g⟩ ⟨_, h₁p⟩ (fun _ => rfl) fun _ => rfl
  have hmid : ∀ p : raised X δ, r (stk p).1 = r (g₁ (clamp p)) := fun p => by
    rcases hcov.ge p.2 with hp | hp
    · rw [hstklow hp, show clamp p = p from Prod.ext rfl (min_eq_left hp.2.2)]
    · rw [hstkup hp, show clamp p = (p.1.1, δ₁ p.1.1) from Prod.ext rfl (min_eq_right hp.2),
        htop₁ _ hp.1.2.1]
  let mid : C(raised X δ, Y) := (⟨_, h₂p⟩ : C(raised X d, Y)).comp cStk
  have hup : a.HomotopicRel mid {p | p.1.1 ∈ A ∧ p.1.2 = δ p.1.1} := by
    refine ⟨{
      toFun := fun q => H₂ (q.1, cStk q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => (H₂.apply_zero _).trans (ha p).symm
      map_one_left := fun p => H₂.apply_one _
      prop' := fun s p hp => ?_ }⟩
    refine (H₂.eq_fst s (x := cStk p) ?_).trans (ha p).symm
    show (stk p).1 ∈ A ∧ (stk p).2 = d (stk p).1
    rw [show (p : E × ℝ) = (p.1.1, δ p.1.1) from Prod.ext rfl hp.2, htopStk _ hp.1]
    exact ⟨hp.1, rfl⟩
  refine hup.trans ⟨{
    toFun := fun q => H₁ (q.1, cC q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun p => (H₁.apply_zero _).trans (hmid p).symm
    map_one_left := fun p => (H₁.apply_one _).trans (hb p).symm
    prop' := fun s p hp => ?_ }⟩
  refine (H₁.eq_fst s (x := cC p) ⟨hp.1, ?_⟩).trans (hmid p).symm
  show min p.1.2 (δ₁ p.1.1) = δ₁ p.1.1
  exact min_eq_right (by linarith [hp.2, hsum p.1.1, hd.nonneg p.1.1])

/-- **A collar push with a homotopy relative to the top.**  A polyhedron raised by a low enough
height over a compact part of its boundary is carried piecewise affinely onto the polyhedron, the
top going to the boundary below it, and the carrying map is homotopic to the projection relative
to the top after any map which is continuous near the polyhedron. -/
theorem exists_collarPush_homotopicRel {m n : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)}
    (hK : K.faces.Finite) {A : Set (Fin m → ℝ)} (hA : IsCompact A)
    (hAX : A ⊆ plBoundary (n + 1) K.space) {Y : Type*} [TopologicalSpace Y]
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hXU : K.space ⊆ U) {r : (Fin m → ℝ) → Y}
    (hr : ContinuousOn r U) :
    ∃ ε > 0, ∀ δ, IsHeight n K.space A δ → (∀ x, δ x ≤ ε) →
      ∃ g : (Fin m → ℝ) × ℝ → Fin m → ℝ,
        IsPiecewiseAffineBijOn g (raised K.space δ) K.space ∧
        (∀ x ∈ A, g (x, δ x) = x) ∧
        ∀ a b : C(raised K.space δ, Y), (∀ p, a p = r (g p)) → (∀ p, b p = r p.1.1) →
          a.HomotopicRel b {p | p.1.1 ∈ A ∧ p.1.2 = δ p.1.1} := by
  classical
  set X := K.space
  have hX : IsCompact X :=
    hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨η, hη, hηU⟩ := hX.exists_thickening_subset_open hU hXU
  set ρ := η / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨t, htA, htfin, htcov⟩ := hA.finite_cover_balls hρ0
  suffices key : ∀ s : Finset (Fin m → ℝ), ↑s ⊆ A → ∃ ε > 0, ∀ δ, IsHeight n X A δ →
      (∀ x, δ x ≤ ε) → (∀ x, δ x ≠ 0 → ∃ z ∈ s, dist x z ≤ ρ) →
      ∃ g : (Fin m → ℝ) × ℝ → Fin m → ℝ, IsPiecewiseAffineBijOn g (raised X δ) X ∧
        (∀ x ∈ A, g (x, δ x) = x) ∧
        ∀ a b : C(raised X δ, Y), (∀ p, a p = r (g p)) → (∀ p, b p = r p.1.1) →
          a.HomotopicRel b {p | p.1.1 ∈ A ∧ p.1.2 = δ p.1.1} by
    obtain ⟨ε, hε, h⟩ := key htfin.toFinset (by simpa using htA)
    refine ⟨ε, hε, fun δ hδ hle => h δ hδ hle fun x hx => ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htcov (by_contra fun hxA => hx (hδ.eq_zero x hxA)))
    exact ⟨z, htfin.mem_toFinset.2 hz, (mem_ball.1 hxz).le⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    refine fun _ => ⟨1, one_pos, fun δ hδ _ hsupp => ⟨Prod.fst, ⟨?_, ?_⟩, fun x _ => rfl,
      fun a b ha hb => ?_⟩⟩
    · exact Canon.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).toContinuousAffineMap _
    · have h0 : ∀ x, δ x = 0 := fun x => by_contra fun h => by simpa using hsupp x h
      exact ⟨fun p hp => hp.1, fun p hp q hq e => Prod.ext e (by
          linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2, h0 p.1, h0 q.1]),
        fun x hx => ⟨(x, 0), ⟨hx, le_rfl, (h0 x).ge⟩, rfl⟩⟩
    · obtain rfl : a = b := ContinuousMap.ext fun p => (ha p).trans (hb p).symm
      exact .refl _
  | insert z s _ ih =>
    intro hzs
    rw [Finset.coe_insert, insert_subset_iff] at hzs
    obtain ⟨ε, hε, h⟩ := ih hzs.2
    set Az := A ∩ closedBall z (2 * ρ)
    obtain ⟨εz, hεz, hpush⟩ := Canon.Ends.exists_collar_push (n := n) (A := Az) hK
      (hA.inter_right isClosed_closedBall) (inter_subset_left.trans hAX)
      (isOpen_ball (x := z) (ε := 3 * ρ))
      (inter_subset_right.trans (closedBall_subset_ball (by linarith)))
    set e := min ε εz with he
    refine ⟨e, lt_min hε hεz, fun δ hδ hle hsupp => ?_⟩
    set φ : (Fin m → ℝ) → ℝ := fun x => max 0 (min e (e * (2 - ρ⁻¹ * ‖x - z‖))) with hφdef
    have he0 : 0 < e := lt_min hε hεz
    have hφ : IsPiecewiseAffineOn φ (plBoundary (n + 1) X) := by
      obtain ⟨S, hS, hSu⟩ := Canon.exists_finite_selection_norm m
      have hn : IsPiecewiseAffineOn (fun u : Fin m → ℝ => ‖u‖) univ :=
        Canon.isPiecewiseAffineOn_of_selection continuous_norm.continuousOn S hS fun u _ => hSu u
      have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : Fin m → ℝ => c) (plBoundary (n + 1) X) :=
        fun c => Canon.Ends.isPiecewiseAffineOn_const c _
      have hn' : IsPiecewiseAffineOn (fun x => ‖x - z‖) (plBoundary (n + 1) X) :=
        (hn.comp (Canon.isPiecewiseAffineOn_continuousAffineMap
          (ContinuousAffineMap.id ℝ (Fin m → ℝ) - ContinuousAffineMap.const ℝ _ z) _)
          (mapsTo_univ _ _)).congr fun u _ => by simp
      exact (hc 0).max ((hc e).min (Canon.Ends.isPiecewiseAffineOn_const_mul e
        (Canon.Ends.isPiecewiseAffineOn_sub (hc 2)
          (Canon.Ends.isPiecewiseAffineOn_const_mul ρ⁻¹ hn'))))
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => le_max_left _ _
    have hφout : ∀ x, 2 * ρ ≤ dist x z → φ x = 0 := fun x hx => by
      refine max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos he0.le ?_))
      rw [dist_eq_norm] at hx
      have : 2 ≤ ρ⁻¹ * ‖x - z‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hρ0]
        exact hx
      linarith
    have hφin : ∀ x, dist x z ≤ ρ → φ x = e := fun x hx => by
      rw [dist_eq_norm] at hx
      have : ρ⁻¹ * ‖x - z‖ ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hρ0]
        exact hx
      simp only [hφdef]
      rw [min_eq_left (le_mul_of_one_le_right he0.le (by linarith)), max_eq_right he0.le]
    set d : (Fin m → ℝ) → ℝ := fun x => min (δ x) (φ x)
    have hd0 : ∀ x, 0 ≤ d x := fun x => le_min (hδ.nonneg x) (hφ0 x)
    have hdout : ∀ x ∉ Az, d x = 0 := fun x hx => by
      by_cases hxA : x ∈ A
      · refine le_antisymm ((min_le_right _ _).trans_eq (hφout x ?_)) (hd0 x)
        exact le_of_lt (not_le.1 fun hle => hx ⟨hxA, mem_closedBall.2 hle⟩)
      · exact le_antisymm ((min_le_left _ _).trans_eq (hδ.eq_zero x hxA)) (hd0 x)
    have hdz : IsHeight n X Az d := ⟨hd0, hdout, hδ.isPiecewiseAffineOn.min hφ⟩
    have hd : IsHeight n X A d :=
      ⟨hd0, fun x hx => hdout x fun h => hx h.1, hdz.isPiecewiseAffineOn⟩
    set δ₁ : (Fin m → ℝ) → ℝ := fun x => δ x - d x
    have hδ₁le : ∀ x, δ₁ x ≤ δ x := fun x => sub_le_self _ (hd0 x)
    have hδ₁ : IsHeight n X A δ₁ := ⟨fun x => sub_nonneg.2 (min_le_left _ _),
      fun x hx => le_antisymm ((hδ₁le x).trans_eq (hδ.eq_zero x hx))
        (sub_nonneg.2 (min_le_left _ _)),
      Canon.Ends.isPiecewiseAffineOn_sub hδ.isPiecewiseAffineOn hd.isPiecewiseAffineOn⟩
    obtain ⟨g₁, hg₁, htop₁, hhom₁⟩ := h δ₁ hδ₁
      (fun x => (hδ₁le x).trans ((hle x).trans (min_le_left _ _))) fun x hx => by
        have hxδ : δ x ≠ 0 := fun h0 => hx (le_antisymm ((hδ₁le x).trans_eq h0) (hδ₁.nonneg x))
        obtain ⟨w, hw, hxw⟩ := hsupp x hxδ
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact absurd (show δ x - min (δ x) (φ x) = 0 by
            rw [hφin x hxw, min_eq_left (hle x), sub_self]) hx
        · exact ⟨w, hw, hxw⟩
    obtain ⟨g₂, hg₂, htop₂, hfix₂⟩ :=
      hpush d hdz fun x => (min_le_left _ _).trans ((hle x).trans (min_le_right _ _))
    have hball : ball z (3 * ρ) ⊆ U := fun x hx => hηU <|
      mem_thickening_iff.2 ⟨z, (hAX hzs.1).1, by rw [mem_ball] at hx; linarith⟩
    exact exists_stack hK hA hAX hr hXU hδ hδ₁ hd (fun x => (sub_add_cancel _ _).symm) hg₁ htop₁
      hhom₁ hg₂ (fun x hx => htop₂ x (hAX hx)) fun a b ha hb =>
        homotopicRel_of_convex hr hXU (convex_ball z (3 * ρ)) hball
          (fun x hx => hdout x fun hA' => hx (closedBall_subset_ball (by linarith) hA'.2))
          hg₂ (fun x hx => htop₂ x (hAX hx)) hfix₂ a b ha hb

end FieldTheoryResults.HQFTComparison
