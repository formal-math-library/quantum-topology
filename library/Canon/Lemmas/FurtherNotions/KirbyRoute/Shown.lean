/-
Ribbon graphs in the cube that show the cores of a family of bands.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.CoreParameter
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists

/-!
# The cores in a picture

A ribbon graph in the cube may show a family of bands in the front boundary of a handlebody apart
from a small part of the picture, where something else is put in, and with any colours.  Every
ribbon then runs along one core, and it has a parameter there.

## Main definitions and results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.Shows`: a ribbon graph shows a family of bands apart
  from the part of the picture in a set.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.Shows.subset_or_disjoint`: a ribbon belongs to a core
  as a whole, or not at all.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.Shows.exists_parameter`: the parameter of a ribbon on
  its core.
-/

open Set Function Metric Topology Skein RibbonGraphB CategoryTheory
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The vectors of a frame are those of every map which draws the core. -/
theorem Region.IsFrame.eq_fderiv {R : Region} {n : ℕ} {g : Fin n → ℝ × ℝ → R.Front}
    (hg : IsBandGerm (𝓡 3) g) {p τ ν : Space} (h : R.IsFrame id g p τ ν) {i : Fin n} {y : ℝ}
    {k : ℝ × ℝ → Space} (hk : ∀ᶠ z in 𝓝 (y, 0), k z ∈ R.trace {g i z})
    (hkc : ContinuousAt k (y, 0)) (hky : k (y, 0) = p) :
    τ = fderiv ℝ k (y, 0) (1, 0) ∧ ν = fderiv ℝ k (y, 0) (0, 1) := by
  obtain ⟨j, x, k', hk', h1, h2, rfl, rfl⟩ := h
  have h3 := h1.self_of_nhds
  have h4 := hk.self_of_nhds
  rw [id, h2] at h3
  rw [hky] at h4
  obtain ⟨rfl, m, rfl⟩ := hg.2.2.2.1 _ _ _ _ (h3.2.symm.trans h4.2)
  have hper : ∀ z : ℝ × ℝ, g j (z - ((m : ℝ), 0)) = g j z := by
    intro z
    have h2 : Periodic (fun s => g j (s, z.2)) 1 := fun s => hg.2.1 j s z.2
    rw [show z - ((m : ℝ), 0) = (z.1 - m * 1, z.2) by ext <;> simp]
    exact h2.sub_int_mul_eq m
  have h5 : Filter.Tendsto (fun z : ℝ × ℝ => z - ((m : ℝ), 0)) (𝓝 (x + m, 0)) (𝓝 (x, 0)) := by
    have : ContinuousAt (fun z : ℝ × ℝ => z - ((m : ℝ), 0)) (x + m, 0) := by fun_prop
    simpa [ContinuousAt] using this
  have h6 : (fun z => k' (z - ((m : ℝ), 0))) =ᶠ[𝓝 (x + m, 0)] k := by
    refine Region.eventuallyEq_of_lift (f := g j) (p := p) ?_ (hky ▸ hkc) ?_ hk
    · rw [← h2]
      exact hk'.continuousAt.tendsto.comp h5
    · filter_upwards [h5.eventually h1] with z hz
      rwa [hper] at hz
  rw [← h6.fderiv_eq, fderiv_comp_sub]
  simp

namespace OneHandlebody

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {s t n : ℕ}

section

variable (V : OneHandlebody s t) (ρ : AttachingMap → Bool → ℝ) (g : Fin n → ℝ × ℝ → V.region.Front)

/-- The points of the cube at which the point with parameter `y` of the core `i` is drawn. -/
def corePoint (i : Fin n) (y : ℝ) : Set (ℝ × ℝ × ℝ) :=
  toCube V.height '' V.region.trace {g i (y, 0)}

/-- The points of the cube at which the core `i` is drawn. -/
def coreSet (i : Fin n) : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ y, z ∈ V.corePoint g i y}

/-- The square of the coupon of the foot `φ e`, in the cube. -/
def footSquare (φ : AttachingMap) (e : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toCube V.height (φ e (couponSquare (ρ φ e) e q))

/-- The part of the curve `γ` in the cube off the point with parameter `x` of the core `i`. -/
def paramSet (i : Fin n) (x : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : Set ℝ :=
  {σ ∈ Icc 0 1 | γ σ ∉ V.corePoint g i x}

/-- Whatever its colours, the ribbon graph `D` in the cube **shows** the family of bands `g` at the
cut `ρ`, apart from the part of its picture that lies in the set `X`. -/
structure Shows (X : Set (ℝ × ℝ × ℝ)) (D : Diagram A B) : Prop where
  exists_isPicturePoint : ∀ r, ∀ σ ∈ Icc (0 : ℝ) 1, ∃ p τ ν, V.IsPicturePoint ρ g p τ ν ∧
    toCube V.height p = D.strand r σ ∧ ∃ a > (0 : ℝ),
      outward (D.graph.dir r) • deriv (D.strand r) σ = a • fderiv ℝ (toCube V.height) p τ
  exists_strand_eq : ∀ p τ ν, V.IsPicturePoint ρ g p τ ν → toCube V.height p ∉ X →
    ∃ r, ∃ σ ∈ Icc (0 : ℝ) 1, toCube V.height p = D.strand r σ
  exists_plaque_eq : ∀ φ ∈ V.region.feet, ∀ e, ∃ c,
    EqOn (D.plaque c) (V.footSquare ρ φ e) unitSquare
  footSquare_notMem : ∀ φ ∈ V.region.feet, ∀ e, ∀ q ∈ unitSquare, V.footSquare ρ φ e q ∉ X

end

variable {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {g : Fin n → ℝ × ℝ → V.region.Front}

/-- A point is drawn in the cube on the core `i` exactly if it lies on the trace of a point of this
core. -/
theorem toCube_mem_coreSet_iff {i : Fin n} {p : Space} :
    toCube V.height p ∈ V.coreSet g i ↔ ∃ y, p ∈ V.region.trace {g i (y, 0)} := by
  constructor
  · rintro ⟨y, q, hq, h⟩
    obtain rfl := V.injective_toCube h
    exact ⟨y, hq⟩
  · rintro ⟨y, hp⟩
    exact ⟨y, p, hp, rfl⟩

/-- The points of the picture in the slab are points of cores outside the balls of the cut. -/
theorem IsPicturePoint.isFrame (hρ : V.IsCut ρ) {p τ ν : Space} (h : V.IsPicturePoint ρ g p τ ν)
    (hp : 0 < p 2 ∧ p 2 < V.height) : V.region.IsFrame id g p τ ν ∧
      ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 (ρ φ e) := by
  cases h with
  | outside h hp => exact ⟨h, hp⟩
  | @floor j hj e z hz hz' =>
    have h3 := (hρ.mem _ (Or.inl (Or.inl ⟨j, hj, rfl⟩)) e).1
    cases e <;> simp [raise, standardFoot] at h3 hp <;> linarith [hp.1]
  | @ceiling j hj e z hz hz' =>
    have h3 := (hρ.mem _ (Or.inr ⟨j, hj, rfl⟩) e).1
    cases e <;> simp [raise, standardFoot] at h3 hp <;> linarith [hp.2]

/-- The points of the picture on one core, and the other ones, form closed sets. -/
theorem IsStraight.exists_isClosed (hg : V.IsStraight ρ g)
    (hup : ∀ φ ∈ V.region.feet, IsUpright φ) (i : Fin n) : ∃ F F' : Set (ℝ × ℝ × ℝ),
      IsClosed F ∧ IsClosed F' ∧ F ⊆ V.coreSet g i ∧ Disjoint F' (V.coreSet g i) ∧
        ∀ p τ ν, V.IsPicturePoint ρ g p τ ν → toCube V.height p ∈ F ∪ F' := by
  obtain ⟨S⟩ := hg.nonempty_arcSystem hup
  have := S.finite
  let P : S.ι → Set (ℝ × ℝ × ℝ) := fun r =>
    (fun y => toCube V.height (S.curve r y)) '' Icc (S.stop r false) (S.stop r true)
  have hP : ∀ r, IsClosed (P r) := fun r => (isCompact_Icc.image
    ((contDiff_toCube V.height).continuous.comp (S.isArc r).contDiff_curve.continuous)).isClosed
  have hPc : ∀ r, P r ⊆ V.coreSet g (S.core r) := by
    rintro r _ ⟨y, hy, rfl⟩
    exact ⟨y, _, S.mem_trace hy, rfl⟩
  have hh := V.height_pos
  have h2 : ∀ p : Space, (toCube V.height p).2.2 * (V.height + 2) = p 2 + 1 := fun p =>
    div_mul_cancel₀ _ (by linarith)
  refine ⟨⋃ r ∈ {r | S.core r = i}, P r, (⋃ r ∈ {r | S.core r ≠ i}, P r) ∪
    {z | z.2.2 * (V.height + 2) ≤ 1 ∨ V.height + 1 ≤ z.2.2 * (V.height + 2)},
    (toFinite _).isClosed_biUnion fun r _ => hP r,
    ((toFinite _).isClosed_biUnion fun r _ => hP r).union ?_, ?_, ?_, ?_⟩
  · have h : Continuous fun z : ℝ × ℝ × ℝ => z.2.2 * (V.height + 2) := by fun_prop
    exact (isClosed_le h continuous_const).union (isClosed_le continuous_const h)
  · simp only [iUnion_subset_iff]
    rintro r rfl
    exact hPc r
  · rw [Set.disjoint_left]
    rintro z hz ⟨y, p, hp, rfl⟩
    rcases hz with hz | hz
    · simp only [mem_iUnion] at hz
      obtain ⟨r, hr, hz⟩ := hz
      obtain ⟨y', hp'⟩ := toCube_mem_coreSet_iff.1 (hPc r hz)
      exact hr (hg.isBandGerm.2.2.2.1 _ _ _ _ (hp'.2.symm.trans hp.2)).1
    · have h1 := V.mem_region_carrier.1 hp.1.1
      rw [mem_ofPred_eq, h2] at hz
      rcases hz with hz | hz
      · linarith [h1.1]
      · linarith [h1.2]
  · intro p τ ν hp
    by_cases h1 : 0 < p 2 ∧ p 2 < V.height
    · obtain ⟨h, hp⟩ := hp.isFrame hg.isCut h1
      obtain ⟨r, y, hy, rfl, -, -⟩ := S.exists_eq_of_isFrame hg h hp
      by_cases hr : S.core r = i
      · exact Or.inl (mem_biUnion (show r ∈ {r | S.core r = i} from hr) ⟨y, hy, rfl⟩)
      · exact Or.inr (Or.inl (mem_biUnion (show r ∈ {r | S.core r ≠ i} from hr) ⟨y, hy, rfl⟩))
    · refine Or.inr (Or.inr ?_)
      rw [mem_ofPred_eq, h2]
      by_contra! h3
      exact h1 ⟨by linarith [h3.1], by linarith [h3.2]⟩

variable {X : Set (ℝ × ℝ × ℝ)} {D : Diagram A B}

namespace Shows

/-- Every ribbon belongs to a core as a whole, or not at all. -/
theorem subset_or_disjoint (hD : V.Shows ρ g X D) (hg : V.IsStraight ρ g)
    (hup : ∀ φ ∈ V.region.feet, IsUpright φ) (i : Fin n) (r : Fin D.graph.ribbons) :
    D.strand r '' Icc 0 1 ⊆ V.coreSet g i ∨ Disjoint (D.strand r '' Icc 0 1) (V.coreSet g i) := by
  obtain ⟨F, F', h1, h2, h3, h4, h5⟩ := hg.exists_isClosed hup i
  have h6 : _root_.IsPreconnected (D.strand r '' Icc 0 1) :=
    isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.continuousOn
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 h6) F F' h1 h2 ?_ ?_).imp
    (fun h => h.trans h3) fun h => h4.mono_left h
  · rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨p, τ, ν, hp, h, -⟩ := hD.exists_isPicturePoint r σ hσ
    rw [← h]
    exact h5 p τ ν hp
  · rw [(h4.mono_right h3).symm.inter_eq, inter_empty]

/-- **The parameter of a ribbon** that belongs to a core: it is continuous and grows in the
direction of the ribbon. -/
theorem exists_parameter (hD : V.Shows ρ g X D) (hg : V.IsStraight ρ g) {i : Fin n}
    {r : Fin D.graph.ribbons} (hr : D.strand r '' Icc 0 1 ⊆ V.coreSet g i)
    {x : ℝ} (h0 : ∀ σ ∈ Ioo (0 : ℝ) 1, D.strand r σ ∉ V.corePoint g i x) : ∃ τ : ℝ → ℝ,
      (∀ σ ∈ V.paramSet g i x (D.strand r), τ σ ∈ Ioo x (x + 1) ∧
        D.strand r σ ∈ V.corePoint g i (τ σ)) ∧
      ContinuousOn τ (V.paramSet g i x (D.strand r)) ∧
      StrictMonoOn (fun σ => outward (D.graph.dir r) * τ σ) (V.paramSet g i x (D.strand r)) := by
  have hh := V.height_pos
  have hb := hg.isBandGerm
  set I := V.paramSet g i x (D.strand r) with hI
  have hI1 : I ⊆ Icc 0 1 := fun _ h => h.1
  have hI2 : Ioo 0 1 ⊆ I := fun σ hσ => ⟨Ioo_subset_Icc_self hσ, h0 σ hσ⟩
  have hI3 : interior I = Ioo 0 1 := by
    refine Subset.antisymm ?_ (interior_maximal hI2 isOpen_Ioo)
    rw [← interior_Icc]
    exact interior_mono hI1
  have hI4 : Convex ℝ I := by
    refine OrdConnected.convex ⟨fun x hx y hy z hz => ?_⟩
    rcases hz.1.eq_or_lt with rfl | h1
    · exact hx
    rcases hz.2.eq_or_lt with rfl | h2
    · exact hy
    exact hI2 ⟨(hI1 hx).1.trans_lt h1, h2.trans_le (hI1 hy).2⟩
  let γ : ℝ → Space := fun σ => fromCube V.height (D.strand r σ)
  have hγ : ∀ σ ∈ Icc (0 : ℝ) 1, toCube V.height (γ σ) = D.strand r σ := fun σ hσ => by
    obtain ⟨p, -, -, -, h, -⟩ := hD.exists_isPicturePoint r σ hσ
    simp only [γ]
    rw [← h, fromCube_toCube hh]
  have hγd : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt γ
      (fderiv ℝ (fromCube V.height) (D.strand r σ) (deriv (D.strand r) σ)) σ := fun σ hσ =>
    (((contDiffOn_fromCube V.height).contDiffAt (isOpen_column.mem_nhds
      (hγ σ hσ ▸ toCube_mem_column _ _))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt σ
        ((D.strand_contDiff r).differentiable (by simp) σ).hasDerivAt
  have hline : Continuous fun y : ℝ => ((y, 0) : ℝ × ℝ) := by fun_prop
  obtain ⟨τ, h1, h2⟩ := Region.exists_parameter (f := fun y => g i (y, 0)) (γ := γ) (s := I)
    ((hb.1 i).continuous.comp hline) (fun x y h => (hb.2.2.2.1 i i x y h).2)
    (fun x => hb.2.1 i x 0) (fun σ hσ => (hγd σ (hI1 hσ)).continuousAt.continuousWithinAt)
    (fun σ hσ => toCube_mem_coreSet_iff.1 (hγ σ (hI1 hσ) ▸ hr ⟨σ, hI1 hσ, rfl⟩))
    (fun σ hσ h => hσ.2 ⟨_, h, hγ σ (hI1 hσ)⟩)
  refine ⟨τ, fun σ hσ => ⟨(h2 σ hσ).1, _, (h2 σ hσ).2, hγ σ (hI1 hσ)⟩, h1, ?_⟩
  refine strictMonoOn_of_deriv_pos hI4 (continuousOn_const.mul h1) fun σ hσ => ?_
  rw [hI3] at hσ
  have hσ' := Ioo_subset_Icc_self hσ
  have hσI := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hσ) hI2
  obtain ⟨p, w, ν, hp, h3, a, ha, h4⟩ := hD.exists_isPicturePoint r σ hσ'
  have h5 : γ σ = p := V.injective_toCube ((hγ σ hσ').trans h3.symm)
  have h6 := (h2 σ (hI2 hσ)).2
  obtain ⟨k, hk1, hk2⟩ := Region.exists_lift (hb.1 i) h6
  have hw : w = fderiv ℝ k (τ σ, 0) (1, 0) :=
    ((hp.isFrame hg.isCut (V.mem_region_carrier.1 (h5 ▸ h6.1.1))).1.eq_fderiv hb
      (hk2.mono fun _ h => h.2) hk2.self_of_nhds.1.continuousAt (hk1.trans h5)).1
  have hw0 : fderiv ℝ k (τ σ, 0) (1, 0) ≠ 0 := fun h => by
    have h7 := Region.injective_fderiv_of_lift (hb.2.2.1 i (τ σ))
      (hk2.self_of_nhds.1.differentiableAt (by simp)) (hk2.mono fun _ h => h.2)
    simpa using congrArg Prod.fst (h7 (h.trans (map_zero _).symm))
  have hoo : outward (D.graph.dir r) * outward (D.graph.dir r) = 1 := by
    cases D.graph.dir r <;> simp [outward]
  have h8 : deriv (D.strand r) σ =
      (outward (D.graph.dir r) * a) • fderiv ℝ (toCube V.height) p w := by
    rw [mul_smul, ← h4, smul_smul, hoo, one_smul]
  have h9 := hγd σ hσ'
  have h10 : fderiv ℝ (fromCube V.height) (toCube V.height p)
      (fderiv ℝ (toCube V.height) p w) = w :=
    DFunLike.congr_fun (fderiv_fromCube_comp_fderiv_toCube hh p) w
  rw [h8, map_smul, ← h3, h10, hw] at h9
  have h11 := Region.hasDerivAt_parameter hk2 hk1 hw0 (h1.continuousAt hσI)
    (Filter.mem_of_superset hσI fun σ' h => (h2 σ' h).2) h9
  rw [(h11.const_mul _).deriv, ← mul_assoc, hoo, one_mul]
  exact ha

end Shows

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
