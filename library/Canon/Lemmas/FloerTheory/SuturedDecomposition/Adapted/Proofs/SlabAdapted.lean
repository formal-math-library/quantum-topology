/-
A diagram of a slab is adapted to the shifted surface.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabCrossesEdges
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.EdgeReaches
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.Shift

/-!
# The diagram of a slab is adapted

Let the field of a balanced diagram be that of a slab about a good surface, with zeros at two
heights.  The middle of the shifted product neighbourhood is the zero set of the crossing
function in the slab, and its coordinate there is that function, which the field increases at
interior points; so the surface is in normal position over the region of the slab, and the
circles cross the edges.

## Main results

* `FarFloer.Sutured.exists_positive_vector`: the field crosses the shifted surface positively.
* `FarFloer.Sutured.exists_slabAdapted`: the region and the adapted surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}
  {D : BalancedDiagram γ} {α β : ℝ}

/-- At an interior crossing inside the slab the field is the image, under the shifted product
neighbourhood, of a vector on the positive side. -/
theorem exists_positive_vector (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {τ σ : S.Surface × ℝ → ℝ}
    {hσ : IsDecomposingTube γ fun p => S.tube (p.1, σ p)}
    (hτs : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ τ)
    (hτ : ∀ p : S.Surface × ℝ, |p.2| ≤ c → τ p = p.2 + c * g (S.tube p))
    (hτσ : ∀ x t, τ (x, σ (x, t)) = t) (hστ : ∀ x t, σ (x, τ (x, t)) = t) {x : S.Surface}
    (hx : |σ (x, 0)| < c) (hxi : S.tube (x, σ (x, 0)) ∈ (𝓡∂ 3).interior M) :
    ∃ v : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (x, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from v) ∈ positiveSide ∧
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (S.withTube _ hσ).tube (x, (0 : ℝ)) v =
          D.field ((S.withTube _ hσ).tube (x, (0 : ℝ))) := by
  have hc := hs.pos
  set b : S.Surface × ℝ := (x, σ (x, 0))
  have hbc : |b.2| ≤ c := hx.le
  have hb2 : |b.2| ≤ 2 * c := hbc.trans (by linarith)
  have hbK : S.tube b ∈ S.tube '' {p | p.2 ∈ Icc (-c) c} := ⟨b, abs_le.1 hbc, rfl⟩
  have hw : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube b (V b) = D.field (S.tube b) :=
    (hs.field_eq b hb2).trans (heq _ hbK).symm
  let Φ : S.Surface × ℝ → S.Surface × ℝ := fun p => (p.1, τ p)
  have hΦ : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ b :=
    mdifferentiableAt_fst.prodMk ((hτs b).mdifferentiableAt (by simp))
  have hΦb : Φ b = (x, 0) := Prod.ext rfl (hτσ x 0)
  have hcomp : (S.withTube _ hσ).tube ∘ Φ = S.tube := funext fun p => by
    show S.tube (p.1, σ (p.1, τ p)) = S.tube p
    rw [hστ]
  have hT : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (S.withTube _ hσ).tube (Φ b) :=
    ((S.withTube _ hσ).isDecomposingTube.1 _).mdifferentiableAt (by simp)
  set v : EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ b (V b) with hv
  have hfield : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (S.withTube _ hσ).tube (Φ b) v =
      D.field (S.tube b) := by
    have h1 := mfderiv_comp_apply b hT hΦ (V b)
    rw [hcomp, hw] at h1
    exact h1.symm
  refine ⟨v, ?_, ?_⟩
  swap
  · show mfderiv _ _ (S.withTube _ hσ).tube (x, (0 : ℝ)) v = D.field (S.tube b)
    rw [hΦb] at hfield
    exact hfield
  -- the second component is the derivative of the crossing function along the field
  show 0 < v.2
  have hev : τ =ᶠ[𝓝 b] fun p => p.2 + c * g (S.tube p) := by
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (show |b.2| < c from hx)] with p hp
    exact hτ p (le_of_lt hp)
  have hgd := (hs.contMDiff_height (S.tube b)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have htd := (S.isDecomposingTube.1 b).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) τ b _ :=
    (HasMFDerivAt.add (hasMFDerivAt_snd b)
      ((hgd.hasMFDerivAt.comp b htd.hasMFDerivAt).const_smul c)).congr_of_eventuallyEq hev
  have hv2 : v.2 = (show EuclideanSpace ℝ (Fin 2) × ℝ from V b).2 +
      c * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (S.tube b) (D.field (S.tube b))) := by
    rw [hv, ((hasMFDerivAt_fst b).prodMk hd).mfderiv, ← hw]
    rfl
  rw [hv2, hs.field_snd b hb2]
  have hne : w (S.tube b) ≠ 0 := by
    rw [← heq _ hbK]
    exact field_ne_zero_inside hs heq ⟨b, abs_lt.1 hx, rfl⟩
  have hpos : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (S.tube b) (D.field (S.tube b))) := by
    rw [heq _ hbK]
    exact hs.increases _ (hs.mem_open hbK) (notMem_edges_of_interior hxi) hne
  have hspeed : 0 ≤ a b.1 * Slab.speed c b.2 :=
    mul_nonneg (hs.factor_nonneg _) (div_nonneg
      (sub_nonneg.2 (sq_le_sq' (abs_le.1 hbc).1 (abs_le.1 hbc).2)) (by linarith))
  positivity

/-- A good surface stays good when its boundary points keep their sides of the sutures. -/
theorem isGood_withTube (hS : S.IsGood) {T : S.Surface × ℝ → M} (h : IsDecomposingTube γ T)
    (hT : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, (T (x, 0) ∈ γ.rPlus ↔ S.tube (x, 0) ∈ γ.rPlus) ∧
      (T (x, 0) ∈ γ.rMinus ↔ S.tube (x, 0) ∈ γ.rMinus)) : (S.withTube T h).IsGood where
  nonempty_boundary := hS.nonempty_boundary
  meets_rPlus x hx := by
    obtain ⟨y, hy, hR⟩ := hS.meets_rPlus x hx
    exact ⟨y, hy, (hT y (connectedComponentIn_subset _ _ hy)).1.2 hR⟩
  meets_rMinus x hx := by
    obtain ⟨y, hy, hR⟩ := hS.meets_rMinus x hx
    exact ⟨y, hy, (hT y (connectedComponentIn_subset _ _ hy)).2.2 hR⟩

/-- **The diagram of a slab is adapted**: some cut of the surface and some good surface with the
same decomposition and outer structures as a good surface, over whose region it is in normal
position, with crossed edges. -/
theorem exists_slabAdapted [Nonempty M] (hγ : γ.IsBalanced) (hS : S.IsGood)
    (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β) :
    ∃ (C : SurfaceCut D.Surface) (S₁ : DecomposingSurface γ),
      D.IsAdaptedTo C S₁ ∧ D.CrossesEdges C ∧ S₁.IsGood ∧ (∀ s, S₁.IsOuter s ↔ S.IsOuter s) ∧
      ∀ {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
        [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
        {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'},
        S₁.IsDecomposition γ' ↔ S.IsDecomposition γ' := by
  obtain ⟨C, hR, hA, hB, hint, hfr, hcl⟩ := exists_slabCut hs hγ heq
  obtain ⟨τ, σ, hσ, hτs, hτ, hτσ, hστ, hσ0, hout, hdec⟩ := exists_slabShift hs D.tori_eq_empty
  have hcar := fun q => mem_carrier_shift_iff (q := q) (hσ := hσ) hτ hτσ hστ hσ0
  have hA' : ∀ p, p ∈ C.edgeA ↔ ∃ x, S.tube (x, -(1 * c)) = D.inclusion p := by simpa using hA
  have hB' : ∀ p, p ∈ C.edgeB ↔ ∃ x, S.tube (x, -(-1 * c)) = D.inclusion p := by simpa using hB
  refine ⟨C, S.withTube _ hσ, ?_, hs.crossesEdges hγ D heq hA hB, isGood_withTube hS hσ fun x hx =>
    ?_, hout, hdec⟩
  swap
  · have h := S.isDecomposingTube.2.2.2.2.2.1 x hx (σ (x, 0))
      (abs_le.1 ((hσ0 x).trans (by linarith [hs.lt_half])))
    exact ⟨h.1, h.2.1⟩
  constructor
  case frontier_eq => exact hfr
  case closure_interior => exact hcl
  case disjoint_lower => exact disjoint_lower_slabEdge hs heq hlev hα hβ hB
  case disjoint_upper => exact disjoint_upper_slabEdge hs heq hlev hα hβ hA
  case nonempty_boundary => exact hS.nonempty_boundary
  case exists_trajectory =>
    rintro q ⟨hq, hqi⟩
    obtain ⟨hK, h0⟩ := (hcar q).1 hq
    obtain ⟨p, hp, ht⟩ := exists_trajectory_of_mem hs heq hlev hα hβ
      (mem_inside_of_carrier hs hK hqi h0) hqi
    exact ⟨p, (hint p).2 hp, ht⟩
  case existsUnique_crossing =>
    intro p hp
    refine (existsUnique_congr fun b => ?_).1
      (existsUnique_crossing hs heq hlev hα hβ ((hint p).1 hp))
    rw [mem_inter_iff, hcar]
  case positive =>
    intro x p _ t _ hxi
    have hK := (hcar _).1 (show (S.withTube _ hσ).tube (x, (0 : ℝ)) ∈ (S.withTube _ hσ).carrier from
      ⟨(x, 0), rfl, rfl⟩)
    obtain ⟨r, hr, hrx⟩ := mem_inside_of_carrier hs hK.1 hxi hK.2
    have hr' : r = (x, σ (x, 0)) := S.isDecomposingTube.2.1.injective hrx
    rw [hr'] at hr
    exact exists_positive_vector hs heq hτs hτ hτσ hστ (abs_lt.2 hr) hxi
  case ends_edgeA =>
    intro p hp
    obtain ⟨x, hx⟩ := (hA p).1 hp
    obtain ⟨b, hb, hb0, hbK, hbR⟩ := exists_end_edgeA hs heq hlev hα hβ hx
    exact ⟨b, hb, hb0, (hcar _).2 hbK, hbR⟩
  case begins_edgeB =>
    intro p hp
    obtain ⟨x, hx⟩ := (hB p).1 hp
    obtain ⟨b, hb, hb0, hbK, hbR⟩ := exists_begin_edgeB hs heq hlev hα hβ hx
    exact ⟨b, hb, hb0, (hcar _).2 hbK, hbR⟩
  case eq_of_mem_carrier =>
    intro cu r r' hrr hcu hr hr'
    exact eq_of_mem_shift hs heq hrr hcu ((hcar _).1 hr).1 ((hcar _).1 hr).2 ((hcar _).1 hr').2
  case edge_reaches =>
    rintro E (rfl | rfl) p hp
    · exact closure_slabEdge_inter_boundary_nonempty hs hS heq hlev hα hβ (Or.inl rfl) hA' hp
    · exact closure_slabEdge_inter_boundary_nonempty hs hS heq hlev hα hβ (Or.inr rfl) hB' hp
  case edge_smooth =>
    rintro E (rfl | rfl) q hq
    · exact exists_edgeEquation hs heq hR (Or.inl rfl) hA' hq
    · exact exists_edgeEquation hs heq hR (Or.inr rfl) hB' hq

end FarFloer.Sutured
