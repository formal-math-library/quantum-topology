/-
The split path of a long neck carried to the model of a fixed neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.PlainPath
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.SplitMap
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.TwistedPath

/-!
# From long necks to a fixed one

Near the split tuples the models of two necks are both images of the disjoint union of the surface
and the torus.  The map between them carries the path of the fixed neck that looks like the split
path of the longer neck to this split path.

## Main definitions

* `FurtherTheory.FloerNaturality.goodTuples`: the tuples at which they are compared.
* `FurtherTheory.FloerNaturality.IsFixedMap`: the properties of the map to the fixed model.

## Main results

* `FurtherTheory.FloerNaturality.IsFixedMap.mfderiv_transfer`: the map carries one path to the
  other.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d m : ℕ}

/-- The tuples of the disjoint union at which the models of two necks are compared: outer tuples off
the annulus of the cut-off, and inner ones with a point close to the cross. -/
def goodTuples (c₀ : BoundaryCoordinates X 1) (r : ℝ) (O : Set (SymmetricProductSpace X d)) :
    Set (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)) :=
  (fun p : SymmetricProductSpace X d × AngleTorus => sumTuple p.1 p.2) ''
    (outerTuples c₀ (9 * r / 8) ×ˢ crossNbhd 1 ∪ innerTuples c₀ O ×ˢ crossNbhd (15 / 16))

/-- The properties of the map to the model of a fixed neck: it carries the path of the disjoint
union to the path `J'`. -/
structure IsFixedMap (c c₀ : BoundaryCoordinates X 1) (l r : ℝ) (β : ℂ → ℝ)
    (O : Set (SymmetricProductSpace X d))
    (J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J' : ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y)
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
      (SymmetricProductSpace (ModelSurface c) (d + 1))) : Prop
    extends IsTupleMap c c₀ l r β O Θ where
  /-- It carries the path of the disjoint union to the path of the model. -/
  intertwines : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Θ.source, ∀ v : Fin (d + 1) → ℂ,
    mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y (sumPath J s y v) =
      J' s (Θ y) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y v)

variable {c c₁ c₀ : BoundaryCoordinates X 1} {l l₁ r r₁ : ℝ} {β β₁ : ℂ → ℝ}
  {K₃ : Set (SymmetricProductSpace X m)} {O : Set (SymmetricProductSpace X (m + 1))}
  {N : ℂ × AngleTorus → (ℂ × ℂ →L[ℝ] ℂ × ℂ)}
  {J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
    TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
  {J₁ F : ℝ → ∀ y : SymmetricProductSpace (ModelSurface c₁) (m + 1 + 1),
    TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y}
  {Θ₁ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1))
    (SymmetricProductSpace (ModelSurface c₁) (m + 1 + 1))}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1))
    (SymmetricProductSpace (ModelSurface c) (m + 1 + 1))}

omit [RiemannSurface X] [Nonempty X] in
/-- An outer tuple with a point of the neck added to far others. -/
theorem appendPoint_mem_outerTuples (ht : (c₀.coord 0).target = ball 0 4) (hr : 2 * r₁ < 3)
    {x : SymmetricProductSpace X m} (hx : ∀ a ∈ points x, a ∈ farSide c₀) {ζ : ℂ}
    (hζ : 2 * r₁ < ‖ζ‖) (hζ4 : ‖ζ‖ < 4) :
    appendPoint (x, (c₀.coord 0).symm ζ) ∈ outerTuples c₀ r₁ := by
  intro a ha
  refine (notMem_disc_iff ht (hr.trans_le (by norm_num))).2 fun ha₀ => ?_
  rw [points_appendPoint, Multiset.mem_cons] at ha
  rcases ha with rfl | ha
  · rwa [(c₀.coord 0).right_inv (ht ▸ mem_ball_zero_iff.2 hζ4)]
  · exact hr.le.trans_lt (norm_coord_of_mem_farSide (hx a ha) ha₀)

/-- Where the path of the fixed neck is changed the values are those at inner tuples in the annulus
of the cut-off. -/
theorem IsFixedMap.exists_of_mem_core (h : IsFixedMap c₁ c₀ l₁ r₁ β₁ O J J₁ Θ₁)
    (ht : (c₀.coord 0).target = ball 0 4) (hr₁ : 4 * r₁ ≤ r) (hr0 : 0 < r) (hr : 3 * r ≤ 1)
    (hfar : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀)
    {y : SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1)} (hy : y ∈ Θ₁.source)
    (hyK : Θ₁ y ∈ neckZoneChart c₁ c₀ r '' untwistCore r K₃) :
    ∃ q : SymmetricProductSpace X m × (ℂ × AngleTorus),
      3 * r / 4 ≤ ‖q.2.1‖ ∧ ‖q.2.1‖ ≤ 9 * r / 4 ∧ y = innerTuple c₀ q := by
  obtain ⟨q, ⟨hq₁, ⟨hq₂, hq₃⟩, hq₄⟩, hq⟩ := hyK
  have hx := appendPoint_mem_outerTuples (r₁ := r₁) ht (by linarith) (hfar _ hq₁)
    (ζ := q.2.1) (by linarith) (by linarith)
  have he := closure_crossNbhd_subset (by norm_num : (31 / 32 : ℝ) < 1) hq₄
  refine ⟨q, hq₂, hq₃, Θ₁.injOn hy (h.mem_source (Or.inl hx) he) (hq.symm.trans ?_)⟩
  exact (congrFun (IsNeckZone.gluePoint_eq_neckZoneChart (c := c₁) (c₀ := c₀) (r := r)
    (m := m)) q).symm.trans (h.eq_glue _ hx _ he).symm

variable (hsplit : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m),
    points x = b ::ₘ points x₃ ∧ (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧
      ∀ a ∈ points x₃, a ∈ farSide c₀)
include hsplit

/-- The good tuples form an open set. -/
theorem isOpen_goodTuples (ht : (c₀.coord 0).target = ball 0 4) (hr : 3 * r ≤ 1)
    (hO : IsOpen O) : IsOpen (goodTuples c₀ r O) := by
  obtain ⟨G, hGs, hGv, hGt, -⟩ := exists_sumInnerChart hsplit ht hO
  obtain ⟨G', hGs', hGv', -⟩ := exists_sumOuterChart (d := m + 1) ht
    (show 2 * (9 * r / 8) < 4 by linarith)
  have h : goodTuples c₀ r O = G'.target ∪ G '' (G.source ∩ {q | q.2.2 ∈ crossNbhd (15 / 16)}) := by
    rw [goodTuples, image_union, ← G'.image_source_eq_target, hGs']
    refine congrArg₂ _ (image_congr fun p _ => (hGv' p).symm) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩
      have hy : sumTuple x e ∈ G.target :=
        hGt ▸ ⟨(x, e), ⟨hx, crossNbhd_mono (by norm_num) he⟩, rfl⟩
      obtain ⟨q, hq, hqy⟩ : ∃ q ∈ G.source, G q = sumTuple x e :=
        ⟨_, G.map_target hy, G.right_inv hy⟩
      obtain ⟨-, rfl⟩ := sumTuple_inj ((hGv q).symm.trans hqy)
      exact ⟨q, ⟨hq, he⟩, hqy⟩
    · rintro _ ⟨q, ⟨hq, he⟩, rfl⟩
      obtain ⟨⟨x, e⟩, ⟨hx, -⟩, hxe⟩ := hGt ▸ G.map_source hq
      exact ⟨(x, e), ⟨hx, (sumTuple_inj (hxe.trans (hGv q))).2 ▸ he⟩, hxe⟩
  rw [h]
  exact G'.open_target.union (G.isOpen_image_of_subset_source (G.open_source.inter
    ((isOpen_crossNbhd _).preimage (continuous_snd.comp continuous_snd))) inter_subset_left)

/-- **The split path of a long neck carried to a fixed one.**  At the good tuples the map between
the models of the two necks carries the path of the fixed neck that looks like the split path of the
longer one to this split path. -/
theorem IsFixedMap.mfderiv_transfer (h : IsFixedMap c₁ c₀ l₁ r₁ β₁ O J J₁ Θ₁)
    (hF : IsUntwistedPath c₁ c₀ r K₃ O N J₁ F) (hc₁ : IsShrunkCoordinate c₁ c₀ l₁)
    (hlr₁ : 8 * l₁ ≤ r) (hr₁ : 4 * r₁ ≤ r) (hr : 3 * r ≤ 1) (hO : IsOpen O)
    (hfar : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x)
    (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X (m + 1),
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin (m + 1) → ℂ,
        J s x v = Complex.I • v)
    (hc : IsShrunkCoordinate c c₀ l) (hlr : 2 * l ≤ r) (hl : 4 * l ≤ 1) {χ : AngleTorus → ℝ}
    (hχ : ∀ e ∈ crossNbhd 1, χ e = 1) (hΘ : IsSplitMap c c₀ l r β N O Θ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {y : SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1)}
    (hy : y ∈ goodTuples c₀ r O) (v : Fin (m + 1 + 1) → ℂ) :
    mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (Θ₁.symm.trans Θ) (Θ₁ y)
        (F s (Θ₁ y) v) =
      neckBasePath c χ J s (Θ y) (mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
        𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (Θ₁.symm.trans Θ) (Θ₁ y) v) := by
  have ht := hc.target₀
  have hr0 : 0 < r := (mul_pos zero_lt_two hc.pos).trans_le hlr
  obtain ⟨⟨x, e⟩, hp, rfl⟩ := hy
  beta_reduce
  have hout : ∀ {ρ : ℝ}, ρ ≤ 9 * r / 8 → x ∈ outerTuples c₀ (9 * r / 8) → x ∈ outerTuples c₀ ρ :=
    fun hρ hx a ha h => hx a ha (image_mono (closedBall_subset_closedBall (by linarith)) h)
  have he : e ∈ crossNbhd 1 := hp.elim (fun h => h.2) fun h => crossNbhd_mono (by norm_num) h.2
  -- the tuple is in the domains of both maps
  have hy₁ : sumTuple x e ∈ Θ₁.source :=
    h.mem_source (hp.imp (fun h => hout (by linarith) h.1) fun h => h.1) he
  have hy : sumTuple x e ∈ Θ.source :=
    hΘ.mem_source (hp.imp (fun h => hout (by linarith) h.1) fun h => h.1) he
  have hd : MDifferentiableAt 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
      (Θ₁.symm.trans Θ) (Θ₁ (sumTuple x e)) := by
    have hsm : ContMDiffOn 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) ∞
        (Θ₁.symm.trans Θ) (Θ₁.symm.trans Θ).source :=
      hΘ.contMDiffOn.comp (h.contMDiffOn_symm.mono inter_subset_left) fun z hz => hz.2
    refine (hsm.mdifferentiableOn (by simp)).mdifferentiableAt
      ((Θ₁.symm.trans Θ).open_source.mem_nhds ⟨Θ₁.map_source hy₁, ?_⟩)
    show Θ₁.symm (Θ₁ (sumTuple x e)) ∈ Θ.source
    rwa [Θ₁.left_inv hy₁]
  have hcomp : (Θ₁.symm.trans Θ) ∘ Θ₁ =ᶠ[𝓝 (sumTuple x e)] Θ := by
    filter_upwards [Θ₁.open_source.mem_nhds hy₁] with z hz
    exact congrArg Θ (Θ₁.left_inv hz)
  rcases hp with ⟨hx, -⟩ | ⟨hx, he'⟩
  · -- outer tuples
    have hK : Θ₁ (sumTuple x e) ∉ neckZoneChart c₁ c₀ r '' untwistCore r K₃ := fun hK => by
      obtain ⟨q, -, hq, hxq⟩ := h.exists_of_mem_core ht hr₁ hr0 hr hfar hy₁ hK
      obtain rfl := (sumTuple_inj hxq).1
      exact hx _ (by rw [points_appendPoint]; exact Multiset.mem_cons_self _ _)
        (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by linarith)))
    exact Manifold.mfderiv_intertwines_of_comp_eq (a := fun u => sumPath J s (sumTuple x e) u)
      (b := fun u => F s (Θ₁ (sumTuple x e)) u)
      (c := fun u => neckBasePath c χ J s (Θ (sumTuple x e)) u)
      ((h.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
        (Θ₁.open_source.mem_nhds hy₁)) hd
      ((Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn Θ₁ h.contMDiffOn h.contMDiffOn_symm
        hy₁).mfderivToContinuousLinearEquiv (by simp)).surjective hcomp
      (fun u => (h.intertwines s hs _ hy₁ u).trans (hF.eq_path s hs _ hK _).symm)
      (fun u => hΘ.intertwines_outer (isThetaPath_neckBasePath hc hχ hlr hl hJ hJI) hJ s hs x
        (hout (by linarith) hx) e he u) v
  -- inner tuples
  obtain ⟨G, hGs, hGv, hGt, hG, hG', hGI, hGJ⟩ := exists_sumInnerChart hsplit ht hO
  have hyG : sumTuple x e ∈ G.target := hGt ▸ ⟨(x, e), ⟨hx, he⟩, rfl⟩
  obtain ⟨q, hq, hqy⟩ : ∃ q ∈ G.source, G q = sumTuple x e :=
    ⟨_, G.map_target hyG, G.right_inv hyG⟩
  have hin : ∀ q, G q = innerTuple c₀ q := hGv
  obtain ⟨hqx, rfl⟩ := sumTuple_inj ((hGv q).symm.trans hqy)
  have hq' := hGs ▸ hq
  have hfq := mem_farSide_of_mem_othersTuples hsplit hq'.1
  have hq1 := mem_ball_zero_iff.1 hq'.2.1
  rw [← hqy] at hy₁ hd hcomp ⊢
  have hI : ∀ u : Fin (m + 1 + 1) → ℂ, neckBasePath c χ J s (Θ (G q)) u = Complex.I • u := fun u =>
    neckBasePath_eq_I_of_two hJI hc hs hl (by
      rw [hqy]
      exact (hΘ.mem_innerTargets x hx _ he).1.ge) u
  set E := G.trans Θ₁ with hE
  have hEs : q ∈ E.source := ⟨hq, hy₁⟩
  have hEc : ContMDiffOn (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) ∞ E E.source :=
    h.contMDiffOn.comp (hG.mono inter_subset_left) fun z hz => hz.2
  have hEc' : ContMDiffOn 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (zoneModel m) ∞ E.symm E.target :=
    hG'.comp (h.contMDiffOn_symm.mono inter_subset_left) fun z hz => hz.2
  have hcE : (Θ₁.symm.trans Θ) ∘ E =ᶠ[𝓝 q] fun q => Θ (innerTuple c₀ q) := by
    filter_upwards [E.open_source.mem_nhds hEs] with z hz
    exact congrArg Θ ((Θ₁.left_inv hz.2).trans (hin z))
  have key : ∀ a : (Fin m → ℂ) × (ℂ × ℂ) → (Fin m → ℂ) × (ℂ × ℂ),
      (∀ u, mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) E q (a u) =
        F s (E q) (mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) E q u)) →
      (∀ u, mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (fun q => Θ (innerTuple c₀ q)) q
        (a u) = Complex.I • (show Fin (m + 1 + 1) → ℂ from
          mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (fun q => Θ (innerTuple c₀ q)) q u)) →
      mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (Θ₁.symm.trans Θ) (Θ₁ (G q))
          (F s (Θ₁ (G q)) v) =
        neckBasePath c χ J s (Θ (G q)) (mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
          𝓘(ℝ, Fin (m + 1 + 1) → ℂ) (Θ₁.symm.trans Θ) (Θ₁ (G q)) v) := by
    intro a ha ha'
    exact (Manifold.mfderiv_intertwines_of_comp_eq (a := a) (b := fun u => F s (E q) u)
      (c := fun u : Fin (m + 1 + 1) → ℂ => Complex.I • u)
      ((hEc.mdifferentiableOn (by simp)).mdifferentiableAt (E.open_source.mem_nhds hEs)) hd
      ((Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn E hEc hEc'
        hEs).mfderivToContinuousLinearEquiv (by simp)).surjective hcE ha ha' v).trans (hI _).symm
  by_cases hann : 3 * r / 4 ≤ ‖q.2.1‖ ∧ ‖q.2.1‖ ≤ 9 * r / 4
  · -- on the annulus
    have hqZ : q ∈ (neckZoneChart (m := m) c₁ c₀ r).source :=
      (mem_neckZoneChart_source_iff hc₁ hlr₁ hr).2 ⟨hfq, ⟨by linarith, by linarith⟩, fun h' =>
        notMem_punctureDisc_of_mem_crossNbhd one_le_two he
          (image_mono (closedBall_subset_closedBall (by norm_num)) h')⟩
    have hEZ : E =ᶠ[𝓝 q] neckZoneChart (m := m) c₁ c₀ r := by
      filter_upwards [G.open_source.mem_nhds hq,
        (continuous_fst.comp continuous_snd).norm.continuousAt.eventually
          (eventually_gt_nhds (show r / 2 < ‖q.2.1‖ by linarith))] with z hz hz'
      rw [hGs] at hz
      have hz1 := mem_ball_zero_iff.1 hz.2.1
      refine (congrArg Θ₁ (hin z)).trans ((h.eq_glue _ (appendPoint_mem_outerTuples ht
        (by linarith) (mem_farSide_of_mem_othersTuples hsplit hz.1)
        (show 2 * r₁ < ‖z.2.1‖ from lt_of_le_of_lt (by linarith) hz') (hz1.trans_le (by norm_num)))
            z.2.2
        hz.2.2).trans ?_)
      exact congrFun (IsNeckZone.gluePoint_eq_neckZoneChart (c := c₁) (c₀ := c₀) (r := r)
        (m := m)) z
    refine key (zoneField (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) => N q.2) q)
      (fun u => ?_) fun u => hΘ.zoneField q hq' ⟨by linarith, by linarith, he⟩ u
    rw [hEZ.mfderiv_eq, hEZ.eq_of_nhds]
    exact (hF.eq_zone q hqZ hq'.1 he' s u).symm
  · -- off the annulus
    have hK : Θ₁ (G q) ∉ neckZoneChart c₁ c₀ r '' untwistCore r K₃ := fun hK => by
      obtain ⟨q', hq₁, hq₂, hqq⟩ := h.exists_of_mem_core ht hr₁ hr0 hr hfar hy₁ hK
      rw [hin] at hqq
      have hpt := congrArg points (sumTuple_inj hqq).1
      rw [points_appendPoint, points_appendPoint] at hpt
      have ht' : q'.2.1 ∈ (c₀.coord 0).target := ht ▸ mem_ball_zero_iff.2 (by linarith)
      have hb := hpt ▸ Multiset.mem_cons_self ((c₀.coord 0).symm q'.2.1) (points q'.1)
      rcases Multiset.mem_cons.1 hb with hb | hb
      · have := (c₀.coord 0).symm.injOn ht'
          (show q.2.1 ∈ (c₀.coord 0).target from ht ▸ mem_ball_zero_iff.2
              (hq1.trans_le (by norm_num))) hb
        exact hann (this ▸ ⟨hq₁, hq₂⟩)
      · have := norm_coord_of_mem_farSide (hfq _ hb) ((c₀.coord 0).map_target ht')
        rw [(c₀.coord 0).right_inv ht'] at this
        linarith
    have hEd : ∀ u : (Fin m → ℂ) × (ℂ × ℂ), mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) E q u =
        mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) Θ₁ (G q)
          (mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) G q u) := fun u =>
      ContinuousLinearMap.ext_iff.1 (mfderiv_comp q
        ((h.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
          (Θ₁.open_source.mem_nhds hy₁))
        ((hG.mdifferentiableOn (by simp)).mdifferentiableAt (G.open_source.mem_nhds hq))) u
    refine key (fun u => (Complex.I • u : (Fin m → ℂ) × (ℂ × ℂ))) (fun u => ?_) fun u =>
      hΘ.smul_I q hq' (by
        by_contra hcon
        push Not at hcon
        exact hann hcon) u
    refine (hEd _).trans ((congrArg _ (hGI q hq u)).trans ?_)
    refine (congrArg _ (hGJ J s (hJ s hs) (hJI s hs) _ (G.map_source hq) _).symm).trans ?_
    refine (h.intertwines s hs _ hy₁ _).trans ?_
    refine (hF.eq_path s hs _ hK _).symm.trans (congrArg _ (hEd u).symm)

end FurtherTheory.FloerNaturality

end
