/-
The fibres over finitely many cells are made connected.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellRegular
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.EdgeStep

/-!
# Connected fibres over finitely many cells

Let a map of closed four-manifolds be regular over finitely many cells of dimension at least two
with disjoint tubes, and standard over their outer parts.  If the part over each cell lies in a
connected set that is mapped to the tube, then it is made connected by a change in the normal
directions of the tubes.

## Main definitions

* `HandleCalculus.Gompf.IsRegularOverTube`: smooth over a tube and regular over its cell.

## Main results

* `HandleCalculus.Gompf.isPreconnected_preimage_of_subset`: connected preimages.
* `HandleCalculus.Gompf.exists_isPreconnected_cells`: the parts over the cells are made connected.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- **Connected preimages.**  Let a closed map onto `Y` be one to one over the part of a connected
closed set `S` outside `C`.  If the part over `C` is connected, then so is the part over `S`. -/
theorem isPreconnected_preimage_of_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hfc : IsClosedMap f) (hfs : Surjective f) {S C : Set Y}
    (hS : IsClosed S) (hSc : IsPreconnected S) (hCS : C ⊆ S) (hC : C.Nonempty)
    (hfC : IsPreconnected (f ⁻¹' C)) (hi : InjOn f (f ⁻¹' (S \ C))) :
    IsPreconnected (f ⁻¹' S) := by
  have key : ∀ u v : Set X, IsClosed u → IsClosed v → f ⁻¹' S ⊆ u ∪ v → f ⁻¹' S ∩ (u ∩ v) = ∅ →
      f ⁻¹' C ⊆ u → f ⁻¹' S ⊆ u := fun u v hu hv huv hd hCu => by
    have hSX := hS.preimage hf
    have hne : ∀ x, f x ∈ S → x ∈ u → x ∉ v := fun x hx h1 h2 => hd.subset ⟨hx, h1, h2⟩
    have hdis : ∀ q ∈ S, q ∈ f '' (f ⁻¹' S ∩ u) → q ∉ f '' (f ⁻¹' S ∩ v) := by
      rintro q hq ⟨a, ⟨ha, hau⟩, rfl⟩ ⟨b, ⟨hb, hbv⟩, hab⟩
      by_cases hqC : f a ∈ C
      · exact hne b hb (hCu (show f b ∈ C from hab ▸ hqC)) hbv
      · exact hne a ha hau (hi ⟨ha, hqC⟩ ⟨hb, hab ▸ hqC⟩ hab.symm ▸ hbv)
    have hcov : S ⊆ f '' (f ⁻¹' S ∩ u) ∪ f '' (f ⁻¹' S ∩ v) := fun q hq => by
      obtain ⟨x, rfl⟩ := hfs q
      exact (huv hq).imp (fun h => ⟨x, ⟨hq, h⟩, rfl⟩) fun h => ⟨x, ⟨hq, h⟩, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hSc _ _ (hfc _ (hSX.inter hu))
      (hfc _ (hSX.inter hv)) hcov (eq_empty_of_forall_notMem fun q hq =>
        hdis q hq.1 hq.2.1 hq.2.2) with h | h
    · exact fun x hx => (huv hx).resolve_right fun hxv => hdis _ hx (h hx) ⟨x, ⟨hx, hxv⟩, rfl⟩
    · obtain ⟨c, hc⟩ := hC
      obtain ⟨b, ⟨hb, hbv⟩, rfl⟩ := h (hCS hc)
      exact (hne b hb (hCu hc) hbv).elim
  refine isPreconnected_iff_subset_of_disjoint_closed.2 fun u v hu hv huv hd => ?_
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hfC u v hu hv
    ((preimage_mono hCS).trans huv) (subset_empty_iff.1
      ((inter_subset_inter_left _ (preimage_mono hCS)).trans hd.subset)) with h | h
  · exact .inl (key u v hu hv huv hd h)
  · exact .inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v]) h)

variable {M N : ClosedFour} {k l : ℕ}

/-- The map `f` is smooth over the tube `φ` and regular over its cell. -/
structure IsRegularOverTube (f : M.carrier → N.carrier) (φ : CellModel k l → N.carrier) : Prop where
  contMDiffAt : ∀ y, f y ∈ range φ → ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y
  surjective_mfderiv : ∀ y, f y ∈ φ '' {p | p.2 = 0} →
    Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (f y)).2) y)

/-- Only the germs over the tube matter. -/
theorem IsRegularOverTube.congr {f g : M.carrier → N.carrier} {φ : CellModel k l → N.carrier}
    (hf : IsRegularOverTube f φ) (h : ∀ y, g y ∈ range φ → g =ᶠ[𝓝 y] f) :
    IsRegularOverTube g φ where
  contMDiffAt y hy := (hf.contMDiffAt y ((h y hy).eq_of_nhds ▸ hy)).congr_of_eventuallyEq (h y hy)
  surjective_mfderiv y hy := by
    have h1 := h y (image_subset_range _ _ hy)
    have h2 : (fun y => (invFun φ (g y)).2) =ᶠ[𝓝 y] fun y => (invFun φ (f y)).2 :=
      h1.fun_comp fun q => (invFun φ q).2
    rw [h2.mfderiv_eq]
    exact hf.surjective_mfderiv y (h1.eq_of_nhds ▸ hy)

/-- A change inside a closed set does not touch the germs at the other points. -/
theorem eventuallyEq_of_notMem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → Y}
    (hf : Continuous f) (hg : Continuous g) {K : Set Y} (hK : IsClosed K)
    (h : ∀ y, g y ≠ f y → f y ∈ K ∧ g y ∈ K) {y : X} (hy : f y ∉ K ∨ g y ∉ K) : g =ᶠ[𝓝 y] f := by
  rcases hy with hy | hy
  · filter_upwards [(hK.isOpen_compl.preimage hf).mem_nhds hy] with z hz
    exact by_contra fun hn => hz (h z hn).1
  · filter_upwards [(hK.isOpen_compl.preimage hg).mem_nhds hy] with z hz
    exact by_contra fun hn => hz (h z hn).2

/-- The part over the outer part of a cell of dimension at least two is connected. -/
theorem isPreconnected_preimage_end {φ : CellModel k l → N.carrier} {f : C(M.carrier, N.carrier)}
    (hφ : IsCellTube N φ) (hk : 1 < k) (hs : IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0})) :
    IsPreconnected (f ⁻¹' (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0})) := by
  have h1 : IsPreconnected (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}) := by
    have h2 : {p : CellModel k l | 1 ≤ ‖p.1‖ ∧ p.2 = 0} =
        (fun q : EuclideanSpace ℝ (Fin k) × ℝ => (q.2 • q.1, 0)) '' (sphere 0 1 ×ˢ Ici 1) := by
      ext ⟨x, v⟩
      constructor
      · rintro ⟨hx, rfl⟩
        have hx' : 0 < ‖x‖ := one_pos.trans_le hx
        exact ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨by simp [norm_smul, hx'.ne'], hx⟩,
          Prod.ext (smul_inv_smul₀ hx'.ne' x) rfl⟩
      · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        refine ⟨?_, rfl⟩
        have ht' : 1 ≤ t := ht
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hy, mul_one, Real.norm_eq_abs]
        exact ht'.trans (le_abs_self t)
    rw [h2]
    refine (((isPreconnected_sphere ?_ 0 1).prod isPreconnected_Ici).image _
      (by fun_prop)).image _ hφ.isLocalDiffeomorph.contMDiff.continuous.continuousOn
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hk
  exact hs.isPreconnected_preimage h1

/-- **The parts over finitely many cells are made connected.**  The cells have disjoint tubes, the
map is standard over their outer parts, and the part over each cell lies in a connected set that is
mapped to the tube.  The change is over the tubes, and in the normal directions. -/
theorem exists_isPreconnected_cells {ι : Type*} [Finite ι] {φ : ι → CellModel k l → N.carrier}
    (hφ : ∀ i, IsCellTube N (φ i)) (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hk : 1 < k) (hl : l ≠ 0) {f : C(M.carrier, N.carrier)} (hf : ∀ i, IsRegularOverTube f (φ i))
    (hs : ∀ i, IsStandardOver f (φ i '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}))
    (hD : ∀ i, ∃ D, IsPreconnected D ∧ f ⁻¹' (φ i '' (closedBall 0 1 ×ˢ {0})) ⊆ D ∧
      MapsTo f D (range (φ i))) :
    ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧
      (∀ y, (∀ i, f y ∉ range (φ i)) ∨ (∀ i, g y ∉ range (φ i)) → g =ᶠ[𝓝 y] f) ∧
      (∀ y, g y = f y ∨ ∃ i x v v', f y = φ i (x, v) ∧ g y = φ i (x, v')) ∧
      ∀ i, IsRegularOverTube g (φ i) ∧ IsPreconnected (g ⁻¹' (φ i '' {p | p.2 = 0})) := by
  classical
  cases nonempty_fintype ι
  have key : ∀ F : Finset ι, ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧
      (∀ y, (∀ i ∈ F, f y ∉ range (φ i)) ∨ (∀ i ∈ F, g y ∉ range (φ i)) → g =ᶠ[𝓝 y] f) ∧
      (∀ y, g y = f y ∨ ∃ i x v v', f y = φ i (x, v) ∧ g y = φ i (x, v')) ∧
      ∀ i ∈ F, IsRegularOverTube g (φ i) ∧ IsPreconnected (g ⁻¹' (φ i '' {p | p.2 = 0})) :=
    fun F => by
      induction F using Finset.induction_on with
      | empty => exact ⟨f, .refl f, by simp, by simp, by simp⟩
      | insert a F ha ih =>
        obtain ⟨g, hfg, hgf, hgx, hg⟩ := ih
        have hda : ∀ {q}, q ∈ range (φ a) → ∀ i ∈ F, q ∉ range (φ i) := fun hq i hi hqi =>
          disjoint_left.1 (hd (ne_of_mem_of_not_mem hi ha)) hqi hq
        have hga : ∀ y, f y ∈ range (φ a) ∨ g y ∈ range (φ a) → g =ᶠ[𝓝 y] f := fun y hy =>
          hgf y (hy.imp hda hda)
        have hgs : IsStandardOver g (φ a '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}) :=
          (hs a).of_eventuallyEq fun y hy =>
            hga y (hy.imp (fun h => image_subset_range _ _ h) fun h => image_subset_range _ _ h)
        obtain ⟨D, hDc, hDf, hDφ⟩ := hD a
        have hDg : g ⁻¹' (φ a '' (closedBall 0 1 ×ˢ {0})) ⊆ D := fun y hy => hDf (by
          rw [mem_preimage, ← (hga y (.inr (image_subset_range _ _ hy))).eq_of_nhds]
          exact hy)
        obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin k), ‖e‖ = 1 :=
          ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
        obtain ⟨y₀, hy₀⟩ := hgs.subset_range ⟨(e, 0), ⟨he.ge, rfl⟩, rfl⟩
        have hgr : IsRegularOverTube g (φ a) := (hf a).congr fun y hy => hga y (.inr hy)
        obtain ⟨g', K, hK, hKφ, hgg', hg'K, hg'x, hg's, hg'r, hg'c⟩ :=
          (hφ a).exists_isPreconnected_preimage (by omega) hl hgr.contMDiffAt hgr.surjective_mfderiv
            hDc hDg (fun y hy => (hga y (.inl (hDφ hy))).eq_of_nhds ▸ hDφ hy)
            (isPreconnected_preimage_end (hφ a) hk hgs) subset_rfl
            (fun y hy => image_mono (fun p hp => hp.2) hy) ⟨y₀, ⟨(e, 0), ⟨he.ge, rfl⟩, hy₀.symm⟩,
              hDg ⟨(e, 0), ⟨mem_closedBall_zero_iff.2 he.le, rfl⟩, hy₀.symm⟩⟩
        have hg'g : ∀ y, g y ∉ range (φ a) ∨ g' y ∉ range (φ a) → g' =ᶠ[𝓝 y] g := fun y hy =>
          eventuallyEq_of_notMem g.continuous g'.continuous hK.isClosed hg'K
            (hy.imp (fun h h' => h (hKφ h')) fun h h' => h (hKφ h'))
        refine ⟨g', hfg.trans hgg', fun y hy => ?_, fun y => ?_, fun i hi => ?_⟩
        · simp only [Finset.forall_mem_insert] at hy
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h3 := hgf y (.inl h2)
            exact (hg'g y (.inl (h3.eq_of_nhds ▸ h1))).trans h3
          · have h3 := hg'g y (.inr h1)
            exact h3.trans (hgf y (.inr (h3.eq_of_nhds ▸ h2)))
        · by_cases h1 : g' y = g y
          · rw [h1]
            exact hgx y
          · have h2 := hKφ (hg'K y h1).1
            obtain ⟨⟨p, hp⟩, h3⟩ := hg'x y h2
            obtain ⟨q, hq⟩ := h2
            rw [← hp, ← hq, leftInverse_invFun (hφ a).injective,
              leftInverse_invFun (hφ a).injective] at h3
            refine .inr ⟨a, q.1, q.2, p.2, ?_, h3 ▸ hp.symm⟩
            rw [← (hga y (.inr ⟨q, hq⟩)).eq_of_nhds]
            exact hq.symm
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · exact ⟨⟨hg's, hg'r⟩, hg'c⟩
          · have h1 : ∀ {q}, q ∈ range (φ i) → q ∉ range (φ a) := fun hq hq' => hda hq' i hi hq
            refine ⟨(hg i hi).1.congr fun y hy => hg'g y (.inr (h1 hy)), ?_⟩
            convert (hg i hi).2 using 1
            ext y
            refine ⟨fun hy => ?_, fun hy => ?_⟩
            · rw [mem_preimage, ← (hg'g y (.inr (h1 (image_subset_range _ _ hy)))).eq_of_nhds]
              exact hy
            · rw [mem_preimage, (hg'g y (.inl (h1 (image_subset_range _ _ hy)))).eq_of_nhds]
              exact hy
  obtain ⟨g, h1, h2, h3, h4⟩ := key Finset.univ
  exact ⟨g, h1, fun y hy => h2 y (hy.imp (fun h i _ => h i) fun h i _ => h i), h3,
    fun i => h4 i (Finset.mem_univ i)⟩

end HandleCalculus.Gompf
