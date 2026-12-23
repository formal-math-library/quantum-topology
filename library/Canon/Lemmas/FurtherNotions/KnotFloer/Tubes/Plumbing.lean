/-
A chain of tubes is one map between surfaces.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeGrading
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Basic

/-!
# Chains of tubes

Tubes are added to a surface one after another.  The maps off their feet compose to one map, off the
feet of all tubes.

## Main results

* `FurtherNotions.KnotFloer.IsTube.isPlumbing`: one tube.
* `FurtherNotions.KnotFloer.IsPlumbing.trans`: one more tube.
* `FurtherNotions.KnotFloer.IsTubedChain.exists_isPlumbing`: a chain of tubes is one map.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- A function with two values which is locally constant off a closed set, and constant on the
points where the partial homeomorphism `f` is not defined, goes to such a function along `f`. -/
theorem exists_continuousOn_bool {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : OpenPartialHomeomorph X Y) {A : Set X} (hA : IsClosed A)
    (hAs : A ⊆ f.source) {χ : X → Bool} (hχ : ContinuousOn χ Aᶜ) {c : Bool}
    (hc : ∀ x ∉ f.source, χ x = c) :
    ∃ χ' : Y → Bool, ContinuousOn χ' (f '' A)ᶜ ∧ (∀ x ∈ f.source, χ' (f x) = χ x) ∧
      ∀ y ∉ f.target, χ' y = c := by
  classical
  let χ' : Y → Bool := fun y => if y ∈ f.target then χ (f.symm y) else c
  have hχ' : ∀ x ∈ f.source, χ' (f x) = χ x := fun x hx => by
    simp only [χ', if_pos (f.map_source hx), f.left_inv hx]
  refine ⟨χ', fun y hy => ?_, hχ', fun y hy => if_neg hy⟩
  by_cases hyt : y ∈ f.target
  · have hyA : f.symm y ∈ Aᶜ := fun h => hy ⟨_, h, f.right_inv hyt⟩
    exact (((hχ.continuousAt (hA.isOpen_compl.mem_nhds hyA)).comp
      (f.symm.continuousAt hyt)).congr (Filter.eventually_of_mem (f.open_target.mem_nhds hyt)
        fun z hz => (if_pos hz).symm)).continuousWithinAt
  · have hQ : IsOpen (Aᶜ ∩ χ ⁻¹' {c}) :=
      hχ.isOpen_inter_preimage hA.isOpen_compl (isOpen_discrete _)
    have hQs : (Aᶜ ∩ χ ⁻¹' {c})ᶜ ⊆ f.source := fun x hx => by_contra fun h =>
      hx ⟨fun hxA => h (hAs hxA), hc x h⟩
    have hT : IsOpen (f '' (Aᶜ ∩ χ ⁻¹' {c})ᶜ)ᶜ :=
      (hQ.isClosed_compl.isCompact.image_of_continuousOn (f.continuousOn.mono hQs)).isClosed
        |>.isOpen_compl
    have hmem : y ∈ (f '' (Aᶜ ∩ χ ⁻¹' {c})ᶜ)ᶜ := fun ⟨x, hx, hxy⟩ =>
      hyt (hxy ▸ f.map_source (hQs hx))
    refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := c)).congr
      (Filter.eventually_of_mem (hT.mem_nhds hmem) fun z hz => ?_))
    by_cases hzt : z ∈ f.target
    · have hz' : f.symm z ∈ Aᶜ ∩ χ ⁻¹' {c} := by_contra fun h => hz ⟨_, h, f.right_inv hzt⟩
      exact ((if_pos hzt).trans hz'.2).symm
    · exact (if_neg hzt).symm

section

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] [TopologicalSpace S''] [ChartedSpace ℂ S'']

/-- The identity is a plumbing without tubes. -/
theorem isPlumbing_refl : IsPlumbing (OpenPartialHomeomorph.refl S) ∅ where
  finite := finite_empty
  source_eq := by simp
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  isOrientationPreservingOn x _ := by
    have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OpenPartialHomeomorph.refl S) x =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := mfderiv_id
    rw [h]
    change 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_id]
    exact one_pos
  exists_push A _ _ χ hχ _ := ⟨χ, by simpa using hχ, fun _ _ => rfl⟩
  exists_pull A _ _ χ hχ := ⟨χ, by simpa using hχ, fun _ _ => rfl, by simp, by simp⟩

/-- A tube is a plumbing. -/
theorem IsTube.isPlumbing [CompactSpace S] [T2Space S] [CompactSpace S'] [T2Space S']
    {f : OpenPartialHomeomorph S S'} {b : Bool → ℂ → S} {ν : ℝ × Circle → S'} (h : IsTube f b ν) :
    IsPlumbing f {(b true 0, b false 0)} where
  finite := finite_singleton _
  source_eq := by
    rw [h.source_eq]
    ext x
    simp
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  isOrientationPreservingOn := h.isOrientationPreservingOn
  exists_push A hA hAs χ hχ hr := by
    obtain ⟨χ', h1, h2, -⟩ := exists_continuousOn_bool f hA hAs hχ (c := χ (b true 0))
      fun x hx => by
        rw [h.source_eq, notMem_compl_iff] at hx
        obtain ⟨c, rfl⟩ := hx
        cases c
        exacts [(hr _ rfl).symm, rfl]
    exact ⟨χ', h1, h2⟩
  exists_pull A hA hAs χ' hχ' := by
    have hfA : IsClosed (f '' A) :=
      (hA.isCompact.image_of_continuousOn (f.continuousOn.mono hAs)).isClosed
    have hmid : ∀ u, ν (0, u) ∉ f.target := fun u => by
      rw [h.target_eq]
      exact fun hn => hn ⟨u, rfl⟩
    have hfAt : f '' A ⊆ f.target := image_subset_iff.2 fun x hx => f.map_source (hAs hx)
    have hcore : ∀ u, χ' (ν (0, u)) = χ' (ν (0, 1)) := fun u => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      have hcont : Continuous fun t : ℝ => χ' (ν (0, Circle.exp t)) := by
        refine hχ'.comp_continuous ?_ fun t ht => hmid _ (hfAt ht)
        exact h.contMDiffOn_tube.continuousOn.comp_continuous (by fun_prop) fun t => by simp
      simpa using (IsPreconnected.constant isPreconnected_univ hcont.continuousOn (mem_univ t)
        (mem_univ (0 : ℝ)))
    obtain ⟨χ, h1, h2, h3⟩ := exists_continuousOn_bool f.symm hfA hfAt hχ' (c := χ' (ν (0, 1)))
      fun y hy => by
        rw [f.symm_source, h.target_eq, notMem_compl_iff] at hy
        obtain ⟨u, rfl⟩ := hy
        exact hcore u
    have hfeet : ∀ c, χ (b c 0) = χ' (ν (0, 1)) := fun c => h3 _ fun hc => by
      rw [f.symm_target, h.source_eq] at hc
      exact hc ⟨c, rfl⟩
    refine ⟨χ, ?_, fun x hx => ?_, ?_, fun y hy => ⟨_, rfl, ?_⟩⟩
    · rwa [LeftInvOn.image_image fun x hx => f.left_inv (hAs hx)] at h1
    · rw [← h2 _ (f.map_source hx), f.left_inv hx]
    · rintro _ rfl
      exact (hfeet true).trans (hfeet false).symm
    · rw [h.target_eq, notMem_compl_iff] at hy
      obtain ⟨u, rfl⟩ := hy
      exact (hcore u).trans (hfeet true).symm

/-- One more tube. -/
theorem IsPlumbing.trans [CompactSpace S] [T2Space S'] {f : OpenPartialHomeomorph S S'}
    {g : OpenPartialHomeomorph S' S''} {R : Set (S × S)} {p q : S} (hf : IsPlumbing f R)
    (hp : p ∈ f.source) (hq : q ∈ f.source) (hg : IsPlumbing g {(f p, f q)}) :
    IsPlumbing (f.trans g) (insert (p, q) R) where
  finite := hf.finite.insert _
  source_eq := by
    ext x
    rw [f.trans_source, mem_inter_iff, mem_preimage, hg.source_eq, image_insert_eq,
      image_insert_eq, insert_union, union_insert, image_singleton, image_singleton]
    have hx : x ∈ f.source ↔ x ∉ Prod.fst '' R ∧ x ∉ Prod.snd '' R := by
      rw [hf.source_eq, mem_compl_iff, mem_union, not_or]
    simp only [mem_compl_iff, mem_insert_iff, not_or, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨h, h2, h1⟩
      exact ⟨fun h' => h2 (congrArg f h'), fun h' => h1 (congrArg f h'), hx.1 h⟩
    · rintro ⟨h2, h1, h⟩
      exact ⟨hx.2 h, fun h' => h2 (f.injOn (hx.2 h) hp h'), fun h' => h1 (f.injOn (hx.2 h) hq h')⟩
  contMDiffOn := hg.contMDiffOn.comp (hf.contMDiffOn.mono inter_subset_left) inter_subset_right
  contMDiffOn_symm := by
    rw [f.trans_target]
    exact hf.contMDiffOn_symm.comp (hg.contMDiffOn_symm.mono inter_subset_left) inter_subset_right
  isOrientationPreservingOn x hx := by
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.trans g) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :=
      mfderiv_comp x
        ((hg.contMDiffOn.contMDiffAt (g.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
        ((hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))
    rw [hcomp]
    exact lt_of_lt_of_eq (mul_pos (hg.isOrientationPreservingOn _ hx.2)
      (hf.isOrientationPreservingOn _ hx.1)) (LinearMap.det_comp (M := ℂ) (A := ℝ) _ _).symm
  exists_push A hA hAs χ hχ hr := by
    have hAf : A ⊆ f.source := fun x hx => (hAs hx).1
    obtain ⟨χ₁, h1, h2⟩ := hf.exists_push A hA hAf χ hχ fun r h => hr r (mem_insert_of_mem _ h)
    obtain ⟨χ₂, h3, h4⟩ := hg.exists_push (f '' A)
      (hA.isCompact.image_of_continuousOn (f.continuousOn.mono hAf)).isClosed
      (image_subset_iff.2 fun x hx => (hAs hx).2) χ₁ h1 (by
        rintro _ rfl
        exact (h2 p hp).trans ((hr _ (mem_insert _ _)).trans (h2 q hq).symm))
    exact ⟨χ₂, by rwa [f.coe_trans, image_comp], fun x hx => (h4 _ hx.2).trans (h2 x hx.1)⟩
  exists_pull A hA hAs χ' hχ' := by
    have hAf : A ⊆ f.source := fun x hx => (hAs hx).1
    rw [f.coe_trans, image_comp] at hχ'
    obtain ⟨χ₁, h1, h2, h3, h4⟩ := hg.exists_pull (f '' A)
      (hA.isCompact.image_of_continuousOn (f.continuousOn.mono hAf)).isClosed
      (image_subset_iff.2 fun x hx => (hAs hx).2) χ' hχ'
    obtain ⟨χ, h5, h6, h7, h8⟩ := hf.exists_pull A hA hAf χ₁ h1
    refine ⟨χ, h5, fun x hx => (h6 x hx.1).trans (h2 _ hx.2), ?_, fun y hy => ?_⟩
    · rintro r (rfl | hr)
      · exact (h6 p hp).trans ((h3 _ rfl).trans (h6 q hq).symm)
      · exact h7 r hr
    · by_cases hyg : y ∈ g.target
      · obtain ⟨r, hr, h⟩ := h8 (g.symm y) fun h => hy (by rw [f.trans_target]; exact ⟨hyg, h⟩)
        exact ⟨r, mem_insert_of_mem _ hr, by
          rw [← h, h2 _ (g.map_target hyg), g.right_inv hyg]⟩
      · obtain ⟨_, rfl, h⟩ := h4 y hyg
        exact ⟨(p, q), mem_insert _ _, h.trans (h6 p hp).symm⟩

end

/-- The images of a family of curves under a map. -/
theorem range_range_comp {ι κ S S' : Type*} (f : S → S') (a : ι → κ → S) :
    (range fun i => range (f ∘ a i)) = image f '' range fun i => range (a i) := by
  rw [← range_comp]
  exact congrArg range (funext fun i => range_comp f (a i))

/-- The points on the images of a family of curves under a map. -/
theorem iUnion_range_of_range_eq {ι ι' κ S S' : Type*} {f : S → S'} {a : ι → κ → S}
    {b : ι' → κ → S'} (h : (range fun i => range (b i)) = range fun i => range (f ∘ a i)) :
    ⋃ i, range (b i) = f '' ⋃ i, range (a i) := by
  rw [← sUnion_range, h, sUnion_range, image_iUnion]
  exact iUnion_congr fun i => range_comp f (a i)

/-- **A chain of tubes is one map** between the surfaces, with a tube from a basepoint to a further
point for each step.  The gradings of the generators go along this map. -/
theorem IsTubedChain.exists_isPlumbing {D E : PointedDiagram} {z : Set D.Surface}
    {y : Set E.Surface} (h : IsTubedChain ⟨D, z⟩ ⟨E, y⟩) (hz : Disjoint (range D.w) z) :
    ∃ (f : OpenPartialHomeomorph D.Surface E.Surface) (R : Set (D.Surface × D.Surface)),
      IsPlumbing f R ∧ (∀ r ∈ R, r.1 ∈ range D.w ∧ r.2 ∈ z) ∧
      (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ⊆ f.source ∧
      (range fun i => range (E.lower i)) = (range fun i => range (f ∘ D.lower i)) ∧
      (range fun i => range (E.upper i)) = (range fun i => range (f ∘ D.upper i)) ∧
      range E.w = f '' (range D.w \ Prod.fst '' R) ∧ y = f '' (z \ Prod.snd '' R) ∧
      (z.Finite → ∀ e : D.Generator ≃ E.Generator, (∀ x, IsImage f x (e x)) →
        ∀ M A, IsBigraded D z M A → IsBigraded E y (M ∘ e.symm) (A ∘ e.symm)) := by
  suffices H : ∀ P Q : (D : PointedDiagram) × Set D.Surface, IsTubedChain P Q →
      Disjoint (range P.1.w) P.2 →
      ∃ (f : OpenPartialHomeomorph P.1.Surface Q.1.Surface) (R : Set (P.1.Surface × P.1.Surface)),
        IsPlumbing f R ∧ (∀ r ∈ R, r.1 ∈ range P.1.w ∧ r.2 ∈ P.2) ∧
        (⋃ i, range (P.1.lower i)) ∪ (⋃ j, range (P.1.upper j)) ⊆ f.source ∧
        (range fun i => range (Q.1.lower i)) = (range fun i => range (f ∘ P.1.lower i)) ∧
        (range fun i => range (Q.1.upper i)) = (range fun i => range (f ∘ P.1.upper i)) ∧
        range Q.1.w = f '' (range P.1.w \ Prod.fst '' R) ∧ Q.2 = f '' (P.2 \ Prod.snd '' R) ∧
        (P.2.Finite → ∀ e : P.1.Generator ≃ Q.1.Generator, (∀ x, IsImage f x (e x)) →
          ∀ M A, IsBigraded P.1 P.2 M A → IsBigraded Q.1 Q.2 (M ∘ e.symm) (A ∘ e.symm)) from
    H _ _ h hz
  intro P Q h hz
  induction h with
  | refl =>
    refine ⟨OpenPartialHomeomorph.refl _, ∅, isPlumbing_refl, by simp, by simp, rfl, rfl, by simp,
      by simp, fun _ e he M A hM => ?_⟩
    have h1 : e = Equiv.refl _ := Equiv.ext fun x => Subtype.ext (SymmetricProductSpace.ext
      ((he x).trans (Multiset.map_id' _)))
    exact h1 ▸ hM
  | @tail Q Q' hPQ hQ ih =>
    obtain ⟨f, R, hf, hR, hs, hlo, hup, hw, hy, hgr⟩ := ih
    obtain ⟨g, b, ν, hg, hbw, hbz, hb, hlo', hup', hw', hy'⟩ := hQ
    have hsrc : ∀ {x}, x ∈ f.source ↔ x ∉ Prod.fst '' R ∧ x ∉ Prod.snd '' R := fun {x} => by
      rw [hf.source_eq, mem_compl_iff, mem_union, not_or]
    have hws : range P.1.w \ Prod.fst '' R ⊆ f.source := fun x hx => hsrc.2 ⟨hx.2, by
      rintro ⟨r, hr, rfl⟩
      exact disjoint_left.1 hz hx.1 (hR r hr).2⟩
    have hzs : P.2 \ Prod.snd '' R ⊆ f.source := fun x hx => hsrc.2 ⟨by
      rintro ⟨r, hr, rfl⟩
      exact disjoint_left.1 hz (hR r hr).1 hx.1, hx.2⟩
    obtain ⟨p, hp, hpb⟩ := hw ▸ hbw
    obtain ⟨q, hq, hqb⟩ := hy ▸ hbz
    have hg' := hg.isPlumbing
    rw [← hpb, ← hqb] at hg'
    refine ⟨f.trans g, insert (p, q) R, hf.trans (hws hp) (hzs hq) hg', ?_, ?_, ?_, ?_, ?_, ?_,
      fun hfin e he M A hM => ?_⟩
    · rintro r (rfl | hr)
      exacts [⟨hp.1, hq.1⟩, hR r hr]
    · have hcirc : f '' ((⋃ i, range (P.1.lower i)) ∪ ⋃ j, range (P.1.upper j)) =
          (⋃ i, range (Q.1.lower i)) ∪ ⋃ j, range (Q.1.upper j) := by
        rw [image_union, iUnion_range_of_range_eq hlo, iUnion_range_of_range_eq hup]
      refine fun x hx => ⟨hs hx, ?_⟩
      rw [mem_preimage, hg.source_eq]
      rintro ⟨c, hc : b c 0 = f x⟩
      exact disjoint_left.1 (hb c) ⟨0, mem_ball_self one_pos, hc⟩
        (Or.inl (hcirc ▸ mem_image_of_mem f hx))
    · rw [hlo', range_range_comp, hlo, ← range_range_comp]
      rfl
    · rw [hup', range_range_comp, hup, ← range_range_comp]
      rfl
    · rw [hw', hw, ← hpb, ← image_singleton, ← (f.injOn.mono hws).image_sdiff_subset
        (singleton_subset_iff.2 hp), Set.sdiff_sdiff, image_insert_eq, union_singleton, f.coe_trans,
        image_comp]
    · rw [hy', hy, ← hqb, ← image_singleton, ← (f.injOn.mono hzs).image_sdiff_subset
        (singleton_subset_iff.2 hq), Set.sdiff_sdiff, image_insert_eq, union_singleton, f.coe_trans,
        image_comp]
    · have hfc : IsCarried f := ⟨hf.contMDiffOn, hf.contMDiffOn_symm, hf.isOrientationPreservingOn,
        ⟨fun i u => hs (Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩)), hlo⟩,
        ⟨fun i u => hs (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)), hup⟩⟩
      have hgc : IsCarried g := hg.isCarried (fun c hn => disjoint_left.1 (hb c)
        ⟨0, mem_ball_self one_pos, rfl⟩ (Or.inl hn)) hlo' hup'
      obtain ⟨e₁, he₁⟩ := hfc.exists_equiv
      obtain ⟨⟨hfin', hdis⟩, -⟩ := IsTubedChain.exists_isBigraded hPQ hfin hz
      have he₂ : ∀ x, IsImage g x ((e₁.symm.trans e) x) := fun x => by
        obtain ⟨x, rfl⟩ := e₁.surjective x
        rw [Equiv.trans_apply, e₁.symm_apply_apply]
        exact (he x).trans (by rw [he₁ x, Multiset.map_map, f.coe_trans])
      have he₃ : e₁.symm ∘ (e₁.symm.trans e).symm = e.symm :=
        funext fun x => e₁.symm_apply_apply _
      have key := hg.isBigraded hgc hbw hbz hfin' hdis hw' he₂ (hgr hfin e₁ he₁ M A hM)
      rwa [Function.comp_assoc, Function.comp_assoc, he₃, ← hy'] at key

end FurtherNotions.KnotFloer
