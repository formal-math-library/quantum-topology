/-
Insertions on disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MappedInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumPerturbation

/-!
# Insertions on disjoint unions

Insertions on finitely many framed four-manifolds are insertions on their disjoint union.

## Main definition

* `FurtherProofs.PropertyP.Insertions.IsSum C' C f j`: the insertions `C'` on a disjoint union are
  the images of the insertions `C a` on its parts.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_sigma_insertions`: the images of insertions.
* `FurtherProofs.PropertyP.Piece.exists_sigma_places`: the images of places.
* `FurtherProofs.PropertyP.Insertions.IsSum.isAt`: the images of insertions at places are
  insertions at the images of the places.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]}

namespace Piece

variable {X Y : Piece G q} {f : X → Y} (hf : IsEmbedding f) (hc : IsClosed (range f)) {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}

include hf hc

/-- Functions on an open and closed piece, extended by zero, are smooth. -/
theorem IsEmbedding.contMDiff_extend (hw : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ w) :
    ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ (extend f w 0) := fun y => by
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    refine (hf.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ((hw x).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall (hf.injective.extend_apply w 0)
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hy] with z hz using extend_apply' _ _ _ hz

omit [NormedSpace ℝ V] in
theorem IsEmbedding.tsupport_extend : tsupport (extend f w 0) = f '' tsupport w := by
  have h1 : Function.support (extend f w 0) = f '' Function.support w := by
    ext y
    constructor
    · intro hy
      by_cases h2 : y ∈ range f
      · obtain ⟨x, rfl⟩ := h2
        refine ⟨x, ?_, rfl⟩
        rwa [Function.mem_support, hf.injective.extend_apply] at hy
      · exact (hy (extend_apply' _ _ _ h2)).elim
    · rintro ⟨x, hx, rfl⟩
      rwa [Function.mem_support, hf.injective.extend_apply]
  rw [tsupport, h1, (Topology.IsClosedEmbedding.mk hf.isOpenEmbedding.isEmbedding
    hc).closure_image_eq]
  rfl

omit hc in
/-- An embedding as an identification, whose inverse has a given value off the image. -/
theorem IsEmbedding.exists_identification_of_point (x₀ : X) :
    ∃ φ : OpenPartialHomeomorph X Y, ⇑φ = f ∧ φ.source = univ ∧
      IsFrameIdentification X.frame Y.frame φ ∧ ∀ y ∉ range f, φ.symm y = x₀ := by
  let r : Y → X := extend f _root_.id fun _ => x₀
  have hr : ∀ x, r (f x) = x := fun x => hf.injective.extend_apply _ _ x
  have hr' : ContMDiffOn (𝓡 4) (𝓡 4) ∞ r (range f) := by
    rintro _ ⟨x, rfl⟩
    refine ((hf.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [show r ∘ f = _root_.id from funext hr]
    exact contMDiffAt_id
  exact ⟨{  toFun := f
            invFun := r
            source := univ
            target := range f
            map_source' := fun x _ => ⟨x, rfl⟩
            map_target' := fun _ _ => trivial
            left_inv' := fun x _ => hr x
            right_inv' := by
              rintro _ ⟨x, rfl⟩
              rw [hr]
            open_source := isOpen_univ
            open_target := hf.isOpenEmbedding.isOpen_range
            continuousOn_toFun := hf.contMDiff.continuous.continuousOn
            continuousOn_invFun := hr'.continuousOn }, rfl, rfl,
    ⟨hf.contMDiff.contMDiffOn, hr', fun x _ i => hf.mfderiv_frame i x⟩,
    fun y hy => show r y = x₀ from extend_apply' _ _ _ hy⟩

end Piece

open Piece

variable {α : Type*} {M : α → Piece G q} {X : Piece G q} {j : ∀ a, M a → X} {ι : α → Type*}
  {ι' κ : Type*} {Φ : Type}

/-- The insertions `C'` on a disjoint union are the images of the insertions `C a` on its parts. -/
structure Insertions.IsSum (C' : Insertions X.frame G ι' κ Φ)
    (C : ∀ a, Insertions (M a).frame G (ι a) κ Φ) (f : (Σ a, ι a) ≃ ι') (j : ∀ a, M a → X) :
    Prop where
  isImage (a : α) : (C a).IsImage (j a) (fun i => f ⟨a, i⟩) C'
  source_eq (a : α) (i : ι a) (k : κ) :
    (C'.path (f ⟨a, i⟩) k).source = j a '' ((C a).path i k).source
  point_eq (a : α) (i : ι a) (k : κ) (s : ℝ) (x : M a) :
    (C'.path (f ⟨a, i⟩) k).point (s, j a x) = j a (((C a).path i k).point (s, x))
  velocity_eq (a : α) (i : ι a) (k : κ) (m : Fin 4) (s : ℝ) (x : M a) :
    (C'.path (f ⟨a, i⟩) k).velocity m (s, j a x) = ((C a).path i k).velocity m (s, x)
  base_eq (a : α) (i : ι a) : C'.base (f ⟨a, i⟩) = j a ((C a).base i)
  point_of_notMem (a : α) (i : ι a) (k : κ) (s : ℝ) (z : X) : z ∉ range (j a) →
    (C'.path (f ⟨a, i⟩) k).point (s, z) = j a (((C a).path i k).point (s, (C a).base i))
  velocity_of_notMem (a : α) (i : ι a) (k : κ) (m : Fin 4) (s : ℝ) (z : X) : z ∉ range (j a) →
    (C'.path (f ⟨a, i⟩) k).velocity m (s, z) = ((C a).path i k).velocity m (s, (C a).base i)

theorem Insertions.IsSum.runsIn {C' : Insertions X.frame G ι' κ Φ}
    {C : ∀ a, Insertions (M a).frame G (ι a) κ Φ} {f : (Σ a, ι a) ≃ ι'} (h : C'.IsSum C f j)
    (hC : ∀ a i k, ((C a).path i k).RunsIn ((C a).region i)) (i : ι') (k : κ) :
    (C'.path i k).RunsIn (C'.region i) := fun y hy t => by
  obtain ⟨⟨a, i⟩, rfl⟩ := f.surjective i
  obtain ⟨x, hx, rfl⟩ := (h.source_eq a i k).subset hy
  rw [((h.isImage a).path i k).point_eq hx]
  exact ((h.isImage a).region_eq i).superset ⟨_, hC a i k x hx t, rfl⟩

variable (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, M a => j p.1 p.2)

include hj hb in
/-- **Insertions on disjoint unions.** -/
theorem Piece.exists_sigma_insertions [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Fintype α]
    [MeasurableSpace X] [BorelSpace X] [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)]
    {P : Perturbation (I := 𝓡 4) X.frame q} {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q}
    (hP : P.IsSum Q j) {C : ∀ a, Insertions (M a).frame G (ι a) κ Φ}
    (hC : ∀ a, (C a).IsAdmissible (Q a)) (f : (Σ a, ι a) ≃ ι') :
    ∃ C' : Insertions X.frame G ι' κ Φ, C'.IsSum C f j ∧ C'.IsAdmissible P := by
  have hcl : ∀ a, IsClosed (range (j a)) := fun a =>
    (isClosedEmbedding_sigma hj hb a).isClosed_range
  choose φ hφ hφs hφi hφb using fun i : Σ a, ι a =>
    (hj i.1).exists_identification_of_point ((C i.1).base i.2)
  let D (i : Σ a, ι a) (k : κ) := ((C i.1).path i.2 k).map (hφi i)
    (fun g x _ => by rw [hφ, (hj _).map_smul]) (by rw [hφs]; exact subset_univ _)
    fun _ _ _ => by rw [hφs]; trivial
  have h2 : ∀ i k, ((C i.1).path i.2 k).IsImage (j i.1) (D i k) := fun i k =>
    hφ i ▸ ((C i.1).path i.2 k).isImage_map (hφi i) _ _ _
  have h3 : ∀ i k, (D i k).source = j i.1 '' ((C i.1).path i.2 k).source := fun i k =>
    congrArg (· '' ((C i.1).path i.2 k).source) (hφ i)
  have hφj : ∀ i x, (φ i).symm (j i.1 x) = x := fun i x => by
    rw [← hφ]
    exact (φ i).left_inv (by rw [hφs]; trivial)
  let C' : Insertions X.frame G ι' κ Φ :=
    { base := fun i => φ (f.symm i) ((C (f.symm i).1).base (f.symm i).2)
      path := fun i => D (f.symm i)
      region := fun i => j (f.symm i).1 '' (C (f.symm i).1).region (f.symm i).2
      domain := fun i => j (f.symm i).1 '' (C (f.symm i).1).domain (f.symm i).2
      weight := fun i k => extend (j (f.symm i).1) ((C (f.symm i).1).weight (f.symm i).2 k) 0
      place := fun i => extend (j (f.symm i).1) ((C (f.symm i).1).place (f.symm i).2) 0 }
  have hfs : ∀ a i, f.symm (f ⟨a, i⟩) = ⟨a, i⟩ := fun a i => f.symm_apply_apply _
  refine ⟨C', ⟨fun a => ⟨fun i k => ?_, fun i k x _ => ?_, fun i x _ => ?_, fun i => ?_,
    fun i => ?_⟩, fun a i k => ?_, fun a i k s x => ?_, fun a i k m s x => ?_, fun a i => ?_,
    fun a i k s z hz => ?_, fun a i k m s z hz => ?_⟩, ?_⟩
  · have h4 : ∀ p, p = ⟨a, i⟩ → ((C a).path i k).IsImage (j a) (D p k) := by
      rintro _ rfl
      exact h2 ⟨a, i⟩ k
    exact h4 _ (hfs a i)
  · exact (congrArg (fun p : Σ a, ι a => extend (j p.1) ((C p.1).weight p.2 k) 0 (j a x))
      (hfs a i)).trans ((hj a).injective.extend_apply _ _ _)
  · exact (congrArg (fun p : Σ a, ι a => extend (j p.1) ((C p.1).place p.2) 0 (j a x))
      (hfs a i)).trans ((hj a).injective.extend_apply _ _ _)
  · exact congrArg (fun p : Σ a, ι a => j p.1 '' (C p.1).region p.2) (hfs a i)
  · exact congrArg (fun p : Σ a, ι a => j p.1 '' (C p.1).domain p.2) (hfs a i)
  · exact (h3 _ k).trans (congrArg (fun p : Σ a, ι a => j p.1 '' ((C p.1).path p.2 k).source)
      (hfs a i))
  · refine (congrArg (fun p : Σ a, ι a => (D p k).point (s, j a x)) (hfs a i)).trans ?_
    exact (congrArg (fun y => φ ⟨a, i⟩ (((C a).path i k).point (s, y))) (hφj ⟨a, i⟩ x)).trans
      (congrFun (hφ ⟨a, i⟩) _)
  · refine (congrArg (fun p : Σ a, ι a => (D p k).velocity m (s, j a x)) (hfs a i)).trans ?_
    exact congrArg (fun y => ((C a).path i k).velocity m (s, y)) (hφj ⟨a, i⟩ x)
  · exact (congrArg (fun p : Σ a, ι a => φ p ((C p.1).base p.2)) (hfs a i)).trans
      (congrFun (hφ ⟨a, i⟩) _)
  · refine (congrArg (fun p : Σ a, ι a => (D p k).point (s, z)) (hfs a i)).trans ?_
    exact (congrArg (fun y => φ ⟨a, i⟩ (((C a).path i k).point (s, y))) (hφb ⟨a, i⟩ z hz)).trans
      (congrFun (hφ ⟨a, i⟩) _)
  · refine (congrArg (fun p : Σ a, ι a => (D p k).velocity m (s, z)) (hfs a i)).trans ?_
    exact congrArg (fun y => ((C a).path i k).velocity m (s, y)) (hφb ⟨a, i⟩ z hz)
  · exact
    { isOpen_region := fun i => (hj _).isOpenEmbedding.isOpenMap _ ((hC _).isOpen_region _)
      isOpen_domain := fun i => (hj _).isOpenEmbedding.isOpenMap _ ((hC _).isOpen_domain _)
      domain_subset := fun i => image_mono ((hC _).domain_subset _)
      disjoint_support := fun i => disjoint_left.2 (by
        rintro _ ⟨x, hx, rfl⟩ h4
        rw [hP.support_eq, mem_iUnion] at h4
        obtain ⟨a, y, hy, hyx⟩ := h4
        obtain rfl := eq_of_sigma_eq hb hyx
        obtain rfl := (hj _).injective hyx
        exact disjoint_left.1 ((hC _).disjoint_support _) hx hy)
      isTransportWeight := fun i =>
        ⟨fun k => (hj _).contMDiff_extend (hcl _) (((hC _).isTransportWeight _).contMDiff k),
        fun k => by
          rw [h3, (hj _).tsupport_extend (hcl _)]
          exact image_mono (((hC _).isTransportWeight _).tsupport_subset k)⟩
      point_mem := fun i k x hx hxw t ht => by
        obtain ⟨x, hx, rfl⟩ := hx
        rw [(hj _).tsupport_extend (hcl _)] at hxw
        obtain ⟨y, hy, hyx⟩ := hxw
        obtain rfl := (hj _).injective hyx
        rw [(h2 _ k).point_eq (((hC _).isTransportWeight _).tsupport_subset k hy)]
        exact ⟨_, (hC _).point_mem _ k hx hy t ht, rfl⟩
      contMDiff_place := fun i => (hj _).contMDiff_extend (hcl _) ((hC _).contMDiff_place _) }

section Places

variable {l : ∀ a, List (Place (M a))}

include hj in
/-- **Places on disjoint unions.** -/
theorem Piece.exists_sigma_places [Finite α] (l : ∀ a, List (Place (M a))) :
    ∃ (l' : List (Place X)) (f : (Σ a, Fin (l a).length) ≃ Fin l'.length),
      ∀ a i, ((l a).get i).IsImage (j a) (l'.get (f ⟨a, i⟩)) := by
  have := Fintype.ofFinite α
  let F := Fintype.equivFin (Σ a, Fin (l a).length)
  let p (i : Σ a, Fin (l a).length) : Place X := ((l i.1).get i.2).map (hj i.1).isPart
  refine ⟨List.ofFn fun i => p (F.symm i), F.trans (finCongr List.length_ofFn.symm), fun a i => ?_⟩
  have h1 : (List.ofFn fun i => p (F.symm i)).get
      (F.trans (finCongr List.length_ofFn.symm) ⟨a, i⟩) = p ⟨a, i⟩ := by
    simp
  rw [h1]
  exact ⟨rfl, fun x _ => (hj a).injective.extend_apply _ _ x⟩

include hj hb in
/-- **Insertions at places** on a disjoint union. -/
theorem Insertions.IsSum.isAt {κ : Type} {l' : List (Place X)}
    {C' : Insertions X.frame G (Fin l'.length) κ ℂ}
    {C : ∀ a, Insertions (M a).frame G (Fin (l a).length) κ ℂ}
    {f : (Σ a, Fin (l a).length) ≃ Fin l'.length} (h : C'.IsSum C f j)
    (hf : ∀ a i, ((l a).get i).IsImage (j a) (l'.get (f ⟨a, i⟩))) (hC : ∀ a, (C a).IsAt (l a))
    (hd : ∀ a i, (C a).domain i ⊆ (C a).region i) : C'.IsAt l' := by
  have hreg : ∀ a i, C'.region (f ⟨a, i⟩) = j a '' (C a).region i := fun a =>
    (h.isImage a).region_eq
  have hdom : ∀ a i, C'.domain (f ⟨a, i⟩) = j a '' (C a).domain i := fun a =>
    (h.isImage a).domain_eq
  have hpl : ∀ a i x, x ∈ (C a).domain i → C'.place (f ⟨a, i⟩) (j a x) = (C a).place i x :=
    fun a i x hx => (h.isImage a).place_eq i (hd a i hx)
  have hne : ∀ i i', i ≠ i' → Disjoint (C'.domain i) (C'.domain i') ∧
      Disjoint (C'.region i \ C'.domain i) (C'.region i' \ C'.domain i') := fun i i' hii => by
    obtain ⟨⟨a, i⟩, rfl⟩ := f.surjective i
    obtain ⟨⟨b, i'⟩, rfl⟩ := f.surjective i'
    rw [hreg, hreg, hdom, hdom, ← image_sdiff (hj a).injective, ← image_sdiff (hj b).injective]
    by_cases hab : a = b
    · subst hab
      have hii' : i ≠ i' := fun h => hii (h ▸ rfl)
      exact ⟨(disjoint_image_iff (hj a).injective).2 ((hC a).disjoint_domain hii'),
        (disjoint_image_iff (hj a).injective).2 ((hC a).disjoint_region hii')⟩
    · have h1 : ∀ (U : Set (M a)) (V : Set (M b)), Disjoint (j a '' U) (j b '' V) := fun U V =>
        disjoint_left.2 fun _ ⟨x, _, hx⟩ ⟨y, _, hy⟩ => hab (eq_of_sigma_eq hb (hx.trans hy.symm))
      exact ⟨h1 _ _, h1 _ _⟩
  refine
  { smul_mem_region := fun i g y hy => ?_
    smul_mem_domain := fun i g y hy => ?_
    domain_subset := fun i => ?_
    zeros_subset := fun i y hy => ?_
    apply_smul := fun i g y hy => ?_
    isCompact := fun i => ?_
    disjoint_domain := fun hii => (hne _ _ hii).1
    disjoint_region := fun hii => (hne _ _ hii).2 }
  all_goals obtain ⟨⟨a, i⟩, rfl⟩ := f.surjective i
  · rw [hreg] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨g • x, (hC a).smul_mem_region i g hx, (hj a).map_smul g x⟩
  · rw [hdom] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨g • x, (hC a).smul_mem_domain i g hx, (hj a).map_smul g x⟩
  · rw [hdom, (hf a i).region_eq]
    exact image_mono ((hC a).domain_subset i)
  · obtain ⟨hy, hy0⟩ := hy
    rw [(hf a i).region_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [(hf a i).apply_eq x hx] at hy0
    rw [hdom]
    exact ⟨x, (hC a).zeros_subset i ⟨hx, hy0⟩, rfl⟩
  · rw [hdom] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← (hj a).map_smul, hpl a i _ ((hC a).smul_mem_domain i g hx), hpl a i x hx,
      (hC a).apply_smul i g hx]
  · convert ((hC a).isCompact i).image (f := Prod.map id (j a))
      (continuous_id.prodMap (hj a).contMDiff.continuous) using 1
    have h1 : ∀ (t : ℝ), ∀ x ∈ (C a).domain i, (1 - t) • (l'.get (f ⟨a, i⟩)).toFun (j a x) +
        t • C'.place (f ⟨a, i⟩) (j a x) = (1 - t) • ((l a).get i).toFun x + t • (C a).place i x :=
      fun t x hx => by rw [(hf a i).apply_eq x ((hC a).domain_subset i hx), hpl a i x hx]
    ext ⟨t, y⟩
    constructor
    · rintro ⟨ht, hy, h0⟩
      rw [hdom] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨(t, x), ⟨ht, hx, (h1 t x hx).symm.trans h0⟩, rfl⟩
    · rintro ⟨⟨t, x⟩, ⟨ht, hx, h0⟩, ⟨⟩⟩
      exact ⟨ht, (hdom a i).superset ⟨x, hx, rfl⟩, (h1 t x hx).trans h0⟩

end Places

end FurtherProofs.PropertyP
