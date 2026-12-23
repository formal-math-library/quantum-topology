/-
Relative 2-handlebodies with one 2-handle over each handle of the cylinder below them.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Components
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry

/-!
# Relative 2-handlebodies that run singly over `M_{s,t}`

A relative 2-handlebody built on `M_{s,t}` runs singly over the handles of `M_{s,t}` when exactly
one of its 2-handles runs over each of them, and only once, and different 2-handles run over
different handles.  Isotopies of the front face keep this.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.baseFoot`: the handles of `M_{s,t}`.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsSingle`: relative 2-handlebodies that run singly.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsSingle.carryTo`: the image under an isotopy of the
  front face.
* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isSingle`: one component for each handle.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t n : ℕ}

/-- The attaching maps of the handles of `M_{s,t}`, those on the floor and those on the ceiling. -/
def OneHandlebody.baseFoot (V : OneHandlebody s t) : Fin s ⊕ Fin t → AttachingMap :=
  Sum.elim (fun j => standardFoot j 0) fun j => standardFoot j V.height

namespace Handlebody

/-- The framed link of `W` consists of the bands `b`, and over the handle `x` of `M_{s,t}` only the
band `i x` runs, only once, and over no other one. -/
structure IsSingle (W : Handlebody s t) (b : Fin n → ℝ × ℝ → W.region.Front)
    (i : Fin s ⊕ Fin t → Fin n) : Prop where
  isBandFamily : IsBandFamily (𝓡 3) b
  link_eq : (W.link : Set W.region.Front) = bandSet b
  injective : Injective i
  runsOnce : ∀ x, ∃ c : ℝ, RunsOnce W.region (W.baseFoot x) fun q => b (i x) (q.1 + c, q.2)
  eq_of_mem : ∀ x j q, |q.2| ≤ 1 → ∀ v ∈ shell,
    W.baseFoot x false v ∈ W.region.trace {b j q} → j = i x

/-- An isotopy of the front face keeps the handles of `M_{s,t}`. -/
theorem IsFaceIsotopy.apply_baseFoot {V V' : OneHandlebody s t} {F : ℝ → Space → Space}
    (hF : IsFaceIsotopy s t V.height V'.height F) (x : Fin s ⊕ Fin t) (e : Bool) {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) : F 1 (V.baseFoot x e v) = V'.baseFoot x e v := by
  obtain j | j := x
  · exact hF.floor 1 _ (Or.inr ⟨_, ⟨j, j.2, rfl⟩, e, v, hv, rfl⟩)
  · exact hF.apply_standardFoot j.2 e hv

/-- **Isotopies of the front face keep relative 2-handlebodies that run singly.** -/
theorem IsSingle.carryTo {W : Handlebody s t} {b : Fin n → ℝ × ℝ → W.region.Front}
    {i : Fin s ⊕ Fin t → Fin n} (hW : W.IsSingle b i) (V' : OneHandlebody s t)
    {F : ℝ → Space → Space} (hF : IsFaceIsotopy s t W.height V'.height F)
    (h : W.toOneHandlebody.IsCarriedTo V' (F 1)) :
    (W.carryTo V' hF h).IsSingle (fun j q => (h.isEmbedding hF).map (b j q)) i := by
  have hE := h.isEmbedding hF
  have key : ∀ x, ∀ v ∈ shell, ∀ y : W.region.Front,
      V'.baseFoot x false v ∈ V'.region.trace {hE.map y} ↔
        W.baseFoot x false v ∈ W.region.trace {y} := fun x v hv y => by
    rw [← image_singleton, hE.trace_image, ← hF.apply_baseFoot x false
      (mem_closedBall_of_mem_shell hv), (hF.bijective 1).1.mem_set_image]
  refine ⟨hW.isBandFamily.comp_of_injOn hE.contMDiff_map hE.injective_map.injOn
    (fun x _ => hE.injective_mfderiv_map x) fun _ _ => BoundarylessManifold.isInteriorPoint,
    (congrArg (hE.map '' ·) hW.link_eq).trans (bandSet_comp hE.map b).symm,
    hW.injective, fun x => ?_, fun x j q hq v hv hj => ?_⟩
  · obtain ⟨c, γ, hγ, hc⟩ := hW.runsOnce x
    exact ⟨c, γ, hγ, fun u r hu hr v hv => (key x v hv _).trans (hc u r hu hr v hv)⟩
  · exact hW.eq_of_mem x j q hq v hv ((key x v hv _).1 hj)

/-- A relative 2-handlebody runs singly over `M_{s,t}` when over each handle of `M_{s,t}` a
component of its framed link runs once, and over no other one, and the rest of the framed link does
not meet the feet of the handle. -/
theorem exists_isSingle {W : Handlebody s t} {K : Fin s ⊕ Fin t → ℝ × ℝ → W.region.Front}
    (hK : ∀ x, IsBandFamily (𝓡 3) fun _ : Fin 1 => K x)
    (hL : ∀ x, bandSet (fun _ : Fin 1 => K x) ⊆ (W.link : Set W.region.Front))
    (hc : ∀ x, IsClosed ((W.link : Set W.region.Front) \ bandSet fun _ : Fin 1 => K x))
    (hr : ∀ x, RunsOnce W.region (W.baseFoot x) (K x))
    (hd : ∀ x, Disjoint (W.region.trace ((W.link : Set W.region.Front) \
      bandSet fun _ : Fin 1 => K x)) (balls {W.baseFoot x}))
    (hxy : ∀ x y, x ≠ y → Disjoint (W.region.trace (bandSet fun _ : Fin 1 => K x))
      (balls {W.baseFoot y})) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → W.region.Front) (i : Fin s ⊕ Fin t → Fin n),
      W.IsSingle b i := by
  have := W.link.isManifold
  have := W.link.t2Space
  have hb : ∀ x, bandSet (fun _ : Fin 1 => K x) = band (fun _ : Fin 1 => K x) 0 := fun x =>
    (bandSet_eq_iUnion _).trans (ciSup_unique (s := fun i => band (fun _ : Fin 1 => K x) i))
  have hcl : ∀ x, IsClosed (bandSet fun _ : Fin 1 => K x) := fun x =>
    hb x ▸ ((hK x).isCompact_band 0).isClosed
  have hdis : ∀ x y, x ≠ y →
      Disjoint (bandSet fun _ : Fin 1 => K x) (bandSet fun _ : Fin 1 => K y) := fun x y h => by
    obtain h1 | h1 := isPreconnected_iff_subset_of_disjoint_closed.1
      ((hK x).isConnected_band 0).isPreconnected _ _ (hcl y) (hc y)
      (by rw [← hb, union_sdiff_cancel (hL y)]; exact hL x) (by simp)
    · obtain ⟨γ, hγ, h2⟩ := hr x
      have h3 : γ 0 ∈ shell := ⟨by rw [hγ]; norm_num, by rw [hγ]; norm_num⟩
      obtain ⟨h4, h5⟩ := (h2 0 0 (by norm_num) (by norm_num) (γ 0) h3).2 ⟨by norm_num, by simp⟩
      exact (disjoint_left.1 (hxy y x h.symm)
        ⟨h4, h1 ⟨(0, 0), by simp, (mem_singleton_iff.1 h5).symm⟩⟩
        ⟨_, rfl, false, _, mem_closedBall_of_mem_shell h3, rfl⟩).elim
    · exact disjoint_left.2 fun z hz => (h1 (hb x ▸ hz)).2
  let e := finSumFinEquiv (m := s) (n := t)
  have hk : IsBandFamily (𝓡 3) fun j => K (e.symm j) := by
    refine ⟨fun j => (hK _).1 0, fun j => (hK _).2.1 0, fun j => (hK _).2.2.1 0,
      fun j j' u r u' r' hr hr' h => ?_, fun j => (hK _).2.2.2.2 0⟩
    obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (hdis _ _ (e.symm.injective.ne hne)) ⟨0, u, r, hr, rfl⟩
        ⟨0, u', r', hr', h.symm⟩
    exact ⟨rfl, ((hK _).2.2.2.1 0 0 u r u' r' hr hr' h).2⟩
  have hU : bandSet (fun j => K (e.symm j)) = ⋃ x, bandSet fun _ : Fin 1 => K x := by
    ext z
    simp only [mem_iUnion]
    exact ⟨fun ⟨j, u, r, h⟩ => ⟨_, 0, u, r, h⟩,
      fun ⟨x, _, u, r, h⟩ => ⟨e x, u, r, by simpa using h⟩⟩
  have hX : IsClosed ((W.link : Set W.region.Front) \ bandSet fun j => K (e.symm j)) := by
    have h : (W.link : Set W.region.Front) \ (bandSet fun j => K (e.symm j)) =
        (W.link : Set W.region.Front) ∩ ⋂ x, (W.link : Set W.region.Front) \
          bandSet fun _ : Fin 1 => K x := by
      ext z
      simp only [hU, mem_sdiff, mem_inter_iff, mem_iInter, mem_iUnion, not_exists]
      exact ⟨fun h => ⟨h.1, fun x => ⟨h.1, h.2 x⟩⟩, fun h => ⟨h.1, fun x => (h.2 x).2⟩⟩
    obtain ⟨m, a, ha, hLa⟩ := W.link.exists_bands
    have h' : (W.link : Set W.region.Front) = ⋃ i, band a i := hLa.trans (bandSet_eq_iUnion a)
    rw [h]
    exact (h' ▸ isClosed_iUnion_of_finite fun i => (ha.isCompact_band i).isClosed).inter
      (isClosed_iInter hc)
  have hY : IsClosed (bandSet fun j => K (e.symm j)) := hU ▸ isClosed_iUnion_of_finite hcl
  have hS : (bandSet fun j => K (e.symm j)) ⊆ (W.link : Set W.region.Front) :=
    hU ▸ iUnion_subset hL
  obtain ⟨C, hC⟩ := KirbySlide.exists_coe_eq_of_isClosed W.link hX hY disjoint_sdiff_left
    (sdiff_union_of_subset hS).symm
  obtain ⟨m, a, ha, hCa⟩ := C.exists_bands
  have hCa : (W.link : Set W.region.Front) \ (bandSet fun j => K (e.symm j)) = bandSet a :=
    hC.symm.trans hCa
  refine ⟨_, Fin.append a fun j => K (e.symm j), fun x => Fin.natAdd m (e x),
    ha.append hk (hCa ▸ disjoint_sdiff_left), ?_, (Fin.natAdd_injective _ _).comp e.injective,
    fun x => ⟨0, ?_⟩, fun x j q hq v hv h => ?_⟩
  · rw [bandSet_append, ← hCa, sdiff_union_of_subset hS]
  · simpa using hr x
  · have h1 : W.baseFoot x false v ∈ balls {W.baseFoot x} :=
      ⟨_, rfl, false, v, mem_closedBall_of_mem_shell hv, rfl⟩
    obtain ⟨h2, h3⟩ := h
    rw [mem_singleton_iff] at h3
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left] at h3
      have h4 : a j q ∈ bandSet a := ⟨j, q.1, q.2, hq, rfl⟩
      rw [← hCa, hU] at h4
      exact (disjoint_left.1 (hd x)
        ⟨h2, h3 ▸ h4.1, fun h => h4.2 (mem_iUnion.2 ⟨x, h3 ▸ h⟩)⟩ h1).elim
    | right j =>
      rw [Fin.append_right] at h3
      obtain h4 | h4 := eq_or_ne (e.symm j) x
      · rw [← h4, e.apply_symm_apply]
      · exact (disjoint_left.1 (hxy _ _ h4) ⟨h2, 0, q.1, q.2, hq, h3.symm⟩ h1).elim

end Handlebody

end FurtherNotions.RelativeHandlebody

end
