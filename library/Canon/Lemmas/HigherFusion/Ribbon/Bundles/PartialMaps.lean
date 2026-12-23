import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Basic

/-!
# Framed maps from open parts of families of manifolds with walls

A constructible bundle over the 1-simplex with given fibres over the two vertices is, up to
homotopy, a framed map from an open part of the one fibre to the other.  Such maps pull back along
smooth maps of the parameters and restrict to the preimages of open parts of their target.

## Main definitions

* `HigherFusion.FramedFamily.PartialMap W W' C`: the framed maps from open parts of `W` to `W'`,
  over the parameters in `C`.
* `HigherFusion.FramedFamily.PartialMap.pull`, `HigherFusion.FramedFamily.PartialMap.cut`: the two
  operations.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.FramedFamily

open ParameterSpace (IsSmooth)

variable {Q Q' R : ParameterSpace} {W W' : FramedFamily Q} {C D : Set Q.Point}

/-- Framed maps to families with the same points and walls, and the same frames on them. -/
theorem IsFramedMap.congr_target {V : FramedFamily Q'} {ρ : Q.Point → Q'.Point}
    {f : Q.Points W.dim → Fin V.dim → ℝ}
    {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (hf : W.IsFramedMap V ρ C f F) {S T : Set (Q'.Points V.dim)}
    {A : Q'.Points V.dim → Matrix (Fin 3) (Fin V.dim) ℝ} (hS : V.space = S) (hT : V.wall = T)
    (hA : ∀ z ∈ S, V.frame z = A z) (hW : W.wall ⊆ W.space) :
    W.IsFramedMap ⟨V.dim, S, T, A⟩ ρ C f F := by
  subst hS hT
  have h {w} (hw : w ∈ W.space) (hC : w.2 ∈ C) := hA _ (hf.mapsTo w hw hC)
  have h' {w} (hw : w ∈ W.space) (hC : w.2 ∈ C) :
      wallPlane ⟨V.dim, V.space, V.wall, A⟩ (f w, ρ w.2) = V.wallPlane (f w, ρ w.2) :=
    congrArg (fun A => (A *ᵥ ·) '' tangentConeAt ℝ {y | (y, ρ w.2) ∈ V.wall} (f w)) (h hw hC).symm
  exact
    { hf with
      hasFDerivWithinAt := fun w hw hC => by
        obtain ⟨L, hL, hv⟩ := hf.hasFDerivWithinAt w hw hC
        exact ⟨L, hL, fun v hv' => (congrArg (· *ᵥ L v) (h hw hC).symm).trans (hv v hv')⟩
      singular := fun w hw hC hd => (h' hw hC).symm ▸ hf.singular w hw hC hd
      wall := fun w hw hC => (h' (hW hw) hC).symm ▸ hf.wall w hw hC }

/-- A framed map to the family `W'` from an open part of the family `W` over the parameters in the
set `C`. -/
@[ext]
structure PartialMap (W W' : FramedFamily Q) (C : Set Q.Point) where
  /-- The open part. -/
  U : Set (Q.Points W.dim)
  /-- The map. -/
  map : Q.Points W.dim → Fin W'.dim → ℝ
  /-- Its homotopy of frames. -/
  frame : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  exists_isOpen : ∃ O, IsOpen O ∧ U = O ∩ {w ∈ W.space | w.2 ∈ C}
  isFramedMap : (W.inter U).IsFramedMap W' id C map frame

namespace PartialMap

variable (f : PartialMap W W' C)

/-- The open part lies in the family. -/
theorem subset {w : Q.Points W.dim} (hw : w ∈ f.U) : w ∈ W.space ∧ w.2 ∈ C :=
  have ⟨_, _, h⟩ := f.exists_isOpen
  (h.le hw).2

/-- The map leads to the other family. -/
theorem mapsTo {w : Q.Points W.dim} (hw : w ∈ f.U) : (f.map w, w.2) ∈ W'.space :=
  f.isFramedMap.mapsTo w ⟨(f.subset hw).1, hw⟩ (f.subset hw).2

/-- The map is continuous. -/
theorem continuousOn_map : ContinuousOn f.map f.U :=
  f.isFramedMap.continuousOn_map.mono fun _ hw => ⟨⟨(f.subset hw).1, hw⟩, (f.subset hw).2⟩

/-- Partial maps with the same open part, and the same values and frames on it, are equal. -/
theorem ext_of_mem {f g : PartialMap W W' C} (hU : ∀ w, w ∈ f.U ↔ w ∈ g.U)
    (h : ∀ w ∈ f.U, f.map w = g.map w ∧ f.frame w = g.frame w) : f = g := by
  have H : ∀ w, f.map w = g.map w ∧ f.frame w = g.frame w := fun w => by
    by_cases hw : w ∈ f.U
    · exact h w hw
    · have h₁ := f.isFramedMap.eq_zero w fun k => hw k.1.2
      have h₂ := g.isFramedMap.eq_zero w fun k => hw ((hU w).2 k.1.2)
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  exact PartialMap.ext (Set.ext hU) (funext fun w => (H w).1) (funext fun w => (H w).2)

/-- The partial map over the parameters `R` given by one over `Q`. -/
def pull (hW : W.wall ⊆ W.space) (g : R.Point → Q.Point) (hg : IsSmooth g) :
    PartialMap (W.pull g) (W'.pull g) (g ⁻¹' C) where
  U := {x | (x.1, g x.2) ∈ f.U}
  map x := f.map (x.1, g x.2)
  frame x := f.frame (x.1, g x.2)
  exists_isOpen := by
    obtain ⟨O, hO, h⟩ := f.exists_isOpen
    have hc : Continuous fun x : R.Points W.dim => (x.1, g x.2) :=
      continuous_fst.prodMk (hg.continuous.comp' continuous_snd)
    exact ⟨_, hO.preimage hc, Set.ext fun x => Set.ext_iff.1 h (x.1, g x.2)⟩
  isFramedMap := f.isFramedMap.pull (σ := id) (q' := g) hg (fun _ _ => rfl)
    (inter_subset_inter_left _ hW)

/-- The same map to a family with the same points and walls, and the same frames on them. -/
def congr (hW : W.wall ⊆ W.space) (hC : C = D) {S T : Set (Q.Points W'.dim)}
    {A : Q.Points W'.dim → Matrix (Fin 3) (Fin W'.dim) ℝ} (hS : W'.space = S) (hT : W'.wall = T)
    (hA : ∀ z ∈ S, W'.frame z = A z) : PartialMap W ⟨W'.dim, S, T, A⟩ D where
  U := f.U
  map := f.map
  frame := f.frame
  exists_isOpen := hC ▸ f.exists_isOpen
  isFramedMap := hC ▸ f.isFramedMap.congr_target hS hT hA (inter_subset_inter_left _ hW)

/-- The restriction to the preimage of an open part of the other family, over fewer parameters. -/
def cut (hW : W.wall ⊆ W.space) (hW' : W'.wall ⊆ W'.space) (h : D ⊆ C) {V : Set (Q.Points W'.dim)}
    (hV : ∃ O, IsOpen O ∧ V = O ∩ {w ∈ W'.space | w.2 ∈ D}) : PartialMap W (W'.inter V) D where
  U := {w ∈ f.U | (f.map w, w.2) ∈ V}
  map := {w ∈ f.U | (f.map w, w.2) ∈ V}.indicator f.map
  frame := {w ∈ f.U | (f.map w, w.2) ∈ V}.indicator f.frame
  exists_isOpen := by
    obtain ⟨O, hO, hU⟩ := f.exists_isOpen
    obtain ⟨O', hO', hV⟩ := hV
    obtain ⟨O₂, hO₂, e⟩ := continuousOn_iff'.1
      (f.continuousOn_map.prodMk continuous_snd.continuousOn) O' hO'
    refine ⟨O ∩ O₂, hO.inter hO₂, Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
    · exact ⟨⟨(hU.le hw.1).1, (e.le ⟨(hV.le hw.2).1, hw.1⟩).1⟩, (f.subset hw.1).1,
        (hV.le hw.2).2.2⟩
    · have hw' : w ∈ f.U := hU.ge ⟨hw.1.1, hw.2.1, h hw.2.2⟩
      exact ⟨hw', hV.ge ⟨(e.ge ⟨hw.1.2, hw'⟩).1, f.mapsTo hw', hw.2.2⟩⟩
  isFramedMap := by
    set S : Set (Q.Points W.dim) := {w ∈ f.U | (f.map w, w.2) ∈ V}
    obtain ⟨O, hO, hV⟩ := hV
    have hD {w} (hw : (f.map w, w.2) ∈ V) : w.2 ∈ D := (hV.le hw).2.2
    have hS : S ∩ {w ∈ (W.inter f.U).space | w.2 ∈ D} = S :=
      inter_eq_left.2 fun w hw => ⟨⟨(f.subset hw.1).1, hw.1⟩, hD hw.2⟩
    have hS' : S ∩ f.U = S := inter_eq_left.2 fun w hw => hw.1
    have hc : ContinuousOn (fun w => (f.map w, w.2)) (W.inter f.U).space :=
      (f.continuousOn_map.prodMk continuous_snd.continuousOn).mono inter_subset_right
    have H := (f.isFramedMap.mono h (inter_subset_inter_left _ hW)).inter (D := D) (C' := D)
      (S := S) (S' := V) (fun w hw => ?_) (fun w hw => ?_) (fun w hw hC => ?_)
      (inter_subset_inter_left _ hW) hW'
    · rw [indicator_indicator, indicator_indicator, hS] at H
      have e (T : Set (Q.Points W.dim)) : (T ∩ f.U) ∩ S = T ∩ S :=
        (inter_assoc _ _ _).trans (congrArg (T ∩ ·) ((inter_comm _ _).trans hS'))
      exact H.congr (FramedFamily.ext rfl (heq_of_eq (e _)) (heq_of_eq (e _))
        (heq_of_eq ((indicator_indicator _ _ _).trans (congrArg (Set.indicator · _) hS')))) rfl rfl
        rfl
    · filter_upwards [(hc w hw.1).eventually (hO.mem_nhds (hV.le hw.2.2).1), self_mem_nhdsWithin]
        with z hz hz'
      exact ⟨fun h => hD h.2, fun h => ⟨hz'.2, hV.ge ⟨hz, f.mapsTo hz'.2, h⟩⟩⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hV.le hw.2).1), self_mem_nhdsWithin]
        with z hz hz'
      exact ⟨fun h => (hV.le h).2.2, fun h => hV.ge ⟨hz, hz', h⟩⟩
    · rw [indicator_of_mem (s := {w ∈ (W.inter f.U).space | w.2 ∈ D}) ⟨hw, hC⟩]
      exact and_iff_right hw.2

/-- The values of the restriction. -/
theorem cut_of_mem (hW : W.wall ⊆ W.space) (hW' : W'.wall ⊆ W'.space) (h : D ⊆ C)
    {V : Set (Q.Points W'.dim)} (hV : ∃ O, IsOpen O ∧ V = O ∩ {w ∈ W'.space | w.2 ∈ D})
    {w : Q.Points W.dim} (hw : w ∈ (f.cut hW hW' h hV).U) :
    (f.cut hW hW' h hV).map w = f.map w ∧ (f.cut hW hW' h hV).frame w = f.frame w :=
  ⟨indicator_of_mem hw f.map, indicator_of_mem hw f.frame⟩

end PartialMap

end HigherFusion.FramedFamily

end
