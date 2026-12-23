import Canon.Lemmas.HigherFusion.Ribbon.Bundles.CleanLinks
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FoldBundles
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FoldsOverWalls
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkIsomorphisms
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkOperations

/-!
# Composites of constructible link maps

A framed map is a constructible bundle if and only if it is a fold at every point over the walls,
and composites of folds are folds.  So composites of constructible bundles are constructible.

## Main results

* `HigherFusion.FramedFamily.IsConstructibleMap.comp`: composites of framed maps.
* `HigherFusion.FramedFamily.IsConstructibleMap.comp_link`: composites of link maps, over the open
  faces of the cube.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace}

namespace FramedFamily

variable {Q Q' Q'' : ParameterSpace} {W : FramedFamily Q} {W' : FramedFamily Q'}
  {W'' : FramedFamily Q''} {ρ : Q.Point → Q'.Point} {ρ' : Q'.Point → Q''.Point} {B C : Set Q.Point}
  {B' C' : Set Q'.Point} {B'' C'' : Set Q''.Point} {f f' : Q.Points W.dim → Fin W'.dim → ℝ}
  {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
  {g : Q'.Points W'.dim → Fin W''.dim → ℝ}
  {G : Q'.Points W'.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} {w : Q.Points W.dim}

/-- Functions that agree on a set are smooth there together. -/
theorem _root_.HigherFusion.ParameterSpace.IsSmoothOn.congr {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : Q.Points N → E} {S : Set (Q.Points N)}
    (hf : Q.IsSmoothOn f S) (h : ∀ w ∈ S, f' w = f w) : Q.IsSmoothOn f' S := fun w hw =>
  have ⟨g, hg, hfg⟩ := hf w hw
  ⟨g, hg, by filter_upwards [hfg, self_mem_nhdsWithin] with z hz hzS using (h z hzS).trans hz⟩

/-- Being a fold at a point depends only on the map near this point. -/
theorem IsFoldAt.congr (h : W.IsFoldAt W' ρ C C' f w) (hw : f' w = f w)
    (hf : ∀ z ∈ W.space, z.2 ∈ C → f' z = f z) : W.IsFoldAt W' ρ C C' f' w := by
  intro m' φ' κ' h'
  rw [hw] at h'
  obtain ⟨m, φ, κ, e, h1, h2⟩ := h m' φ' κ' h'
  refine ⟨m, φ, κ, e, h1, h2.mono fun z hz hzW hzC => ?_⟩
  rw [hf z hzW hzC]
  exact hz hzW hzC

/-- Being constructible depends only on the map over the parameters. -/
theorem IsConstructibleMap.congr (h : W.IsConstructibleMap W' ρ C f) (hW : W.wall ⊆ W.space)
    (hf : ∀ z ∈ W.space, z.2 ∈ C → f' z = f z) : W.IsConstructibleMap W' ρ C f' := by
  have h1 {B : Set ((cube W'.dim).prod Q).Point} (hB : ∀ z ∈ B, z.2 ∈ C)
      (h : (W.fibres f).IsFibreBundle B) : (W.fibres f').IsFibreBundle B :=
    h.pullOn (g := _root_.id) ((cube W'.dim).prod Q).contDiff_vec_retract
      (mapsTo_id B)
      (fun w hw => and_congr_right fun h => by rw [hf _ h (hB _ hw)]; rfl)
      fun w hw => and_congr_right fun h => by rw [hf _ (hW h) (hB _ hw)]; rfl
  exact ⟨h1 (fun z hz => hz.2) h.1, h1 (fun z hz => hz.2) h.2⟩

/-- **Composites of constructible framed maps are constructible.** -/
theorem IsConstructibleMap.comp [FiniteDimensional ℝ Q.Vec] [FiniteDimensional ℝ Q'.Vec]
    (hW : W.IsManifold B) (hC : C ⊆ B) (hW' : W'.IsManifold B') (hC' : C' ⊆ B')
    (hW'' : W''.IsManifold B'') (hC'' : C'' ⊆ B'')
    (hCs : ∀ b ∈ C, ∀ᶠ b' in 𝓝[C] b, ∀ t ∈ Icc (0 : ℝ) 1,
      Q.retract (Q.vec b' + t • (Q.vec b - Q.vec b')) ∈ C)
    (hρ : ParameterSpace.IsSmooth ρ) (hρC : MapsTo ρ C C') (hf : W.IsFramedMap W' ρ C f F)
    (hfs : Q.IsSmoothOn f {w ∈ W.space | w.2 ∈ C})
    (hρ' : ParameterSpace.IsSmooth ρ') (hρC' : MapsTo ρ' C' C'') (hg : W'.IsFramedMap W'' ρ' C' g G)
    (hgs : Q'.IsSmoothOn g {w ∈ W'.space | w.2 ∈ C'})
    (cf : W.IsConstructibleMap W' ρ C f) (cg : W'.IsConstructibleMap W'' ρ' C' g) :
    W.IsConstructibleMap W'' (ρ' ∘ ρ) C fun w => g (f w, ρ w.2) := by
  have hψ : ∀ z ∈ W.space, z.2 ∈ C → {w ∈ W.space | w.2 ∈ C}.indicator
    (fun w => g (f w, ρ w.2)) z = g (f z, ρ z.2) := fun z hz hzC =>
      indicator_of_mem (s := {w ∈ W.space | w.2 ∈ C}) ⟨hz, hzC⟩ _
  refine IsConstructibleMap.congr (isConstructibleMap_of_isFoldAt hW hC hW'' hC'' hCs
    (hρ'.comp hρ) (hρC'.comp hρC) (hf.comp hg hρ hρC hW.subset) ?_ fun w hw hwC hwW => ?_)
      hW.subset fun z hz hzC => (hψ z hz hzC).symm
  · exact (hgs.comp hfs (hρ.isSmoothOn _) fun w hw => ⟨hf.mapsTo w hw.1 hw.2, hρC hw.2⟩).congr
      fun w hw => hψ w hw.1 hw.2
  · refine IsFoldAt.congr ?_ (hψ w hw hwC) hψ
    refine IsFoldAt.comp hρ hρC hf hw hwC ?_ ?_
    · by_cases h : (f w, ρ w.2) ∈ W'.wall
      · exact cf.isFoldAt hW hC hW' hC' hρ hρC hf hfs hw hwC h
      · exact hf.isFoldAt_of_notMem_wall hW hC hW'.subset hρ hρC hfs hw hwC h
    · rw [hψ w hw hwC] at hwW
      exact cg.isFoldAt hW' hC' hW'' hC'' hρ' hρC' hg hgs (hf.mapsTo w hw hwC) (hρC hwC) hwW

section

variable {i j k : ℕ} {W : FramedFamily (P.prod (cube k))} {W' : FramedFamily (P.prod (cube j))}
  {W'' : FramedFamily (P.prod (cube i))} {f : (P.prod (cube k)).Points W.dim → Fin W'.dim → ℝ}
  {F : (P.prod (cube k)).Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
  {g : (P.prod (cube j)).Points W'.dim → Fin W''.dim → ℝ}
  {G : (P.prod (cube j)).Points W'.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- Open faces of the cube with one parameter are star-shaped. -/
theorem retract_mem_openFace {p : P.Point} {Z : Set (Fin j)} {b b' : (P.prod (cube j)).Point}
    (hb : b.1 = p ∧ b.2 ∈ face i j ∧ ∀ k, b.2 k = 0 ↔ k ∈ Z)
    (hb' : b'.1 = p ∧ b'.2 ∈ face i j ∧ ∀ k, b'.2 k = 0 ↔ k ∈ Z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.prod (cube j)).retract ((P.prod (cube j)).vec b' + t • ((P.prod (cube j)).vec b -
      (P.prod (cube j)).vec b')) ∈ {b : (P.prod (cube j)).Point |
        b.1 = p ∧ b.2 ∈ face i j ∧ ∀ k, b.2 k = 0 ↔ k ∈ Z} := by
  have h := (Region.convex_openFace Z).add_smul_sub_mem ⟨hb'.2.1.1, hb'.2.2⟩ ⟨hb.2.1.1, hb.2.2⟩ ht
  refine ⟨?_, ⟨h.1, fun hij => (h.2 _).2 ((hb.2.2 _).1 (hb.2.1.2 hij))⟩, h.2⟩
  change P.retract (P.vec b'.1 + t • (P.vec b.1 - P.vec b'.1)) = p
  rw [hb.1, hb'.1, sub_self, smul_zero, add_zero, P.retract_vec]

/-- **Composites of constructible link maps are constructible**, over the open faces of the cube. -/
theorem IsConstructibleMap.comp_link [FiniteDimensional ℝ P.Vec] {h : i ≤ j} {h' : j ≤ k}
    (hW : W.IsManifold (overCube P k)) (hW' : W'.IsManifold (overCube P j))
    (hW'' : W''.IsManifold (overCube P i))
    (hf : W.IsFramedMap W' (Prod.map id (lower h')) {b | b.2 ∈ face j k} f F)
    (hg : W'.IsFramedMap W'' (Prod.map id (lower h)) {b | b.2 ∈ face i j} g G) {p : P.Point}
    {Z : Set (Fin k)} (hi : ∀ hik : i < k, ⟨i, hik⟩ ∈ Z) (hj : ∀ hjk : j < k, ⟨j, hjk⟩ ∈ Z)
    (cf : W.IsConstructibleMap W' (Prod.map id (lower h'))
      {b | b.1 = p ∧ b.2 ∈ face j k ∧ ∀ l, b.2 l = 0 ↔ l ∈ Z} f)
    (cg : W'.IsConstructibleMap W'' (Prod.map id (lower h))
      {b | b.1 = p ∧ b.2 ∈ face i j ∧ ∀ l, b.2 l = 0 ↔ l ∈ {l : Fin j | l.castLE h' ∈ Z}} g) :
    W.IsConstructibleMap W'' (Prod.map id (lower (h.trans h')))
      {b | b.1 = p ∧ b.2 ∈ face i k ∧ ∀ l, b.2 l = 0 ↔ l ∈ Z}
      fun w => g (f w, w.2.1, lower h' w.2.2) := by
  have hC : {b : (P.prod (cube k)).Point | b.1 = p ∧ b.2 ∈ face i k ∧ ∀ l, b.2 l = 0 ↔ l ∈ Z} =
      {b | b.1 = p ∧ b.2 ∈ face j k ∧ ∀ l, b.2 l = 0 ↔ l ∈ Z} := by
    refine Set.ext fun b => and_congr_right fun _ => and_congr_left fun hb => ?_
    exact and_congr_right fun _ => iff_of_true (fun h => (hb _).2 (hi h)) fun h => (hb _).2 (hj h)
  rw [hC]
  set C : Set (P.prod (cube k)).Point := {b | b.1 = p ∧ b.2 ∈ face j k ∧ ∀ l, b.2 l = 0 ↔ l ∈ Z}
  set C' : Set (P.prod (cube j)).Point :=
    {b | b.1 = p ∧ b.2 ∈ face i j ∧ ∀ l, b.2 l = 0 ↔ l ∈ {l : Fin j | l.castLE h' ∈ Z}}
  have hCC : MapsTo (Prod.map id (lower h')) C C' := fun b hb =>
    ⟨hb.1, ⟨fun l => hb.2.1.1 _, fun hij => (hb.2.2 _).2 (hi (hij.trans_le h'))⟩,
      fun l => hb.2.2 _⟩
  have hf₁ : ∀ w ∈ W.space, w.2 ∈ C → {w ∈ W.space | w.2 ∈ C}.indicator f w = f w :=
    fun w hw hwC => indicator_of_mem (s := {w ∈ W.space | w.2 ∈ C}) ⟨hw, hwC⟩ _
  have hg₁ : ∀ w ∈ W'.space, w.2 ∈ C' → {w ∈ W'.space | w.2 ∈ C'}.indicator g w = g w :=
    fun w hw hwC => indicator_of_mem (s := {w ∈ W'.space | w.2 ∈ C'}) ⟨hw, hwC⟩ _
  have hfs := ((isSmoothOn_face hW.exists_isChartAt hf.contDiffOn).mono
    fun w (hw : w ∈ {w ∈ W.space | w.2 ∈ C}) => ⟨hw.1, hw.2.2.1⟩).congr fun w hw => hf₁ w hw.1 hw.2
  have hgs := ((isSmoothOn_face hW'.exists_isChartAt hg.contDiffOn).mono
    fun w (hw : w ∈ {w ∈ W'.space | w.2 ∈ C'}) => ⟨hw.1, hw.2.2.1⟩).congr
      fun w hw => hg₁ w hw.1 hw.2
  refine ((cf.congr hW.subset hf₁).comp hW (fun b hb => hb.2.1.1) hW' (fun b hb => hb.2.1.1)
    hW'' (C'' := overCube P i) subset_rfl (fun b hb => ?_)
    (Region.isSmooth_lower h') hCC (hf.mono (fun b hb => hb.2.1) hW.subset) hfs
    (Region.isSmooth_lower h)
    (fun b hb l => hb.2.1.1 _) (hg.mono (fun b hb => hb.2.1) hW'.subset) hgs
    (cg.congr hW'.subset hg₁)).congr hW.subset fun w hw hwC => ?_
  · exact eventually_nhdsWithin_of_forall fun b' hb' t ht => retract_mem_openFace hb hb' ht
  · dsimp only
    rw [hf₁ w hw hwC]
    exact (hg₁ _ (hf.mapsTo w hw hwC.2.1) (hCC hwC)).symm

end

end FramedFamily

end HigherFusion

end
