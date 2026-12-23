import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FromRegions
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkCharts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Links

/-!
# Link maps that are fibre bundles over the walls at every point

The link maps of regions that satisfy this condition at every point are constructible bundles: over
the walls, and over their complement, the fibres are a product near every point and form a proper
family.

## Main results

* `HigherFusion.Region.isConstructibleMap_of_isCleanOver`
* `HigherFusion.Region.SimplexBundle.IsConstructible.hasConstructibleLinks`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube)

variable {P : ParameterSpace} {D E : Region P} {i j : ℕ} {U : Set (P.prod (cube j)).Space}
  {V : Set (P.prod (cube i)).Space} {h : i ≤ j} {f : (P.prod (cube j)).Space → Fin 3 → ℝ}
  {F : (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
  {B : Set ((cube 3).prod (P.prod (cube j))).Point}
  {w : ((cube 3).prod (P.prod (cube j))).Points 3}

/-- Over the walls the fibres are a product near every point. -/
theorem exists_isProductAt_of_isClean (hD : D.IsBoundedManifold) (hU : IsOpenPart D U)
    (hf : IsFramedMap (resolved D {x | x.2.2 ∈ face i j})
      ((resolved E V).pull (Prod.map id (lower h))) (U ∩ {x | x.2.2 ∈ face i j}) f F)
    (hw : w ∈ ((unzipFamily D U).fibres f).space) (hwB : w.2 ∈ B) (hi : w.2.2.2 ∈ face i j)
    (hc : IsClean (nearFace U i (w.1, w.2.2)) (D.pull Prod.fst).wall f (F (w.1, w.2.2) 0)
      (w.1, w.2.2))
    (hB : ∀ᶠ b in 𝓝 w.2, b ∈ B → b.1 2 = w.2.1 2 ∧ b.2.1 = w.2.2.1 ∧ (∀ k, b.2.2 k ∈ Icc 0 1) ∧
      ∀ k, w.2.2.2 k = 0 → b.2.2 k = 0) :
    ∃ s s' φ κ, LineFamily.IsProductAt (((unzipFamily D U).fibres f).vectors B)
      (((unzipFamily D U).fibres f).wallVectors B) (((cube 3).prod (P.prod (cube j))).vec '' B)
        (.id ℝ ℝ) (((cube 3).prod (P.prod (cube j))).toVec w) s s' φ κ := by
  obtain ⟨Φ, S, m, e, hΦ, hΦ', hm, h1⟩ := exists_coordinates_of_isClean hD hU hf hw.1.2 hi hc
  have ht : Tendsto (fun z : ((cube 3).prod (P.prod (cube j))).Points 3 => (z.1, z.2.2.2)) (𝓝 w)
    (𝓝 (w.1, w.2.2.2)) := Continuous.tendsto (by fun_prop) w
  have ht' : Tendsto (fun z : ((cube 3).prod (P.prod (cube j))).Points 3 => (z.1, z.2.2)) (𝓝 w)
    (𝓝 (w.1, w.2.2)) := Continuous.tendsto (by fun_prop) w
  have hB' := (continuous_snd.tendsto w).eventually hB
  refine FramedFamily.exists_isProductAt hw hwB hΦ hΦ' 0 (S := {s ∈ S | e s = 0}) hm ?_ ?_
  · filter_upwards [ht.eventually h1, ht'.eventually (hU.eventually hw.1.2), hB']
    rintro ⟨y, z, q, c⟩ h2 h3 h4 h5
    obtain ⟨h6, hq, h7, h8⟩ := h4 h5
    obtain rfl : q = w.2.2.1 := hq
    obtain ⟨h8, h9⟩ := h2 h7 h8
    have h6 : z 2 = w.2.1 2 := h6
    simp only [zero_apply, sub_zero]
    refine ⟨fun ⟨h5, h10⟩ => ?_, fun ⟨h5, h10⟩ => ?_⟩
    · obtain ⟨h11, h12, h13, -⟩ := h9 h5.1
      refine ⟨⟨h11.trans (congrFun h10 0), h12.trans (congrFun h10 1)⟩, h8.1 h5.1,
        h13.symm.trans ?_⟩
      rw [h10, hw.2, h6, sub_self, sign_zero]
    · have hD := h8.2 h10.1
      obtain ⟨h11, h12, h13, -⟩ := h9 hD
      have h13 := h13.trans h10.2
      rw [hw.2, sign_eq_zero_iff, sub_eq_zero, ← h6] at h13
      refine ⟨⟨hD, h3.2 ⟨hD, h7⟩⟩, funext fun k => ?_⟩
      fin_cases k
      exacts [h11.symm.trans h5.1, h12.symm.trans h5.2, h13]
  · filter_upwards [ht.eventually h1, hB']
    rintro ⟨y, z, q, c⟩ h2 h4 h5 h6
    obtain ⟨-, hq, h7, h8⟩ := h4 h5
    obtain rfl : q = w.2.2.1 := hq
    rw [zero_apply, sub_zero, ← ((h2 h7 h8).2 h6.1.1).2.2.2]
    exact ⟨fun h => h.1.1.2, fun h => ⟨⟨⟨h6.1.1, h⟩, h6.1.2⟩, h6.2⟩⟩

/-- Over the complement of the walls the fibres are a product near every point. -/
theorem exists_isProductAt_of_notMem_wall (hD : D.IsBoundedManifold) (hU : IsOpenPart D U)
    (hf : IsFramedMap (resolved D {x | x.2.2 ∈ face i j})
      ((resolved E V).pull (Prod.map id (lower h))) (U ∩ {x | x.2.2 ∈ face i j}) f F)
    (hw : w ∈ ((unzipFamily D U).fibres f).space) (hwB : w.2 ∈ B) (hi : w.2.2.2 ∈ face i j)
    (hwE : (w.2.1, w.2.2.1) ∉ E.wall)
    (hB : ∀ᶠ b in 𝓝 w.2, b ∈ B → b.2.1 = w.2.2.1 ∧ (∀ k, b.2.2 k ∈ Icc 0 1) ∧
      ∀ k, w.2.2.2 k = 0 → b.2.2 k = 0) :
    ∃ s s' φ κ, LineFamily.IsProductAt (((unzipFamily D U).fibres f).vectors B)
      (((unzipFamily D U).fibres f).wallVectors B) (((cube 3).prod (P.prod (cube j))).vec '' B)
        (.id ℝ ℝ) (((cube 3).prod (P.prod (cube j))).toVec w) s s' φ κ := by
  have hwE' : (f (w.1, w.2.2), w.2.2.1) ∉ E.wall := by rwa [hw.2]
  have hwD : (w.1, w.2.2.1) ∉ D.wall := fun h => hwE' (hf.cut _ ⟨hw.1.2, hi⟩ h).1
  have hdet : IsUnit (F (w.1, w.2.2) 0) := (Matrix.isUnit_iff_isUnit_det _).2
    (Ne.isUnit fun h => hwE' (hf.singular _ ⟨hw.1.2, hi⟩ h).1)
  obtain ⟨G, hG, hGf, hG'⟩ := exists_extension_link hD hU hf hw.1.2 hi
  have hDw := hD.eventually_mem_space hw.1.1 hwD
  have hG'' : (fun a => fderiv ℝ G (w.1, w.2.2.2) (a, 0)) = (F (w.1, w.2.2) 0 *ᵥ ·) :=
    funext fun a => hG' a ((Continuous.tendsto' (f := fun t : ℝ => w.1 + t • a) (by fun_prop) _ _
      (by simp)).eventually (hDw.mono fun y hy => hy.1))
  have hX := eventually_mem_nearFace_iff (i := i) hU hw.1.2 hi
  have ht : Tendsto (fun z : ((cube 3).prod (P.prod (cube j))).Points 3 => (z.1, z.2.2.2)) (𝓝 w)
    (𝓝 (w.1, w.2.2.2)) := Continuous.tendsto (by fun_prop) w
  have hB' := (continuous_snd.tendsto w).eventually hB
  have hDw' := (continuous_fst.tendsto w).eventually hDw
  refine FramedFamily.exists_isProductAt hw hwB hG (hG'' ▸ ⟨Matrix.mulVec_injective_iff_isUnit.2
    hdet, Matrix.mulVec_surjective_iff_isUnit.2 hdet⟩) (.proj 2) (S := {0}) (empty_subset _) ?_ ?_
  · filter_upwards [ht.eventually hGf, ht.eventually hX, hDw', hB']
    rintro ⟨y, z, q, c⟩ h1 h2 h3 h4 h5
    obtain ⟨hq, h7⟩ := h4 h5
    obtain rfl : q = w.2.2.1 := hq
    have h6 := h2.2 ⟨h3.1, h7⟩
    have h1 : G (y, c) = f (y, w.2.2.1, c) := h1 h6
    rw [h1, mem_singleton_iff, sign_eq_zero_iff, sub_eq_zero]
    refine ⟨fun h => ⟨⟨congrFun h.2 0, congrFun h.2 1⟩, congrFun h.2 2⟩, fun h =>
      ⟨⟨h3.1, h6.1.1⟩, funext fun k => ?_⟩⟩
    fin_cases k
    exacts [h.1.1, h.1.2, h.2]
  · filter_upwards [hDw', hB']
    rintro ⟨y, z, q, c⟩ h3 h4 h5 h6
    obtain ⟨hq, h7⟩ := h4 h5
    obtain rfl : q = w.2.2.1 := hq
    exact iff_of_false (fun h => h3.2 h.1.1) fun h => h

/-- The points of the cube whose coordinates vanish exactly in the set `Z` are a convex set. -/
theorem convex_openFace (Z : Set (Fin j)) :
    Convex ℝ {c : Fin j → ℝ | (∀ k, c k ∈ Icc 0 1) ∧ ∀ k, c k = 0 ↔ k ∈ Z} := by
  intro c hc d hd a b ha hb hab
  refine ⟨fun k => convex_Icc 0 1 (hc.1 k) (hd.1 k) ha hb hab, fun k => ?_⟩
  have h1 := mul_nonneg ha (hc.1 k).1
  have h2 := mul_nonneg hb (hd.1 k).1
  change a * c k + b * d k = 0 ↔ k ∈ Z
  rw [add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, mul_eq_zero, hc.2, hd.2]
  refine ⟨fun h => h.1.elim (fun h0 => h.2.resolve_left fun h1 => ?_) _root_.id, fun h =>
    ⟨.inr h, .inr h⟩⟩
  rw [h0, h1, add_zero] at hab
  exact zero_ne_one hab

/-- A set of points over one parameter that is convex near a point is star-shaped near this point,
up to the retraction to the parameters. -/
theorem eventually_retract_mem {b : ((cube 3).prod (P.prod (cube j))).Point} (hb : b ∈ B)
    (hp : ∀ c ∈ B, c.2.1 = b.2.1) {K : Set ((Fin 3 → ℝ) × (Fin j → ℝ))} (hK : Convex ℝ K)
    (h : ∀ᶠ c in 𝓝 (b.1, b.2.2), (c.1, b.2.1, c.2) ∈ B ↔ c ∈ K) :
    ∀ᶠ c in 𝓝[B] b, ∀ t ∈ Icc (0 : ℝ) 1, ((cube 3).prod (P.prod (cube j))).retract
      (((cube 3).prod (P.prod (cube j))).vec c + t • (((cube 3).prod (P.prod (cube j))).vec b -
        ((cube 3).prod (P.prod (cube j))).vec c)) ∈ B := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  have ht : Tendsto (fun c : ((cube 3).prod (P.prod (cube j))).Point => (c.1, c.2.2)) (𝓝 b)
    (𝓝 (b.1, b.2.2)) := Continuous.tendsto (by fun_prop) b
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ht.eventually (Metric.ball_mem_nhds _ hr))]
  rintro ⟨y, q, c⟩ hc hcr t ht
  obtain rfl : q = b.2.1 := hp _ hc
  have hbr := Metric.mem_ball_self (x := (b.1, b.2.2)) hr
  have h1 := (h _ ((convex_ball (b.1, b.2.2) r).add_smul_sub_mem hcr hbr ht)).2
    (hK.add_smul_sub_mem ((h _ hcr).1 hc) ((h _ hbr).1 hb) ht)
  convert h1 using 1
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change P.retract (P.vec b.2.1 + t • (P.vec b.2.1 - P.vec b.2.1)) = b.2.1
  rw [sub_self, smul_zero, add_zero, P.retract_vec]

/-- The fibres over a compact set are compact. -/
theorem isCompact_fibres (hD : D.IsBoundedManifold) (hE : E.IsBoundedManifold)
    (hU : IsOpenPart D U) (hV : IsOpenPart E V)
    (hf : IsFramedMap (resolved D {x | x.2.2 ∈ face i j})
      ((resolved E V).pull (Prod.map id (lower h))) (U ∩ {x | x.2.2 ∈ face i j}) f F)
    {K : Set ((cube 3).prod (P.prod (cube j))).Point} (hKc : IsCompact K)
    (hK : ∀ b ∈ K, (b.1, Prod.map id (lower h) b.2) ∈ (unzipFamily E V).space ∧
      b.2.2 ∈ face i j) : IsCompact {w ∈ ((unzipFamily D U).fibres f).space | w.2 ∈ K} := by
  have hf' := (isFramedMap_unzip_iff hD hE hU hV ((isClosed_face i j).preimage continuous_snd)
    hf.exists_isOpen).1 hf
  have hfc : ContinuousOn f (U ∩ {x | x.2.2 ∈ face i j}) := Map.continuousOn_ψ ⟨_, _, _, hf⟩
  refine (congrArg IsCompact (Set.ext fun w => ⟨?_, fun hw => ?_⟩)).mp
    ((hf'.proper K hK hKc).image_of_continuousOn (f := fun x => (x.1, f x, x.2))
      (continuousOn_fst.prodMk ((hfc.mono fun x hx => ⟨hx.1.2, hx.2.1⟩).prodMk continuousOn_snd)))
  · rintro ⟨x, ⟨hx, -, hxK⟩, rfl⟩
    exact ⟨⟨hx, rfl⟩, hxK⟩
  · have hwK : (f (w.1, w.2.2), w.2.2) = w.2 := Prod.ext hw.1.2 rfl
    exact ⟨(w.1, w.2.2), ⟨hw.1.1, (hK _ hw.2).2, hwK ▸ hw.2⟩, Prod.ext rfl hwK⟩

/-- **Link maps that are fibre bundles over the walls at every point are constructible bundles.** -/
theorem isConstructibleMap_of_isCleanOver [FiniteDimensional ℝ P.Vec] (hD : D.IsBoundedManifold)
    (hE : E.IsBoundedManifold) (hU : IsOpenPart D U) (hV : IsOpenPart E V)
    (hf : IsFramedMap (resolved D {x | x.2.2 ∈ face i j})
      ((resolved E V).pull (Prod.map id (lower h))) (U ∩ {x | x.2.2 ∈ face i j}) f F)
    (hc : IsCleanOver SameFace (D.pull Prod.fst).wall (U ∩ {x | x.2.2 ∈ face i j}) f F)
    (p : P.Point) (Z : Set (Fin j)) :
    (unzipFamily D U).IsConstructibleMap (unzipFamily E V) (Prod.map id (lower h))
      {b | b.1 = p ∧ b.2 ∈ face i j ∧ ∀ k, b.2 k = 0 ↔ k ∈ Z} f := by
  have hnear {b : ((cube 3).prod (P.prod (cube j))).Point}
      (hb : (b.1, Prod.map id (lower h) b.2) ∈ V) : ∀ᶠ c in 𝓝 (b.1, b.2.2),
        (c.1, b.2.1) ∈ E.space → (∀ k, c.2 k ∈ Icc 0 1) → (c.1, b.2.1, lower h c.2) ∈ V := by
    have ht : Tendsto (fun c : (Fin 3 → ℝ) × (Fin j → ℝ) => (c.1, b.2.1, lower h c.2))
      (𝓝 (b.1, b.2.2)) (𝓝 (b.1, Prod.map id (lower h) b.2)) :=
        Continuous.tendsto (by unfold lower; fun_prop) _
    filter_upwards [ht.eventually (hV.eventually hb)] with c h1 h2 h3
    exact h1.2 ⟨h2, fun k => h3 _⟩
  have hface {b c : Fin j → ℝ} (hb : b ∈ face i j ∧ ∀ k, b k = 0 ↔ k ∈ Z) :
      (c ∈ face i j ∧ ∀ k, c k = 0 ↔ k ∈ Z) ↔
        c ∈ {c : Fin j → ℝ | (∀ k, c k ∈ Icc 0 1) ∧ ∀ k, c k = 0 ↔ k ∈ Z} :=
    ⟨fun hc => ⟨hc.1.1, hc.2⟩, fun hc => ⟨⟨hc.1, fun hij => (hc.2 _).2 ((hb.2 _).1 (hb.1.2 hij))⟩,
      hc.2⟩⟩
  have hcon : Convex ℝ {c : (Fin 3 → ℝ) × (Fin j → ℝ) | c.2 ∈ {c : Fin j → ℝ |
      (∀ k, c k ∈ Icc 0 1) ∧ ∀ k, c k = 0 ↔ k ∈ Z}} :=
    (convex_openFace Z).linear_preimage (.snd ℝ _ _)
  refine ⟨FramedFamily.isFibreBundle_of_isCompact (l := .id ℝ ℝ) (fun b hb => ?_)
    (fun w hw hwB => ?_) fun K hK hKc => isCompact_fibres hD hE hU hV hf hKc fun b hb =>
      ⟨⟨(hK hb).1.1.1, (hK hb).1.2⟩, (hK hb).2.2.1⟩,
    FramedFamily.isFibreBundle_of_isCompact (l := .id ℝ ℝ) (fun b hb => ?_) (fun w hw hwB => ?_)
      fun K hK hKc => isCompact_fibres hD hE hU hV hf hKc fun b hb =>
        ⟨(hK hb).1.1, (hK hb).2.2.1⟩⟩
  · obtain ⟨m, -, hm⟩ := hE.exists_shape (x := (b.1, b.2.1)) hb.1.1
    refine eventually_retract_mem hb (fun c hc => hc.2.1.trans hb.2.1.symm)
      (((convex_singleton (b.1 2)).linear_preimage ((LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).comp
        (.fst ℝ _ (Fin j → ℝ)))).inter hcon) ?_
    filter_upwards [hnear hb.1.2, (continuous_fst.tendsto (b.1, b.2.2)).eventually hm] with c h1 h2
    refine ⟨fun hc => ⟨h2.2.1 hc.1.1, (hface hb.2.2).1 hc.2.2⟩, fun hc => ?_⟩
    have hcE := h2.2.2 hc.1
    exact ⟨⟨hcE, h1 hcE.1 hc.2.1⟩, hb.2.1, (hface hb.2.2).2 hc.2⟩
  · obtain ⟨m, -, hm⟩ := hE.exists_shape (x := (w.2.1, w.2.2.1)) hwB.1.1
    refine exists_isProductAt_of_isClean hD hU hf hw hwB hwB.2.2.1 (hc _ ⟨hw.1.2, hwB.2.2.1⟩) ?_
    filter_upwards [(continuous_fst.tendsto w.2).eventually hm]
    rintro ⟨y, q, c⟩ h1 hc
    obtain rfl : q = w.2.2.1 := hc.2.1.trans hwB.2.1.symm
    exact ⟨h1.2.1 hc.1.1, rfl, hc.2.2.1.1, fun k hk => (hc.2.2.2 k).2 ((hwB.2.2.2 k).1 hk)⟩
  · have hbE : (b.1, b.2.1) ∉ E.wall := fun h => hb.1.2 ⟨⟨hb.1.1.1, h⟩, hb.1.1.2⟩
    refine eventually_retract_mem hb (fun c hc => hc.2.1.trans hb.2.1.symm) hcon ?_
    filter_upwards [hnear hb.1.1.2, (continuous_fst.tendsto (b.1, b.2.2)).eventually
      (hE.eventually_mem_space (x := (b.1, b.2.1)) hb.1.1.1 hbE)] with c h1 h2
    exact ⟨fun hc => (hface hb.2.2).1 hc.2.2, fun hc => ⟨⟨⟨h2.1, h1 h2.1 hc.1⟩, fun h => h2.2 h.1⟩,
      hb.2.1, (hface hb.2.2).2 hc⟩⟩
  · exact exists_isProductAt_of_notMem_wall hD hU hf hw hwB hwB.2.2.1
      (fun h => hwB.1.2 ⟨⟨hwB.1.1.1, h⟩, hwB.1.1.2⟩) (.of_forall fun c hc =>
        ⟨hc.2.1.trans hwB.2.1.symm, hc.2.2.1.1, fun k hk => (hc.2.2.2 k).2 ((hwB.2.2.2 k).1 hk)⟩)

/-- Bundles with regions as fibres whose link maps satisfy the condition at every point have
constructible link maps. -/
theorem SimplexBundle.IsConstructible.hasConstructibleLinks [FiniteDimensional ℝ P.Vec] {n : ℕ}
    {b : SimplexBundle P n} (hb : b.IsConstructible) (hD : ∀ j, (b.fibre j).IsBoundedManifold) :
    (b.toConstructible hD).HasConstructibleLinks := fun i j hij =>
  isConstructibleMap_of_isCleanOver (hD j) (hD i) (b.exists_isOpen j) (b.exists_isOpen i)
    (b.isFramedMap i j hij) (hb i j hij)

end HigherFusion.Region

end
