import Canon.Lemmas.HigherFusion.Ribbon.Framings.FramedPoints
import Canon.Lemmas.Topology.StrictLifts

/-!
# Framings of constructible bundles as strict lifts

The framings of the tangent spaces of a constructible bundle by `ℝᵏ` are the strict lifts of its
tangent functor to the vector spaces with an injection to `ℝᵏ`. D. Ayala and J. Francis, *The
cobordism hypothesis*, allow all lifts of functors of `∞`-categories in Definition 2.10. The strict
ones are the injections of the constructible tangent bundle into a trivial bundle of Section 1.2.

A lift is a functor of exit paths, and it remains to show that the injections which it assigns to
the frames depend continuously on the frames. For this a frame is joined to the frames near it by a
continuous family of exit paths with the same start and the same end.

## Main results

* `HigherFusion.WalledBundle.bijective_framing_functor`
-/

open Set Filter Topology
open scoped NNReal
open VectInj.Framed (Inj)

noncomputable section

namespace HigherFusion.WalledBundle

open VectInj.FrameSpace (euclidean Path)

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n}

/-- **The continuity of a framing can be tested on exit paths.** -/
theorem continuous_of_exitPaths {k : ℕ} (φ : ∀ m, B.frames.Frame m → (euclidean k).Frame m)
    (hφ : ∀ {l m} (f : Inj l m) x, φ l (B.frames.restrict f x) = (euclidean k).restrict f (φ m x))
    (h : ∀ x y : B.FramedPoint,
      Continuous fun q : Path x.1.2 y.1.2 × ℝ≥0 => φ _ (q.1.frame q.2)) (m : ℕ) :
    Continuous (φ m) := by
  refine isQuotientMap_image.continuous_iff.2 (continuous_sigma fun j => ?_)
  have key (x : {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y}) :
      Tendsto (fun x => φ m (image ⟨j, x⟩)) (𝓝[{x | x.1.1.1.2 ∈ overStratum P j}] x)
        (𝓝 (φ m (image ⟨j, x⟩))) := by
    have hW := B.isManifold j
    obtain ⟨y₀, hy₀⟩ := B.exists_framedPoint (B.frames.base (m := m) (image ⟨j, x⟩))
    obtain ⟨g, hg, -⟩ := y₀.2.existsUnique_restrict hy₀.symm
    obtain ⟨u, hu, hux⟩ := IsImage.exists_extension (y := y₀.1.2) (g := g)
      (hg ▸ isImage_image (B := B) ⟨j, x⟩)
    obtain ⟨K, hcov, hK⟩ := hW.exists_homotopy (isClosed_overCube P j) u g hux
      (D := overStratum P j) (fun b hb k => Ioc_subset_Icc_self (hb k)) fun b hb b' hb' τ hτ => by
        refine between_mem_overStratum ?_ hb' hτ
        rcases hb with rfl | hb
        exacts [hW.mem_base u.2.1, fun k => Ioc_subset_Icc_self (hb k)]
    have hc : Continuous
        fun x : {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y} => x.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hxu : x.1.1.1 = u.1.1 := congrArg Prod.fst hux
    refine fun V hV => eventually_nhdsWithin_iff.2 ?_
    have hs (s : SignType) : ∀ᶠ x' in 𝓝 x, x'.1.1.1 ∈ K s → φ m (image ⟨j, x'⟩) ∈ V := by
      obtain ⟨hKw, hKD, hcl⟩ := hK s
      by_cases h0 : u.1.1 ∈ closure (K s)
      · obtain ⟨hwall, N, hN, w', hw', H, hH, hp⟩ := hcl h0
        have hKs : K s ⊆ (B.unzip j).space := fun w hw =>
          hKw.elim (fun h => hW.subset (h hw)) fun h => (h hw).1
        -- a frame at the common end of the paths
        obtain ⟨d, y, hy, hy'⟩ := hW.exists_tangentFrame (hKs hw')
        have hyD : y.1.1.2 ∈ overStratum P j := hy.symm ▸ hKD w' hw'
        have hyT : ∀ v ∈ (B.unzip j).tangent y.1.1, v ∈ range y.1.2 := fun v hv => hy' v (hy ▸ hv)
        obtain ⟨L, hL, hL'⟩ := y.exists_inverse hyT
        let Y : B.FramedPoint := ⟨⟨d, j, y, hyD⟩, hyT⟩
        let Z := {z : (B.unzip j).TangentFrame m // z = x.1 ∨ z ∈ N ∧ z.1.1 ∈ K s}
        have himage (z : Z × ℝ≥0) : ∃ y, B.IsImage (H z) y := by
          obtain ⟨t₀, ht₀⟩ := (hp z.1).1
          rcases le_or_gt z.2 t₀ with h | h
          · exact ⟨y₀.1.2, ((ht₀ z.2).1 h).symm ▸ hu⟩
          · exact exists_isImage_of_mem_overStratum _ (hKD _ ((ht₀ z.2).2 h))
        let G (z : Z × ℝ≥0) : B.TangentFrame y₀.1.1 := image ⟨j, H z, himage z⟩
        have hG : Continuous G :=
          isQuotientMap_image.continuous.comp (continuous_sigmaMk.comp (hH.subtype_mk _))
        have hG0 {z : Z × ℝ≥0} (hz : H z = u) : G z = y₀.1.2 :=
          (isImage_image (B := B) ⟨j, H z, himage z⟩).unique (hz.symm ▸ hu)
        have hG1 {z : Z × ℝ≥0} (hz : (H z).1.1 ∈ K s) : G z = ⟨j, H z, hKD _ hz⟩ :=
          (isImage_image (B := B) ⟨j, H z, himage z⟩).unique
            (isImage_self (B := B) ⟨j, H z, hKD _ hz⟩)
        have h2 (z : Z) (v : EuclideanSpace ℝ (Fin y₀.1.1)) :
            (H (z, 2)).1.2 v ∈ (B.unzip j).tangent y.1.1 := by
          rw [hy, ← (hp z).2.2.1]
          exact (H (z, 2)).2.2.2 v
        let f (z : Z) : Inj y₀.1.1 d := ⟨L.comp (H (z, 2)).1.2, fun v v' e => (H (z, 2)).2.2.1 <| by
          rw [← hL' _ (h2 z v), ← hL' _ (h2 z v')]
          exact congrArg y.1.2 e⟩
        have hf : Continuous f := (continuous_const.clm_comp (continuous_snd.comp
          (continuous_subtype_val.comp (hH.comp (Continuous.prodMk_left 2))))).subtype_mk _
        have h₁ (z : Z) (t : ℝ≥0) (ht : 2 ≤ t) : G (z, t) = B.frames.restrict (f z) Y.1.2 := by
          have h3 : (H (z, t)).1.1 = w' := by rw [(hp z).2.1 t ht, (hp z).2.2.1]
          refine (hG1 (h3 ▸ hw')).trans (TangentFrame.ext rfl (heq_of_eq (Subtype.ext ?_)))
          refine Prod.ext (h3.trans hy.symm) (ContinuousLinearMap.ext fun v => ?_)
          change (H (z, t)).1.2 v = y.1.2 (L ((H (z, 2)).1.2 v))
          rw [hL' _ (h2 z v), (hp z).2.1 t ht]
        have hKw' {w} (hw : w ∈ K s) (h : w ∈ (B.unzip j).wall) : K s ⊆ (B.unzip j).wall :=
          hKw.elim id fun h' => absurd h (h' hw).2
        have hmono (z : Z) : Monotone fun t => B.frames.stratum (G (z, t)) := by
          intro a b hab
          obtain ⟨t₀, ht₀⟩ := (hp z).1
          dsimp only
          rcases le_or_gt b t₀ with hb | hb
          · rw [hG0 ((ht₀ a).1 (hab.trans hb)), hG0 ((ht₀ b).1 hb)]
          · have hb' := (ht₀ b).2 hb
            rw [hG1 hb']
            rcases le_or_gt a t₀ with ha | ha
            · rw [hG0 ((ht₀ a).1 ha)]
              obtain ⟨h3, h4, h5, -⟩ := hu
              refine ⟨h3, fun h6 h7 => h6 ?_⟩
              rw [h5]
              exact (B.isLinkMap _ _ h3).mapsTo_wall _ (hwall (hKw' hb' h7)) h4
            · have ha' := (ht₀ a).2 ha
              rw [hG1 ha']
              exact ⟨le_rfl, fun h6 h7 => h6 (hKw' hb' h7 ha')⟩
        have hcont := Path.continuous_of_family (h y₀ Y) hG hf
          (fun z => hG0 (((hp z).1.choose_spec 0).1 zero_le)) h₁ hmono 1
        have him (z : Z) (hz : ∃ y, B.IsImage z.1 y) :
            φ m (image ⟨j, z.1, hz⟩) = (euclidean k).restrict g (φ _ (G (z, 1))) := by
          refine (congrArg (φ m) ((congrArg image ?_).trans
            (image_restrict g ⟨j, H (z, 1), himage _⟩))).trans (hφ g _)
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext (hp z).2.2.2)))
        let T : Set {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y} :=
          {x' | x'.1 = x.1 ∨ x'.1 ∈ N ∧ x'.1.1.1 ∈ K s}
        have hT : ContinuousOn (fun x' => φ m (image ⟨j, x'⟩)) T := by
          refine continuousOn_iff_continuous_domRestrict.2 ?_
          refine ((((euclidean k).restrictMap g).continuous.comp hcont).comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x' => x'.2)).congr
              fun x' => (him ⟨x'.1.1, x'.2⟩ x'.1.2).symm
        filter_upwards [eventually_nhdsWithin_iff.1 ((hT x (.inl rfl)).eventually hV),
          continuous_subtype_val.continuousAt.eventually hN] with x' h3 h4 h5
        exact h3 (.inr ⟨h4, h5⟩)
      · rw [← hxu] at h0
        exact (hc.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds h0)).mono
          fun x' h h' => absurd (subset_closure h') h
    have hcov' : ∀ᶠ x' in 𝓝 x, x'.1.1.1.2 ∈ overStratum P j → ∃ s, x'.1.1.1 ∈ K s := by
      rw [← hxu] at hcov
      exact (tendsto_nhdsWithin_iff.2
        ⟨hc.continuousAt, .of_forall fun x => x.1.2.1⟩).eventually hcov
    filter_upwards [hcov', eventually_all.2 hs] with x' h1 h2 h3
    obtain ⟨s, h4⟩ := h1 h3
    exact h2 s h4
  have : T3Space ((euclidean k).Frame m) := inferInstanceAs (T3Space (Inj m k))
  refine (continuous_extendFrom dense_overStratum fun x => ⟨_, key x⟩).congr fun x => ?_
  exact extendFrom_eq (dense_overStratum x) (key x)

variable (B) in
/-- **The framings of a constructible bundle by `ℝᵏ` are the strict lifts** of its tangent functor
to the vector spaces with an injection to `ℝᵏ`. -/
theorem bijective_framing_functor (k : ℕ) : Function.Bijective fun φ : B.frames.Framing k =>
    (⟨φ.functor _, φ.isLift_functor _⟩ : {F : VectInj.FrameSpace.FunctorToOver k
      (X := B.FramedPoint) Subtype.val // VectInj.FrameSpace.IsLift F}) := by
  refine (Function.bijective_iff_existsUnique _).2 fun F => ?_
  refine (existsUnique_congr fun φ => Subtype.ext_iff).2 ?_
  exact F.2.existsUnique_framing B.exists_framedPoint (fun x _ z h => x.2.existsUnique_restrict h)
    continuous_of_exitPaths

end HigherFusion.WalledBundle
