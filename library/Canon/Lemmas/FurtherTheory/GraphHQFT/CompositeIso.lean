/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedPlace
import Canon.Lemmas.FurtherTheory.GraphHQFT.PartIso

/-!
# Composites of isomorphic coloured cobordisms

If a coloured `G`-cobordism is composed of two, then isomorphic ones are in the same relation, if
their boxes match.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.congr`: composites of isomorphic coloured
  cobordisms.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P Q : ColouredXGraph S φ} {o o' : Bool} (r : M.EndIso P o)
  (s : M.EndIso Q o')

/-- Ends that are identified with the same surface are diffeomorphic. -/
theorem isPreserving_between :
    (endSurface P.space o).orientation.IsPreserving (endSurface Q.space o').orientation
      (r.toDiffeomorph.symm.trans s.toDiffeomorph) :=
  s.isPreserving.comp (r.isPreserving.symm (by simp) r.toDiffeomorph)
    (s.toDiffeomorph.mdifferentiable (by simp))
    (r.toDiffeomorph.symm.mdifferentiable (by simp))

theorem image_basepoints_between : r.toDiffeomorph.symm.trans s.toDiffeomorph ''
    (endSurface P.space o).basepoints = (endSurface Q.space o').basepoints := by
  refine (image_comp s.toDiffeomorph r.toDiffeomorph.symm _).trans
    ((congrArg (s.toDiffeomorph '' ·) ?_).trans s.image_basepoints)
  refine (congrArg (r.toDiffeomorph.symm '' ·) r.image_basepoints.symm).trans ?_
  simp [image_image]

/-- The identifications of the ends of parts of isomorphic graphs. -/
theorem carries_of_matches {P₁ Q₁ : ColouredXGraph S φ} {r : M.EndIso P o} {s : M.EndIso Q o}
    {r₁ : M.EndIso P₁ o} {s₁ : M.EndIso Q₁ o} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
    {F : P.Part Q h j} {f : P.Iso P₁} {g : Q.Iso Q₁} {j₁ : P₁.space.W → Q₁.space.W}
    (H : F.Matches f g j₁) (hj : r.Carries s (.refl M rfl) j F.Keeps)
    (hf : r.Carries r₁ (.refl M rfl) f.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h)
    (hg : s.Carries s₁ (.refl M rfl) g.toDiffeomorph
      fun _ _ _ _ τ τ' f => ∃ hr h, f = g.colourIso hr τ τ' h) :
    r₁.Carries s₁ (.refl M rfl) j₁ H.congr.Keeps := by
  refine carries_refl_iff.2 ⟨fun m => ?_, fun {p a} γ i hi => ?_⟩
  · refine (hg.1 m).trans ((congrArg g.toDiffeomorph (hj.1 m)).trans ?_)
    exact (H.apply_eq _).symm.trans (congrArg j₁ (hf.1 m).symm)
  · have hγ := r.mapsTrack_track r₁ f.toGraphIso hf.1 γ
    have hγ' := s.mapsTrack_track s₁ g.toGraphIso hg.1 γ
    obtain ⟨i₀, h₀, h₁⟩ := ColouredXGraph.Part.Matches.exists_keeps H hi (tip_fst_eq g hg.1 a)
      (tip_fst_eq f hf.1 a) hγ' hγ
    rw [(carries_iff.1 hg).2 γ (tip_fst_eq g hg.1 a) hγ', (carries_refl_iff.1 hj).2 γ i₀ h₀,
      (carries_iff.1 hf).2 γ (tip_fst_eq f hf.1 a) hγ, Iso.trans_assoc, Iso.trans_assoc, h₁]

end ColouredSurface.EndIso

namespace ColouredCobordism.Composite

variable {L M N : ColouredSurface S φ} {P P₁ : ColouredCobordism L M} {R R₁ : ColouredCobordism M N}
  {Q Q₁ : ColouredCobordism L N} (D : P.Composite R Q)

/-- The two ends between the parts are identified. -/
theorem glue_apply (m : M.M) : D.j₀ (P.target.toFun m) = D.j₁ (R.source.toFun m) := by
  refine (D.glue (P.target.toDiffeomorph m)).trans (congrArg (fun m => D.j₁ (R.space.incl₀ m)) ?_)
  exact congrArg R.source.toDiffeomorph (P.target.toDiffeomorph.symm_apply_apply m)

variable {f : P.toColouredXGraph.Iso P₁.toColouredXGraph}
  {r : R.toColouredXGraph.Iso R₁.toColouredXGraph} {g : Q.toColouredXGraph.Iso Q₁.toColouredXGraph}
  (hf : P.CarriesEnds P₁ f.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h)
  (hr : R.CarriesEnds R₁ r.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = r.colourIso hr τ τ' h)
  (hg : Q.CarriesEnds Q₁ g.toDiffeomorph fun _ _ _ _ τ τ' f => ∃ hr h, f = g.colourIso hr τ τ' h)
  {j₀ : P₁.space.W → Q₁.space.W} {j₁ : R₁.space.W → Q₁.space.W}
  (H₀ : D.part₀.Matches f g j₀) (H₁ : D.part₁.Matches r g j₁)

include D hf hr H₀ H₁ in
theorem glue_apply_of_matches (m : M.M) : j₀ (P₁.target.toFun m) = j₁ (R₁.source.toFun m) := by
  rw [show P₁.target.toFun m = f.toDiffeomorph (P.target.toFun m) from hf.2.1 m, H₀.apply_eq,
    D.glue_apply, show R₁.source.toFun m = r.toDiffeomorph (R.source.toFun m) from hr.1.1 m,
    H₁.apply_eq]

/-- The gluing of the isomorphic manifolds. -/
def gluing : XCobordism.Gluing P₁.bare R₁.bare Q₁.bare
    ⟨P₁.target.toDiffeomorph.symm.trans R₁.source.toDiffeomorph, isPreserving_seam P₁ R₁,
      image_basepoints_seam P₁ R₁, fun _ => rfl⟩ where
  j₀ := j₀
  j₁ := j₁
  isClosedEmbedding₀ := H₀.isClosedEmbedding
  isClosedEmbedding₁ := H₁.isClosedEmbedding
  contMDiff₀ := H₀.contMDiff
  contMDiff₁ := H₁.contMDiff
  isPreserving₀ := H₀.isPreserving
  isPreserving₁ := H₁.isPreserving
  glue m := by
    obtain ⟨m, rfl⟩ := P₁.target.toDiffeomorph.surjective m
    refine (glue_apply_of_matches D hf hr H₀ H₁ m).trans
      (congrArg (fun m => j₁ (R₁.space.incl₀ m)) ?_)
    exact (congrArg R₁.source.toDiffeomorph (P₁.target.toDiffeomorph.symm_apply_apply m)).symm
  range_inter := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, rfl⟩, q, hq⟩
      obtain ⟨p, rfl⟩ := f.toDiffeomorph.surjective p
      obtain ⟨q, rfl⟩ := r.toDiffeomorph.surjective q
      have hq := (H₁.apply_eq q).symm.trans (hq.trans (H₀.apply_eq p))
      obtain ⟨m, hm⟩ := D.range_inter.subset ⟨⟨p, rfl⟩, q, g.toDiffeomorph.injective hq⟩
      obtain rfl : P.space.incl₁ m = p := D.isClosedEmbedding₀.injective hm
      obtain ⟨m, rfl⟩ := P.target.toDiffeomorph.surjective m
      exact ⟨P₁.target.toDiffeomorph m, congrArg j₀ (hf.2.1 m)⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨m, rfl⟩ := P₁.target.toDiffeomorph.surjective m
      exact ⟨⟨_, rfl⟩, _, (glue_apply_of_matches D hf hr H₀ H₁ m).symm⟩
  range_union := by
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨w, rfl⟩ := g.toDiffeomorph.surjective w
    exact (D.range_union.superset (mem_univ w)).imp
      (by rintro ⟨p, rfl⟩; exact ⟨_, H₀.apply_eq p⟩) (by rintro ⟨p, rfl⟩; exact ⟨_, H₁.apply_eq p⟩)
  base₀ := ⟨P₁.source.toDiffeomorph.symm.trans Q₁.source.toDiffeomorph,
    P₁.source.isPreserving_between Q₁.source, P₁.source.image_basepoints_between Q₁.source,
    fun _ => rfl⟩
  base₁ := ⟨R₁.target.toDiffeomorph.symm.trans Q₁.target.toDiffeomorph,
    R₁.target.isPreserving_between Q₁.target, R₁.target.image_basepoints_between Q₁.target,
    fun _ => rfl⟩
  incl₀_comp m := by
    obtain ⟨m, rfl⟩ := P₁.source.toDiffeomorph.surjective m
    refine ((congrArg j₀ (hf.1.1 m)).trans ((H₀.apply_eq _).trans
      ((congrArg g.toDiffeomorph (D.source_eq.1 m).symm).trans (hg.1.1 m).symm))).trans
        (congrArg Q₁.space.incl₀ ?_)
    exact (congrArg Q₁.source.toDiffeomorph (P₁.source.toDiffeomorph.symm_apply_apply m)).symm
  incl₁_comp m := by
    obtain ⟨m, rfl⟩ := R₁.target.toDiffeomorph.surjective m
    refine ((congrArg j₁ (hr.2.1 m)).trans ((H₁.apply_eq _).trans
      ((congrArg g.toDiffeomorph (D.target_eq.1 m).symm).trans (hg.2.1 m).symm))).trans
        (congrArg Q₁.space.incl₁ ?_)
    exact (congrArg Q₁.target.toDiffeomorph (R₁.target.toDiffeomorph.symm_apply_apply m)).symm
  charMap₀ _ := rfl
  charMap₁ _ := rfl

omit [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
theorem trans_mapIso_eq {T : C ⥤ C} {A A' B B' U U' V V' : C} {g₀ : A' ≅ A} {i₀ : A ≅ T.obj U}
    {i₀' : A' ≅ T.obj U'} {f : U ≅ U'} (h₀ : i₀' ≪≫ T.mapIso f.symm = g₀ ≪≫ i₀) {g₁ : B' ≅ B}
    {i₁ : B ≅ T.obj V} {i₁' : B' ≅ T.obj V'} {r : V ≅ V'}
    (h₁ : i₁' ≪≫ T.mapIso r.symm = g₁ ≪≫ i₁) {Φ : U ≅ V} {Φ' : U' ≅ V'}
    (h : f ≪≫ Φ' = Φ ≪≫ r) :
    g₀ ≪≫ i₀ ≪≫ T.mapIso Φ ≪≫ i₁.symm = (i₀' ≪≫ T.mapIso Φ' ≪≫ i₁'.symm) ≪≫ g₁ := by
  have e₀ := congrArg Iso.hom h₀
  have e₁ := congrArg Iso.hom h₁
  have e := congrArg (fun i => f.inv ≫ i.hom ≫ r.inv) h
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Category.comp_id] at e₀ e₁ e
  have e₂ : i₁'.inv ≫ g₁.hom = T.map r.inv ≫ i₁.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, e₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [e₂, ← reassoc_of% e₀, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, e]

include D hf in
theorem legs_bottom_of_matches (a : M.marks) :
    Q₁.graph.legs (g.coupon (D.junction a).coupon) false =
      [(H₀.congr.arc (P₁.target.tip a).1, (P₁.target.tip a).2)] := by
  rw [g.legs_eq, (D.junction a).legs_bottom, P.target.tip_eq_map P₁.target f.toGraphIso hf.2.1 a]
  simp [ColouredXGraph.Part.Matches.congr]

/-- The image of the coupon that is inserted at a marked point. -/
def junctionOf (a : M.marks)
    (hbot : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ∈ Icc (0 : ℝ) 1,
      let c := Q₁.graph.rise (.inr (g.coupon (D.junction a).coupon)) (1 / 2, t)
      let d z := j₀ (P₁.graph.rise (.inl (f.arc (P.target.tip a).1)) (1 / 2, t') z)
      c 0 = d 0 ∧ SameRay ℝ (velocity c) (velocity d))
    (htop : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      let c := Q₁.graph.rise (.inr (g.coupon (D.junction a).coupon)) (1 / 2, t)
      let d z := j₁ (R₁.graph.rise (.inl (r.arc (R.source.tip a).1)) (1 / 2, t') z)
      c 0 = d 0 ∧ SameRay ℝ (velocity c) (velocity d)) :
    P₁.Junction R₁ (gluing D hf hr hg H₀ H₁) H₀.congr H₁.congr a where
  coupon := g.coupon (D.junction a).coupon
  coupon_mid := by
    have ⟨_, _, h, _⟩ := htop (1 / 2) (by norm_num)
    refine coupon_mid_of_gluing (gluing D hf hr hg H₀ H₁) H₀.congr ?_ (fun t ht => ?_) ⟨_, h.symm⟩
    · exact legs_bottom_of_matches D hf H₀ a
    · rw [ColouredSurface.EndIso.tip_fst_eq f hf.2.1 a]
      have ⟨t', ht', h, _⟩ := hbot t ht
      exact ⟨t', ht', h⟩
  legs_bottom := legs_bottom_of_matches D hf H₀ a
  legs_top := by
    rw [g.legs_eq, (D.junction a).legs_top, R.source.tip_eq_map R₁.source r.toGraphIso hr.1.1 a]
    simp [ColouredXGraph.Part.Matches.congr]
  bottom_eq := by
    rw [ColouredSurface.EndIso.tip_fst_eq f hf.2.1 a]
    exact hbot
  top_eq := by
    rw [ColouredSurface.EndIso.tip_fst_eq r hr.1.1 a]
    exact htop
  hom_eq {m} γ {p} γ₀ h₀ {q} γ₁ h₁ {o} ρ b hb₀ hb₁ := by
    intro Φ E
    obtain rfl := P₁.target.eq_point h₀
    obtain rfl := R₁.source.eq_point h₁
    obtain rfl := P₁.target.mapsTrack_iff.1 h₀
    obtain rfl := R₁.source.mapsTrack_iff.1 h₁
    obtain ⟨q, e | c, ρ₀, he, hρ⟩ := g.exists_track ρ
    · cases he
    obtain rfl : (D.junction a).coupon = c := g.coupon.injective (Sum.inr_injective he)
    have hγ₀ := P.target.mapsTrack_track P₁.target f.toGraphIso hf.2.1 γ
    have hγ₁ := R.source.mapsTrack_track R₁.source r.toGraphIso hr.1.1 γ
    have hl := RibbonGraph.length_of_eq_map (g.legs_eq (D.junction a).coupon false)
    have hl' := RibbonGraph.length_of_eq_map (g.legs_eq (D.junction a).coupon true)
    have h₂ := (D.junction a).hom_eq γ _ (P.target.mapsTrack_iff.2 rfl) _
      (R.source.mapsTrack_iff.2 rfl) ρ₀ b
      (fun l => H₀.differsBy (by simp [(D.junction a).legs_bottom]) hγ₀
        (g.mapsTrack_leg hρ false (l.cast hl.symm)) (hb₀ _))
      (fun l => H₁.differsBy (by simp [(D.junction a).legs_top]) hγ₁
        (g.mapsTrack_leg hρ true (l.cast hl'.symm)) (hb₁ _))
    have h₃ := g.hom_comp ρ₀ ρ hρ fun top i => g.mapsTrack_leg hρ top i
    extract_lets Φ₀ E₀ at h₂
    extract_lets E₁ at h₃
    have e₀ := (ColouredSurface.EndIso.carries_iff.1 hf.2).2 γ
      (ColouredSurface.EndIso.tip_fst_eq f hf.2.1 a) hγ₀
    have e₁ := (ColouredSurface.EndIso.carries_iff.1 hr.1).2 γ
      (ColouredSurface.EndIso.tip_fst_eq r hr.1.1 a) hγ₁
    have key : E₁ false ≪≫ E₀ = E ≪≫ E₁ true := by
      refine (tensorIso_trans (𝟭 C) _ _ _ _).trans (Eq.trans (congrArg (tensorIso _ _)
        (funext fun l => ?_)) (tensorIso_trans (𝟭 C) _ _ _ _).symm)
      refine (signedIso_trans (𝟭 C) _ _ _ _).trans (Eq.trans (congrArg (signedIso _ · _) ?_)
        (signedIso_trans (𝟭 C) _ _ _ _).symm)
      refine trans_mapIso_eq
        (f := f.colourIso (ColouredSurface.EndIso.tip_fst_eq f hf.2.1 a) _ _ hγ₀)
        (r := r.colourIso (ColouredSurface.EndIso.tip_fst_eq r hr.1.1 a) _ _ hγ₁) ?_ ?_ ?_
      · exact H₀.colourIso_comp _ b _ _ _ _ _ _ _
      · exact H₁.colourIso_comp _ b _ _ _ _ _ _ _
      · ext
        simp [Φ, Φ₀, e₀, e₁]
    rw [← cancel_mono (E₁ true).hom, ← h₃, h₂]
    exact congrArg Iso.hom key

/-- **Composites of isomorphic coloured cobordisms.** -/
def congr
    (hbot : ∀ a : M.marks, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ∈ Icc (0 : ℝ) 1,
      let c := Q₁.graph.rise (.inr (g.coupon (D.junction a).coupon)) (1 / 2, t)
      let d z := j₀ (P₁.graph.rise (.inl (f.arc (P.target.tip a).1)) (1 / 2, t') z)
      c 0 = d 0 ∧ SameRay ℝ (velocity c) (velocity d))
    (htop : ∀ a : M.marks, ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      let c := Q₁.graph.rise (.inr (g.coupon (D.junction a).coupon)) (1 / 2, t)
      let d z := j₁ (R₁.graph.rise (.inl (r.arc (R.source.tip a).1)) (1 / 2, t') z)
      c 0 = d 0 ∧ SameRay ℝ (velocity c) (velocity d)) : P₁.Composite R₁ Q₁ where
  toManifoldGluing := gluing D hf hr hg H₀ H₁
  gluedMap := g.carryRep D.gluedMap
  part₀ := H₀.congr
  part₁ := H₁.congr
  map_eq w w' h := by
    obtain ⟨w, rfl⟩ : ∃ v, w = f.mapCompl v := ⟨_, (f.mapCompl_symmCompl w).symm⟩
    obtain ⟨w', rfl⟩ : ∃ v, w' = r.mapCompl v := ⟨_, (r.mapCompl_symmCompl w').symm⟩
    refine (f.carryRep_apply _ w).trans (Eq.trans (D.map_eq w w' ?_) (r.carryRep_apply _ w').symm)
    exact g.toDiffeomorph.injective ((H₀.apply_eq _).symm.trans (h.trans (H₁.apply_eq _)))
  junction a := D.junctionOf hf hr hg H₀ H₁ a (hbot a) (htop a)
  bijective_arc := by
    refine (congrArg Function.Bijective (funext ?_)).mpr (g.arc.bijective.comp
      (D.bijective_arc.comp (Equiv.sumCongr f.arc.symm r.arc.symm).bijective))
    rintro (a | a) <;> rfl
  bijective_coupon := by
    refine (congrArg Function.Bijective (funext ?_)).mpr (g.coupon.bijective.comp
      (D.bijective_coupon.comp (Equiv.sumCongr (.refl _)
        (Equiv.sumCongr f.coupon.symm r.coupon.symm)).bijective))
    rintro (a | a | a) <;> rfl
  points_eq := by
    obtain ⟨p, hp, h⟩ := D.points_eq
    refine ⟨g.toDiffeomorph '' p, ?_, ?_⟩
    · rintro _ ⟨_, hw, rfl⟩
      obtain ⟨m, hm, rfl⟩ := hp hw
      exact ⟨m, hm, (congrArg j₀ (hf.2.1 m)).trans (H₀.apply_eq _)⟩
    · refine g.image_points.symm.trans ((congrArg (g.toDiffeomorph '' ·) h).trans
        ((image_union _ _ _).trans (congrArg (· ∪ _) ((image_union _ _ _).trans
          (congrArg₂ (· ∪ ·) H₀.image_points H₁.image_points)))))
  source_eq := ColouredSurface.EndIso.carries_of_matches H₀ D.source_eq hf.1 hg.1
  target_eq := ColouredSurface.EndIso.carries_of_matches H₁ D.target_eq hr.2 hg.2

end ColouredCobordism.Composite

end FurtherTheory.GraphHQFT

end
