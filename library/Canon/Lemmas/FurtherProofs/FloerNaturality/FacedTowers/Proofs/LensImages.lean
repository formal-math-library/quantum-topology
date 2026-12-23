/-
The same lens over surfaces in two manifolds.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.LensFaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensDoubles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensFoldings

/-!
# Images of a lens

A diffeomorphism from the boundary of a side of one manifold to that of a side of another one
carries a lens to a lens with the same heights. The complements of both have the same boundary in
the coordinates of the collars. So the faces of the first lens are those of the second one.

## Main definitions

* `FurtherProofs.FloerNaturality.SideReading.Lens.IsImage`: a lens and its image.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_isImage`: images exist;
* `FurtherProofs.FloerNaturality.SideReading.Lens.IsFaced.image`: the faces of an image.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis FurtherTheory.FloerNaturality FundamentalGroup
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X X₁ : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {S₁ : SideFunctor X₁ C} {V : BasedSide X} {V₁ : BasedSide X₁}

section Image

variable {T : BendTheory C} {R : SideReading S T} {R₁ : SideReading S₁ T}

namespace SideReading.Lens

variable {L : R.Lens V} {L₁ : R₁.Lens V₁} {η : Diffeo (R.surface V) (R₁.surface V₁)}
  {Ξ : Diffeo (R.surface L.side) (R₁.surface L₁.side)}

variable (L L₁ η Ξ) in
/-- The lens `L₁` and its double are the images of the lens `L` and its double in the coordinates of
the collars. -/
structure IsImage : Prop where
  /-- The heights. -/
  height_eq : ∀ x, L₁.height (η x) = L.height x
  /-- The centres of the heights. -/
  centre_eq : L₁.centre = η L.centre
  /-- The folds. -/
  fold_eq : L₁.fold = L.fold
  /-- The boundaries of the complements, in the coordinates of the collars. -/
  incl_eq_iff : ∀ y x t, R₁.incl L₁.side (Ξ y) = L₁.flow t (R₁.incl V₁ (η x)) ↔
    R.incl L.side y = L.flow t (R.incl V x)

/-- **The same lens over another side** with the same boundary. -/
theorem exists_isImage (L : R.Lens V) (η : Diffeo (R.surface V) (R₁.surface V₁)) :
    ∃ (L₁ : R₁.Lens V₁) (Ξ : Diffeo (R.surface L.side) (R₁.surface L₁.side)),
      L.IsImage L₁ η Ξ := by
  obtain ⟨f, Z, Φ, hf, hfV⟩ := exists_isCollared V₁
  obtain ⟨L₁, -, -, -, ha, he, hc⟩ := R₁.exists_lens hf hfV L.isFold
    (L.isLensHeight.comp η.symm.toDiffeomorph η.symm.map_point)
  have he' : ∀ x, L₁.height (η x) = L.height x := fun x => by
    rw [he]
    exact congrArg L.height (η.toDiffeomorph.symm_apply_apply x)
  obtain ⟨Ξ, hΞ⟩ := L.exists_diffeo L₁ ha he' (fun g hg => L.preservesOrientationAt hg)
    fun g hg => L₁.preservesOrientationAt hg
  refine ⟨L₁, Ξ, he', hc, ha, fun y x t => ?_⟩
  obtain ⟨x', t', ht', -, hy⟩ := L.range_incl_side.le (mem_range_self y)
  rw [hΞ y x' t' ht' hy.symm, ← hy]
  constructor <;> intro h
  · obtain ⟨rfl, h'⟩ := L₁.eq_of_flow_eq h
    rw [η.toDiffeomorph.injective h']
  · obtain ⟨rfl, rfl⟩ := L.eq_of_flow_eq h
    rfl

namespace IsImage

variable (h : L.IsImage L₁ η Ξ)
include h

/-- The points of the double, in coordinates. -/
theorem incl_eq (y : R₁.surface L₁.side) (x : R₁.surface V₁) (t : ℝ) :
    R₁.incl L₁.side y = L₁.flow t (R₁.incl V₁ x) ↔
      R.incl L.side (Ξ.symm y) = L.flow t (R.incl V (η.symm x)) := by
  rw [← h.incl_eq_iff, show Ξ (Ξ.symm y) = y from Ξ.toDiffeomorph.apply_symm_apply y,
    show η (η.symm x) = x from η.toDiffeomorph.apply_symm_apply x]

/-- Heights of the other surface. -/
theorem height_symm (x : R₁.surface V₁) : L.height (η.symm x) = L₁.height x := by
  rw [← h.height_eq, show η (η.symm x) = x from η.toDiffeomorph.apply_symm_apply x]

/-- The maps of the double for the side. -/
theorem isCollapse {p q : C(R.surface L.side, R.surface V)} (hp : L.IsCollapse p q) :
    L₁.IsCollapse
      ((⟨η, η.toDiffeomorph.continuous⟩ : C(_, _)).comp
        (p.comp ⟨Ξ.symm, Ξ.symm.toDiffeomorph.continuous⟩))
      ((⟨η, η.toDiffeomorph.continuous⟩ : C(_, _)).comp
        (q.comp ⟨Ξ.symm, Ξ.symm.toDiffeomorph.continuous⟩)) := by
  have h0 : ∀ y x, R₁.incl L₁.side y = R₁.incl V₁ (η x) ↔
      R.incl L.side (Ξ.symm y) = R.incl V x := fun y x => by
    have h1 := h.incl_eq_iff (Ξ.symm y) x 0
    rwa [L₁.isCollared.isFlowOf.map_zero, L.isCollared.isFlowOf.map_zero,
      show Ξ (Ξ.symm y) = y from Ξ.toDiffeomorph.apply_symm_apply y] at h1
  refine ⟨fun y => ?_, fun y hy hy' => ?_, fun y hy hy' => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht, h1⟩ := hp.exists_flow_eq (Ξ.symm y)
    refine ⟨t, ht, (h.incl_eq _ _ _).2 (h1.trans (congrArg (fun x => L.flow t (R.incl V x)) ?_))⟩
    exact (η.toDiffeomorph.symm_apply_apply _).symm
  · exact congrArg η (hp.lower _ ((h.height_eq _).symm ▸ hy) ((h0 _ _).1 hy'))
  · exact (congrArg η (hp.upper _ ((h.height_eq _).symm ▸ hy) fun h1 => hy' ((h0 _ _).2 h1))).trans
      h.centre_eq.symm
  · have h1 := hp.hole (Ξ.symm y) ((h.height_eq _).symm.trans_le hy)
    exact (h.height_eq _).trans_le h1

/-- The maps of the double for the other side. -/
theorem isUpperCollapse {c : ℝ} {σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V}
    {p q : C(R.surface L.side, R.surface (otherSide V))} (hp : L.IsUpperCollapse c σ p q)
    (η' : Diffeo (R.surface (otherSide V)) (R₁.surface (otherSide V₁))) :
    L₁.IsUpperCollapse c ((η'.symm.toDiffeomorph.trans σ).trans η.toDiffeomorph)
      ((⟨η', η'.toDiffeomorph.continuous⟩ : C(_, _)).comp
        (p.comp ⟨Ξ.symm, Ξ.symm.toDiffeomorph.continuous⟩))
      ((⟨η', η'.toDiffeomorph.continuous⟩ : C(_, _)).comp
        (q.comp ⟨Ξ.symm, Ξ.symm.toDiffeomorph.continuous⟩)) := by
  have hσ : ∀ y, ((η'.symm.toDiffeomorph.trans σ).trans η.toDiffeomorph) (η' y) = η (σ y) :=
    fun y => congrArg (fun y => η (σ y)) (η'.toDiffeomorph.symm_apply_apply y)
  have hη : ∀ x, η (η.symm x) = x := η.toDiffeomorph.apply_symm_apply
  have hh := h.height_symm
  refine ⟨⟨?_, ?_⟩, fun y x t hx hy => ?_, fun y x hx hy => ?_, fun y x hx hy => ?_,
    fun y x t hx hy => ⟨?_, ?_⟩⟩
  · exact (congrArg (fun y => η' (p y)) Ξ.symm.map_point).trans
      ((congrArg η' hp.map_point.1).trans η'.map_point)
  · exact (congrArg (fun y => η' (q y)) Ξ.symm.map_point).trans
      ((congrArg η' hp.map_point.2).trans η'.map_point)
  · exact (hσ _).trans ((congrArg η (hp.apply_eq _ _ t (hh x ▸ hx) ((h.incl_eq _ _ _).1 hy))).trans
      (hη x))
  · refine (hσ _).trans ((congrArg η (hp.upper _ _ (hh x ▸ hx) ?_)).trans (hη x))
    rw [hh]
    exact (h.incl_eq _ _ _).1 hy
  · refine (hσ _).trans ((congrArg η (hp.lower _ (η.symm x) (hh x ▸ hx) ?_)).trans h.centre_eq.symm)
    rw [← L.isCollared.isFlowOf.map_zero (R.incl V _)]
    refine (h.incl_eq _ _ _).1 ?_
    rwa [L₁.isCollared.isFlowOf.map_zero]
  · refine (congrArg L₁.height (hσ _)).trans_le ((h.height_eq _).trans_le
      (hp.le _ _ t (hh x ▸ hx) ((h.incl_eq _ _ _).1 hy)).1)
  · refine (congrArg L₁.height (hσ _)).trans_le ((h.height_eq _).trans_le
      (hp.le _ _ t (hh x ▸ hx) ((h.incl_eq _ _ _).1 hy)).2)

/-- The loops that die in the lens. -/
theorem upper_le : T.upper (R.pair L.side) ≤ (T.upper (R₁.pair L₁.side)).comap Ξ.loops := by
  have hI : Icc (-4 : ℝ) 4 ⊆ Icc (-16) 16 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hA : ∀ x, R.incl L.side x ∈ L.side.carrierᶜ := fun x => by
    obtain ⟨x', t, ht, h0, hx⟩ := L.range_incl_side.le (mem_range_self x)
    exact L.compl_side.ge ⟨x', t, ht, h0.ge, hx⟩
  have hB : ∀ x, R₁.incl L₁.side x ∈ L₁.side.carrierᶜ := fun x => by
    obtain ⟨x', t, ht, h0, hx⟩ := L₁.range_incl_side.le (mem_range_self x)
    exact L₁.compl_side.ge ⟨x', t, ht, h0.ge, hx⟩
  rw [R.upper_pair L.side hA, R₁.upper_pair L₁.side hB]
  have hm : ∀ y ∈ L.side.carrierᶜ, L.time y ∈ Icc (-16 : ℝ) 16 := fun y hy => by
    obtain ⟨x, t, ht, -, rfl⟩ := L.compl_side.le hy
    rw [L.time_flow (hI ht)]
    exact hI ht
  refine dyingLoops_le_comap hA hB
    (P := fun y => L₁.flow (L.time y) (R₁.incl V₁ (η (L.foot y)))) ?_ (fun y hy => ?_) fun y => ?_
  · exact L₁.isCollared.isFlowOf.continuous.comp_continuousOn
      (L.contMDiff_time.continuous.continuousOn.prodMk
        ((R₁.incl V₁).continuous.comp_continuousOn (η.toDiffeomorph.continuous.comp_continuousOn
          (L.continuousOn_foot.mono hm))))
  · obtain ⟨x, t, ht, h0, rfl⟩ := L.compl_side.le hy
    refine L₁.compl_side.ge ⟨η x, t, ht, ?_, ?_⟩
    · rwa [h.fold_eq, h.height_eq]
    · simp only [L.time_flow (hI ht), L.foot_flow (hI ht)]
  · obtain ⟨x, t, ht, -, hx⟩ := L.range_incl_side.le (mem_range_self y)
    simp only [← hx, L.time_flow (hI ht), L.foot_flow (hI ht)]
    exact ((h.incl_eq_iff y x t).2 hx.symm).symm

end IsImage

end SideReading.Lens

end Image

/-- Maps of the double on loops, in other coordinates. -/
theorem mapOfEq_comp_loops {F F₁ F₂ D D₁ D₂ : BasedSurface} {θ : Diffeo F F₁} {η : Diffeo F₁ F₂}
    {Θ : Diffeo D D₁} {Ξ : Diffeo D₁ D₂} {f : C(D₁, F₁)} (hf : f D₁.point = F₁.point)
    {p : FundamentalGroup D D.point →* FundamentalGroup F F.point}
    (h : (mapOfEq f hf).comp Θ.loops = θ.loops.comp p)
    (h' : ((⟨η, η.toDiffeomorph.continuous⟩ : C(_, _)).comp
      (f.comp ⟨Ξ.symm, Ξ.symm.toDiffeomorph.continuous⟩)) D₂.point = F₂.point) :
    (mapOfEq _ h').comp (Θ.trans Ξ).loops = (θ.trans η).loops.comp p := by
  have h1 : f (Ξ.symm D₂.point) = F₁.point := (congrArg f Ξ.symm.map_point).trans hf
  have h2 := mapOfEq_comp (f.comp ⟨Ξ.symm, Ξ.symm.toDiffeomorph.continuous⟩)
    (⟨η, η.toDiffeomorph.continuous⟩ : C(_, _)) h1 η.map_point h'
  have h3 := mapOfEq_comp (⟨Ξ.symm, Ξ.symm.toDiffeomorph.continuous⟩ : C(_, _)) f Ξ.symm.map_point
    hf h1
  rw [← h2, ← h3, Diffeo.loops_trans, Diffeo.loops_trans]
  show (η.loops.comp ((mapOfEq f hf).comp Ξ.symm.loops)).comp (Ξ.loops.comp Θ.loops) = _
  rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, ← MonoidHom.comp_assoc Θ.loops,
    Ξ.loops_symm_comp, MonoidHom.id_comp, h, MonoidHom.comp_assoc]

variable {M : ModelTheory bodyPairs C} {R : SideReading S M.toBendTheory}
  {R₁ : SideReading S₁ M.toBendTheory} {L : R.Lens V} {L₁ : R₁.Lens V₁}
  {F F' D : BasedSurface} {σ : F' → F} {O : Set F} {u : F → D} {v : F' → D}
  {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point}
  {p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point} {U : Body D}
  {c : ℝ} {θ : Diffeo F (R.surface V)} {θ' : Diffeo F' (R.surface (otherSide V))}
  {Θ : Diffeo D (R.surface L.side)}

/-- **The faces of a lens are those of every image of the lens.** -/
theorem SideReading.Lens.IsFaced.image (hL : L.IsFaced c σ O u v p q p' q' U θ θ' Θ)
    {η : Diffeo (R.surface V) (R₁.surface V₁)}
    {η' : Diffeo (R.surface (otherSide V)) (R₁.surface (otherSide V₁))}
    {Ξ : Diffeo (R.surface L.side) (R₁.surface L₁.side)} (h : L.IsImage L₁ η Ξ)
    (hη : ∀ y x, R.incl V x = R.incl (otherSide V) y →
      R₁.incl V₁ (η x) = R₁.incl (otherSide V₁) (η' y)) :
    L₁.IsFaced c σ O u v p q p' q' U (θ.trans η) (θ'.trans η') (Θ.trans Ξ) where
  pos := hL.pos
  exists_disc := by
    obtain ⟨d, hd, hdL⟩ := hL.exists_disc
    refine ⟨η ∘ d, η.toDiffeomorph.toHomeomorph.isOpenEmbedding.comp hd, fun x hx => ?_⟩
    obtain ⟨z, hz⟩ := hdL (η.symm x) ((h.height_symm x).trans_le hx)
    exact ⟨z, (congrArg η hz).trans (η.toDiffeomorph.apply_symm_apply x)⟩
  mem_iff x := (hL.mem_iff x).trans (by
    rw [← h.height_eq]
    rfl)
  upper x hx := (h.incl_eq_iff _ _ _).2 (by
    rw [show L₁.height ((θ.trans η) x) = L.height (θ x) from h.height_eq _]
    exact hL.upper x hx)
  lower y hy := by
    have h1 := (h.incl_eq_iff (Θ (v y)) (θ (σ y)) 0).2 (by
      rw [L.isCollared.isFlowOf.map_zero]
      exact hL.lower y hy)
    rwa [L₁.isCollared.isFlowOf.map_zero] at h1
  exists_collapse := by
    obtain ⟨p₁, q₁, hp₁, h₁, h₂⟩ := hL.exists_collapse
    exact ⟨_, _, h.isCollapse hp₁, mapOfEq_comp_loops _ h₁ _, mapOfEq_comp_loops _ h₂ _⟩
  exists_upperCollapse := by
    obtain ⟨σ₁, p₁, q₁, hp₁, hσ, hθ, h₁, h₂⟩ := hL.exists_upperCollapse
    refine ⟨_, _, _, h.isUpperCollapse hp₁ η', fun y => ?_, fun y => ?_,
      mapOfEq_comp_loops _ h₁ _, mapOfEq_comp_loops _ h₂ _⟩
    · refine (hη _ _ (hσ (η'.symm y))).trans ?_
      exact congrArg (R₁.incl _) (η'.toDiffeomorph.apply_symm_apply y)
    · exact congrArg η ((congrArg σ₁ (η'.toDiffeomorph.symm_apply_apply _)).trans (hθ y))
  map_body := by
    rw [Diffeo.loops_trans, ← Subgroup.map_map, ← hL.map_body]
    refine (Body.eq_of_le (BodyPair.exists_upper (BodyPair.move Ξ (R.pair L.side)))
      (BodyPair.exists_upper (R₁.pair L₁.side)) ?_).symm
    exact Subgroup.map_le_iff_le_comap.2 h.upper_le

end FurtherProofs.FloerNaturality

end
