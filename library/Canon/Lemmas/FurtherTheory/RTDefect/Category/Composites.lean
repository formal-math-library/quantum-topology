/-
Composites of defect cobordisms.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.FurtherTheory.RTDefect.Category.Pieces
import Canon.Lemmas.FurtherTheory.RTDefect.Retriangulated
import Canon.Lemmas.FurtherTheory.RTDefect.WeightShift

/-!
# Composites of defect cobordisms exist

Every gluing of the manifolds of two composable defect cobordisms is triangulated by the composite
of their decorated bordisms, in which a cylinder lies between the two.

## Main results

* `FurtherTheory.RTDefect.exists_isRealisation_comp`: the triangulation.
* `FurtherTheory.RTDefect.exists_isGluing`: any two composable defect cobordisms have a composite.
-/

open scoped Manifold ContDiff
open Finset Function
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open FieldTheoryResults.RTDefect (realise)

noncomputable section

universe u

namespace FurtherTheory.RTDefect

section Marked

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u} {C : StratifiedComplex L c'}
  {P R : StratifiedComplex L c} {m f : ℕ → ℕ} {X Y : Type*}

/-- The map `F` on the points of `P` is `ι` on the points of `C`, marked in `P` by `m`. -/
def ExtendsAlong (F : P.Space → Y) (m : ℕ → ℕ) (ι : C.Space → Y) : Prop :=
  ∀ (z : C.Space) (x : P.Space), x.1 = markPoint m C.vertexFinset z.1 → F x = ι z

/-- After a renaming. -/
theorem ExtendsAlong.map {F : P.Space → Y} {F' : (P.map f).Space → Y} {ι : C.Space → Y}
    (h : ExtendsAlong F m ι) (hm : Marks C P m)
    (hF : ∀ x y, y.1 = markPoint f P.vertexFinset x.1 → F' y = F x) :
    ExtendsAlong F' (f ∘ m) ι := fun z y hy => by
  obtain ⟨x, hx⟩ := hm.exists_point z
  rw [hF x y (by rw [hy, hx, markPoint_markPoint (hm.mem_vertexFinset z)]), h z x hx]

/-- In a larger complex. -/
theorem ExtendsAlong.sub {F : P.Space → X} {F' : R.Space → Y} {ι : C.Space → X} {j : X → Y}
    (h : ExtendsAlong F m ι) (hm : Marks C P m) (k : Sub P R)
    (hF : ∀ x, F' (k.point x) = j (F x)) : ExtendsAlong F' m (j ∘ ι) := fun z y hy => by
  obtain ⟨x, hx⟩ := hm.exists_point z
  rw [show y = k.point x from Subtype.ext (hy.trans hx.symm), hF, h z x hx, comp_apply]

end Marked

section Gluing

variable {n : ℕ} {L : Fin (n + 1) → Type u} {C : StratifiedComplex L 1}
  {A B R : StratifiedComplex L 0} {f : ℕ → ℕ} {M N K : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {V : BordismB N K} {X : BordismB M K} {j₁ : W.carrier → X.carrier}
  {j₂ : V.carrier → X.carrier} {S : TriangulationB N.carrier} {u : Fin S.numVertices → ℕ}
  {T₁ : TriangulationB W.carrier} {v₁ : Fin T₁.numVertices → ℕ} {T₂ : TriangulationB V.carrier}
  {v₂ : Fin T₂.numVertices → ℕ}

/-- **Realisations of a gluing.**  If the complexes of two bordisms meet along the complex of their
common end, their union is realised in every gluing. -/
theorem exists_isRealisation_gluing (hG : BordismB.IsGluing W V X j₁ j₂) (hn : n = 3)
    (k₁ : Sub A R) (k₂ : Sub B R) (hR : R.faces ⊆ A.faces ∪ B.faces)
    (hm : MeetAlong A B C.faces f) (hA : Marks C A f) (hB : Marks C B f)
    (h : IsRealisation C S u N.orientation 2) (h₁ : IsRealisation A T₁ v₁ W.orientation 3)
    (h₂ : IsRealisation B T₂ v₂ V.orientation 3)
    (hout : ExtendsAlong (realise h₁) f (W.outEnd ∘ realise h))
    (hin : ExtendsAlong (realise h₂) f (V.inEnd ∘ realise h)) :
    ∃ (T : TriangulationB X.carrier) (v : Fin T.numVertices → ℕ)
      (h' : IsRealisation R T v X.orientation 3),
      (∀ x, realise h' (k₁.point x) = j₁ (realise h₁ x)) ∧
        ∀ y, realise h' (k₂.point y) = j₂ (realise h₂ y) := by
  refine exists_isRealisation_of_cover (d := 2) hn.symm k₁ k₂ hR h₁ h₂
    (hG.contMDiff_left.of_le (by simp)) hG.injective_mfderiv_left
    (fun x hx => hG.preservesAt_left x fun hx' =>
      (𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x |>.1 hx
        (show x ∈ (𝓡∂ 3).boundary _ from W.boundary_eq ▸ Or.inr hx'))
    (hG.contMDiff_right.of_le (by simp)) hG.injective_mfderiv_right
    (fun x hx => hG.preservesAt_right x fun hx' =>
      (𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x |>.1 hx
        (show x ∈ (𝓡∂ 3).boundary _ from V.boundary_eq ▸ Or.inl hx'))
    hG.injective_left hG.injective_right hG.range_union fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩
  · obtain ⟨s, hs₁, hs₂⟩ := (hG.eq_iff _ _).1 hxy
    obtain ⟨z, rfl⟩ := (realise h).surjective s
    obtain ⟨x', hx'⟩ := hA.exists_point z
    obtain ⟨y', hy'⟩ := hB.exists_point z
    rw [← (realise h₁).injective ((hout z x' hx').trans hs₁.symm),
      ← (realise h₂).injective ((hin z y' hy').trans hs₂.symm), hx', hy']
  · obtain ⟨z, hz⟩ := exists_markPoint_of_meetAlong hm x y hxy
    exact (hG.eq_iff _ _).2 ⟨realise h z, hout z x hz, hin z y (hxy ▸ hz)⟩

end Gluing

variable {D : DefectTQFT.DefectData.{u} 3} {S S' S'' : DefectSurface D}

/-- The realisation of a cobordism on its incoming end. -/
theorem extendsAlong_inMap (M : DefectCobordism S S') : ExtendsAlong (realise M.isRealisation)
    M.shape.inMap (M.toBordismB.inEnd ∘ realise S.isRealisation) := fun z x hx => by
  rw [show x = FieldTheoryResults.RTDefect.inPoint M z from Subtype.ext hx]
  exact FieldTheoryResults.RTDefect.bordismSpace_inPoint M z

/-- The realisation of a cobordism on its outgoing end. -/
theorem extendsAlong_outMap (M : DefectCobordism S S') : ExtendsAlong (realise M.isRealisation)
    M.shape.outMap (M.toBordismB.outEnd ∘ realise S'.isRealisation) := fun z x hx => by
  rw [show x = FieldTheoryResults.RTDefect.outPoint M z from Subtype.ext hx]
  exact FieldTheoryResults.RTDefect.bordismSpace_outPoint M z

/-- The cylinder of a defect surface, with its ends. -/
theorem exists_isRealisation_prism (S : DefectSurface D) :
    ∃ (T : TriangulationB (BordismB.cylinder S.surface).carrier) (v : Fin T.numVertices → ℕ)
      (h : IsRealisation (Prebordism.cylinder S.shape).complex T v
        (BordismB.cylinder S.surface).orientation 3),
      ExtendsAlong (realise h) (Prebordism.cylinder S.shape).inMap
        ((BordismB.cylinder S.surface).inEnd ∘ realise S.isRealisation) ∧
      ExtendsAlong (realise h) (Prebordism.cylinder S.shape).outMap
        ((BordismB.cylinder S.surface).outEnd ∘ realise S.isRealisation) := by
  obtain ⟨⟨B, P, T, v, h, hin, hout⟩, hB, hP⟩ := exists_cylinder S 0
  obtain rfl : B = _ := hB
  obtain rfl : P = _ := hP
  exact ⟨T, v, h, extendsAlong_inMap ⟨_, _, T, v, h, hin, hout⟩,
    extendsAlong_outMap ⟨_, _, T, v, h, hin, hout⟩⟩

variable {W : Prebordism S.shape S'.shape} {V : Prebordism S'.shape S''.shape}
  {A : BordismB S.surface S'.surface} {B : BordismB S'.surface S''.surface}
  {X : BordismB S.surface S''.surface} {j₁ : A.carrier → X.carrier} {j₂ : B.carrier → X.carrier}
  {T₁ : TriangulationB A.carrier} {v₁ : Fin T₁.numVertices → ℕ} {T₂ : TriangulationB B.carrier}
  {v₂ : Fin T₂.numVertices → ℕ}

/-- **Composites of realised bordisms**: a gluing of the manifolds realises the composite of the
complexes, with its ends. -/
theorem exists_isRealisation_comp (hG : BordismB.IsGluing A B X j₁ j₂) (hW : W.HasEnds)
    (hV : V.HasEnds) (h₁ : IsRealisation W.complex T₁ v₁ A.orientation 3)
    (h₂ : IsRealisation V.complex T₂ v₂ B.orientation 3)
    (hin₁ : ExtendsAlong (realise h₁) W.inMap (A.inEnd ∘ realise S.isRealisation))
    (hout₁ : ExtendsAlong (realise h₁) W.outMap (A.outEnd ∘ realise S'.isRealisation))
    (hin₂ : ExtendsAlong (realise h₂) V.inMap (B.inEnd ∘ realise S'.isRealisation))
    (hout₂ : ExtendsAlong (realise h₂) V.outMap (B.outEnd ∘ realise S''.isRealisation)) :
    ∃ (T : TriangulationB X.carrier) (v : Fin T.numVertices → ℕ)
      (h : IsRealisation (W.comp V).complex T v X.orientation 3),
      ExtendsAlong (realise h) (W.comp V).inMap (X.inEnd ∘ realise S.isRealisation) ∧
        ExtendsAlong (realise h) (W.comp V).outMap (X.outEnd ∘ realise S''.isRealisation) := by
  obtain ⟨T₀, v₀, h₀, hin₀, hout₀⟩ := exists_isRealisation_prism S'
  have hN := Prebordism.hasEnds_cylinder S'.shape
  have hcol := Prebordism.injOn_collarMap hW hV
  obtain ⟨TA, vA, hA, hAe⟩ := exists_isRealisation_map h₁ rfl (Prebordism.injOn_three _)
  obtain ⟨TC, vC, hC, hCe⟩ := exists_isRealisation_map h₀ rfl hcol
  obtain ⟨TB, vB, hB, hBe⟩ := exists_isRealisation_map h₂ rfl (Prebordism.injOn_three_add_two _)
  have mA := (marks_in hW).map (Prebordism.injOn_three _)
  have mB := (marks_out hV).map (Prebordism.injOn_three_add_two _)
  have mC₁ := (marks_in hN).map hcol
  have mC₂ := (marks_out hN).map hcol
  have eC₁ := hin₀.map (marks_in hN) hCe
  have eC₂ := hout₀.map (marks_out hN) hCe
  rw [show Prebordism.collarMap W V ∘ (Prebordism.cylinder S'.shape).inMap =
      fun v => 3 * W.outMap v from funext fun v => by
    show Prebordism.collarMap W V (3 * v) = _
    rw [Prebordism.collarMap_low _ _ (by omega), show 3 * v / 3 = v by omega]] at mC₁ eC₁
  rw [show Prebordism.collarMap W V ∘ (Prebordism.cylinder S'.shape).outMap =
      fun v => 3 * V.inMap v + 2 from funext fun v => by
    show Prebordism.collarMap W V (3 * v + 2) = _
    rw [Prebordism.collarMap_high _ _ (by omega), show (3 * v + 2) / 3 = v by omega]] at mC₂ eC₂
  -- the first bordism with the cylinder
  obtain ⟨l₁, l₂, hl⟩ := BordismB.exists_isGluing_self_cylinder A
  have hmeet := Prebordism.meet_left hW hV
  have k₁ := Sub.union_left (W.complex.map (3 * ·))
    ((Prebordism.cylinder S'.shape).complex.map (Prebordism.collarMap W V))
  have k₂ := Sub.union_right hmeet.label_eq hmeet.orient_eq
  obtain ⟨T', v', h', hl₁, hl₂⟩ := exists_isRealisation_gluing hl rfl k₁ k₂ (faces_union _ _).subset
    hmeet ((marks_out hW).map (Prebordism.injOn_three _)) mC₁ S'.isRealisation hA hC
    (hout₁.map (marks_out hW) hAe) eC₁
  -- with the second bordism
  have hmeet' := Prebordism.meet_right hW hV
  have k₃ := Sub.union_left ((W.complex.map (3 * ·)).union
    ((Prebordism.cylinder S'.shape).complex.map (Prebordism.collarMap W V)))
    (V.complex.map (3 * · + 2))
  have k₄ := Sub.union_right hmeet'.label_eq hmeet'.orient_eq
  obtain ⟨T, v, h, hg₁, hg₂⟩ := exists_isRealisation_gluing hG rfl k₃ k₄ (faces_union _ _).subset
    hmeet' (mC₂.mono fun _ => k₂.mem_faces) ((marks_in hV).map (Prebordism.injOn_three_add_two _))
    S'.isRealisation h' hB (fun z x hx =>
      (eC₂.sub mC₂ k₂ hl₂ z x hx).trans (DFunLike.congr_fun hl.comp_outEnd_eq _))
    (hin₂.map (marks_in hV) hBe)
  refine ⟨T, v, h, fun z x hx => ?_, fun z x hx => ?_⟩
  · refine (((hin₁.map (marks_in hW) hAe).sub mA k₁ hl₁).sub (mA.mono fun _ => k₁.mem_faces) k₃
      hg₁ z x hx).trans ?_
    exact (congrArg j₁ (DFunLike.congr_fun hl.comp_inEnd_eq _)).trans
      (DFunLike.congr_fun hG.comp_inEnd_eq _)
  · exact ((hout₂.map (marks_out hV) hBe).sub mB k₄ hg₂ z x hx).trans
      (DFunLike.congr_fun hG.comp_outEnd_eq _)

/-- **Any two composable defect cobordisms have a composite.** -/
theorem exists_isGluing (M : DefectCobordism S S') (M' : DefectCobordism S' S'') :
    ∃ X : DefectCobordism S S'', DefectCobordism.IsGluing M M' X := by
  obtain ⟨X, j₁, j₂, hG⟩ := BordismB.exists_isGluing M.toBordismB M'.toBordismB
  obtain ⟨T, v, h, hin, hout⟩ := exists_isRealisation_comp hG M.shape.hasEnds M'.shape.hasEnds
    M.isRealisation M'.isRealisation (extendsAlong_inMap M) (extendsAlong_outMap M)
    (extendsAlong_inMap M') (extendsAlong_outMap M')
  obtain ⟨β, hβ, -⟩ := S'.isLagrangian
  have hE := (M.shape.comp M'.shape).hasEnds
  exact ⟨{ toExtendedBordismB := ⟨X, M.weight + M'.weight -
              β.maslovIndexB (M.toBordismB.pushLagrangian S.lagrangian) S'.lagrangian
                (M'.toBordismB.pullLagrangian S''.lagrangian)⟩
           shape := M.shape.comp M'.shape
           triangulation := T
           vertex := v
           isRealisation := h
           in_compat := toHomeomorph_eq_of_realise S.isRealisation h (marks_in hE) hin
           out_compat := toHomeomorph_eq_of_realise S''.isRealisation h (marks_out hE) hout },
    ⟨j₁, j₂, hG, β, hβ, rfl⟩, represents_iff.2 (DefectBordism.toHom_comp _ _)⟩

end FurtherTheory.RTDefect

end
