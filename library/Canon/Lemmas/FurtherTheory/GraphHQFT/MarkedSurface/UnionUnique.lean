/-
Disjoint unions of coloured surfaces are unique.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Symm
import Canon.Lemmas.HQFT.CobordismEnds
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Disjoint unions of coloured surfaces are unique

## Main definitions

* `MarkedSurface.IsoOnto.sumElim`: the isomorphism of the sum of two marked surfaces onto a surface
  of which they are complementary parts.

## Main results

* `ColouredSurface.DisjointUnion.exists_iso`: two disjoint unions of the same coloured surfaces are
  isomorphic, compatibly with the inclusions.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MarkedSurface

variable {M N L : MarkedSurface X x}

/-- Homotopies of the restrictions to both surfaces give one on the sum. -/
theorem homotopicRel_sum {g g' : C(↥(M.sum N).marksᶜ, X)} {S : Set ↥(M.sum N).marksᶜ} {T T'}
    (h₁ : (g.comp (M.inl N).offMarks).HomotopicRel (g'.comp (M.inl N).offMarks) T)
    (h₂ : (g.comp (M.inr N).offMarks).HomotopicRel (g'.comp (M.inr N).offMarks) T')
    (hT : ∀ m, (M.inl N).offMarks m ∈ S → m ∈ T) (hT' : ∀ n, (M.inr N).offMarks n ∈ S → n ∈ T') :
    g.HomotopicRel g' S := by
  obtain ⟨F₁⟩ := h₁
  obtain ⟨F₂⟩ := h₂
  let H : I × ↥(M.sum N).marksᶜ → X
    | (t, ⟨.inl m, hm⟩) => F₁ (t, ⟨m, fun h => hm (inl_mem_sumMarks.2 h)⟩)
    | (t, ⟨.inr n, hn⟩) => F₂ (t, ⟨n, fun h => hn (inr_mem_sumMarks.2 h)⟩)
  have hv : ∀ {Y : Type} [TopologicalSpace Y] [T1Space Y] {S : Set Y}, S.Finite →
      IsOpenEmbedding (Subtype.val : ↥Sᶜ → Y) := fun h =>
    h.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  have hi : IsOpenEmbedding (M.inl N).offMarks :=
    .of_comp _ (hv (finite_sumMarks M N)) (IsOpenEmbedding.inl.comp (hv M.finite_marks))
  have hj : IsOpenEmbedding (M.inr N).offMarks :=
    .of_comp _ (hv (finite_sumMarks M N)) (IsOpenEmbedding.inr.comp (hv N.finite_marks))
  refine ⟨⟨⟨⟨H, continuous_iff_continuousAt.2 ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨t, m | n, hm⟩
    · exact ((IsOpenEmbedding.id.prodMap hi).continuousAt_iff
        (x := (t, ⟨m, fun h => hm (inl_mem_sumMarks.2 h)⟩))).1 F₁.continuous.continuousAt
    · exact ((IsOpenEmbedding.id.prodMap hj).continuousAt_iff
        (x := (t, ⟨n, fun h => hm (inr_mem_sumMarks.2 h)⟩))).1 F₂.continuous.continuousAt
  · rintro ⟨m | n, hm⟩
    exacts [F₁.map_zero_left _, F₂.map_zero_left _]
  · rintro ⟨m | n, hm⟩
    exacts [F₁.map_one_left _, F₂.map_one_left _]
  · rintro t ⟨m | n, hm⟩ h
    exacts [F₁.prop t ⟨m, _⟩ (hT _ h), F₂.prop t ⟨n, _⟩ (hT' _ h)]

/-- The isomorphism of the sum onto a marked surface with two complementary parts. -/
def IsoOnto.sumElim {U V : Set L.M} (i : M.IsoOnto L U) (j : N.IsoOnto L V) (h : IsCompl U V) :
    (M.sum N).IsoOnto L univ :=
  have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Sum.elim i.toFun j.toFun) :=
    isLocalDiffeomorph_sum_iff.2 ⟨i.isLocalDiffeomorph, j.isLocalDiffeomorph⟩
  { toFun := Sum.elim i.toFun j.toFun
    isLocalDiffeomorph := hd
    injective := i.injective.sumElim j.injective fun m n e => disjoint_left.1 h.disjoint
      (i.range_eq.subset (mem_range_self m)) (j.range_eq.subset ⟨n, e.symm⟩)
    range_eq := (Sum.elim_range _ _).trans (by rw [i.range_eq, j.range_eq]; exact h.sup_eq_top)
    isPreserving := FieldTheoryResults.HQFTUnique.isPreserving_sumElim (hd.mdifferentiable (by simp))
      i.isPreserving j.isPreserving
    mem_basepoints := by
      rintro (m | n)
      exacts [(i.mem_basepoints m).trans inl_mem_union.symm,
        (j.mem_basepoints n).trans inr_mem_union.symm]
    mem_marks := by
      rintro (m | n)
      exacts [(i.mem_marks m).trans inl_mem_sumMarks.symm,
        (j.mem_marks n).trans inr_mem_sumMarks.symm]
    direction_eq := by
      rintro ⟨m | n, hm⟩
      · have h := i.direction_eq ⟨m, inl_mem_sumMarks.1 hm⟩
        rw [← mfderiv_sumElim_inl (hd.mdifferentiable (by simp) _)] at h
        exact h
      · have h := j.direction_eq ⟨n, inr_mem_sumMarks.1 hm⟩
        rw [← mfderiv_sumElim_inr (hd.mdifferentiable (by simp) _)] at h
        exact h
    sign_eq := by
      rintro ⟨m | n, hm⟩
      exacts [i.sign_eq ⟨m, inl_mem_sumMarks.1 hm⟩, j.sign_eq ⟨n, inr_mem_sumMarks.1 hm⟩]
    mapClass_comp := by
      have h₁ := i.mapClass_comp
      have h₂ := j.mapClass_comp
      have h₃ := (M.inl N).mapClass_comp
      have h₄ := (M.inr N).mapClass_comp
      obtain ⟨g, hg⟩ := Quotient.exists_rep L.mapClass
      obtain ⟨g', hg'⟩ := Quotient.exists_rep (M.sum N).mapClass
      rw [← hg] at h₁ h₂ ⊢
      rw [← hg'] at h₃ h₄ ⊢
      exact Quotient.sound (homotopicRel_sum (Quotient.exact (h₁.trans h₃.symm))
        (Quotient.exact (h₂.trans h₄.symm)) (fun m => ((M.inl N).mem_basepoints m).1)
        fun n => ((M.inr N).mem_basepoints n).1) }

theorem IsoOnto.ext_toFun {U : Set N.M} {f g : M.IsoOnto N U} (h : f.toFun = g.toFun) :
    f = g := by
  cases f
  cases g
  obtain rfl := h
  rfl

end MarkedSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {K L J J' : ColouredSurface S φ}

namespace ColouredSurface

/-- The colours of the images of a track under an isomorphism and its composite with another one. -/
theorem nonempty_colourIso_of_comp {U : Set J.M} {V : Set J'.M} (i : K.IsoOnto J U)
    (i' : K.IsoOnto J' V) (f : J.toMarkedSurface.IsoOnto J'.toMarkedSurface univ)
    (h : f.toFun ∘ i.toFun = i'.toFun) {p : K.Point} {a : K.marks} (γ : K.Track p a) :
    Nonempty (J.colour (i.track γ) ≅ J'.colour (f.track (i.track γ))) := by
  have hV : f.toFun '' U = V := by rw [← i.range_eq, ← range_comp, h, i'.range_eq]
  have e : i.toMarkedIso.trans f hV = i'.toMarkedIso := MarkedSurface.IsoOnto.ext_toFun h
  have key : ∀ g : K.toMarkedSurface.IsoOnto J'.toMarkedSurface V, g = i'.toMarkedIso →
      Nonempty (K.colour γ ≅ J'.colour (g.track γ)) := by
    rintro _ rfl
    exact ⟨i'.colourIso γ _ rfl⟩
  exact ⟨(i.colourIso γ _ rfl).symm ≪≫ (key _ e).some ≪≫
    eqToIso (congrArg J'.colour (MarkedSurface.IsoOnto.track_trans _ _ hV γ))⟩

/-- **Disjoint unions are unique.** -/
theorem DisjointUnion.exists_iso (D : K.DisjointUnion L J) (D' : K.DisjointUnion L J') :
    ∃ f : J.IsoOnto J' univ,
      f.toFun ∘ D.i.toFun = D'.i.toFun ∧ f.toFun ∘ D.j.toFun = D'.j.toFun := by
  let E := MarkedSurface.IsoOnto.sumElim D.i.toMarkedIso D.j.toMarkedIso D.isCompl
  let E' := MarkedSurface.IsoOnto.sumElim D'.i.toMarkedIso D'.j.toMarkedIso D'.isCompl
  let f : J.toMarkedSurface.IsoOnto J'.toMarkedSurface univ :=
    E.symm.trans E' (by rw [image_univ, E'.range_eq])
  have hi : f.toFun ∘ D.i.toFun = D'.i.toFun := funext fun m =>
    congrArg E'.toFun (E.toDiffeomorph.symm_apply_apply (.inl m))
  have hj : f.toFun ∘ D.j.toFun = D'.j.toFun := funext fun m =>
    congrArg E'.toFun (E.toDiffeomorph.symm_apply_apply (.inr m))
  have H (c : J.marks) : ∃ p, ∃ t : J.Track p c, Nonempty (J.colour t ≅ J'.colour (f.track t)) := by
    rcases D.isCompl_range.sup_eq_top.symm.subset (mem_univ (c : J.M)) with ⟨m, h⟩ | ⟨m, h⟩
    · obtain ⟨a, rfl⟩ : ∃ a, D.i.mark a = c := ⟨⟨m, (D.i.mem_marks m).1 (h ▸ c.2)⟩, Subtype.ext h⟩
      obtain ⟨p, ⟨γ⟩⟩ := K.exists_track a
      exact ⟨_, _, nonempty_colourIso_of_comp D.i D'.i f hi γ⟩
    · obtain ⟨a, rfl⟩ : ∃ a, D.j.mark a = c := ⟨⟨m, (D.j.mem_marks m).1 (h ▸ c.2)⟩, Subtype.ext h⟩
      obtain ⟨p, ⟨γ⟩⟩ := L.exists_track a
      exact ⟨_, _, nonempty_colourIso_of_comp D.j D'.j f hj γ⟩
  choose p t ht using H
  exact ⟨.ofTracks f t fun c => (ht c).some, hi, hj⟩

end ColouredSurface

end FurtherTheory.GraphHQFT
