/-
Two disjoint handles over a surface, attached in both orders.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.MovedHandles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SquareMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TrivialCuts

/-!
# Squares of handles

Two disjoint handles over a based surface are attached in both orders. Any two such squares over the
same surface are carried to one another by a diffeomorphism that is trivial on that surface.

## Main definitions

* `FurtherProofs.FloerNaturality.HandleSquare`: two disjoint handles in both orders.

## Main results

* `FurtherProofs.FloerNaturality.HandleSquare.exists_diffeo`.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- Two disjoint handles over the surface `L'.base`, attached in both orders. -/
structure HandleSquare where
  /-- The surface with both handles. -/
  {top : BasedSurface}
  {K K' : Cut top}
  {L' : Cut K.base}
  {L : Cut K'.base}
  {h : Diffeo L'.base L.base}
  isSquare : K.IsSquare K' L' L h
  {e : K.Dual}
  {e' : K'.Dual}
  {d : L.Dual}
  {d' : L'.Dual}
  isCarried : e.IsCarried d
  isCarried' : e'.IsCarried d'
  disjoint : Disjoint e.curve.range e'.curve.range

variable {F F' : BasedSurface} {K : Cut F} {K' : Cut F'}

/-- A circle and a dual circle do not separate the surface. -/
theorem Cut.Dual.isPreconnected_compl (e : K.Dual) :
    IsPreconnected (K.curve.range ∪ e.curve.range)ᶜ := by
  have h := isPreconnected_diff_diff_of_meetsOnce F.surface.orientation isOpen_univ
    (subset_univ _) (subset_univ _) e.isTransverse (ncard_eq_one.2 e.crossing)
    (by rw [← compl_eq_univ_sdiff]; exact K.isConnected.isPreconnected)
  rwa [← compl_eq_univ_sdiff, Set.sdiff_eq, ← compl_union] at h

/-- An isotopy off the basepoint ends at a trivial diffeomorphism. -/
theorem BasedSurface.Diffeo.isTrivial_of_isIsotopicToIdIn {f : Diffeo F F} {O : Set F}
    (hf : IsIsotopicToIdIn (𝓡 2) O f) (hw : F.point ∉ O) : f.IsTrivial := by
  obtain ⟨f', hf', ht⟩ := BasedSurface.exists_diffeo_of_isIsotopicToIdIn hf hw
  obtain rfl : f' = f := Diffeo.ext fun x => congrFun hf' x
  exact ht

/-- Composites of trivial diffeomorphisms are trivial. -/
theorem BasedSurface.Diffeo.IsTrivial.trans {f g : Diffeo F F} (hf : f.IsTrivial)
    (hg : g.IsTrivial) : (f.trans g).IsTrivial :=
  show IsSmoothlyIsotopicToId (𝓡 2) {F.point} (g ∘ f) from hg.comp hf

/-- A diffeomorphism that is isotopic to the identity off the circle of a cut and the basepoint
induces one that is isotopic to the identity. -/
theorem Cut.exists_induces_of_isIsotopicToIdIn {f : Diffeo F F} {O : Set F}
    (hf : IsIsotopicToIdIn (𝓡 2) O f) (hO : Disjoint K.curve.range O) (hw : F.point ∉ O) :
    ∃ h : Diffeo K.base K.base, K.Induces K f h ∧ h.IsTrivial := by
  obtain ⟨ε, hε, hεf⟩ := K.cap.isAnnularBand_band.exists_pos_forall_strip_mem
    (U := {x | ∀ᶠ y in 𝓝 x, f y = y}) isOpen_setOfPred_eventually_nhds fun t =>
      hf.eventually_eq_self (disjoint_left.1 hO ⟨t, (K.cap.band_core t).symm⟩)
  obtain ⟨h, hh⟩ := Cut.exists_induces_of_band (K := K) (K' := K) f (σ := 1) (τ := 1) (.inl rfl)
    (.inl rfl) hε fun q hq => by
      rw [one_mul, one_mul]
      exact (hεf q.1 q.2 hq.le).self_of_nhds
  exact ⟨h, hh, hh.isTrivial (Diffeo.isTrivial_of_isIsotopicToIdIn hf hw)⟩

namespace HandleSquare

variable (S S' : HandleSquare)

/-- The arc of the last handle is off the other handle. -/
theorem disjoint_arc :
    Disjoint S.e.arc (S.L'.curve.range ∪ S.d'.curve.range) := by
  have hC : S.K.cap.toFun '' (S.K'.curve.range ∪ S.e'.curve.range) =
      S.L'.curve.range ∪ S.d'.curve.range :=
    (image_union ..).trans (congrArg₂ _ S.isSquare.image_curve' S.isCarried'.image_curve)
  have hoff : ∀ y ∈ S.K'.curve.range ∪ S.e'.curve.range, y ∉ S.K.curve.range := fun y hy hy' =>
    hy.elim (disjoint_left.1 S.isSquare.disjoint hy') fun h =>
      disjoint_left.1 S.isCarried'.disjoint h hy'
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨y, hy, rfl⟩ := (Set.ext_iff.1 hC x).2 hx'
  rcases hx with hx | ⟨x, hx, hxy⟩
  · exact S.K.cap.mapsTo_toFun (hoff y hy) hx
  · obtain rfl := S.K.cap.leftInvOn.injOn hx.2 (hoff y hy) hxy
    exact hy.elim (disjoint_left.1 S.isCarried.disjoint hx.1) (disjoint_left.1 S.disjoint hx.1)

end HandleSquare

/-- Circles off the circle of a cut are carried along when their images after surgery are. -/
theorem Cut.Induces.image_eq {g : Diffeo F F'} {h : Diffeo K.base K'.base} (hK : K.Induces K' g h)
    {A : Set F} {A' : Set F'} (hA : Disjoint A K.curve.range) (hA' : Disjoint A' K'.curve.range) :
    g '' A = A' ↔ h '' (K.cap.toFun '' A) = K'.cap.toFun '' A' := by
  have h1 : h '' (K.cap.toFun '' A) = K'.cap.toFun '' (g '' A) := by
    refine (image_image _ _ _).trans (Eq.trans ?_ (image_image _ _ _).symm)
    exact image_congr fun x hx => hK.apply_toFun x (disjoint_left.1 hA hx)
  have h2 : g '' A ⊆ K'.curve.rangeᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hx'
    rw [← hK.image_curve] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    exact disjoint_left.1 hA hx (g.toDiffeomorph.injective hyx ▸ hy)
  rw [h1]
  exact (K'.cap.leftInvOn.injOn.image_eq_image_iff h2 fun x hx => disjoint_left.1 hA' hx).symm

namespace HandleSquare

variable (S S' : HandleSquare)

/-- **Squares over one surface are carried to one another.** -/
theorem exists_diffeo (j : Diffeo S.L'.base S'.L'.base) :
    ∃ (g : Diffeo S.top S'.top) (k : Diffeo S.K.base S'.K.base) (k' : Diffeo S.K'.base S'.K'.base)
      (f : Diffeo S'.L'.base S'.L'.base), f.IsTrivial ∧ S.K.Induces S'.K g k ∧
        S.L'.Induces S'.L' k (j.trans f) ∧ S.K'.Induces S'.K' g k' ∧
        S.L.Induces S'.L k' (S.h.symm.trans ((j.trans f).trans S'.h)) ∧
        g '' S.e.curve.range = S'.e.curve.range ∧ g '' S.e'.curve.range = S'.e'.curve.range ∧
        k' '' S.d.curve.range = S'.d.curve.range ∧ k '' S.d'.curve.range = S'.d'.curve.range := by
  obtain ⟨k₁, f₁, hL₁, hd₁, hf₁⟩ := Cut.exists_induces_isotopic S.d' S'.d' j isOpen_univ
    isPreconnected_univ (subset_univ _) (subset_univ _)
  have hO : IsOpen (S'.L'.curve.range ∪ S'.d'.curve.range)ᶜ :=
    (S'.L'.curve.isCompact_range.isClosed.union S'.d'.curve.isCompact_range.isClosed).isOpen_compl
  have hoff : ∀ x ∉ S.L'.curve.range ∪ S.d'.curve.range,
      k₁ x ∉ S'.L'.curve.range ∪ S'.d'.curve.range := fun x hx h => hx (by
    rw [← hL₁.image_curve, ← hd₁] at h
    rcases h with ⟨y, hy, h⟩ | ⟨y, hy, h⟩
    exacts [.inl (k₁.toDiffeomorph.injective h ▸ hy), .inr (k₁.toDiffeomorph.injective h ▸ hy)])
  obtain ⟨g, f₂, hK, he, hf₂⟩ := Cut.exists_induces_isotopic S.e S'.e k₁ hO
    S'.d'.isPreconnected_compl
    (image_subset_iff.2 fun x hx => hoff x (disjoint_left.1 S.disjoint_arc hx))
    fun x hx => disjoint_left.1 S'.disjoint_arc hx
  obtain ⟨f₃, hL₃, hf₃⟩ := Cut.exists_induces_of_isIsotopicToIdIn (K := S'.L') hf₂
    (disjoint_left.2 fun x hx h => h.1 (.inl hx)) fun h => h.2 rfl
  have hd : (k₁.trans f₂) '' S.d'.curve.range = S'.d'.curve.range := by
    rw [← hd₁]
    refine (image_comp f₂ k₁ _).trans ((image_congr fun x hx => ?_).trans (image_id' _))
    exact hf₂.apply_of_notMem fun h => h.1 (.inr (hd₁ ▸ hx))
  obtain ⟨k', hK', hL⟩ := S.isSquare.exists_induces S'.isSquare hK (hL₁.trans hL₃)
  refine ⟨g, _, k', f₁.trans f₃,
    (Diffeo.isTrivial_of_isIsotopicToIdIn hf₁ fun h => h.2 rfl).trans hf₃,
    hK, hL₁.trans hL₃, hK', hL, he, ?_, ?_, hd⟩
  · rw [hK.image_eq S.isCarried'.disjoint S'.isCarried'.disjoint]
    exact (congrArg _ S.isCarried'.image_curve).trans (hd.trans S'.isCarried'.image_curve.symm)
  · rw [← S'.isCarried.image_curve]
    exact (congrArg _ S.isCarried.image_curve.symm).trans
      ((hK'.image_eq S.isCarried.disjoint S'.isCarried.disjoint).1 he)

end HandleSquare

end FurtherProofs.FloerNaturality

end
