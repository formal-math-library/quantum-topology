/-
The Lagrangian subspace of the double of a sheet cut along a circle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutPieces
import Canon.Lemmas.FurtherTheory.FRSGluing.DoublePieces
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Assembly
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.DoubleClasses
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Extension

/-!
# The Lagrangian subspace of the double of a sheet cut along a circle

The double of a world sheet that is cut along a circle, together with two round spheres, has the
Lagrangian subspace that is carried back from the old double through the two cobordisms of the cuts.

## Main results

* `FurtherTheory.FRSGluing.IsCirclePieces.lagrangian`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open TensorCat
open DefectTQFT DefectTQFT.FRS
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint sqLength_spacePoint contMDiff_spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ} {f : ℝ × ℝ × ℝ → X.carrier}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  {Y : CircleCut X f ε i j i' j' φ φ'} {D : Double X} {D' : Double Y.sheet}
  {F : Fin 2 → S2 → D.surface.surface.carrier}
  {K : CutPieces (M := D.surface.surface) F ε D'.surface.surface}

/-- What is left of the double lies over what is left of the sheet. -/
theorem IsCirclePieces.notMem (hK : IsCirclePieces Y D D' K) {s : D.surface.surface.carrier}
    (hs : s ∉ equators F) : (D.incl s).1 ∉ f '' equator := by
  rintro ⟨p, hp, e⟩
  refine hs (mem_equators_iff.2 ?_)
  have hp1 : sqLength p = 1 := hp.1
  have h0 : ∀ u : S2, (spacePoint u).2.2 = 0 → |height u| < ε := fun u hu => by
    rw [height, hu, abs_zero]
    exact K.width.1
  rcases le_or_gt 0 (D.incl s).2 with h | h
  · have hu : spacePoint (ofSpace p) = p := spacePoint_ofSpace_of_sqLength hp1
    refine ⟨0, ofSpace p, by rw [height, hu]; exact hp.2, D.injective_incl ?_⟩
    have h1 := (hK.collar (ofSpace p) (h0 _ (by rw [hu]; exact hp.2))).1
    rw [hu, e] at h1
    exact h1.trans (incl_eq_sheetPoint_self D s (by simpa using h) (by simp)).symm
  · have hu : spacePoint (ofSpace (p.1, -p.2.1, p.2.2)) = (p.1, -p.2.1, p.2.2) :=
      spacePoint_ofSpace_of_sqLength (by simpa [sqLength] using hp1)
    refine ⟨1, ofSpace (p.1, -p.2.1, p.2.2), by rw [height, hu]; exact hp.2, D.injective_incl ?_⟩
    have h1 := (hK.collar _ (h0 _ (by rw [hu]; exact hp.2))).2
    rw [hu] at h1
    simp only [neg_neg, Prod.mk.eta] at h1
    rw [e] at h1
    exact h1.trans (incl_eq_sheetPoint_self D s (by simpa [Real.sign_of_neg] using h.le)
      (by simp)).symm

/-- A class of the double of the cut sheet which agrees off the circles with a class of the
Lagrangian subspace of the old double lies in its Lagrangian subspace. -/
theorem IsCirclePieces.mem_lagrangian (hK : IsCirclePieces Y D D' K) {y : _}
    (hy : y ∈ D.surface.lagrangian) {x : _}
    (hx : AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 K.restMap x =
      AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 (offCircles F) y) :
    x ∈ D'.surface.lagrangian := by
  rw [lagrangian_eq_range] at hy ⊢
  obtain ⟨ξ, rfl⟩ := hy
  have : Nonempty X.carrier := ⟨f 0⟩
  obtain ⟨P, hPs, hPt, hPe, -⟩ := DefectTQFT.exists_openPartialHomeomorph_of_injOn
    Y.collar.isClosed_circle.isOpen_compl (fun _ hx => Y.isLocalDiffeomorphAt_rest Y.collar hx)
    Y.rest_injOn
  have : Nonempty S2 := ⟨ofSpace (pole true)⟩
  choose Q hQs hQt hQe _ using fun b : Bool =>
    DefectTQFT.exists_openPartialHomeomorph_of_injOn (f := Y.cap b ∘ spacePoint)
      (CutPieces.isOpen_polarCap ε b) (fun u hu => by
        have h := Y.isLocalDiffeomorphAt_cap b (p := spacePoint u) ⟨sqLength_spacePoint u, hu⟩
        rwa [DefectTQFT.RoundSheets.ofSpace_spacePoint] at h)
      fun u hu v hv e => spacePoint_injective (Y.cap_injective b b _ _ ⟨sqLength_spacePoint u, hu⟩
        ⟨sqLength_spacePoint v, hv⟩ e).2
  have hQ : ∀ b, ∀ y ∈ (Q b).target, (Q b).symm y ∈ polarCap ε b ∧
      Y.cap b (spacePoint ((Q b).symm y)) = y := fun b y hy =>
    ⟨hQs b ▸ (Q b).map_target hy, (congrFun (hQe b) _).symm.trans ((Q b).right_inv hy)⟩
  refine K.mem_range_map P (fun s hs => ⟨hPs ▸ hK.notMem hs, ?_⟩) 0 (fun b => (Q b).open_target)
    ?_ (fun y hy => ?_) (σ := fun b => (Q b).symm) (fun b => (Q b).continuousOn_symm)
    (fun b y hy => ⟨(hQ b y hy).1, ?_⟩) (fun b y hy hyP => ?_) hx
  · rw [hPe]
    exact congrArg Prod.fst (hK.rest s hs)
  · refine disjoint_left.2 fun y h1 h2 => ?_
    have h := (Y.cap_injective true false _ _ ⟨sqLength_spacePoint _, (hQ true y h1).1⟩
      ⟨sqLength_spacePoint _, (hQ false y h2).1⟩
      ((hQ true y h1).2.trans (hQ false y h2).2.symm)).1
    exact Bool.noConfusion h
  · rcases Y.cover y with ⟨x, hx, e⟩ | ⟨b, p, hp, e⟩
    · exact absurd (hPt.ge ⟨x, hx, e⟩) hy
    · have hu : spacePoint (ofSpace p) = p := spacePoint_ofSpace_of_sqLength hp.1
      refine ⟨b, (hQt b).ge ⟨ofSpace p, ?_, (congrArg (Y.cap b) hu).trans e⟩⟩
      show -ε < side b * height (ofSpace p)
      rw [height, hu]
      exact hp.2
  · exact (congrArg Prod.fst (hK.cap b _ (hQ b y hy).1).1).trans (hQ b y hy).2
  · rw [hPt] at hyP
    obtain ⟨x, hx, e⟩ := hyP
    exact ((Y.overlap x hx b _ ⟨sqLength_spacePoint _, (hQ b y hy).1⟩).1
      (e.trans (hQ b y hy).2.symm)).1

/-- **The Lagrangian subspace of the double of a sheet cut along a circle is carried back from that
of the old double.** -/
theorem IsCirclePieces.lagrangian [RightRigidCategory C] (hK : IsCirclePieces Y D D' K)
    {H S' : DecoratedSurface C} {sphere : Fin 2 → S2 → H.surface.carrier} {V V' : Fin 2 → C}
    (hs : IsSpheres sphere V V')
    {K₁ : CutPieces (M := D.surface.surface) F ε S'.surface}
    {K₂ : CutPieces (M := S'.surface) (fun i u => K₁.cap i false (halfTurn u)) ε
        (D'.surface.sum H).surface} (h : IsTwicePieces (E := D.surface) K sphere K₁ K₂)
    {N₁ : DecoratedCobordism S' D.surface} {proj₁ : _}
    (h₁ : CutPieces.IsCobordism (E := D.surface) K₁ N₁ proj₁)
    {N₂ : DecoratedCobordism (D'.surface.sum H) S'} {proj₂ : _}
    (h₂ : CutPieces.IsCobordism (E := S') K₂ N₂ proj₂)
    (hL : S'.lagrangian = N₁.toBordismB.pullLagrangian D.surface.lagrangian) :
    (D'.surface.sum H).lagrangian = N₂.toBordismB.pullLagrangian S'.lagrangian :=
  h.lagrangian_eq hs h₁ h₂ hL fun _ hy _ hx => hK.mem_lagrangian hy hx

end FurtherTheory.FRSGluing
