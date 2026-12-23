/-
The pieces and marked points of a surface that is cut twice.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.SecondCut

/-!
# Surfaces that are cut twice

Let `S` be what is left of a decorated surface `E` after two cuts, with the points `(U i, +)` and
`(U' i, +)` at the poles of its hemispheres, and let `H` consist of round spheres with the points
`(U' i, -)` and `(U i, -)`.  Then `S ⊔ H` is `E` cut twice
(`FurtherTheory.FRSGluing.CutPieces.exists_isTwicePieces`): after the first cut the surface is `S`
with the points `(U i, -)` at the lower poles.
-/

open CategoryTheory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier}
  {ε : ℝ} {U U' : ι → C}

section HasMark

variable {p : Bool} {v w : EuclideanSpace ℝ (Fin 2)} {c : C}

/-- The marked points of the first summand are marked points of the union. -/
theorem HasMark.inl {x : S.surface.carrier} (h : HasMark S x p v c) :
    HasMark (S.sum H) (Sum.inl x) p v c := by
  obtain ⟨m, hm, rfl, rfl, rfl, hv⟩ := h
  exact ⟨m.inl, Or.inl ⟨m, hm, rfl⟩, rfl, rfl, rfl, hv⟩

/-- The marked points of the second summand are marked points of the union. -/
theorem HasMark.inr {x : H.surface.carrier} (h : HasMark H x p v c) :
    HasMark (S.sum H) (Sum.inr x) p v c := by
  obtain ⟨m, hm, rfl, rfl, rfl, hv⟩ := h
  exact ⟨m.inr, Or.inr ⟨m, hm, rfl⟩, rfl, rfl, rfl, hv⟩

/-- Positive multiples of the framing do not matter. -/
theorem HasMark.of_smul {x : S.surface.carrier} (h : HasMark S x p v c) {r : ℝ} (hr : 0 < r)
    (hw : w = r • v) : HasMark S x p w c := by
  obtain ⟨m, hm, h1, h2, h3, s, hs, h4⟩ := h
  exact ⟨m, hm, h1, h2, h3, s / r, div_pos hs hr, by
    rw [h4, hw, smul_smul, div_mul_cancel₀ _ hr.ne']⟩

/-- The point and the framing may be replaced by equal ones. -/
theorem HasMark.congr {x y : S.surface.carrier} (h : HasMark S x p v c) (hx : y = x) (hv : w = v) :
    HasMark S y p w c := by
  rwa [hx, hv]

end HasMark

theorem side_mul_height_pole (b : Bool) : 0 ≤ side b * height (ofSpace (pole b)) := by
  rw [height_pole]
  exact mul_self_nonneg _

namespace CutPieces

open Classical in
/-- A marked point, with the other sign and a new colour when it is at a lower pole. -/
def turnedMark (K : CutPieces (M := E.surface) f ε S.surface) (U : ι → C)
    (m : MarkedPoint C S.surface) : MarkedPoint C S.surface :=
  if h : ∃ i, m.pt = K.cap i false (ofSpace (pole false)) then
    { m with positive := true, colour := U h.choose }
  else m

/-- At a lower pole the sign and the colour change. -/
theorem turnedMark_of_pole (K : CutPieces (M := E.surface) f ε S.surface) (U : ι → C)
    {m : MarkedPoint C S.surface} {i : ι} (hi : m.pt = K.cap i false (ofSpace (pole false))) :
    K.turnedMark U m = { m with positive := true, colour := U i } := by
  have h : ∃ i, m.pt = K.cap i false (ofSpace (pole false)) := ⟨i, hi⟩
  have e : h.choose = i := by
    have hp := pole_mem_polarCap K.width.1 false
    exact (K.cap_injective _ _ _ _ _ hp _ hp (h.choose_spec.symm.trans hi)).1
  exact (dif_pos h).trans (by rw [e])

theorem turnedMark_pt (K : CutPieces (M := E.surface) f ε S.surface) (U : ι → C)
    (m : MarkedPoint C S.surface) : (K.turnedMark U m).pt = m.pt := by
  rw [turnedMark]
  split_ifs <;> rfl

/-- The surface after the first cut: that after both with the points `(U i, -)` at the lower
poles. -/
def middle (K : CutPieces (M := E.surface) f ε S.surface) (U : ι → C) : DecoratedSurface C where
  toExtendedSurface := S.toExtendedSurface
  marks := K.turnedMark U '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ h
    rw [turnedMark_pt, turnedMark_pt] at h
    rw [S.injOn_pt hm hm' h]

variable (K : CutPieces (M := E.surface) f ε S.surface)

section Middle

variable {p : Bool} {v : EuclideanSpace ℝ (Fin 2)} {c : C}

/-- Off the lower poles the marked points are the same. -/
theorem hasMark_middle {x : S.surface.carrier} (h : HasMark S x p v c)
    (hx : ∀ i, x ≠ K.cap i false (ofSpace (pole false))) : HasMark (K.middle U) x p v c := by
  obtain ⟨m, hm, rfl, rfl, rfl, hv⟩ := h
  have e : K.turnedMark U m = m := dif_neg fun ⟨i, hi⟩ => hx i hi
  exact ⟨m, ⟨m, hm, e⟩, rfl, rfl, rfl, hv⟩

/-- At the lower poles the sign and the colour change. -/
theorem hasMark_middle_pole {i : ι} (h : HasMark S (K.cap i false (ofSpace (pole false))) p v c) :
    HasMark (K.middle U) (K.cap i false (ofSpace (pole false))) true v (U i) := by
  obtain ⟨m, hm, hpt, rfl, rfl, hv⟩ := h
  exact ⟨_, ⟨m, hm, K.turnedMark_of_pole U hpt⟩, hpt, rfl, rfl, hv⟩

end Middle

variable {K} (hm : K.IsMarked (fun _ => false) fun i b => if b then U i else U' i)
include hm

/-- The marked points after the first cut. -/
theorem isMarked_middle :
    CutPieces.IsMarked (E := E) (Γ := K.middle U) K (! ·) fun i _ => U i where
  notMem := hm.notMem
  old m h := K.hasMark_middle (hm.old m h) fun _ =>
    K.rest_ne_cap (hm.notMem m h) (side_mul_height_pole false)
  new i b := by
    cases b
    · exact K.hasMark_middle_pole (hm.new i false)
    · refine K.hasMark_middle (hm.new i true) fun j e => ?_
      exact Bool.noConfusion (K.cap_injective i j true false _ (pole_mem_polarCap K.width.1 true) _
        (pole_mem_polarCap K.width.1 false) e).2.1
  only := by
    rintro _ ⟨m, h, rfl⟩
    rw [turnedMark_pt]
    exact hm.only m h

/-- A marked point lies at a lower pole or off the closed lower hemispheres. -/
theorem IsMarked.pole_or {m : MarkedPoint C S.surface} (h : m ∈ S.marks) :
    (∃ i, m.pt = K.cap i false (ofSpace (pole false))) ∨
      ∀ i u, height u ≤ 0 → K.cap i false u ≠ m.pt := by
  rcases hm.only m h with ⟨m', hm', e⟩ | ⟨i, b, e⟩
  · exact Or.inr fun i u hu e' => K.rest_ne_cap (hm.notMem m' hm') (b := false) (u := u)
      (by simpa [side] using hu) (e.symm.trans e'.symm)
  · cases b
    · exact Or.inl ⟨i, e⟩
    · refine Or.inr fun j u hu e' => ?_
      exact Bool.noConfusion (K.cap_injective j i false true u
        (mem_polarCap_false (hu.trans_lt K.width.1)) _ (pole_mem_polarCap K.width.1 true)
        (e'.trans e)).2.1

omit hm in
variable (K) in
/-- The framings at the lower poles go to those of the spheres. -/
theorem mfderiv_secondRest_pole {P : ClosedOrientedManifold 2} {sphere : ι → S2 → P.carrier} {i : ι}
    (ho : ∀ u, IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := P) (sphere i) u)
    {x : S.surface.carrier} (hx : x = K.cap i false (ofSpace (pole false))) :
    (mfderiv (𝓡 2) (𝓡 2) (K.secondRest sphere) x (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2)
      (K.cap i false ∘ ofSpace) (pole false) ((0 : ℝ), (1 : ℝ), (0 : ℝ))) :
        EuclideanSpace ℝ (Fin 2)) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (sphere i ∘ ofSpace) (pole false)
        ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :) := by
  subst hx
  have hs : height (ofSpace (pole false)) < 0 := by rw [height_pole]; simp [side]
  have hp : 0 < sqLength (pole false) := by rw [sqLength_pole]; exact one_pos
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (K.cap i false ∘ ofSpace) (pole false) :=
    ((K.cap_oriented i false _ (pole_mem_polarCap K.width.1 false)).1.comp _
      (contMDiffAt_ofSpace hp)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (pole false) (f := K.cap i false ∘ ofSpace)
    (g := K.secondRest sphere) (I' := 𝓡 2) (I'' := 𝓡 2)
    ((K.isOrientedAt_secondRest_cap hs (ho _)).1.mdifferentiableAt (by simp)) hd
    ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  have he : K.secondRest sphere ∘ (K.cap i false ∘ ofSpace) =ᶠ[𝓝 (pole false)]
      Sum.inr ∘ (sphere i ∘ ofSpace) :=
    (contMDiffAt_ofSpace hp).continuousAt.eventually
      (K.secondRest_comp_cap_eventuallyEq sphere i hs)
  refine h.symm.trans ?_
  rw [he.mfderiv_eq]
  exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    L ((0 : ℝ), (1 : ℝ), (0 : ℝ))) (mfderiv_inr_comp (M := S.surface.carrier)
      (sphere i ∘ ofSpace) (pole false))

variable {sphere : ι → S2 → H.surface.carrier}

/-- The marked points after the second cut. -/
theorem isMarked_second (hs : IsSpheres sphere U U') :
    CutPieces.IsMarked (E := K.middle U) (Γ := S.sum H)
      (K.second hs.oriented hs.injective hs.surjective) (! ·) fun i _ => U' i where
  notMem := by
    rintro _ ⟨m, h, rfl⟩ h'
    rw [turnedMark_pt] at h'
    obtain ⟨i, u, hu, e⟩ := mem_equators_iff.1 h'
    have hu' : height (halfTurn u) = 0 := by rw [height_halfTurn, hu, neg_zero]
    rcases hm.pole_or h with ⟨j, e'⟩ | h1
    · have h2 := (K.cap_injective _ _ _ _ _ (mem_polarCap_false (by rw [hu']; exact K.width.1)) _
        (pole_mem_polarCap K.width.1 false) (e.trans e')).2.2
      have h3 := congrArg height h2
      rw [hu', height_pole] at h3
      simp [side] at h3
    · exact h1 i _ hu'.le e
  old := by
    rintro _ ⟨m, h, rfl⟩
    rcases hm.pole_or h with ⟨i, e⟩ | h1
    · obtain ⟨m', h', e', -, -, c, hc, hv⟩ := hm.new i false
      obtain rfl : m' = m := S.injOn_pt h' h (e'.trans e.symm)
      have hp : K.secondRest sphere m'.pt = Sum.inr (sphere i (ofSpace (pole false))) := by
        rw [e]
        exact K.secondRest_cap sphere i (by rw [height_pole]; simp [side])
      rw [K.turnedMark_of_pole U e]
      refine (((hs.marks i false).inr (S := S)).of_smul hc ?_).congr hp rfl
      refine Eq.trans ?_ (congrArg (c • ·) (K.mfderiv_secondRest_pole (hs.oriented i) e))
      exact (congrArg _ hv).trans (map_smul _ c _)
    · have e : K.turnedMark U m = m := dif_neg fun ⟨i, hi⟩ => h1 i _ (by
        rw [height_pole]; simp [side]) hi.symm
      have h2 := K.secondRest_eventuallyEq sphere h1
      rw [e]
      refine ⟨m.inl, Or.inl ⟨m, h, rfl⟩, h2.self_of_nhds.symm, rfl, rfl, 1, one_pos,
        Eq.trans ?_ (one_smul ℝ _).symm⟩
      have h3 : mfderiv (𝓡 2) (𝓡 2) (K.secondRest sphere) m.pt =
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :) :=
        h2.mfderiv_eq.trans ((mfderiv_inl_comp (M' := H.surface.carrier) id m.pt).trans mfderiv_id)
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L m.vec)
        h3).symm
  new i b := by
    cases b
    · have h := (hs.marks i true).inr (S := S)
      have hp : (K.second hs.oriented hs.injective hs.surjective).cap i false
          (ofSpace (pole false)) = Sum.inr (sphere i (ofSpace (pole true))) :=
        congrArg (fun u => Sum.inr (sphere i u)) (halfTurn_pole false)
      have hv := mfderiv_comp_halfTurn (b := false) (hs.oriented i (ofSpace (pole true))).1
      exact h.congr hp ((congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        L ((0 : ℝ), (1 : ℝ), (0 : ℝ))) (mfderiv_inr_comp (M := S.surface.carrier)
          ((sphere i ∘ halfTurn) ∘ ofSpace) (pole false))).trans hv)
    · have h := (hm.new i false).inl (H := H)
      have hp : (K.second hs.oriented hs.injective hs.surjective).cap i true
          (ofSpace (pole true)) = Sum.inl (K.cap i false (ofSpace (pole false))) :=
        congrArg (fun u => Sum.inl (K.cap i false u)) (halfTurn_pole true)
      have hv := mfderiv_comp_halfTurn (b := true)
        (K.cap_oriented i false _ (pole_mem_polarCap K.width.1 false)).1
      exact h.congr hp ((congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        L ((0 : ℝ), (1 : ℝ), (0 : ℝ))) (mfderiv_inl_comp (M' := H.surface.carrier)
          ((K.cap i false ∘ halfTurn) ∘ ofSpace) (pole true))).trans hv)
  only := by
    rintro _ (⟨m, h, rfl⟩ | ⟨m, h, rfl⟩)
    · rcases hm.pole_or h with ⟨i, e⟩ | h1
      · exact Or.inr ⟨i, true, congrArg Sum.inl (e.trans (by rw [halfTurn_pole]; rfl))⟩
      · refine Or.inl ⟨K.turnedMark U m, ⟨m, h, rfl⟩, ?_⟩
        rw [turnedMark_pt]
        exact (K.secondRest_of_forall sphere fun i u hu => h1 i u hu.le).symm
    · obtain ⟨i, b, e⟩ := hs.marks_only m h
      cases b
      · obtain ⟨m', h', e', -⟩ := hm.new i false
        refine Or.inl ⟨K.turnedMark U m', ⟨m', h', rfl⟩, ?_⟩
        rw [turnedMark_pt, e']
        exact (congrArg Sum.inr e).trans (K.secondRest_cap sphere i (by
          rw [height_pole]; simp [side])).symm
      · exact Or.inr ⟨i, false, congrArg Sum.inr (e.trans (by rw [halfTurn_pole]; rfl))⟩

variable (K) in
/-- **Surfaces that are cut twice.**  Let `K` be the pieces of a surface `S` that is cut along
circles, with the points `(U i, +)` and `(U' i, +)` at the poles, and let `H` consist of round
spheres with the points `(U' i, -)` and `(U i, -)`.  Then `S ⊔ H` is cut twice. -/
theorem exists_isTwicePieces [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (hs : IsSpheres sphere U U') :
    ∃ (S' : DecoratedSurface C) (K₁ : CutPieces (M := E.surface) f ε S'.surface)
      (K₂ : CutPieces (M := S'.surface) (fun i u => K₁.cap i false (halfTurn u)) ε
        (S.sum H).surface),
      IsTwicePieces K sphere K₁ K₂ ∧ K₁.IsMarked (! ·) (fun i _ => U i) ∧
        K₂.IsMarked (E := S') (! ·) (fun i _ => U' i) := by
  refine ⟨K.middle U, K, K.second hs.oriented hs.injective hs.surjective, ?_, isMarked_middle hm,
    isMarked_second hm hs⟩
  exact
    { rest := fun x hx => K.secondRest_of_forall sphere fun i u hu e =>
        K.rest_ne_cap hx (b := false) (u := u) (by simpa [side] using hu.le) e.symm
      upper := fun i u hu => K.secondRest_of_forall sphere fun j v hv e =>
        Bool.false_ne_true (K.cap_injective j i false true v
          (mem_polarCap_false (hv.trans K.width.1)) u hu e).2.1
      lower := fun i u _ => congrArg Sum.inl (by rw [halfTurn_halfTurn])
      south := fun i u hu => K.secondRest_cap sphere i hu
      north := fun i u _ => congrArg Sum.inr (by rw [halfTurn_halfTurn]) }

end CutPieces

end FurtherTheory.FRSGluing

end
