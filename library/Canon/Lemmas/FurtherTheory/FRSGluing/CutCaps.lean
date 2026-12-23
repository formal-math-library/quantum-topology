/-
The hemispheres of a surface that is cut twice as pairs of caps.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcPairs
import Canon.Lemmas.FurtherTheory.FRSGluing.TwiceCut
import Canon.Lemmas.Manifold.Orientation.Sphere.Basic

/-!
# The hemispheres of a cut surface are pairs of caps

When a decorated surface is cut twice along circles, the surface that is left has an upper and a
lower hemisphere for each circle, with points of sign `+` at the poles.  These hemispheres are the
pairs of caps of a gluing cobordism back to the old surface.

## Main definitions

* `FurtherTheory.FRSGluing.CutPieces.arcPairs`: the hemispheres of a cut surface as pairs of caps.
* `FurtherTheory.FRSGluing.TwiceCut.arcPairs`: those of a surface that is cut twice.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

/-- A point of a hemisphere, projected to the sphere, lies in the polar cap. -/
theorem ofSpace_mem_polarCap {ε : ℝ} (hε : 0 < ε) {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ hemisphere b) : ofSpace p ∈ polarCap ε b := by
  refine mem_polarCap_of_nonneg hε ?_
  rw [height, spacePoint_ofSpace_of_sqLength hp.1]
  exact hp.2

/-- A tangent vector moved along an equality of points has the same coordinates. -/
theorem transport_vec {M : ClosedOrientedManifold 2} {x y : M.carrier} (h : x = y)
    (v : TangentSpace (𝓡 2) x) :
    ((h ▸ v : TangentSpace (𝓡 2) y) : EuclideanSpace ℝ (Fin 2)) = v := by
  subst h
  rfl

open Module in
/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) (h : finrank ℝ E = finrank ℝ E')
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    ∃ c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x)), c.orientation = o'.toFun (f x) ∧
      ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b
  let A₀ : E ≃ₗ[ℝ] E' := A
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A₀ b₀.orientation) =
        ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  refine ⟨(b₀.map A₀).reindex (finCongr A₀.finrank_eq), ?_, fun i => ?_⟩
  · refine key.symm.trans ?_
    rw [← hb] at hAo
    exact hAo
  · have h1 : ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)) (Fin.cast h i) = A₀ (b₀ i) := by
      rw [Basis.reindex_apply, Basis.map_apply]
      rfl
    exact ((hA _).symm.trans rfl).trans h1.symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}

/-- The hemispheres of a cut surface, with points of sign `+` at the poles, as pairs of caps. -/
@[simps num cap colour coupon]
def CutPieces.arcPairs (K : CutPieces (M := E.surface) f ε S.surface) {colour : ι → Bool → C}
    (hK : CutPieces.IsMarked (E := E) K (fun _ => false) colour) {n : ℕ} (σ : ι ≃ Fin n)
    (coupon : ∀ i, (colour i false)ᘁ ⟶ colour i true) : ArcPairs S where
  num := n
  cap j b p := K.cap (σ.symm j) b (ofSpace p)
  colour j := colour (σ.symm j)
  coupon j := coupon (σ.symm j)
  contMDiffOn_cap j b := by
    refine ⟨{p | 0 < sqLength p} ∩ ofSpace ⁻¹' polarCap ε b, ?_, fun p hp =>
      ⟨lt_of_lt_of_eq one_pos hp.1.symm, ofSpace_mem_polarCap K.width.1 hp⟩, fun p hp => ?_⟩
    · exact ContinuousOn.isOpen_inter_preimage (fun p hp =>
        (contMDiffAt_ofSpace hp).continuousAt.continuousWithinAt) isOpen_sqLength_pos
        (CutPieces.isOpen_polarCap ε b)
    · exact ((K.cap_oriented _ b _ hp.2).1.comp p (contMDiffAt_ofSpace hp.1)).contMDiffWithinAt
  cap_injective i j b c p q hp hq h := by
    obtain ⟨h1, rfl, h2⟩ := K.cap_injective _ _ b c _ (ofSpace_mem_polarCap K.width.1 hp) _
      (ofSpace_mem_polarCap K.width.1 hq) h
    refine ⟨σ.symm.injective h1, rfl, ?_⟩
    rw [← spacePoint_ofSpace_of_sqLength hp.1, h2, spacePoint_ofSpace_of_sqLength hq.1]
  cap_positive i b p hp v w _ _ h := by
    have hp0 : 0 < sqLength p := lt_of_lt_of_eq one_pos hp.1.symm
    obtain ⟨hn, β, hβ, ho⟩ := positive_basis_ofSpace hp0 h
    have hc := K.cap_oriented (σ.symm i) b _ (ofSpace_mem_polarCap K.width.1 hp)
    obtain ⟨γ, hγ, hβγ⟩ := exists_basis_of_preservesAt hc.2 rfl β ho
    have hd : ∀ x, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (fun p => K.cap (σ.symm i) b (ofSpace p)) p x =
        mfderiv (𝓡 2) (𝓡 2) (K.cap (σ.symm i) b) (ofSpace p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p x) := fun x =>
      mfderiv_comp_apply p (g := K.cap (σ.symm i) b) (f := ofSpace)
        (hc.1.mdifferentiableAt (by simp)) ((contMDiffAt_ofSpace hp0).mdifferentiableAt (by simp)) x
    refine ⟨hn, γ, fun j => (hβγ j).symm.trans ?_, hγ⟩
    rw [hβ]
    generalize Fin.cast hn j = k
    fin_cases k
    exacts [(hd v).symm, (hd w).symm]
  mark i b := by
    obtain ⟨m, hm, hp, hs, hc, a, ha, hv⟩ := hK.new (σ.symm i) b
    exact ⟨m, hp, hm, hs, hc, a, ha, (transport_vec hp m.vec).trans hv⟩
  mark_unique i b p hp m hm h := by
    have hp' := ofSpace_mem_polarCap K.width.1 hp
    rcases hK.only m hm with ⟨m', hm', e⟩ | ⟨j, c, e⟩
    · have hu : 0 ≤ side b * height (ofSpace p) := by
        rw [height, spacePoint_ofSpace_of_sqLength hp.1]
        exact hp.2
      exact absurd (e.symm.trans h) (K.rest_ne_cap (hK.notMem m' hm') hu)
    · obtain ⟨-, rfl, e'⟩ := K.cap_injective _ _ b c _ hp' _ (pole_mem_polarCap K.width.1 c)
        (h.symm.trans e)
      rw [← spacePoint_ofSpace_of_sqLength hp.1, e', spacePoint_ofSpace_of_sqLength (sqLength_pole b)]

variable {U U' : ι → C}

/-- The hemispheres of a surface that is cut twice as pairs of caps: those of one circle form a
pair, with the given morphism on its coupon. -/
def TwiceCut.arcPairs (T : TwiceCut E f ε U U' S H) {n : ℕ} (σ : ι ≃ Fin n)
    (coupon : ∀ i, (U' i)ᘁ ⟶ U i) : ArcPairs S :=
  T.pieces.arcPairs T.isMarked σ coupon

end FurtherTheory.FRSGluing

end
