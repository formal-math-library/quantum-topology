/-
The meridian classes of two triangulations of a knot exterior.
-/
import Canon.Lemmas.FurtherProofs.StokesIntegrality.MeridianLoops
import Canon.Lemmas.SpineCalculus.Peripheral.Torus

/-!
# The meridian class does not depend on the triangulation

The meridian loops of two triangulations of a knot exterior run along the same curve of the boundary
torus, up to isotopy and orientation, so their classes are images of each other up to sign.

## Main result

* `FurtherNotions.RotatedIndex.isImageClass_loopClass`: the classes of two meridian loops agree up to
  sign.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Set Topology
open SpineCalculus FurtherProofs.StokesIntegrality
open scoped unitInterval Manifold

namespace FurtherNotions.RotatedIndex

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (N : Knot.Tube K)

/-- A meridian loop moves by one period around the knot, in either sense, and not along it. -/
theorem displacementVec_loopClass {T : GluedTetrahedra ↥N.exterior} (hT : T.IsTorusCusped)
    {S : Set ↥N.exterior} (hS : T.truncationSurface = S) {ℓ : Fin 1 × Bool → C(S, Circle)}
    (hℓ : IsTorusCoordinates (fun _ : Fin 1 => boundaryMap N) ℓ) {L : T.CuspLoop}
    (hL : N.IsMeridianLoop T L) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ displacementVec ℓ (fluxClass hT.1 hS (loopClass L)) =
      fun k => if k.2 then 0 else (ε : ℝ) := by
  subst hS
  obtain ⟨x, γ, hγ, hw⟩ := hL
  have key : ∀ p : ℤ, N.HasWinding (γ.map continuous_subtype_val) p 0 →
      displacementVec ℓ (fluxClass hT.1 rfl (loopClass L)) =
        fun k => if k.2 then 0 else (p : ℝ) := by
    rintro p ⟨a, b, ha, hb, hab⟩
    have hpath : ∀ s, γ s = boundaryMap N (Circle.exp (b s), Circle.exp (a s)) := fun s => by
      refine Subtype.ext ((hab s).trans ?_)
      show _ = N.solidTorusMap 0 (_, Circle.exp (a s))
      rw [N.solidTorusMap_exp]
      rfl
    funext ⟨i, c⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h := displacementOn_loopClass hT.1 (ℓ (0, c)) hγ (if c then a else b) fun s hs => by
      have : (⟨γ s, hs⟩ : T.truncationSurface) =
          ⟨_, hℓ.mem 0 (Circle.exp (b s), Circle.exp (a s))⟩ := Subtype.ext (hpath s)
      rw [this, hℓ.apply_self]
      cases c <;> rfl
    refine h.trans ?_
    cases c
    · simp [hb, Real.pi_ne_zero]
    · simp [ha]
  exact hw.elim (fun h => ⟨1, .inl rfl, key 1 h⟩) fun h => ⟨-1, .inr rfl, key (-1) h⟩

/-- **The meridian class does not depend on the triangulation:** the classes of the meridian loops
of two triangulations of a knot exterior are one class of its boundary torus, up to sign. -/
theorem isImageClass_loopClass {T T' : GluedTetrahedra ↥N.exterior} (hT : T.IsTorusCusped)
    (hT' : T'.IsTorusCusped) {L : T.CuspLoop} {L' : T'.CuspLoop} (hL : N.IsMeridianLoop T L)
    (hL' : N.IsMeridianLoop T' L') :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      T.IsImageClass (Homeomorph.refl _) T' (loopClass L) (ε • loopClass L') := by
  have he : ∀ i : Fin 1, IsEmbedding ((fun _ : Fin 1 => boundaryMap N) i) :=
    fun _ => isEmbedding_boundaryMap N
  have hd : Pairwise (Function.onFun Disjoint fun i : Fin 1 => range
      ((fun _ : Fin 1 => boundaryMap N) i)) := fun i j hij => absurd (Subsingleton.elim i j) hij
  have hS := (range_boundaryMap N hT).symm
  have hS' := (range_boundaryMap N hT').symm
  have hu : ⋃ i : Fin 1, range ((fun _ : Fin 1 => boundaryMap N) i) = range (boundaryMap N) :=
    iUnion_const _
  obtain ⟨ℓ, hℓ⟩ := exists_isTorusCoordinates he hd hu
  obtain ⟨x', hx', -⟩ := existsUnique_isImageClass_refl hT.1 hT' hS hS' he hd hu (loopClass L)
  obtain ⟨ε, hε, h⟩ := displacementVec_loopClass N hT hS hℓ hL
  obtain ⟨ε', hε', h'⟩ := displacementVec_loopClass N hT' hS' hℓ hL'
  refine ⟨ε * ε', ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
  · convert hx'
    refine displacementVec_fluxClass_injective hT' hS' he hu hℓ ?_
    simp only
    rw [map_zsmul, map_zsmul, h', (isImageClass_iff hT.1 hS hT'.1 hS' _ _).1 hx', h]
    funext k
    rcases hε' with rfl | rfl <;> by_cases hk : k.2 <;> simp [hk]

end FurtherNotions.RotatedIndex

end
