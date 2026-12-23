/-
Cube complexes from differentials on generators with positions.
-/
import Canon.Lemmas.FloerAnalysis.ALG.CubeComplex
import Canon.Published2.KhovanovCube

/-!
# Cube complexes from generators with positions

In the proofs a complex filtered by a cube is a differential on a vector space with a basis whose
elements have positions in an ordered set; the differential does not lower positions.  A convex copy
of the cube `{0, 1}ⁿ` in this ordered set gives a cubically filtered complex in the official sense.
The homologies of its vertices, the maps along its edges and its total homology are those that the
proofs use.

## Main definitions

* `Published2.Links.KhovanovCube.ofPositions`: the cubically filtered complex.
* `Published2.Links.KhovanovCube.ofPositionsHomologyEquiv`: its homology.
-/

open FloerAnalysis FloerAnalysis.CubeComplex HeegaardFloer

namespace Published2.Links.KhovanovCube

variable {X P : Type} {n : ℕ} {pos : X → P}

section Sum

variable {e : (Fin n → Bool) → P} (he : Function.Injective e)

include he in
/-- The value of a sum of parts at a position of the cube. -/
theorem sum_extend_apply (a : ∀ I, {x // pos x ∈ ({e I} : Set P)} →₀ ZMod 2) {x : X}
    {I : Fin n → Bool} (hx : pos x = e I) :
    (∑ J, extend pos {e J} (a J)) x = a I ⟨x, hx⟩ := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single I]
  · exact Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective (a I) ⟨x, hx⟩
  · exact fun J _ hJ => extend_apply_of_notMem _ fun h => hJ (he (h.symm.trans hx))
  · exact fun h => absurd (Finset.mem_univ I) h

/-- A sum of parts vanishes off the cube. -/
theorem sum_extend_apply_of_notMem (a : ∀ I, {x // pos x ∈ ({e I} : Set P)} →₀ ZMod 2) {x : X}
    (hx : pos x ∉ Set.range e) : (∑ J, extend pos {e J} (a J)) x = 0 := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun J _ => extend_apply_of_notMem _ fun h => hx ⟨J, h.symm⟩

end Sum

variable [PartialOrder P] {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y) (hd : d ∘ₗ d = 0)
  (e : (Fin n → Bool) ↪o P) (hconv : (Set.range e).OrdConnected)

/-- The cubically filtered complex of a differential on generators with positions, for a convex copy
of the cube among the positions. -/
noncomputable def ofPositions : KhovanovCube.CubeComplex.{0, 0} (ZMod 2) n where
  X I := {x // pos x ∈ ({e I} : Set P)} →₀ ZMod 2
  d I J := component pos d {e I} {e J}
  d_eq_zero I J h := LinearMap.ext fun u => Finsupp.ext fun y =>
    apply_eq_zero hmono fun x hx => extend_apply_of_notMem u fun hxI => h <| by
      rw [← e.le_iff_le, ← Set.mem_singleton_iff.1 hxI, ← Set.mem_singleton_iff.1 y.2]
      exact hx
  sum_d_comp_d I K := LinearMap.ext fun u => Finsupp.ext fun z => by
    have h : d (∑ J, extend pos {e J} (restrict pos {e J} (d (extend pos {e I} u)))) z.1 =
        d (d (extend pos {e I} u)) z.1 := by
      refine apply_congr hmono fun y hy => ?_
      by_cases hy' : pos y ∈ Set.range e
      · obtain ⟨J, hJ⟩ := hy'
        exact sum_extend_apply e.injective _ hJ.symm
      · rw [sum_extend_apply_of_notMem _ hy']
        refine (apply_eq_zero hmono fun x hx => extend_apply_of_notMem u fun hxI => hy' ?_).symm
        exact hconv.out ⟨I, (Set.mem_singleton_iff.1 hxI).symm⟩
          ⟨K, (Set.mem_singleton_iff.1 z.2).symm⟩ ⟨hx, hy⟩
    rw [map_sum, Finsupp.finsetSum_apply] at h
    rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
    exact h.trans (DFunLike.congr_fun (LinearMap.congr_fun hd (extend pos {e I} u)) z.1)

/-- The elements at the positions of the cube are the families of elements at its vertices. -/
noncomputable def splitEquiv : ({x // pos x ∈ Set.range e} →₀ ZMod 2) ≃ₗ[ZMod 2]
    ∀ I, {x // pos x ∈ ({e I} : Set P)} →₀ ZMod 2 where
  toFun u I := restrict pos {e I} (extend pos (Set.range e) u)
  map_add' u v := funext fun I => by simp only [map_add, Pi.add_apply]
  map_smul' r u := funext fun I => by simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
  invFun a := restrict pos (Set.range e) (∑ I, extend pos {e I} (a I))
  left_inv u := Finsupp.ext fun x => by
    obtain ⟨x, I, hI⟩ := x
    exact (sum_extend_apply e.injective _ hI.symm).trans (Finsupp.mapDomain_apply
      (f := Subtype.val) Subtype.val_injective u ⟨x, I, hI⟩)
  right_inv a := funext fun I => Finsupp.ext fun x => by
    have hx : pos x.1 ∈ Set.range e := ⟨I, (Set.mem_singleton_iff.1 x.2).symm⟩
    exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
      (restrict pos (Set.range e) (∑ I, extend pos {e I} (a I))) ⟨x.1, hx⟩).trans
        (sum_extend_apply e.injective a (Set.mem_singleton_iff.1 x.2))

/-- The differential of the cubically filtered complex is that of the elements at the positions of
the cube. -/
theorem splitEquiv_comm : (splitEquiv e).toLinearMap ∘ₗ part pos d (Set.range e) =
    (ofPositions hmono hd e hconv).differential ∘ₗ (splitEquiv (pos := pos) e).toLinearMap := by
  refine LinearMap.ext fun u => funext fun J => Finsupp.ext fun y => ?_
  have hy : pos y.1 ∈ Set.range e := ⟨J, (Set.mem_singleton_iff.1 y.2).symm⟩
  have h1 : (splitEquiv e (part pos d (Set.range e) u) J) y = d (extend pos (Set.range e) u) y.1 :=
    Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
      (part pos d (Set.range e) u) ⟨y.1, hy⟩
  have h2 : (ofPositions hmono hd e hconv).differential (splitEquiv e u) J =
      (∑ I, component pos d {e I} {e J} (splitEquiv e u I) :
        {x // pos x ∈ ({e J} : Set P)} →₀ ZMod 2) := LinearMap.sum_apply _ _ _
  have h3 : ∑ I, extend pos {e I} (splitEquiv e u I) = extend pos (Set.range e) u := by
    refine Finsupp.ext fun x => ?_
    by_cases hx : pos x ∈ Set.range e
    · obtain ⟨I, hI⟩ := hx
      exact sum_extend_apply e.injective _ hI.symm
    · rw [sum_extend_apply_of_notMem _ hx, extend_apply_of_notMem _ hx]
  have h4 : d (extend pos (Set.range e) u) y.1 =
      (∑ I, component pos d {e I} {e J} (splitEquiv e u I)) y := by
    rw [← h3, map_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    rfl
  exact (h1.trans h4).trans
    (congrArg (fun t : {x // pos x ∈ ({e J} : Set P)} →₀ ZMod 2 => t y) h2.symm)

/-- The homology of the cubically filtered complex is that of the elements at the positions of the
cube. -/
noncomputable def ofPositionsHomologyEquiv :
    differentialHomology (part pos d (Set.range e)) ≃ₗ[ZMod 2]
      (ofPositions hmono hd e hconv).Homology :=
  homologyEquivOfEquiv (splitEquiv e) (splitEquiv_comm hmono hd e hconv)

end Published2.Links.KhovanovCube
