import Canon.Lemmas.FurtherProofs.ReflectionComparison.CubeSuspension
import Canon.Lemmas.FurtherProofs.ReflectionComparison.IteratedStructure
import Canon.Lemmas.FurtherProofs.ReflectionComparison.PlaneCell
import Canon.Lemmas.FurtherProofs.ReflectionComparison.PlanePoint
import Canon.Lemmas.FurtherProofs.ReflectionComparison.PlaneSquare
import Canon.Lemmas.FurtherProofs.ReflectionComparison.SphereCohomology
import Canon.Lemmas.RelativeCohomology.Pointed
import Canon.Lemmas.Topology.StableSteenrodInvariance

/-!
# The Hopf map is stably not trivial

Let `A` be a sphere spectrum, and let `η : [0, 1]³ → A_2` be the Hopf map, read on the projective
line.  If the class of `η` in `π_1 A` were trivial, an iterated suspension of the complex projective
plane would have a map to a sphere that is a homeomorphism on the suspension of the line.  The
square `Sq²` excludes this.

## Main results

* `FurtherProofs.ReflectionComparison.homotopyGroupOf_hopf_ne_one`.
-/

open AlgebraicTopology Kirby Topology CategoryTheory
open scoped unitInterval

noncomputable section

namespace FurtherProofs.ReflectionComparison

open PointedTopCat (iteratedSuspension)

/-- On the boundary of the cube the Hopf map takes the value `[0 : 1 : 0]`. -/
theorem coneCell_one_of_mem_boundary {t : Fin 3 → I} (ht : t ∈ Cube.boundary (Fin 3)) :
    coneCell (1, t) = middlePoint := by
  refine congrArg ProjectivePlane.mk (Subtype.ext (funext fun i => ?_))
  change coneVec (1, t) i = _
  rw [coneVec, cubeSphere_of_mem_boundary ht]
  fin_cases i <;> simp

section Extension

variable {A : SequentialSpectrum.{0}} {k : ℕ} {J : C(A.space 2, ProjectivePlane)}
  {η : GenLoop (Fin 3) (A.space 2) (A.base 2)}

/-- If a suspension of the Hopf map is homotopic to a constant map, the iterated structure map
extends from the line to the projective plane. -/
theorem exists_extension (hJ : Function.Injective J) (hη : Function.Surjective η)
    (hJη : ∀ t, J (η t) = coneCell (1, t))
    (h : A.bonding 1 2 0 k (Nat.zero_le k) (Quotient.mk _ η) = 1) :
    ∃ N : C((Fin k → I) × ProjectivePlane, A.space (2 + k)),
      (∀ s x, N (s, J x) = iteratedStructMap A 2 k s x) ∧
        ∀ s p, s ∈ Cube.boundary (Fin k) ∨ p = middlePoint → N (s, p) = A.base (2 + k) := by
  obtain ⟨Γ, hΓ, hΓs⟩ := exists_bonding_mk_eq A (a := 1) (b := 2) η k
  have hnull : GenLoop.Homotopic Γ GenLoop.const :=
    Quotient.exact ((hΓ.symm.trans h).trans HomotopyGroup.one_def)
  obtain ⟨H⟩ := hnull.symm
  -- the homotopy on the product of the cube with the cone
  let N : C((Fin k → I) × (I × (Fin 3 → I)), A.space (2 + k)) :=
    ⟨fun z => H (z.2.1, prependCube k z.1 z.2.2), H.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk ((continuous_prependCube k).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩
  have hN0 : ∀ s t, N (s, (0, t)) = A.base (2 + k) := fun s t => H.apply_zero _
  have hN1 : ∀ s t, N (s, (1, t)) = iteratedStructMap A 2 k s (η t) := fun s t =>
    (H.apply_one _).trans (hΓs s t)
  have hNb : ∀ s r t, s ∈ Cube.boundary (Fin k) ∨ t ∈ Cube.boundary (Fin 3) →
      N (s, (r, t)) = A.base (2 + k) := fun s r t hst =>
    H.eq_fst r ((prependCube_mem_boundary_iff k s t).2 hst)
  -- the quotient map to the product of the cube with the plane
  let q : C((Fin k → I) × (I × (Fin 3 → I)), (Fin k → I) × ProjectivePlane) :=
    ⟨Prod.map id coneCell, continuous_id.prodMap continuous_coneCell⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous
    (Function.surjective_id.prodMap surjective_coneCell)
  have hf : Function.FactorsThrough N q := by
    rintro ⟨s, r, t⟩ ⟨s', r', t'⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    obtain ⟨h0, h1⟩ := eq_of_coneCell_eq h
    change r = r' at h0
    subst h0
    by_cases hr0 : r = 0
    · subst hr0
      exact (hN0 s t).trans (hN0 s t').symm
    by_cases hr1 : r = 1
    · subst hr1
      have e : η t = η t' := hJ ((hJη t).trans (h.trans (hJη t').symm))
      exact (hN1 s t).trans ((congrArg (iteratedStructMap A 2 k s) e).trans (hN1 s t').symm)
    rcases eq_of_cubeSphere_eq (h1 hr0 hr1) with ⟨ht, ht'⟩ | e
    · exact (hNb s r t (Or.inr ht)).trans (hNb s r t' (Or.inr ht')).symm
    · exact congrArg (fun x => N (s, (r, x))) e
  have hl : ∀ s r t, hq.lift N hf (s, coneCell (r, t)) = N (s, (r, t)) := fun s r t =>
    DFunLike.congr_fun (hq.lift_comp N hf) (s, (r, t))
  refine ⟨hq.lift N hf, fun s x => ?_, fun s p hsp => ?_⟩
  · obtain ⟨t, rfl⟩ := hη x
    rw [hJη, hl, hN1]
  · rcases hsp with hs | rfl
    · obtain ⟨⟨r, t⟩, rfl⟩ := surjective_coneCell p
      rw [hl, hNb s r t (Or.inl hs)]
    · have ht : (fun _ => 0 : Fin 3 → I) ∈ Cube.boundary (Fin 3) := ⟨0, Or.inl rfl⟩
      rw [← coneCell_one_of_mem_boundary ht, hl, hNb s 1 _ (Or.inr ht)]

/-- The suspension of the second space of a sphere spectrum is the later space: a map that is the
iterated structure map is bijective. -/
theorem bijective_of_cubeSuspend_eq (F : A.FundamentalLoops)
    {E : (iteratedSuspension k).obj (PointedTopCat.of (A.space 2) (A.base 2)) ⟶
      PointedTopCat.of (A.space (2 + k)) (A.base (2 + k))}
    (hE : ∀ s x, E.right.hom (cubeSuspend _ k (s, x)) = iteratedStructMap A 2 k s x) :
    Function.Bijective E.right.hom := by
  constructor
  · intro z z' h
    obtain ⟨⟨s, x⟩, rfl⟩ := surjective_cubeSuspend k z
    obtain ⟨⟨s', x'⟩, rfl⟩ := surjective_cubeSuspend k z'
    obtain ⟨v, rfl⟩ := F.surjective 2 two_pos x
    obtain ⟨v', rfl⟩ := F.surjective 2 two_pos x'
    have h' : F.loop (2 + k) (prependCube k s v) = F.loop (2 + k) (prependCube k s' v') :=
      (loop_prependCube F 2 k s v).trans ((hE s (F.loop 2 v)).symm.trans
        (h.trans ((hE s' (F.loop 2 v')).trans (loop_prependCube F 2 k s' v').symm)))
    have hb : ∀ s v, prependCube k s v ∈ Cube.boundary (Fin (2 + k)) →
        cubeSuspend (PointedTopCat.of (A.space 2) (A.base 2)) k (s, F.loop 2 v) =
          ((iteratedSuspension k).obj _).pt := fun s v hsv => cubeSuspend_eq_pt k s _
      (((prependCube_mem_boundary_iff k s v).1 hsv).imp id fun h => (F.loop 2).2 v h)
    rcases F.eq_of_loop_eq _ _ _ h' with ⟨h1, h2⟩ | h'
    · exact (hb s v h1).trans (hb s' v' h2).symm
    · obtain ⟨rfl, rfl⟩ := prependCube_injective k h'
      rfl
  · intro y
    obtain ⟨u, rfl⟩ := F.surjective (2 + k) (by omega) y
    obtain ⟨s, v, rfl⟩ := exists_prependCube_eq k u
    exact ⟨cubeSuspend _ k (s, F.loop 2 v), (hE _ _).trans (loop_prependCube F 2 k s v).symm⟩

/-- **The Hopf map is stably not trivial.** -/
theorem homotopyGroupOf_hopf_ne_one (F : A.FundamentalLoops) (hJ : Function.Injective J)
    (hη : Function.Surjective η) (hJη : ∀ t, J (η t) = coneCell (1, t)) :
    A.homotopyGroupOf 1 0 (Quotient.mk _ η) ≠ 1 := by
  intro h
  obtain ⟨k, hk, h⟩ := (A.homotopyGroupOf_eq_one_iff 1 0 _).1 h
  obtain ⟨N, hN, hNb⟩ := exists_extension hJ hη hJη h
  obtain ⟨g, hg⟩ := exists_cubeSuspend_eq k (X := .of ProjectivePlane middlePoint)
    (Y := .of (A.space (2 + k)) (A.base (2 + k))) N hNb
  let f : PointedTopCat.of (A.space 2) (A.base 2) ⟶ .of ProjectivePlane middlePoint :=
    Under.homMk (TopCat.ofHom J) (by
      ext ⟨⟩
      have ht : (fun _ => 0 : Fin 3 → I) ∈ Cube.boundary (Fin 3) := ⟨0, Or.inl rfl⟩
      exact (congrArg J (η.2 _ ht)).symm.trans ((hJη _).trans (coneCell_one_of_mem_boundary ht)))
  have hE : ∀ s x, ((iteratedSuspension k).map f ≫ g).right.hom (cubeSuspend _ k (s, x)) =
      iteratedStructMap A 2 k s x := fun s x =>
    (congrArg g.right.hom (map_cubeSuspend f k s x)).trans ((hg s (J x)).trans (hN s x))
  have hbij := bijective_of_cubeSuspend_eq F hE
  have : CompactSpace (PointedTopCat.of (A.space 2) (A.base 2)).right :=
    (F.surjective 2 two_pos).compactSpace (F.loop 2).1.continuous
  have := (surjective_cubeSuspend (X := PointedTopCat.of (A.space 2) (A.base 2)) k).compactSpace
    (cubeSuspend _ k).continuous
  have : T2Space (PointedTopCat.of (A.space (2 + k)) (A.base (2 + k))).right :=
    F.t2Space (2 + k) (by omega)
  -- the generator of the cohomology of the sphere pulls back to a class of the plane
  obtain ⟨l⟩ := nonempty_linearEquiv_relativeCohomology F (n := 2 + k) (ZMod 2) (ZMod 2) (by omega)
  have hs : l.symm 1 ≠ 0 := fun h => one_ne_zero (l.symm.map_eq_zero_iff.1 h)
  let c := relativeCohomology.pointedMap (ZMod 2) (ZMod 2) (2 + k) g.right.hom
    (PointedTopCat.hom_pt g) (l.symm 1)
  have hc : c ≠ 0 := by
    intro h0
    let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      ((iteratedSuspension k).map f ≫ g).right.hom.continuous
    refine hs ((relativeCohomology.bijective_pointedMap_of_homeomorph (ZMod 2) (ZMod 2) (2 + k) e
      (PointedTopCat.hom_pt ((iteratedSuspension k).map f ≫ g))).1 (Eq.trans ?_ (map_zero _).symm))
    refine (relativeCohomology.pointedMap_pointedMap_of_eq (ZMod 2) (ZMod 2) (2 + k) g.right.hom
      ((iteratedSuspension k).map f).right.hom _ (PointedTopCat.hom_pt _) (PointedTopCat.hom_pt g)
      _ (fun _ => rfl) _).symm.trans ?_
    exact (congrArg _ h0).trans (map_zero _)
  have hsq : steenrodSq 2 _ (show 2 + k + 2 = 4 + k by omega) c = 0 := by
    have h0 := subsingleton_relativeCohomology F (n := 2 + k) (ZMod 2) (ZMod 2) (by omega)
      (m := 4 + k) (by omega)
    have h1 := map_steenrodSq 2 (show 2 + k + 2 = 4 + k by omega) g.right.hom
      (mapsTo_singleton_of_eq (PointedTopCat.hom_pt g)) (l.symm 1)
    exact h1.symm.trans ((congrArg _ (h0.elim _ 0)).trans (map_zero _))
  obtain ⟨e, he⟩ := relativeCohomology.exists_linearEquiv_iteratedSuspension (ZMod 2) (ZMod 2)
    (.of ProjectivePlane middlePoint) isWellPointed_projectivePlane k
  have h1 := he 2 _ (isStableOperation_steenrodSq 2) 2 4 (2 + k) (4 + k) rfl rfl rfl (by omega) c
  rw [hsq, map_zero] at h1
  exact steenrodSq_two_projectivePlane_ne_zero middlePoint
    (fun h => hc ((e 2 (2 + k) rfl).map_eq_zero_iff.1 h)) h1.symm

end Extension

end FurtherProofs.ReflectionComparison
