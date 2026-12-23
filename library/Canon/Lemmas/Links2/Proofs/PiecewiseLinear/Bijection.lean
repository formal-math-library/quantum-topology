import Canon.Bridge.Proofs.PL.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.Piece
import Canon.StatementNotions.PLHomeo
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# Piecewise linear bijections of polyhedra in two versions

A map that is piecewise affine on `X` and carries `X` bijectively onto `Y` is compared with the
library's piecewise-linear homeomorphisms `PLBlob.PLHomeo X Y`.

## Main results

* `Published2.Links.PiecewiseLinear.exists_plHomeo_iff`: for all sets the homeomorphisms are the
  bijections whose inverse is piecewise affine as well.
* `Published2.Links.PiecewiseLinear.isPiecewiseAffineBijOn_iff_exists_plHomeo`: for a compact
  polyhedron `X` they are all the bijections.
-/

open Set

noncomputable section

namespace Published2.Links.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map of a set is piecewise linear in one version exactly when it is in the other. -/
theorem isPL_iff_isPiecewiseAffineOn {X : Set E} {Y : Set F} {φ : X → Y} {f : E → F}
    (h : ∀ x, (φ x : F) = f x) : PLBlob.IsPL φ ↔ Canon.IsPiecewiseAffineOn f X := by
  have e : (fun x => (φ x : F)) = fun x : X => f x := funext h
  rw [PLBlob.isPL_iff, PL.isPiecewiseAffineOn_iff_forall_isAffineSelectionAt,
    continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  exact and_congr (by rw [Function.comp_def, e]; rfl) (by rw [e])

variable [FiniteDimensional ℝ F]

/-- **The piecewise linear homeomorphisms of two sets.** Two maps restrict to a piecewise-linear
homeomorphism from `X` to `Y` and to its inverse exactly when both are piecewise affine bijections
in the sense of `Canon.IsPiecewiseAffineBijOn` and the second undoes the first. -/
theorem exists_plHomeo_iff {X : Set E} {Y : Set F} (f : E → F) (g : F → E) :
    (∃ e : PLBlob.PLHomeo X Y, (∀ x, (e x : F) = f x) ∧ ∀ y, (e.symm y : E) = g y) ↔
      Canon.IsPiecewiseAffineBijOn f X Y ∧ Canon.IsPiecewiseAffineBijOn g Y X ∧
        LeftInvOn g f X := by
  constructor
  · rintro ⟨e, hf, hg⟩
    have hgf : LeftInvOn g f X := fun x hx => by
      rw [← hf ⟨x, hx⟩, ← hg, e.symm_apply_apply]
    have hfg : LeftInvOn f g Y := fun y hy => by
      rw [← hg ⟨y, hy⟩, ← hf, e.apply_symm_apply]
    have hfm : MapsTo f X Y := fun x hx => hf ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2
    have hgm : MapsTo g Y X := fun y hy => hg ⟨y, hy⟩ ▸ (e.symm ⟨y, hy⟩).2
    exact ⟨⟨(isPL_iff_isPiecewiseAffineOn hf).1 e.isPL, InvOn.bijOn ⟨hgf, hfg⟩ hfm hgm⟩,
      ⟨(isPL_iff_isPiecewiseAffineOn hg).1 e.symm.isPL, InvOn.bijOn ⟨hfg, hgf⟩ hgm hfm⟩, hgf⟩
  · rintro ⟨hf, hg, hgf⟩
    have hfg : LeftInvOn f g Y := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hf.bijOn.surjOn hy
      rw [hgf hx]
    have hfPL := (isPL_iff_isPiecewiseAffineOn (φ := hf.bijOn.mapsTo.restrict f X Y)
      fun _ => rfl).2 hf.isPiecewiseAffineOn
    have hgPL := (isPL_iff_isPiecewiseAffineOn (φ := hg.bijOn.mapsTo.restrict g Y X)
      fun _ => rfl).2 hg.isPiecewiseAffineOn
    exact ⟨⟨⟨⟨hf.bijOn.mapsTo.restrict f X Y, hg.bijOn.mapsTo.restrict g Y X,
      fun x => Subtype.ext (hgf x.2), fun y => Subtype.ext (hfg y.2)⟩, hfPL.continuous,
      hgPL.continuous⟩, hfPL, hgPL⟩, fun _ => rfl, fun _ => rfl⟩

/-- **On compact polyhedra the piecewise linear bijections agree.** Let `X` be the polyhedron of a
finite complex. A map is a piecewise affine bijection from `X` to `Y` exactly when it restricts to a
piecewise-linear homeomorphism from `X` to `Y`. -/
theorem isPiecewiseAffineBijOn_iff_exists_plHomeo {X : Set E} {Y : Set F}
    (hX : Geometry.SimplicialComplex.IsCompactPolyhedron X) (f : E → F) :
    Canon.IsPiecewiseAffineBijOn f X Y ↔ ∃ e : PLBlob.PLHomeo X Y, ∀ x, (e x : F) = f x := by
  constructor
  · intro hf
    have hinv := HandleCalculus.Shadow.isPiecewiseAffineOn_invFunOn hX hf.isPiecewiseAffineOn
      hf.bijOn.injOn
    rw [hf.bijOn.image_eq] at hinv
    have hl := hf.bijOn.invOn_invFunOn
    obtain ⟨e, he, -⟩ := (exists_plHomeo_iff f (Function.invFunOn f X)).2
      ⟨hf, ⟨hinv, hl.symm.bijOn (hf.bijOn.surjOn.mapsTo_invFunOn) hf.bijOn.mapsTo⟩, hl.1⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    refine ⟨(isPL_iff_isPiecewiseAffineOn he).1 e.isPL, fun x hx => he ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2,
      fun x hx x' hx' h => ?_, fun y hy => ⟨_, (e.symm ⟨y, hy⟩).2, ?_⟩⟩
    · rw [← he ⟨x, hx⟩, ← he ⟨x', hx'⟩] at h
      exact congrArg Subtype.val ((EquivLike.injective e) (Subtype.ext h))
    · rw [← he, e.apply_symm_apply]

/-- For a set that is no polyhedron the two notions differ: the projection of an arc of a parabola
to an interval is a piecewise affine bijection, but its inverse is not piecewise affine. -/
theorem exists_isPiecewiseAffineBijOn_not_plHomeo :
    ∃ (X : Set (ℝ × ℝ)) (Y : Set ℝ), Canon.IsPiecewiseAffineBijOn Prod.fst X Y ∧
      ¬∃ e : PLBlob.PLHomeo X Y, ∀ x, (e x : ℝ) = (x : ℝ × ℝ).1 := by
  refine ⟨(fun t => (t, t ^ 2)) '' Icc (0 : ℝ) 1, Icc 0 1,
    .of_affine (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht
  · rintro _ ⟨t, -, rfl⟩ _ ⟨t', -, rfl⟩ h
    obtain rfl : t = t' := h
    rfl
  · exact fun t ht => ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨e, he⟩
    have hval : ∀ y, (e.symm y : ℝ × ℝ) = ((y : ℝ), (y : ℝ) ^ 2) := fun y => by
      obtain ⟨t, -, ht⟩ := (e.symm y).2
      have h1 := he (e.symm y)
      rw [e.apply_symm_apply, ← ht] at h1
      rw [← ht, h1]
    obtain ⟨A, hA, hsel⟩ := ((isPL_iff_isPiecewiseAffineOn (f := fun y => (y, y ^ 2))
      hval).1 e.symm.isPL).exists_finite_selection isCompact_Icc
    have hfin : ∀ a : ℝ →ᴬ[ℝ] ℝ × ℝ, {y : ℝ | (y, y ^ 2) = a y}.Finite := fun a => by
      obtain h | ⟨z, hz⟩ := {y : ℝ | (y, y ^ 2) = a y}.eq_empty_or_nonempty
      · exact h ▸ finite_empty
      refine (toFinite {z, (a.contLinear 1).2 - z}).subset fun y hy => ?_
      have hlin : a y - a z = (y - z) • a.contLinear 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
        exact (a.toAffineMap.linearMap_vsub y z).symm
      have h2 := congrArg Prod.snd hlin
      rw [← show _ = a y from hy, ← show _ = a z from hz] at h2
      have h3 : (y - z) * (y + z - (a.contLinear 1).2) = 0 := by
        simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2
        linear_combination h2
      rcases mul_eq_zero.1 h3 with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (mem_singleton_iff.2 (by linarith))
    refine Icc_infinite (zero_lt_one (α := ℝ))
      ((hA.biUnion fun a _ => hfin a).subset fun y hy => ?_)
    obtain ⟨a, ha, hya⟩ := hsel y hy
    exact mem_biUnion ha hya

end Published2.Links.PiecewiseLinear
