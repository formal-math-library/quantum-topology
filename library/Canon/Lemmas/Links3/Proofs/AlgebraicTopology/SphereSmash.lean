import Canon.AlgebraicTopology.StableHomotopy.Smash
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange.SphereLevels
import Canon.Lemmas.FurtherTheory.StolzTeichner.SuspensionLevels
import Canon.Lemmas.HomotopyGroup.SphereGroup

/-!
# The smash product of a spectrum with a sphere

`CobordismProgram.sphereSmash` collapses the boundary of a cube.  It is the smash product
`SequentialSpectrum.smash` with the round sphere, pointed at the north pole.

## Main results

* `Published3.Links.SphereSmash.exists_iso_smash_sphere`: the isomorphism of spectra, on points.
-/

open CategoryTheory CobordismProgram Metric SphereCollapse Topology
open scoped unitInterval

noncomputable section

namespace Published3.Links.SphereSmash

variable {m : ℕ}

/-- Only the boundary of the cube collapses to the north pole. -/
theorem collapse_eq_northPole_iff {u : Fin m → I} :
    collapse m u = northPole m ↔ u ∈ Cube.boundary (Fin m) := by
  refine ⟨fun h => (norm_centre_eq_one_iff u).1 ?_, collapse_of_mem_boundary⟩
  have h₀ : sph (centre u) 0 = 1 :=
    (congrArg (· 0) (congrArg Subtype.val h)).trans (by simp [northPole])
  have h₁ : _ = ∑ i, centre u i ^ 2 - (1 - ‖centre u‖) ^ 2 :=
    (inv_mul_eq_one₀ (denom_pos (centre u)).ne').1 h₀
  nlinarith

/-- The points of the sphere other than the north pole come from the cube. -/
theorem exists_collapse_eq {y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hy : y ≠ northPole m) : ∃ u, collapse m u = y := by
  have hn (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : ‖z.1‖ = 1 :=
    mem_sphere_zero_iff_norm.1 z.2
  obtain ⟨w, hw, hwy⟩ := exists_sph_eq y.1 (hn y) fun h => hy <| Subtype.ext <|
    (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (hn y) (hn (northPole m))).1 <| by
      simp [northPole, EuclideanSpace.inner_single_right, h]
  obtain ⟨u, rfl⟩ := exists_centre_eq hw.le
  exact ⟨u, Subtype.ext hwy⟩

/-- Two points with the same class in the smash product are equal or both lie in the wedge. -/
private theorem eq_or_of_smashMk_eq {E : SequentialSpectrum.{0}} {Z : Type} [TopologicalSpace Z]
    {z₀ : Z} {n : ℕ} {p q : E.space n × Z} (h : E.smashMk Z z₀ n p = E.smashMk Z z₀ n q) :
    p = q ∨ E.IsCollapsed Z {z₀} n p ∧ E.IsCollapsed Z {z₀} n q := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel _ _ h => exact .inr h
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ _ _ _ ih ih' =>
    rcases ih with rfl | ih
    · exact ih'
    · exact .inr (ih'.elim (fun e => e ▸ ih) fun i => ⟨ih.1, i.2⟩)

variable (m) (E : SequentialSpectrum.{0})

/-- The map of the smash products given by the collapse map. -/
def toSmash : sphereSmash E m ⟶
    E.smash (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (northPole m) where
  app n := ⟨Quot.map (fun p => (p.1, collapse m p.2)) fun p q h =>
      have key (r : E.space n × (Fin m → I)) (hr : E.IsCollapsed _ (Cube.boundary (Fin m)) n r) :
          E.IsCollapsed _ {northPole m} n (r.1, collapse m r.2) :=
        hr.imp_right collapse_of_mem_boundary
      ⟨key p h.1, key q h.2⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk ((collapse m).1.continuous.comp continuous_snd)))⟩
  app_base _ := E.smashSpace_eq_base (northPole m) (Or.inl rfl)
  app_structMap _ _ := Quot.ind fun _ => rfl

/-- The comparison of the smash products is a homeomorphism at every level. -/
theorem isHomeomorph_toSmash (n : ℕ) : IsHomeomorph ((toSmash m E).app n) := by
  let c : (Fin m → I) ⊕ Unit → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    Sum.elim (collapse m) fun _ => northPole m
  have hc : Continuous c := (collapse m).1.continuous.sumElim continuous_const
  have hs : Function.Surjective c := fun y => by
    by_cases h : y = northPole m
    · exact ⟨.inr (), h.symm⟩
    · exact (exists_collapse_eq h).imp' .inl fun _ => id
  have hq : IsQuotientMap (E.smashMk _ (northPole m) n ∘ Prod.map id c) :=
    isQuotientMap_quot_mk.comp
      ((isProperMap_id.prodMap hc.isProperMap).isClosedMap.isQuotientMap
        (continuous_id.prodMap hc) (Function.surjective_id.prodMap hs))
  let q : E.space n × ((Fin m → I) ⊕ Unit) → (sphereSmash E m).space n :=
    Sum.elim (fun p => sphereMk E m n p.1 p.2) (fun _ => (sphereSmash E m).base n) ∘
      Homeomorph.prodSumDistrib
  have hqc : Continuous q := ((sphereLevels.continuous_sphereMk E m n).sumElim
    continuous_const).comp (Homeomorph.continuous _)
  have h : (toSmash m E).app n ∘ q = E.smashMk _ (northPole m) n ∘ Prod.map id c := by
    ext ⟨x, u | _⟩
    · rfl
    · exact Quot.sound (b := (x, northPole m)) ⟨Or.inl rfl, Or.inr rfl⟩
  refine FurtherTheory.isHomeomorph_of_isQuotientMap (.of_comp hqc (map_continuous _) (h ▸ hq)) ?_
  rintro ⟨x, u⟩ ⟨y, v⟩ hxy
  rcases eq_or_of_smashMk_eq (p := (x, collapse m u)) (q := (y, collapse m v)) hxy with e | ⟨h, h'⟩
  · obtain ⟨rfl, huv⟩ := Prod.mk_inj.1 e
    rcases eq_of_collapse_eq huv with ⟨hu, hv⟩ | rfl
    · exact Quot.sound ⟨Or.inr hu, Or.inr hv⟩
    · rfl
  · exact Quot.sound ⟨h.imp_right collapse_eq_northPole_iff.1,
      h'.imp_right collapse_eq_northPole_iff.1⟩

/-- **The smash product with the collapsed cube is the smash product with the sphere**: the
spectrum `sphereSmash E m` is isomorphic to the smash product of `E` with the unit sphere of
`ℝ^(m+1)`, by the map that collapses the boundary of the cube to the north pole. -/
theorem exists_iso_smash_sphere :
    ∃ e : sphereSmash E m ≅
        E.smash (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (northPole m),
      ∀ n x u, e.hom.app n (sphereMk E m n x u) = E.smashMk _ (northPole m) n (x, collapse m u) :=
  have := FurtherTheory.isIso_of_isHomeomorph (toSmash m E) (isHomeomorph_toSmash m E)
  ⟨asIso (toSmash m E), fun _ _ _ => rfl⟩

end Published3.Links.SphereSmash
