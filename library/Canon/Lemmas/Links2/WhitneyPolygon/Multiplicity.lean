/-
The multiplicity of a class of Whitney polygons is well defined.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding
import Canon.Lemmas.Links2.WhitneyPolygon.MoveVertices
import Canon.Published2.WhitneyPolygon.Index

/-!
# The multiplicity of a class of polygons

At a point off the curves the intersection number of a polygon with the divisor of the point is the
winding of a section along the boundary, which a homotopy through polygons keeps.

## Main results

* `Published2.WhitneyPolygon.homotopicWith_of_mk_eq`: polygons of one class are homotopic through
  polygons.
* `Published2.WhitneyPolygon.isPolygonMultiplicity_unique`: a class has one multiplicity at most.
-/

noncomputable section

open Complex Metric Set

open HeegaardFloer

open FloerAnalysis (HasDiscWinding hasDiscWinding_of_hasMultiplicity)

namespace Published2.WhitneyPolygon

variable {m : ℕ}

/-- Polygons of one class are homotopic through polygons. -/
theorem homotopicWith_of_mk_eq {X : Type*} [TopologicalSpace X] {P : PolygonVertices m}
    {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X}
    {u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y u}}
    (h : (Quot.mk _ u : PolygonClass P T x y) = Quot.mk _ v) :
    ContinuousMap.HomotopicWith u.1 v.1 (IsWhitneyPolygon P T x y) := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab => exact hab
  | refl a => exact ContinuousMap.HomotopicWith.refl a.1 a.2
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every point of the circle lies on a side. -/
theorem exists_mem_side (P : PolygonVertices m) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ j : Fin (m + 1), ∃ t ∈ Icc (P.angle j.succ) (P.angle j.castSucc), z = Complex.exp (t * I) :=
      by
  obtain ⟨t, ht, hzt⟩ := exists_eq_norm_mul_exp (P.angle (Fin.last (m + 1))) z
  rw [hz, ofReal_one, one_mul] at hzt
  have h0 : t ≤ P.angle 0 := by
    have := ht.2
    rw [P.angle_last, sub_add_cancel] at this
    exact this
  by_contra hn
  push Not at hn
  have key : ∀ k : Fin (m + 2), t ≤ P.angle k := by
    intro k
    induction k using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      by_contra hlt
      exact hn j t ⟨(not_le.1 hlt).le, ih⟩ hzt
  exact hn (Fin.last m) t ⟨ht.1, key _⟩ hzt

/-- At a point off the curves a class of polygons has one multiplicity at most, whatever the
representative. -/
theorem isPolygonMultiplicity_unique {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {P : PolygonVertices m} {c : Fin (m + 1) → Fin d →
      Set S}
    {x : Fin m → SymmetricProductSpace S d} {y : SymmetricProductSpace S d} {p : S}
    (hp : ∀ j k, p ∉ c j k) {φ : PolygonClass P (fun j => torus (c j)) x y} {n n' : ℤ}
    (hn : IsPolygonMultiplicity p φ n) (hn' : IsPolygonMultiplicity p φ n') : n = n' := by
  obtain ⟨u, hu, rfl, hun⟩ := hn
  obtain ⟨u', hu', he, hun'⟩ := hn'
  obtain ⟨H⟩ := homotopicWith_of_mk_eq he.symm
  have hq := SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)
  have hfib := SymmetricProductSpace.mk_eq_mk_iff (S := S) (d := d)
  set F : ℝ × ℂ → SymmetricProductSpace S d := fun a =>
    diskExtension (H.toHomotopy.curry (projIcc 0 1 zero_le_one a.1)) a.2 with hF
  have hFeq : ∀ a : ℝ × ℂ, ∀ h : a.2 ∈ closedBall (0 : ℂ) 1,
      F a = H (projIcc 0 1 zero_le_one a.1, ⟨a.2, h⟩) := fun a h => by
    simp only [hF, diskExtension, dif_pos h]
    rfl
  have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict F =
        fun a => H (projIcc 0 1 zero_le_one a.1.1, ⟨a.1.2, a.2.2⟩) from
          funext fun a => hFeq a.1 a.2.2]
    exact H.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, ∀ q,
      SymmetricProductSpace.mk q = F (s, z) → ∀ k, q k ≠ p := by
    intro s _ z hz q hq' k hk
    have hzb : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    rw [hFeq (s, z) hzb] at hq'
    obtain ⟨j, t, ht, hzt⟩ := exists_mem_side P (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨r, hr, hre⟩ := (H.prop (projIcc 0 1 zero_le_one s)).2.2 j t ht ⟨z, hzb⟩ hzt
    obtain ⟨σ, rfl⟩ := (hfib r q).1 (hre.trans hq'.symm)
    exact hp j (σ k) (hk ▸ hr (σ k))
  have h0 : HasDiscWinding SymmetricProductSpace.mk p (fun z => F (0, z)) n :=
    (hasDiscWinding_of_hasMultiplicity hq hfib hun).congr fun z hz => by
      rw [hFeq (0, z) hz, projIcc_left, diskExtension, dif_pos hz]
      exact (H.apply_zero _).symm
  have h1 : HasDiscWinding SymmetricProductSpace.mk p (fun z => F (1, z)) n' :=
    (hasDiscWinding_of_hasMultiplicity hq hfib hun').congr fun z hz => by
      rw [hFeq (1, z) hz, projIcc_right, diskExtension, dif_pos hz]
      exact (H.apply_one _).symm
  exact (h0.of_homotopy hq hfib hFc hoff).unique hq.surjective h1

end Published2.WhitneyPolygon
