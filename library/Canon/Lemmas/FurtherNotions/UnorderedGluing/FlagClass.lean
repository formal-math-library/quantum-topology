/-
The class of the subdivided lifts at the points of the manifold.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.PointClass
import Canon.Lemmas.FurtherNotions.UnorderedGluing.FlagCycle
import Canon.Lemmas.FurtherNotions.UnorderedGluing.StandardClass

/-!
# The class of the subdivided lifts

If the lifts of the tetrahedra of an ideal triangulation reverse the orientation, the cycle of the
subdivided lifts has minus the standard class at every point of the manifold.

## Main results

* `FurtherNotions.UnorderedGluing.IsCompleted.relativeClass_flag`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Finsupp Hyperbolic Hyperbolic.CompleteStructure DecoratedSimplex
  TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
open scoped MatrixGroups OnePoint

namespace FurtherNotions.UnorderedGluing

/-- The class of a chain at a point that only one of its simplices meets, in an interior point. -/
theorem relativeClass_sum_eq {Y ι : Type} [TopologicalSpace Y] [Fintype ι] {σ : ι → C(Splx 3, Y)}
    {ε : ι → ℤ} {y : Y} {j₀ : ι} (hσ : ∀ j x, σ j x = y → j = j₀ ∧ ∀ i, x i ≠ 0) :
    relativeClass ({y}ᶜ : Set Y) (∑ j, single (σ j) (ε j)) =
      relativeClass ({y}ᶜ : Set Y) (single (σ j₀) (ε j₀)) := by
  classical
  have hbd : ∀ j k, ∀ τ ∈ (sbdry Y 2 (single (σ j) k)).support, range τ ⊆ ({y}ᶜ : Set Y) := by
    intro j k τ hτ
    rw [← smul_single_one, map_smul, sbdry_single] at hτ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1
      (Finsupp.support_finsetSum (Finsupp.support_smul hτ))
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hi))
    rintro _ ⟨z, rfl⟩ he
    exact (hσ j _ (mem_singleton_iff.1 he)).2 i (face_apply_self i z)
  have hsum : ∀ s : Finset ι, ∀ τ ∈ (sbdry Y 2 (∑ j ∈ s, single (σ j) (ε j))).support,
      range τ ⊆ ({y}ᶜ : Set Y) := fun s τ hτ => by
    rw [map_sum] at hτ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    exact hbd i _ τ hi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), relativeClass_add _ _ (hbd j₀ _) (hsum _),
    add_eq_left]
  refine (relativeClass_eq_zero_iff _ (hsum _)).2 ⟨0, _, by rw [map_zero, zero_add],
    fun τ hτ => ?_⟩
  obtain ⟨i, hi, hiτ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hiτ)
  rintro _ ⟨z, rfl⟩ he
  exact Finset.ne_of_mem_erase hi (hσ i z (mem_singleton_iff.1 he)).1

/-- No weight of a point of the open tetrahedron is one. -/
theorem simplexRetract_ne_one {w : E3} (hw : w ∈ openSimplex) (a : Fin 4) :
    simplexRetract w a ≠ 1 := fun h => by
  obtain ⟨b, hb⟩ := exists_ne a
  have := simplexRetract_pos' hw b
  rw [eq_vertex_of_eq_one h, stdSimplex.vertex_coe, Pi.single_eq_of_ne hb] at this
  exact this.false

open Classical in
/-- A lift of an open tetrahedron in coordinates, as a map of three-space. -/
def liftCoord (f : OpenTruncated → Hyperbolic.UpperHalfSpace) (w : E3) : E3 :=
  if hw : w ∈ openSimplex then
    (f (toOpen (simplexRetract w) (simplexRetract_ne_one hw))).coordinates
  else w

/-- Its value in the open tetrahedron. -/
theorem liftCoord_apply (f : OpenTruncated → Hyperbolic.UpperHalfSpace) {w : E3}
    (hw : w ∈ openSimplex) :
    liftCoord f w = (f (toOpen (simplexRetract w) (simplexRetract_ne_one hw))).coordinates :=
  dif_pos hw

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
  {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} {q : T.Tet → Fin 4 → OnePoint ℂ}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a b} {p : T.Tet → Fin 4 → S.Cusp}
  {L : letI := cuspAction hΓ; T.Tet → C(Splx 3, (h.ballSystem hΓ).Hat)}

/-- An interior point of a lift lies over no point of another one. -/
theorem IsCompleted.eq_of_hatProj_eq (hC : IsCompleted hΓ h str p L) (hL : IsLifted hI S str q)
    {t t' : T.Tet} {x y : Splx 3} (hy : ∀ a, y a ≠ 0)
    (e : h.hatProj hΓ (L t x) = h.hatProj hΓ (L t' y)) : t = t' ∧ x = y := by
  have hy1 : ∀ a, y a ≠ 1 := fun a ha => by
    obtain ⟨b, hb⟩ := exists_ne a
    have := hy b
    rw [eq_vertex_of_eq_one ha, stdSimplex.vertex_coe, Pi.single_eq_of_ne hb] at this
    exact this rfl
  rw [hC.of_ne t' y hy1] at e
  obtain ⟨γ, hγ, hγe⟩ := exists_ofPoint_eq_of_mk_eq e.symm
  have hx1 : ∀ a, x a ≠ 1 := fun a ha => by
    rw [eq_vertex_of_eq_one ha, hC.vertex] at hγe
    exact Sum.inl_ne_inr hγe
  rw [hC.of_ne t x hx1] at hγe
  have hγ' : γ (str t' (toOpen y hy1)) = str t (toOpen x hx1) := Sum.inl_injective hγe
  have he : interiorPoint hI t' (toOpen y hy1) = interiorPoint hI t (toOpen x hx1) := by
    rw [← hL.proj, ← hL.proj, ← hγ', S.proj_apply_of_mem hγ]
  obtain ⟨rfl, hxy⟩ := eq_of_interiorPoint_eq hI (fun a => toOpen_pos hy1 (hy a)) he
  exact ⟨rfl, (toOpen_injective hy1 hx1 hxy).symm⟩

/-- **The class of the subdivided lifts** when the lifts reverse the orientation. -/
theorem IsCompleted.relativeClass_flag (hC : IsCompleted hΓ h str p L) (hL : IsLifted hI S str q)
    (hdeg : ∀ t, ∀ u ∈ openSimplex, Carries stdClass (-stdClass) (liftCoord (str t)) u) {c : ℤ}
    (hc : ∀ u ∈ openSimplex, simplexClass u = c • stdClass u)
    {ν : ClassFamily 3 (CuspCompactification S.Γ)}
    (hν : ∀ p : Hyperbolic.UpperHalfSpace,
      Carries stdClass ν (AdmissibleData.projCoord S) p.coordinates)
    (hfam : IsFamilyOn ν
      (range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p)))
    (hz : letI := cuspAction hΓ; sbdry (CuspCompactification S.Γ) 2 (push (h.hatProj hΓ) 3
      (∑ j : T.Tet × Equiv.Perm (Fin 4), single ((L j.1).comp (flagCell j.2))
        (Equiv.Perm.sign j.2 : ℤ))) = 0) (x : Hyperbolic.UpperHalfSpace) :
    letI := cuspAction hΓ
    relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)}ᶜ : Set _)
        (push (h.hatProj hΓ) 3 (∑ j : T.Tet × Equiv.Perm (Fin 4),
          single ((L j.1).comp (flagCell j.2)) (Equiv.Perm.sign j.2 : ℤ))) =
      (-c) • ν (CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) := by
  let _ := cuspAction hΓ
  obtain ⟨t, -, -⟩ := exists_interiorPoint_eq hI (S.proj x)
  obtain ⟨u, hu, -⟩ := exists_mem_openSimplex (x := stdSimplex.barycenter) fun k => by
    show (0 : ℝ) < (Fintype.card (Fin 4) : ℝ)⁻¹
    simp
  have hfu := flagMap_mem hu
  -- the point
  set y := h.hatProj hΓ (L t (flagCell 1 (simplexRetract u)))
  have hpos : ∀ a, flagCell 1 (simplexRetract u) a ≠ 0 := fun a => by
    rw [← simplexRetract_flagMap]
    exact (simplexRetract_pos' hfu a).ne'
  have honly : ∀ (j : T.Tet × Equiv.Perm (Fin 4)) z, h.hatProj hΓ (L j.1 (flagCell j.2 z)) = y →
      j = (t, 1) ∧ z = simplexRetract u := fun j z e => by
    obtain ⟨h1, h2⟩ := hC.eq_of_hatProj_eq hL hpos e
    obtain ⟨h3, h4⟩ := eq_of_flagCell_eq (simplexRetract_pos' hu) h2
    exact ⟨Prod.ext h1 h3, h4⟩
  have hval : ∀ w ∈ openSimplex, h.hatProj hΓ (L t (flagCell 1 (simplexRetract w))) =
      AdmissibleData.projCoord S (liftCoord (str t) (flagMap w)) := fun w hw => by
    rw [liftCoord_apply _ (flagMap_mem hw), AdmissibleData.projCoord_apply,
      ← simplexRetract_flagMap,
      hC.of_ne t _ (simplexRetract_ne_one (flagMap_mem hw))]
    rfl
  -- the class of the tetrahedron through the point
  have hcar : Carries stdClass (-ν)
      (((h.hatProj hΓ).comp ((L t).comp (flagCell 1))).comp simplexRetract) u := by
    refine (((carries_flagMap hu).comp (hdeg t _ hfu)).comp (g := AdmissibleData.projCoord S)
      (κ := -ν) (Carries.neg ?_)).congr ?_
    · rw [Function.comp_apply, liftCoord_apply _ hfu]
      exact hν _
    · filter_upwards [isOpen_openSimplex.mem_nhds hu] with w hw
      exact (hval w hw).symm
  have hcl : relativeClass ({y}ᶜ : Set _) (push (h.hatProj hΓ) 3
      (∑ j : T.Tet × Equiv.Perm (Fin 4), single ((L j.1).comp (flagCell j.2))
        (Equiv.Perm.sign j.2 : ℤ))) = (-c) • ν y := by
    simp only [map_sum, push_single]
    rw [relativeClass_sum_eq (j₀ := (t, 1)) fun j z e => ⟨(honly j z e).1, fun i => by
      rw [(honly j z e).2]
      exact (simplexRetract_pos' hu i).ne'⟩]
    refine (relativeClass_single_of_carries ((h.hatProj hΓ).comp ((L t).comp (flagCell 1))) hu
      (fun z e => (honly (t, 1) z e).2) (hc u hu) hcar).trans ?_
    show c • -ν y = _
    rw [zsmul_neg, neg_zsmul]
  have hy := hval u hu
  rw [liftCoord_apply _ hfu, AdmissibleData.projCoord_apply] at hy
  exact h.relativeClass_eq_smul_of_eq hΓ hz hfam (-c) ⟨_, hy.symm⟩ ⟨x, rfl⟩ hcl

end FurtherNotions.UnorderedGluing
