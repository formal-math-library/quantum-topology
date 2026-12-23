import Canon.Lemmas.GarsideBaxter.AffineKPiOne.ParabolicInterval
import Canon.Lemmas.GarsideBaxter.Artin.Hurwitz
import Canon.Lemmas.GarsideBaxter.NonCrossing.Carter

/-!
# The interval below a spherical parabolic Coxeter element

For a set `T` with finite parabolic subgroup, an element of `[1, c]` whose subspace is supported
in `T` is below `c_T`. The parts of two such sets therefore meet in the part of the intersection.

* `GarsideBaxter.reflectionLength_restrictHom`: the two reflection lengths agree on a finite `W_T`.
* `GarsideBaxter.mem_belowParabolic_of_supported`: the criterion.
* `GarsideBaxter.belowParabolic_inter`: intersections.
-/

namespace GarsideBaxter

open Module Submodule

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] (T : Set B)

variable [Finite (M.restrict T).Group]

/-- On a finite parabolic subgroup the two reflection lengths agree. -/
theorem reflectionLength_restrictHom (v : (M.restrict T).Group) :
    reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.restrictHom T v) =
      reflectionLength (M.restrict T).toCoxeterSystem v := by
  classical
  refine le_antisymm (reflectionLength_restrictHom_le T v) ?_
  rw [reflectionLength_eq_finrank (M.restrict T) v,
    (equivMapOfInjective (extendRoot T) (extendRoot_injective T) _).finrank_eq]
  refine (Submodule.finrank_mono ?_).trans (finrank_range_le_reflectionLength M _)
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact ⟨extendRoot T y, by simp [titsRepresentation_restrictHom, map_sub]⟩

variable {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
variable (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1)
variable {u : M.Group}
  (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))

include hl hmem hker hu in
/-- An element of the interval with subspace supported in a spherical `T` is below `c_T`. -/
theorem mem_belowParabolic_of_supported
    (h : ∀ x ∈ intervalSpace M u, ∀ b ∉ T, x b = 0) : u ∈ belowParabolic M l T := by
  classical
  have huT : u ∈ M.toCoxeterSystem.parabolicSubgroup T := by
    obtain ⟨as, has, hlen, hp⟩ := exists_minimal_rootList u
    rw [← hp]
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine (has a ha).1.reflectionOf_mem_parabolic (h a (subset_span ⟨(has a ha).1, ?_⟩))
    rw [← hlen, ← hp]
    exact reflectionLength_reflectionOf_mul_rootProd (fun b hb => (has b hb).1) ha
  rw [← M.range_restrictHom] at huT
  obtain ⟨v, rfl⟩ := huT
  set cT := (M.restrict T).toCoxeterSystem.wordProd (restrictList T l)
  have hlT := nodup_restrictList T hl
  have hmemT : ∀ a : T, a ∈ restrictList T l := fun a => (mem_restrictList T).2 (hmem _)
  have hcard : reflectionLength (M.restrict T).toCoxeterSystem cT = Fintype.card T :=
    (reflectionLength_wordProd _ hlT).trans (length_eq_card hlT hmemT)
  -- the fixed space of `v⁻¹ c_T` has the dimension of the subspace of `v`
  set g : End ℝ (T → ℝ) := 1 - (M.restrict T).titsRepresentation cT
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y hy =>
    eq_zero_of_coxeter_eq_self (M.restrict T) hlT hmemT (sub_eq_zero.1 hy).symm
  set N := (intervalSpace M (M.toCoxeterSystem.restrictHom T v)).comap (extendRoot T)
  set K := LinearMap.ker ((M.restrict T).titsRepresentation (v⁻¹ * cT) - 1)
  have hle : N.comap g ≤ K := fun y hy => by
    have hz : extendRoot T (g y) ∈ intervalSpace M (M.toCoxeterSystem.restrictHom T v) := hy
    have hd : extendRoot T y - M.titsRepresentation (M.toCoxeterSystem.restrictHom T v)
        (extendRoot T y) - extendRoot T (g y) = 0 := by
      refine eq_zero_of_mem_intervalSpace hl hmem hker hu (sub_mem
        (sub_titsRepresentation_mem_intervalSpace hl hmem hker hu _) hz) fun a ha => ?_
      rw [map_sub, eulerForm_sub_titsRepresentation hl hmem hker hu ha,
        ← extendRoot_restrict T (h a ha), cartanForm_extendRoot, eulerForm_extendRoot M T hmem,
        ← eulerForm_sub_coxeter hlT hmemT]
      exact sub_eq_zero.2 rfl
    rw [titsRepresentation_restrictHom, ← map_sub, ← map_sub] at hd
    have hvy : (M.restrict T).titsRepresentation v y = (M.restrict T).titsRepresentation cT y := by
      have := extendRoot_injective T (hd.trans (map_zero _).symm)
      simp only [g, LinearMap.sub_apply, Module.End.one_apply, sub_sub_sub_cancel_left] at this
      exact (sub_eq_zero.1 this).symm
    simp [K, ← hvy]
  have hN : reflectionLength (M.restrict T).toCoxeterSystem v ≤ finrank ℝ N := by
    rw [← reflectionLength_restrictHom T v, ← finrank_intervalSpace hl hmem hker hu]
    refine le_of_le_of_eq (Submodule.finrank_mono fun x hx => ?_)
      (equivMapOfInjective (extendRoot T) (extendRoot_injective T) N).finrank_eq.symm
    exact ⟨fun t => x t, by simpa [N, extendRoot_restrict T (h x hx)] using hx,
      extendRoot_restrict T (h x hx)⟩
  have hcomap : finrank ℝ (N.comap g) = finrank ℝ N := by
    rw [(equivMapOfInjective g hg _).finrank_eq, Submodule.map_comap_eq_of_surjective
      (LinearMap.surjective_of_injective hg)]
  have hK := Submodule.finrank_mono hle
  have h1 := LinearMap.finrank_range_add_finrank_ker
    ((M.restrict T).titsRepresentation (v⁻¹ * cT) - 1 : End ℝ (T → ℝ))
  rw [← reflectionLength_eq_finrank (M.restrict T), Module.finrank_fintype_fun_eq_card] at h1
  have h2 := reflectionLength_mul_le (M.restrict T).toCoxeterSystem v (v⁻¹ * cT)
  rw [mul_inv_cancel_left, hcard] at h2
  change _ + _ = _
  rw [← restrictHom_wordProd_restrictList, ← map_inv, ← map_mul, reflectionLength_restrictHom,
    reflectionLength_restrictHom, reflectionLength_restrictHom, hcard]
  simp only [K, cT] at *
  omega

omit [DecidableEq B] [Finite (M.restrict T).Group] in
include hl in
/-- A larger set has a larger part. -/
theorem belowParabolic_mono {T T' : Set B} (h : T ⊆ T') :
    belowParabolic M l T ⊆ belowParabolic M l T' := by
  classical
  intro u hu
  obtain ⟨ts, hts, hprod, hlen⟩ := exists_reflections_of_filter M.toCoxeterSystem
    (fun b => decide (b ∈ T)) (l.filter fun b => decide (b ∈ T'))
  have hff : (l.filter fun b => decide (b ∈ T')).filter (fun b => decide (b ∈ T)) =
      l.filter fun b => decide (b ∈ T) := by
    rw [List.filter_filter]
    exact List.filter_congr fun b _ => by by_cases hb : b ∈ T <;> simp [hb, @h b]
  rw [hff] at hprod hlen
  have hT : reflectionLength M.toCoxeterSystem (parabolicCoxeter M l T) =
      (l.filter fun b => decide (b ∈ T)).length :=
    reflectionLength_wordProd _ (hl.filter _)
  have hT' : reflectionLength M.toCoxeterSystem (parabolicCoxeter M l T') =
      (l.filter fun b => decide (b ∈ T')).length :=
    reflectionLength_wordProd _ (hl.filter _)
  have h1 := reflectionLength_mul_le M.toCoxeterSystem (u⁻¹ * parabolicCoxeter M l T) ts.prod
  have h2 := reflectionLength_prod_le M.toCoxeterSystem hts
  have h3 := reflectionLength_mul_le M.toCoxeterSystem u (u⁻¹ * parabolicCoxeter M l T')
  rw [mul_inv_cancel_left] at h3
  rw [mul_assoc, show parabolicCoxeter M l T * ts.prod = parabolicCoxeter M l T' from hprod] at h1
  change _ + _ = _ at hu ⊢
  omega

omit [Finite (M.restrict T).Group] in
include hl hmem hker in
/-- The parts of two sets, one spherical, meet in the part of the intersection. -/
theorem belowParabolic_inter {T T' : Set B} [Finite (M.restrict (T ∩ T' : Set B)).Group] :
    belowParabolic M l (T ∩ T') = belowParabolic M l T ∩ belowParabolic M l T' := by
  ext u
  constructor
  · intro h
    exact ⟨belowParabolic_mono hl Set.inter_subset_left h,
      belowParabolic_mono hl Set.inter_subset_right h⟩
  · rintro ⟨h, h'⟩
    have hu := belowParabolic_subset hl hmem hker T h
    refine mem_belowParabolic_of_supported _ hl hmem hker hu fun x hx b hb => ?_
    rcases not_and_or.1 hb with hb | hb
    · exact intervalSpace_parabolicCoxeter_le hl hmem hker T (intervalSpace_le h hx) b hb
    · exact intervalSpace_parabolicCoxeter_le hl hmem hker T' (intervalSpace_le h' hx) b hb

end GarsideBaxter
