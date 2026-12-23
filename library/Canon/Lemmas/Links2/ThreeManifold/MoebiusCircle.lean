import Canon.Lemmas.BorderedFloer.MoebiusCircle
import Canon.Lemmas.BordismPresentation.Generation.Handle.TubeIsotopy
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Manifold3.Irreducible

/-!
# Spheres in the product of the Möbius band and the circle

The product of the compact Möbius band with the circle is a compact 3-manifold with boundary that is
not orientable. It is irreducible: it is the mapping torus of a reflection of the annulus, and the
product of the annulus with the line is a slab of space without an axis, in which spheres bound
balls.
-/

open Set Topology Metric

namespace Published2.ThreeManifold

open BorderedFloer BorderedFloer.MoebiusCircle BordismPresentation.Handle Manifold3

/-- The slab of the points of height at most one, without the vertical axis. -/
abbrev slab : Set (ℂ × ℝ) := {0}ᶜ ×ˢ Icc (-1) 1

theorem compl_interior_slab :
    (interior slab)ᶜ = {0} ×ˢ univ ∪ univ ×ˢ Ici 1 ∪ univ ×ˢ Iic (-1) := by
  rw [interior_prod_eq, isOpen_compl_singleton.interior_eq, interior_Icc]
  ext ⟨z, t⟩
  simp only [mem_compl_iff, mem_prod, mem_singleton_iff, mem_Ioo, mem_union, mem_univ, true_and,
    and_true, mem_Ici, mem_Iic, not_and_or, not_not, not_lt]
  tauto

theorem isPreconnected_compl_interior_slab : IsPreconnected (interior slab)ᶜ := by
  rw [compl_interior_slab]
  refine IsPreconnected.union' ⟨(0, -1), Or.inl ⟨rfl, trivial⟩, trivial, mem_Iic.2 le_rfl⟩
    (IsPreconnected.union' ⟨(0, 1), ⟨rfl, trivial⟩, trivial, mem_Ici.2 le_rfl⟩ ?_ ?_) ?_
  · exact isPreconnected_singleton.prod isPreconnected_univ
  · exact isPreconnected_univ.prod isPreconnected_Ici
  · exact isPreconnected_univ.prod isPreconnected_Iic

theorem not_isCompact_compl_interior_slab : ¬ IsCompact (interior slab)ᶜ := by
  rw [compl_interior_slab]
  intro h
  refine not_compactSpace_iff.2 inferInstance (isCompact_univ_iff.1 ?_ : CompactSpace ℝ)
  refine (h.image continuous_snd).of_isClosed_subset isClosed_univ fun t _ => ?_
  exact ⟨(0, t), Or.inl (Or.inl ⟨rfl, trivial⟩), rfl⟩

/-- The slab is irreducible. -/
theorem isIrreducible_slab : Manifold3.IsIrreducible slab := by
  obtain ⟨e⟩ := nonempty_homeomorph_complex_prod_real
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact forall_bicollar_exists_ball_subset
    (finrank_euclideanSpace_fin.trans finrank_complex_prod_real.symm)
    (fun _ => ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩)
    isPreconnected_compl_interior_slab not_isCompact_compl_interior_slab
    (forall_bicollar_exists_ball_of_homeomorph e
      fun _ hc' => Schoenflies.exists_ball_of_bicollar hrank hc')

/-- The annulus. -/
abbrev Annulus : Type := Icc (-1 : ℝ) 1 × Circle

/-- The product of the annulus with the line is the slab without its axis. -/
noncomputable def slabHomeomorph : slab ≃ₜ Annulus × ℝ :=
  (Homeomorph.Set.prod _ _).trans
    (((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr polarHomeomorph.symm)).trans
      (Homeomorph.prodAssoc _ _ _).symm)

theorem isIrreducible_annulus_prod_real : Manifold3.IsIrreducible (Annulus × ℝ) :=
  forall_bicollar_exists_ball_of_homeomorph slabHomeomorph isIrreducible_slab

/-- The reflection of the annulus in its core. -/
noncomputable def reflection : Annulus ≃ₜ Annulus :=
  (Homeomorph.subtype (Homeomorph.neg ℝ) fun t => by
    rw [Homeomorph.coe_neg, mem_Icc, mem_Icc, neg_le_neg_iff, neg_le, and_comm]).prodCongr
      (Homeomorph.refl Circle)

theorem coe_reflection_zpow (n : ℤ) (x : Annulus) :
    ((reflection ^ n) x).1.1 = (-1) ^ n * x.1.1 ∧ ((reflection ^ n) x).2 = x.2 := by
  have h₁ (y : Annulus) : (reflection y).1.1 = -y.1.1 ∧ (reflection y).2 = y.2 := ⟨rfl, rfl⟩
  have h₂ (y : Annulus) : (reflection⁻¹ y).1.1 = -y.1.1 ∧ (reflection⁻¹ y).2 = y.2 := ⟨rfl, rfl⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_one_add, Homeomorph.mul_apply, (h₁ _).1, (h₁ _).2, ih.1, ih.2,
      zpow_one_add₀ (by norm_num)]
    exact ⟨by ring, rfl⟩
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Homeomorph.mul_apply, (h₂ _).1, (h₂ _).2, ih.1,
      ih.2, zpow_add₀ (by norm_num)]
    exact ⟨by norm_num, rfl⟩

/-- The product of the Möbius band with the circle as a quotient of the product of the annulus with
the line. -/
noncomputable def wrap (p : Annulus × ℝ) : Space := (point (-p.2) p.1.1, p.1.2)

theorem continuous_wrap : Continuous wrap :=
  (continuous_point.comp (continuous_snd.neg.prodMk (continuous_fst.comp continuous_fst))).prodMk
    (continuous_snd.comp continuous_fst)

theorem isQuotientMap_wrap : IsQuotientMap wrap := by
  have : T2Space CompactMoebiusBand := t2Space_band
  have h : Continuous fun p : Annulus × Icc (-1 : ℝ) 0 => (p.1, (p.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine IsQuotientMap.of_comp h continuous_wrap
    (IsQuotientMap.of_surjective_continuous ?_ (continuous_wrap.comp h))
  rintro ⟨b, w⟩
  obtain ⟨x, hx, t, rfl⟩ := exists_point b
  exact ⟨((t, w), ⟨-x, by linarith [hx.2], by linarith [hx.1]⟩), by simp [wrap]⟩

theorem wrap_shift (n : ℤ) (a : Annulus × ℝ) : wrap ((reflection ^ n) a.1, a.2 + n) = wrap a := by
  refine Prod.ext ?_ (coe_reflection_zpow n a.1).2
  have h := point_shift (-a.2) n a.1.1 _ (coe_reflection_zpow n a.1).1
  rwa [← neg_add'] at h

theorem isPresentation_wrap : MappingTorusB.IsPresentation reflection wrap := by
  refine ⟨isQuotientMap_wrap, fun a b => ⟨fun h => ?_, ?_⟩⟩
  · have h₁ : point (-a.2) a.1.1 = point (-b.2) b.1.1 := congrArg Prod.fst h
    have h₂ := congrArg CompactMoebiusBand.proj h₁
    rw [proj_point, proj_point, Circle.exp_eq_exp] at h₂
    obtain ⟨m, hm⟩ := h₂
    have hb : b.2 = a.2 + m := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      exact mul_left_cancel₀ hpi (by linarith)
    refine ⟨m, Prod.ext (Prod.ext (Subtype.ext ?_) ?_) hb⟩
    · have h₃ := congrArg Prod.fst ((wrap_shift m a).trans h)
      rw [← hb] at h₃
      exact (CompactMoebiusBand.mk_right_injective _ (Subtype.prop _) (Subtype.prop _) h₃).symm
    · exact ((congrArg Prod.snd ((wrap_shift m a).trans h))).symm
  · rintro ⟨n, rfl⟩
    exact (wrap_shift n a).symm

/-- The product of the Möbius band with the circle is irreducible. -/
theorem isIrreducible_moebiusCircle : Manifold3.IsIrreducible Space :=
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have : T2Space CompactMoebiusBand := t2Space_band
  fun _ hc => exists_ball_of_bicollar_of_isPresentation isPresentation_wrap
    isIrreducible_annulus_prod_real hc

end Published2.ThreeManifold
