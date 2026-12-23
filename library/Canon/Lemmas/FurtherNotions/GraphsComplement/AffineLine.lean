import Canon.ClassicalLanglands.GraphsComplement

/-!
# The complement of the graphs of points of the affine line

Points `aᵢ` of the affine line over a ring `R` are missed exactly where the product of the
functions `t - aᵢ` is invertible.

## Main results

* `ClassicalLanglands.graphsComplementOpens_affineLine`
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace ClassicalLanglands

/-- A point lies in the basic open of a function exactly when the function is not zero in the
residue field. -/
private theorem mem_basicOpen_iff {P : Scheme.{u}} (y : P) (h : Γ(P, ⊤)) :
    y ∈ P.basicOpen h ↔ (P.fromSpecResidueField y).appTop h ≠ 0 := by
  have hq z : z ∈ P.fromSpecResidueField y ⁻¹ᵁ P.basicOpen h ↔ y ∈ P.basicOpen h := by
    rw [Scheme.Hom.mem_preimage, P.fromSpecResidueField_apply]
  rw [ne_eq, ← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen_top, ← ne_eq,
    TopologicalSpace.Opens.ne_bot_iff_nonempty]
  exact ⟨fun hy => ⟨default, (hq _).2 hy⟩, fun ⟨z, hz⟩ => (hq z).1 hz⟩

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- Two maps to the affine line agree when they pull back the coordinate to the same function. -/
private theorem line_hom_ext {T : Scheme.{u}} {f g : T ⟶ Spec (.of k[X])}
    (h : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
    (hX : f.appTop ((Scheme.ΓSpecIso (.of k[X])).inv X) =
      g.appTop ((Scheme.ΓSpecIso (.of k[X])).inv X)) : f = g := by
  refine ext_of_isAffine ?_
  rw [← cancel_epi (Scheme.ΓSpecIso (.of k[X])).inv]
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext' ?_ hX)
  have h' := congrArg (fun e => (Scheme.ΓSpecIso (.of k)).inv ≫ e.appTop) h
  simp only [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc] at h'
  exact congrArg CommRingCat.Hom.hom h'

/-- The graph of a point `a` of the affine line is the zero locus of `t - a`. -/
private theorem mem_range_graph_iff {P : Scheme.{u}} (p : P ⟶ Spec (.of k[X]))
    (r : P ⟶ Spec (.of R)) (hP : IsPullback p r (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap k R)))) (a : R) (σ : Spec (.of R) ⟶ P)
    (h₁ : σ ≫ p = Spec.map (CommRingCat.ofHom (aeval (R := k) a).toRingHom)) (h₂ : σ ≫ r = 𝟙 _)
    (y : P) : y ∈ Set.range σ ↔ y ∉ P.basicOpen (p.appTop ((Scheme.ΓSpecIso (.of k[X])).inv X) -
      r.appTop ((Scheme.ΓSpecIso (.of R)).inv a)) := by
  have hp : σ.appTop (p.appTop ((Scheme.ΓSpecIso (.of k[X])).inv X)) =
      (Scheme.ΓSpecIso (.of R)).inv a := by
    have h := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (aeval (R := k) a).toRingHom)) X
    rw [← h₁, Scheme.Hom.comp_appTop] at h
    exact h.symm.trans (congrArg (Scheme.ΓSpecIso (.of R)).inv (aeval_X (R := k) a))
  have hr : σ.appTop (r.appTop ((Scheme.ΓSpecIso (.of R)).inv a)) =
      (Scheme.ΓSpecIso (.of R)).inv a := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, h₂]
    rfl
  constructor
  · rintro ⟨s, rfl⟩
    rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, map_sub, hp, hr, sub_self,
      Scheme.basicOpen_zero]
    exact id
  · rw [mem_basicOpen_iff, not_not, map_sub, sub_eq_zero]
    intro h
    have : P.fromSpecResidueField y = P.fromSpecResidueField y ≫ r ≫ σ := by
      refine hP.hom_ext (line_hom_ext ?_ (h.trans ?_)) (by simp [h₂])
      · simp only [Category.assoc, h₁, hP.w, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 5
        ext c
        simp
      · simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hp, Category.assoc]
    rw [← P.fromSpecResidueField_apply y default, this]
    exact ⟨_, rfl⟩

/-- **The complement of the graphs of points of the affine line**: for points `aᵢ` over a ring `R`
it is the open of `𝔸¹ × Spec R` on which the product of the functions `t - aᵢ` is invertible. -/
theorem graphsComplementOpens_affineLine {ι : Type v} [Fintype ι] (a : ι → R)
    (x : ι → (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))))
    (hx : ∀ i, (x i).left = Spec.map (CommRingCat.ofHom (aeval (R := k) (a i)).toRingHom)) :
    graphsComplementOpens x = Scheme.basicOpen _
      (∏ i, ((pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
          (Spec.map (CommRingCat.ofHom (algebraMap k R)))).appTop
            ((Scheme.ΓSpecIso (.of k[X])).inv X) -
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
          (Spec.map (CommRingCat.ofHom (algebraMap k R)))).appTop
            ((Scheme.ΓSpecIso (.of R)).inv (a i)))) := by
  have : IsSeparated (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))))
  refine TopologicalSpace.Opens.ext (Set.ext fun y => (mem_graphsComplementOpens x y).trans ?_)
  refine (forall_congr' fun i => (not_congr (mem_range_graph_iff _ _ (.of_hasPullback _ _) (a i) _
    ((pullback.lift_fst _ _ _).trans (hx i)) (pullback.lift_snd _ _ _) y)).trans not_not).trans ?_
  simp only [mem_basicOpen_iff, SetLike.mem_coe, map_prod, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_imp_iff]

end ClassicalLanglands

end
