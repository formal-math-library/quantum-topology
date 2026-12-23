import Canon.Lemmas.InfinityCat.RelativeAdjoint.Comma
import Canon.Lemmas.InfinityCat.SliceLifting
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Vertical arrows between the values of two maps over a base

For maps `f₀ : X₀ ⟶ N`, `f₁ : X₁ ⟶ N` and `q : N ⟶ S` a vertical arrow is an arrow of `N` from
a value of `f₀` to a value of `f₁` that lies over a degenerate edge of `S`.  Their families form
a simplicial set with projections to `X₀` and `X₁`.  For an inner fibration `q` each projection
is an inner fibration as soon as the other object varies in an inner fibration over `S`.

With `f₁` the identity the vertices over `n : N` are the vertical arrows `F m ⟶ n`; a vertex that
is final over the projection to `N` is the counit of a right adjoint of `F` relative to `S`
(Lurie, *Higher algebra*, Section 7.3.2).

## Main definitions and results

* `InfinityCat.vertArrows`: the simplicial set of vertical arrows.
* `InfinityCat.vertArrows.exists_lift`, `InfinityCat.vertArrows.hom_ext`: maps into it.
* `InfinityCat.vertArrows.innerFibration_π₁`, `InfinityCat.vertArrows.innerFibration_π₀`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {X₀ X₁ N S T T' : SSet.{u}}

/-- The vertical arrows from values of `f₀` to values of `f₁`. -/
noncomputable abbrev vertArrows (q : N ⟶ S) (f₀ : X₀ ⟶ N) (f₁ : X₁ ⟶ N) : SSet.{u} :=
  pullback
    (lift (lift (evalEnd 0 N) (evalEnd 1 N)) ((ihom (Δ[1] : SSet.{u})).map q))
    (lift (lift (fst X₀ X₁ ≫ f₀) (snd X₀ X₁ ≫ f₁))
      ((fst X₀ X₁ ≫ f₀ ≫ q) ≫ curry (snd (Δ[1] : SSet.{u}) S)))

namespace vertArrows

variable {q : N ⟶ S} {f₀ : X₀ ⟶ N} {f₁ : X₁ ⟶ N}

variable (q f₀ f₁) in
/-- The source object of a vertical arrow. -/
noncomputable def π₀ : vertArrows q f₀ f₁ ⟶ X₀ :=
  pullback.snd _ _ ≫ fst X₀ X₁

variable (q f₀ f₁) in
/-- The target object of a vertical arrow. -/
noncomputable def π₁ : vertArrows q f₀ f₁ ⟶ X₁ :=
  pullback.snd _ _ ≫ snd X₀ X₁

/-- The cylinder in `N` of a family of vertical arrows. -/
noncomputable def arrow (m : T ⟶ vertArrows q f₀ f₁) : Δ[1] ⊗ T ⟶ N :=
  uncurry (m ≫ pullback.fst _ _)

/-- The cylinder of a composite. -/
theorem arrow_comp (g : T' ⟶ T) (m : T ⟶ vertArrows q f₀ f₁) :
    arrow (g ≫ m) = Δ[1] ◁ g ≫ arrow m := by
  rw [arrow, Category.assoc, uncurry_natural_left]
  rfl

/-- The cylinder starts at the image of the source object. -/
theorem endIncl_zero_arrow (m : T ⟶ vertArrows q f₀ f₁) :
    endIncl 0 T ≫ arrow m = m ≫ π₀ q f₀ f₁ ≫ f₀ := by
  rw [arrow, ← comp_evalEnd, Category.assoc]
  have h := pullback.condition
    (f := lift (lift (evalEnd 0 N) (evalEnd 1 N)) ((ihom (Δ[1] : SSet.{u})).map q))
    (g := lift (lift (fst X₀ X₁ ≫ f₀) (snd X₀ X₁ ≫ f₁))
      ((fst X₀ X₁ ≫ f₀ ≫ q) ≫ curry (snd (Δ[1] : SSet.{u}) S))) =≫ fst _ _ ≫ fst _ _
  simp only [Category.assoc, lift_fst_assoc, lift_fst] at h
  exact (congrArg (m ≫ ·) h).trans (by simp only [π₀, Category.assoc])

/-- The cylinder ends at the image of the target object. -/
theorem endIncl_one_arrow (m : T ⟶ vertArrows q f₀ f₁) :
    endIncl 1 T ≫ arrow m = m ≫ π₁ q f₀ f₁ ≫ f₁ := by
  rw [arrow, ← comp_evalEnd, Category.assoc]
  have h := pullback.condition
    (f := lift (lift (evalEnd 0 N) (evalEnd 1 N)) ((ihom (Δ[1] : SSet.{u})).map q))
    (g := lift (lift (fst X₀ X₁ ≫ f₀) (snd X₀ X₁ ≫ f₁))
      ((fst X₀ X₁ ≫ f₀ ≫ q) ≫ curry (snd (Δ[1] : SSet.{u}) S))) =≫ fst _ _ ≫ snd _ _
  simp only [Category.assoc, lift_fst_assoc, lift_snd] at h
  exact (congrArg (m ≫ ·) h).trans (by simp only [π₁, Category.assoc])

/-- The cylinder lies over the constant one. -/
theorem arrow_comp_proj (m : T ⟶ vertArrows q f₀ f₁) :
    arrow m ≫ q = snd _ _ ≫ m ≫ π₀ q f₀ f₁ ≫ f₀ ≫ q := by
  have h := m ≫= pullback.condition
    (f := lift (lift (evalEnd 0 N) (evalEnd 1 N)) ((ihom (Δ[1] : SSet.{u})).map q))
    (g := lift (lift (fst X₀ X₁ ≫ f₀) (snd X₀ X₁ ≫ f₁))
      ((fst X₀ X₁ ≫ f₀ ≫ q) ≫ curry (snd (Δ[1] : SSet.{u}) S))) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  rw [arrow, ← uncurry_natural_right, Category.assoc, h, π₀]
  simp only [← Category.assoc]
  rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
  simp only [Category.assoc]

/-- The two objects of a vertical arrow lie over the same vertex. -/
theorem π₁_comp_proj (m : T ⟶ vertArrows q f₀ f₁) :
    m ≫ π₁ q f₀ f₁ ≫ f₁ ≫ q = m ≫ π₀ q f₀ f₁ ≫ f₀ ≫ q := by
  have h : (m ≫ π₁ q f₀ f₁ ≫ f₁) ≫ q = m ≫ π₀ q f₀ f₁ ≫ f₀ ≫ q := by
    rw [← endIncl_one_arrow, Category.assoc, arrow_comp_proj, lift_snd_assoc, Category.id_comp]
  simpa only [Category.assoc] using h

/-- The two objects of a vertical arrow lie over the same vertex, as maps. -/
theorem π₁_comp_eq : π₁ q f₀ f₁ ≫ f₁ ≫ q = π₀ q f₀ f₁ ≫ f₀ ≫ q := by
  simpa only [Category.id_comp] using π₁_comp_proj (𝟙 (vertArrows q f₀ f₁))

/-- A family of vertical arrows is given by its objects and its cylinder. -/
theorem exists_lift (x₀ : T ⟶ X₀) (x₁ : T ⟶ X₁) (H : Δ[1] ⊗ T ⟶ N)
    (h₀ : endIncl 0 T ≫ H = x₀ ≫ f₀) (h₁ : endIncl 1 T ≫ H = x₁ ≫ f₁)
    (hq : H ≫ q = snd _ _ ≫ x₀ ≫ f₀ ≫ q) :
    ∃ m : T ⟶ vertArrows q f₀ f₁,
      m ≫ π₀ q f₀ f₁ = x₀ ∧ m ≫ π₁ q f₀ f₁ = x₁ ∧ arrow m = H := by
  refine ⟨pullback.lift (curry H) (lift x₀ x₁) ?_, ?_, ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · simp only [Category.assoc, lift_fst, lift_fst_assoc]
      rw [comp_evalEnd, uncurry_curry, h₀]
    · simp only [Category.assoc, lift_snd, lift_fst, lift_snd_assoc]
      rw [comp_evalEnd, uncurry_curry, h₁]
    · simp only [Category.assoc, lift_snd, lift_fst_assoc]
      rw [← curry_natural_right, hq]
      simp only [← curry_natural_left, whiskerLeft_snd, whiskerLeft_snd_assoc]
  · rw [π₀, pullback.lift_snd_assoc, lift_fst]
  · rw [π₁, pullback.lift_snd_assoc, lift_snd]
  · rw [arrow, pullback.lift_fst, uncurry_curry]

/-- Two families of vertical arrows with the same objects and cylinder are equal. -/
theorem hom_ext {m m' : T ⟶ vertArrows q f₀ f₁} (h₀ : m ≫ π₀ q f₀ f₁ = m' ≫ π₀ q f₀ f₁)
    (h₁ : m ≫ π₁ q f₀ f₁ = m' ≫ π₁ q f₀ f₁) (ha : arrow m = arrow m') : m = m' :=
  pullback.hom_ext (uncurry_injective ha)
    (CartesianMonoidalCategory.hom_ext _ _ (by simpa only [π₀, Category.assoc] using h₀)
      (by simpa only [π₁, Category.assoc] using h₁))

end vertArrows

/-- The union of the ends of a cylinder with the cylinder on a subcomplex, as a union product. -/
theorem endsUnion_eq_unionProd (A : T.Subcomplex) :
    endsUnion A.ι = (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd A := by
  ext d x
  refine ⟨?_, fun h => ?_⟩
  · rintro ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨⟨s, a⟩, rfl⟩)
    · refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
      exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
    · refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
      exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl a.2)
  · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
    · exact Or.inr ⟨(x.1, ⟨x.2, h⟩), rfl⟩
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases i
      · exact Or.inl (Or.inl ⟨x.2, Prod.ext hi.symm rfl⟩)
      · exact Or.inl (Or.inr ⟨x.2, Prod.ext hi.symm rfl⟩)

/-- Cylinders with given ends over an inner horn extend over an inner fibration. -/
theorem exists_lift_cylinder_horn (q : N ⟶ S) [InnerFibration q] {n : ℕ} {i : Fin (n + 3)}
    (h0 : 0 < i) (hn : i < Fin.last (n + 2)) (e : Fin 2 → (Δ[n + 2] ⟶ N))
    (H : Δ[1] ⊗ (Λ[n + 2, i] : SSet.{u}) ⟶ N) (v : Δ[1] ⊗ Δ[n + 2] ⟶ S)
    (he : ∀ ε, endIncl ε _ ≫ H = Λ[n + 2, i].ι ≫ e ε)
    (hev : ∀ ε, e ε ≫ q = endIncl ε _ ≫ v)
    (hv : H ≫ q = Δ[1] ◁ Λ[n + 2, i].ι ≫ v) :
    ∃ l : Δ[1] ⊗ Δ[n + 2] ⟶ N,
      (∀ ε, endIncl ε _ ≫ l = e ε) ∧ Δ[1] ◁ Λ[n + 2, i].ι ≫ l = H ∧ l ≫ q = v := by
  have : Mono (Λ[n + 2, i] : Subcomplex.{u} _).ι := inferInstance
  obtain ⟨w, hw, hw'⟩ := endsUnion.exists_desc Λ[n + 2, i].ι e H he
  have hanod : innerAnodyneExtensions (endsUnion (Λ[n + 2, i] : Subcomplex.{u} _).ι).ι := by
    rw [endsUnion_eq_unionProd]
    exact innerAnodyneExtensions_unionProd_ι _ _ (innerAnodyneExtensions.horn_ι h0 hn)
  have : HasLiftingProperty (endsUnion (Λ[n + 2, i] : Subcomplex.{u} _).ι).ι q :=
    hanod _ (mem_innerFibrations q)
  have sq : CommSq w (endsUnion (Λ[n + 2, i] : Subcomplex.{u} _).ι).ι q v := ⟨by
    refine endsUnion.hom_ext _ (fun ε => ?_) ?_
    · rw [← Category.assoc, hw, hev, ← Category.assoc, endsUnion.ofEnd_ι]
    · rw [← Category.assoc, hw', hv, ← Category.assoc, endsUnion.ofCylinder_ι]⟩
  refine ⟨sq.lift, fun ε => ?_, ?_, sq.fac_right⟩
  · rw [← endsUnion.ofEnd_ι (Λ[n + 2, i] : Subcomplex.{u} _).ι, Category.assoc, sq.fac_left, hw]
  · rw [← endsUnion.ofCylinder_ι, Category.assoc, sq.fac_left, hw']

namespace vertArrows

variable {q : N ⟶ S} {f₀ : X₀ ⟶ N} {f₁ : X₁ ⟶ N}

/-- The projection to the targets is an inner fibration when the sources form one over `S`. -/
theorem innerFibration_π₁ [InnerFibration q] [InnerFibration (f₀ ≫ q)] :
    InnerFibration (π₁ q f₀ f₁) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {u v} sq => ?_⟩
  have hu : u ≫ π₀ q f₀ f₁ ≫ f₀ ≫ q = (Λ[_, i] : Subcomplex.{u} _).ι ≫ v ≫ f₁ ≫ q := by
    rw [← π₁_comp_proj, reassoc_of% sq.w]
  have : HasLiftingProperty ((Λ[_, i] : Subcomplex.{u} _).ι) (f₀ ≫ q) :=
    mem_innerFibrations (f₀ ≫ q) _ ⟨i, h0, hn⟩
  have sq₀ : CommSq (u ≫ π₀ q f₀ f₁) ((Λ[_, i] : Subcomplex.{u} _).ι) (f₀ ≫ q) (v ≫ f₁ ≫ q) :=
    ⟨by simpa only [Category.assoc] using hu⟩
  have hlift : sq₀.lift ≫ f₀ ≫ q = v ≫ f₁ ≫ q := sq₀.fac_right
  obtain ⟨H, hH, hH', hHq⟩ := exists_lift_cylinder_horn q h0 hn ![sq₀.lift ≫ f₀, v ≫ f₁]
    (arrow u) (snd _ _ ≫ v ≫ f₁ ≫ q)
    (fun ε => by
      match ε with
      | 0 =>
        change _ = _ ≫ sq₀.lift ≫ f₀
        rw [endIncl_zero_arrow, sq₀.fac_left_assoc, Category.assoc]
      | 1 =>
        change _ = _ ≫ v ≫ f₁
        rw [endIncl_one_arrow, ← Category.assoc, sq.w, Category.assoc])
    (fun ε => by
      rw [lift_snd_assoc, Category.id_comp]
      match ε with
      | 0 =>
        change (sq₀.lift ≫ f₀) ≫ q = _
        rw [Category.assoc, hlift]
      | 1 =>
        change (v ≫ f₁) ≫ q = _
        rw [Category.assoc])
    (by rw [arrow_comp_proj, whiskerLeft_snd_assoc, hu])
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := f₀) (f₁ := f₁) sq₀.lift v H
    (hH 0) (hH 1) (by rw [hHq, hlift])
  refine ⟨⟨⟨m, hom_ext ?_ ?_ ?_, hm₁⟩⟩⟩
  · rw [Category.assoc, hm₀, sq₀.fac_left]
  · rw [Category.assoc, hm₁, sq.w]
  · rw [arrow_comp, hma, hH']

/-- The projection to the sources is an inner fibration when the targets form one over `S`. -/
theorem innerFibration_π₀ [InnerFibration q] [InnerFibration (f₁ ≫ q)] :
    InnerFibration (π₀ q f₀ f₁) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {u v} sq => ?_⟩
  have hu : u ≫ π₁ q f₀ f₁ ≫ f₁ ≫ q = (Λ[_, i] : Subcomplex.{u} _).ι ≫ v ≫ f₀ ≫ q := by
    rw [π₁_comp_proj, reassoc_of% sq.w]
  have : HasLiftingProperty ((Λ[_, i] : Subcomplex.{u} _).ι) (f₁ ≫ q) :=
    mem_innerFibrations (f₁ ≫ q) _ ⟨i, h0, hn⟩
  have sq₁ : CommSq (u ≫ π₁ q f₀ f₁) ((Λ[_, i] : Subcomplex.{u} _).ι) (f₁ ≫ q) (v ≫ f₀ ≫ q) :=
    ⟨by simpa only [Category.assoc] using hu⟩
  have hlift : sq₁.lift ≫ f₁ ≫ q = v ≫ f₀ ≫ q := sq₁.fac_right
  obtain ⟨H, hH, hH', hHq⟩ := exists_lift_cylinder_horn q h0 hn ![v ≫ f₀, sq₁.lift ≫ f₁]
    (arrow u) (snd _ _ ≫ v ≫ f₀ ≫ q)
    (fun ε => by
      match ε with
      | 0 =>
        change _ = _ ≫ v ≫ f₀
        rw [endIncl_zero_arrow, ← Category.assoc, sq.w, Category.assoc]
      | 1 =>
        change _ = _ ≫ sq₁.lift ≫ f₁
        rw [endIncl_one_arrow, sq₁.fac_left_assoc, Category.assoc])
    (fun ε => by
      rw [lift_snd_assoc, Category.id_comp]
      match ε with
      | 0 =>
        change (v ≫ f₀) ≫ q = _
        rw [Category.assoc]
      | 1 =>
        change (sq₁.lift ≫ f₁) ≫ q = _
        rw [Category.assoc, hlift])
    (by rw [arrow_comp_proj, whiskerLeft_snd_assoc, ← π₁_comp_proj, hu])
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := f₀) (f₁ := f₁) v sq₁.lift H
    (hH 0) (hH 1) hHq
  refine ⟨⟨⟨m, hom_ext ?_ ?_ ?_, hm₀⟩⟩⟩
  · rw [Category.assoc, hm₀, sq.w]
  · rw [Category.assoc, hm₁, sq₁.fac_left]
  · rw [arrow_comp, hma, hH']

end vertArrows

end InfinityCat
