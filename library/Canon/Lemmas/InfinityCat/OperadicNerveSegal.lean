/-
The Segal condition for the operadic nerve of a topological category.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge
import Canon.Lemmas.InfinityCat.OperadicNerveMemberSimplexSum
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.PiLift

/-!
# The Segal condition for the operadic nerve

For every `m` the fibre of the operadic nerve of a topological category over the pointed set
`⟨m⟩` is isomorphic to the `m`-fold product of the fibre over `⟨1⟩`, by the functors that take
the members of a family; these functors are associated to the edges `ρ^i`.  The same holds for
the full simplicial subset of the operadic nerve on the families all of whose members satisfy
a given property.

* `OperadicNerve.segal_memberSubcomplex`: the Segal condition for the full simplicial subset
  on the families whose members satisfy `P`.
* `OperadicNerve.segal_proj`: the Segal condition for the operadic nerve.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

open MonoidalCategory CartesianMonoidalCategory

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
  (P : C → Prop)

/-- The inclusion of the fibre over `⟨m⟩` of the full simplicial subset on the families whose
members satisfy `P` in the fibre of the operadic nerve over `⟨m⟩`. -/
noncomputable def memberFibreIncl (m : ℕ) :
    (fibre ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶
      fibre (proj U hC) (NFin.pt.{u + 1} m) :=
  SSet.Subcomplex.lift ((fibre ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.pt.{u + 1} m)).ι ≫
    (memberSubcomplex U hC P).ι) (range_le_fibre _ _ _ (by rw [Category.assoc, fibre_ι_comp]))

/-- The restriction to the families whose members satisfy `P` of the transformation to the
members of index `i`. -/
noncomputable def memberTransformationOn (m : ℕ) (i : Fin m) :
    (fibre ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (memberSubcomplex U hC P : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (memberFibreIncl U hC P m ▷ Δ[1] ≫ memberTransformation U hC m i) (by
    rintro d _ ⟨x, rfl⟩
    exact memberTransformation_app_mem U hC P m i _ x.1.1.2)

/-- The restricted transformation to the members of index `i`, followed by the inclusion, is
the transformation on the operadic nerve. -/
theorem memberTransformationOn_ι (m : ℕ) (i : Fin m) :
    memberTransformationOn U hC P m i ≫ (memberSubcomplex U hC P).ι =
      memberFibreIncl U hC P m ▷ Δ[1] ≫ memberTransformation U hC m i :=
  rfl

/-- The restricted transformation to the members of index `i` lies over the edge `ρ^i`. -/
theorem memberTransformationOn_comp (m : ℕ) (i : Fin m) :
    memberTransformationOn U hC P m i ≫ (memberSubcomplex U hC P).ι ≫ proj U hC =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u + 1} m i).edge := by
  rw [← Category.assoc, memberTransformationOn_ι, Category.assoc, memberTransformation_comp_proj,
    whiskerRight_snd_assoc]

/-- The restricted transformation to the members of index `i` starts at the inclusion of the
fibre. -/
theorem ι₀_comp_memberTransformationOn (m : ℕ) (i : Fin m) :
    SSet.ι₀ ≫ memberTransformationOn U hC P m i =
      (fibre ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.pt.{u + 1} m)).ι := by
  rw [← cancel_mono (memberSubcomplex U hC P).ι, Category.assoc, memberTransformationOn_ι,
    SSet.ι₀_comp_assoc, ι₀_comp_memberTransformation]
  rfl

/-- The components of the restricted transformation to the members of index `i` are coCartesian
edges for the structure map of the full simplicial subset: they are coCartesian in the operadic
nerve, and every edge of a full simplicial subset is coCartesian for the inclusion. -/
theorem isCoCartesianEdge_memberTransformationOn_component (m : ℕ) (i : Fin m)
    (k : (fibre ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.pt.{u + 1} m) :
      SSet.{u + 1}) _⦋0⦌) :
    IsCoCartesianEdge ((memberSubcomplex U hC P).ι ≫ proj U hC)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformationOn U hC P m i)) := by
  have h := isCoCartesianEdge_memberTransformation_component U hC m i
    ((memberFibreIncl U hC P m).app _ k)
  have he : (memberSubcomplex U hC P).ι.app _
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformationOn U hC P m i)) =
      SSet.yonedaEquiv (lift (SSet.const ((memberFibreIncl U hC P m).app _ k)) (𝟙 Δ[1]) ≫
        memberTransformation U hC m i) :=
    rfl
  intro N σ₀ τ hσ₀ he₀
  obtain ⟨τ', h₁, h₂⟩ := h N (σ₀ ≫ (memberSubcomplex U hC P).ι) τ (by rw [Category.assoc, hσ₀])
    (by rw [NatTrans.comp_app, types_comp_apply, he₀, he])
  obtain ⟨σ, h₃, h₄⟩ := isCoCartesianEdge_fullSubcomplex_ι _ _ N σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ proj U hC) h₄).trans h₂)⟩

/-- The functor from the fibre over `⟨m⟩` to the fibre over `⟨1⟩` that takes the member of
index `i` of a family, on the full simplicial subset on the families whose members satisfy
`P`. -/
noncomputable def memberFunctor (m : ℕ) (i : Fin m) :
    (fibre ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶
      fibre ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.pt 1) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ memberTransformationOn U hC P m i) (range_le_fibre _ _ _ (by
    rw [Category.assoc, memberTransformationOn_comp, ι₁_snd_yonedaEquiv_symm]
    exact congrArg SSet.const (NFin.rho.{u + 1} m i).tgt_eq))

/-- Taking the member of index `i` is a functor associated to the edge `ρ^i`. -/
theorem isAssociatedFunctor_memberFunctor (m : ℕ) (i : Fin m) :
    IsAssociatedFunctor ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.rho m i)
      (memberFunctor U hC P m i) :=
  ⟨memberTransformationOn U hC P m i, ⟨memberTransformationOn_comp U hC P m i,
    isCoCartesianEdge_memberTransformationOn_component U hC P m i⟩,
    ι₀_comp_memberTransformationOn U hC P m i, rfl⟩

variable {U hC} in
/-- A one-member family equal to a family all of whose members satisfy `P` has its member
satisfy `P`. -/
theorem Fam.of_singleObj_eq {M : C} {y : Fam U hC} (e : Fam.singleObj U hC M = y)
    (hy : ∀ j, P (y.2 j)) : P M := by
  subst e
  exact hy 0

/-- The fibre over `⟨m⟩` is isomorphic to the `m`-fold product of the fibre over `⟨1⟩` by the
functors that take the members: a simplex over `⟨m⟩` is determined by its simplices of members,
and every family of `m` simplices over `⟨1⟩` comes from a simplex over `⟨m⟩`. -/
theorem isIso_pi_lift_memberFunctor (m : ℕ) :
    IsIso (Limits.Pi.lift (memberFunctor U hC P m)) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) (fun d z => ?_)
  · refine Subtype.ext (Subtype.ext (eq_of_memberSimplex_eq (isOver_of_mem_ofSimplex x.2)
      (isOver_of_mem_ofSimplex y.2) fun i => ?_))
    exact congrArg (fun w => w.1.1) (h i)
  · obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).1.1)
      (fun i => isOver_of_mem_ofSimplex (z i).2)
    have hA : σ ∈ (memberSubcomplex U hC P).obj d := fun v j => by
      have h1 := congrArg (fun F : EnrichedFunctor SSet.{u} (SimplicialThickening
        (ULift.{u} (Fin (d.unop.len + 1)))) (Fam U hC) => F.obj ⟨⟨v.toOrderHom 0⟩⟩)
        (hτ (Fin.cast (hσ.card ⟨v.toOrderHom 0⟩) j))
      exact Fam.of_singleObj_eq P h1 ((z _).1.2 v)
    exact ⟨⟨⟨σ, hA⟩, mem_ofSimplex_of_isOver hσ⟩, fun i => Subtype.ext (Subtype.ext (hτ i))⟩

/-- The Segal condition for the full simplicial subset of the operadic nerve on the families
all of whose members satisfy `P`: the functors that take the members of a family are
associated to the edges `ρ^i`, and their product is an isomorphism from the fibre over `⟨m⟩`
to the `m`-fold product of the fibre over `⟨1⟩`. -/
theorem segal_memberSubcomplex (m : ℕ) :
    ∃ F : Fin m → ((fibre ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.pt.{u + 1} m) :
        SSet.{u + 1}) ⟶ fibre ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor ((memberSubcomplex U hC P).ι ≫ proj U hC) (NFin.rho m i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  have hq : SSet.Quasicategory (memberSubcomplex U hC P : SSet.{u + 1}) :=
    inferInstanceAs (SSet.Quasicategory
      (fullSubcomplex (OperadicNerve U hC) {S | ∀ i, P ((family S).2 i)} : SSet.{u + 1}))
  have h1 : SSet.InnerFibration ((memberSubcomplex U hC P).ι ≫ proj U hC) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  have h2 := isIso_pi_lift_memberFunctor U hC P m
  exact ⟨memberFunctor U hC P m, isAssociatedFunctor_memberFunctor U hC P m,
    isEquivalence_of_isIso _⟩

/-- The Segal condition for the operadic nerve: the functors that take the members of a family
are associated to the edges `ρ^i`, and their product is an equivalence from the fibre over
`⟨m⟩` to the `m`-fold product of the fibre over `⟨1⟩`. -/
theorem segal_proj (m : ℕ) :
    ∃ F : Fin m → ((fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶
        fibre (proj U hC) (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor (proj U hC) (NFin.rho m i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  obtain ⟨F, hF, hE⟩ := segal_memberSubcomplex U hC (fun _ => True) m
  have hA : memberSubcomplex U hC (fun _ : C => True) = ⊤ := by
    ext d x
    exact ⟨fun _ => trivial, fun _ _ _ => trivial⟩
  let t : OperadicNerve U hC ⟶ (memberSubcomplex U hC (fun _ : C => True) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (𝟙 _) (by rw [hA]; exact le_top)
  have ht : t ≫ (memberSubcomplex U hC (fun _ : C => True)).ι = 𝟙 _ := rfl
  have hi : IsIso t := ⟨(memberSubcomplex U hC (fun _ : C => True)).ι, ht, by
    rw [← cancel_mono (memberSubcomplex U hC (fun _ : C => True)).ι, Category.assoc, ht,
      Category.comp_id, Category.id_comp]⟩
  have sq : IsPullback t (proj U hC)
      ((memberSubcomplex U hC (fun _ : C => True)).ι ≫ proj U hC) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [← Category.assoc, ht, Category.id_comp, Category.comp_id]⟩
  exact exists_isAssociatedFunctor_of_isPullback_of_eq sq (fun i => NFin.rho m i)
    (fun i => NFin.rho m i) (fun _ => rfl) rfl (fun _ => rfl) F hF hE

end OperadicNerve

end InfinityCat
