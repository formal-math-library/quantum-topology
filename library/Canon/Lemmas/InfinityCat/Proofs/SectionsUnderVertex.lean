import Canon.Lemmas.InfinityCat.CoCartesianSlice
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.LeftFibrationHom

/-!
# Sections under a vertex

Let `q : X ⟶ S`, let `c` be a vertex of `X` and `v : K ⟶ S`.  The coCartesian sections over `v`
with a lift of their values to the slice under `c` form a left fibration over the sections: its
fibre at a section is the space of natural families of arrows from `c` to the values.  If the
image of `c` is initial in `S`, a family of coCartesian arrows out of `c` is initial among these,
as the section is then free on `c` (Lurie, *Higher topos theory*, Proposition 4.3.1.12).

Route: lurie-htt Propositions 4.3.1.12 and 2.4.4.3, by lifting cylinders relative to a boundary.

## Main definitions and results

* `InfinityCat.MarkedPair.sectionsUnder`, with `sectionsUnder.proj` and `sectionsUnder.family`.
* `InfinityCat.MarkedPair.sectionsUnder.leftFibrations_proj`.
* `InfinityCat.MarkedPair.sectionsUnder.isStronglyInitial_of_isCoCartesianEdge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace InfinityCat

/-- The cylinder of a slice ends at the apexes. -/
theorem altSlice.ι₁_pointCylinder {C : SSet.{u}} (a : C _⦋0⦌) :
    ι₁ ≫ altSlice.pointCylinder a = altSlice.forget (SSet.const a : Δ[0] ⟶ C) := by
  ext n s
  exact congrArg (fun f : _ ⟶ C => f.app n
    (stdSimplex.const 0 0 n, stdSimplex.objEquiv.symm (𝟙 n.unop))) s.2.2

/-- A map to the slice under `c` given on a simplicial subset with all the vertices extends over a
map to the base when the image of `c` is initial there and the arrows at the first vertices of
the new simplices are coCartesian. -/
theorem altSlice.exists_extension_of_isCoCartesianEdge {X S B : SSet.{u}} [Quasicategory S]
    {q : X ⟶ S} [InnerFibration q] {c : X _⦋0⦌} (hc : IsStronglyInitial (q.app _ c))
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌))
    (f : (A : SSet.{u}) ⟶ altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)) (w : B ⟶ S)
    (hw : f ≫ altSlice.forget _ ≫ q = A.ι ≫ w)
    (he : ∀ (m : ℕ) (b : B _⦋m + 1⦌), b ∉ A.obj (op ⦋m + 1⦌) →
      IsCoCartesianEdge q (homotopyEdge (altSlice.pointCylinder c)
        (f.app _ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA _⟩)).edge) :
    ∃ F : B ⟶ altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X),
      A.ι ≫ F = f ∧ (F ≫ altSlice.forget _) ≫ q = w := by
  -- the homotopy in the base
  obtain ⟨F₀, hF₀⟩ := altSlice.exists_map_of_cylinder (q.app _ c)
    (f ▷ Δ[1] ≫ altSlice.pointCylinder c ≫ q)
    (by rw [ι₀_comp_assoc, ← Category.assoc ι₀, altSlice.ι₀_pointCylinder, const_comp,
      comp_const])
  have hF₀v : F₀ ≫ altSlice.forget _ = A.ι ≫ w := by
    have h := ι₁ ≫= hF₀
    rw [ι₁_comp_assoc, ι₁_comp_assoc, altSlice.ι₁_pointCylinder, ← Category.assoc ι₁,
      altSlice.ι₁_pointCylinder] at h
    rw [h, hw]
  have := trivialFibrations_forget_const_point hc A.ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq F₀ A.ι (altSlice.forget (SSet.const (q.app _ c) : Δ[0] ⟶ S)) w := ⟨hF₀v⟩
  -- the lift
  obtain ⟨l, hlA, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := q) A hA
    ((β_ _ _).hom ≫ f ▷ Δ[1] ≫ altSlice.pointCylinder c) (SSet.const c)
    ((β_ _ _).hom ≫ sq.lift ▷ Δ[1] ≫ altSlice.pointCylinder (q.app _ c))
    (by
      rw [comp_const]
      exact (ι₀_comp_assoc _ _).trans ((congrArg (f ≫ ·) (altSlice.ι₀_pointCylinder _)).trans
        (comp_const _ _)))
    (by
      rw [Category.assoc, Category.assoc, ← hF₀, BraidedCategory.braiding_naturality_right_assoc,
        ← comp_whiskerRight_assoc, sq.fac_left])
    (by
      rw [const_comp]
      exact ((ι₀_comp_assoc _ _).trans ((congrArg (sq.lift ≫ ·)
        (altSlice.ι₀_pointCylinder _)).trans (comp_const _ _))).symm)
    (fun m b _ hbA => by
      let a : (A : SSet.{u}) _⦋0⦌ := ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA _⟩
      have e : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ (β_ _ _).hom ≫
          f ▷ Δ[1] ≫ altSlice.pointCylinder c =
            CartesianMonoidalCategory.lift (SSet.const (f.app _ a)) (𝟙 Δ[1]) ≫ altSlice.pointCylinder c := by
        simp only [← Category.assoc]
        congr 1
        ext d t
        · exact NatTrans.naturality_apply f _ a
        · rfl
      refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_) (he m b hbA)
      exact (component_eq_app_σ (altSlice.pointCylinder c) _).symm.trans
        (congrArg SSet.yonedaEquiv e.symm))
  obtain ⟨F, hF⟩ := altSlice.exists_map_of_cylinder c ((β_ B Δ[1]).hom ≫ l)
    (by rw [← Category.assoc]; exact hl₀)
  refine ⟨F, altSlice.pointCylinder_hom_ext c ?_, ?_⟩
  · rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hF, ← Category.assoc,
      BraidedCategory.braiding_naturality_left, Category.assoc, hlA]
    simp
  · have h := ι₁ ≫= (hF =≫ q)
    rw [Category.assoc, Category.assoc, ι₁_comp_assoc, ← Category.assoc ι₁,
      altSlice.ι₁_pointCylinder, hlp, SymmetricCategory.symmetry_assoc, ι₁_comp_assoc,
      altSlice.ι₁_pointCylinder, sq.fac_right] at h
    rw [Category.assoc, h]

namespace MarkedPair

variable {X S K L : SSet.{u}} (q : X ⟶ S) (c : X _⦋0⦌) (v : K ⟶ S)

/-- The values of the sections over `v`. -/
abbrev valuesOver : K ⊗ sectionsOver q v ⟶ X :=
  sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)

/-- The sections with arrows from `c` to their values, natural in the point of `K`. -/
abbrev sectionsUnder : SSet.{u} :=
  pullback ((ihom K).map (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)))
    (MonoidalClosed.curry (valuesOver q v))

namespace sectionsUnder

/-- The section of an object. -/
abbrev proj : sectionsUnder q c v ⟶ sectionsOver q v :=
  pullback.snd _ _

/-- The family of arrows from `c` of an object. -/
def family : K ⊗ sectionsUnder q c v ⟶ altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X) :=
  MonoidalClosed.uncurry (pullback.fst _ _)

variable {q c v}

/-- The arrows end at the values of the section. -/
@[reassoc]
theorem family_forget :
    family q c v ≫ altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X) =
      K ◁ proj q c v ≫ valuesOver q v := by
  rw [family, ← MonoidalClosed.uncurry_natural_right, pullback.condition,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

/-- A map to the sections and a family of arrows ending at its values give a map to the sections
under `c`. -/
theorem exists_lift (b : L ⟶ sectionsOver q v)
    (l : K ⊗ L ⟶ altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X))
    (h : l ≫ altSlice.forget _ = K ◁ b ≫ valuesOver q v) :
    ∃ g : L ⟶ sectionsUnder q c v, g ≫ proj q c v = b ∧ K ◁ g ≫ family q c v = l := by
  refine ⟨pullback.lift (MonoidalClosed.curry l) b ?_, pullback.lift_snd _ _ _, ?_⟩
  · rw [← MonoidalClosed.curry_natural_right, h, MonoidalClosed.curry_natural_left]
  · rw [family, ← MonoidalClosed.uncurry_natural_left, pullback.lift_fst,
      MonoidalClosed.uncurry_curry]

/-- Maps to the sections under `c` are determined by their sections and their arrows. -/
theorem hom_ext {g g' : L ⟶ sectionsUnder q c v} (h₁ : g ≫ proj q c v = g' ≫ proj q c v)
    (h₂ : K ◁ g ≫ family q c v = K ◁ g' ≫ family q c v) : g = g' := by
  refine pullback.hom_ext (MonoidalClosed.uncurry_injective ?_) h₁
  simpa only [family, MonoidalClosed.uncurry_natural_left] using h₂

/-- The sections under `c` are left fibred over the sections. -/
theorem leftFibrations_proj [Quasicategory X] : SSet.leftFibrations (proj q c v) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ _)
    (SSet.leftFibrations_ihom_map (altSlice.leftFibrations_forget _) K)

/-- A family of arrows over `v` that restricts to a map to the sections under `c`, along a map
that is surjective on vertices, comes from a map to these extending it. -/
theorem exists_lift_of_vertices {L' : SSet.{u}} (σ : L' ⟶ sectionsUnder q c v) (i : L' ⟶ L)
    (F : K ⊗ L ⟶ altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X))
    (hF : (F ≫ altSlice.forget _) ≫ q = fst K L ≫ v) (hi : K ◁ i ≫ F = K ◁ σ ≫ family q c v)
    (hsurj : Function.Surjective (i.app (op ⦋0⦌))) :
    ∃ τ : L ⟶ sectionsUnder q c v, i ≫ τ = σ := by
  have h : K ◁ i ≫ F ≫ altSlice.forget _ = K ◁ (σ ≫ proj q c v) ≫ valuesOver q v := by
    rw [reassoc_of% hi, family_forget, MonoidalCategory.whiskerLeft_comp_assoc]
  obtain ⟨sec, hsec⟩ := exists_hom_sectionsAt (g := fst K Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) (F ≫ altSlice.forget _) (by rw [baseAt_fst, hF])
    (fun e w => by
      obtain ⟨w', rfl⟩ : ∃ w', i.app (op ⦋0⦌) w' = w := hsurj w
      have key : ∀ z : (K ⊗ L' : SSet.{u}).obj (op ⦋1⦌),
          (K ◁ (σ ≫ proj q c v) ≫ valuesOver q v).app _ z =
            (F ≫ altSlice.forget _).app _ ((K ◁ i).app _ z) := fun z => by
        rw [← h, NatTrans.comp_app_apply]
      refine Eq.mp (congrArg (IsCoCartesianEdge q) ((key (e, L'.σ 0 w')).trans
        (congrArg ((F ≫ altSlice.forget _).app _) ?_)))
        ((whiskerLeft_sectionFamily_spec (σ ≫ proj q c v)).2 e w')
      exact Prod.ext rfl (σ_naturality_apply i 0 w'))
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_lift (c := c) sec F hsec.symm
  refine ⟨τ, hom_ext (sectionsAt_hom_ext ?_) ?_⟩
  · rw [Category.assoc, hτ₁, MonoidalCategory.whiskerLeft_comp_assoc, hsec, h]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hτ₂, hi]

/-- **Free sections**: if `c` lies over an initial vertex, an object whose arrows out of `c` are
coCartesian is strongly initial. -/
theorem isStronglyInitial_of_isCoCartesianEdge [Quasicategory S] [InnerFibration q]
    (hc : IsStronglyInitial (q.app _ c)) {y : (sectionsUnder q c v) _⦋0⦌}
    (hy : ∀ x : K _⦋0⦌, IsCoCartesianEdge q
      (homotopyEdge (altSlice.pointCylinder c) ((family q c v).app _ (x, y))).edge) :
    IsStronglyInitial y := by
  intro n σ hσ
  let A : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := (∂Δ[n + 1]).preimage (snd K Δ[n + 1])
  have hA : ∀ z, z ∈ A.obj (op ⦋0⦌) := fun z => by
    change z.2 ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    trivial
  let j : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2))
  have hj : j ≫ K ◁ ∂Δ[n + 1].ι = A.ι := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      rfl
  let j' : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (K ◁ ∂Δ[n + 1].ι) (by rintro d _ ⟨x, rfl⟩; exact x.2.2)
  have hj'ι : j' ≫ A.ι = K ◁ ∂Δ[n + 1].ι := Subcomplex.lift_ι _ _
  have hj'j : j' ≫ j = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, reassoc_of% hj'ι, whiskerLeft_fst, Category.id_comp]
    · rw [← cancel_mono ∂Δ[n + 1].ι]
      rfl
  obtain ⟨f, hf⟩ : ∃ f : (A : SSet.{u}) ⟶ altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X),
      f = j ≫ K ◁ σ ≫ family q c v := ⟨_, rfl⟩
  have hfq : f ≫ altSlice.forget _ ≫ q = A.ι ≫ fst _ _ ≫ v := by
    simp only [hf, Category.assoc, family_forget_assoc, sectionFamily_comp, baseAt_fst,
      whiskerLeft_fst_assoc]
    rw [← hj, Category.assoc, whiskerLeft_fst_assoc]
  obtain ⟨F, hFA, hFq⟩ := altSlice.exists_extension_of_isCoCartesianEdge hc A hA f
    (fst K Δ[n + 1] ≫ v) hfq fun m b hbA => by
      let a : (A : SSet.{u}) _⦋0⦌ :=
        ⟨(K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA _⟩
      have h₀ : (j.app _ a).2 = boundaryVertex n 0 := by
        have hsur : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hbA h
        obtain ⟨i, hi⟩ := hsur 0
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => le_antisymm ?_ (Fin.zero_le _))
        exact ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le
      have hfa : f.app _ a = (family q c v).app _ ((j.app _ a).1, y) := by
        rw [hf]
        exact congrArg ((family q c v).app _) (Prod.ext rfl ((congrArg (σ.app _) h₀).trans hσ))
      change IsCoCartesianEdge q (homotopyEdge (altSlice.pointCylinder c) (f.app _ a)).edge
      rw [hfa]
      exact hy _
  have hFσ : K ◁ ∂Δ[n + 1].ι ≫ F = K ◁ σ ≫ family q c v := by
    rw [← hj'ι, Category.assoc, hFA]
    simp only [hf, reassoc_of% hj'j]
  obtain ⟨τ, hτ⟩ := exists_lift_of_vertices σ ∂Δ[n + 1].ι F hFq hFσ fun w => ⟨⟨w, by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩, rfl⟩
  exact ⟨τ, hτ⟩

end sectionsUnder

end MarkedPair

end InfinityCat

end
