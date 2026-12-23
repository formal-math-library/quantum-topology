import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Devissage
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreSections
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Finitely many sections inject into a push

Let `π : U ⟶ B` be a map from a prestack over `W_dR` and let finitely many sections of `π` have
their images in disjoint cut-out loci to which crystals supported in them restrict faithfully.
The restrictions of a crystal `M` to the sections map to its push by the unit.  These maps are
jointly injective in a degree of a homological functor once the push of the part of `M` off the
sections has nothing one degree below, and jointly surjective once it has nothing in that degree.

## Main results

* `LanglandsTheory.injective_sum_of_sections`: the statement.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack Kashiwara

/-- A map out of a finite sum is inverted by an additive functor if one component is and the
other summands are killed. -/
theorem isIso_map_biproductDesc {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {ι : Type} [Finite ι] {N : ι → C} [HasBiproduct N]
    {M : C} (f : ∀ j, N j ⟶ M) (i : ι) [IsIso (F.map (f i))]
    (h : ∀ j, j ≠ i → IsZero (F.obj (N j))) : IsIso (F.map (biproduct.desc f)) := by
  let _ := Fintype.ofFinite ι
  have hι : IsIso (F.map (biproduct.ι N i)) := by
    refine ⟨F.map (biproduct.π N i), by rw [← F.map_comp, biproduct.ι_π_self, F.map_id], ?_⟩
    rw [← F.map_id, ← biproduct.total, F.map_sum, Finset.sum_eq_single i]
    · rw [F.map_comp]
    · intro j _ hj
      rw [F.map_comp, (h j hj).eq_of_tgt (F.map (biproduct.π N j)) 0, zero_comp]
    · simp
  have : IsIso (F.map (biproduct.ι N i) ≫ F.map (biproduct.desc f)) := by
    rw [← F.map_comp, biproduct.ι_desc]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map (biproduct.ι N i)) _

/-- An additive functor kills a finite sum if it kills the summands. -/
private theorem isZero_map_finiteSum {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {ι : Type} [Fintype ι] (N : ι → C) [HasBiproduct N]
    (h : ∀ j, IsZero (F.obj (N j))) : IsZero (F.obj (⨁ N)) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biproduct.total, F.map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [F.map_comp, (h j).eq_of_tgt (F.map (biproduct.π N j)) 0, zero_comp]

section Cone

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  [HasZeroObject C]
  [HasZeroObject D] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {ι : Type} [Fintype ι] {N : ι → C} [HasBiproduct N]
  {M X : C} {u : ∀ j, N j ⟶ M} {g : M ⟶ X} {δ : X ⟶ (⨁ N)⟦(1 : ℤ)⟧}
  (hT : Triangle.mk (biproduct.desc u) g δ ∈ distTriang C)

include hT

/-- Where all summands but one vanish and that one carries everything, the cone of their sum
vanishes. -/
theorem homologicalKernel_cone_desc (K : C ⥤ AddCommGrpCat.{v}) [K.IsHomological] (i : ι)
    {Z : C} {g' : M ⟶ Z} {δ' : Z ⟶ (N i)⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk (u i) g' δ' ∈ distTriang C) (hi : K.homologicalKernel Z)
    (hz : ∀ j, j ≠ i → K.homologicalKernel (N j)) : K.homologicalKernel X := by
  let _ := Functor.ShiftSequence.tautological K ℤ
  have hu := (K.mem_homologicalKernel_trW_iff (u i)).1 (ObjectProperty.trW.mk _ hT' hi)
  refine (K.homologicalKernel.trW_iff_of_distinguished _ hT).1
    ((K.mem_homologicalKernel_trW_iff _).2 fun n => ?_)
  have : IsIso ((shiftFunctor _ n ⋙ K).map (u i)) := hu n
  exact isIso_map_biproductDesc (shiftFunctor _ n ⋙ K) u i fun j hj => hz j hj n

/-- Where all summands vanish, the cone of a sum is the target. -/
theorem isZero_cone_desc_iff (K : C ⥤ AddCommGrpCat.{v}) [K.IsHomological]
    (hz : ∀ j, K.homologicalKernel (N j)) (n : ℤ) :
    IsZero (K.obj (X⟦n⟧)) ↔ IsZero (K.obj (M⟦n⟧)) := by
  let _ := Functor.ShiftSequence.tautological K ℤ
  have hS : ∀ m, IsZero ((K.shift m).obj (⨁ N)) := fun m =>
    isZero_map_finiteSum (shiftFunctor _ m ⋙ K) N fun j => hz j m
  have : Mono ((K.shift n).map g) :=
    (K.homologySequence_mono_shift_map_mor₂_iff _ hT n).2 ((hS _).eq_of_src _ _)
  have : Epi ((K.shift n).map g) :=
    (K.homologySequence_epi_shift_map_mor₂_iff _ hT n (n + 1) rfl).2 ((hS _).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((K.shift n).map g)
  exact (asIso ((K.shift n).map g)).isZero_iff.symm

/-- An exact functor and the `n`-th degree of a homological functor on its target make the images
of the summands jointly injective, resp. surjective, once they kill the cone one degree below,
resp. in the same degree. -/
theorem injective_sum_map_desc (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated]
    (F : D ⥤ AddCommGrpCat.{v}) [F.IsHomological] (n : ℤ) {A : ι → D}
    (a : ∀ j, A j ⟶ L.obj (N j)) [∀ j, IsIso (a j)] (κ : ∀ j, A j ⟶ L.obj M)
    (hκ : ∀ j, κ j = a j ≫ L.map (u j)) :
    (IsZero (F.obj ((L.obj X)⟦n - 1⟧)) →
      Function.Injective fun x : ∀ j, F.obj ((A j)⟦n⟧) => ∑ j, F.map ((κ j)⟦n⟧' ) (x j)) ∧
    (IsZero (F.obj ((L.obj X)⟦n⟧)) →
      Function.Surjective fun x : ∀ j, F.obj ((A j)⟦n⟧) => ∑ j, F.map ((κ j)⟦n⟧' ) (x j)) := by
  let _ := Functor.ShiftSequence.tautological F ℤ
  have hLT := L.map_distinguished _ hT
  let F₀ := shiftFunctor D n ⋙ F
  let G := L ⋙ F₀
  have hx : ∀ x : ∀ j, F₀.obj (A j), ∑ j, F₀.map (κ j) (x j) =
      G.map (biproduct.desc u) (∑ j, G.map (biproduct.ι N j) (F₀.map (a j) (x j))) := fun x => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hκ j, ← biproduct.ι_desc u j, L.map_comp]
      simp only [G, Functor.comp_map, F₀.map_comp, ConcreteCategory.comp_apply]
  refine ⟨fun hX x x' hxx => ?_, fun hX z => ?_⟩
  · have : Mono (G.map (biproduct.desc u)) :=
      (F.homologySequence_mono_shift_map_mor₁_iff _ hLT (n - 1) n (sub_add_cancel n 1)).2
        (hX.eq_of_src _ _)
    have h₁ := (AddCommGrpCat.mono_iff_injective _).1 this
      (((hx x).symm.trans hxx).trans (hx x'))
    classical
    funext i
    have h₂ := congrArg (G.map (biproduct.π N i)) h₁
    simp only [map_sum, ← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp] at h₂
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at h₂
    · simp only [biproduct.ι_π_self, CategoryTheory.Functor.map_id, Category.comp_id] at h₂
      exact (AddCommGrpCat.mono_iff_injective (F₀.map (a i))).1 inferInstance h₂
    all_goals first | (intro j _ hj; simp [biproduct.ι_π_ne _ hj]) | simp
  · have : Epi (G.map (biproduct.desc u)) :=
      (F.homologySequence_epi_shift_map_mor₁_iff _ hLT n).2 (hX.eq_of_tgt _ _)
    obtain ⟨w, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).1 this z
    refine ⟨fun j => F₀.map (inv (a j)) (G.map (biproduct.π N j) w), (hx _).trans ?_⟩
    congr 1
    conv_rhs => rw [show w = G.map (𝟙 (⨁ N)) w by simp, ← biproduct.total]
    simp only [G.map_sum, G.map_comp]
    refine ((Finset.sum_congr rfl fun j _ => ?_).trans (map_sum (AddMonoidHom.mk'
      (fun φ : G.obj (⨁ N) ⟶ G.obj (⨁ N) => φ w) fun _ _ => rfl) _ _).symm)
    change _ = G.map (biproduct.ι N j) (G.map (biproduct.π N j) w)
    exact congrArg (G.map (biproduct.ι N j)) (Iso.inv_hom_id_apply (F₀.mapIso (asIso (a j))) _)

end Cone

section Push

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {U B : Prestack k}
  [HasShift (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh U : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (1 : ℤ)))
  [HasZeroObject (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})),
    T ∈ distTriang (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ↔ IsCofiberTriangle φ T)
  [HasShift (SSet.hoFunctor.obj (QCoh B : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh B : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh B : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh B : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh B : SSet.{u + 1}))]
  {ι : Type} [Fintype ι] {s : ι → (B ⟶ U)}
  {L : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ SSet.hoFunctor.obj (QCoh B : SSet.{u + 1})}
  {Q : SSet.hoFunctor.obj (QCoh B : SSet.{u + 1}) ⥤ SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})}
  [Q.CommShift ℤ] [Q.IsTriangulated]
  {P : ι → (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤
    SSet.hoFunctor.obj (QCoh B : SSet.{u + 1}))}
  [∀ i, (P i).CommShift ℤ] [∀ i, (P i).IsTriangulated]

include φ hdist in
/-- **Finitely many sections inject into a push.**  With `P i` the restriction to the `i`-th
section and `Q` the pullback along `π`, with left adjoint `L`, the units give maps from the
restrictions of `M` to `L M`; in the `n`-th degree of a homological functor these are jointly
injective, resp. surjective, when the push of the part of `M` off the sections has nothing one
degree below, resp. in that degree. -/
theorem injective_sum_of_sections (adj : L ⊣ Q) (e : ∀ i, Q ⋙ P i = 𝟭 _)
    (hP : ∀ i, P i = sheafPullback (s i)) {S O : ι → Set W.obj} (h : ∀ i, CutOut W (S i) (O i))
    (t : U ⟶ ClassicalPrestack.deRham W)
    (hS : ∀ i j, i ≠ j → S i ⊆ O j)
    (hmem : ∀ i (q : (dgPoints B : SSet.{u + 1}) _⦋0⦌),
      (dgPointsMap (s i)).app _ q ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)))
    (hbij : ∀ i, ∀ N : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}),
      (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i)), ∀ (d : ℤ) a,
        ((valueTuple U N.as.as y).obj a).toDGModule.HomologyVanishes d) →
      ∀ X, Function.Bijective fun f : N ⟶ X => (P i).map f)
    (M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))
    (F : SSet.hoFunctor.obj (QCoh B : SSet.{u + 1}) ⥤ AddCommGrpCat.{v}) [F.IsHomological]
    (n : ℤ) :
    ∃ C : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}),
      (∀ i, ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)), ∀ (d : ℤ) a,
        ((valueTuple U C.as.as y).obj a).toDGModule.HomologyVanishes d) ∧
      (∀ y, (∀ i, y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i))) → ∀ d : ℤ,
        (∀ a, ((valueTuple U C.as.as y).obj a).toDGModule.HomologyVanishes d) ↔
          ∀ a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes d) ∧
      (IsZero (F.obj ((L.obj C)⟦n - 1⟧)) →
        Function.Injective fun x : ∀ i, F.obj (((P i).obj M)⟦n⟧) => ∑ i, F.map
          (((P i).map (adj.unit.app M) ≫
            eqToHom (CategoryTheory.Functor.congr_obj (e i) (L.obj M)))⟦n⟧' ) (x i)) ∧
      (IsZero (F.obj ((L.obj C)⟦n⟧)) →
        Function.Surjective fun x : ∀ i, F.obj (((P i).obj M)⟦n⟧) => ∑ i, F.map
          (((P i).map (adj.unit.app M) ≫
            eqToHom (CategoryTheory.Functor.congr_obj (e i) (L.obj M)))⟦n⟧' ) (x i)) := by
  classical
  let _ : L.CommShift ℤ := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := quasicategory_dgAlgebra k
  choose N u hN₀ _ hu using fun i => (h i).exists_supportedPart t M
  have hN := fun i y hy n => homologyVanishes_of_mem_zeroSections (hN₀ i) (y := y) hy n
  obtain ⟨C, g, δ, hT⟩ := Pretriangulated.distinguished_cocone_triangle
    (C := SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (biproduct.desc u)
  -- at each dg point the homology of the values is additive and exact
  let R := fun y : (dgPoints U : SSet.{u + 1}) _⦋0⦌ => algebraOf ((dgPoints.algebra U).app _ y)
  have hR := fun y : (dgPoints U : SSet.{u + 1}) _⦋0⦌ =>
    CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra U).app _ y)
  have hhom := fun y => isHomological_valueHomology (hR y) φ (isStableCategory_qcoh U) hdist
  have hvan : ∀ y (X : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (n : ℤ),
      IsZero ((valueHomologyGroup (hR y)).obj (X⟦n⟧)) ↔
        ∀ a, ((valueTuple U X.as.as y).obj a).toDGModule.HomologyVanishes (-n) := fun y X n =>
    (isZero_valueHomology_shift_iff (hR y) φ (isStableCategory_qcoh U) X n).trans
      (forall_homologyVanishes_iff_pointValue (hR y) _ _).symm
  have hmemO : ∀ {i j}, i ≠ j →
      ∀ y, y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)) →
      y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O j)) := fun {i j} hij y hy =>
    hS i j hij hy
  -- the cone of the summand at a point of its locus
  have hcone : ∀ i (C' : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) g' δ',
      Triangle.mk (u i) g' δ' ∈ distTriang (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) →
      ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)), ∀ (d : ℤ) a,
        ((valueTuple U C'.as.as y).obj a).toDGModule.HomologyVanishes d :=
    fun i C' g' δ' hT' y hy d => (forall_homologyVanishes_iff_pointValue (hR y) _ d).2
      ((isZero_pointValue_iff (hR y) C'.as.as).1
        ((pointValue_triangle (hR y) φ hdist hT').1 (hu i (R y) y (hR y) hy)) d)
  refine ⟨C, fun i y hy d => ?_, fun y hy d => ?_, ?_⟩
  · -- on the i-th locus only the i-th summand is left, and it is the whole of `M`
    obtain ⟨C', g', δ', hT'⟩ := Pretriangulated.distinguished_cocone_triangle
      (C := SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (u i)
    simpa using (hvan y C (-d)).1 (homologicalKernel_cone_desc hT _ i hT'
      (fun n => (hvan y C' n).2 (hcone i C' g' δ' hT' y hy (-n)))
      (fun j hj n => (hvan y (N j) n).2 (hN j y (hmemO (Ne.symm hj) y hy) (-n))) (-d))
  · -- off all loci the summands are zero
    simpa using (hvan y C (-d)).symm.trans ((isZero_cone_desc_iff hT _
      (fun j n => (hvan y (N j) n).2 (hN j y (hy j) (-n))) (-d)).trans (hvan y M (-d)))
  -- the restriction of each summand to its section is its push
  have hiso : ∀ i, IsIso ((P i).map (u i)) := fun i => by
    obtain ⟨C', g', δ', hT'⟩ := Pretriangulated.distinguished_cocone_triangle
      (C := SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (u i)
    have hdet := (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange B).2.2
    refine (Triangle.isZero₃_iff_isIso₁ _ ((P i).map_distinguished _ hT')).1 ?_
    have hv := fun q => hcone i C' g' δ' hT' _ (hmem i q)
    obtain ⟨G, rfl⟩ : ∃ G : (QCoh U : SSet.{u + 1}) _⦋0⦌,
        (SSet.hoObj G : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) = C' :=
      SSet.Truncated.HomotopyCategory.mk_surjective C'
    change IsZero ((P i).obj (SSet.hoObj G))
    rw [hP i]
    exact (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh B) hdet _).2
      fun q d => forall_homologyVanishes_pullback (s i) G q d (hv q d)
  let κ := fun i (X : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) =>
    (P i).map (adj.unit.app X) ≫ eqToHom (CategoryTheory.Functor.congr_obj (e i) (L.obj X))
  have hκ : ∀ i {X X'} (f : X ⟶ X'), κ i X ≫ L.map f = (P i).map f ≫ κ i X' := fun i X X' f => by
    have hn : adj.unit.app X ≫ Q.map (L.map f) = f ≫ adj.unit.app X' :=
      (adj.unit.naturality f).symm
    have he := CategoryTheory.Functor.congr_hom (e i) (L.map f)
    simp only [Functor.comp_map, Functor.id_map] at he
    simp only [κ, ← (P i).map_comp_assoc, ← hn, (P i).map_comp, he, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hsum : ∀ i, IsIso (κ i (N i)) := fun i =>
    isIso_map_of_isUniversalArrowTo (e i) (hbij i (N i) fun y hy d => hN i y hy d)
      fun X => by
        simpa only [← adj.homEquiv_unit] using (adj.homEquiv (N i) X).bijective
  refine injective_sum_map_desc hT L F n (fun i => inv ((P i).map (u i)) ≫ κ i (N i)) _ fun i => ?_
  simp only [Category.assoc, hκ i (u i), IsIso.inv_hom_id_assoc]
  rfl

end Push

end LanglandsTheory

end
