/-
The Euler characteristic of a surface off loops through one point.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionEulerFlow
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.FiniteIntersection
import Canon.Lemmas.Surface.ArcPlane

/-!
# Surfaces off loops through one point

A closed set of a space lowers its Euler characteristic when it is removed.  By the
Mayer–Vietoris sequence the amounts for two sets add up to those for their union and their
intersection.  A point and an arc of a surface lower it by one, so `m` loops that meet in one point
alone lower it by `1 - m`.

## Main definitions

* `Surface.LowersEuler K a`: removing the closed set `K` lowers the Euler characteristic by `a`.

## Main results

* `Surface.LowersEuler.union`: two sets.
* `Surface.lowersEuler_arc`: arcs.
* `Surface.lowersEuler_loops`: loops through one point.
-/

open Set Function Topology AlgebraicTopology

noncomputable section

namespace Surface

variable {X : Type} [TopologicalSpace X] {K L : Set X} {a b c : ℤ}

/-- Removing the closed set `K` lowers the Euler characteristic by `a`. -/
structure LowersEuler (K : Set X) (a : ℤ) : Prop where
  isClosed : IsClosed K
  exists_isHomologyFinite : ∃ N, IsHomologyFinite ↥Kᶜ N
  eq : eulerCharacteristic ↥Kᶜ = eulerCharacteristic X - a

/-- Removing nothing. -/
theorem lowersEuler_empty {N : ℕ} (hX : IsHomologyFinite X N) : LowersEuler (∅ : Set X) 0 := by
  let e : X ≃ₜ ↥(∅ᶜ : Set X) :=
    (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr compl_empty.symm)
  exact ⟨isClosed_empty, ⟨N, hX.of_homeomorph e⟩, by
    rw [← eulerCharacteristic_eq_of_homeomorph e, sub_zero]⟩

/-- **The amounts for two closed sets** add up to those for their union and intersection. -/
theorem LowersEuler.union (hK : LowersEuler K a) (hL : LowersEuler L b)
    (hI : LowersEuler (K ∩ L) c) : LowersEuler (K ∪ L) (a + b - c) := by
  obtain ⟨N₁, f₁⟩ := hK.exists_isHomologyFinite
  obtain ⟨N₂, f₂⟩ := hL.exists_isHomologyFinite
  obtain ⟨N₃, f₃⟩ := hI.exists_isHomologyFinite
  have hc := hI.eq
  rw [compl_inter] at f₃ hc
  set N := max (max N₁ N₂) N₃
  replace f₁ : IsHomologyFinite ↥Kᶜ N := f₁.mono (by simp [N])
  replace f₂ : IsHomologyFinite ↥Lᶜ N := f₂.mono (by simp [N])
  replace f₃ : IsHomologyFinite ↥(Kᶜ ∪ Lᶜ) N := f₃.mono (by simp [N])
  let eK : ↥(Subtype.val ⁻¹' Kᶜ : Set ↥(Kᶜ ∪ Lᶜ)) ≃ₜ ↥Kᶜ :=
    SingularHomology.subspaceHomeomorph _ subset_union_left fun _ => Iff.rfl
  let eL : ↥(Subtype.val ⁻¹' Lᶜ : Set ↥(Kᶜ ∪ Lᶜ)) ≃ₜ ↥Lᶜ :=
    SingularHomology.subspaceHomeomorph _ subset_union_right fun _ => Iff.rfl
  let eI : ↥((Subtype.val ⁻¹' Kᶜ : Set ↥(Kᶜ ∪ Lᶜ)) ∩ Subtype.val ⁻¹' Lᶜ) ≃ₜ ↥(Kᶜ ∩ Lᶜ) :=
    SingularHomology.subspaceHomeomorph _ (inter_subset_left.trans subset_union_left)
      fun _ => Iff.rfl
  have f₄ := (IsHomologyFinite.inter_of_cover (SingularHomology.interior_preimage_union_eq_univ
    Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl) f₃ (f₁.of_homeomorph eK.symm)
    (f₂.of_homeomorph eL.symm)).of_homeomorph eI
  have h := (f₁.union_of_isOpen hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl f₂ f₄).2
  rw [hc, hK.eq, hL.eq, ← compl_union] at h
  rw [← compl_union] at f₄
  exact ⟨hK.isClosed.union hL.isClosed, ⟨N, f₄⟩, by omega⟩

/-- The integral singular homology of a space. -/
private abbrev homologyZ (n : ℕ) (Y : Type) [TopologicalSpace Y] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n : CategoryTheory.Functor (ModuleCat.{0} ℤ)
    (CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} ℤ))).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)

/-- A module whose identity vanishes. -/
private theorem subsingleton_of_id_eq_zero {M : ModuleCat.{0} ℤ}
    (h : CategoryTheory.CategoryStruct.id M = 0) : Subsingleton M := by
  have h' : ∀ x : M, x = 0 := fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  exact ⟨fun x y => (h' x).trans (h' y).symm⟩

/-- The higher homology of a space with at most one point. -/
private theorem subsingleton_homologyZ (Y : Type) [TopologicalSpace Y] [Subsingleton Y] {n : ℕ}
    (hn : n ≠ 0) : Subsingleton (homologyZ n Y) := by
  haveI : TotallyDisconnectedSpace ↑(TopCat.of Y) :=
    ⟨fun _ _ _ x _ y _ => Subsingleton.elim (α := Y) x y⟩
  have h : CategoryTheory.Limits.IsZero (homologyZ n Y) := by
    apply isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    exact hn
  exact subsingleton_of_id_eq_zero (h.eq_of_src _ _)

/-- The homology in degree zero of a space with at most one point. -/
private theorem nonempty_homologyZ_iso (Y : Type) [TopologicalSpace Y] [Subsingleton Y] :
    Nonempty (CategoryTheory.Iso (homologyZ 0 Y)
      (CategoryTheory.Limits.sigmaObj fun _ : Y => ModuleCat.of ℤ (ULift.{0} ℤ))) := by
  haveI : TotallyDisconnectedSpace ↑(TopCat.of Y) :=
    ⟨fun _ _ _ x _ y _ => Subsingleton.elim (α := Y) x y⟩
  exact ⟨by apply singularHomologyFunctorZeroOfTotallyDisconnectedSpace⟩

/-- The rational rank of a free abelian group does not depend on the way it is made a module. -/
private theorem toNat_rank_int {M : Type} [AddCommGroup M] (i j : Module ℤ M) {k : ℕ}
    (hf : @Module.Free ℤ M _ _ i) (h : @Module.finrank ℤ M _ _ i = k) :
    Cardinal.toNat (Module.rank ℚ (@TensorProduct ℤ _ ℚ M _ _ _ j)) = k := by
  have hij : i = j := (AddCommGroup.uniqueIntModule.uniq i).trans
    (AddCommGroup.uniqueIntModule.uniq j).symm
  subst hij
  have h2 : Module.finrank ℚ (TensorProduct ℤ ℚ M) = Module.finrank ℤ M := by
    apply Module.finrank_baseChange
  exact h2.trans h

/-- The Euler characteristic of a space with homology in degree zero alone. -/
private theorem euler_of_subsingleton {Y : Type} [TopologicalSpace Y] {k : ℕ}
    (h : ∀ n, n ≠ 0 → Subsingleton (homologyZ n Y)) (hf : Module.Free ℤ (homologyZ 0 Y))
    (h0 : Module.finrank ℤ (homologyZ 0 Y) = k) : eulerCharacteristic Y = (k : ℤ) := by
  have hb : ∀ n, n ≠ 0 → Cardinal.toNat (bettiNumber n Y) = 0 := fun n hn => by
    haveI := h n hn
    have h1 : Module.finrank ℤ (homologyZ n Y) = 0 := Module.finrank_zero_of_subsingleton
    have hf1 : Module.Free ℤ (homologyZ n Y) := inferInstance
    unfold bettiNumber
    set_option backward.isDefEq.respectTransparency false in exact toNat_rank_int _ _ hf1 h1
  have hb0 : Cardinal.toNat (bettiNumber 0 Y) = k := by
    unfold bettiNumber
    set_option backward.isDefEq.respectTransparency false in exact toNat_rank_int _ _ hf h0
  unfold eulerCharacteristic
  refine (finsum_eq_single _ 0 fun n hn => ?_).trans ?_
  · simp [hb n hn]
  · simp [hb0]

/-- A contractible space has the homology of a point. -/
private theorem euler_contractible (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] :
    IsHomologyFinite Y 1 ∧ eulerCharacteristic Y = 1 := by
  constructor
  · apply isHomologyFinite_of_contractibleSpace
  · obtain ⟨e⟩ : Nonempty (ContinuousMap.HomotopyEquiv Y Unit) := ContractibleSpace.hequiv_unit Y
    obtain ⟨i⟩ := nonempty_homologyZ_iso Unit
    have j : CategoryTheory.Iso (homologyZ 0 Unit) (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
      i.trans (CategoryTheory.Limits.coproductUniqueIso
        (fun _ : Unit => ModuleCat.of ℤ (ULift.{0} ℤ)))
    have h1 : Module.finrank ℤ (homologyZ 0 Unit) = Module.finrank ℤ (ULift.{0} ℤ) :=
      j.toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℤ (ULift.{0} ℤ) = 1 :=
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).finrank_eq.trans (Module.finrank_self ℤ)
    haveI : Module.Free ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
      Module.Free.of_equiv (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).symm
    have hf : Module.Free ℤ (homologyZ 0 Unit) := Module.Free.of_equiv j.toLinearEquiv.symm
    exact (eulerCharacteristic_eq_of_homotopyEquiv e).trans ((euler_of_subsingleton
      (fun _ hn => subsingleton_homologyZ Unit hn) hf (h1.trans h2)).trans Nat.cast_one)

/-- The empty space has no homology. -/
private theorem euler_isEmpty (Y : Type) [TopologicalSpace Y] [IsEmpty Y] :
    IsHomologyFinite Y 1 ∧ eulerCharacteristic Y = 0 := by
  have h : ∀ n, Subsingleton (homologyZ n Y) := fun n => by
    by_cases hn : n = 0
    · subst hn
      obtain ⟨e⟩ := nonempty_homologyZ_iso Y
      have he : e.inv = 0 :=
        CategoryTheory.Limits.Sigma.hom_ext _ _ fun y => (IsEmpty.false y).elim
      exact subsingleton_of_id_eq_zero
        (e.hom_inv_id.symm.trans (by rw [he, CategoryTheory.Limits.comp_zero]))
    · exact subsingleton_homologyZ Y hn
  constructor
  · constructor
    · intro n
      haveI := h n
      exact Module.Finite.of_surjective (0 : ℤ →ₗ[ℤ] homologyZ n Y)
        fun x => ⟨0, Subsingleton.elim _ _⟩
    · intro n _
      exact h n
  · haveI := h 0
    have h0 : Module.finrank ℤ (homologyZ 0 Y) = 0 := Module.finrank_zero_of_subsingleton
    have hf : Module.Free ℤ (homologyZ 0 Y) := inferInstance
    exact (euler_of_subsingleton (fun n _ => h n) hf h0).trans Nat.cast_zero

/-- A set of a product with the line whose fibres are star-shaped about one height. -/
private theorem nonempty_fiberEquiv {Y : Type} [TopologicalSpace Y] {P : Set Y} {W : Set (Y × ℝ)}
    (c : ℝ) (h1 : ∀ p ∈ W, p.1 ∈ P) (h2 : ∀ y ∈ P, (y, c) ∈ W)
    (h3 : ∀ p ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, (p.1, (1 - s) * p.2 + s * c) ∈ W) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥W ↥P) := by
  let f : C(↥W, ↥P) := ⟨fun p => ⟨p.1.1, h1 _ p.2⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(↥P, ↥W) := ⟨fun y => ⟨(y.1, c), h2 _ y.2⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun q => ⟨(q.2.1.1, (1 - (q.1 : ℝ)) * q.2.1.2 + (q.1 : ℝ) * c),
        h3 _ q.2.2 _ q.1.2⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun p => Subtype.ext (Prod.ext rfl (by simp))
      map_one_left := fun p => Subtype.ext (Prod.ext rfl (by simp [f, g])) }⟩
  · exact ContinuousMap.Homotopic.refl _

/-- The intersection of two open sets. -/
private theorem isHomologyFinite_inter {Y : Type} [TopologicalSpace Y] {U V : Set Y} {N : ℕ}
    (hU : IsOpen U) (hV : IsOpen V) (f : IsHomologyFinite ↥(U ∪ V) N)
    (f₁ : IsHomologyFinite ↥U N) (f₂ : IsHomologyFinite ↥V N) :
    IsHomologyFinite ↥(U ∩ V) N := by
  let eK : ↥(Subtype.val ⁻¹' U : Set ↥(U ∪ V)) ≃ₜ ↥U :=
    SingularHomology.subspaceHomeomorph _ subset_union_left fun _ => Iff.rfl
  let eL : ↥(Subtype.val ⁻¹' V : Set ↥(U ∪ V)) ≃ₜ ↥V :=
    SingularHomology.subspaceHomeomorph _ subset_union_right fun _ => Iff.rfl
  let eI : ↥((Subtype.val ⁻¹' U : Set ↥(U ∪ V)) ∩ Subtype.val ⁻¹' V) ≃ₜ ↥(U ∩ V) :=
    SingularHomology.subspaceHomeomorph _ (inter_subset_left.trans subset_union_left)
      fun _ => Iff.rfl
  exact (IsHomologyFinite.inter_of_cover (SingularHomology.interior_preimage_union_eq_univ
    U V hU hV) f (f₁.of_homeomorph eK.symm) (f₂.of_homeomorph eL.symm)).of_homeomorph eI

/-- One piece of an open cover, when the space, the other piece and the intersection are of finite
type. -/
private theorem isHomologyFinite_of_cover {Y : Type} [TopologicalSpace Y] {A B : Set Y} {N : ℕ}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : ∀ y, y ∈ A ∨ y ∈ B) (fY : IsHomologyFinite Y N)
    (fB : IsHomologyFinite ↥B N) (fI : IsHomologyFinite ↥(A ∩ B) N) :
    ∃ n, IsHomologyFinite ↥A n := by
  have key : ∀ t s : ℝ, 0 < t → s ∈ Icc (0 : ℝ) 1 → 0 < (1 - s) * t + s := by
    intro t s ht hs
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) ht.le) h0
  let U : Set (Y × ℝ) := {p | p.1 ∈ A ∨ 0 < p.2}
  let V : Set (Y × ℝ) := {p | p.1 ∈ A ∨ p.2 < 0}
  let W : Set (Y × ℝ) := Prod.fst ⁻¹' B ∩ V
  have hU : IsOpen U :=
    (hA.preimage continuous_fst).union (isOpen_lt continuous_const continuous_snd)
  have hV : IsOpen V :=
    (hA.preimage continuous_fst).union (isOpen_lt continuous_snd continuous_const)
  have hW : IsOpen W := (hB.preimage continuous_fst).inter hV
  have hU3 : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, (p.1, (1 - s) * p.2 + s * 1) ∈ U := by
    intro p hp s hs
    rcases hp with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have := key p.2 s h hs
      show 0 < (1 - s) * p.2 + s * 1
      linarith
  have hV3 : ∀ p ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, (p.1, (1 - s) * p.2 + s * (-1)) ∈ V := by
    intro p hp s hs
    rcases hp with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have := key (-p.2) s (neg_pos.2 h) hs
      show (1 - s) * p.2 + s * (-1) < 0
      linarith
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have fu : IsHomologyFinite ↥(univ : Set Y) N := fY.of_homeomorph (Homeomorph.Set.univ Y).symm
  obtain ⟨eU⟩ := nonempty_fiberEquiv (P := (univ : Set Y)) (W := U) 1 (fun _ _ => mem_univ _)
    (fun _ _ => Or.inr one_pos) hU3
  obtain ⟨eV⟩ := nonempty_fiberEquiv (P := (univ : Set Y)) (W := V) (-1) (fun _ _ => mem_univ _)
    (fun _ _ => Or.inr hneg) hV3
  obtain ⟨eW⟩ := nonempty_fiberEquiv (P := B) (W := W) (-1) (fun _ hp => hp.1)
    (fun _ hy => ⟨hy, Or.inr hneg⟩) (fun p hp s hs => ⟨hp.1, hV3 p hp.2 s hs⟩)
  have hUV : ∀ p : Y × ℝ, p ∈ U → p ∈ V → p.1 ∈ A := by
    intro p h h'
    rcases h with h | h
    · exact h
    · rcases h' with h' | h'
      · exact h'
      · exact absurd h' (lt_asymm h)
  obtain ⟨eI⟩ := nonempty_fiberEquiv (P := A ∩ B) (W := U ∩ W) 0
    (fun p hp => ⟨hUV p hp.1 hp.2.2, hp.2.1⟩)
    (fun _ hy => ⟨Or.inl hy.1, hy.2, Or.inl hy.1⟩)
    (fun p hp _ _ => ⟨Or.inl (hUV p hp.1 hp.2.2), hp.2.1, Or.inl (hUV p hp.1 hp.2.2)⟩)
  obtain ⟨eA⟩ := nonempty_fiberEquiv (P := A) (W := U ∩ V) 0
    (fun p hp => hUV p hp.1 hp.2) (fun _ hy => ⟨Or.inl hy, Or.inl hy⟩)
    (fun p hp _ _ => ⟨Or.inl (hUV p hp.1 hp.2), Or.inl (hUV p hp.1 hp.2)⟩)
  have fU : IsHomologyFinite ↥U N := fu.of_homotopyEquiv eU
  have fV : IsHomologyFinite ↥V N := fu.of_homotopyEquiv eV
  have fW : IsHomologyFinite ↥W N := fB.of_homotopyEquiv eW
  have fUW : IsHomologyFinite ↥(U ∩ W) N := fI.of_homotopyEquiv eI
  have h := (fU.union_of_isOpen hU hW fW fUW).1
  have hUW : U ∪ W = U ∪ V := by
    refine Subset.antisymm (union_subset_union_right _ inter_subset_right) ?_
    rintro p (hp | hp)
    · exact Or.inl hp
    · rcases hAB p.1 with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr ⟨h', hp⟩
  rw [hUW] at h
  exact ⟨_, (isHomologyFinite_inter hU hV h (fU.mono (by omega))
    (fV.mono (by omega))).of_homotopyEquiv eA.symm⟩

/-- Removing a closed set which lies in a plane of the space. -/
private theorem eulerCharacteristic_compl_of_chart {N M : ℕ} (hX : IsHomologyFinite X N)
    {e : ℂ → X} (he : IsOpenEmbedding e) {K : Set ℂ} (hK : IsClosed (e '' K))
    (hf : IsHomologyFinite ↥Kᶜ M) :
    (∃ n, IsHomologyFinite ↥(e '' K)ᶜ n) ∧
      eulerCharacteristic ↥(e '' K)ᶜ = eulerCharacteristic X - 1 + eulerCharacteristic ↥Kᶜ := by
  have hcov : ∀ y, y ∈ (e '' K)ᶜ ∨ y ∈ range e := fun y => by
    by_cases h : y ∈ e '' K
    · exact Or.inr (image_subset_range _ _ h)
    · exact Or.inl h
  have hu : (e '' K)ᶜ ∪ range e = univ := eq_univ_of_forall hcov
  have hi : (e '' K)ᶜ ∩ range e = e '' Kᶜ := by
    rw [image_compl_eq_range_diff_image he.injective, diff_eq, inter_comm]
  obtain ⟨g1, g2⟩ := euler_contractible ℂ
  have fB : IsHomologyFinite ↥(range e) 1 := g1.of_homeomorph he.toIsEmbedding.toHomeomorph
  have cB := eulerCharacteristic_eq_of_homeomorph he.toIsEmbedding.toHomeomorph
  have fI : IsHomologyFinite ↥((e '' K)ᶜ ∩ range e) M := by
    rw [hi]
    exact hf.of_homeomorph (he.toIsEmbedding.homeomorphImage _)
  have cI := eulerCharacteristic_eq_of_homeomorph (he.toIsEmbedding.homeomorphImage Kᶜ)
  have cX := eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X)
  obtain ⟨k, fA⟩ := isHomologyFinite_of_cover (N := N + 1 + M) hK.isOpen_compl he.isOpen_range
    hcov (hX.mono (by omega)) (fB.mono (by omega)) (fI.mono (by omega))
  have fA' : IsHomologyFinite ↥(e '' K)ᶜ (k + 1 + M) := fA.mono (by omega)
  have h := (fA'.union_of_isOpen hK.isOpen_compl he.isOpen_range (fB.mono (by omega))
    (fI.mono (by omega))).2
  rw [hu, hi] at h
  exact ⟨⟨k, fA⟩, by omega⟩

/-- The plane less a point has Euler characteristic zero. -/
private theorem eulerCharacteristic_compl_origin :
    IsHomologyFinite ↥({(0 : ℂ)}ᶜ : Set ℂ) 3 ∧
      eulerCharacteristic ↥({(0 : ℂ)}ᶜ : Set ℂ) = 0 := by
  let S : Set ℂ := Complex.slitPlane
  let V : Set ℂ := {z | -z ∈ Complex.slitPlane}
  let P : Set ℂ := {z | 0 < z.im}
  let Q : Set ℂ := {z | z.im < 0}
  have hS : IsOpen S := Complex.isOpen_slitPlane
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage continuous_neg
  have hP : IsOpen P := isOpen_lt continuous_const Complex.continuous_im
  have hQ : IsOpen Q := isOpen_lt Complex.continuous_im continuous_const
  haveI : ContractibleSpace ↥S :=
    Complex.starConvex_one_slitPlane.contractibleSpace ⟨1, Complex.one_mem_slitPlane⟩
  haveI : ContractibleSpace ↥P :=
    (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
  haveI : ContractibleSpace ↥Q :=
    (convex_halfSpace_im_lt 0).contractibleSpace ⟨-Complex.I, by simp⟩
  haveI : IsEmpty ↥(P ∩ Q) :=
    ⟨fun z => lt_asymm (show 0 < z.1.im from z.2.1) (show z.1.im < 0 from z.2.2)⟩
  let eV : ↥V ≃ₜ ↥S := (Homeomorph.neg ℂ).subtype fun _ => Iff.rfl
  obtain ⟨fS, cS⟩ := euler_contractible ↥S
  obtain ⟨fP, cP⟩ := euler_contractible ↥P
  obtain ⟨fQ, cQ⟩ := euler_contractible ↥Q
  obtain ⟨fE, cE⟩ := euler_isEmpty ↥(P ∩ Q)
  have fV : IsHomologyFinite ↥V 1 := fS.of_homeomorph eV.symm
  have cV := eulerCharacteristic_eq_of_homeomorph eV
  have hI : S ∩ V = P ∪ Q := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      replace h1 := Complex.mem_slitPlane_iff.1 h1
      replace h2 := Complex.mem_slitPlane_iff.1 (show -z ∈ Complex.slitPlane from h2)
      rw [Complex.neg_re, Complex.neg_im] at h2
      have h0 : z.im ≠ 0 := fun h => by
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · linarith
          · exact h2 (by rw [h, neg_zero])
        · exact h1 h
      rcases lt_or_gt_of_ne h0 with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro h
      have h0 : z.im ≠ 0 := by
        rcases h with h | h
        · exact (show 0 < z.im from h).ne'
        · exact (show z.im < 0 from h).ne
      exact ⟨Complex.mem_slitPlane_iff.2 (Or.inr h0), show -z ∈ Complex.slitPlane from
        Complex.mem_slitPlane_iff.2 (Or.inr (by rw [Complex.neg_im]; exact neg_ne_zero.2 h0))⟩
  have hU : S ∪ V = {(0 : ℂ)}ᶜ := by
    ext z
    constructor
    · rintro (h | h) h0
      · exact Complex.slitPlane_ne_zero h h0
      · exact Complex.slitPlane_ne_zero (show -z ∈ Complex.slitPlane from h)
          (by rw [show z = 0 from h0, neg_zero])
    · intro h
      by_cases hi : z.im = 0
      · have hr : z.re ≠ 0 := fun hr => h (show z = 0 from Complex.ext hr hi)
        rcases lt_or_gt_of_ne hr with hr | hr
        · exact Or.inr (show -z ∈ Complex.slitPlane from Complex.mem_slitPlane_iff.2
            (Or.inl (by rw [Complex.neg_re]; exact neg_pos.2 hr)))
        · exact Or.inl (Complex.mem_slitPlane_iff.2 (Or.inl hr))
      · exact Or.inl (Complex.mem_slitPlane_iff.2 (Or.inr hi))
  obtain ⟨h1, h2⟩ := fP.union_of_isOpen hP hQ fQ fE
  rw [← hI] at h1 h2
  have fS' : IsHomologyFinite ↥S 2 := fS.mono (by omega)
  obtain ⟨h3, h4⟩ := fS'.union_of_isOpen hS hV (fV.mono (by omega)) (h1.mono (by omega))
  rw [hU] at h3 h4
  exact ⟨h3.mono (by omega), by omega⟩

/-- Around every point of a surface there is a plane. -/
private theorem exists_planeChart [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (x : X) :
    ∃ e : ℂ → X, IsOpenEmbedding e ∧ e 0 = x := by
  let c : OpenPartialHomeomorph X ℂ := (chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph
  have hx : x ∈ c.source := by simp [c]
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 c.open_target (c x) (c.map_source hx)
  let b : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (c x) r
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbt : b.target = Metric.ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hb0 : b 0 = c x := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hs : (b.trans c.symm).source = univ := by
    refine eq_univ_of_forall fun z => ?_
    have hz : z ∈ b.source := hbs ▸ mem_univ z
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hz, hb (hbt ▸ b.map_source hz)⟩
  exact ⟨b.trans c.symm, (b.trans c.symm).to_isOpenEmbedding hs,
    (congrArg c.symm hb0).trans (c.left_inv hx)⟩

/-- The plane less a segment has Euler characteristic zero. -/
theorem eulerCharacteristic_compl_segment :
    IsHomologyFinite ↥((Complex.ofReal '' Icc 0 1)ᶜ) 3 ∧
      eulerCharacteristic ↥((Complex.ofReal '' Icc 0 1)ᶜ) = 0 := by
  obtain ⟨e⟩ : Nonempty (ContinuousMap.HomotopyEquiv
      ↥((Complex.ofReal '' Icc 0 1)ᶜ) ↥({(0 : ℂ)}ᶜ : Set ℂ)) := by
    refine FloerAnalysis.MorseCount.nonempty_homotopyEquiv_of_push
      (fun z hz h0 => hz ⟨0, by simp, h0.symm⟩) (fun p : ℝ × ℂ => (1 + p.1 / ‖p.2‖) • p.2)
      (fun p hp => ?_) (fun z _ => by simp)
      (fun s hs z hz => smul_ne_zero (by have := hs.1; positivity) hz) ?_ ?_
    · have h0 : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 hp.2
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h0))
    · rintro s hs z hz ⟨t, ht, h⟩
      have h1 : (1 : ℝ) ≤ 1 + s / ‖z‖ := by linarith [div_nonneg hs.1 (norm_nonneg z)]
      refine hz ⟨t / (1 + s / ‖z‖), ⟨div_nonneg ht.1 (by linarith),
        (div_le_one (by linarith)).2 (ht.2.trans h1)⟩, ?_⟩
      rw [Complex.ofReal_div, h, Complex.real_smul, mul_div_cancel_left₀]
      exact Complex.ofReal_ne_zero.2 (by linarith)
    · rintro z hz ⟨t, ht, h⟩
      have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
      have h1 := congrArg norm h
      rw [Complex.norm_real, norm_smul, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ h0.ne'] at h1
      linarith [ht.2]
  obtain ⟨h1, h2⟩ := eulerCharacteristic_compl_origin
  exact ⟨h1.of_homotopyEquiv e, (eulerCharacteristic_eq_of_homotopyEquiv e).trans h2⟩

variable [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {N : ℕ}
  (hX : IsHomologyFinite X N)
include hX

/-- A point of a surface lowers the Euler characteristic by one. -/
theorem lowersEuler_singleton (x : X) : LowersEuler {x} 1 := by
  obtain ⟨e, he, he0⟩ := exists_planeChart x
  have h0 : e '' {0} = {x} := by rw [image_singleton, he0]
  obtain ⟨h1, h2⟩ := eulerCharacteristic_compl_of_chart hX he (h0 ▸ isClosed_singleton)
    eulerCharacteristic_compl_origin.1
  rw [h0] at h1 h2
  exact ⟨isClosed_singleton, h1, by rw [h2, eulerCharacteristic_compl_origin.2, add_zero]⟩

/-- **An arc of a surface** lowers the Euler characteristic by one. -/
theorem lowersEuler_arc {γ : ℝ → X} {s t : ℝ} (hst : s < t) (hc : ContinuousOn γ (Icc s t))
    (hi : InjOn γ (Icc s t)) : LowersEuler (γ '' Icc s t) 1 := by
  let φ : ℝ → ℝ := fun u => (t - s) * u + s
  have hφ : φ '' Icc 0 1 = Icc s t := by
    rw [show φ = fun u => (t - s) * u + s from rfl, image_affine_Icc' (sub_pos.2 hst)]
    simp
  have hφi : Injective φ := fun u v h =>
    mul_left_cancel₀ (sub_pos.2 hst).ne' (add_right_cancel h)
  obtain ⟨f, hf, -, -, -, him⟩ := exists_segmentChart (fun x : X =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩)
    (γ := γ ∘ φ) (hc.comp (by fun_prop) (mapsTo_iff_image_subset.2 hφ.le))
    (hi.comp hφi.injOn (mapsTo_iff_image_subset.2 hφ.le)) isOpen_univ (mapsTo_univ _ _)
  rw [image_comp, hφ] at him
  have hcl : IsClosed (γ '' Icc s t) := (isCompact_Icc.image_of_continuousOn hc).isClosed
  obtain ⟨h1, h2⟩ := eulerCharacteristic_compl_of_chart hX hf (him ▸ hcl)
    eulerCharacteristic_compl_segment.1
  rw [him] at h1 h2
  exact ⟨hcl, h1, by rw [h2, eulerCharacteristic_compl_segment.2, add_zero]⟩

/-- A loop of a surface does not change the Euler characteristic. -/
theorem lowersEuler_loop {γ : ℝ → X} (hc : Continuous γ) (h0 : γ 0 = γ 1)
    (hi : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ u = γ v → u = v) :
    LowersEuler (γ '' Icc 0 1) 0 := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1 : InjOn γ (Icc 0 (1 / 2)) := fun u hu v hv h => by
    rcases hu.1.eq_or_lt with rfl | hu0
    · rcases hv.1.eq_or_lt with rfl | hv0
      · rfl
      · exact (hi v ⟨hv0, by linarith [hv.2]⟩ 0 (by simp) h.symm).symm
    · exact hi u ⟨hu0, by linarith [hu.2]⟩ v ⟨hv.1, by linarith [hv.2]⟩ h
  have h2 : InjOn γ (Icc (1 / 2) 1) := fun u hu v hv h => by
    rcases hu.2.eq_or_lt with rfl | hu0
    · rcases hv.2.eq_or_lt with rfl | hv0
      · rfl
      · exact (hi v ⟨by linarith [hv.1], hv0⟩ 1 (by simp) h.symm).symm
    · exact hi u ⟨by linarith [hu.1], hu0⟩ v ⟨by linarith [hv.1], hv.2⟩ h
  have hI : γ '' Icc 0 (1 / 2) ∩ γ '' Icc (1 / 2) 1 = {γ 0} ∪ {γ (1 / 2)} := by
    refine Subset.antisymm ?_ (union_subset (singleton_subset_iff.2
      ⟨⟨0, by norm_num, rfl⟩, 1, by norm_num, h0.symm⟩) (singleton_subset_iff.2
      ⟨⟨1 / 2, by norm_num, rfl⟩, 1 / 2, by norm_num, rfl⟩))
    rintro _ ⟨⟨u, hu, rfl⟩, v, hv, h⟩
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact Or.inl rfl
    · have := hi u ⟨hu0, by linarith [hu.2]⟩ v ⟨by linarith [hv.1], hv.2⟩ h.symm
      exact Or.inr (congrArg γ (le_antisymm hu.2 (this ▸ hv.1)))
  have hd : ({γ 0} : Set X) ∩ {γ (1 / 2)} = ∅ := by
    rw [singleton_inter_eq_empty, mem_singleton_iff]
    exact fun h => hm.1.ne' (hi _ hm 0 (by simp) h.symm)
  have h3 := (lowersEuler_singleton hX (γ 0)).union (lowersEuler_singleton hX (γ (1 / 2)))
    (hd ▸ lowersEuler_empty hX)
  have h4 := (lowersEuler_arc hX (by norm_num) hc.continuousOn h1).union
    (lowersEuler_arc hX (by norm_num) hc.continuousOn h2) (hI ▸ h3)
  rw [← image_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h4
  simpa using h4

/-- **Loops through one point** lower the Euler characteristic by one less their number. -/
theorem lowersEuler_loops {κ : Type*} [Finite κ] [Nonempty κ] {g : κ → ℝ → X} {w : X}
    (hc : ∀ i, Continuous (g i)) (h0 : ∀ i, g i 0 = w) (h1 : ∀ i, g i 1 = w)
    (hi : ∀ i k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g i u = g k v → i = k ∧ u = v) :
    LowersEuler (⋃ i, g i '' Icc 0 1) (1 - Nat.card κ) := by
  classical
  have := Fintype.ofFinite κ
  have h : ∀ s : Finset κ, s.Nonempty → LowersEuler (⋃ i ∈ s, g i '' Icc 0 1) (1 - s.card) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using lowersEuler_loop hX (hc i) ((h0 i).trans (h1 i).symm)
        fun u hu v hv h => (hi i i u hu v hv h).2
    | cons i s his hs ih =>
      have hI : g i '' Icc 0 1 ∩ ⋃ k ∈ s, g k '' Icc 0 1 = {w} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, by simp, h0 i⟩, ?_⟩)
        · rintro _ ⟨⟨u, hu, rfl⟩, hx⟩
          obtain ⟨k, hk, v, hv, h⟩ := mem_iUnion₂.1 hx
          by_contra hw
          have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 fun h' => hw (h' ▸ h0 i),
            lt_of_le_of_ne hu.2 fun h' => hw (h' ▸ h1 i)⟩
          exact his ((hi i k u hu' v hv h.symm).1 ▸ hk)
        · obtain ⟨k, hk⟩ := hs
          exact mem_iUnion₂.2 ⟨k, hk, 0, by simp, h0 k⟩
      have h2 := (lowersEuler_loop hX (hc i) ((h0 i).trans (h1 i).symm)
        fun u hu v hv h => (hi i i u hu v hv h).2).union ih (hI ▸ lowersEuler_singleton hX w)
      rw [Finset.cons_eq_insert, Finset.set_biUnion_insert, Finset.card_insert_of_notMem his]
      convert h2 using 1
      push_cast
      ring
  simpa using h Finset.univ Finset.univ_nonempty

end Surface

end
