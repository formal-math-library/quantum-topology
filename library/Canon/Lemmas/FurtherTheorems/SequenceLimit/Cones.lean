/-
Contractibility of mapping cones in the high degrees.
-/
import Canon.Lemmas.BarNatan.Cone
import Canon.Lemmas.FurtherTheorems.SequenceLimit.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-!
# Mapping cones that are contractible in the high degrees

If two of the source, the target and the mapping cone of a chain map are contractible from some
degrees on, so is the third, and likewise for the cones in a triangle that commutes up to homotopy.
A chain map whose cone is contractible after a degree becomes one whose cone is contractible in that
degree too when an object is attached to its source.

## Main results

* `FurtherTheorems.SequenceLimit.isContractibleOn_target`, `isContractibleOn_source`,
  `isContractibleOn_cone`: two out of three.
* `FurtherTheorems.SequenceLimit.isContractibleOn_cone_left`, `isContractibleOn_cone_right`: triangles.
* `FurtherTheorems.SequenceLimit.exists_attach`: an object attached.
-/

open CategoryTheory Limits Pretriangulated HomologicalComplex CochainComplex

noncomputable section

namespace FurtherTheorems.SequenceLimit

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A contraction after a degree splits the differential that leaves this degree. -/
theorem d_comp_contraction {K : CochainComplex C ℤ} {m : ℤ} {s : ∀ i j, K.X i ⟶ K.X j}
    (hs : ∀ i ∈ Set.Ici (m + 1), (Homotopy.nullHomotopicMap s).f i = 𝟙 (K.X i)) :
    K.d m (m + 1) ≫ s (m + 1) m ≫ K.d m (m + 1) = K.d m (m + 1) := by
  have e := K.d m (m + 1) ≫= ((Homotopy.nullHomotopicMap_f (k₂ := m) (k₀ := m + 1 + 1) rfl rfl
    s).symm.trans (hs (m + 1) Set.self_mem_Ici))
  simpa using e

/-- A complex that is contractible after a degree is contractible there too if all cycles of
endomorphisms there are boundaries. -/
theorem isContractibleOn_Ici_of_forall {K : CochainComplex C ℤ} {m : ℤ}
    (hK : K.IsContractibleOn (Set.Ici (m + 1)))
    (h : ∀ u : K.X m ⟶ K.X m, u ≫ K.d m (m + 1) = 0 → ∃ v, u = v ≫ K.d (m - 1) m) :
    K.IsContractibleOn (Set.Ici m) := by
  obtain ⟨s, hs⟩ := hK
  obtain ⟨v, hv⟩ := h (𝟙 _ - K.d m (m + 1) ≫ s (m + 1) m) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, d_comp_contraction hs, sub_self])
  refine ⟨Function.update s m (Function.update (s m) (m - 1) v), fun i hi => ?_⟩
  rw [Homotopy.nullHomotopicMap_f (sub_add_cancel i 1) rfl, Function.update_of_ne (by
    simp only [Set.mem_Ici] at hi; omega)]
  rcases (show m ≤ i from hi).eq_or_lt with rfl | hi
  · rw [Function.update_self, Function.update_self, ← hv, add_sub_cancel]
  · rw [Function.update_of_ne hi.ne', ← Homotopy.nullHomotopicMap_f (sub_add_cancel i 1) rfl s]
    exact hs i hi

/-- A shifted complex is contractible on the shifted degrees. -/
theorem isContractibleOn_shift {K : CochainComplex C ℤ} {m m' : ℤ} (n : ℤ) (hm : m + n = m')
    (h : K.IsContractibleOn (Set.Ici m')) : (K⟦n⟧).IsContractibleOn (Set.Ici m) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i j => n.negOnePow • s (i + n) (j + n), fun i hi => ?_⟩
  have hi' : m ≤ i := hi
  refine (Homotopy.nullHomotopicMap_f (sub_add_cancel i 1) rfl _).trans ?_
  change (n.negOnePow • K.d (i + n) (i + 1 + n)) ≫ (n.negOnePow • s (i + 1 + n) (i + n)) +
    (n.negOnePow • s (i + n) (i - 1 + n)) ≫ (n.negOnePow • K.d (i - 1 + n) (i + n)) = 𝟙 _
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
    one_smul]
  exact (Homotopy.nullHomotopicMap_f (show i - 1 + n + 1 = i + n by ring)
    (show i + n + 1 = i + 1 + n by ring) s).symm.trans
    (hs (i + n) (by simp only [Set.mem_Ici]; omega))

section Cone

variable [HasBinaryBiproducts C] {K L M : CochainComplex C ℤ}

/-- **The target of a chain map** is contractible on a set of degrees on which the source and the
mapping cone are. -/
theorem isContractibleOn_target (g : K ⟶ L) {U : Set ℤ} (hK : K.IsContractibleOn U)
    (hg : (mappingCone g).IsContractibleOn U) : L.IsContractibleOn U := by
  obtain ⟨s, hs⟩ := hK
  obtain ⟨h, hh⟩ := hg
  replace hs := fun i hi => (Homotopy.nullHomotopicMap_f (sub_add_cancel i 1) rfl s).symm.trans
    (hs i hi)
  replace hh := fun i hi => (Homotopy.nullHomotopicMap_f (sub_add_cancel i 1) rfl h).symm.trans
    (hh i hi)
  -- a chain map in the degrees of `U` the other way
  let ψ : ∀ i, L.X i ⟶ K.X i := fun i =>
    (mappingCone.inr g).f i ≫ h i (i - 1) ≫ (mappingCone.fst g).1.v (i - 1) i (by omega)
  have eψ : ∀ i j (hij : i + 1 = j),
      (mappingCone.inr g).f j ≫ h j i ≫ (mappingCone.fst g).1.v i j hij = ψ j := fun i j hij => by
    obtain rfl : i = j - 1 := by omega
    rfl
  have hψ : ∀ i ∈ U, ψ i ≫ K.d i (i + 1) = L.d i (i + 1) ≫ ψ (i + 1) := fun i hi => by
    have h₁ := congrArg (fun x => (mappingCone.inr g).f i ≫ x ≫
      (mappingCone.fst g).1.v i (i + 1) rfl) (hh i hi)
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.id_comp,
      mappingCone.inr_f_fst_v, mappingCone.d_fst_v', HomologicalComplex.Hom.comm_assoc,
      Preadditive.comp_neg, eψ] at h₁
    simp only [ψ, Category.assoc]
    exact (add_neg_eq_zero.1 h₁).symm
  refine ⟨fun i j => (mappingCone.inr g).f i ≫ h i j ≫ (mappingCone.snd g).v j j (add_zero j) +
    ψ i ≫ s i j ≫ g.f j, fun i hi => ?_⟩
  have h₁ := congrArg (fun x => (mappingCone.inr g).f i ≫ x ≫
    (mappingCone.snd g).v i i (add_zero i)) (hh i hi)
  have h₂ := congrArg (fun x => ψ i ≫ x ≫ g.f i) (hs i hi)
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Category.id_comp,
    mappingCone.inr_f_snd_v, mappingCone.d_snd_v', HomologicalComplex.Hom.comm_assoc] at h₁ h₂
  rw [Homotopy.nullHomotopicMap_f (sub_add_cancel i 1) rfl, ← h₁]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
  rw [← reassoc_of% (hψ i hi)]
  have e : (mappingCone.inr g).f i ≫ h i (i - 1) ≫ (mappingCone.fst g).1.v (i - 1) i (by omega) ≫
      g.f i = ψ i ≫ g.f i := by simp only [ψ, Category.assoc]
  rw [e, ← h₂, g.comm (i - 1) i]
  abel

/-- **The mapping cone** is contractible from a degree on from which the target is and from after
which the source is. -/
theorem isContractibleOn_cone (f : K ⟶ L) {m : ℤ} (hK : K.IsContractibleOn (Set.Ici (m + 1)))
    (hL : L.IsContractibleOn (Set.Ici m)) : (mappingCone f).IsContractibleOn (Set.Ici m) :=
  isContractibleOn_target (mappingCone.inr f) hL
    ((isContractibleOn_shift 1 rfl hK).of_homotopyEquiv (mappingCone.rotateHomotopyEquiv f))

/-- **The source of a chain map** is contractible from a degree on from which the target is and
from before which the mapping cone is. -/
theorem isContractibleOn_source (f : K ⟶ L) {m : ℤ} (hL : L.IsContractibleOn (Set.Ici (m + 1)))
    (hf : (mappingCone f).IsContractibleOn (Set.Ici m)) : K.IsContractibleOn (Set.Ici (m + 1)) :=
  (isContractibleOn_shift (-1) (add_neg_cancel_right m 1)
    ((isContractibleOn_cone (mappingCone.inr f) hL hf).of_homotopyEquiv
      (mappingCone.rotateHomotopyEquiv f).symm)).of_homotopyEquiv
        (.ofIso ((shiftFunctorCompIsoId (CochainComplex C ℤ) (1 : ℤ) (-1) (by omega)).app K))

variable [HasZeroObject C]

/-- Homotopic chain maps have homotopy equivalent mapping cones. -/
theorem nonempty_homotopyEquiv_mappingCone {f g : K ⟶ L} (H : Homotopy f g) :
    Nonempty (HomotopyEquiv (mappingCone f) (mappingCone g)) := by
  obtain ⟨e, -⟩ := mappingCone.homotopyEquivalences_mapOfHomotopy (φ₁ := f) (φ₂ := g) (a := 𝟙 K)
    (b := 𝟙 L) ((Homotopy.ofEq (Category.comp_id f)).trans
      (H.trans (.ofEq (Category.id_comp g).symm))) ⟨.refl _, rfl⟩ ⟨.refl _, rfl⟩
  exact ⟨e⟩

/-- **Cones in a triangle that commutes up to homotopy**: the cone of the second side is
contractible where that of the composition is and from after where that of the first is. -/
theorem isContractibleOn_cone_right (f : K ⟶ L) (g : L ⟶ M) {h : K ⟶ M} (H : Homotopy (f ≫ g) h)
    {m : ℤ} (hf : (mappingCone f).IsContractibleOn (Set.Ici (m + 1)))
    (hh : (mappingCone h).IsContractibleOn (Set.Ici m)) :
    (mappingCone g).IsContractibleOn (Set.Ici m) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_mappingCone H
  exact (isContractibleOn_cone (mappingConeCompTriangle f g).mor₁ hf
    (hh.of_homotopyEquiv e.symm)).of_homotopyEquiv (mappingConeCompHomotopyEquiv f g).symm

/-- **Cones in a triangle that commutes up to homotopy**: the cone of the first side is contractible
where that of the composition is and from before where that of the second is. -/
theorem isContractibleOn_cone_left (f : K ⟶ L) (g : L ⟶ M) {h : K ⟶ M} (H : Homotopy (f ≫ g) h)
    {m : ℤ} (hg : (mappingCone g).IsContractibleOn (Set.Ici m))
    (hh : (mappingCone h).IsContractibleOn (Set.Ici (m + 1))) :
    (mappingCone f).IsContractibleOn (Set.Ici (m + 1)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_mappingCone H
  exact isContractibleOn_source (mappingConeCompTriangle f g).mor₁ (hh.of_homotopyEquiv e.symm)
    (hg.of_homotopyEquiv (mappingConeCompHomotopyEquiv f g))

omit [HasZeroObject C] in
/-- The inclusion into a mapping cone is an isomorphism in the degrees in which the source of the
chain map vanishes, shifted by one. -/
theorem isIso_inr_f (f : K ⟶ L) {i : ℤ} (h : IsZero (K.X (i + 1))) :
    IsIso ((mappingCone.inr f).f i) :=
  ⟨(mappingCone.snd f).v i i (add_zero i), mappingCone.inr_f_snd_v f i, by
    rw [← mappingCone.id_X f i (i + 1) rfl,
      h.eq_of_tgt ((mappingCone.fst f).1.v i (i + 1) rfl) 0, zero_comp, zero_add]⟩

open HomComplex in
/-- An object attached to the source of a chain map along a cycle of the mapping cone, which becomes
a boundary. -/
theorem exists_attachCell {W K : CochainComplex C ℤ} (w : W ⟶ K) {m : ℤ} {F : C}
    (a : F ⟶ W.X (m + 1)) (b : F ⟶ K.X m) (ha : a ≫ W.d (m + 1) (m + 1 + 1) = 0)
    (hab : a ≫ w.f (m + 1) + b ≫ K.d m (m + 1) = 0) :
    ∃ (W' : CochainComplex C ℤ) (ι : W ⟶ W') (w' : W' ⟶ K), ι ≫ w' = w ∧
      (∀ i, i ≠ m → IsIso (ι.f i)) ∧ (∀ i, i ≠ m → IsZero (W.X i) → IsZero (W'.X i)) ∧
      ∃ c : F ⟶ (mappingCone w').X (m - 1), c ≫ (mappingCone w').d (m - 1) m =
        a ≫ ι.f (m + 1) ≫ (mappingCone.inl w').v (m + 1) m (by omega) +
          b ≫ (mappingCone.inr w').f m := by
  let S := (singleFunctor C (m + 1)).obj F
  let φ : S ⟶ W := (Cocycle.fromSingleMk a (add_zero (m + 1)) _ rfl ha).homOf
  have hφ : Cochain.ofHom φ = Cochain.fromSingleMk a (add_zero (m + 1)) :=
    Cocycle.cochain_ofHom_homOf_eq_coe _
  let α : Cochain S K (-1) := -Cochain.fromSingleMk b (by omega)
  have hα : δ (-1) 0 α = Cochain.ofHom (φ ≫ w) := by
    rw [Cochain.ofHom_comp, hφ, ← Cochain.fromSingleMk_postcomp, eq_neg_of_add_eq_zero_left hab,
      Cochain.fromSingleMk_neg, δ_neg, Cochain.δ_fromSingleMk _ _ _ (m + 1) (add_zero _)]
  refine ⟨mappingCone φ, mappingCone.inr φ, mappingCone.desc φ α w hα,
    mappingCone.inr_desc _ _ _ _, fun i hi => isIso_inr_f φ ?_, fun i hi h =>
      (mappingCone.isZero_X_iff φ i).2 ⟨?_, h⟩, ?_⟩
  · exact isZero_single_obj_X _ _ _ _ (by omega)
  · exact isZero_single_obj_X _ _ _ _ (by omega)
  · let e : F ≅ S.X (m + 1) := (singleObjXSelf (.up ℤ) (m + 1) F).symm
    have h₁ : φ.f (m + 1) = e.inv ≫ a := (Cochain.ofHom_v φ (m + 1)).symm.trans
      ((Cochain.congr_v hφ (m + 1) (m + 1) (add_zero _)).trans (Cochain.fromSingleMk_v _ _))
    have h₂ : α.v (m + 1) m (by omega) = -(e.inv ≫ b) :=
      congrArg Neg.neg (Cochain.fromSingleMk_v _ _)
    refine ⟨-(e.hom ≫ (mappingCone.inl φ).v (m + 1) m (by omega) ≫
      (mappingCone.inl _).v m (m - 1) (by omega)), ?_⟩
    have h₃ : S.d (m + 1) (m + 1 + 1) = 0 := single_obj_d _ _ _ _ _
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, Preadditive.comp_sub,
      h₁, h₂, h₃,
      mappingCone.inl_v_d _ m (m - 1) (m + 1) (by omega) (by omega),
      mappingCone.inl_v_d_assoc _ (m + 1) m (m + 1 + 1) (by omega) (by omega),
      mappingCone.inl_v_desc_f_assoc, zero_comp, sub_zero, Iso.hom_inv_id_assoc]
    abel

/-- **Attaching an object** to the source of a chain map whose cone is contractible after a degree
makes the cone contractible in that degree too. -/
theorem exists_attach {W : CochainComplex C ℤ} (w : W ⟶ K) {m : ℤ}
    (hw : (mappingCone w).IsContractibleOn (Set.Ici (m + 1))) :
    ∃ (W' : CochainComplex C ℤ) (ι : W ⟶ W') (w' : W' ⟶ K), ι ≫ w' = w ∧
      (∀ i, i ≠ m → IsIso (ι.f i)) ∧ (∀ i, i ≠ m → IsZero (W.X i) → IsZero (W'.X i)) ∧
      (mappingCone w').IsContractibleOn (Set.Ici m) := by
  obtain ⟨h, hh⟩ := id hw
  let p : (mappingCone w).X m ⟶ (mappingCone w).X m :=
    𝟙 _ - (mappingCone w).d m (m + 1) ≫ h (m + 1) m
  have hp : p ≫ (mappingCone w).d m (m + 1) = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, d_comp_contraction hh, sub_self]
  obtain ⟨W', ι, w', hι, hiso, hzero, c, hc⟩ := exists_attachCell w
    (p ≫ (mappingCone.fst w).1.v m (m + 1) rfl) (p ≫ (mappingCone.snd w).v m m (add_zero m)) (by
      rw [Category.assoc, ← neg_eq_zero, ← Preadditive.comp_neg,
        ← mappingCone.d_fst_v w m (m + 1) (m + 1 + 1) rfl rfl, reassoc_of% hp, zero_comp]) (by
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add,
        ← mappingCone.d_snd_v w m (m + 1) rfl, reassoc_of% hp, zero_comp])
  refine ⟨W', ι, w', hι, hiso, hzero, isContractibleOn_Ici_of_forall ?_ fun u hu => ?_⟩
  · refine isContractibleOn_cone_right ι w' (.ofEq hι) ?_ hw
    exact isContractibleOn_mappingCone ι fun i hi => hiso i (by omega)
  · let j : mappingCone w ⟶ mappingCone w' :=
      mappingCone.map w w' ι (𝟙 K) (by rw [Category.comp_id, hι])
    have hj' : ∀ i, j.f i = (mappingCone.fst w).1.v i (i + 1) rfl ≫ ι.f (i + 1) ≫
        (mappingCone.inl w').v (i + 1) i (by omega) +
          (mappingCone.snd w).v i i (add_zero i) ≫ (mappingCone.inr w').f i := fun i =>
      (mappingCone.desc_f w _ _ _ i (i + 1) rfl).trans (by simp)
    have hj : ∀ i, m ≤ i → IsIso (j.f i) := fun i hi => by
      have := hiso (i + 1) (by omega)
      refine ⟨(mappingCone.fst w').1.v i (i + 1) rfl ≫ inv (ι.f (i + 1)) ≫
        (mappingCone.inl w).v (i + 1) i (by omega) +
          (mappingCone.snd w').v i i (add_zero i) ≫ (mappingCone.inr w).f i, ?_, ?_⟩
      · rw [hj', ← mappingCone.id_X w i (i + 1) rfl]
        simp
      · rw [hj', ← mappingCone.id_X w' i (i + 1) rfl]
        simp
    have hc' : c ≫ (mappingCone w').d (m - 1) m = p ≫ j.f m := by
      rw [hc, hj', Preadditive.comp_add, Category.assoc, Category.assoc]
    have h₁ := hj m le_rfl
    have h₂ := hj (m + 1) (by omega)
    have hu' : (u ≫ inv (j.f m)) ≫ (mappingCone w).d m (m + 1) = 0 := by
      rw [← cancel_mono (j.f (m + 1)), Category.assoc, ← j.comm, Category.assoc,
        IsIso.inv_hom_id_assoc, hu, zero_comp]
    have hp' : (u ≫ inv (j.f m)) ≫ p = u ≫ inv (j.f m) := by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc (u ≫ _), hu', zero_comp,
        sub_zero]
    exact ⟨(u ≫ inv (j.f m)) ≫ c, by
      rw [Category.assoc, hc', ← Category.assoc, hp', Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]⟩

end Cone

end FurtherTheorems.SequenceLimit

end
