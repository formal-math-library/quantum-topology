/-
Existence and uniqueness of limits of sequences of complexes.
-/
import Canon.Lemmas.FurtherTheorems.SequenceLimit.Cones
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Existence and uniqueness of limits of sequences of complexes

A sequence of complexes has a limit exactly when the homological orders of the cones of its maps
tend to infinity, and the limit is unique up to homotopy equivalence.  The limit is built from
homotopy equivalent complexes, each included in the next, that agree in each degree from a stage on.

## Main results

* `FurtherTheorems.SequenceLimit.isContractibleOn_univ_of_forall`: infinitely small complexes.
* `FurtherTheorems.SequenceLimit.isContractibleOn_Ioi_iff`: the order of a complex.
* `FurtherTheorems.SequenceLimit.exists_isSequenceLimit_iff`: existence.
* `FurtherTheorems.SequenceLimit.IsSequenceLimit.nonempty_homotopyEquiv`: uniqueness.
-/

open CategoryTheory Limits Pretriangulated HomologicalComplex CochainComplex

noncomputable section

namespace FurtherTheorems.SequenceLimit

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **A complex that is contractible from every degree on is contractible.** -/
theorem isContractibleOn_univ_of_forall (K : CochainComplex C ℤ)
    (hK : ∀ m, K.IsContractibleOn (Set.Ici m)) : K.IsContractibleOn Set.univ := by
  -- a contraction from the degree `-k` on, extended by one degree at a time
  have step : ∀ (k : ℕ) (h : ∀ i j, K.X i ⟶ K.X j), ∃ h' : ∀ i j, K.X i ⟶ K.X j,
      (∀ i ∈ Set.Ici (-k : ℤ), (Homotopy.nullHomotopicMap h).f i = 𝟙 (K.X i)) →
        (∀ i ∈ Set.Ici (-k : ℤ), ∀ j, h' i j = h i j) ∧
          ∀ i ∈ Set.Ici (-(k + 1 : ℕ) : ℤ), (Homotopy.nullHomotopicMap h').f i = 𝟙 (K.X i) := by
    intro k h
    by_cases hh : ∀ i ∈ Set.Ici (-k : ℤ), (Homotopy.nullHomotopicMap h).f i = 𝟙 (K.X i)
    · have e : insert (-(k + 1 : ℕ) : ℤ) (Set.Ici (-k : ℤ)) = Set.Ici (-(k + 1 : ℕ) : ℤ) := by
        ext i
        simp only [Set.mem_insert_iff, Set.mem_Ici]
        omega
      obtain ⟨h', h₁, h₂⟩ := exists_extend_contraction (U := Set.Ici (-k : ℤ))
        (t := (-(k + 1 : ℕ) : ℤ)) (by simp) (fun i j hij hi => by
          simp only [ComplexShape.up_Rel, Set.mem_Ici] at hij hi ⊢; omega) (fun j hj => by
          simp only [ComplexShape.up_Rel, Set.mem_Ici] at hj ⊢; omega) (e ▸ hK _) h hh
      exact ⟨h', fun _ => ⟨h₁, e ▸ h₂⟩⟩
    · exact ⟨h, fun hh' => absurd hh' hh⟩
  choose next hnext using step
  obtain ⟨s, hs⟩ := hK 0
  let H : ℕ → ∀ i j, K.X i ⟶ K.X j := fun k => Nat.rec s next k
  have hH : ∀ k : ℕ, ∀ i ∈ Set.Ici (-k : ℤ), (Homotopy.nullHomotopicMap (H k)).f i = 𝟙 (K.X i) := by
    intro k
    induction k with
    | zero => exact fun i hi => hs i (by simpa using hi)
    | succ k ih => exact (hnext k (H k) ih).2
  have hstab : ∀ k l : ℕ, k ≤ l → ∀ i ∈ Set.Ici (-k : ℤ), ∀ j, H l i j = H k i j := by
    intro k l hkl i hi j
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | succ l hkl ih =>
      refine ((hnext l (H l) (hH l)).1 i ?_ j).trans ih
      simp only [Set.mem_Ici] at hi ⊢
      omega
  refine ⟨fun i j => H (-i).toNat i j, fun i _ => ?_⟩
  have hi : i ∈ Set.Ici (-((-i).toNat : ℤ)) := by simp only [Set.mem_Ici]; omega
  have hn : (ComplexShape.up ℤ).next i = i + 1 := CochainComplex.next _ _
  rw [← hH _ i hi, nullHomotopicMap_f_apply, nullHomotopicMap_f_apply]
  congr 2
  exact (hstab (-(ComplexShape.up ℤ).next i).toNat (-i).toNat (by rw [hn]; omega) _
    (by simp only [Set.mem_Ici]; omega) _).symm

section Colimit

variable {B : ℕ → CochainComplex C ℤ} (ι : ∀ k, B k ⟶ B (k + 1))

/-- A sequence of complexes that is constant in a degree from a stage on. -/
theorem isEventuallyConstantFrom_of_isIso {i : ℤ} {N : ℕ}
    (h : ∀ k, N ≤ k → IsIso ((ι k).f i)) :
    (Functor.ofSequence ι ⋙ eval C (ComplexShape.up ℤ) i).IsEventuallyConstantFrom N := by
  intro k φ
  have hk : N ≤ k := leOfHom φ
  obtain rfl : φ = homOfLE hk := Subsingleton.elim _ _
  induction k, hk using Nat.le_induction with
  | base => exact inferInstanceAs (IsIso ((Functor.ofSequence ι ⋙ eval C _ i).map (𝟙 N)))
  | succ k hk ih =>
    have h₂ : IsIso ((Functor.ofSequence ι ⋙ eval C _ i).map (homOfLE (Nat.le_add_right k 1))) := by
      rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]
      exact h k hk
    have e : homOfLE (hk.trans k.le_succ) = homOfLE hk ≫ homOfLE (Nat.le_add_right k 1) := rfl
    rw [e, Functor.map_comp]
    exact IsIso.comp_isIso

/-- **The limit of a stabilising sequence of complexes** agrees in each degree with the late
stages, and is universal. -/
theorem exists_colimit (hι : ∀ i, ∃ N, ∀ k, N ≤ k → IsIso ((ι k).f i)) :
    ∃ (L : CochainComplex C ℤ) (t : ∀ k, B k ⟶ L), (∀ k, ι k ≫ t (k + 1) = t k) ∧
      (∀ i N, (∀ k, N ≤ k → IsIso ((ι k).f i)) → ∀ k, N ≤ k → IsIso ((t k).f i)) ∧
      ∀ (K : CochainComplex C ℤ) (g : ∀ k, B k ⟶ K), (∀ k, ι k ≫ g (k + 1) = g k) →
        ∃ h : L ⟶ K, ∀ k, t k ≫ h = g k := by
  let F := Functor.ofSequence ι
  have : ∀ i, HasColimit (F ⋙ eval C (ComplexShape.up ℤ) i) := fun i =>
    (isEventuallyConstantFrom_of_isIso ι (hι i).choose_spec).hasColimit
  refine ⟨colimit F, colimit.ι F, fun k => ?_, fun i N h k hk => ?_, fun K g hg => ?_⟩
  · rw [← colimit.w F (homOfLE (Nat.le_add_right k 1)), Functor.ofSequence_map_homOfLE_succ]
    rfl
  · exact (isEventuallyConstantFrom_of_isIso ι h).isIso_ι_of_isColimit'
      (isColimitOfPreserves (eval C (ComplexShape.up ℤ) i) (colimit.isColimit F)) k (homOfLE hk)
  · let c : Cocone F := ⟨K, NatTrans.ofSequence g fun k => by
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact (hg k).trans (Category.comp_id _).symm⟩
    exact ⟨colimit.desc F c, fun k => colimit.ι_desc c k⟩

end Colimit

section Small

variable [HasZeroObject C] [HasBinaryBiproducts C]

/-- A chain map whose cone is contractible from every degree on is a homotopy equivalence. -/
theorem homotopyEquivalences_of_forall {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hf : ∀ m, (mappingCone f).IsContractibleOn (Set.Ici m)) :
    homotopyEquivalences C (ComplexShape.up ℤ) f := by
  obtain ⟨h⟩ := (isContractibleOn_univ_of_forall _ hf).nonempty_homotopy
  rw [← isIso_quotient_map_iff_homotopyEquivalences]
  refine (Triangle.isZero₃_iff_isIso₁ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).1 ((IsZero.iff_id_eq_zero _).2 ?_)
  exact ((HomotopyCategory.quotient C _).map_id _).symm.trans
    ((HomotopyCategory.eq_of_homotopy _ _ h).trans (Functor.map_zero _ _ _))

/-- **A complex that is contractible from a degree on is homotopy equivalent to one that vanishes
there.** -/
theorem exists_homotopyEquiv_isZero (K : CochainComplex C ℤ) {m : ℤ}
    (hK : K.IsContractibleOn (Set.Ici m)) :
    ∃ L : CochainComplex C ℤ, (∀ i, m ≤ i → IsZero (L.X i)) ∧ Nonempty (HomotopyEquiv K L) := by
  -- complexes over `K` that vanish from `m` on, with smaller and smaller cones
  let St : ℕ → Type _ := fun j => {S : Σ W : CochainComplex C ℤ, W ⟶ K //
    (∀ i, m ≤ i → IsZero (S.1.X i)) ∧ (mappingCone S.2).IsContractibleOn (Set.Ici (m - j))}
  have step : ∀ j (S : St j), ∃ (S' : St (j + 1)) (ι : S.1.1 ⟶ S'.1.1), ι ≫ S'.1.2 = S.1.2 ∧
      ∀ i, m - j ≤ i → IsIso (ι.f i) := fun j ⟨⟨W, w⟩, hW, hw⟩ => by
    obtain ⟨W', ι, w', h, hiso, hzero, hw'⟩ := exists_attach w (m := m - (j + 1 : ℕ))
      (hw.mono fun i hi => by simp only [Set.mem_Ici] at hi ⊢; push_cast at hi; omega)
    exact ⟨⟨⟨W', w'⟩, fun i hi => hzero i (by push_cast; omega) (hW i hi), hw'⟩, ι, h, fun i hi =>
      hiso i (by push_cast; omega)⟩
  choose next ι hι hiso using step
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := CochainComplex C ℤ)
  let S : ∀ j, St j := fun j => Nat.rec ⟨⟨Z, 0⟩, fun i _ => (eval C (.up ℤ) i).map_isZero hZ,
    isContractibleOn_cone _ (.of_isZero fun i _ => (eval C (.up ℤ) i).map_isZero hZ)
      (by simpa using hK)⟩ next j
  obtain ⟨L, t, ht, htiso, hL⟩ := exists_colimit (fun j => ι j (S j)) fun i =>
    ⟨(m - i).toNat, fun k hk => hiso k (S k) i (by omega)⟩
  obtain ⟨h, hh⟩ := hL K (fun j => (S j).1.2) fun j => hι j (S j)
  have hiso' : ∀ (k : ℕ) i, m - k ≤ i → IsIso ((t k).f i) := fun k i hi =>
    htiso i k (fun l hl => hiso l (S l) i (by omega)) k le_rfl
  obtain ⟨e, -⟩ := homotopyEquivalences_of_forall h fun m' =>
    isContractibleOn_cone_right (t (m - m').toNat) h (.ofEq (hh _))
      (isContractibleOn_mappingCone _ fun i hi => hiso' _ i (by omega))
      ((S (m - m').toNat).2.2.mono fun i hi => by simp only [Set.mem_Ici] at hi ⊢; omega)
  refine ⟨L, fun i hi => ?_, ⟨e.symm⟩⟩
  have := hiso' 0 i (by simpa using hi)
  exact ((S 0).2.1 i hi).of_iso (asIso ((t 0).f i)).symm

/-- A homotopy equivalent complex that vanishes from each degree above a bound on from which the
complex is contractible. -/
theorem exists_homotopyEquiv_isZero_of_le (K : CochainComplex C ℤ) (b : ℤ) :
    ∃ L : CochainComplex C ℤ, Nonempty (HomotopyEquiv K L) ∧
      ∀ m, b ≤ m → K.IsContractibleOn (Set.Ici m) → ∀ i, m ≤ i → IsZero (L.X i) := by
  by_cases h : ∃ m, b ≤ m ∧ K.IsContractibleOn (Set.Ici m)
  · obtain ⟨m, ⟨-, hm⟩, hmin⟩ := Int.exists_least_of_bdd ⟨b, fun m hm => hm.1⟩ h
    obtain ⟨L, hL, e⟩ := exists_homotopyEquiv_isZero K hm
    exact ⟨L, e, fun m' hb hm' i hi => hL i ((hmin m' ⟨hb, hm'⟩).trans hi)⟩
  · exact ⟨K, ⟨.refl K⟩, fun m hb hm => absurd ⟨m, hb, hm⟩ h⟩

/-- **The homological order and contractibility**: a complex has order at least `m` exactly when it
is contractible in the degrees above `-m`. -/
theorem isContractibleOn_Ioi_iff {K : CochainComplex C ℤ} {m : ℤ} :
    K.IsContractibleOn (Set.Ioi (-m)) ↔ m ≤ homologicalOrder K := by
  refine ⟨fun h => le_homologicalOrder_iff.2 ?_, isContractibleOn_of_le_homologicalOrder⟩
  obtain ⟨L, hL, e⟩ := exists_homotopyEquiv_isZero K (m := -m + 1) (h.mono fun i hi => by
    simp only [Set.mem_Ici, Set.mem_Ioi] at hi ⊢; omega)
  exact ⟨L, fun i hi => hL i (by omega), e⟩

/-- The orders of complexes tend to infinity exactly when these are contractible in more and more
degrees. -/
theorem forall_le_homologicalOrder_iff {K : ℕ → CochainComplex C ℤ} :
    (∀ m : ℤ, ∀ᶠ k in Filter.atTop, m ≤ homologicalOrder (K k)) ↔
      ∀ m : ℤ, ∃ N, ∀ k, N ≤ k → (K k).IsContractibleOn (Set.Ici m) := by
  simp only [← isContractibleOn_Ioi_iff, Filter.eventually_atTop]
  refine ⟨fun h m => ?_, fun h m => ?_⟩
  · obtain ⟨N, hN⟩ := h (-m + 1)
    exact ⟨N, fun k hk => (hN k hk).mono fun i hi => by
      simp only [Set.mem_Ici, Set.mem_Ioi] at hi ⊢; omega⟩
  · obtain ⟨N, hN⟩ := h (-m)
    exact ⟨N, fun k hk => (hN k hk).mono fun i hi => by
      simp only [Set.mem_Ici, Set.mem_Ioi] at hi ⊢; omega⟩

end Small

section Extension

open HomComplex

variable [HasBinaryBiproducts C] {F G K : CochainComplex C ℤ}

/-- **Homotopy extension** for mapping cones: a chain map from a mapping cone is homotopic to one
with any given restriction in the homotopy class of its own. -/
theorem exists_homotopy_inr (φ : F ⟶ G) (f : mappingCone φ ⟶ K) {ψ : G ⟶ K}
    (H : Homotopy (mappingCone.inr φ ≫ f) ψ) :
    ∃ f' : mappingCone φ ⟶ K, mappingCone.inr φ ≫ f' = ψ ∧ Nonempty (Homotopy f f') := by
  let γ := Cochain.ofHomotopy H
  let α : Cochain F K (-1) := (mappingCone.inl φ).comp (Cochain.ofHom f) (add_zero (-1)) -
    (Cochain.ofHom φ).comp γ (zero_add (-1))
  refine ⟨mappingCone.desc φ α ψ ?_, mappingCone.inr_desc _ _ _ _,
    ⟨mappingCone.descHomotopy φ _ _ 0 γ ?_ ?_⟩⟩
  · simp [α, γ, δ_sub]
  · rw [mappingCone.inl_desc, δ_zero, zero_add, add_sub_cancel]
  · rw [mappingCone.inr_desc, δ_ofHomotopy, sub_add_cancel]

end Extension

section Step

variable [HasZeroObject C] [HasBinaryBiproducts C]

/-- **A chain map with small cone, made the inclusion of a complex into a mapping cone** of a map
from a small complex. -/
theorem exists_mappingCone_inr {A A₁ A' X : CochainComplex C ℤ} (f : A ⟶ A₁)
    (e : HomotopyEquiv A A') (E : HomotopyEquiv (mappingCone f) X) :
    ∃ (φ : X⟦(-1 : ℤ)⟧ ⟶ A') (e₁ : HomotopyEquiv A₁ (mappingCone φ)),
      Nonempty (Homotopy (f ≫ e₁.hom) (e.hom ≫ mappingCone.inr φ)) := by
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let T := (mappingCone.triangleh f).invRotate
  have hT : T ∈ distTriang _ := inv_rot_of_distTriang _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
  let i₁ : T.obj₁ ≅ Q.obj (X⟦(-1 : ℤ)⟧) :=
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (HomotopyCategory.isoOfHomotopyEquiv E) ≪≫
      ((Q.commShiftIso (-1 : ℤ)).app X).symm
  let i₂ : T.obj₂ ≅ Q.obj A' := HomotopyCategory.isoOfHomotopyEquiv e
  obtain ⟨φ, hφ⟩ := Q.map_surjective (i₁.inv ≫ T.mor₁ ≫ i₂.hom)
  let i := isoTriangleOfIso₁₂ T (mappingCone.triangleh φ) hT
    (HomotopyCategory.mappingCone_triangleh_distinguished φ) i₁ i₂ (by
      change T.mor₁ ≫ i₂.hom = i₁.hom ≫ Q.map φ
      rw [hφ, Iso.hom_inv_id_assoc])
  let j : Q.obj A₁ ≅ Q.obj (mappingCone φ) := Triangle.π₃.mapIso i
  have hj : Q.map f ≫ j.hom = Q.map e.hom ≫ Q.map (mappingCone.inr φ) := i.hom.comm₂
  obtain ⟨ψ, hψ⟩ := Q.map_surjective j.hom
  have : IsIso (Q.map ψ) := by rw [hψ]; infer_instance
  obtain ⟨e₁, rfl⟩ := (isIso_quotient_map_iff_homotopyEquivalences ψ).1 this
  refine ⟨φ, e₁, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  rw [Functor.map_comp, Functor.map_comp, hψ, hj]

variable {A : ℕ → CochainComplex C ℤ} (f : ∀ k, A k ⟶ A (k + 1)) {X : ℕ → CochainComplex C ℤ}

/-- **A stabilising model** of a sequence of complexes: homotopy equivalent complexes with chain
maps that have the homotopy extension property and are isomorphisms in the degrees in which a
complex homotopy equivalent to the cone vanishes. -/
theorem exists_stabilising (E : ∀ k, HomotopyEquiv (mappingCone (f k)) (X k)) :
    ∃ (B : ℕ → CochainComplex C ℤ) (ι : ∀ k, B k ⟶ B (k + 1)) (e : ∀ k, HomotopyEquiv (A k) (B k)),
      (∀ k, Nonempty (Homotopy (f k ≫ (e (k + 1)).hom) ((e k).hom ≫ ι k))) ∧
      (∀ k i, IsZero ((X k).X i) → IsIso ((ι k).f i)) ∧
      ∀ k (K : CochainComplex C ℤ) (g : B (k + 1) ⟶ K) (ψ : B k ⟶ K),
        Nonempty (Homotopy (ι k ≫ g) ψ) → ∃ g', ι k ≫ g' = ψ ∧ Nonempty (Homotopy g g') := by
  choose φ e₁ h using fun (k : ℕ) (S : Σ B, HomotopyEquiv (A k) B) =>
    exists_mappingCone_inr (f k) S.2 (E k)
  let S : ∀ k, Σ B, HomotopyEquiv (A k) B := fun k =>
    Nat.rec ⟨A 0, .refl _⟩ (fun k S => ⟨mappingCone (φ k S), e₁ k S⟩) k
  refine ⟨fun k => (S k).1, fun k => mappingCone.inr (φ k (S k)), fun k => (S k).2,
    fun k => h k (S k), fun k i hi => isIso_inr_f _ ?_, fun k K g ψ ⟨H⟩ =>
      exists_homotopy_inr (φ k (S k)) g H⟩
  exact hi.of_iso ((shiftFunctorObjXIso (X k) (-1) (i + 1) i (by omega)))

/-- **A Cauchy sequence of complexes has a limit**, which is universal: let the cones of the maps
of the sequence be contractible in more and more degrees.  Then there is a complex that receives
compatible chain maps whose cones are contractible in more and more degrees, and every compatible
family of chain maps factors through it, up to homotopy. -/
theorem exists_limit
    (hf : ∀ m : ℤ, ∃ N, ∀ k, N ≤ k → (mappingCone (f k)).IsContractibleOn (Set.Ici m)) :
    ∃ (L : CochainComplex C ℤ) (t : ∀ k, A k ⟶ L),
      (∀ k, Nonempty (Homotopy (f k ≫ t (k + 1)) (t k))) ∧
      (∀ m : ℤ, ∃ N, ∀ k, N ≤ k → (mappingCone (t k)).IsContractibleOn (Set.Ici m)) ∧
      ∀ (K : CochainComplex C ℤ) (g : ∀ k, A k ⟶ K),
        (∀ k, Nonempty (Homotopy (f k ≫ g (k + 1)) (g k))) →
          ∃ h : L ⟶ K, ∀ k, Nonempty (Homotopy (t k ≫ h) (g k)) := by
  choose X E hX' using fun k : ℕ => exists_homotopyEquiv_isZero_of_le (mappingCone (f k)) (-k)
  have hX : ∀ m : ℤ, ∃ N, ∀ k, N ≤ k → ∀ i, m ≤ i → IsZero ((X k).X i) := fun m => by
    obtain ⟨N, hN⟩ := hf m
    exact ⟨max N (-m).toNat, fun k hk => hX' k m (by omega) (hN k (by omega))⟩
  obtain ⟨B, ι, e, hι, hiso, hext⟩ := exists_stabilising f fun k => (E k).some
  obtain ⟨L, t, ht, htiso, hL⟩ := exists_colimit ι fun i =>
    (hX i).imp fun N hN k hk => hiso k i (hN k hk i le_rfl)
  refine ⟨L, fun k => (e k).hom ≫ t k, fun k => ?_, fun m => ?_, fun K g hg => ?_⟩
  · obtain ⟨H⟩ := hι k
    exact ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((H.compRight (t (k + 1))).trans
      (.ofEq (by rw [Category.assoc, ht])))⟩
  · obtain ⟨N, hN⟩ := hX m
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨E', -⟩ := mappingCone.homotopyEquivalences_mapOfHomotopy (φ₁ := (e k).hom ≫ t k)
      (φ₂ := t k) (b := 𝟙 L) (.ofEq (Category.comp_id _)) ⟨e k, rfl⟩ ⟨.refl _, rfl⟩
    exact (isContractibleOn_mappingCone (t k) fun i hi => htiso i N
      (fun l hl => hiso l i (hN l hl i hi)) k hk).of_homotopyEquiv E'.symm
  · let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
    have hQ : ∀ {M M' : CochainComplex C ℤ} {a b : M ⟶ M'}, Nonempty (Homotopy a b) ↔
        Q.map a = Q.map b := ⟨fun ⟨H⟩ => HomotopyCategory.eq_of_homotopy _ _ H,
      fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩
    have he : ∀ k, Q.map (e k).hom ≫ Q.map (e k).inv = 𝟙 _ := fun k =>
      (HomotopyCategory.isoOfHomotopyEquiv (e k)).hom_inv_id
    have he' : ∀ k, Q.map (e k).inv ≫ Q.map (e k).hom = 𝟙 _ := fun k =>
      (HomotopyCategory.isoOfHomotopyEquiv (e k)).inv_hom_id
    simp only [hQ, Functor.map_comp] at hι hg hext ⊢
    have step : ∀ k (ψ : {ψ : B k ⟶ K // Q.map (e k).inv ≫ Q.map (g k) = Q.map ψ}),
        ∃ ψ' : {ψ : B (k + 1) ⟶ K //
          Q.map (e (k + 1)).inv ≫ Q.map (g (k + 1)) = Q.map ψ},
          ι k ≫ ψ'.1 = ψ.1 := fun k ⟨ψ, h⟩ => by
      obtain ⟨ψ', h₁, h₂⟩ := hext k K ((e (k + 1)).inv ≫ g (k + 1)) ψ (by
        rw [← h, ← hg, Functor.map_comp, ← Category.id_comp (Q.map (ι k)), ← he', Category.assoc,
          Category.assoc, ← reassoc_of% (hι k), reassoc_of% (he (k + 1))])
      exact ⟨⟨ψ', by rw [← h₂, Functor.map_comp]⟩, h₁⟩
    choose next hnext using step
    let Ψ : ∀ k, {ψ : B k ⟶ K // Q.map (e k).inv ≫ Q.map (g k) = Q.map ψ} := fun k =>
      Nat.rec ⟨(e 0).inv ≫ g 0, (Q.map_comp _ _).symm⟩ next k
    obtain ⟨h, hh⟩ := hL K (fun k => (Ψ k).1) fun k => hnext k (Ψ k)
    exact ⟨h, fun k => by
      rw [Category.assoc, ← Functor.map_comp, hh, ← (Ψ k).2, reassoc_of% (he k)]⟩

variable {f} {L L' : CochainComplex C ℤ}

/-- **A sequence that has a limit is Cauchy.** -/
theorem IsSequenceLimit.exists_isContractibleOn (h : IsSequenceLimit A f L) (m : ℤ) :
    ∃ N, ∀ k, N ≤ k → (mappingCone (f k)).IsContractibleOn (Set.Ici m) := by
  obtain ⟨g, hg, hm⟩ := h
  rw [forall_le_homologicalOrder_iff] at hm
  obtain ⟨N, hN⟩ := hm m
  obtain ⟨N', hN'⟩ := hm (m - 1)
  refine ⟨max N N', fun k hk => ?_⟩
  obtain ⟨H⟩ := hg k
  simpa using isContractibleOn_cone_left (f k) (g (k + 1)) H (hN' (k + 1) (by omega))
    (by simpa using hN k (by omega))

/-- **Existence of the limit**: a sequence of complexes has a limit exactly when the homological
orders of the cones of its maps tend to infinity. -/
theorem exists_isSequenceLimit_iff : (∃ L, IsSequenceLimit A f L) ↔
    ∀ m : ℤ, ∀ᶠ k in Filter.atTop, m ≤ homologicalOrder (mappingCone (f k)) := by
  rw [forall_le_homologicalOrder_iff]
  refine ⟨fun ⟨L, hL⟩ => hL.exists_isContractibleOn, fun h => ?_⟩
  obtain ⟨L, t, ht, hm, -⟩ := exists_limit f h
  exact ⟨L, t, ht, forall_le_homologicalOrder_iff.2 hm⟩

/-- **Uniqueness of the limit** up to homotopy equivalence. -/
theorem IsSequenceLimit.nonempty_homotopyEquiv (h : IsSequenceLimit A f L)
    (h' : IsSequenceLimit A f L') : Nonempty (HomotopyEquiv L L') := by
  obtain ⟨L₀, t, -, ht, hL₀⟩ := exists_limit f h.exists_isContractibleOn
  have key : ∀ {L}, IsSequenceLimit A f L → Nonempty (HomotopyEquiv L₀ L) := by
    rintro L ⟨g, hg, hm⟩
    rw [forall_le_homologicalOrder_iff] at hm
    obtain ⟨a, ha⟩ := hL₀ L g hg
    obtain ⟨e, -⟩ := homotopyEquivalences_of_forall a fun m => by
      obtain ⟨N, hN⟩ := ht (m + 1)
      obtain ⟨N', hN'⟩ := hm m
      obtain ⟨H⟩ := ha (max N N')
      exact isContractibleOn_cone_right _ a H (hN _ (le_max_left _ _)) (hN' _ (le_max_right _ _))
    exact ⟨e⟩
  obtain ⟨e⟩ := key h
  obtain ⟨e'⟩ := key h'
  exact ⟨e.symm.trans e'⟩

end Step

end FurtherTheorems.SequenceLimit

end
