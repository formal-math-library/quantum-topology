/-
The highest weight of the object with the label `[2, 1]`.
-/
import Canon.KazhdanWenzl.HookObject
import Canon.Lemmas.Checks.Tilting.NegligibleClasses
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Neighbours
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Pullback
import Canon.Lemmas.KazhdanWenzl.VectorFusion.QuantumGroup
import Canon.Lemmas.TensorCat.UnitPairing

/-!
# The highest weight of the object with the label `[2, 1]`

* `TubaWenzl.IsHookObject.nontrivial_hom_cube`: a hook object occurs in the third tensor power.
* `TubaWenzl.isHookObject_iff_hasHighestWeight`: in the fusion categories of the orthogonal and
  symplectic quantum groups the hook objects are the simple objects of highest weight `2ε₁ + ε₂`.
-/

open CategoryTheory MonoidalCategory TensorCat Module QuantumGroup Tilting

universe v u v₂ u₂

namespace TubaWenzl

/-- A hook object occurs in the third tensor power of the vector object. -/
theorem IsHookObject.nontrivial_hom_cube {A : Type u} [Category.{v} A] [Preadditive A]
    [Limits.HasKernels A] [MonoidalCategory A] [IsSemisimple A] {V W : A} (h : IsHookObject V W) :
    Nontrivial (W ⟶ (V ⊗ V) ⊗ V) := by
  obtain ⟨-, -, Y, -, _, -, -, hY, -, hW, -⟩ := h
  obtain ⟨i, hi⟩ := exists_ne (0 : Y ⟶ V ⊗ V)
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id (IsSemisimple.isSemisimpleObject _) hi
  refine Function.Injective.nontrivial (f := fun g : W ⟶ Y ⊗ V => g ≫ i ▷ V) fun g g' h => ?_
  simpa [← comp_whiskerRight, hr] using congrArg (· ≫ r ▷ V) h

section Embedding

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [IsTensor ℂ A] [IsSemisimple A] {Q : Type u₂} [Category.{v₂} Q] [Preadditive Q] [Linear ℂ Q]
  [MonoidalCategory Q] [IsTensor ℂ Q] [IsSemisimple Q] (F : A ⥤ Q) [F.Additive] [F.Linear ℂ]
  [F.Full] [F.Faithful] [F.Monoidal]

/-- A full and faithful tensor functor preserves and reflects hook objects. -/
theorem isHookObject_obj_iff (V W : A) : IsHookObject (F.obj V) (F.obj W) ↔ IsHookObject V W := by
  let f := Functor.FullyFaithful.ofFullyFaithful F
  have hom (X Y Z : A) : Nontrivial (F.obj X ⟶ F.obj Y ⊗ F.obj Z) ↔ Nontrivial (X ⟶ Y ⊗ Z) :=
    (f.homEquiv.trans
      ((Iso.refl _).homCongr (Functor.Monoidal.μIso F Y Z).symm)).nontrivial_congr.symm
  have iso (X Y : A) : IsEmpty (F.obj X ≅ F.obj Y) ↔ IsEmpty (X ≅ Y) :=
    f.isoEquiv.isEmpty_congr.symm
  have sub {Y : Q} (sY : Simple Y) (h : Nontrivial (Y ⟶ F.obj V ⊗ F.obj V)) :
      ∃ Y' : A, Simple Y' ∧ Nonempty (Y ≅ F.obj Y') := by
    obtain ⟨Y', sY', -, h'⟩ := exists_simple_of_hom_obj ℂ F (W := Y) (P := V ⊗ V)
      ((Iso.refl _).homCongr (Functor.Monoidal.μIso F V V)).symm.nontrivial
    have := (simple_obj_iff ℂ F Y').2 sY'
    let := IsLocallyFinite.toAbelian ℂ Q
    obtain ⟨g, hg⟩ := exists_ne (0 : Y ⟶ F.obj Y')
    have := isIso_of_hom_simple hg
    exact ⟨Y', sY', ⟨asIso g⟩⟩
  rw [IsHookObject, IsHookObject, simple_obj_iff ℂ F, iso]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨Y, Z, sY, sZ, hYZ, hY, hZ, hWY, hWZ⟩
    obtain ⟨Y', sY', ⟨a⟩⟩ := sub sY hY
    obtain ⟨Z', sZ', ⟨b⟩⟩ := sub sZ hZ
    refine ⟨Y', Z', sY', sZ', (iso _ _).1 ⟨fun i => hYZ.false (a ≪≫ i ≪≫ b.symm)⟩,
      (hom _ _ _).1 (a.homCongr (Iso.refl _)).symm.nontrivial,
      (hom _ _ _).1 (b.homCongr (Iso.refl _)).symm.nontrivial,
      (hom _ _ _).1 ((Iso.refl _).homCongr (whiskerRightIso a _)).symm.nontrivial,
      (hom _ _ _).1 ((Iso.refl _).homCongr (whiskerRightIso b _)).symm.nontrivial⟩
  · rintro ⟨Y, Z, sY, sZ, hYZ, hY, hZ, hWY, hWZ⟩
    exact ⟨F.obj Y, F.obj Z, (simple_obj_iff ℂ F Y).2 sY, (simple_obj_iff ℂ F Z).2 sZ,
      (iso _ _).2 hYZ, (hom _ _ _).2 hY, (hom _ _ _).2 hZ, (hom _ _ _).2 hWY, (hom _ _ _).2 hWZ⟩

end Embedding

section Sublabelling

variable {n : ℕ} {S loop : Set (Fin n → ℤ)} {i₀ i₁ : Fin n} {Q : Type u₂} [Category.{v₂} Q]
  [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [IsTensor ℂ Q] {L : (Fin n → ℤ) → Q} {X : Q}

/-- The neighbours of a weight are the summands of the product with the generator. -/
theorem IsVectorSublabelling.nontrivial_iff (hL : IsVectorSublabelling S loop L X)
    {x y : Fin n → ℤ} (hx : x ∈ S) (hy : y ∈ S) {T U : Q} (i : T ≅ L y) (j : U ≅ L x) :
    Nontrivial (T ⟶ U ⊗ X) ↔ IsVectorNeighbour loop x y := by
  classical
  have : Module.Finite ℂ (T ⟶ U ⊗ X) := IsLocallyFinite.finite_hom _ _
  rw [← finrank_pos_iff (R := ℂ), (Linear.homCongr ℂ i (whiskerRightIso j X)).finrank_eq,
    hL.finrank_hom x hx y hy, IsVectorNeighbour]
  by_cases hyx : y = x
  · subst hyx
    rw [if_pos rfl, or_iff_left fun h : VectorStep y y => h.ne rfl]
    split_ifs with hl <;> simp [hl]
  · rw [if_neg hyx, or_iff_right fun h => hyx h.1]
    split_ifs with h
    exacts [iff_of_true one_pos h, iff_of_false (lt_irrefl 0) h]

/-- **The weight `2ε₁ + ε₂`** is that of the hook objects, when the neighbours of a weight are its
sums with `± ε i`. -/
theorem IsVectorSublabelling.isHookObject_iff (hL : IsVectorSublabelling S loop L X) (h01 : i₁ ≠ i₀)
    (hS : ∀ x ∈ S, x i₁ ≤ x i₀ ∧ ∀ i, i ≠ i₀ → |x i| ≤ x i₁) (h0 : 0 ∉ loop)
    (h1 : Pi.single i₀ 1 ∉ loop) (hv : Pi.single i₀ 1 ∈ S) (e : X ≅ L (Pi.single i₀ 1))
    (h21 : Pi.single i₀ 2 + Pi.single i₁ 1 ∈ S → Pi.single i₀ 2 ∈ S ∧
      Pi.single i₀ 1 + Pi.single i₁ 1 ∈ S) (W : Q) :
    IsHookObject X W ↔ Pi.single i₀ 2 + Pi.single i₁ 1 ∈ S ∧
      Nonempty (W ≅ L (Pi.single i₀ 2 + Pi.single i₁ 1)) := by
  have hne {y z : Fin n → ℤ} (hy : y ∈ S) (hz : z ∈ S) (h : y ≠ z) : IsEmpty (L y ≅ L z) :=
    ⟨fun i => h (hL.eq_of_iso y hy z hz ⟨i⟩)⟩
  have htwo : (Pi.single i₀ 2 : Fin n → ℤ) = Pi.single i₀ 1 + Pi.single i₀ 1 := by
    rw [← Pi.single_add]
    rfl
  constructor
  · rintro ⟨sW, hw, Y, Z, sY, sZ, hYZ, hY, hZ, hWY, hWZ⟩
    obtain ⟨y, hy, ⟨a⟩⟩ := hL.exists_iso _ hv Y sY
      ((Iso.refl _).homCongr (whiskerRightIso e X)).symm.nontrivial
    obtain ⟨z, hz, ⟨b⟩⟩ := hL.exists_iso _ hv Z sZ
      ((Iso.refl _).homCongr (whiskerRightIso e X)).symm.nontrivial
    obtain ⟨x, hx, ⟨c⟩⟩ := hL.exists_iso _ hy W sW
      ((Iso.refl _).homCongr (whiskerRightIso a X)).symm.nontrivial
    have hyx := (hL.nontrivial_iff hy hx c a).1 hWY
    have hzx := (hL.nontrivial_iff hz hx c b).1 hWZ
    have hxe : x ≠ Pi.single i₀ 1 := by
      rintro rfl
      exact hw.false (c ≪≫ e.symm)
    have hpos := dominant_of h01 hS x hx
    have hzero {y : Fin n → ℤ} (h : IsVectorNeighbour loop y x) : y ≠ 0 := by
      rintro rfl
      obtain ⟨-, h⟩ | h := h
      exacts [h0 h, hxe (h.eq_single hpos.1 hpos.2)]
    have hx1 := (abs_nonneg _).trans ((hS x hx).2 i₁ h01)
    have key (h : IsVectorNeighbour loop (Pi.single i₀ 2) x)
        (h' : IsVectorNeighbour loop (Pi.single i₀ 1 + Pi.single i₁ 1) x) :
        x = Pi.single i₀ 2 + Pi.single i₁ 1 := by
      have hx2 := (h.common h01 h' hxe hx1).2
      obtain ⟨rfl, -⟩ | ⟨i, rfl | rfl⟩ := h
      · simp [h01] at hx2
      · by_cases hi : i₁ = i
        · rw [hi]
        · simp [h01, hi] at hx2
      · by_cases hi : i₁ = i
        · subst hi
          simp [h01] at hx2
        · simp [h01, hi] at hx2
    suffices x = Pi.single i₀ 2 + Pi.single i₁ 1 by
      subst this
      exact ⟨hx, ⟨c⟩⟩
    rcases (((hL.nontrivial_iff hv hy a e).1 hY).eq_of_single h01 h1 (hS y hy).2).resolve_left
      (hzero hyx) with rfl | rfl <;>
    rcases (((hL.nontrivial_iff hv hz b e).1 hZ).eq_of_single h01 h1 (hS z hz).2).resolve_left
      (hzero hzx) with rfl | rfl
    exacts [(hYZ.false (a ≪≫ b.symm)).elim, key hyx hzx, key hzx hyx,
      (hYZ.false (a ≪≫ b.symm)).elim]
  · rintro ⟨hx, ⟨c⟩⟩
    obtain ⟨h2, h11⟩ := h21 hx
    have := hL.simple _ hx
    refine ⟨Simple.of_iso c, ⟨fun i => (hne hx hv fun h => ?_).false (c.symm ≪≫ i ≪≫ e)⟩, L _, L _,
      hL.simple _ h2, hL.simple _ h11, hne h2 h11 fun h => ?_,
      (hL.nontrivial_iff hv h2 (Iso.refl _) e).2 (.inr ⟨i₀, .inl htwo⟩),
      (hL.nontrivial_iff hv h11 (Iso.refl _) e).2 (.inr ⟨i₁, .inl rfl⟩),
      (hL.nontrivial_iff h2 hx c (Iso.refl _)).2 (.inr ⟨i₁, .inl rfl⟩),
      (hL.nontrivial_iff h11 hx c (Iso.refl _)).2
        (.inr ⟨i₀, .inl (by rw [htwo, add_right_comm])⟩)⟩
    all_goals simpa [h01] using congrFun h i₁

end Sublabelling

section Series

open CartanDatum.StandardCoordinates

variable {S : ClassicalSeries} {n : ℕ} {C : CartanDatum (Fin (S.rank n))} (hS : S ≠ .A)
  (hn : S.minParam ≤ n) (h1 : 1 < n) (hcartan : C.cartan = S.cartanMatrix n) (hC : C.IsSimple)

include hC in
/-- With a weight `a ε₁ + b ε₂` the alcove contains the smaller dominant weights of this kind. -/
theorem weight_mem_alcove_of_le {ℓ a b a' b' : ℕ}
    (h : (ofSeries hS hn hcartan).weight
      (Pi.single ⟨0, by omega⟩ (a : ℤ) + Pi.single ⟨1, h1⟩ (b : ℤ)) ∈ C.alcove ℓ)
    (ha : a' ≤ a) (hb : b' ≤ b) (hab : b' ≤ a') :
    (ofSeries hS hn hcartan).weight
      (Pi.single ⟨0, by omega⟩ (a' : ℤ) + Pi.single ⟨1, h1⟩ (b' : ℤ)) ∈ C.alcove ℓ := by
  have hd (i : Fin (S.rank n)) : 0 ≤ S.simpleRoot n i ⬝ᵥ
      (Pi.single ⟨0, by omega⟩ (a' : ℤ) + Pi.single ⟨1, h1⟩ (b' : ℤ)) := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (ClassicalSeries.lt_of_rankIndex hS i)) with hi | hi
    · rw [ClassicalSeries.simpleRoot_dotProduct_of_lt hi]
      simp only [Pi.add_apply, Pi.single_apply, Fin.mk.injEq, Nat.add_one_ne_zero, if_false]
      split_ifs <;> omega
    · rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl
      · rw [ClassicalSeries.simpleRoot_dotProduct_last (Or.inl rfl) hi]
        simp only [Pi.add_apply, Pi.single_apply]
        positivity
      · rw [ClassicalSeries.simpleRoot_dotProduct_last (Or.inr rfl) hi]
        simp only [Pi.add_apply, Pi.single_apply]
        positivity
      · rw [ClassicalSeries.simpleRoot_dotProduct_fork rfl hi hn]
        simp only [Pi.add_apply, Pi.single_apply]
        positivity
  rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl
  · rw [weight_mem_alcove_iff_typeB h1 hcartan hC] at h ⊢
    refine ⟨hd, ?_⟩
    have := h.2
    simp at this ⊢
    split_ifs at this ⊢ <;> omega
  · rw [weight_mem_alcove_iff_typeC h1 hcartan hC] at h ⊢
    refine ⟨hd, ?_⟩
    have := h.2
    simp at this ⊢
    split_ifs at this ⊢ <;> omega
  · have h3 := three_le_of_isIndecomposable hn hcartan hC.2.1 rfl
    rw [weight_mem_alcove_iff_typeD h3 hcartan hC] at h ⊢
    refine ⟨hd, ?_⟩
    have := h.2
    simp at this ⊢
    omega

include hC in
/-- **The highest weight of the object with the label `[2, 1]`.** Let `F` embed a semisimple tensor
category in the category of a quantum group of type `B`, `C` or `D` and rank at least two at a root
of unity, and take `V` to the vector representation. Then the hook objects are the simple objects
that `F` takes to objects of highest weight `2ε₁ + ε₂`. -/
theorem isHookObject_iff_hasHighestWeight {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A]
    [MonoidalCategory A] [IsTensor ℂ A] [IsSemisimple A] {ζ : ℂˣ}
    (hω : vectorWeight S n ∈ C.alcove (orderOf (ζ ^ 2))) (F : A ⥤ quantumGroupCategory C ζ)
    [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful] [F.Monoidal] {V W : A}
    (hV : quantumGroupCategory.HasHighestWeight C ζ (vectorWeight S n) (F.obj V)) :
    IsHookObject V W ↔ Simple W ∧ quantumGroupCategory.HasHighestWeight C ζ
      ((ofSeries hS hn hcartan).weight (Pi.single ⟨0, by omega⟩ 2 + Pi.single ⟨1, h1⟩ 1))
      (F.obj W) := by
  have := (quantumGroupCategory.exists_simple_family hC ζ hω).1
  rw [← isHookObject_obj_iff F, ← simple_obj_iff ℂ F]
  generalize F.obj V = V at hV
  generalize F.obj W = W
  have h0 : 0 < n := by omega
  have h10 : (⟨1, h1⟩ : Fin n) ≠ ⟨0, h0⟩ := by simp
  have hD := three_le_of_isIndecomposable hn hcartan hC.2.1
  rw [← ofSeries_weight_single_zero hS hn hcartan hD h0] at hω hV
  let K := ofSeries hS hn hcartan
  obtain ⟨loop, L, hl0, hl1, hL⟩ : ∃ (loop : Set (Fin n → ℤ)) (L : (Fin n → ℤ) → _), 0 ∉ loop ∧
      Pi.single ⟨0, h0⟩ 1 ∉ loop ∧ IsVectorFamily ζ K (Pi.single ⟨0, h0⟩ 1) loop L := by
    by_cases hB : S = .B
    · subst hB
      obtain ⟨L, hL⟩ := exists_isVectorFamily_typeB h1 hcartan hC hω
      exact ⟨_, L, by simp, by simp [Pi.single_apply]; omega, hL⟩
    · obtain ⟨L, hL⟩ := exists_isVectorFamily_of_ne_B hS hB hn hcartan hC h0 hω
      exact ⟨_, L, by simp, by simp, hL⟩
  have hLV := hL.isVectorSublabelling (S := {x | K.weight x ∈ C.alcove (orderOf (ζ ^ 2))}) hC hω
    (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) hV
  have hdom (x : Fin n → ℤ) (hx : K.weight x ∈ C.alcove (orderOf (ζ ^ 2))) :
      x ⟨1, h1⟩ ≤ x ⟨0, h0⟩ ∧ ∀ i, i ≠ ⟨0, h0⟩ → |x i| ≤ x ⟨1, h1⟩ := by
    have hx := ((K.weight_mem_alcove_iff hC).1 hx).1
    by_cases hSD : S = .D
    · subst hSD
      have hx := (simpleRoot_dotProduct_nonneg_iff_typeD hn).1 hx
      have h2 := hx ⟨1, h1⟩ ⟨2, hD rfl⟩ (by simp)
      refine ⟨(le_abs_self _).trans (hx _ _ (by simp)), fun i hi => ?_⟩
      obtain rfl | hi1 := eq_or_ne i ⟨1, h1⟩
      · exact (abs_of_nonneg ((abs_nonneg _).trans h2)).le
      · exact hx _ _ (Fin.lt_def.2 (by simp only [Ne, Fin.ext_iff] at hi hi1 ⊢; omega))
    · have ha := ClassicalSeries.antitone_of_simpleRoot_dotProduct hS hx
      have hp := ClassicalSeries.nonneg_of_simpleRoot_dotProduct hS hx fun h => absurd h hSD
      refine ⟨ha (by simp), fun i hi => ?_⟩
      rw [abs_of_nonneg (hp i)]
      exact ha (Fin.le_def.2 (Nat.one_le_iff_ne_zero.2 fun h => hi (Fin.ext h)))
  have h21
      (hx : K.weight (Pi.single ⟨0, h0⟩ 2 + Pi.single ⟨1, h1⟩ 1) ∈ C.alcove (orderOf (ζ ^ 2))) :
      K.weight (Pi.single ⟨0, h0⟩ 2) ∈ C.alcove (orderOf (ζ ^ 2)) ∧
        K.weight (Pi.single ⟨0, h0⟩ 1 + Pi.single ⟨1, h1⟩ 1) ∈ C.alcove (orderOf (ζ ^ 2)) := by
    have h (a b : ℕ) := weight_mem_alcove_of_le hS hn h1 hcartan hC (a := 2) (b := 1) (a' := a)
      (b' := b) hx
    exact ⟨by simpa using h 2 0 le_rfl zero_le_one zero_le_two, h 1 1 one_le_two le_rfl le_rfl⟩
  obtain ⟨e⟩ := hV.nonempty_iso hC ζ (hL.hasHighestWeight _ hω)
  rw [hLV.isHookObject_iff h10 hdom hl0 hl1 hω e h21]
  constructor
  · rintro ⟨hx, ⟨c⟩⟩
    have := hL.simple _ hx
    obtain ⟨Z, hZ, ⟨i⟩⟩ := hL.hasHighestWeight _ hx
    exact ⟨Simple.of_iso c, Z, hZ, ⟨c ≪≫ i⟩⟩
  · rintro ⟨sW, hW⟩
    have hx : K.weight (Pi.single ⟨0, h0⟩ 2 + Pi.single ⟨1, h1⟩ 1) ∈
        C.alcove (orderOf (ζ ^ 2)) := by
      by_contra hx
      exact Simple.not_isZero W ((Checks.NegligibleClasses.hasHighestWeight_iff_isZero C ζ hC
        (hC.zero_mem_alcove_of_mem hω) hx W).1 hW).2
    exact ⟨hx, hW.nonempty_iso hC ζ (hL.hasHighestWeight _ hx)⟩

end Series

end TubaWenzl
