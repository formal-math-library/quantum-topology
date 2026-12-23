import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.MarkedDescent.Union

/-!
# Sections over a union determined by their parts over a subset

Let `D` be a set of points of a simplicial set.  If the sections of a left fibration over the
members of a family of simplicial subsets are determined by their parts over `D`, and the family is
closed under intersections, then so are the sections over its union.  No condition is put on the
union itself, which may have infinitely many members.

## Main results

* `InfinityCat.MarkedPair.Extends.inf_sSup`: unions of simplicial subsets.
* `InfinityCat.LeftLocalization.extends_iff_restricts`: extension of sections from one simplicial
  subset to another, as locality.
* `InfinityCat.LeftLocalization.restricts_sUnion`: unions of sets of points closed under targets of
  edges.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.MarkedPair.Extends

variable {Y S C : SSet.{u}} {q : Y ⟶ S} {v : C ⟶ S} [Quasicategory S]

/-- If sections over `A`, `A'` and `A ⊓ A'` are determined by their parts over `D`, so are sections
over `A ⊔ A'`. -/
theorem inf_sup (hq : IsCoCartesianFibration q) {D A A' : C.Subcomplex}
    (h : Extends q v (D ⊓ A) A) (h' : Extends q v (D ⊓ A') A')
    (h'' : Extends q v (D ⊓ (A ⊓ A')) (A ⊓ A')) : Extends q v (D ⊓ (A ⊔ A')) (A ⊔ A') := by
  have hD : ∀ {Δ} {x : C.obj Δ}, x ∈ (D ⊓ (A ⊔ A') : C.Subcomplex).obj Δ ↔
      x ∈ D.obj Δ ∧ (x ∈ A.obj Δ ∨ x ∈ A'.obj Δ) := Iff.rfl
  let P : C.Subcomplex := D ⊓ (A ⊔ A')
  have e₁ : P ⊓ A = D ⊓ A := le_antisymm (fun _ _ hx => ⟨hx.1.1, hx.2⟩)
    fun _ _ hx => ⟨⟨hx.1, Or.inl hx.2⟩, hx.2⟩
  have h₁ : Extends q v P (P ⊔ A) := .sup (e₁.symm ▸ h)
  have e₂ : (P ⊔ A) ⊓ A' = (D ⊓ A') ⊔ (A ⊓ A') := by
    refine le_antisymm (fun _ _ hx => ?_) fun _ _ hx => ?_
    · exact hx.1.imp (fun hP => ⟨hP.1, hx.2⟩) fun hA => ⟨hA, hx.2⟩
    · exact hx.elim (fun hx => ⟨Or.inl ⟨hx.1, Or.inr hx.2⟩, hx.2⟩) fun hx => ⟨Or.inr hx.1, hx.2⟩
  have e₃ : (D ⊓ A') ⊓ (A ⊓ A') = D ⊓ (A ⊓ A') :=
    le_antisymm (fun _ _ hx => ⟨hx.1.1, hx.2⟩) fun _ _ hx => ⟨⟨hx.1, hx.2.2⟩, hx.2⟩
  have h₂ : Extends q v (P ⊔ A) (P ⊔ A ⊔ A') := .sup (e₂.symm ▸
    cancel hq (.sup (e₃.symm ▸ h'')) h' (sup_le inf_le_right inf_le_right))
  have e₄ : P ⊔ A ⊔ A' = A ⊔ A' := by
    rw [sup_assoc]
    exact sup_eq_right.2 inf_le_right
  exact (congrArg (Extends q v P) e₄).mp (h₁.trans h₂)

/-- **Unions.**  If sections over the members of a set of simplicial subsets closed under
intersection are determined by their parts over `D`, so are sections over the union. -/
theorem inf_sSup (hq : IsCoCartesianFibration q) {D : C.Subcomplex} {𝒜 : Set C.Subcomplex}
    (hi : ∀ A ∈ 𝒜, ∀ A' ∈ 𝒜, A ⊓ A' ∈ 𝒜) (h : ∀ A ∈ 𝒜, Extends q v (D ⊓ A) A) :
    Extends q v (D ⊓ sSup 𝒜) (sSup 𝒜) := by
  classical
  -- finite unions
  have key : ∀ (n : ℕ) (F : Finset C.Subcomplex), F.card ≤ n → ↑F ⊆ 𝒜 →
      Extends q v (D ⊓ F.sup id) (F.sup id) := fun n => by
    induction n with
    | zero =>
      intro F hF _
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF), Finset.sup_empty, inf_bot_eq]
      exact .refl _
    | succ n ih =>
      intro F hF hF𝒜
      rcases F.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
      · rw [Finset.sup_empty, inf_bot_eq]
        exact .refl _
      · have hcard : (F.erase A).card ≤ n := by
          rw [Finset.card_erase_of_mem hA]
          omega
        have hsub : ∀ A' ∈ F.erase A, A' ∈ 𝒜 := fun A' hA' => hF𝒜 (Finset.mem_of_mem_erase hA')
        rw [← Finset.insert_erase hA, Finset.sup_insert]
        refine inf_sup hq (h A (hF𝒜 hA)) (ih _ hcard hsub) ?_
        have e : id A ⊓ (F.erase A).sup id = ((F.erase A).image (A ⊓ ·)).sup id := by
          simp only [Finset.sup_eq_iSup, id, inf_comm A, Subfunctor.iSup_min,
            Finset.iSup_finset_image]
        rw [e]
        refine ih _ (Finset.card_image_le.trans hcard) fun B hB => ?_
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hB
        exact hi _ (hF𝒜 hA) _ (hsub A' hA')
  let P : C.Subcomplex := D ⊓ sSup 𝒜
  let Q : Finset 𝒜 → C.Subcomplex := fun F => P ⊔ (F.image Subtype.val).sup id
  have hQ : Monotone Q := fun F G hFG =>
    sup_le_sup_left (Finset.sup_mono (Finset.image_subset_image hFG)) P
  have hF : ∀ F : Finset 𝒜, ↑(F.image Subtype.val) ⊆ 𝒜 := fun F A hA => by
    obtain ⟨A', -, rfl⟩ := Finset.mem_image.1 hA
    exact A'.2
  have e : ⨆ F, Q F = sSup 𝒜 := by
    refine le_antisymm (iSup_le fun F => sup_le inf_le_right (Finset.sup_le fun A hA =>
      le_sSup (hF F hA))) (sSup_le fun A hA => ?_)
    refine le_trans ?_ (le_iSup Q {⟨A, hA⟩})
    refine le_sup_of_le_right ?_
    exact Finset.le_sup (f := id) (Finset.mem_image.2 ⟨⟨A, hA⟩, Finset.mem_singleton_self _, rfl⟩)
  have := Extends.iSup_finset hq Q hQ fun F => .sup (by
    have e' : P ⊓ (F.image Subtype.val).sup id = D ⊓ (F.image Subtype.val).sup id := by
      refine le_antisymm (inf_le_inf_right _ inf_le_left)
        (le_inf (le_inf inf_le_left ?_) inf_le_right)
      exact inf_le_right.trans (Finset.sup_le fun A hA => le_sSup (hF F hA))
    rw [e']
    exact key _ _ le_rfl (hF F))
  rwa [e] at this

end InfinityCat.MarkedPair.Extends

namespace InfinityCat.LeftLocalization

variable {B X : SSet.{u}} {W : Over B}

open MarkedPair in
/-- Sections of a left fibration extend from one simplicial subset to a larger one exactly when
restriction between them is a trivial fibration. -/
theorem extends_iff_restricts (hW : leftFibrations W.hom) (p : X ⟶ B) {P Q : X.Subcomplex}
    (h : P ≤ Q) : Extends W.hom p P Q ↔ Restricts (subInclusion p h) W := by
  constructor
  · intro H
    refine restricts_of_boundary fun n => hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
    let u' : (Q : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left := u
    let v' : (P : SSet.{u}) ⊗ Δ[n] ⟶ W.left := v
    let R₁ : (X ⊗ Δ[n] : SSet.{u}).Subcomplex := over Δ[n] Q ⊓ (∂Δ[n]).preimage (snd X Δ[n])
    let R₂ : (X ⊗ Δ[n] : SSet.{u}).Subcomplex := over Δ[n] P
    let r₁ : (R₁ : SSet.{u}) ⟶ (Q : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u}) :=
      lift (Subcomplex.lift (R₁.ι ≫ fst _ _) (by rintro Δ _ ⟨x, rfl⟩; exact x.2.1))
        (Subcomplex.lift (R₁.ι ≫ snd _ _) (by rintro Δ _ ⟨x, rfl⟩; exact x.2.2))
    let r₂ : (R₂ : SSet.{u}) ⟶ (P : SSet.{u}) ⊗ Δ[n] :=
      lift (Subcomplex.lift (R₂.ι ≫ fst _ _) (by rintro Δ _ ⟨x, rfl⟩; exact x.2)) (R₂.ι ≫ snd _ _)
    have h₁ : IsMarkedOver W.hom p (r₁ ≫ u') :=
      ⟨by rw [Category.assoc]; exact congrArg (r₁ ≫ ·) hu, fun _ _ => hW.isCoCartesianEdge _⟩
    have h₂ : IsMarkedOver W.hom p (r₂ ≫ v') :=
      ⟨by rw [Category.assoc]; exact congrArg (r₂ ≫ ·) hv, fun _ _ => hW.isCoCartesianEdge _⟩
    have huv' : (Subcomplex.homOfLE h ▷ _) ≫ u' = ((P : SSet.{u}) ◁ (∂Δ[n]).ι) ≫ v' := huv
    obtain ⟨k, hk, hk₁, hk₂⟩ := h₁.exists_glue h₂ fun Δ x hx hx' =>
      congrArg (fun f : (P : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left =>
        f.app Δ (⟨x.1, hx'⟩, ⟨x.2, hx.2⟩)) huv'
    have hle : rim P Q ∂Δ[n] ≤ R₁ ⊔ R₂ := fun Δ x hx =>
      (mem_rim.1 hx).2.imp (fun h => ⟨hx.1, h⟩) id
    obtain ⟨F, hF, hFk⟩ := H.2 _ _ _ (hk.of_le hle)
    let r : (Q : SSet.{u}) ⊗ Δ[n] ⟶ (over Δ[n] Q : SSet.{u}) :=
      Subcomplex.lift (Q.ι ▷ Δ[n]) (by rintro Δ _ ⟨x, rfl⟩; exact x.1.2)
    refine ⟨r ≫ F, ?_, ?_, ?_⟩
    · rw [Category.assoc, hF.comp]
      rfl
    · ext Δ x
      exact (hFk Δ (x.1.1, x.2.1) (mem_rim.2 ⟨x.1.2, Or.inl x.2.2⟩)).trans
        (hk₁ Δ (x.1.1, x.2.1) ⟨x.1.2, x.2.2⟩)
    · ext Δ x
      exact (hFk Δ (x.1.1, x.2) (mem_rim.2 ⟨h _ x.1.2, Or.inr x.1.2⟩)).trans
        (hk₂ Δ (x.1.1, x.2) x.1.2)
  · intro H
    refine ⟨h, fun T T' f hf => ?_⟩
    let s₁ : (Q : SSet.{u}) ⊗ (T' : SSet.{u}) ⟶ (rim P Q T' : SSet.{u}) :=
      Subcomplex.lift (Q.ι ⊗ₘ T'.ι) (by
        rintro Δ _ ⟨x, rfl⟩
        exact mem_rim.2 ⟨x.1.2, Or.inl x.2.2⟩)
    let s₂ : (P : SSet.{u}) ⊗ T ⟶ (rim P Q T' : SSet.{u}) :=
      Subcomplex.lift (P.ι ▷ T) (by
        rintro Δ _ ⟨x, rfl⟩
        exact mem_rim.2 ⟨h _ x.1.2, Or.inr x.1.2⟩)
    obtain ⟨w, hw, hw₁, hw₂⟩ := exists_extension
      (H T'.ι (MorphismProperty.monomorphisms.infer_property _)) (s₁ ≫ f) (s₂ ≫ f)
      (by rw [Category.assoc, hf.comp]; rfl) (by rw [Category.assoc, hf.comp]; rfl) rfl
    let r : (over T Q : SSet.{u}) ⟶ (Q : SSet.{u}) ⊗ T :=
      lift (Subcomplex.lift ((over T Q).ι ≫ fst _ _) (by rintro Δ _ ⟨x, rfl⟩; exact x.2))
        ((over T Q).ι ≫ snd _ _)
    refine ⟨r ≫ w, ⟨?_, fun _ _ => hW.isCoCartesianEdge _⟩, fun Δ x hx => ?_⟩
    · rw [Category.assoc]
      exact congrArg (r ≫ ·) hw
    · rcases (mem_rim.1 hx).2 with hx' | hx'
      · exact congrArg (fun f : (Q : SSet.{u}) ⊗ (T' : SSet.{u}) ⟶ W.left =>
          f.app Δ (⟨x.1, hx.1⟩, ⟨x.2, hx'⟩)) hw₁
      · exact congrArg (fun f : (P : SSet.{u}) ⊗ T ⟶ W.left => f.app Δ (⟨x.1, hx'⟩, x.2)) hw₂

/-- The simplices with all vertices in a union of sets closed under targets of edges have all
vertices in one of them. -/
theorem fullSubcomplex_sUnion {S : Set (Set (X _⦋0⦌))}
    (hS : ∀ P ∈ S, ∀ a b : X _⦋0⦌, Edge a b → a ∈ P → b ∈ P) :
    fullSubcomplex X (⋃₀ S) = sSup (fullSubcomplex X '' S) := by
  refine le_antisymm (fun m x hx => ?_) (sSup_le ?_)
  · obtain ⟨P, hP, hx₀⟩ := hx (SimplexCategory.const ⦋0⦌ m.unop 0)
    have hle : fullSubcomplex X P ≤ sSup (fullSubcomplex X '' S) :=
      le_sSup (Set.mem_image_of_mem _ hP)
    refine hle _ fun w => ?_
    let θ : ⦋1⦌ ⟶ m.unop := SimplexCategory.mkOfLe 0 (w.toOrderHom 0) (Fin.zero_le _)
    have h : ∀ (i : Fin 2) (w' : ⦋0⦌ ⟶ m.unop), SimplexCategory.δ i ≫ θ = w' →
        X.δ i (X.map θ.op x) = X.map w'.op x := fun i w' e => by
      rw [← e, op_comp]
      exact (Functor.map_comp_apply X θ.op (SimplexCategory.δ i).op x).symm
    refine hS P hP _ _ (Edge.mk (X.map θ.op x) (h 1 _ ?_) (h 0 w ?_)) hx₀ <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q => by fin_cases q; rfl))
  · rintro _ ⟨P, hP, rfl⟩ m x hx w
    exact ⟨P, hP, hx w⟩

/-- **Unions.**  Let `S` be a set of sets of points closed under targets of edges and under
intersections.  If restriction of maps into a left fibration from each member to its part in `D` is
a trivial fibration, so is restriction from the union to its part in `D`. -/
theorem restricts_sUnion [Quasicategory B] (hW : leftFibrations W.hom) (p : X ⟶ B)
    {D : Set (X _⦋0⦌)} {S : Set (Set (X _⦋0⦌))}
    (hS : ∀ P ∈ S, ∀ a b : X _⦋0⦌, Edge a b → a ∈ P → b ∈ P)
    (hi : ∀ P ∈ S, ∀ Q ∈ S, P ∩ Q ∈ S)
    (h : ∀ P ∈ S, Restricts (subInclusion p (show fullSubcomplex X (D ∩ P) ≤ fullSubcomplex X P from
      fun _ _ hx v => (hx v).2)) W) :
    Restricts (subInclusion p (show fullSubcomplex X (D ∩ ⋃₀ S) ≤ fullSubcomplex X (⋃₀ S) from
      fun _ _ hx v => (hx v).2)) W := by
  have hinf : ∀ P Q : Set (X _⦋0⦌),
      fullSubcomplex X (P ∩ Q) = fullSubcomplex X P ⊓ fullSubcomplex X Q := fun P Q =>
    le_antisymm (fun _ _ hx => ⟨fun v => (hx v).1, fun v => (hx v).2⟩)
      fun _ _ hx v => ⟨hx.1 v, hx.2 v⟩
  rw [← extends_iff_restricts hW, hinf, fullSubcomplex_sUnion hS]
  refine .inf_sSup hW.isCoCartesianFibration ?_ ?_
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact ⟨P ∩ Q, hi P hP Q hQ, hinf P Q⟩
  · rintro _ ⟨P, hP, rfl⟩
    rw [← hinf, extends_iff_restricts hW]
    exact h P hP

end InfinityCat.LeftLocalization

end
