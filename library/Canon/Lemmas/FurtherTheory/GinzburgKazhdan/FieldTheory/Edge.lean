/-
Contracting one pair of legs of a surface value.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.SurfaceValue
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.GenusQuotient

/-!
# Gluing two legs of a surface value

Contracting two legs of a product of members of a surface family through its involution gives the
product in which the components of the two legs are merged: their genera are added when they
differ, and the genus is raised by one when they agree.

## Main results

* `FurtherTheory.GinzburgKazhdan.SurfaceFamily.IsSurfaceValue.exists_reduction_unit`: one pair.
-/

noncomputable section

open GarsideBaxter.MooreTachikawa
open scoped Classical

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- A twisted reduction of a relabelling is one of every algebra isomorphic to it. -/
theorem IsTwistedReduction.transport {θ : GroupInvolution G} {α α' β κ : Type}
    {X : HamiltonianAlgebra fun _ : α ↦ G}
    {T : HamiltonianAlgebra fun _ : α' ↦ G} (σ : α' ≃ α) (hT : T.Isomorphic (X.reindex σ))
    {i j : κ → α'} {e : β → α'} {Z : HamiltonianAlgebra fun _ : β ↦ G}
    (hZ : IsTwistedReduction θ X (σ ∘ i) (σ ∘ j) (σ ∘ e) Z) :
    IsTwistedReduction θ T i j e Z :=
  ((isTwistedReduction_reindex_iff σ).2 hZ).of_isomorphic_source hT

namespace SurfaceFamily

variable {F : SurfaceFamily G} {α β V : Type} [Finite α] [Finite β] [Fintype V] {v : α → V}
  {g : V → ℕ} {T : HamiltonianAlgebra fun _ : α ↦ G}

omit [Fintype V] in
/-- The components of two legs, with these legs contracted, give one member of the family. -/
theorem exists_reduction_pair (hT : F.IsSurfaceValue v g T) {a b : α} {e : β → α}
    (he : IsPairing (fun _ : Unit ↦ a) (fun _ ↦ b) e) (hV : ∀ c, c = v a ∨ c = v b) :
    IsTwistedReduction F.involution T (fun _ : Unit ↦ a) (fun _ ↦ b) e
      (F.value β (if v a = v b then g (v a) + 1 else g (v a) + g (v b))) := by
  by_cases hab : v a = v b
  · let _ : Unique V := ⟨⟨v a⟩, fun c ↦ (hV c).elim id fun h ↦ h.trans hab.symm⟩
    rw [if_pos hab]
    refine IsTwistedReduction.transport (Equiv.refl α) ?_ (F.selfGlue a b e _ he)
    exact hT.isomorphic (isSurfaceValue_value v g)
  · rw [if_neg hab]
    let σ : α ≃ {x // v x = v a} ⊕ {x // ¬v x = v a} :=
      (Equiv.sumCompl fun x ↦ v x = v a).symm
    let τ : V ≃ Unit ⊕ Unit :=
      { toFun := fun c ↦ if c = v a then Sum.inl () else Sum.inr ()
        invFun := Sum.elim (fun _ ↦ v a) fun _ ↦ v b
        left_inv := fun c ↦ by
          rcases hV c with rfl | rfl
          · simp
          · simp [Ne.symm hab]
        right_inv := by rintro (⟨⟩ | ⟨⟩) <;> simp [Ne.symm hab] }
    have hX : F.IsSurfaceValue (fun _ ↦ ()) (fun _ : Unit ↦ g (v a))
        (F.value {x // v x = v a} (g (v a))) := isSurfaceValue_value _ _
    have hY : F.IsSurfaceValue (fun _ ↦ ()) (fun _ : Unit ↦ g (v b))
        (F.value {x // ¬v x = v a} (g (v b))) := isSurfaceValue_value _ _
    have hprod := (hX.prod hY).reindex σ τ (v' := v) (g' := g) (fun x ↦ ?_) fun c ↦ ?_
    · refine IsTwistedReduction.transport σ (hT.isomorphic hprod) ?_
      have ha : σ a = Sum.inl ⟨a, rfl⟩ :=
        Equiv.sumCompl_symm_apply_of_pos (p := fun x ↦ v x = v a) rfl
      have hb : σ b = Sum.inr ⟨b, Ne.symm hab⟩ :=
        Equiv.sumCompl_symm_apply_of_neg (p := fun x ↦ v x = v a) (Ne.symm hab)
      have hi : σ ∘ (fun _ : Unit ↦ a) = fun _ ↦ Sum.inl ⟨a, rfl⟩ := funext fun _ ↦ ha
      have hj : σ ∘ (fun _ : Unit ↦ b) = fun _ ↦ Sum.inr ⟨b, Ne.symm hab⟩ := funext fun _ ↦ hb
      rw [hi, hj]
      refine F.glue _ _ _ _ _ ?_
      rw [← hi, ← hj]
      show Function.Bijective _
      rw [← Sum.comp_elim, ← Sum.comp_elim]
      exact σ.bijective.comp he
    · by_cases hx : v x = v a
      · rw [show σ x = Sum.inl ⟨x, hx⟩ from
          Equiv.sumCompl_symm_apply_of_pos (p := fun x ↦ v x = v a) hx]
        simp [τ, hx]
      · rw [show σ x = Sum.inr ⟨x, hx⟩ from
          Equiv.sumCompl_symm_apply_of_neg (p := fun x ↦ v x = v a) hx]
        simp [τ, hx]
    · rcases hV c with rfl | rfl
      · simp [τ]
      · simp [τ, Ne.symm hab]

/-- Reducing one pair of legs merges their components. -/
theorem IsSurfaceValue.exists_reduction_unit
    (hT : F.IsSurfaceValue v g T) {a b : α} {e : β → α}
    (he : IsPairing (fun _ : Unit ↦ a) (fun _ ↦ b) e) :
    ∃ (V₁ : Type) (_ : Fintype V₁) (π : V → V₁) (g₁ : V₁ → ℕ)
      (Z : HamiltonianAlgebra fun _ : β ↦ G),
      IsGenusQuotient (fun _ : Unit ↦ v a) (fun _ ↦ v b) g π g₁ ∧
        IsTwistedReduction F.involution T (fun _ : Unit ↦ a) (fun _ ↦ b) e Z ∧
        F.IsSurfaceValue (π ∘ v ∘ e) g₁ Z := by
  let p : V → Prop := fun c ↦ c = v a ∨ c = v b
  let h₀ := if v a = v b then g (v a) + 1 else g (v a) + g (v b)
  let π : V → Unit ⊕ {c // ¬p c} := fun c ↦ if h : p c then Sum.inl () else Sum.inr ⟨c, h⟩
  have hπp : ∀ c, p c → π c = Sum.inl () := fun c h ↦ dif_pos h
  have hπn : ∀ c (h : ¬p c), π c = Sum.inr ⟨c, h⟩ := fun c h ↦ dif_neg h
  have hq : IsGenusQuotient (fun _ : Unit ↦ v a) (fun _ ↦ v b) g π
      (Sum.elim (fun _ ↦ h₀) fun c ↦ g c.1) := by
    refine ⟨?_, fun _ ↦ (hπp _ (Or.inl rfl)).trans (hπp _ (Or.inr rfl)).symm, fun x y hxy ↦ ?_,
      ?_⟩
    · rintro (⟨⟩ | c)
      · exact ⟨v a, hπp _ (Or.inl rfl)⟩
      · exact ⟨c.1, hπn _ c.2⟩
    · have hab : Relation.EqvGen (fun x y ↦ ∃ _ : Unit, x = v a ∧ y = v b) (v a) (v b) :=
        .rel _ _ ⟨(), rfl, rfl⟩
      by_cases hx : p x
      · by_cases hy : p y
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          exacts [.refl _, hab, .symm _ _ hab, .refl _]
        · rw [hπp _ hx, hπn _ hy] at hxy
          exact absurd hxy Sum.inl_ne_inr
      · by_cases hy : p y
        · rw [hπn _ hx, hπp _ hy] at hxy
          exact absurd hxy Sum.inr_ne_inl
        · rw [hπn _ hx, hπn _ hy] at hxy
          rw [show x = y from congrArg Subtype.val (Sum.inr_injective hxy)]
          exact .refl _
    · rintro (u | c)
      · obtain rfl : u = () := rfl
        have hfib : ∀ [DecidablePred fun c ↦ π c = Sum.inl ()],
            ({c | π c = Sum.inl ()} : Finset V) = {v a, v b} := by
          intro _
          ext c
          by_cases hc : p c
          · simpa [hπp c hc, p] using hc
          · simpa [hπn c hc, p] using hc
        simp only [hfib, hπp _ (Or.inl rfl : p (v a)), Sum.elim_inl, Finset.filter_true,
          Finset.univ_unique, Finset.card_singleton, h₀]
        split_ifs with h
        · rw [h, Finset.pair_eq_singleton, Finset.sum_singleton]
          push_cast
          ring
        · rw [Finset.sum_pair h]
          push_cast
          ring
      · have hfib : ∀ [DecidablePred fun d ↦ π d = Sum.inr c],
            ({d | π d = Sum.inr c} : Finset V) = {c.1} := by
          intro _
          ext d
          by_cases hd : p d
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπp d hd, reduceCtorEq,
              Finset.mem_singleton, false_iff]
            rintro rfl
            exact c.2 hd
          · simp [hπn d hd, Subtype.ext_iff]
        simp [hfib, hπp _ (Or.inl rfl : p (v a))]
  obtain ⟨P, hP, -⟩ := F.exists_isSurfaceValue
    (fun x : {x // p (v x)} ↦ (⟨v x.1, x.2⟩ : {c // p c})) fun c ↦ g c.1
  obtain ⟨R, hR, -⟩ := F.exists_isSurfaceValue
    (fun x : {x // ¬p (v x)} ↦ (⟨v x.1, x.2⟩ : {c // ¬p c})) fun c ↦ g c.1
  let σ : α ≃ {x // p (v x)} ⊕ {x // ¬p (v x)} := (Equiv.sumCompl fun x ↦ p (v x)).symm
  have hσp : ∀ x (h : p (v x)), σ x = Sum.inl ⟨x, h⟩ := fun x h ↦
    Equiv.sumCompl_symm_apply_of_pos (p := fun x ↦ p (v x)) h
  have hσn : ∀ x (h : ¬p (v x)), σ x = Sum.inr ⟨x, h⟩ := fun x h ↦
    Equiv.sumCompl_symm_apply_of_neg (p := fun x ↦ p (v x)) h
  have hsplit := hT.isomorphic <| (hP.prod hR).reindex σ (Equiv.sumCompl p).symm (v' := v)
    (g' := g) (fun x ↦ by
      by_cases hx : p (v x)
      · rw [hσp x hx, Equiv.sumCompl_symm_apply_of_pos hx]
        rfl
      · rw [hσn x hx, Equiv.sumCompl_symm_apply_of_neg hx]
        rfl) fun c ↦ by
      by_cases hc : p c
      · simp [Equiv.sumCompl_symm_apply_of_pos hc]
      · simp [Equiv.sumCompl_symm_apply_of_neg hc]
  let eP : {y // p (v (e y))} → {x // p (v x)} := fun y ↦ ⟨e y.1, y.2⟩
  let f : β → {y // p (v (e y))} ⊕ {x // ¬p (v x)} := fun y ↦
    if h : p (v (e y)) then Sum.inl ⟨y, h⟩ else Sum.inr ⟨e y, h⟩
  have hinj : Function.Injective e := fun y y' h ↦
    Sum.inl_injective (he.1 (a₁ := Sum.inl y) (a₂ := Sum.inl y') h)
  have hsurj : ∀ x, x ≠ a → x ≠ b → ∃ y, e y = x := fun x ha hb ↦ by
    obtain ⟨y | u | u, rfl⟩ := he.2 x
    exacts [⟨y, rfl⟩, absurd rfl ha, absurd rfl hb]
  have hf : ∀ y, σ (e y) = Sum.map eP id (f y) := fun y ↦ by
    by_cases h : p (v (e y))
    · simp [f, eP, h, hσp _ h]
    · simp [f, h, hσn _ h]
  have hfbij : Function.Bijective f := by
    refine ⟨fun y y' h ↦ hinj (σ.injective (by rw [hf, hf, h])), ?_⟩
    rintro (y | x)
    · exact ⟨y.1, dif_pos y.2⟩
    · obtain ⟨y, hy⟩ := hsurj x.1 (fun h ↦ x.2 (h ▸ Or.inl rfl)) fun h ↦ x.2 (h ▸ Or.inr rfl)
      exact ⟨y, by simp [f, hy, x.2]⟩
  have hePair : IsPairing (fun _ : Unit ↦ (⟨a, Or.inl rfl⟩ : {x // p (v x)}))
      (fun _ ↦ ⟨b, Or.inr rfl⟩) eP := by
    constructor
    · have key : ∀ z, (Sum.elim eP (Sum.elim (fun _ : Unit ↦ (⟨a, Or.inl rfl⟩ : {x // p (v x)}))
          fun _ : Unit ↦ ⟨b, Or.inr rfl⟩) z).1 =
          Sum.elim e (Sum.elim (fun _ : Unit ↦ a) fun _ : Unit ↦ b) (Sum.map Subtype.val id z) := by
        rintro (y | u | u) <;> rfl
      intro z z' h
      have := he.1 ((key z).symm.trans ((congrArg Subtype.val h).trans (key z')))
      exact Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ this
    · rintro ⟨x, hx⟩
      obtain ⟨y | u | u, rfl⟩ := he.2 x
      exacts [⟨Sum.inl ⟨y, hx⟩, rfl⟩, ⟨Sum.inr (Sum.inl u), rfl⟩, ⟨Sum.inr (Sum.inr u), rfl⟩]
  have hZP := exists_reduction_pair hP hePair fun c ↦
    c.2.imp (fun h ↦ Subtype.ext h) fun h ↦ Subtype.ext h
  have hh₀ : ∀ [Decidable ((⟨v a, Or.inl rfl⟩ : {c // p c}) = ⟨v b, Or.inr rfl⟩)],
      (if (⟨v a, Or.inl rfl⟩ : {c // p c}) = ⟨v b, Or.inr rfl⟩ then g (v a) + 1
      else g (v a) + g (v b)) = h₀ := if_congr Subtype.ext_iff rfl rfl
  simp only [hh₀] at hZP
  have hZ : IsTwistedReduction F.involution (GarsideBaxter.MooreTachikawa.prod P R)
      (Sum.inl ∘ fun _ : Unit ↦ ⟨a, Or.inl rfl⟩)
      (Sum.inl ∘ fun _ : Unit ↦ ⟨b, Or.inr rfl⟩) (Sum.map eP id)
      (GarsideBaxter.MooreTachikawa.prod (F.value {y // p (v (e y))} h₀) R) :=
    hZP.prod_left R
  refine ⟨Unit ⊕ {c // ¬p c}, inferInstance, π, Sum.elim (fun _ ↦ h₀) fun c ↦ g c.1,
    (GarsideBaxter.MooreTachikawa.prod (F.value {y // p (v (e y))} h₀) R).reindex
      (Equiv.ofBijective f hfbij), hq, IsTwistedReduction.transport σ hsplit ?_, ?_⟩
  · have := hZ.reindex (Equiv.ofBijective f hfbij)
    rwa [show (σ ∘ fun _ : Unit ↦ a) = Sum.inl ∘ fun _ ↦ ⟨a, Or.inl rfl⟩ from
        funext fun _ ↦ hσp a (Or.inl rfl),
      show (σ ∘ fun _ : Unit ↦ b) = Sum.inl ∘ fun _ ↦ ⟨b, Or.inr rfl⟩ from
        funext fun _ ↦ hσp b (Or.inr rfl),
      show σ ∘ e = Sum.map eP id ∘ Equiv.ofBijective f hfbij from funext hf]
  · have hB : F.IsSurfaceValue (fun _ ↦ ()) (fun _ : Unit ↦ h₀)
        (F.value {y // p (v (e y))} h₀) := isSurfaceValue_value _ _
    refine (hB.prod hR).reindex (Equiv.ofBijective f hfbij) (Equiv.refl _) (fun y ↦ ?_) fun c ↦ rfl
    by_cases h : p (v (e y))
    · simp [f, h, hπp _ h]
    · simp [f, h, hπn _ h]

end SurfaceFamily

end FurtherTheory.GinzburgKazhdan
