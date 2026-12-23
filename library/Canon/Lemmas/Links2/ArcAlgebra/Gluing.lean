/-
Gluing surfaces given by their components and numbers of saddles.
-/
import Canon.Lemmas.Frobenius.StateSumMaps
import Canon.Khovanov.ArcAlgebra.Surface

/-!
# Gluing surfaces with given Euler characteristics

The linear map of a surface for a commutative Frobenius algebra depends on its components and their
genera.  Here the genera come from the Euler characteristics of the components, which add up when
surfaces are glued along circles.
-/

namespace Published2.ArcAlgebra

variable {I O E P P' P'' : Type*} [Fintype I] [Fintype O] [Fintype E] [Fintype P] [Fintype P']
  [Fintype P''] [DecidableEq P] [DecidableEq P'] [DecidableEq P''] [DecidableEq O] [DecidableEq E]

/-- The numbers `σ p` are minus the Euler characteristics of the components `p` of an orientable
surface with the given boundary circles: each component has a genus. -/
def IsSaddleCount (s : I → P) (t : O → P) (σ : P → ℕ) : Prop :=
  ∀ p, ∃ g, 2 * g + Fintype.card {i // s i = p} + Fintype.card {o // t o = p} = 2 + σ p

omit [Fintype P] [DecidableEq O] in
/-- The genus of a component from its Euler characteristic. -/
theorem IsSaddleCount.two_mul_genus {s : I → P} {t : O → P} {σ : P → ℕ} (h : IsSaddleCount s t σ)
    (p : P) : 2 * KhovanovArc.genusOfSaddles s t σ p + Fintype.card {i // s i = p} +
      Fintype.card {o // t o = p} = 2 + σ p := by
  obtain ⟨g, hg⟩ := h p
  rw [KhovanovArc.genusOfSaddles, ← Fintype.card_subtype, ← Fintype.card_subtype]
  omega

omit [Fintype P] [DecidableEq O] in
/-- The number of saddles determines the genus. -/
theorem IsSaddleCount.genus_eq {s : I → P} {t : O → P} {σ : P → ℕ} {g : P → ℕ}
    (h : ∀ p, 2 * g p + Fintype.card {i // s i = p} + Fintype.card {o // t o = p} = 2 + σ p) :
    KhovanovArc.genusOfSaddles s t σ = g := funext fun p => by
  have h1 := IsSaddleCount.two_mul_genus (fun q => ⟨g q, h q⟩) p
  have h2 := h p
  omega

omit [Fintype P''] in
/-- The number of points over `c` of a family over a disjoint union, counted fibre by fibre. -/
theorem sum_card_fiber {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] (f : I₁ → P) (f' : I₂ → P')
    (κ : P ⊕ P' → P'') (c : P'') :
    ∑ v with κ v = c, Sum.elim (fun p => Fintype.card {i // f i = p})
        (fun p => Fintype.card {i // f' i = p}) v =
      Fintype.card {i // κ (Sum.inl (f i)) = c} + Fintype.card {i // κ (Sum.inr (f' i)) = c} := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.card_subtype]
  congr 1
  · rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter fun p => κ (.inl p) = c)
      fun i hi => by simpa using hi]
    refine Finset.sum_congr rfl fun p hp => congrArg Finset.card ?_
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨fun h => ⟨h ▸ hp, h⟩, fun h => h.2⟩
  · rw [Finset.card_eq_sum_card_fiberwise (f := f') (t := Finset.univ.filter fun p => κ (.inr p) = c)
      fun i hi => by simpa using hi]
    refine Finset.sum_congr rfl fun p hp => congrArg Finset.card ?_
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨fun h => ⟨h ▸ hp, h⟩, fun h => h.2⟩

section Disjoint

variable {I' O' : Type*} [Fintype I'] [Fintype O'] {s : I → P} {t : O → P} {σ : P → ℕ} {s' : I' → P'}
  {t' : O' → P'} {σ' : P' → ℕ}

omit [Fintype P] [Fintype P'] in
/-- The number of elements over a point of the first part of a disjoint union of maps. -/
theorem card_sumMap_fiber_inl (s : I → P) (s' : I' → P') (p : P) :
    Fintype.card {i // Sum.map s s' i = .inl p} = Fintype.card {i // s i = p} :=
  Fintype.card_congr
    { toFun := fun i => match i with
        | ⟨.inl i, h⟩ => ⟨i, Sum.inl_injective h⟩
      invFun := fun i => ⟨.inl i, congrArg Sum.inl i.2⟩
      left_inv := by rintro ⟨i | i, h⟩ <;> simp at h ⊢
      right_inv := fun _ => rfl }

omit [Fintype P] [Fintype P'] in
/-- The number of elements over a point of the second part of a disjoint union of maps. -/
theorem card_sumMap_fiber_inr (s : I → P) (s' : I' → P') (p : P') :
    Fintype.card {i // Sum.map s s' i = .inr p} = Fintype.card {i // s' i = p} :=
  Fintype.card_congr
    { toFun := fun i => match i with
        | ⟨.inr i, h⟩ => ⟨i, Sum.inr_injective h⟩
      invFun := fun i => ⟨.inr i, congrArg Sum.inr i.2⟩
      left_inv := by rintro ⟨i | i, h⟩ <;> simp at h ⊢
      right_inv := fun _ => rfl }

omit [Fintype P] [Fintype P'] [DecidableEq O] in
/-- The Euler characteristics of the components of a disjoint union. -/
theorem IsSaddleCount.sumMap (h : IsSaddleCount s t σ) (h' : IsSaddleCount s' t' σ') :
    IsSaddleCount (Sum.map s s') (Sum.map t t') (Sum.elim σ σ') := by
  rintro (p | p)
  · simpa only [card_sumMap_fiber_inl, Sum.elim_inl] using h p
  · simpa only [card_sumMap_fiber_inr, Sum.elim_inr] using h' p

omit [Fintype P] [Fintype P'] [DecidableEq O] in
/-- The genera of the components of a disjoint union. -/
theorem IsSaddleCount.genus_sumMap (h : IsSaddleCount s t σ) (h' : IsSaddleCount s' t' σ') :
    KhovanovArc.genusOfSaddles (Sum.map s s') (Sum.map t t') (Sum.elim σ σ') =
      Sum.elim (KhovanovArc.genusOfSaddles s t σ) (KhovanovArc.genusOfSaddles s' t' σ') := by
  refine IsSaddleCount.genus_eq ?_
  rintro (p | p)
  · simpa only [card_sumMap_fiber_inl, Sum.elim_inl] using h.two_mul_genus p
  · simpa only [card_sumMap_fiber_inr, Sum.elim_inr] using h'.two_mul_genus p

end Disjoint

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] [Coalgebra k A]
  [FrobeniusAlgebra k A]

/-- **Gluing surfaces.** The composite of the maps of two surfaces is the map of the glued surface,
the Euler characteristics of the components being added. -/
theorem stateSum_comp_saddles {s : I → P} {t : E → P} {σ : P → ℕ} {s' : E → P'} {t' : O → P'}
    {σ' : P' → ℕ} (h : IsSaddleCount s t σ) (h' : IsSaddleCount s' t' σ') (κ : P ⊕ P' → P'')
    (σ'' : P'' → ℕ) (hκ : ∀ e, κ (Sum.inl (t e)) = κ (Sum.inr (s' e)))
    (hsurj : Function.Surjective κ)
    (hconn : ∀ a b, κ a = κ b →
      Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (t e) ∧ b = Sum.inr (s' e)) a b)
    (hσ : ∀ c, σ'' c = ∑ v with κ v = c, Sum.elim σ σ' v) :
    FrobeniusAlgebra.stateSum k A s' t' (KhovanovArc.genusOfSaddles s' t' σ') ∘ₗ
        FrobeniusAlgebra.stateSum k A s t (KhovanovArc.genusOfSaddles s t σ) =
      FrobeniusAlgebra.stateSum k A (fun i => κ (Sum.inl (s i))) (fun o => κ (Sum.inr (t' o)))
        (KhovanovArc.genusOfSaddles (fun i => κ (Sum.inl (s i))) (fun o => κ (Sum.inr (t' o)))
          σ'') := by
  refine FrobeniusAlgebra.stateSum_comp k A s t _ s' t' _ κ _ hκ hsurj hconn fun c => ?_
  have h1 := FrobeniusAlgebra.card_fiber_le_card_fiber_add_one (fun e => Sum.inl (t e))
    (fun e => Sum.inr (s' e)) κ hκ (fun a b hab => Relation.EqvGen.mono
      (fun a b ⟨e, h1, h2⟩ => ⟨e, h1.symm, h2.symm⟩) _ _ (hconn a b hab)) c
  have h2 : 2 * ∑ v with κ v = c, Sum.elim (KhovanovArc.genusOfSaddles s t σ)
      (KhovanovArc.genusOfSaddles s' t' σ') v +
      ∑ v with κ v = c, Sum.elim (fun p => Fintype.card {i // s i = p})
        (fun p => Fintype.card {i // s' i = p}) v +
      ∑ v with κ v = c, Sum.elim (fun p => Fintype.card {i // t i = p})
        (fun p => Fintype.card {i // t' i = p}) v =
      2 * Fintype.card {v // κ v = c} + σ'' c := by
    rw [hσ, Fintype.card_subtype, mul_comm 2 (Finset.card _), ← smul_eq_mul (Finset.card _),
      ← Finset.sum_const, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases v with p | p
    · exact h.two_mul_genus p
    · exact h'.two_mul_genus p
  rw [sum_card_fiber, sum_card_fiber] at h2
  have h3 : Fintype.card {e // κ (Sum.inr (s' e)) = c} = Fintype.card {e // κ (Sum.inl (t e)) = c} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun e => by rw [hκ e])
  rw [KhovanovArc.genusOfSaddles, ← Fintype.card_subtype, ← Fintype.card_subtype]
  omega

omit [Fintype P''] [DecidableEq P] [Fintype P] [DecidableEq P'] [Fintype P'] in
/-- The points over `c`, counted over the elements of a set between them and `c`. -/
theorem sum_card_points {Z X : Type*} [Finite Z] [Fintype X] [DecidableEq X] {x : Z → X} {h : X → P''}
    {y : Z → P''} (hh : ∀ z, h (x z) = y z) (c : P'') :
    ∑ v, (if h v = c then Nat.card {z // x z = v} else 0) = Nat.card {z // y z = c} := by
  cases nonempty_fintype Z
  rw [← Finset.sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := x) (t := Finset.univ.filter fun v => h v = c)
      fun z hz => by simpa [hh] using hz]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card ?_
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact ⟨fun h => ⟨by rw [← hh, h, hv], h⟩, fun h => h.2⟩

/-- **Gluing surfaces made of points.** The components `X₁`, `X₂` of a first surface, `X₃` of a
second one and `Y` of the glued surface, as well as the circles `E₁`, `E₂` between them, are classes
of points of one finite set `Z`, and each class of points has as many saddles as points, up to a
factor. -/
theorem stateSum_comp_points {Z X₁ X₂ X₃ E₁ E₂ Y : Type*} [Finite Z] [Fintype X₁] [Fintype X₂]
    [Fintype X₃] [Fintype E₁] [Fintype E₂] [Fintype Y] [DecidableEq X₁] [DecidableEq X₂]
    [DecidableEq X₃] [DecidableEq E₁] [DecidableEq E₂] [DecidableEq Y] {x₁ : Z → X₁} {x₂ : Z → X₂}
    {x₃ : Z → X₃} {e₁ : Z → E₁} {e₂ : Z → E₂} {y : Z → Y} (hx₁ : x₁.Surjective)
    (hx₂ : x₂.Surjective) (hx₃ : x₃.Surjective) (he₁ : e₁.Surjective) (he₂ : e₂.Surjective)
    (hy : y.Surjective) {f₁ : E₁ → X₁} {f₂ : E₂ → X₂} {f₃ : E₁ ⊕ E₂ → X₃}
    (hf₁ : ∀ z, f₁ (e₁ z) = x₁ z) (hf₂ : ∀ z, f₂ (e₂ z) = x₂ z)
    (hf₃ : ∀ z, f₃ (.inl (e₁ z)) = x₃ z) (hf₃' : ∀ z, f₃ (.inr (e₂ z)) = x₃ z)
    {h₁ : X₁ → Y} {h₂ : X₂ → Y} {h₃ : X₃ → Y} (hh₁ : ∀ z, h₁ (x₁ z) = y z)
    (hh₂ : ∀ z, h₂ (x₂ z) = y z) (hh₃ : ∀ z, h₃ (x₃ z) = y z)
    (hgen : ∀ z w, y z = y w →
      Relation.EqvGen (fun z w => x₁ z = x₁ w ∨ x₂ z = x₂ w ∨ x₃ z = x₃ w) z w)
    {s : I → X₁ ⊕ X₂} {t : O → X₃} {m₁ m₂ : ℕ}
    (hs : IsSaddleCount s (Sum.map f₁ f₂) (Sum.elim (fun v => m₁ * Nat.card {z // x₁ z = v})
      fun v => m₂ * Nat.card {z // x₂ z = v}))
    (ht : IsSaddleCount f₃ t fun v => Nat.card {z // x₃ z = v}) :
    FrobeniusAlgebra.stateSum k A f₃ t
        (KhovanovArc.genusOfSaddles f₃ t fun v => Nat.card {z // x₃ z = v}) ∘ₗ
      FrobeniusAlgebra.stateSum k A s (Sum.map f₁ f₂)
        (KhovanovArc.genusOfSaddles s (Sum.map f₁ f₂)
          (Sum.elim (fun v => m₁ * Nat.card {z // x₁ z = v})
            fun v => m₂ * Nat.card {z // x₂ z = v})) =
      FrobeniusAlgebra.stateSum k A (fun i => Sum.elim h₁ h₂ (s i)) (fun o => h₃ (t o))
        (KhovanovArc.genusOfSaddles (fun i => Sum.elim h₁ h₂ (s i)) (fun o => h₃ (t o))
          fun v => (m₁ + m₂ + 1) * Nat.card {z // y z = v}) := by
  cases nonempty_fintype Z
  have hhκ : ∀ z, Sum.elim h₁ h₂ (.inl (x₁ z)) = y z := hh₁
  refine stateSum_comp_saddles k A hs ht (Sum.elim (Sum.elim h₁ h₂) h₃) _ ?_ ?_ ?_ ?_
  · rintro (e | e)
    · obtain ⟨z, rfl⟩ := he₁ e
      simp [hf₁, hf₃, hh₁, hh₃]
    · obtain ⟨z, rfl⟩ := he₂ e
      simp [hf₂, hf₃', hh₂, hh₃]
  · intro v
    obtain ⟨z, rfl⟩ := hy v
    exact ⟨.inr (x₃ z), hh₃ z⟩
  · -- the vertices over one point are joined, and so are those over points of one component
    have j₁ : ∀ z, Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (Sum.map f₁ f₂ e) ∧
        b = Sum.inr (f₃ e)) (.inl (.inl (x₁ z))) (.inr (x₃ z)) := fun z =>
      .rel _ _ ⟨.inl (e₁ z), by simp [hf₁], by rw [hf₃]⟩
    have j₂ : ∀ z, Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (Sum.map f₁ f₂ e) ∧
        b = Sum.inr (f₃ e)) (.inl (.inr (x₂ z))) (.inr (x₃ z)) := fun z =>
      .rel _ _ ⟨.inr (e₂ z), by simp [hf₂], by rw [hf₃']⟩
    have key : ∀ z w, Relation.EqvGen (fun z w => x₁ z = x₁ w ∨ x₂ z = x₂ w ∨ x₃ z = x₃ w) z w →
        Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (Sum.map f₁ f₂ e) ∧ b = Sum.inr (f₃ e))
          (.inr (x₃ z)) (.inr (x₃ w)) := by
      intro z w hzw
      induction hzw with
      | rel a b hab =>
        rcases hab with h | h | h
        · exact ((j₁ a).symm _ _).trans _ _ _ (h ▸ j₁ b)
        · exact ((j₂ a).symm _ _).trans _ _ _ (h ▸ j₂ b)
        · exact h ▸ .refl _
      | refl a => exact .refl _
      | symm a b _ ih => exact ih.symm _ _
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    have hv : ∀ v, ∃ z, Sum.elim (Sum.elim h₁ h₂) h₃ v = y z ∧
        Relation.EqvGen (fun a b => ∃ e, a = Sum.inl (Sum.map f₁ f₂ e) ∧ b = Sum.inr (f₃ e)) v
          (.inr (x₃ z)) := by
      rintro ((v | v) | v)
      · obtain ⟨z, rfl⟩ := hx₁ v
        exact ⟨z, hh₁ z, j₁ z⟩
      · obtain ⟨z, rfl⟩ := hx₂ v
        exact ⟨z, hh₂ z, j₂ z⟩
      · obtain ⟨z, rfl⟩ := hx₃ v
        exact ⟨z, hh₃ z, .refl _⟩
    intro a b hab
    obtain ⟨z, hz, ha⟩ := hv a
    obtain ⟨w, hw, hb⟩ := hv b
    exact ha.trans _ _ _ ((key z w (hgen z w (hz.symm.trans (hab.trans hw)))).trans _ _ _
      (hb.symm _ _))
  · intro c
    have e₁ : ∑ v, (if h₁ v = c then m₁ * Nat.card {z // x₁ z = v} else 0) =
        m₁ * Nat.card {z // y z = c} := by
      simp only [← mul_ite_zero, ← Finset.mul_sum, sum_card_points hh₁]
    have e₂ : ∑ v, (if h₂ v = c then m₂ * Nat.card {z // x₂ z = v} else 0) =
        m₂ * Nat.card {z // y z = c} := by
      simp only [← mul_ite_zero, ← Finset.mul_sum, sum_card_points hh₂]
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) e₁ e₂) (sum_card_points hh₃ c)).symm
    ring

end Published2.ArcAlgebra
