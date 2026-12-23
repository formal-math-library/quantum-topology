/-
Lemmas only: labels of classes turn signed equations into labelled ones.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.DerivedLevels

/-!
# Labelled equations

Give every class a label, additive when two pieces are glued, and every piece its sign at its
label.  Where discs have label zero and their counts vanish at the corners, the signed equation
of associativity becomes the identity of the two cuts with labels and the derived Leibniz rule
says that the operators of the loops pass through the maps of each label up to the sign of the
middle vertex.  A coefficient of a labelled count is the count of that label.

## Main results

* `FloerTheory.SignedRectangles.coeff_levelCount_single`: the count of one label.
* `FloerTheory.SignedRectangles.labelled_assoc_of_configurations`: the two cuts.
* `FloerTheory.SignedRectangles.labelled_comm_of_configurations`: the loops and the maps.
-/

open FloerAnalysis.FlavourLevels (convolve)

noncomputable section

namespace FloerTheory.SignedRectangles

variable {R : Type*} [CommRing R] {L : Type*} [AddCommMonoid L]

/-- A count of pieces of label zero is the count at label zero. -/
theorem levelCount_single_zero {T : Type*} (w : T → R) (M : T → ℤ → Prop) (n : ℤ)
    [Finite {t // M t n}] :
    levelCount (fun t => AddMonoidAlgebra.single (0 : L) (w t)) M n =
      AddMonoidAlgebra.single 0 (levelCount w M n) :=
  ((AddMonoidAlgebra.singleAddHom (0 : L)).map_finsum (Set.toFinite _)).symm

/-- **A coefficient of a labelled count is the count of that label.** -/
theorem coeff_levelCount_single {T : Type*} (lab : T → L) (w : T → R) (M : T → ℤ → Prop) (n : ℤ)
    [Finite {t // M t n}] (e : L) :
    (levelCount (fun t => AddMonoidAlgebra.single (lab t) (w t)) M n).coeff e =
      levelCount w (fun t m => M t m ∧ lab t = e) n := by
  classical
  have := Fintype.ofFinite {t // M t n}
  have : Finite {t // M t n ∧ lab t = e} :=
    Finite.of_injective (fun t => (⟨t.1, t.2.1⟩ : {t // M t n}))
      fun t t' h => Subtype.ext (congrArg Subtype.val h :)
  rw [levelCount, levelCount, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [← finsum_comp_equiv (Equiv.subtypeSubtypeEquivSubtypeInter (fun t => M t n)
      fun t => lab t = e), finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun t => by simp) fun t : {t // M t n} => w t.1

/-- A vanishing sum over a class still vanishes with the label of the class. -/
theorem finsum_single_fibre_eq_zero {T K : Type*} {glue : T → K} {σ : T → R} (k : K)
    [Finite {t // glue t = k}] (h : ∑ᶠ t : {t // glue t = k}, σ t.1 = 0) :
    ∑ᶠ t : {t // glue t = k}, AddMonoidAlgebra.single (0 : L) (σ t.1) = 0 := by
  refine ((AddMonoidAlgebra.singleAddHom (0 : L)).map_finsum (Set.toFinite _)).symm.trans ?_
  rw [h, map_zero]

section Assoc

variable {A B C P Q V : Type*} [Finite A] [Finite B] [Finite C] [Finite P] [Finite Q] [Finite V]
  {DA : A → A → Type*} {DB : B → B → Type*} {DC : C → C → Type*} {DV : V → V → Type*}
  {T₁ : A → B → P → Type*} {T₂ : P → C → V → Type*} {T₃ : B → C → Q → Type*}
  {T₄ : A → Q → V → Type*} {Rc : A → B → C → V → Type*}
  {MA : ∀ x x', DA x x' → ℤ → Prop} {MB : ∀ y y', DB y y' → ℤ → Prop}
  {MC : ∀ z z', DC z z' → ℤ → Prop} {MV : ∀ v v', DV v v' → ℤ → Prop}
  {M₁ : ∀ x y p, T₁ x y p → ℤ → Prop} {M₂ : ∀ p z v, T₂ p z v → ℤ → Prop}
  {M₃ : ∀ y z q, T₃ y z q → ℤ → Prop} {M₄ : ∀ x q v, T₄ x q v → ℤ → Prop}
  {MR : ∀ x y z v, Rc x y z v → ℤ → Prop} {K : Type*} {M : K → ℤ → Prop}
  {a : ∀ x x', DA x x' → R} {b : ∀ y y', DB y y' → R} {c : ∀ z z', DC z z' → R}
  {d : ∀ v v', DV v v' → R} {s₁ : ∀ x y p, T₁ x y p → R} {s₂ : ∀ p z v, T₂ p z v → R}
  {s₃ : ∀ y z q, T₃ y z q → R} {s₄ : ∀ x q v, T₄ x q v → R} {r : ∀ x y z v, Rc x y z v → R}
  {κ : A → R} {κ' : A → B → R} {μ : A → R} {x : A} {y : B} {z : C} {v : V}
  {glue : Configurations DA DB DC DV T₁ T₂ T₃ T₄ Rc x y z v → K}

/-- **The two cuts with labels**, where the discs at the four vertices have label zero and their
counts vanish. -/
theorem labelled_assoc_of_configurations (n : ℤ)
    (h₁ : ∀ p, IsLevelledPair (M₁ x y p) (M₂ p z v)
      fun e m => M (glue (.inl (.inl (.inl (.inl (.inl ⟨p, e⟩)))))) m)
    (h₂ : ∀ q, IsLevelledPair (M₃ y z q) (M₄ x q v)
      fun e m => M (glue (.inl (.inl (.inl (.inl (.inr ⟨q, e⟩)))))) m)
    (h₃ : ∀ x', IsLevelledPair (MA x x') (MR x' y z v)
      fun e m => M (glue (.inl (.inl (.inl (.inr ⟨x', e⟩))))) m)
    (h₄ : ∀ y', IsLevelledPair (MB y y') (MR x y' z v)
      fun e m => M (glue (.inl (.inl (.inr ⟨y', e⟩)))) m)
    (h₅ : ∀ z', IsLevelledPair (MC z z') (MR x y z' v)
      fun e m => M (glue (.inl (.inr ⟨z', e⟩))) m)
    (h₆ : ∀ v', IsLevelledPair (MR x y z v') (MV v' v) fun e m => M (glue (.inr ⟨v', e⟩)) m)
    (hsum : ∀ k, M k n → (∃ t, glue t = k) → Finite {t // glue t = k} →
      ∑ᶠ t : {t // glue t = k}, configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v t.1 = 0)
    (Λ : K → L) (l₁ : ∀ x y p, T₁ x y p → L) (l₂ : ∀ p z v, T₂ p z v → L)
    (l₃ : ∀ y z q, T₃ y z q → L) (l₄ : ∀ x q v, T₄ x q v → L) (lR : ∀ x y z v, Rc x y z v → L)
    (hl₁ : ∀ t, Λ (glue (.inl (.inl (.inl (.inl (.inl t)))))) =
      l₁ x y t.1 t.2.1 + l₂ t.1 z v t.2.2)
    (hl₂ : ∀ t, Λ (glue (.inl (.inl (.inl (.inl (.inr t)))))) =
      l₃ y z t.1 t.2.1 + l₄ x t.1 v t.2.2)
    (hl₃ : ∀ t, Λ (glue (.inl (.inl (.inl (.inr t))))) = lR t.1 y z v t.2.2)
    (hl₄ : ∀ t, Λ (glue (.inl (.inl (.inr t)))) = lR x t.1 z v t.2.2)
    (hl₅ : ∀ t, Λ (glue (.inl (.inr t))) = lR x y t.1 v t.2.2)
    (hl₆ : ∀ t, Λ (glue (.inr t)) = lR x y z t.1 t.2.1)
    (fA : ∀ x' k, Finite {t // MA x x' t k}) (fB : ∀ y' k, Finite {t // MB y y' t k})
    (fC : ∀ z' k, Finite {t // MC z z' t k}) (fV : ∀ v' k, Finite {t // MV v' v t k})
    (za : ∀ x' k, levelCount (a x x') (MA x x') k = 0)
    (zb : ∀ y' k, levelCount (b y y') (MB y y') k = 0)
    (zc : ∀ z' k, levelCount (c z z') (MC z z') k = 0)
    (zd : ∀ v' k, levelCount (d v' v) (MV v' v) k = 0) :
    convolve (fun (_ : Unit) p k =>
          levelCount (fun t => AddMonoidAlgebra.single (l₁ x y p t) (s₁ x y p t)) (M₁ x y p) k)
        (fun p (w : V) k =>
          levelCount (fun t => AddMonoidAlgebra.single (l₂ p z w t) (s₂ p z w t)) (M₂ p z w) k)
        () v n +
      AddMonoidAlgebra.single 0 (μ x) * convolve (fun (_ : Unit) q k =>
          levelCount (fun t => AddMonoidAlgebra.single (l₃ y z q t) (s₃ y z q t)) (M₃ y z q) k)
        (fun q (w : V) k =>
          levelCount (fun t => AddMonoidAlgebra.single (l₄ x q w t) (s₄ x q w t)) (M₄ x q w) k)
        () v n = 0 := by
  have key := levelEntries_of_configurations (R := AddMonoidAlgebra R L) (glue := glue) (M := M)
    (fun p q t => AddMonoidAlgebra.single 0 (a p q t))
    (fun p q t => AddMonoidAlgebra.single 0 (b p q t))
    (fun p q t => AddMonoidAlgebra.single 0 (c p q t))
    (fun p q t => AddMonoidAlgebra.single 0 (d p q t))
    (fun p q w t => AddMonoidAlgebra.single (l₁ p q w t) (s₁ p q w t))
    (fun p q w t => AddMonoidAlgebra.single (l₂ p q w t) (s₂ p q w t))
    (fun p q w t => AddMonoidAlgebra.single (l₃ p q w t) (s₃ p q w t))
    (fun p q w t => AddMonoidAlgebra.single (l₄ p q w t) (s₄ p q w t))
    (fun p q o w t => AddMonoidAlgebra.single (lR p q o w t) (r p q o w t))
    (fun p => AddMonoidAlgebra.single 0 (κ p)) (fun p q => AddMonoidAlgebra.single 0 (κ' p q))
    (fun p => AddMonoidAlgebra.single 0 (μ p)) n h₁ h₂ h₃ h₄ h₅ h₆ fun k hk hex hfin =>
      finsum_fibre_weighted_eq_zero (W := fun k => AddMonoidAlgebra.single (Λ k) (1 : R))
        (σ := fun t => AddMonoidAlgebra.single 0
          (configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v t))
        (fun t => by
          rcases t with ((((t | t) | t) | t) | t) | t <;>
            simp [configurationSign, AddMonoidAlgebra.single_mul_single, hl₁, hl₂, hl₃, hl₄,
              hl₅, hl₆]) k (finsum_single_fibre_eq_zero k (hsum k hk hex hfin))
  simp only [convolve, levelCount_single_zero, za, zb, zc, zd, AddMonoidAlgebra.single_zero,
    zero_mul, mul_zero, Finset.sum_const_zero, finsum_zero, add_zero] at key
  exact key

end Assoc

section Comm

variable {A B C K : Type*} [Finite A] [Finite B] [Finite C] {DA : A → A → Type*}
  {DB : B → B → Type*} {DC : C → C → Type*} {N : A → B → C → Type*}
  {MA : ∀ x x', DA x x' → ℤ → Prop} {MB : ∀ y y', DB y y' → ℤ → Prop}
  {MC : ∀ v v', DC v v' → ℤ → Prop} {MN : ∀ x y v, N x y v → ℤ → Prop}
  {σA : ∀ x x', DA x x' → R} {σB : ∀ y y', DB y y' → R} {σC : ∀ v v', DC v v' → R}
  {σN : ∀ x y v, N x y v → R} {κ : A → R} {x : A} {y : B} {v : C}
  {glue : ((Σ x', DA x x' × N x' y v) ⊕ (Σ y', DB y y' × N x y' v)) ⊕
    (Σ v', N x y v' × DC v' v) → K} {MK : K → ℤ → Prop}

/-- **The loops pass through the maps of each label**, where the discs at the three vertices have
label zero and their counts vanish. -/
theorem labelled_comm_of_configurations (n : ℤ)
    (h₁ : ∀ x', IsLevelledPair (MA x x') (MN x' y v)
      fun e m => MK (glue (.inl (.inl ⟨x', e⟩))) m)
    (h₂ : ∀ y', IsLevelledPair (MB y y') (MN x y' v)
      fun e m => MK (glue (.inl (.inr ⟨y', e⟩))) m)
    (h₃ : ∀ v', IsLevelledPair (MN x y v') (MC v' v) fun e m => MK (glue (.inr ⟨v', e⟩)) m)
    (hsum : ∀ k, MK k n → Finite {t // glue t = k} →
      ∑ᶠ t : {t // glue t = k}, FarFloer.Signs.configurationSign σA σB σC σN κ x y v t.1 = 0)
    (Λ : K → L) (lN : ∀ x y v, N x y v → L)
    (hl₁ : ∀ t, Λ (glue (.inl (.inl t))) = lN t.1 y v t.2.2)
    (hl₂ : ∀ t, Λ (glue (.inl (.inr t))) = lN x t.1 v t.2.2)
    (hl₃ : ∀ t, Λ (glue (.inr t)) = lN x y t.1 t.2.1)
    (W : K → R) (a : ∀ x x', DA x x' → R) (b : ∀ y y', DB y y' → R) (c : ∀ v v', DC v v' → R)
    (e : ∀ x y v, N x y v → R)
    (hA : ∀ t, W (glue (.inl (.inl t))) = a x t.1 t.2.1 + e t.1 y v t.2.2)
    (hB : ∀ t, W (glue (.inl (.inr t))) = b y t.1 t.2.1 + e x t.1 v t.2.2)
    (hC : ∀ t, W (glue (.inr t)) = e x y t.1 t.2.1 + c t.1 v t.2.2)
    (fA : ∀ x' k, Finite {t // MA x x' t k}) (fB : ∀ y' k, Finite {t // MB y y' t k})
    (fC : ∀ v' k, Finite {t // MC v' v t k})
    (zA : ∀ x' k, levelCount (σA x x') (MA x x') k = 0)
    (zB : ∀ y' k, levelCount (σB y y') (MB y y') k = 0)
    (zC : ∀ v' k, levelCount (σC v' v) (MC v' v) k = 0) (l : L) :
    convolve (fun p q => levelCount (fun t => a p q t * σA p q t) (MA p q))
        (fun p q k => (levelCount (fun t => AddMonoidAlgebra.single (lN p y q t) (σN p y q t))
          (MN p y q) k).coeff l) x v n +
      κ x * convolve (fun p q => levelCount (fun t => b p q t * σB p q t) (MB p q))
        (fun p q k => (levelCount (fun t => AddMonoidAlgebra.single (lN x p q t) (σN x p q t))
          (MN x p q) k).coeff l) y v n =
      convolve (fun p q k => (levelCount (fun t => AddMonoidAlgebra.single (lN p y q t)
          (σN p y q t)) (MN p y q) k).coeff l)
        (fun p q => levelCount (fun t => c p q t * σC p q t) (MC p q)) x v n := by
  have key := convolve_derived_leibniz (R := AddMonoidAlgebra R L) (glue := glue) (MK := MK)
    (MA := MA) (MB := MB) (MC := MC) (MN := MN)
    (σA := fun p q t => AddMonoidAlgebra.single 0 (σA p q t))
    (σB := fun p q t => AddMonoidAlgebra.single 0 (σB p q t))
    (σC := fun p q t => AddMonoidAlgebra.single 0 (σC p q t))
    (σN := fun p q w t => AddMonoidAlgebra.single (lN p q w t) (σN p q w t))
    (κ := fun p => AddMonoidAlgebra.single 0 (κ p)) n h₁ h₂ h₃
    (fun k hk hfin =>
      finsum_fibre_weighted_eq_zero (W := fun k => AddMonoidAlgebra.single (Λ k) (1 : R))
        (σ := fun t => AddMonoidAlgebra.single 0
          (FarFloer.Signs.configurationSign σA σB σC σN κ x y v t))
        (fun t => by
          rcases t with (t | t) | t <;>
            simp [FarFloer.Signs.configurationSign, AddMonoidAlgebra.single_mul_single,
              AddMonoidAlgebra.single_neg, hl₁, hl₂, hl₃]) k
        (finsum_single_fibre_eq_zero k (hsum k hk hfin)))
    (fun k => AddMonoidAlgebra.single 0 (W k)) (fun p q t => AddMonoidAlgebra.single 0 (a p q t))
    (fun p q t => AddMonoidAlgebra.single 0 (b p q t))
    (fun p q t => AddMonoidAlgebra.single 0 (c p q t))
    (fun p q w t => AddMonoidAlgebra.single 0 (e p q w t))
    (fun t => by rw [hA, AddMonoidAlgebra.single_add])
    (fun t => by rw [hB, AddMonoidAlgebra.single_add])
    fun t => by rw [hC, AddMonoidAlgebra.single_add]
  simp only [convolve, levelCount_single_zero, zA, zB, zC, AddMonoidAlgebra.single_zero,
    AddMonoidAlgebra.single_mul_single, add_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, finsum_zero, zero_add] at key
  have hcoeff : ∀ r (u : AddMonoidAlgebra R L),
      (AddMonoidAlgebra.single 0 r * u).coeff l = r * u.coeff l := fun r u => by
    rw [mul_comm, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul l fun _ _ => by simp, mul_comm]
  rw [← coeff_convolve_single_left, ← coeff_convolve_single_left, ← coeff_convolve_single_right,
    ← hcoeff, ← Finsupp.add_apply, ← AddMonoidAlgebra.coeff_add]
  exact congrArg (fun u => AddMonoidAlgebra.coeff u l) key

end Comm

end FloerTheory.SignedRectangles
