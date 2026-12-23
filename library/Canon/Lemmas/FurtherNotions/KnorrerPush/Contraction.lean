import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationKoszul
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CoordinateExtension

/-!
# The contraction of a Koszul complex

The Koszul complex of coordinates on a space contracts to the zeros of the coordinates: a cochain
minus its value at the point where a coordinate is put to zero is divisible by this coordinate, and
the quotient is multiplied by the generator.  The contraction commutes with `G × T^ℓ × T_sc`, but it
is not linear over the functions.

## Main definitions

* `FurtherNotions.KnorrerPush.divC`: the division by a coordinate.
* `FurtherNotions.KnorrerPush.koszulC`: the Koszul differential of a list of coordinates.
* `FurtherNotions.KnorrerPush.contractC`: its contraction.

## Main results

* `FurtherNotions.KnorrerPush.koszulC_contractC`: the contraction, up to the projection to the zeros.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory FurtherNotions.OblomkovRozansky
open FurtherTheory.EquivariantSplitting hiding valueC
open FurtherTheory.Equation (mulC_signC)

namespace FurtherNotions.KnorrerPush

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-! ### Division by a coordinate -/

section Division

variable {c : S.Point → ℂ} {k : S.Point → ℂ → S.Point} {χ : StrongGroup G n ℓ → ℂˣ}
  (h : IsWeightedTranslation S c k χ)

/-- A coordinate, as a regular function. -/
def coord : S.ring :=
  ⟨c, h.isTranslation.mem⟩

/-- The values of cochains at the points where a coordinate is put to zero. -/
def dropC : Module.End ℂ (S.cochains W) where
  toFun m := ⟨fun T z => m.1 T (k z (-c z)), fun T => comp_mem_regularMaps (fun z => k z (-c z))
    (fun _ => IsTranslation.comp_mem h.isTranslation (fun _ ha => ha)
      (neg_mem h.isTranslation.mem)) (m.2 T)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_dropC (m : S.cochains W) (T : Finset (Root n ℓ)) (z : S.Point) :
    (dropC h m).1 T z = m.1 T (k z (-c z)) :=
  rfl

theorem mulC_coord_injective :
    Function.Injective (mulC (coord h) : Module.End ℂ (S.cochains W)) :=
  (injective_iff_map_eq_zero _).2 fun m hm => Subtype.ext (funext fun T =>
    h.isTranslation.eq_zero_of_smul_eq_zero (m.2 T) fun z =>
      congrFun (congrFun (congrArg Subtype.val hm) T) z)

theorem exists_divC : ∃ D : Module.End ℂ (S.cochains W), ∀ m,
    mulC (coord h) (D m) = m - dropC h m := by
  have h₁ (m : S.cochains W) : ∃ m', mulC (coord h) m' = m - dropC h m := by
    choose g hg e using fun T => h.isTranslation.exists_eq_smul ((m - dropC h m).2 T) fun z hz => by
      show m.1 T z - m.1 T (k z (-c z)) = 0
      rw [hz, neg_zero, h.isTranslation.zero, sub_self]
    exact ⟨⟨g, hg⟩, Subtype.ext (funext fun T => funext fun z => (e T z).symm)⟩
  choose d hd using h₁
  refine ⟨{ toFun := d, map_add' := fun m m' => mulC_coord_injective h ?_,
            map_smul' := fun r m => mulC_coord_injective h ?_ }, hd⟩
  · rw [map_add, hd, hd, hd, map_add]
    abel
  · rw [RingHom.id_apply, map_smul, hd, hd, map_smul, smul_sub]

/-- A cochain minus its values where a coordinate is put to zero, divided by the coordinate. -/
def divC : Module.End ℂ (S.cochains W) :=
  (exists_divC h).choose

theorem mulC_divC (m : S.cochains W) : mulC (coord h) (divC h m) = m - dropC h m :=
  (exists_divC h).choose_spec m

/-- An operator that commutes with the coordinate up to a factor commutes with the division up to
this factor. -/
theorem smul_divC {A : S.cochains W →ₗ[ℂ] S.cochains W'} {r : ℂ}
    (hm : ∀ m, A (mulC (coord h) m) = r • mulC (coord h) (A m))
    (hd : ∀ m, A (dropC h m) = dropC h (A m)) (m : S.cochains W) :
    r • A (divC h m) = divC h (A m) :=
  mulC_coord_injective h (by rw [map_smul, ← hm, mulC_divC, mulC_divC, map_sub, hd])

theorem divC_comm {A : S.cochains W →ₗ[ℂ] S.cochains W'}
    (hm : ∀ m, A (mulC (coord h) m) = mulC (coord h) (A m))
    (hd : ∀ m, A (dropC h m) = dropC h (A m)) (m : S.cochains W) :
    divC h (A m) = A (divC h m) := by
  rw [← smul_divC h (r := 1) (fun m => (hm m).trans (one_smul ℂ _).symm) hd, one_smul]

theorem dropC_mulC_coord (m : S.cochains W) : dropC h (mulC (coord h) m) = 0 :=
  Subtype.ext (funext fun T => funext fun z => by
    rw [coe_dropC, coe_mulC]
    exact (congrArg (· • _) ((h.isTranslation.add _ _).trans (add_neg_cancel _))).trans
      (zero_smul ℂ _))

theorem divC_mulC_coord (m : S.cochains W) : divC h (mulC (coord h) m) = m :=
  mulC_coord_injective h (by rw [mulC_divC, dropC_mulC_coord, sub_zero])

theorem mulC_mulC (f g : S.ring) (m : S.cochains W) : mulC f (mulC g m) = mulC g (mulC f m) :=
  Subtype.ext (funext fun _ => funext fun _ => smul_comm _ _ _)

theorem dropC_mulC {f : S.ring} (hf : ∀ z, f.1 (k z (-c z)) = f.1 z) (m : S.cochains W) :
    dropC h (mulC f m) = mulC f (dropC h m) :=
  Subtype.ext (funext fun _ => funext fun z => congrArg (· • _) (hf z))

theorem divC_mulC {f : S.ring} (hf : ∀ z, f.1 (k z (-c z)) = f.1 z) (m : S.cochains W) :
    divC h (mulC f m) = mulC f (divC h m) :=
  divC_comm h (fun m => mulC_mulC f _ m) (fun m => (dropC_mulC h hf m).symm) m

theorem divC_signC (L : Module.End ℂ W) (m : S.cochains W) :
    divC h (signC L m) = signC L (divC h m) :=
  divC_comm h (fun m => (mulC_signC _ m).symm) (fun _ => rfl) m

variable (ρ : Representation ℂ (EquivGroup G n ℓ) W) (s : StrongGroup G n ℓ)

theorem dropC_weightC (m : S.cochains W) : dropC h (weightC ρ s m) = weightC ρ s (dropC h m) :=
  Subtype.ext (funext fun T => funext fun z => by
    have e : (strongIncl G n ℓ s)⁻¹ • k z (-c z) =
        k ((strongIncl G n ℓ s)⁻¹ • z) (-c ((strongIncl G n ℓ s)⁻¹ • z)) := by
      rw [inv_smul_eq_iff, ← h.translate_smul, mul_neg, ← h.coordinate_smul, smul_inv_smul]
    rw [coe_dropC, coe_weightC, coe_weightC, e]
    rfl)

theorem divC_weightC (m : S.cochains W) :
    divC h (weightC ρ s m) = ((χ s)⁻¹ : ℂ) • weightC ρ s (divC h m) :=
  (smul_divC h (fun m => Subtype.ext (funext fun T => funext fun z => by
    have e : c z = χ s * c ((strongIncl G n ℓ s)⁻¹ • z) := by
      rw [← h.coordinate_smul, smul_inv_smul]
    rw [coe_weightC, coe_mulC, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, coe_mulC,
      coe_weightC, map_smul]
    show _ • c _ • _ = _ • c z • _
    rw [e, smul_smul ((χ s : ℂ)⁻¹), inv_mul_cancel_left₀ (Units.ne_zero _), smul_comm]))
    (fun m => (dropC_weightC h ρ s m).symm) m).symm

/-- The division keeps the values in a subspace. -/
theorem divC_mem {V : Submodule ℂ W} {m : S.cochains W} {T : Finset (Root n ℓ)}
    (hm : ∀ z, m.1 T z ∈ V) (z : S.Point) : (divC h m).1 T z ∈ V := by
  refine (Submodule.Quotient.mk_eq_zero V).1 (congrFun (h.isTranslation.eq_zero_of_smul_eq_zero
    (linearMap_comp_mem_regularMaps V.mkQ ((divC h m).2 T)) fun z => ?_) z)
  rw [← map_smul]
  refine (congrArg V.mkQ (congrFun (congrFun (congrArg Subtype.val (mulC_divC h m)) T) z)).trans ?_
  exact (Submodule.Quotient.mk_eq_zero V).2 (sub_mem (hm z) (hm _))

end Division

/-! ### Operators on the values -/

theorem signC_signC (L L' : Module.End ℂ W) (m : S.cochains W) :
    signC L (signC L' m) = valueC (L * L') m :=
  Subtype.ext (funext fun T => funext fun z => by
    simp only [coe_signC, Forms.totalSign, map_smul, smul_smul, ← mul_pow, coe_valueC]
    simp)

theorem signC_valueC (L L' : Module.End ℂ W) (m : S.cochains W) :
    signC L (valueC L' m) = signC (L * L') m :=
  rfl

theorem valueC_signC (L L' : Module.End ℂ W) (m : S.cochains W) :
    valueC L (signC L' m) = signC (L * L') m :=
  Subtype.ext (funext fun _ => funext fun _ => map_smul L _ _)

/-- Operators `e a` and `i a` that act as the generators of an exterior algebra and as the
contractions with the dual generators. -/
structure IsKoszulAction {ι : Type*} (e i : ι → Module.End ℂ W) : Prop where
  ext_ext : ∀ a b, e a * e b = -(e b * e a)
  int_int : ∀ a b, i a * i b = -(i b * i a)
  int_ext_self : ∀ a, i a * e a + e a * i a = 1
  int_ext : ∀ a b, a ≠ b → i a * e b = -(e b * i a)

theorem mul_self_eq_zero_of_eq_neg {L : Module.End ℂ W} (h : L * L = -(L * L)) : L * L = 0 :=
  (smul_eq_zero.1 ((two_smul ℂ _).trans (eq_neg_iff_add_eq_zero.1 h))).resolve_left two_ne_zero

theorem IsKoszulAction.ext_ext_self {ι : Type*} {e i : ι → Module.End ℂ W}
    (he : IsKoszulAction e i) (a : ι) : e a * e a = 0 :=
  mul_self_eq_zero_of_eq_neg (he.ext_ext a a)

theorem IsKoszulAction.int_int_self {ι : Type*} {e i : ι → Module.End ℂ W}
    (he : IsKoszulAction e i) (a : ι) : i a * i a = 0 :=
  mul_self_eq_zero_of_eq_neg (he.int_int a a)

/-! ### The contraction -/

section Contraction

variable {ι : Type*} {c : ι → S.Point → ℂ} {k : ι → S.Point → ℂ → S.Point}
  {χ : ι → StrongGroup G n ℓ → ℂˣ} (h : ∀ a, IsWeightedTranslation S (c a) (k a) (χ a))
  (e i : ι → Module.End ℂ W)

/-- The Koszul differential of one coordinate. -/
def rowC (a : ι) : Module.End ℂ (S.cochains W) :=
  mulC (coord (h a)) ∘ₗ signC (i a)

/-- The Koszul differential of a list of coordinates. -/
def koszulC : List ι → Module.End ℂ (S.cochains W)
  | [] => 0
  | a :: l => rowC h i a + koszulC l

/-- The projection to the part without the generator of a coordinate, at the points where the
coordinate is put to zero. -/
def clearRowC (a : ι) : Module.End ℂ (S.cochains W) :=
  valueC (i a * e a) ∘ₗ dropC (h a)

/-- The contraction of one coordinate. -/
def contractRowC (a : ι) : Module.End ℂ (S.cochains W) :=
  signC (e a) ∘ₗ divC (h a)

/-- The projection to the part without generators, at the points where the coordinates are put to
zero. -/
def clearC : List ι → Module.End ℂ (S.cochains W)
  | [] => LinearMap.id
  | a :: l => clearRowC h e i a ∘ₗ clearC l

/-- The contraction of a list of coordinates. -/
def contractC : List ι → Module.End ℂ (S.cochains W)
  | [] => 0
  | a :: l => contractRowC h e a + clearRowC h e i a ∘ₗ contractC l

variable {e i} (he : IsKoszulAction e i) (m : S.cochains W)

theorem koszulC_cons (a : ι) (l : List ι) :
    koszulC h i (a :: l) m = rowC h i a m + koszulC h i l m :=
  rfl

theorem contractC_cons (a : ι) (l : List ι) : contractC h e i (a :: l) m =
    contractRowC h e a m + clearRowC h e i a (contractC h e i l m) :=
  rfl

theorem clearC_cons (a : ι) (l : List ι) :
    clearC h e i (a :: l) m = clearRowC h e i a (clearC h e i l m) :=
  rfl

theorem clearRowC_rowC_self (a : ι) : clearRowC h e i a (rowC h i a m) = 0 := by
  show valueC (i a * e a) (dropC (h a) (mulC _ (signC (i a) m))) = 0
  rw [dropC_mulC_coord, map_zero]

include he

theorem rowC_contractRowC_self (a : ι) : rowC h i a (contractRowC h e a m) +
    contractRowC h e a (rowC h i a m) = m - clearRowC h e i a m := by
  have h₁ : rowC h i a (contractRowC h e a m) = valueC (i a * e a) (m - dropC (h a) m) := by
    show mulC _ (signC (i a) (signC (e a) _)) = _
    rw [signC_signC, ← valueC_mulC, mulC_divC]
  have h₂ : contractRowC h e a (rowC h i a m) = valueC (e a * i a) m := by
    show signC (e a) (divC (h a) (mulC _ (signC (i a) m))) = _
    rw [divC_mulC_coord, signC_signC]
  have h₃ : valueC (i a * e a) m + valueC (e a * i a) m = m :=
    Subtype.ext (funext fun T => funext fun z => LinearMap.congr_fun (he.int_ext_self a) (m.1 T z))
  rw [h₁, h₂, map_sub, sub_add_eq_add_sub, h₃]
  rfl

theorem rowC_clearRowC_self (a : ι) : rowC h i a (clearRowC h e i a m) = 0 := by
  show mulC _ (signC (i a) (valueC (i a * e a) (dropC (h a) m))) = 0
  rw [signC_valueC, ← mul_assoc, he.int_int_self, zero_mul]
  exact Subtype.ext (funext fun _ => funext fun _ => by simp [Forms.totalSign])

variable (hc : ∀ a b, a ≠ b → ∀ z t, c a (k b z t) = c a z) {a b : ι} {l : List ι}
include hc

theorem rowC_contractRowC (hab : a ≠ b) :
    rowC h i b (contractRowC h e a m) = -contractRowC h e a (rowC h i b m) := by
  show mulC _ (signC (i b) (signC (e a) (divC (h a) m))) =
    -signC (e a) (divC (h a) (mulC _ (signC (i b) m)))
  rw [divC_mulC (h a) fun z => hc b a hab.symm z _, divC_signC, ← mulC_signC, signC_signC,
    signC_signC, he.int_ext b a hab.symm, ← map_neg]
  exact congrArg _ (Subtype.ext (funext fun _ => funext fun _ => rfl))

theorem rowC_clearRowC (hab : a ≠ b) :
    rowC h i b (clearRowC h e i a m) = clearRowC h e i a (rowC h i b m) := by
  have h₁ : i b * (i a * e a) = i a * e a * i b := by
    rw [← mul_assoc, he.int_int, neg_mul, mul_assoc, he.int_ext b a hab.symm, mul_neg, neg_neg,
      mul_assoc]
  show mulC _ (signC (i b) (valueC (i a * e a) (dropC (h a) m))) =
    valueC (i a * e a) (dropC (h a) (mulC _ (signC (i b) m)))
  rw [dropC_mulC (h a) fun z => hc b a hab.symm z _, valueC_mulC, signC_valueC, h₁, ← valueC_signC]
  rfl

theorem rowC_contractC (hb : b ∉ l) :
    rowC h i b (contractC h e i l m) = -contractC h e i l (rowC h i b m) := by
  induction l with
  | nil => exact (map_zero _).trans neg_zero.symm
  | cons a l ih =>
    have hab := (List.ne_of_not_mem_cons hb).symm
    rw [contractC_cons, map_add, rowC_contractRowC h he m hc hab, rowC_clearRowC h he _ hc hab,
      ih (List.not_mem_of_not_mem_cons hb), map_neg, ← neg_add]
    rfl

theorem koszulC_contractRowC (ha : a ∉ l) :
    koszulC h i l (contractRowC h e a m) = -contractRowC h e a (koszulC h i l m) := by
  induction l with
  | nil => exact ((congrArg Neg.neg (map_zero _)).trans neg_zero).symm
  | cons b l ih =>
    rw [koszulC_cons, rowC_contractRowC h he m hc (List.ne_of_not_mem_cons ha),
      ih (List.not_mem_of_not_mem_cons ha), ← neg_add, ← map_add]
    rfl

theorem koszulC_clearRowC (ha : a ∉ l) :
    koszulC h i l (clearRowC h e i a m) = clearRowC h e i a (koszulC h i l m) := by
  induction l with
  | nil => exact (map_zero _).symm
  | cons b l ih =>
    rw [koszulC_cons, rowC_clearRowC h he m hc (List.ne_of_not_mem_cons ha),
      ih (List.not_mem_of_not_mem_cons ha), ← map_add]
    rfl

/-- The Koszul complex contracts to the zeros of the coordinates. -/
theorem koszulC_contractC (hl : l.Nodup) : koszulC h i l (contractC h e i l m) +
    contractC h e i l (koszulC h i l m) = m - clearC h e i l m := by
  induction l generalizing m with
  | nil => exact (add_zero _).trans (sub_self m).symm
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have h₁ := rowC_contractRowC_self h he m a
    have h₂ := koszulC_contractRowC h he m hc ha
    have h₃ := congrArg (clearRowC h e i a) (ih m hl)
    have h₄ := congrArg (clearRowC h e i a) (rowC_contractC h he m hc ha)
    rw [clearRowC_rowC_self, map_neg, eq_comm, neg_eq_zero] at h₄
    rw [map_add, map_sub, ← koszulC_clearRowC h he _ hc ha] at h₃
    rw [koszulC_cons, contractC_cons, map_add, map_add, rowC_clearRowC_self h he, add_zero, h₂,
      contractC_cons, koszulC_cons, map_add, map_add, map_add, h₄, zero_add, clearC_cons]
    linear_combination (norm := abel) h₁ + h₃

omit he hc in
theorem contractC_signC {σ : Module.End ℂ W} (he' : ∀ a v, σ (e a v) = -e a (σ v))
    (hi' : ∀ a v, σ (i a v) = -i a (σ v)) :
    contractC h e i l (signC σ m) = -signC σ (contractC h e i l m) := by
  induction l with
  | nil => exact ((congrArg Neg.neg (map_zero _)).trans neg_zero).symm
  | cons a l ih =>
    have h₁ : contractRowC h e a (signC σ m) = -signC σ (contractRowC h e a m) := by
      show signC (e a) (divC (h a) _) = -signC σ (signC (e a) _)
      rw [divC_signC, signC_signC, signC_signC, ← map_neg]
      exact Subtype.ext (funext fun T => funext fun z => by simp [he'])
    have h₂ (m : S.cochains W) : clearRowC h e i a (signC σ m) = signC σ (clearRowC h e i a m) := by
      show valueC _ (signC σ (dropC (h a) m)) = signC σ (valueC _ (dropC (h a) m))
      rw [signC_valueC, valueC_signC]
      exact congrArg (signC · _) (LinearMap.ext fun v => by simp [he', hi'])
    rw [contractC_cons, contractC_cons, ih, map_neg, h₁, h₂, map_add, neg_add]

omit he hc in
theorem contractC_weightC {ρ : Representation ℂ (EquivGroup G n ℓ) W} {s : StrongGroup G n ℓ}
    (he' : ∀ a v, (s.2.2.2 : ℂ) • e a (ρ (strongIncl G n ℓ s) v) =
      (χ a s : ℂ) • ρ (strongIncl G n ℓ s) (e a v))
    (hi' : ∀ a v, i a (e a (ρ (strongIncl G n ℓ s) v)) = ρ (strongIncl G n ℓ s) (i a (e a v))) :
    contractC h e i l (weightC ρ s m) = (s.2.2.2 : ℂ)⁻¹ • weightC ρ s (contractC h e i l m) := by
  induction l with
  | nil => exact ((congrArg _ (map_zero _)).trans (smul_zero _)).symm
  | cons a l ih =>
    have h₁ : contractRowC h e a (weightC ρ s m) =
        (s.2.2.2 : ℂ)⁻¹ • weightC ρ s (contractRowC h e a m) := by
      show signC (e a) (divC (h a) _) = _ • weightC ρ s (signC (e a) _)
      rw [divC_weightC, map_smul, inv_smul_eq_iff₀ (Units.ne_zero _), smul_comm,
        eq_inv_smul_iff₀ (Units.ne_zero _)]
      refine Subtype.ext (funext fun T => funext fun z => ?_)
      simp only [Submodule.coe_smul, Pi.smul_apply, coe_signC, Forms.totalSign, coe_weightC,
        map_smul]
      rw [smul_comm (s.2.2.2 : ℂ), smul_comm (s.2.2.2 : ℂ), he', smul_comm (χ a s : ℂ),
        smul_comm (χ a s : ℂ)]
      exact smul_comm _ _ _
    have h₂ (m : S.cochains W) :
        clearRowC h e i a (weightC ρ s m) = weightC ρ s (clearRowC h e i a m) := by
      show valueC _ (dropC (h a) _) = weightC ρ s (valueC _ (dropC (h a) m))
      rw [dropC_weightC]
      exact Subtype.ext (funext fun T => funext fun z => by simp [hi'])
    rw [contractC_cons, contractC_cons, ih, map_smul, h₁, h₂, map_add, smul_add]

omit he hc in
/-- The contraction maps the values from one subspace to another if the products with generators
do. -/
theorem contractC_mem {V V' : Submodule ℂ W} (hV : ∀ a, ∀ v ∈ V, e a v ∈ V')
    (hV' : ∀ a, ∀ v ∈ V', i a (e a v) ∈ V') {T : Finset (Root n ℓ)} (hm : ∀ z, m.1 T z ∈ V)
    (z : S.Point) : (contractC h e i l m).1 T z ∈ V' := by
  induction l generalizing z with
  | nil => exact V'.zero_mem
  | cons a l ih =>
    exact add_mem (V'.smul_mem _ (hV a _ (divC_mem (h a) hm z))) (hV' a _ (ih _))

/-- The projection to the zeros of the coordinates kills the cochains whose part without generators
vanishes there. -/
theorem clearC_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {q : W →ₗ[ℂ] V}
    (hq : ∀ a v, q (e a v) = 0) (hq' : ∀ v, (∀ a ∈ l, i a v = 0) → q v = 0 → v = 0)
    (hm : ∀ T z, (∀ a ∈ l, c a z = 0) → q (m.1 T z) = 0) : clearC h e i l m = 0 := by
  have h₁ (b) (hb : b ∈ l) (T z) : i b ((clearC h e i l m).1 T z) = 0 := by
    clear hq' hm
    induction l generalizing z with
    | nil => exact absurd hb List.not_mem_nil
    | cons a l ih =>
      have ih := fun hb => ih hb (k a z (-c a z))
      show i b (i a (e a ((clearC h e i l m).1 T (k a z (-c a z))))) = 0
      generalize (clearC h e i l m).1 T (k a z (-c a z)) = v at ih ⊢
      by_cases hab : b = a
      · subst hab
        exact LinearMap.congr_fun (he.int_int_self b) _
      · have e₁ : i b (i a (e a v)) = -i a (i b (e a v)) := LinearMap.congr_fun (he.int_int b a) _
        have e₂ : i b (e a v) = -e a (i b v) := LinearMap.congr_fun (he.int_ext b a hab) v
        rw [e₁, e₂, ih ((List.mem_cons.1 hb).resolve_left hab), map_zero, neg_zero, map_zero,
          neg_zero]
  have h₂ (T z) : ∃ z', (∀ b, c b z' = 0 ∨ b ∉ l ∧ c b z' = c b z) ∧
      q ((clearC h e i l m).1 T z) = q (m.1 T z') := by
    clear hq' hm h₁
    induction l generalizing z with
    | nil => exact ⟨z, fun b => Or.inr ⟨List.not_mem_nil, rfl⟩, rfl⟩
    | cons a l ih =>
      obtain ⟨z', h', e'⟩ := ih (k a z (-c a z))
      have h₀ : c a (k a z (-c a z)) = 0 := ((h a).isTranslation.add _ _).trans (add_neg_cancel _)
      refine ⟨z', fun b => ?_, Eq.trans ?_ e'⟩
      · rcases h' b with h' | ⟨hb, h'⟩
        · exact Or.inl h'
        · by_cases hab : b = a
          · subst hab
            exact Or.inl (h'.trans h₀)
          · exact Or.inr ⟨fun h => hb ((List.mem_cons.1 h).resolve_left hab),
              h'.trans (hc b a hab _ _)⟩
      · show q (i a (e a ((clearC h e i l m).1 T (k a z (-c a z))))) = _
        generalize (clearC h e i l m).1 T (k a z (-c a z)) = v
        have e₁ : i a (e a v) + e a (i a v) = v := LinearMap.congr_fun (he.int_ext_self a) v
        rw [← add_zero (q (i a (e a v))), ← hq a (i a v), ← map_add, e₁]
  refine Subtype.ext (funext fun T => funext fun z => hq' _ (fun a ha => h₁ a ha T z) ?_)
  obtain ⟨z', h', e'⟩ := h₂ T z
  exact e'.trans (hm T z' fun a ha => (h' a).resolve_right fun h => h.1 ha)

end Contraction

end FurtherNotions.KnorrerPush

end
