/-
Transfer of structure maps by successive approximation.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EvalHom

/-!
# Transfer of structure maps by successive approximation

Let `K` and `K'` be structure maps on objects of two linear braided categories, the second one
`h`-adically complete.  Assume that modulo `h` every morphism between tensor powers is the value of
a term in `K`, and that a term whose value in `K` is divisible by a power of `h` has a value in `K'`
divisible by this power.  Then every morphism between tensor powers on the side of `K` has a
counterpart on the side of `K'`, the limit of values of terms.  In particular every further family
of structure maps on the side of `K` has a counterpart, which satisfies the same laws.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.HomComplete`: the morphisms of a category are `h`-adically
  complete.
* `FurtherTheorems.EtingofKazhdan.HopfMaps.IsDense`: modulo `h` every morphism between tensor powers is
  the value of a term.
* `FurtherTheorems.EtingofKazhdan.HopfMaps.Dominates`: divisibility by powers of `h` of the values of
  terms carries over.
* `FurtherTheorems.EtingofKazhdan.HopfMaps.transfer`: the counterpart of a family of structure maps.

## Main results

* `FurtherTheorems.EtingofKazhdan.HopfMaps.eval_transfer_eq`: the counterpart satisfies the same laws.
* `FurtherTheorems.EtingofKazhdan.HopfMaps.transfer_transfer`: transfer in the opposite direction is
  inverse to it.
* `FurtherTheorems.EtingofKazhdan.HopfMaps.IsHom.transfer`: transfer respects morphisms.
-/

noncomputable section

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.EtingofKazhdan

/-- The spaces of morphisms of a linear category are separated and complete for the powers of
`h`. -/
structure HomComplete {R : Type*} [CommRing R] (h : R) (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear R C] : Prop where
  eq_zero : ∀ {X Y : C} {f : X ⟶ Y}, (∀ n : ℕ, ∃ g : X ⟶ Y, f = h ^ n • g) → f = 0
  exists_sum : ∀ {X Y : C} (f : ℕ → (X ⟶ Y)), ∃ s : X ⟶ Y, ∀ n : ℕ, ∃ g : X ⟶ Y,
    s = ∑ i ∈ Finset.range n, h ^ i • f i + h ^ n • g

namespace HopfMaps

variable {R : Type} [CommRing R] (h : R)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear R C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear R D]
  [BraidedCategory D]
  {B : C} {B' B'' : D}

/-- Modulo `h` every morphism between tensor powers is the value of a term. -/
def IsDense (K : HopfMaps B) : Prop :=
  ∀ ⦃a b : Word⦄ (g : a.obj B ⟶ b.obj B), ∃ (t : HopfTerm.{w} R a b) (g' : a.obj B ⟶ b.obj B),
    g = K.eval (RingHom.id R) t + h • g'

/-- If the value of a term in `K` is divisible by a power of `h`, then so is its value in `K'`. -/
def Dominates (K : HopfMaps B) (K' : HopfMaps B') : Prop :=
  ∀ ⦃a b : Word⦄ (n : ℕ) (t : HopfTerm.{w} R a b), (∃ g, K.eval (RingHom.id R) t = h ^ n • g) →
    ∃ f, K'.eval (RingHom.id R) t = h ^ n • f

/-- The morphisms `g` and `f` between tensor powers are approximated by the values of the same term
up to multiples of `h ^ n`. -/
def Approx (K : HopfMaps B) (K' : HopfMaps B') (n : ℕ) {a b : Word} (g : a.obj B ⟶ b.obj B)
    (f : a.obj B' ⟶ b.obj B') : Prop :=
  ∃ t : HopfTerm.{w} R a b, (∃ g', g = K.eval (RingHom.id R) t + h ^ n • g') ∧
    ∃ f', f = K'.eval (RingHom.id R) t + h ^ n • f'

variable {h} {K : HopfMaps B} {K' : HopfMaps B'} {K'' : HopfMaps B''}

/-- Modulo each power of `h` every morphism between tensor powers is the value of a term. -/
theorem IsDense.exists_pow (hK : IsDense.{w} h K) (n : ℕ) {a b : Word} (g : a.obj B ⟶ b.obj B) :
    ∃ (t : HopfTerm.{w} R a b) (g' : a.obj B ⟶ b.obj B),
      g = K.eval (RingHom.id R) t + h ^ n • g' := by
  induction n with
  | zero => exact ⟨.zero a b, g, by simp [eval]⟩
  | succ n ih =>
    obtain ⟨t, g', hg⟩ := ih
    obtain ⟨t', g'', hg'⟩ := hK g'
    refine ⟨.add t (.smul (h ^ n) t'), g'', ?_⟩
    rw [hg, hg', smul_add, ← add_assoc, smul_smul, ← pow_succ]
    rfl

/-- Divisibility carries over to the difference of two values. -/
theorem Dominates.sub (hK : Dominates.{w} h K K') {n : ℕ} {a b : Word} {s t : HopfTerm.{w} R a b}
    {g : a.obj B ⟶ b.obj B}
    (hg : K.eval (RingHom.id R) s - K.eval (RingHom.id R) t = h ^ n • g) :
    ∃ f, K'.eval (RingHom.id R) s - K'.eval (RingHom.id R) t = h ^ n • f := by
  obtain ⟨f, hf⟩ := hK n (.add s (.smul (-1) t)) ⟨g, by simpa [eval, sub_eq_add_neg] using hg⟩
  exact ⟨f, by simpa [eval, sub_eq_add_neg] using hf⟩

/-- A term that approximates the first of two morphisms that approximate each other also
approximates the second. -/
theorem Approx.exists_eq (hK : Dominates.{w} h K K') {n : ℕ} {a b : Word}
    {g : a.obj B ⟶ b.obj B} {f : a.obj B' ⟶ b.obj B'} (H : Approx.{w} h K K' n g f)
    {t : HopfTerm.{w} R a b} {g' : a.obj B ⟶ b.obj B}
    (hg : g = K.eval (RingHom.id R) t + h ^ n • g') :
    ∃ f', f = K'.eval (RingHom.id R) t + h ^ n • f' := by
  obtain ⟨s, ⟨g₁, rfl⟩, f₁, rfl⟩ := H
  obtain ⟨f₂, hf₂⟩ := hK.sub (s := s) (t := t) (g := g' - g₁) <| by
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, hg, add_comm]
  exact ⟨f₂ + f₁, by rw [smul_add, ← hf₂]; abel⟩

/-- Approximation is compatible with composition. -/
theorem Approx.comp {n : ℕ} {a b c : Word} {g : a.obj B ⟶ b.obj B} {f : a.obj B' ⟶ b.obj B'}
    {g' : b.obj B ⟶ c.obj B} {f' : b.obj B' ⟶ c.obj B'} (H : Approx.{w} h K K' n g f)
    (H' : Approx.{w} h K K' n g' f') : Approx.{w} h K K' n (g ≫ g') (f ≫ f') := by
  obtain ⟨t, ⟨g₁, rfl⟩, f₁, rfl⟩ := H
  obtain ⟨t', ⟨g₂, rfl⟩, f₂, rfl⟩ := H'
  refine ⟨.comp t t', ⟨K.eval (RingHom.id R) t ≫ g₂ +
    g₁ ≫ (K.eval (RingHom.id R) t' + h ^ n • g₂), ?_⟩, K'.eval (RingHom.id R) t ≫ f₂ +
    f₁ ≫ (K'.eval (RingHom.id R) t' + h ^ n • f₂), ?_⟩ <;>
  · simp only [eval, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, smul_add]
    abel

/-- Approximation is compatible with sums. -/
theorem Approx.add {n : ℕ} {a b : Word} {g g' : a.obj B ⟶ b.obj B} {f f' : a.obj B' ⟶ b.obj B'}
    (H : Approx.{w} h K K' n g f) (H' : Approx.{w} h K K' n g' f') :
    Approx.{w} h K K' n (g + g') (f + f') := by
  obtain ⟨t, ⟨g₁, rfl⟩, f₁, rfl⟩ := H
  obtain ⟨t', ⟨g₂, rfl⟩, f₂, rfl⟩ := H'
  refine ⟨.add t t', ⟨g₁ + g₂, ?_⟩, f₁ + f₂, ?_⟩ <;> rw [eval, smul_add] <;> abel

/-- Approximation is compatible with scalars. -/
theorem Approx.smul {n : ℕ} {a b : Word} {g : a.obj B ⟶ b.obj B} {f : a.obj B' ⟶ b.obj B'} (r : R)
    (H : Approx.{w} h K K' n g f) : Approx.{w} h K K' n (r • g) (r • f) := by
  obtain ⟨t, ⟨g₁, rfl⟩, f₁, rfl⟩ := H
  refine ⟨.smul r t, ⟨r • g₁, ?_⟩, r • f₁, ?_⟩ <;>
  rw [eval, smul_add, smul_comm, RingHom.id_apply]

/-- The values of a term approximate each other. -/
theorem approx_eval (n : ℕ) {a b : Word} (t : HopfTerm.{w} R a b) :
    Approx.{w} h K K' n (K.eval (RingHom.id R) t) (K'.eval (RingHom.id R) t) :=
  ⟨t, ⟨0, by simp⟩, 0, by simp⟩

section Whisker

variable [MonoidalPreadditive C] [MonoidalLinear R C] [MonoidalPreadditive D] [MonoidalLinear R D]

/-- Approximation is compatible with the tensor product by an object on the left. -/
theorem Approx.whiskerLeft {n : ℕ} (a : Word) {b c : Word} {g : b.obj B ⟶ c.obj B}
    {f : b.obj B' ⟶ c.obj B'} (H : Approx.{w} h K K' n g f) :
    Approx.{w} h K K' (a := .tensor a b) (b := .tensor a c) n (a.obj B ◁ g) (a.obj B' ◁ f) := by
  obtain ⟨t, ⟨g₁, rfl⟩, f₁, rfl⟩ := H
  refine ⟨.whiskerLeft a t, ⟨a.obj B ◁ g₁, ?_⟩, a.obj B' ◁ f₁, ?_⟩ <;>
  · rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]
    rfl

/-- Approximation is compatible with the tensor product by an object on the right. -/
theorem Approx.whiskerRight {n : ℕ} {b c : Word} {g : b.obj B ⟶ c.obj B}
    {f : b.obj B' ⟶ c.obj B'} (H : Approx.{w} h K K' n g f) (a : Word) :
    Approx.{w} h K K' (a := .tensor b a) (b := .tensor c a) n (g ▷ a.obj B) (f ▷ a.obj B') := by
  obtain ⟨t, ⟨g₁, rfl⟩, f₁, rfl⟩ := H
  refine ⟨.whiskerRight t a, ⟨g₁ ▷ a.obj B, ?_⟩, f₁ ▷ a.obj B', ?_⟩ <;>
  · rw [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight]
    rfl

end Whisker

/-- Every morphism between tensor powers has a counterpart. -/
theorem exists_approx (hK : IsDense.{w} h K) (hD : HomComplete h D)
    {a b : Word} (g : a.obj B ⟶ b.obj B) :
    ∃ f : a.obj B' ⟶ b.obj B', ∀ n, Approx.{w} h K K' n g f := by
  choose t r hr using @hK a b
  let e : ℕ → (a.obj B ⟶ b.obj B) := fun n => r^[n] g
  obtain ⟨s, hs⟩ := hD.exists_sum fun i => K'.eval (RingHom.id R) (t (e i))
  have he : ∀ n, ∃ t' : HopfTerm.{w} R a b, g = K.eval (RingHom.id R) t' + h ^ n • e n ∧
      K'.eval (RingHom.id R) t' =
        ∑ i ∈ Finset.range n, h ^ i • K'.eval (RingHom.id R) (t (e i)) := by
    intro n
    induction n with
    | zero => exact ⟨.zero a b, by simp [eval, e], by simp [eval]⟩
    | succ n ih =>
      obtain ⟨t', h₁, h₂⟩ := ih
      have h₃ : e n = K.eval (RingHom.id R) (t (e n)) + h • e (n + 1) := by
        simp only [e, Function.iterate_succ_apply']
        exact hr _
      refine ⟨.add t' (.smul (h ^ n) (t (e n))), ?_, ?_⟩
      · rw [pow_succ, mul_smul]
        simp only [eval, RingHom.id_apply]
        rw [add_assoc, ← smul_add, ← h₃]
        exact h₁
      · simp only [eval, RingHom.id_apply, h₂, Finset.sum_range_succ]
  refine ⟨s, fun n => ?_⟩
  obtain ⟨t', h₁, h₂⟩ := he n
  obtain ⟨f, hf⟩ := hs n
  exact ⟨t', ⟨e n, h₁⟩, f, by rw [h₂, hf]⟩

/-- The counterpart is unique. -/
theorem eq_of_approx (hK : Dominates.{w} h K K') (hD : HomComplete h D) {a b : Word}
    {g : a.obj B ⟶ b.obj B} {f f' : a.obj B' ⟶ b.obj B'} (hf : ∀ n, Approx.{w} h K K' n g f)
    (hf' : ∀ n, Approx.{w} h K K' n g f') : f = f' := by
  refine sub_eq_zero.1 (hD.eq_zero fun n => ?_)
  obtain ⟨t, ⟨g₁, hg⟩, f₁, rfl⟩ := hf n
  obtain ⟨f₂, rfl⟩ := (hf' n).exists_eq hK hg
  exact ⟨f₁ - f₂, by rw [smul_sub]; abel⟩

section Transfer

variable (K') in
/-- The counterpart of a morphism between tensor powers. -/
def transferHom (hK : IsDense.{w} h K) (hD : HomComplete h D) {a b : Word} (g : a.obj B ⟶ b.obj B) :
    a.obj B' ⟶ b.obj B' :=
  (exists_approx (K' := K') hK hD g).choose

variable (hK : IsDense.{w} h K) (hD : HomComplete h D)

/-- A morphism and its counterpart approximate each other to every order. -/
theorem approx_transferHom (n : ℕ) {a b : Word} (g : a.obj B ⟶ b.obj B) :
    Approx.{w} h K K' n g (transferHom K' hK hD g) :=
  (exists_approx hK hD g).choose_spec n

variable (K') in
/-- The counterpart of a family of structure maps. -/
@[simps]
def transfer (L : HopfMaps B) : HopfMaps B' where
  mul := transferHom K' hK hD (a := .tensor .letter .letter) (b := .letter) L.mul
  one := transferHom K' hK hD (a := .unit) (b := .letter) L.one
  comul := transferHom K' hK hD (a := .letter) (b := .tensor .letter .letter) L.comul
  counit := transferHom K' hK hD (a := .letter) (b := .unit) L.counit
  antipode := transferHom K' hK hD (a := .letter) (b := .letter) L.antipode
  antipodeInv := transferHom K' hK hD (a := .letter) (b := .letter) L.antipodeInv
  cobracket := transferHom K' hK hD (a := .letter) (b := .tensor .letter .letter) L.cobracket

/-- A morphism that commutes with the values of terms commutes with all counterparts. -/
theorem IsHom.transferHom_comp (hK' : Dominates.{w} h K K') (hK'' : Dominates.{w} h K K'')
    {f : B' ⟶ B''} (hf : K'.IsHom K'' f) {a b : Word} (g : a.obj B ⟶ b.obj B) :
    transferHom K' hK hD g ≫ b.map f = a.map f ≫ transferHom K'' hK hD g := by
  refine sub_eq_zero.1 (hD.eq_zero fun n => ?_)
  obtain ⟨t, g', hg⟩ := hK.exists_pow n g
  obtain ⟨f₁, h₁⟩ := (approx_transferHom hK hD n g).exists_eq hK' hg
  obtain ⟨f₂, h₂⟩ := (approx_transferHom hK hD n g).exists_eq hK'' hg
  refine ⟨f₁ ≫ b.map f - a.map f ≫ f₂, ?_⟩
  rw [h₁, h₂, Preadditive.add_comp, Preadditive.comp_add, hf.eval, smul_sub, Linear.smul_comp,
    Linear.comp_smul]
  abel

/-- **Transfer respects morphisms.** -/
theorem IsHom.transfer (hK' : Dominates.{w} h K K') (hK'' : Dominates.{w} h K K'') {f : B' ⟶ B''}
    (hf : K'.IsHom K'' f) (L : HopfMaps B) :
    (transfer K' hK hD L).IsHom (transfer K'' hK hD L) f where
  mul := hf.transferHom_comp hK hD hK' hK'' (a := .tensor .letter .letter) (b := .letter) L.mul
  one := (hf.transferHom_comp hK hD hK' hK'' (a := .unit) (b := .letter) L.one).trans
    (Category.id_comp _)
  comul := hf.transferHom_comp hK hD hK' hK'' (a := .letter) (b := .tensor .letter .letter) L.comul
  counit := (Category.comp_id _).symm.trans
    (hf.transferHom_comp hK hD hK' hK'' (a := .letter) (b := .unit) L.counit)
  antipode := hf.transferHom_comp hK hD hK' hK'' (a := .letter) (b := .letter) L.antipode
  antipodeInv := hf.transferHom_comp hK hD hK' hK'' (a := .letter) (b := .letter) L.antipodeInv
  cobracket := hf.transferHom_comp hK hD hK' hK'' (a := .letter) (b := .tensor .letter .letter)
    L.cobracket

variable [MonoidalPreadditive C] [MonoidalLinear R C] [MonoidalPreadditive D] [MonoidalLinear R D]

/-- The value of a term in the counterpart approximates its value in the given family. -/
theorem approx_eval_transfer (L : HopfMaps B) (ρ : R →+* R) (n : ℕ) : ∀ {a b : Word}
    (t : HopfTerm.{w} R a b), Approx.{w} h K K' n (L.eval ρ t) ((transfer K' hK hD L).eval ρ t)
  | _, _, .id a => approx_eval n (.id a)
  | _, _, .comp f g =>
    (approx_eval_transfer L ρ n f).comp (approx_eval_transfer L ρ n g)
  | _, _, .whiskerLeft a f => (approx_eval_transfer L ρ n f).whiskerLeft a
  | _, _, .whiskerRight f a => (approx_eval_transfer L ρ n f).whiskerRight a
  | _, _, .associator a b c => approx_eval n (.associator a b c)
  | _, _, .associatorInv a b c => approx_eval n (.associatorInv a b c)
  | _, _, .leftUnitor a => approx_eval n (.leftUnitor a)
  | _, _, .leftUnitorInv a => approx_eval n (.leftUnitorInv a)
  | _, _, .rightUnitor a => approx_eval n (.rightUnitor a)
  | _, _, .rightUnitorInv a => approx_eval n (.rightUnitorInv a)
  | _, _, .braiding a b => approx_eval n (.braiding a b)
  | _, _, .zero a b => approx_eval n (.zero a b)
  | _, _, .add f g => (approx_eval_transfer L ρ n f).add (approx_eval_transfer L ρ n g)
  | _, _, .smul r f => (approx_eval_transfer L ρ n f).smul (ρ r)
  | _, _, .mul => approx_transferHom hK hD n _
  | _, _, .one => approx_transferHom hK hD n _
  | _, _, .comul => approx_transferHom hK hD n _
  | _, _, .counit => approx_transferHom hK hD n _
  | _, _, .antipode => approx_transferHom hK hD n _
  | _, _, .antipodeInv => approx_transferHom hK hD n _
  | _, _, .cobracket => approx_transferHom hK hD n _

/-- **The counterpart of a family of structure maps satisfies the same laws.** -/
theorem eval_transfer_eq (hK' : Dominates.{w} h K K') {L : HopfMaps B} {ρ : R →+* R} {a b : Word}
    {s t : HopfTerm.{w} R a b} (H : L.eval ρ s = L.eval ρ t) :
    (transfer K' hK hD L).eval ρ s = (transfer K' hK hD L).eval ρ t :=
  eq_of_approx hK' hD (fun n => approx_eval_transfer hK hD L ρ n s)
    fun n => H ▸ approx_eval_transfer hK hD L ρ n t

/-- Approximation by terms in a family of structure maps and in its counterpart. -/
theorem Approx.of_transfer (L : HopfMaps B) {n : ℕ} {a b : Word} {g : a.obj B ⟶ b.obj B}
    {f : a.obj B' ⟶ b.obj B'} (H : Approx.{w} h L (transfer K' hK hD L) n g f) :
    Approx.{w} h K K' n g f := by
  obtain ⟨t, ⟨g₁, rfl⟩, f₁, rfl⟩ := H
  obtain ⟨s, ⟨g₂, hg⟩, f₂, hf⟩ := approx_eval_transfer hK hD L (RingHom.id R) n t
  exact ⟨s, ⟨g₂ + g₁, by rw [hg, smul_add, add_assoc]⟩, f₂ + f₁, by rw [hf, smul_add, add_assoc]⟩

/-- **Transfer in the opposite direction.** If a second family `L` of structure maps is dense as
well, then the transfer that carries `L` to its counterpart also carries `K` to `K'`. -/
theorem transfer_transfer (hK' : Dominates.{w} h K K') {L : HopfMaps B} (hL : IsDense.{w} h L) :
    transfer (transfer K' hK hD L) hL hD K = K' := by
  have H : ∀ {a b : Word} (t : HopfTerm.{w} R a b),
      transferHom (transfer K' hK hD L) hL hD (K.eval (RingHom.id R) t) =
        K'.eval (RingHom.id R) t := fun t =>
    eq_of_approx hK' hD (fun n => (approx_transferHom hL hD n _).of_transfer hK hD L)
      fun n => approx_eval n t
  exact HopfMaps.ext (H .mul) (H .one) (H .comul) (H .counit) (H .antipode) (H .antipodeInv)
    (H .cobracket)

end Transfer

end HopfMaps

end FurtherTheorems.EtingofKazhdan
