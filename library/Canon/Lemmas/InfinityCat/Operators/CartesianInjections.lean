import Canon.Lemmas.InfinityCat.Operators.Basic
import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Cartesian arrows over injections in a category of operators

Let `P : E ⥤ Fin_*` be an ordinary category of operators in which the unit is initial: over the map
that forgets all points there is exactly one arrow to each object over `{*, 1}`.  Then an arrow to a
tuple over an injection `f` of finite sets is Cartesian just if its components at the image of `f`
are universal, and there is one for every tuple: the points outside the image receive the unit.
A Cartesian arrow over `f` followed by a universal arrow over a map that forgets the points outside
the image of `f` is therefore universal.

## Main results

* `InfinityCat.Operators.HasUniqueNullArrows`: the condition, and
  `InfinityCat.Operators.hasUniqueNullArrows_of_unit`, by which it holds if the unit is initial.
* `InfinityCat.Operators.isStronglyCartesian_of_components`: the criterion.
* `InfinityCat.Operators.isUniversalArrow_comp_of_isCartesian`: composites with universal arrows.
-/

universe w u v

open CategoryTheory

namespace InfinityCat.Operators

variable {E : Type u} [Category.{v} E] (P : E ⥤ FinPtd.{w})

/-- Over the map that forgets all points there is one arrow to each object over `{*, 1}`. -/
def HasUniqueNullArrows : Prop :=
  ∀ ⦃a b : E⦄, P.obj b = FinPtd.of 1 →
    ∃! h : a ⟶ b, P.IsHomLift (show P.obj a ⟶ FinPtd.of 1 from fun _ => none) h

variable {P} {m n : ℕ} {a b : E}

section Maps

variable {f : FinPtd.of.{w} m ⟶ FinPtd.of n}

/-- A map followed by the projection to a point to which one point goes. -/
theorem comp_rho_of_eq_some {i : Fin m} {t : Fin n} (h : f i = some t)
    (hu : ∀ j, f j = some t → j = i) : f ≫ FinPtd.rho.{w} n t = FinPtd.rho m i := by
  funext j
  change (f j).bind _ = _
  by_cases hj : j = i
  · subst hj
    rw [h]
    simp [FinPtd.rho]
  · rcases hf : f j with _ | s
    · simp [FinPtd.rho, hj]
    · have : s ≠ t := fun e => hj (hu j (hf.trans (congrArg some e)))
      simp [FinPtd.rho, hj, this]

/-- A map followed by the projection to a point to which no point goes. -/
theorem comp_rho_of_forall_ne {t : Fin n} (h : ∀ i, f i ≠ some t) :
    f ≫ FinPtd.rho.{w} n t = fun _ => none := by
  funext j
  change (f j).bind _ = _
  rcases hf : f j with _ | s
  · rfl
  · have : s ≠ t := fun e => h j (hf.trans (congrArg some e))
    simp [FinPtd.rho, this]

/-- Nothing is left after a map that forgets all points. -/
theorem comp_none {c : FinPtd.{w}} (g : c ⟶ FinPtd.of m) :
    g ≫ (fun _ => none : FinPtd.of.{w} m ⟶ FinPtd.of n) = fun _ => none :=
  funext fun j => by change (g j).bind _ = none; cases g j <;> rfl

end Maps

/-- An object over `{*, 1, …, n}` is a tuple. -/
theorem IsOperatorCategory.exists_isOperatorTuple (hP : IsOperatorCategory P)
    (ha : P.obj a = FinPtd.of n) :
    ∃ (x : Fin n → E) (π : ∀ i, a ⟶ x i), IsOperatorTuple P π := by
  choose x π hπ using fun i => hP.exists_lift a (eqToHom ha ≫ FinPtd.rho.{w} n i)
  refine ⟨x, π, fun i => (isUniversalArrow_of_isStronglyCocartesian
    (hπ i)).isStronglyCocartesian ?_⟩
  simpa using (hπ i).toIsHomLift

/-- Whether a composite with a coCartesian arrow is universal does not depend on the coCartesian
arrow over the given map. -/
theorem IsUniversalArrow.comp_of_isStronglyCocartesian {R S : FinPtd.{w}} {φ : R ⟶ S} {y y' : E}
    {p : a ⟶ y} {p' : a ⟶ y'} [P.IsStronglyCocartesian φ p] [P.IsStronglyCocartesian φ p']
    {e : b ⟶ a} (h : IsUniversalArrow P (e ≫ p)) : IsUniversalArrow P (e ≫ p') := by
  let I := Functor.IsCocartesian.codomainUniqueUpToIso P φ p p'
  have hI : p ≫ I.hom = p' := Functor.IsCocartesian.fac P φ p p'
  rw [← hI, ← Category.assoc]
  exact h.comp (isUniversalArrow_of_isIso _)

/-- There is one arrow over the null map to each object over `{*, 1}` if the unit is initial. -/
theorem hasUniqueNullArrows_of_unit (hP : IsOperatorCategory P) {c u : E} (ν : c ⟶ u)
    [P.IsStronglyCocartesian (FinPtd.fold.{w} 0) ν]
    (hu : ∀ b, P.obj b = FinPtd.of 1 → ∃! h : u ⟶ b, P.IsHomLift (𝟙 (FinPtd.of 1)) h) :
    HasUniqueNullArrows P := by
  intro a b hb
  have hc : P.obj c = FinPtd.of 0 := IsHomLift.domain_eq P (FinPtd.fold.{w} 0) ν
  have hu₁ : P.obj u = FinPtd.of 1 := IsHomLift.codomain_eq P (FinPtd.fold.{w} 0) ν
  have hπ : IsOperatorTuple P (fun i : Fin 0 => (i.elim0 : c ⟶ i.elim0)) := fun i => i.elim0
  obtain ⟨k, ⟨hk, -⟩, -⟩ := hP.existsUnique_components _ hc hπ a (fun _ => none)
    (fun i => i.elim0) fun i => i.elim0
  have hkν := (hπ.isUniversalArrow_of_components hP hc k fun i => i.elim0).comp
    (isUniversalArrow_of_isStronglyCocartesian (φ := FinPtd.fold.{w} 0) (f := ν) inferInstance)
  obtain ⟨h, hh, hh'⟩ := hu b hb
  let z : P.obj a ⟶ FinPtd.of 1 := fun _ => none
  have hz : (show P.obj a ⟶ FinPtd.of.{w} 0 from fun _ => none) ≫ FinPtd.fold.{w} 0 = z := rfl
  have hl : P.IsHomLift z (k ≫ ν) := hz ▸ inferInstance
  refine ⟨(k ≫ ν) ≫ h, ?_, fun g hg => ?_⟩
  · have : P.IsHomLift (z ≫ 𝟙 _) ((k ≫ ν) ≫ h) := inferInstance
    rwa [Category.comp_id] at this
  · have : P.IsHomLift z g := hg
    obtain ⟨χ, ⟨hχ, e⟩, -⟩ := hkν b g (eqToHom (hu₁.trans hb.symm)) (by
      rw [IsHomLift.fac' P z (k ≫ ν), IsHomLift.fac' P z g]
      simp)
    rw [← e, hh' χ (IsHomLift.of_fac' P _ χ hu₁ hb (by simp [hχ]))]

variable {f : FinPtd.of.{w} m ⟶ FinPtd.of n} (hP : IsOperatorCategory P)
  (hu : HasUniqueNullArrows P) (ha : P.obj a = FinPtd.of n) (hf : ∀ i, f i ≠ none)
  (hinj : Function.Injective f)

include hP hu ha hf hinj

section Tuple

variable {x : Fin n → E} {π : ∀ i, a ⟶ x i} (hπ : IsOperatorTuple P π)

include hπ

/-- **An arrow to a tuple over an injection is Cartesian** if its components at the image are
universal. -/
theorem isStronglyCartesian_of_components (hb : P.obj b = FinPtd.of m) (e : b ⟶ a)
    [he : P.IsHomLift f e] (h : ∀ i t, f i = some t → IsUniversalArrow P (e ≫ π t)) :
    P.IsStronglyCartesian f e := by
  choose s hs using fun i => Option.ne_none_iff_exists'.1 (hf i)
  have hρ (i) : f ≫ FinPtd.rho.{w} n (s i) = FinPtd.rho m i :=
    comp_rho_of_eq_some (hs i) fun j hj => hinj (hj.trans (hs i).symm)
  have hπl := fun t => (hπ t).toIsHomLift
  have hπ' : IsOperatorTuple P fun i => e ≫ π (s i) := fun i =>
    (h i _ (hs i)).isStronglyCocartesian (hρ i ▸ inferInstance)
  refine ⟨fun {z} g φ hφ => ?_⟩
  obtain ⟨χ, ⟨hχ, hχπ⟩, -⟩ := hP.existsUnique_components _ hb hπ' z g (fun i => φ ≫ π (s i))
    fun i => by
      rw [← hρ, ← Category.assoc]
      infer_instance
  have key : χ ≫ e = φ := hπ.hom_ext hP ha fun t => by
    by_cases ht : ∃ i, f i = some t
    · obtain ⟨i, hi⟩ := ht
      obtain rfl : s i = t := Option.some.inj ((hs i).symm.trans hi)
      rw [Category.assoc, hχπ]
    · have h₀ : (g ≫ f) ≫ FinPtd.rho.{w} n t = fun _ => none := by
        rw [Category.assoc, comp_rho_of_forall_ne (not_exists.1 ht), comp_none]
      exact (hu (hπ.obj_member t)).unique (h₀ ▸ inferInstance) (h₀ ▸ inferInstance)
  refine ⟨χ, ⟨hχ, key⟩, fun χ' h' => hπ'.hom_ext hP hb fun i => ?_⟩
  rw [hχπ, ← h'.2, Category.assoc]

/-- A tuple has an arrow over every injection whose components at the image are universal. -/
theorem exists_forall_isUniversalArrow : ∃ (b : E) (e : b ⟶ a), P.obj b = FinPtd.of m ∧
    P.IsHomLift f e ∧ ∀ i t, f i = some t → IsUniversalArrow P (e ≫ π t) := by
  choose s hs using fun i => Option.ne_none_iff_exists'.1 (hf i)
  obtain ⟨b, π', hb, hπ'⟩ := hP.exists_tuple (fun i => x (s i)) fun i => hπ.obj_member (s i)
  have hc : ∀ t, ∃ c : b ⟶ x t, P.IsHomLift (eqToHom hb ≫ f ≫ FinPtd.rho.{w} n t) c ∧
      ∀ i, f i = some t → IsUniversalArrow P c := fun t => by
    by_cases ht : ∃ i, f i = some t
    · obtain ⟨i, hi⟩ := ht
      obtain rfl : s i = t := Option.some.inj ((hs i).symm.trans hi)
      have := (hπ' i).toIsHomLift
      exact ⟨π' i, by
        rw [comp_rho_of_eq_some hi fun j hj => hinj (hj.trans hi.symm)]
        infer_instance, fun _ _ => hπ'.isUniversalArrow i⟩
    · obtain ⟨c, hc, -⟩ := hu (hπ.obj_member t) (a := b)
      exact ⟨c, by
        rw [comp_rho_of_forall_ne (not_exists.1 ht), comp_none]
        exact hc, fun i hi => absurd ⟨i, hi⟩ ht⟩
  choose c hc hcu using hc
  obtain ⟨e, ⟨he, hec⟩, -⟩ := hP.existsUnique_components π ha hπ b (eqToHom hb ≫ f) c fun t => by
    rw [Category.assoc]
    exact hc t
  exact ⟨b, e, hb, by simpa using he, fun i t h => hec t ▸ hcu t i h⟩

end Tuple

/-- **A Cartesian arrow over an injection followed by a universal arrow** over a map that forgets
the points outside the image is universal. -/
theorem isUniversalArrow_comp_of_isCartesian {S : FinPtd.{w}} {g : FinPtd.of n ⟶ S}
    (hg : ∀ t, g t ≠ none → ∃ i, f i = some t) {c : E} (e : b ⟶ a) [P.IsCartesian f e]
    (r : a ⟶ c) [P.IsStronglyCocartesian g r] : IsUniversalArrow P (e ≫ r) := by
  obtain ⟨x, π, hπ⟩ := hP.exists_isOperatorTuple ha
  obtain ⟨b', e', hb', he', h'⟩ := exists_forall_isUniversalArrow hP hu ha hf hinj hπ
  have := isStronglyCartesian_of_components hP hu ha hf hinj hπ hb' e' h'
  let I := Functor.IsCartesian.domainUniqueUpToIso P f e' e
  have hI : I.hom ≫ e' = e := Functor.IsCartesian.fac P f e' e
  have hb : P.obj b = FinPtd.of m := IsHomLift.domain_eq P f e
  -- the universal arrow that forgets the points outside the image
  classical
  let p : FinPtd.of.{w} n ⟶ FinPtd.of m := fun t =>
    if h : ∃ i, f i = some t then some h.choose else none
  have hp (i t) (h : f i = some t) : p t = some i := by
    have h₁ : ∃ i, f i = some t := ⟨i, h⟩
    exact (dif_pos h₁).trans (congrArg some (hinj (h₁.choose_spec.trans h.symm)))
  have hp' (i t) (h : p t = some i) : f i = some t := by
    have h₁ : ∃ i, f i = some t := not_not.1 fun h₁ => absurd ((dif_neg h₁).symm.trans h) nofun
    exact (Option.some.inj ((dif_pos h₁).symm.trans h)) ▸ h₁.choose_spec
  obtain ⟨d, κ, hκ⟩ := hP.exists_lift a (eqToHom ha ≫ p)
  have hκl := hκ.toIsHomLift
  have hd : P.obj d = FinPtd.of m := IsHomLift.codomain_eq P (eqToHom ha ≫ p) κ
  have hκp : P.IsStronglyCocartesian p κ :=
    (isUniversalArrow_of_isStronglyCocartesian hκ).isStronglyCocartesian (by simpa using hκl)
  obtain ⟨y, τ, hτ⟩ := hP.exists_isOperatorTuple hd
  have heκ : IsUniversalArrow P (e ≫ κ) := hτ.isUniversalArrow_of_components hP hd _ fun i => by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (hf i)
    have hρ : p ≫ FinPtd.rho.{w} m i = FinPtd.rho n t := comp_rho_of_eq_some (hp i t ht) fun j hj =>
      Option.some.inj ((hp' i j hj).symm.trans ht)
    have := hπ t
    have := hτ i
    have : P.IsStronglyCocartesian (FinPtd.rho.{w} n t) (κ ≫ τ i) := hρ ▸ inferInstance
    rw [Category.assoc]
    refine IsUniversalArrow.comp_of_isStronglyCocartesian (φ := FinPtd.rho.{w} n t) (p := π t) ?_
    rw [← hI, Category.assoc]
    exact (isUniversalArrow_of_isIso _).comp (h' i t ht)
  have hgp : g = p ≫ f ≫ g := by
    funext t
    change g t = (p t).bind _
    by_cases ht : ∃ i, f i = some t
    · obtain ⟨i, hi⟩ := ht
      rw [hp i t hi]
      exact (congrArg (Option.bind · g) hi).symm
    · rw [not_not.1 (mt (hg t) ht), show p t = none from dif_neg ht]
      rfl
  let r' := Functor.IsStronglyCocartesian.map P p κ hgp r
  have hr : κ ≫ r' = r := Functor.IsStronglyCocartesian.fac P p κ hgp r
  have : P.IsStronglyCocartesian (p ≫ f ≫ g) (κ ≫ r') := by
    rw [hr, ← hgp]
    infer_instance
  have := Functor.IsStronglyCocartesian.of_comp P (f := p) (φ := κ) (g := f ≫ g) (ψ := r')
  rw [← hr, ← Category.assoc]
  exact heκ.comp (isUniversalArrow_of_isStronglyCocartesian this)

end InfinityCat.Operators
