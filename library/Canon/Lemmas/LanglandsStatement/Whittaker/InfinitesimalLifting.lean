import Canon.DerivedGeometry.ClassicalStack
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Points that lift along square-zero thickenings

A point of a prestack in groupoids is formally smooth over the prestack when its morphisms to the
target of a square-zero thickening lift to the source. A coproduct of such a point with any point
is formally smooth over the latter, and the property passes to basic opens.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.HasInfinitesimalLifting`: the lifting property.
* `DerivedGeometry.ClassicalPrestack.formallySmooth_of_coproduct`: the algebra of a coproduct.
* `DerivedGeometry.ClassicalPrestack.HasInfinitesimalLifting.away`: basic opens.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- Morphisms out of a point into the target of a morphism of points over a surjection with kernel
of square zero lift to its source. -/
def HasInfinitesimalLifting (a : X.obj) : Prop :=
  ∀ ⦃t t₀ : X.obj⦄ (p : t ⟶ t₀), Function.Surjective (X.p.map p).hom →
    (∀ x y, (X.p.map p).hom x = 0 → (X.p.map p).hom y = 0 → x * y = 0) →
    ∀ f : a ⟶ t₀, ∃ g : a ⟶ t, g ≫ p = f

/-- A lift of a map of algebras, with the comparison of the algebra of its target. -/
theorem exists_lift_iso (a : X.obj) {S : CommAlgCat.{u} k} (f : X.p.obj a ⟶ S) :
    ∃ (b : X.obj) (m : a ⟶ b) (e : S ≅ X.p.obj b), X.p.map m = f ≫ e.hom := by
  obtain ⟨b, m, hm⟩ := X.exists_lift a f
  exact ⟨b, m, eqToIso (IsHomLift.codomain_eq X.p f m).symm, by simp [IsHomLift.fac' X.p f m]⟩

/-- Morphisms out of the source of a morphism factor through it when their maps of algebras do. -/
theorem exists_factor {a b c : X.obj} (m : a ⟶ b) (n : a ⟶ c) (g : X.p.obj b ⟶ X.p.obj c)
    (h : X.p.map n = X.p.map m ≫ g) : ∃ χ : b ⟶ c, X.p.map χ = g ∧ m ≫ χ = n := by
  have : X.p.IsHomLift (X.p.map m ≫ g) n := h ▸ IsHomLift.map X.p n
  have := X.isStronglyCocartesian m
  let χ := Functor.IsStronglyCocartesian.map X.p (X.p.map m) m (g := g) rfl n
  exact ⟨χ, (IsHomLift.eq_of_isHomLift X.p g χ).symm,
    Functor.IsStronglyCocartesian.fac X.p (X.p.map m) m (g := g) rfl n⟩

/-- Morphisms out of the target of a morphism are determined by their composites with it and their
maps of algebras. -/
theorem hom_ext_of_factor {a b c : X.obj} (m : a ⟶ b) {χ χ' : b ⟶ c}
    (hp : X.p.map χ = X.p.map χ') (h : m ≫ χ = m ≫ χ') : χ = χ' := by
  have := X.isStronglyCocartesian m
  have : X.p.IsHomLift (X.p.map χ) χ' := hp ▸ IsHomLift.map X.p χ'
  exact Functor.IsStronglyCocartesian.ext X.p (X.p.map m) m (X.p.map χ) h

variable {X}

/-- A point that is a localisation at one element of one with the lifting property has it. -/
theorem HasInfinitesimalLifting.away {a a' : X.obj} (ha : X.HasInfinitesimalLifting a)
    (m : a ⟶ a') (g : X.p.obj a) (e : CommAlgCat.of k (Localization.Away g) ≅ X.p.obj a')
    (hm : X.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a)
      (Localization.Away g)) ≫ e.hom) :
    X.HasInfinitesimalLifting a' := by
  intro t t₀ p hs hz f
  obtain ⟨g₀, hg₀⟩ := ha p hs hz (m ≫ f)
  have hloc : ∀ {Z : CommAlgCat.{u} k} (α β : X.p.obj a' ⟶ Z),
      X.p.map m ≫ α = X.p.map m ≫ β → α = β := fun α β h => by
    rw [hm, Category.assoc, Category.assoc] at h
    rw [← cancel_epi e.hom]
    ext : 1
    exact IsLocalization.algHom_ext (Submonoid.powers g)
      (AlgHom.ext fun r => AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) r)
  -- the element becomes a unit over the thickening
  obtain ⟨w, hw⟩ : IsUnit ((X.p.map p).hom ((X.p.map g₀).hom g)) := by
    rw [show (X.p.map p).hom ((X.p.map g₀).hom g) = (X.p.map (g₀ ≫ p)).hom g by
      rw [Functor.map_comp]; rfl, hg₀, Functor.map_comp, hm]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map
      e.hom.hom.toRingHom).map (X.p.map f).hom.toRingHom
  obtain ⟨v, hv⟩ := hs (w⁻¹ : Units _)
  have hu : IsUnit ((X.p.map g₀).hom g) := by
    set z := (X.p.map g₀).hom g
    have hd : (X.p.map p).hom (z * v - 1) = 0 := by
      rw [map_sub, map_mul, hv, ← hw, Units.mul_inv, map_one, sub_self]
    refine IsUnit.of_mul_eq_one (v * (2 - z * v)) ?_
    linear_combination -(hz _ _ hd hd)
  let l : CommAlgCat.of k (Localization.Away g) ⟶ X.p.obj t :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers g)
      (f := (X.p.map g₀).hom) (fun ⟨_, n, hn⟩ => by subst hn; rw [map_pow]; exact hu.pow n))
  obtain ⟨χ, -, hχ⟩ := X.exists_factor m g₀ (e.inv ≫ l) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  refine ⟨χ, X.hom_ext_of_factor m (hloc _ _ ?_) ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, hχ, hg₀]
  · rw [← Category.assoc, hχ, hg₀]

/-- **The algebra of a coproduct.** If `c` is a coproduct of `a` and `b` and `a` has the lifting
property, then the algebra of `c` is formally smooth over that of `b`. -/
theorem formallySmooth_of_coproduct {a b c : X.obj} (ha : X.HasInfinitesimalLifting a)
    (m : a ⟶ c) (n : b ⟶ c)
    (huniv : ∀ (d : X.obj) (f : a ⟶ d) (g : b ⟶ d), ∃! h : c ⟶ d, m ≫ h = f ∧ n ≫ h = g) :
    (X.p.map n).hom.toRingHom.FormallySmooth := by
  let := (X.p.map n).hom.toRingHom.toAlgebra
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  let _ : Algebra k B := ((algebraMap (X.p.obj b) B).comp (algebraMap k (X.p.obj b))).toAlgebra
  have : IsScalarTower k (X.p.obj b) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (X.p.obj b) (X.p.obj c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((X.p.map n).hom.commutes r).symm
  obtain ⟨t, β, e, hβ⟩ := X.exists_lift_iso b
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj b) B))
  obtain ⟨t₀, p, e₀, hp⟩ := X.exists_lift_iso t
    (e.inv ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  have hp' : ∀ z, (X.p.map p).hom z = e₀.hom.hom (Ideal.Quotient.mk I (e.inv.hom z)) := fun z => by
    rw [hp]; rfl
  obtain ⟨h₀, hh₀, hnh₀⟩ := X.exists_factor n (β ≫ p)
    (CommAlgCat.ofHom (f.restrictScalars k) ≫ e₀.hom) (by
      ext r
      rw [Functor.map_comp, hβ]
      change (X.p.map p).hom (e.hom.hom (algebraMap _ B r)) =
        e₀.hom.hom (f (algebraMap _ (X.p.obj c) r))
      rw [hp', f.commutes]
      exact congrArg (fun w => e₀.hom.hom (Ideal.Quotient.mk I w))
        (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) _))
  obtain ⟨γ, hγ⟩ := ha p
    (fun z => by
      obtain ⟨y, hy⟩ := (CommAlgCat.algEquivOfIso e₀).surjective z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨w, rfl⟩ := (CommAlgCat.algEquivOfIso e).symm.surjective x
      exact ⟨w, (hp' w).trans hy⟩)
    (fun x y hx hy => by
      have key : ∀ z, (X.p.map p).hom z = 0 → e.inv.hom z ∈ I := fun z hz =>
        Ideal.Quotient.eq_zero_iff_mem.1 ((CommAlgCat.algEquivOfIso e₀).injective
          (((hp' z).symm.trans hz).trans (map_zero _).symm))
      refine (CommAlgCat.algEquivOfIso e).symm.injective ?_
      change e.inv.hom (x * y) = e.inv.hom 0
      rw [map_zero, map_mul]
      have h := Ideal.mul_mem_mul (key x hx) (key y hy)
      rwa [← pow_two, hI] at h)
    (m ≫ h₀)
  obtain ⟨h, ⟨hmh, hnh⟩, -⟩ := huniv t γ β
  obtain ⟨_, -, huniq⟩ := huniv t₀ (m ≫ h₀) (n ≫ h₀)
  have heq : h ≫ p = h₀ := (huniq _ ⟨by rw [← Category.assoc, hmh, hγ],
    by rw [← Category.assoc, hnh, hnh₀]⟩).trans (huniq _ ⟨rfl, rfl⟩).symm
  refine ⟨{ toRingHom := (X.p.map h ≫ e.inv).hom.toRingHom, commutes' := fun r => ?_ }, ?_⟩
  · change e.inv.hom ((X.p.map h).hom ((X.p.map n).hom r)) = algebraMap _ B r
    rw [show (X.p.map h).hom ((X.p.map n).hom r) = (X.p.map (n ≫ h)).hom r by
      rw [Functor.map_comp]; rfl, hnh, hβ]
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) _
  · refine AlgHom.ext fun r => (CommAlgCat.algEquivOfIso e₀).injective ?_
    change e₀.hom.hom (Ideal.Quotient.mk I (e.inv.hom ((X.p.map h).hom r))) = e₀.hom.hom (f r)
    rw [← hp', show (X.p.map p).hom ((X.p.map h).hom r) = (X.p.map (h ≫ p)).hom r by
      rw [Functor.map_comp]; rfl, heq, hh₀]
    rfl

end DerivedGeometry.ClassicalPrestack

end
