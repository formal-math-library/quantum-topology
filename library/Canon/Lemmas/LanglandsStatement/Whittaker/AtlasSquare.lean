import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Cospan
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The square of an atlas of a double coset groupoid

An atlas `𝔸^r → M` of a double coset groupoid with fibres `𝔸^N` reaches every object over the
algebra where the object is defined, and the arrows between its points form `𝔸^(r + N)`, by the
target and `N` further coordinates, naturally in the algebra. So every level of its Čech nerve is
an affine space; this is the form in which it computes crystals on the quotient.

## Main results

* `BunUnipotent.Cospan.HasAtlas.exists_square`: surjectivity and the square.
-/

noncomputable section

universe u

open CategoryTheory

namespace BunUnipotent.Cospan

variable {k : Type u} [Field k] {d : Cospan k}

/-- An atlas reaches every object, and its square is an affine space over the atlas, naturally in
the algebra. -/
theorem HasAtlas.exists_square {r N : ℕ} (H : d.HasAtlas r N) :
    ∃ s : ∀ A : CommAlgCat.{u} k, (Fin r → A) → d.M.obj A,
      (∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : Fin r → A),
        d.M.map f (s A v) = s B (fun t ↦ f (v t))) ∧
      (∀ A g, ∃ v p, d.Carries (s A v) g p) ∧
      ∃ e : ∀ C : CommAlgCat.{u} k,
          {t : (Fin r → C) × (Fin r → C) × (d.L.obj C × d.R.obj C) //
            d.Carries (s C t.1) (s C t.2.1) t.2.2} ≃ (Fin r → C) × (Fin N → C),
        (∀ C t, (e C t).1 = t.1.2.1) ∧
        ∀ {C C' : CommAlgCat.{u} k} (f : C ⟶ C') t t',
          t'.1 = ((fun i ↦ f (t.1.1 i)), (fun i ↦ f (t.1.2.1 i)), d.mapArrow f t.1.2.2) →
            (e C' t').2 = fun i ↦ f ((e C t).2 i) := by
  obtain ⟨s, hs, hfib⟩ := H
  refine ⟨s, hs, fun A g ↦ ?_, ?_⟩
  · obtain ⟨B, j, x, v, p, hfree, hp, -⟩ := hfib A g
    obtain ⟨h, ⟨hj, -⟩, -⟩ := hfree A (𝟙 A) 0
    refine ⟨fun t ↦ h (v t), d.mapArrow h p, ?_⟩
    have := Carries.map d hp h
    rwa [hs, map_map, hj, map_id_apply] at this
  let A₀ : CommAlgCat.{u} k := CommAlgCat.of k (MvPolynomial (Fin r) k)
  obtain ⟨B, j, x, v, p, hfree, hp, huniv⟩ := hfib A₀ (s A₀ MvPolynomial.X)
  let pt (C : CommAlgCat.{u} k) (w : Fin r → C) : A₀ ⟶ C :=
    CommAlgCat.ofHom (MvPolynomial.aeval w)
  have hpt : ∀ {C : CommAlgCat.{u} k} (w : Fin r → C),
      d.M.map (pt C w) (s A₀ MvPolynomial.X) = s C w := fun {C} w ↦ by
    rw [hs]
    exact congrArg (s C) (funext fun t ↦ MvPolynomial.aeval_X w t)
  have hpt' : ∀ {C C' : CommAlgCat.{u} k} (f : C ⟶ C') (w : Fin r → C),
      pt C w ≫ f = pt C' (fun i ↦ f (w i)) := fun f w ↦
    CommAlgCat.hom_ext (MvPolynomial.comp_aeval w f.hom)
  -- the map to the fibre over the universal point that classifies a pair of points and an arrow
  have hclass : ∀ (C : CommAlgCat.{u} k) (t : {t : (Fin r → C) × (Fin r → C) × (d.L.obj C × d.R.obj C) //
      d.Carries (s C t.1) (s C t.2.1) t.2.2}),
      ∃! h : B ⟶ C, j ≫ h = pt C t.1.2.1 ∧ (∀ i, h (v i) = t.1.1 i) ∧
        d.mapArrow h p = t.1.2.2 := fun C t ↦
    huniv C (pt C t.1.2.1) t.1.1 t.1.2.2 (by rw [hpt]; exact t.2)
  choose cls hcls hcls' using hclass
  choose lift hlift hlift' using fun (C : CommAlgCat.{u} k) (z : (Fin r → C) × (Fin N → C)) ↦
    hfree C (pt C z.1) z.2
  refine ⟨fun C ↦
    { toFun := fun t ↦ (t.1.2.1, fun i ↦ cls C t (x i))
      invFun := fun z ↦ ⟨((fun i ↦ lift C z (v i)), z.1, d.mapArrow (lift C z) p), by
        have := Carries.map d hp (lift C z)
        rwa [hs, map_map, (hlift C z).1, hpt] at this⟩
      left_inv := fun t ↦ ?_
      right_inv := fun z ↦ ?_ }, fun _ _ ↦ rfl, ?_⟩
  · have h : lift C (t.1.2.1, fun i ↦ cls C t (x i)) = cls C t :=
      (hlift' C (t.1.2.1, fun i ↦ cls C t (x i)) (cls C t) ⟨(hcls C t).1, fun _ ↦ rfl⟩).symm
    refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext rfl ?_))
    · show lift C (t.1.2.1, fun i ↦ cls C t (x i)) (v i) = _
      rw [h, (hcls C t).2.1 i]
    · show d.mapArrow (lift C (t.1.2.1, fun i ↦ cls C t (x i))) p = _
      rw [h, (hcls C t).2.2]
  · refine Prod.ext rfl (funext fun i ↦ ?_)
    show cls C _ (x i) = z.2 i
    rw [← hcls' C ⟨((fun i ↦ lift C z (v i)), z.1, d.mapArrow (lift C z) p), _⟩ (lift C z)
      ⟨(hlift C z).1, fun _ ↦ rfl, rfl⟩]
    exact (hlift C z).2 i
  · intro C C' f t t' h
    funext i
    show cls C' t' (x i) = f (cls C t (x i))
    rw [← hcls' C' t' (cls C t ≫ f) ⟨by rw [← Category.assoc, (hcls C t).1, hpt', h],
      fun i ↦ by rw [CommAlgCat.comp_apply, (hcls C t).2.1, h],
      by rw [← mapArrow_mapArrow, (hcls C t).2.2, h]⟩]
    rfl

end BunUnipotent.Cospan

end
