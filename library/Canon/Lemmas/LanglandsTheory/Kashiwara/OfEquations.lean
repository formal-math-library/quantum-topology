import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# Cut-out loci from equations of the closed locus

A set of points of a prestack in groupoids that is cut out at every point by finitely many
functions is cut out together with the set of points with no specialisation in it.

## Main definitions

* `LanglandsTheory.Kashiwara.avoiding W S`: the points with no specialisation in `S`.

## Main results

* `LanglandsTheory.Kashiwara.cutOut_avoiding`, `LanglandsTheory.Kashiwara.cutOut_avoiding_of_isReduced`:
  the two sets are cut out.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace LanglandsTheory.Kashiwara

variable {k : Type u} [CommRing k]

/-- The points none of whose images over a non-zero algebra lies in the set. -/
def avoiding (W : ClassicalPrestack k) (S : Set W.obj) : Set W.obj :=
  {a | ∀ (b : W.obj), (a ⟶ b) → Nontrivial (W.p.obj b) → b ∉ S}

/-- **A set with finitely many equations at each point over a reduced algebra is cut out together
with the points that avoid it**, when it passes to targets of morphisms and its equations are
asked at the points over reduced algebras. -/
theorem cutOut_avoiding_of_isReduced {W : ClassicalPrestack k} {S : Set W.obj}
    (hS : ∀ {b c : W.obj}, (b ⟶ c) → b ∈ S → c ∈ S)
    (h : ∀ a : W.obj, IsReduced (W.p.obj a) → ∃ t : Finset (W.p.obj a),
      ∀ (b : W.obj) (φ : a ⟶ b), IsReduced (W.p.obj b) →
        (b ∈ S ↔ ∀ x ∈ t, (W.p.map φ).hom x = 0)) :
    CutOut W S (avoiding W S) := by
  intro a ha
  obtain ⟨t, ht⟩ := h a ha
  refine ⟨t, fun b φ hb => ⟨ht b φ hb, ?_⟩⟩
  -- a point over a field under a given one, on which given elements vanish
  have key : ∀ (c : W.obj) (I : Ideal (W.p.obj c)), I ≠ ⊤ → ∃ (d : W.obj) (χ : c ⟶ d),
      Nontrivial (W.p.obj d) ∧ IsReduced (W.p.obj d) ∧ ∀ x ∈ I, (W.p.map χ).hom x = 0 := by
    intro c I hI
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
    let π : W.p.obj c ⟶ CommAlgCat.of k ((W.p.obj c : Type u) ⧸ m) :=
      CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
    obtain ⟨d, χ, hχ⟩ := W.exists_lift c π
    have hd : W.p.obj d = _ := IsHomLift.codomain_eq W.p π χ
    have : Nontrivial ((W.p.obj c : Type u) ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
    refine ⟨d, χ, by rw [hd]; infer_instance, by rw [hd]; infer_instance, fun x hx => ?_⟩
    rw [IsHomLift.fac' W.p π χ]
    simp only [eqToHom_refl, Category.id_comp]
    show (eqToHom hd.symm).hom (π.hom x) = 0
    rw [show π.hom x = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (hle hx), map_zero]
  constructor
  · intro hmem
    by_contra hne
    obtain ⟨d, χ, hd, hd', hχ⟩ := key b _ hne
    refine hmem d χ hd ((ht d (φ ≫ χ) hd').2 fun x hx => ?_)
    rw [W.p.map_comp]
    exact hχ _ (Ideal.subset_span ⟨x, hx, rfl⟩)
  · intro hspan c χ hc hcS
    obtain ⟨d, ψ, hd, hd', -⟩ := key c ⊥ bot_ne_top
    have h0 : ∀ x ∈ t, (W.p.map (χ ≫ ψ)).hom ((W.p.map φ).hom x) = 0 := fun x hx => by
      have := (ht d (φ ≫ χ ≫ ψ) hd').1 (hS ψ hcS) x hx
      rwa [W.p.map_comp] at this
    have hle : Ideal.span ((W.p.map φ).hom '' (t : Set (W.p.obj a))) ≤
        RingHom.ker (W.p.map (χ ≫ ψ)).hom := Ideal.span_le.2 fun y ⟨x, hx, e⟩ => e ▸ h0 x hx
    rw [hspan, top_le_iff, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one] at hle
    exact one_ne_zero hle

/-- **A set with finitely many equations at each point is cut out together with the points that
avoid it.** -/
theorem cutOut_avoiding {W : ClassicalPrestack k} {S : Set W.obj}
    (h : ∀ a : W.obj, ∃ t : Finset (W.p.obj a), ∀ (b : W.obj) (φ : a ⟶ b),
      b ∈ S ↔ ∀ x ∈ t, (W.p.map φ).hom x = 0) :
    CutOut W S (avoiding W S) := by
  refine cutOut_avoiding_of_isReduced (fun {b c} χ hb => ?_) fun a _ =>
    (h a).imp fun t ht b φ _ => ht b φ
  obtain ⟨t, ht⟩ := h b
  refine (ht c χ).2 fun x hx => ?_
  have := (ht b (𝟙 b)).1 hb x hx
  rw [W.p.map_id] at this
  rw [show x = 0 from this, map_zero]

end LanglandsTheory.Kashiwara
