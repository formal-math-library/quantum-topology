import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.KeptArrows

/-!
# Constant functions from an equivalence given by a kernel

Let pullback `o` along a point of `D` have universal arrows which are isomorphisms and which stay
universal along the square with pullback `w` along the slice at the point and pullback `t` from the
point.  If a functor `pU ⋙ τ ⋙ S`, where `S` is right adjoint to pullback `pD` along the projection
to `D`, is an equivalence and `pU ⋙ τ ⋙ w` is the identity, then `t` is fully faithful.

## Main results

* `LanglandsSpectral.fullyFaithful_of_kernel_equivalence`.
-/

open CategoryTheory

namespace LanglandsSpectral

variable {P Q M D : Type*} [Category* P] [Category* Q] [Category* M] [Category* D]
  {t : P ⥤ Q} {o : D ⥤ P} {w : M ⥤ Q} {pD : D ⥤ M} {S : M ⥤ D}

/-- Transposition along the square is bijective. -/
theorem bijective_map_comp_counit (e : o ⋙ t ≅ pD ⋙ w) (adj : pD ⊣ S) {b : P} {v : D}
    {η : b ⟶ o.obj v} (hη : o.IsUniversalArrowTo η)
    (hk : w.IsUniversalArrowTo (t.map η ≫ e.hom.app v)) (X : M) :
    Function.Bijective fun f : b ⟶ o.obj (S.obj X) =>
      t.map f ≫ e.hom.app (S.obj X) ≫ w.map (adj.counit.app X) := by
  have h : (fun f : b ⟶ o.obj (S.obj X) =>
      t.map f ≫ e.hom.app (S.obj X) ≫ w.map (adj.counit.app X)) ∘ (fun g => η ≫ o.map g) =
      (fun g => (t.map η ≫ e.hom.app v) ≫ w.map g) ∘ fun g => (adj.homEquiv v X).symm g :=
    funext fun g => by
      have hn := e.hom.naturality g
      dsimp at hn
      simp [Adjunction.homEquiv_counit, reassoc_of% hn]
  exact (Function.Bijective.of_comp_iff _ (hη _)).1
    (h ▸ (hk X).comp (adj.homEquiv v X).symm.bijective)

/-- **Pullback from the point is fully faithful when a kernel gives an equivalence.** -/
theorem fullyFaithful_of_kernel_equivalence (e : o ⋙ t ≅ pD ⋙ w) (adj : pD ⊣ S) (pU : Q ⥤ M)
    (τ : M ⥤ M) [(pU ⋙ τ ⋙ S).IsEquivalence] (hid : pU ⋙ τ ⋙ w ≅ 𝟭 Q)
    (h : ∀ b : P, ∃ (v : D) (η : b ⟶ o.obj v), o.IsUniversalArrowTo η ∧ IsIso η ∧
      w.IsUniversalArrowTo (t.map η ≫ e.hom.app v)) :
    t.Full ∧ t.Faithful := by
  choose v η hη hi hk using h
  let eqv : ∀ b a, (v b ⟶ a) ≃ (b ⟶ o.obj a) := fun b a => Equiv.ofBijective _ (hη b a)
  have he : ∀ b a a' (g : a ⟶ a') (f : v b ⟶ a),
      eqv b a' (f ≫ g) = eqv b a f ≫ o.map g := fun b a a' g f => by simp [eqv]
  let adjo := Adjunction.adjunctionOfEquivLeft eqv he
  have hunit : IsIso adjo.unit := by
    have : ∀ b, IsIso (adjo.unit.app b) := fun b => by
      have hb : adjo.unit.app b = η b := by simp [adjo, eqv]
      rw [hb]
      exact hi b
    exact NatIso.isIso_of_isIso_app _
  let ff := adjo.fullyFaithfulLOfIsIsoUnit
  have := ff.full
  have := ff.faithful
  let Φ : Q ⥤ D := pU ⋙ τ ⋙ S
  let c : ∀ a, t.obj (o.obj (Φ.obj a)) ⟶ a := fun a =>
    e.hom.app (Φ.obj a) ≫ w.map (adj.counit.app (τ.obj (pU.obj a))) ≫ hid.hom.app a
  have hc : ∀ b a, Function.Bijective fun f : b ⟶ o.obj (Φ.obj a) => t.map f ≫ c a := fun b a => by
    have h₁ := bijective_map_comp_counit e adj (hη b) (hk b) (τ.obj (pU.obj a))
    refine Eq.mp (congrArg Function.Bijective ?_)
      (((Iso.refl (t.obj b)).homCongr (hid.app a)).bijective.comp h₁)
    funext f
    simp [c, Φ]
  let core : Adjunction.CoreHomEquiv t (Φ ⋙ o) :=
    { homEquiv := fun b a => (Equiv.ofBijective _ (hc b a)).symm
      homEquiv_naturality_left_symm := fun f g => by simp
      homEquiv_naturality_right := fun {b a a'} f g => by
        apply (Equiv.ofBijective _ (hc b a')).injective
        obtain ⟨f, rfl⟩ := (Equiv.ofBijective _ (hc b a)).surjective f
        have n₁ : t.map (o.map (Φ.map g)) ≫ e.hom.app (Φ.obj a') =
            e.hom.app (Φ.obj a) ≫ w.map (pD.map (Φ.map g)) := e.hom.naturality _
        have n₂ := congrArg w.map (adj.counit.naturality (τ.map (pU.map g)))
        have n₃ := hid.hom.naturality g
        simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at n₂ n₃
        simp [c, Φ, reassoc_of% n₁, reassoc_of% n₂, n₃] }
  exact fullyFaithful_of_leftAdjoint_comp_equivalence (Adjunction.mkOfHomEquiv core) adjo Φ
    (Iso.refl _)

end LanglandsSpectral
