import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact

/-!
# Endomorphisms of constant sheaves

The endomorphisms of the constant sheaf on a closed substack commute. So a map from it is an
isomorphism on the sections with support in the closed substack, if a multiple of it is.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_map_of_isIso_map_comp`: multiples of a map.
* `FurtherNotions.WebsterWilliamson.comp_comm_of_span_eq_top`: the endomorphisms commute.
-/

open CategoryTheory WebsterWilliamson QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Let a functor with a map to the identity be given that is an isomorphism at `K`, and let the
endomorphisms of `K` commute. If the functor inverts a multiple of a map from `K`, then it inverts
the map. -/
theorem isIso_map_of_isIso_map_comp {C : Type*} [Category* C] {A : C ⥤ C} (τ : A ⟶ 𝟭 C) {K N : C}
    [IsIso (τ.app K)] (hK : ∀ f g : K ⟶ K, f ≫ g = g ≫ f) (v : K ⟶ K) (x : K ⟶ N)
    [IsIso (A.map (v ≫ x))] : IsIso (A.map x) := by
  let s : A.obj K ⟶ A.obj K := A.map x ≫ inv (A.map (v ≫ x))
  let e : K ⟶ K := inv (τ.app K) ≫ s ≫ τ.app K
  have he : A.map e = s := by
    rw [← cancel_mono (τ.app K)]
    exact (τ.naturality e).trans (IsIso.hom_inv_id_assoc ..)
  have h₁ : A.map (v ≫ e) = 𝟙 _ := by
    rw [A.map_comp, he, ← Category.assoc, ← A.map_comp, IsIso.hom_inv_id]
  have h₂ : v ≫ e = 𝟙 K := (cancel_epi (τ.app K)).1 ((τ.naturality (v ≫ e)).symm.trans
    ((congrArg (· ≫ _) h₁).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))
  have : IsIso v := ⟨e, h₂, (hK e v).trans h₂⟩
  exact IsIso.of_isIso_fac_left (A.map_comp v x).symm

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} {θ : Aut M}
  {Z : Set (SemiInvariant S)}

/-- Two sections of a sheaf are equal, if they are equal near every point. -/
theorem section_ext_of_isEtale {X : Charts.WeilSheaf S F R} {p : Chart S F}
    {x y : X.obj.obj (.op p)} (h : ∀ P : PrimeSpectrum p.ring, ∃ (q : Chart S F) (a : q ⟶ p),
      Chart.IsEtale a ∧ P ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧
        X.obj.map a.op x = X.obj.map a.op y) : x = y := by
  let T : Sieve p :=
    { arrows := fun q a ↦ X.obj.map a.op x = X.obj.map a.op y
      downward_closed := fun {q q'} a h b ↦ by
        simp only [op_comp, X.obj.map_comp, ConcreteCategory.comp_apply, h] }
  refine section_ext X (T := T) (fun P ↦ ?_) fun _ _ h ↦ h
  obtain ⟨q, a, ha, hP, h⟩ := h P
  exact ⟨q, a, h, ha, hP⟩

/-- If the values are cyclic modules, the endomorphisms of the sheaf of the locally constant
functions on a closed substack commute. -/
theorem comp_comm_of_span_eq_top (hM : ∀ n, ∃ e : M.obj n, Submodule.span R {e} = ⊤)
    (f g : locallyConstantSheaf F M θ Z ⟶ locallyConstantSheaf F M θ Z) : f ≫ g = g ≫ f := by
  let X := locallyConstantSheaf F M θ Z
  let G {p : Chart S F} (t : X.obj.obj (.op p)) : Prop := ∃ e : M.obj (.op p.level),
    Submodule.span R {e} = ⊤ ∧ t = (.const (p.locus Z) e : LocallyConstant _ (M.obj (.op p.level)))
  have hG {p q : Chart S F} {a : q ⟶ p} (ha : Chart.IsEtale a) {t : X.obj.obj (.op p)} (ht : G t) :
      G (X.obj.map a.op t) := by
    obtain ⟨e, he, rfl⟩ := ht
    refine ⟨valueMap M θ a e, ?_, rfl⟩
    rw [← Set.image_singleton]
    refine (Submodule.map_span (valueMap M θ a).hom {e}).symm.trans ?_
    rw [he, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (ha.bijective_valueMap M θ).2
  have key {p : Chart S F} {t : X.obj.obj (.op p)} (ht : G t) (s : X.obj.obj (.op p))
      (P : PrimeSpectrum p.ring) : ∃ (q : Chart S F) (a : q ⟶ p), Chart.IsEtale a ∧
        P ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧
          ∃ c : R, X.obj.map a.op s = c • X.obj.map a.op t := by
    classical
    obtain ⟨e, he, rfl⟩ := ht
    let s' : LocallyConstant (p.locus Z) (M.obj (.op p.level)) := s
    let m : M.obj (.op p.level) := if h : P ∈ p.locus Z then s' ⟨P, h⟩ else 0
    obtain ⟨q, a, ha, hP, h⟩ := exists_map_eq_const M θ s' (P := P) (m := m)
      fun h ↦ by simp only [m, dif_pos h]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (he.ge (Submodule.mem_top (x := m)))
    refine ⟨q, a, ha, hP, c, h.trans ?_⟩
    rw [← hc, map_smul]
    rfl
  have nat (f : X ⟶ X) {p q : Chart S F} (a : q ⟶ p) (s : X.obj.obj (.op p)) :
      X.obj.map a.op (f.hom.app (.op p) s) = f.hom.app (.op q) (X.obj.map a.op s) :=
    (ConcreteCategory.congr_hom (f.hom.naturality a.op) s).symm
  have h₁ {p : Chart S F} {t : X.obj.obj (.op p)} (ht : G t) (f g : X ⟶ X) {c : R}
      (hf : f.hom.app (.op p) t = c • t) :
      g.hom.app (.op p) (f.hom.app (.op p) t) = f.hom.app (.op p) (g.hom.app (.op p) t) := by
    refine section_ext_of_isEtale (X := X) fun P ↦ ?_
    obtain ⟨q, a, ha, hP, d, hd⟩ := key ht (g.hom.app (.op p) t) P
    refine ⟨q, a, ha, hP, ?_⟩
    rw [hf, nat, nat, hd, map_smul, map_smul, map_smul, ← nat, ← nat, hd, hf, map_smul, smul_comm]
  have h₂ {p : Chart S F} {t : X.obj.obj (.op p)} (ht : G t) :
      g.hom.app (.op p) (f.hom.app (.op p) t) = f.hom.app (.op p) (g.hom.app (.op p) t) := by
    refine section_ext_of_isEtale (X := X) fun P ↦ ?_
    obtain ⟨q, a, ha, hP, c, hc⟩ := key ht (f.hom.app (.op p) t) P
    refine ⟨q, a, ha, hP, ?_⟩
    rw [nat] at hc
    rw [nat, nat, nat, nat]
    exact h₁ (hG ha ht) f g hc
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ section_ext_of_isEtale (X := X) fun P ↦ ?_)))
  obtain ⟨e, he⟩ := hM (.op p.unop.level)
  have ht : G (p := p.unop) (.const (p.unop.locus Z) e :
    LocallyConstant _ (M.obj (.op p.unop.level))) := ⟨e, he, rfl⟩
  obtain ⟨q, a, ha, hP, c, hc⟩ := key ht s P
  refine ⟨q, a, ha, hP, ?_⟩
  change X.obj.map a.op (g.hom.app (.op p.unop) (f.hom.app (.op p.unop) s)) =
    X.obj.map a.op (f.hom.app (.op p.unop) (g.hom.app (.op p.unop) s))
  rw [nat, nat, nat, nat, hc, map_smul, map_smul, map_smul, map_smul, h₂ (hG ha ht)]

/-- The endomorphisms of the constant sheaf on a closed substack commute. -/
theorem comp_comm_constantSheaf {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {b : ℤ}
    (f g : Charts.constantSheaf F ℓ Z b ⟶ Charts.constantSheaf F ℓ Z b) : f ≫ g = g ≫ f :=
  comp_comm_of_span_eq_top (fun n ↦ ⟨Submodule.Quotient.mk (1 : ℤ_[ℓ]), by
    refine (Submodule.eq_top_iff').2 fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine Submodule.mem_span_singleton.2 ⟨x, ?_⟩
    exact (Submodule.Quotient.mk_smul _ _ _).symm.trans (congrArg _ (mul_one x))⟩) f g

end FurtherNotions.WebsterWilliamson
