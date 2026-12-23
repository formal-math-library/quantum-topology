import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.LanglandsStatement.RootedGlobalChain

/-!
# Roots on a chain covered by two parts

Let a chain map along isomorphisms of algebras to two chains with roots, compatibly over a third
one, so that every cut is the lift of one cut of either part at most and the two parts share only
the cuts of the third.  Then the chain has roots with maps to the parts that agree over the third:
at each cut the root is that of a part there.

## Main results

* `LanglandsTheory.SegalSquare.exists_rooted_of_parts`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

section Points

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k} {L : StackLine Z}

/-- A morphism of square roots over an isomorphism of algebras is an isomorphism. -/
theorem isIso_of_isIso_algebra {S T : SquareRootPoint L} (m : S ⟶ T)
    (h : IsIso (Z.p.map (SquareRootPoint.Hom.point m))) : IsIso m := by
  have := SquareRootPoint.isStronglyCocartesian m
  have : IsIso ((SquareRootPoint.base L).map m) := h
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (SquareRootPoint.base L)
    ((SquareRootPoint.base L).map m) m

/-- A square root pulls back along an isomorphism of points. -/
theorem exists_root_pullback (S : SquareRootPoint L) {b : Z.obj} (γ : b ⟶ S.point) [IsIso γ] :
    ∃ (N : ModuleCat.{u} (Z.p.obj b)) (hN : Module.Invertible (Z.p.obj b) N)
      (sq : N →ₗ[Z.p.obj b] N →ₗ[Z.p.obj b] L.module b)
      (hs : Function.Surjective (TensorProduct.lift sq)),
      ∃ r : (⟨b, N, hN, sq, hs⟩ : SquareRootPoint L) ⟶ S, r.point = γ := by
  obtain ⟨N, hN, sq, hs, m, hm⟩ := exists_squareRootPoint_push S (inv γ)
  refine ⟨N, hN, sq, hs, ?_⟩
  have := isIso_of_isIso_algebra m (by rw [hm]; infer_instance)
  refine ⟨inv m, ?_⟩
  have h := congrArg SquareRootPoint.Hom.point (IsIso.hom_inv_id m)
  rw [SquareRootPoint.comp_point, SquareRootPoint.id_point, hm] at h
  exact ((cancel_epi (inv γ)).1 (h.trans (IsIso.inv_hom_id γ).symm) :)

/-- The point of a composite with an inverse. -/
theorem comp_inv_point {S T U : SquareRootPoint L} (x : S ⟶ T) (w : U ⟶ T) [IsIso w]
    {a : S.point ⟶ U.point} (h : x.point = a ≫ w.point) : (x ≫ inv w).point = a := by
  rw [SquareRootPoint.comp_point, h, Category.assoc, ← SquareRootPoint.comp_point,
    IsIso.hom_inv_id, SquareRootPoint.id_point, Category.comp_id]

end Points

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- Equal morphisms of chains have equal maps of bundles at cuts. -/
theorem cutMap_congr_hom {A B : GlobalChain.{u, w} X G} {f g : GlobalChain.Hom A B} (e : f = g)
    {D : GlobalCut A.operation} {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation)
    (h' : D.1 ≤ c.1.lift g.operation) : GlobalChain.cutMap f h = GlobalChain.cutMap g h' := by
  subst e
  rfl

/-- A map of bundles at cuts over an isomorphism of algebras is an isomorphism. -/
theorem isIso_cutMap_of_isIso_map {A B : GlobalChain.{u, w} X G} (f : GlobalChain.Hom A B)
    [IsIso f.map] {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (h : D.1 ≤ c.1.lift f.operation) : IsIso (GlobalChain.cutMap f h) := by
  have := BunPoint.isStronglyCocartesian (GlobalChain.cutMap f h)
  have : IsIso ((BunPoint.toAlgebra X G).map (GlobalChain.cutMap f h)) :=
    inferInstanceAs (IsIso f.map)
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunPoint.toAlgebra X G)
    ((BunPoint.toAlgebra X G).map (GlobalChain.cutMap f h)) (GlobalChain.cutMap f h)

variable {L : StackLine (bunStack X G)} {P Q E : RootedGlobalChain.{u, w} L}
  (pE : RootedGlobalChain.Hom P E) (qE : RootedGlobalChain.Hom Q E)
  [IsIso qE.chain.map] {C : GlobalChain.{u, w} X G}
  (u₀ : GlobalChain.Hom C P.chain) (v₀ : GlobalChain.Hom C Q.chain)
  [IsIso u₀.map] [IsIso v₀.map]
  (sq : GlobalChain.Hom.comp u₀ pE.chain = GlobalChain.Hom.comp v₀ qE.chain)
  (hcover : ∀ c : GlobalCut C.operation, (∃ p, c = GlobalCut.lift u₀.operation p) ∨
    ∃ d, c = GlobalCut.lift v₀.operation d)
  (hu : Function.Injective (GlobalCut.lift u₀.operation))
  (hv : Function.Injective (GlobalCut.lift v₀.operation))
  (hqE : Function.Injective (GlobalCut.lift qE.chain.operation))
  (hmeet : ∀ p d, GlobalCut.lift u₀.operation p = GlobalCut.lift v₀.operation d →
    ∃ e, GlobalCut.lift pE.chain.operation e = p ∧ GlobalCut.lift qE.chain.operation e = d)

include sq hcover hu hv hqE hmeet in
/-- A root at a cut with maps to those of the parts that agree over the third part. -/
theorem exists_partRoot (c : GlobalCut C.operation) :
    ∃ (N : ModuleCat.{u} ((bunStack X G).p.obj (C.cutBundle c.1 c.2)))
      (hN : Module.Invertible _ N)
      (s : N →ₗ[_] N →ₗ[_] L.module (C.cutBundle c.1 c.2))
      (hs : Function.Surjective (TensorProduct.lift s))
      (r : ∀ p, c = GlobalCut.lift u₀.operation p →
        ((⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ P.rootPoint p))
      (r' : ∀ d, c = GlobalCut.lift v₀.operation d →
        ((⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ Q.rootPoint d)),
      (∀ p e, (r p e).point = GlobalChain.cutMap u₀ (congrArg Subtype.val e).le) ∧
      (∀ d e, (r' d e).point = GlobalChain.cutMap v₀ (congrArg Subtype.val e).le) ∧
      ∀ p d e e' em (h₁ : p = GlobalCut.lift pE.chain.operation em)
        (h₂ : d = GlobalCut.lift qE.chain.operation em),
        r p e ≫ pE.root h₁ = r' d e' ≫ qE.root h₂ := by
  by_cases hP : ∃ p, c = GlobalCut.lift u₀.operation p
  · obtain ⟨p₀, rfl⟩ := hP
    have := isIso_cutMap_of_isIso_map u₀ (le_refl (p₀.1.lift u₀.operation))
      (D := GlobalCut.lift u₀.operation p₀) (c := p₀)
    obtain ⟨N, hN, s, hs, r₀, hr₀⟩ := exists_root_pullback (P.rootPoint p₀)
      (GlobalChain.cutMap u₀ (le_refl (p₀.1.lift u₀.operation))
        (D := GlobalCut.lift u₀.operation p₀) (c := p₀))
    have hA : ∀ p (e : GlobalCut.lift u₀.operation p₀ = GlobalCut.lift u₀.operation p),
        ∃ r : (⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ P.rootPoint p,
          r.point = GlobalChain.cutMap u₀ (congrArg Subtype.val e).le ∧
          ∀ em (h₁ : p = GlobalCut.lift pE.chain.operation em)
            (h₀ : p₀ = GlobalCut.lift pE.chain.operation em),
            r ≫ pE.root h₁ = r₀ ≫ pE.root h₀ := fun p e => by
      obtain rfl := hu e
      exact ⟨r₀, hr₀, fun _ _ _ => rfl⟩
    have hB : ∀ d (e : GlobalCut.lift u₀.operation p₀ = GlobalCut.lift v₀.operation d),
        ∃ r' : (⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ Q.rootPoint d,
          r'.point = GlobalChain.cutMap v₀ (congrArg Subtype.val e).le ∧
          ∀ em (h₂ : d = GlobalCut.lift qE.chain.operation em)
            (h₀ : p₀ = GlobalCut.lift pE.chain.operation em),
            r' ≫ qE.root h₂ = r₀ ≫ pE.root h₀ := fun d e => by
      obtain ⟨em, he₁, he₂⟩ := hmeet p₀ d e
      have hw : IsIso (qE.root he₂.symm) := isIso_of_isIso_algebra _ (by
        rw [qE.root_point]
        exact inferInstanceAs (IsIso qE.chain.map))
      have hD : (GlobalCut.lift u₀.operation p₀).1 ≤
          em.1.lift (GlobalChain.Hom.comp u₀ pE.chain).operation :=
        ((em.1.lift_comp u₀.operation pE.chain.operation).trans (congrArg
          (fun q : GlobalCut P.chain.operation => q.1.lift u₀.operation) he₁)).ge
      have hD' : (GlobalCut.lift u₀.operation p₀).1 ≤
          em.1.lift (GlobalChain.Hom.comp v₀ qE.chain).operation :=
        sq ▸ hD
      refine ⟨(r₀ ≫ pE.root he₁.symm) ≫ inv (qE.root he₂.symm),
        comp_inv_point _ _ ?_, fun em' h₂ h₀ => ?_⟩
      · rw [SquareRootPoint.comp_point, hr₀, pE.root_point, qE.root_point]
        exact (GlobalChain.cutMap_comp u₀ pE.chain hD _ _).symm.trans
          ((cutMap_congr_hom sq hD hD').trans (GlobalChain.cutMap_comp v₀ qE.chain hD' _ _))
      · obtain rfl : em = em' := hqE (he₂.trans h₂)
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    choose r hr hrc using hA
    choose r' hr' hrc' using hB
    exact ⟨N, hN, s, hs, r, r', hr, hr', fun p d e e' em h₁ h₂ =>
      (hrc p e em h₁ ((hu e).trans h₁)).trans (hrc' d e' em h₂ ((hu e).trans h₁)).symm⟩
  · obtain ⟨d₀, rfl⟩ := (hcover c).resolve_left hP
    have := isIso_cutMap_of_isIso_map v₀ (le_refl (d₀.1.lift v₀.operation))
      (D := GlobalCut.lift v₀.operation d₀) (c := d₀)
    obtain ⟨N, hN, s, hs, r₀, hr₀⟩ := exists_root_pullback (Q.rootPoint d₀)
      (GlobalChain.cutMap v₀ (le_refl (d₀.1.lift v₀.operation))
        (D := GlobalCut.lift v₀.operation d₀) (c := d₀))
    have hB : ∀ d (e : GlobalCut.lift v₀.operation d₀ = GlobalCut.lift v₀.operation d),
        ∃ r' : (⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ Q.rootPoint d,
          r'.point = GlobalChain.cutMap v₀ (congrArg Subtype.val e).le := fun d e => by
      obtain rfl := hv e
      exact ⟨r₀, hr₀⟩
    choose r' hr' using hB
    exact ⟨N, hN, s, hs, fun p e => absurd ⟨p, e⟩ hP, r', fun p e => absurd ⟨p, e⟩ hP, hr',
      fun p _ e => absurd ⟨p, e⟩ hP⟩

include sq hcover hu hv hqE hmeet in
/-- **A chain covered by two chains with roots has roots with maps to both.** -/
theorem exists_rooted_of_parts :
    ∃ (N : ∀ c : GlobalCut C.operation,
        ModuleCat.{u} ((bunStack X G).p.obj (C.cutBundle c.1 c.2)))
      (hN : ∀ c, Module.Invertible _ (N c))
      (s : ∀ c, N c →ₗ[_] N c →ₗ[_] L.module (C.cutBundle c.1 c.2))
      (hs : ∀ c, Function.Surjective (TensorProduct.lift (s c)))
      (u : RootedGlobalChain.Hom (⟨C, N, hN, s, hs⟩ : RootedGlobalChain.{u, w} L) P)
      (v : RootedGlobalChain.Hom (⟨C, N, hN, s, hs⟩ : RootedGlobalChain.{u, w} L) Q),
      u.chain = u₀ ∧ v.chain = v₀ ∧
        RootedGlobalChain.Hom.comp u pE = RootedGlobalChain.Hom.comp v qE := by
  choose N hN s hs r r' hr hr' hc using
    exists_partRoot pE qE u₀ v₀ sq hcover hu hv hqE hmeet
  refine ⟨N, hN, s, hs, ⟨u₀, fun {D p} h => r D p h, fun {D p} h => hr D p h⟩,
    ⟨v₀, fun {D d} h => r' D d h, fun {D d} h => hr' D d h⟩, rfl, rfl,
    RootedGlobalChain.Hom.ext' sq fun {D e} h h' => ?_⟩
  exact congrArg SquareRootPoint.Hom.root (hc D _ _ _ _ e rfl rfl)

end LanglandsTheory.SegalSquare

end
