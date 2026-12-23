/-
Bends between the sides of a based manifold, in readings of objects.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ReadBends
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Steps.Proofs.DiagramReading

/-!
# Bends in readings of objects

Let the objects at some vertices of a based manifold be read through their diagrams. A map that
belongs to a stabilisation in the ball of a bend, between maps of diffeomorphisms, is then the
isomorphism of a bend on the based surfaces which are the boundaries of the two sides. The bend is
along the new lower circle with the new upper circle as a dual one, and these circles bound discs in
the ball.

## Main definitions

* `FurtherProofs.IntegralNaturality.IsBendMap`: maps that belong to a bend.

## Main results

* `FurtherProofs.IntegralNaturality.IsBendMap.exists_bend`: they are bends of based surfaces.
-/

noncomputable section

open CategoryTheory Set Metric Topology Canon FloerAnalysis HeegaardFloer
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.FloerNaturality.BasedSurface
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.IntegralNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A bend between two readings, as a composite. -/
private theorem comp_eq_of_readings {C : Type*} [Category C] {A A' B B' Y Y' W Z : C} {i : A ⟶ A'}
    {m : A' ⟶ B} {c : B ⟶ B'} {v : B' ⟶ Z} {u : A ⟶ Y} {p : A' ⟶ Y} {q : B ⟶ Z} {q' : B ⟶ W}
    {b : Y ⟶ Y'} {b' : Y' ⟶ W} {e : W ⟶ Z} (h₁ : c ≫ v = q) (h₂ : m ≫ q' = p ≫ b ≫ b')
    (h₃ : i ≫ p = u) (h₄ : q' ≫ e = q) : (i ≫ m ≫ c) ≫ v = u ≫ b ≫ b' ≫ e := by
  rw [Category.assoc, Category.assoc, h₁, ← h₄, ← Category.assoc m, h₂, ← h₃]
  simp only [Category.assoc]

variable {C : Type u} [Category.{v} C] {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {M : ModelTheory bodyPairs C}

/-- A map between the objects at two vertices that belongs to a stabilisation in the set `B`: a map
of a diffeomorphism, that of a stabilisation placed in the image of `B`, and a map of a
diffeomorphism which is inverse to the first one off `B`. -/
inductive IsBendMap {a b : FloerVertex X f s} {A A' : C} (R : DiagramReading M s a.diagram A)
    (R' : DiagramReading M s b.diagram A') (B : Set X.carrier) : (A ⟶ A') → Prop
  | intro {n n' : FloerVertex X f s} {N N' : C} {Q : DiagramReading M s n.diagram N}
    {Q' : DiagramReading M s n'.diagram N'} {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
    {J' : n'.diagram.StructurePath} {α δ : BasedDiffeomorphism X X} {i : A ⟶ N} {m : N ⟶ N'}
    {c : N' ⟶ A'} (hα : α.PushesForward s s) (hδ : δ.PushesForward s s)
    (hp : IsPlacedIn (α.toDiffeomorph '' B) K ε n'.diagram J') (ha : a.side.image α = n.side)
    (hb : n'.side.image δ = b.side) (hr : ∀ x ∉ B, ∀ᶠ y in 𝓝 x, δ (α y) = y)
    (hi : R.IsAlong Q α i) (hm : ∀ (hε : ε ∈ Ioo (0 : ℝ) (1 / 4))
      (h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ n'.diagram.Surface), K.IsPlacedBy ⟨ε, hε⟩ n'.diagram J' h →
        Q.IsStabilisation Q' K ⟨ε, hε⟩ h m) (hc : Q'.IsAlong R' δ c) : IsBendMap R R' B (i ≫ m ≫ c)

/-- **Bends**, on the based surfaces of the sides. -/
theorem IsBendMap.exists_bend {a b : FloerVertex X f s} {A B : C}
    {Ra : DiagramReading M s a.diagram A} {Rb : DiagramReading M s b.diagram B}
    (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
    (u : VertexReading a) (v : VertexReading b) {ψ : OpenPartialHomeomorph X.carrier E3}
    (hψ : IsBendIn ψ a.side.carrier b.side.carrier) {φ : A ⟶ B}
    (hφ : IsBendMap Ra Rb (ψ.symm '' closedBall 0 128) φ) :
    ∃ (L : Cut v.surface) (e : L.Dual) (β : Diffeo u.surface L.base)
      (hP : BodyPair.bend L e (BodyPair.move β u.pair) = v.pair),
      BoundsIn v.incl L.curve (closure b.side.carrier ∩ ψ.symm '' closedBall 0 128) ∧
      BoundsIn v.incl e.curve (b.side.carrierᶜ ∩ ψ.symm '' closedBall 0 128) ∧
      (∀ x y, u.incl x = v.incl y → u.incl x ∉ ψ.symm '' closedBall 0 128 →
        β x = L.cap.toFun y) ∧
      φ ≫ Rb.homAll v.isDiagramPair = Ra.homAll u.isDiagramPair ≫
        (M.toBendTheory.map β rfl ≪≫
          M.toBendTheory.bendIso L e (M.toBendTheory.move β u.pair) ≪≫
            eqToIso (congrArg M.toBendTheory.obj hP)).hom := by
  obtain @⟨n, n', N, N', R, R', K, ε, J', α, δ, i, m, c, hα, hδ, hp, hna, hnb, hr, hi, hm, hc⟩ := hφ
  obtain ⟨hg, hε, h, hp, χ, hχ, hχB⟩ := hp
  -- the old diagram on the based surface of the old side
  have hlU : (a.push α hα).diagram.lowerBody = n.diagram.lowerBody :=
    lowerBody_eq_of_side_eq ((side_push _ _ _).trans hna)
  obtain ⟨d, hd⟩ : ∃ d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ u.surface,
      n.diagram.inclusion ∘ d.symm = α ∘ u.incl :=
    (u.isDiagramPair.carried hα).exists_reading hlU.symm
  have hdP : IsDiagramPair s n.diagram d u.pair :=
    (u.isDiagramPair.carried hα).of_lowerBody_eq (hne (a.push α hα)) hlU.symm
      (n.inclusion_basepoint.trans (a.push α hα).inclusion_basepoint.symm) hd
  -- the new diagram on the based surface of the new side
  have hlV : (n'.push δ hδ).diagram.lowerBody = b.diagram.lowerBody :=
    lowerBody_eq_of_side_eq ((side_push _ _ _).trans hnb)
  obtain ⟨d', hd'⟩ : ∃ d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ v.surface, δ ∘
    n'.diagram.inclusion ∘ d'.symm = v.incl := v.isDiagramPair.exists_reading hlV
  have hdV : IsDiagramPair s (n'.push δ hδ).diagram d' v.pair :=
    v.isDiagramPair.of_lowerBody_eq (hne _) hlV
      ((n'.push δ hδ).inclusion_basepoint.trans b.inclusion_basepoint.symm) hd'
  obtain ⟨P', hdP'⟩ := exists_isDiagramPair (D := n'.diagram) (d := d') (s := s) (by omega)
    hdV.isReadOn (hne n')
  have e' := (hdP'.carried hδ).unique hdV (hne (n'.push δ hδ))
  subst e'
  -- the cut
  obtain ⟨L, e, β, hL, he, hβ⟩ := exists_placedCut hp hdP.isReadOn hdP'.isReadOn
  have hr' : ∀ c : Circle → K.Torus, (fun t => d' (h (K.newPart ⟨ε, hε⟩ (c t)))) '' univ =
      d' '' (h '' (K.newPart ⟨ε, hε⟩ '' range c)) := fun c => by
    rw [← range_comp, ← range_comp, ← range_comp, image_univ]
    rfl
  rw [hr'] at hL he
  have hbend := hdP.bend hp hdP'.isReadOn hL he hβ
  have hP := hbend.unique hdP' (hne n')
  -- the circles bound discs in the ball
  have hi' : ∀ x, v.incl (d' x) = (n'.push δ hδ).diagram.inclusion x := fun x => by
    rw [← hd']
    exact congrArg (δ ∘ n'.diagram.inclusion) (d'.symm_apply_apply x)
  have hδB : ∀ x ∈ α.toDiffeomorph '' (ψ.symm '' closedBall 0 128),
      δ x ∈ ψ.symm '' closedBall 0 128 := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra h1
    have h2 := α.toDiffeomorph.injective (δ.toDiffeomorph.injective (hr _ h1).self_of_nhds)
    exact h1 (h2.symm ▸ hx)
  have hball : ∀ y ∈ range K.lowerCircle ∪ range K.upperCircle,
      v.incl (d' (h (K.newPart ⟨ε, hε⟩ y))) ∈ ψ.symm '' closedBall 0 128 := fun y hy => by
    rw [hi']
    refine hδB _ (hχB (hχ.mem_ball _ ?_))
    rintro ⟨x, hx, hxy⟩
    exact oldPart_ne_newPart hx hy hxy
  obtain ⟨-, -, -, hlow, hupp, -, -, -, -, -, hold, -⟩ := id hp
  have hside : (n'.push δ hδ).side = b.side := (side_push _ _ _).trans hnb
  refine ⟨L, e, β, hP, (BoundsIn.inter_ball hψ fun t => ?_).1 ?_,
    (BoundsIn.inter_ball hψ fun t => ?_).2 ?_, fun x y hxy hx => ?_, ?_⟩
  · obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ht⟩ := hL.le (mem_range_self t)
    exact ht ▸ hball y (.inl hy)
  · obtain ⟨k, hk⟩ : h ∘ K.newPart ⟨ε, hε⟩ '' range K.lowerCircle ∈
      range (range ∘ n'.diagram.lower) := hlow ▸ mem_insert _ _
    have h1 := boundsIn_lower (D := (n'.push δ hδ).diagram) hi' (γ := L.curve) (k := k) (by
      rw [hL, ← image_comp h, ← hk]
      rfl)
    rwa [← closure_side, hside] at h1
  · obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ht⟩ := he.le (mem_range_self t)
    exact ht ▸ hball y (.inr hy)
  · obtain ⟨k, hk⟩ : h ∘ K.newPart ⟨ε, hε⟩ '' range K.upperCircle ∈
      range (range ∘ n'.diagram.upper) := hupp ▸ mem_insert _ _
    have h1 := boundsIn_upper (D := (n'.push δ hδ).diagram) hi' (γ := e.curve) (k := k) (by
      rw [he, ← image_comp h, ← hk]
      rfl)
    rwa [← compl_side, hside] at h1
  · have hux : n.diagram.inclusion (d.symm x) = α (u.incl x) := congrFun hd x
    have hvy : δ (n'.diagram.inclusion (d'.symm y)) = v.incl y := congrFun hd' y
    have hx₀ : d.symm x ∉ K.chart.symm '' closedBall 0 1 := fun h1 =>
      hx (α.toDiffeomorph.injective.mem_set_image.1 (hχB (hχ.inter_eq.symm.le ⟨_, h1, hux⟩).1))
    have h1 : n'.diagram.inclusion (d'.symm y) = α (u.incl x) := δ.toDiffeomorph.injective
      (hvy.trans (hxy.symm.trans (hr _ hx).self_of_nhds.symm))
    have h2 : h (K.oldPart ⟨ε, hε⟩ (d.symm x)) = d'.symm y :=
      n'.diagram.isDiagram.complexStructure.isEmbedding.injective
        ((hold _ hx₀).trans (hux.trans h1.symm))
    have h3 := hβ _ hx₀
    rwa [h2, d.apply_symm_apply, d'.apply_symm_apply] at h3
  · have h1 := hc.comp_homAll hdP' v.isDiagramPair hd'.symm
    have h2 := DiagramReading.IsStabilisation.comp_homAll (hm hε h hp) hdP hbend hL he hβ
    have h3 := hi.comp_homAll u.isDiagramPair hdP hd
    have h4 : ∀ {P : BodyPair v.surface} (e : P = v.pair) (k : IsDiagramPair s n'.diagram d' P),
        R'.homAll k ≫ (eqToIso (congrArg M.toBendTheory.obj e)).hom = R'.homAll hdP' := by
      rintro _ rfl k
      exact Category.comp_id _
    exact comp_eq_of_readings h1 h2 h3 (h4 hP hbend)

end FurtherProofs.IntegralNaturality

end
