/-
Bends between the sides of a based manifold, on the based surfaces of their boundaries.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.BendBounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.MovedPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ReadComplexes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.StabilisedPairs

/-!
# Bends in readings of the Floer complexes

The isomorphism of a bend of the Floer complexes is that of a stabilisation in the ball of the bend.
On the based surfaces which are the boundaries of the two sides it is the bend along the new lower
circle with the new upper circle as a dual one, and these circles bound discs in the ball.

## Main definitions

* `FurtherProofs.FloerNaturality.VertexReading`: a vertex, read on a based surface.

## Main results

* `FurtherProofs.FloerNaturality.exists_placedHandle`: the circles of a stabilisation.
* `FurtherProofs.FloerNaturality.exists_bend`: bends of the Floer complexes.
-/

noncomputable section

open CategoryTheory Set Metric Topology Canon FloerAnalysis HeegaardFloer
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- A vertex, read on a based surface, with its pair of handlebodies. -/
structure VertexReading (n : FloerVertex X f s) where
  /-- The based surface. -/
  surface : BasedSurface
  /-- The surface of the diagram, read on the based surface. -/
  chart : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ surface
  /-- The pair of handlebodies. -/
  pair : BodyPair surface
  isDiagramPair : IsDiagramPair s n.diagram chart pair

/-- Vertices can be read. -/
theorem nonempty_vertexReading {n : FloerVertex X f s} (hg : 0 < n.diagram.genus)
    (hs : (n.diagram.spinGenerators s).Nonempty) : Nonempty (VertexReading n) := by
  have h := FloerTheory.GradingDefect.isOfType_surface n.diagram
  have := h.connectedSpace
  have := h.compactSpace
  obtain ⟨F, d, hd⟩ := BasedSurface.exists_isReadOn n.diagram.basepoint
  obtain ⟨P, hP⟩ := exists_isDiagramPair hg hd hs
  exact ⟨⟨F, d, P, hP⟩⟩

namespace VertexReading

variable {n : FloerVertex X f s} (r : VertexReading n)

/-- The inclusion of the based surface in the manifold. -/
def incl : C(r.surface, X.carrier) :=
  ⟨n.diagram.inclusion ∘ r.chart.symm,
    n.diagram.isDiagram.complexStructure.isEmbedding.continuous.comp r.chart.symm.continuous⟩

/-- The inclusion on the surface of the diagram. -/
theorem incl_chart (x : n.diagram.Surface) : r.incl (r.chart x) = n.diagram.inclusion x :=
  congrArg n.diagram.inclusion (r.chart.symm_apply_apply x)

/-- The based surface is embedded. -/
theorem isSmoothEmbedding_incl : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ r.incl :=
  have hc := n.diagram.isDiagram.complexStructure
  have := SmoothEmbedding.isManifold_real n.diagram.Surface
  have := (FloerTheory.GradingDefect.isOfType_surface n.diagram).compactSpace
  isSmoothEmbedding_comp_diffeomorph (Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    hc.contMDiff hc.isEmbedding.injective hc.injective_mfderiv) r.chart.symm

/-- The based surface is the boundary of the side. -/
theorem range_incl : range r.incl = frontier n.side.carrier :=
  (r.chart.symm.toHomeomorph.surjective.range_comp _).trans (range_inclusion_eq_frontier n)

/-- The basepoints agree. -/
theorem incl_point : r.incl r.surface.point = X.basepoint := by
  rw [← r.isDiagramPair.isReadOn.map_point, incl_chart]
  exact n.inclusion_basepoint

end VertexReading

/-- The upper handlebody of a vertex is the complement of its side. -/
theorem compl_side (n : FloerVertex X f s) : n.side.carrierᶜ = n.diagram.upperBody :=
  compl_eq_comm.1
    (MOV.interior_fst_eq n.diagram.isDiagram.complexStructure.isHeegaardSplitting).symm

/-- The loops that die in equal sets. -/
theorem dyingLoops_congr {F : BasedSurface} {Y : Type*} [TopologicalSpace Y] {i : C(F, Y)}
    {A B : Set Y} (h : A = B) (hA : ∀ x, i x ∈ A) (hB : ∀ x, i x ∈ B) :
    dyingLoops i hA = dyingLoops i hB := by
  subst h
  rfl

namespace VertexReading

variable {n : FloerVertex X f s} (r : VertexReading n)

/-- The first handlebody consists of the loops that die in the side. -/
theorem lower_pair (h : ∀ x, r.incl x ∈ closure n.side.carrier) :
    r.pair.lower = dyingLoops r.incl h :=
  (r.isDiagramPair.lower_eq r.incl_chart fun x => closure_side n ▸ h x).trans
    (dyingLoops_congr (closure_side n).symm _ _)

/-- The second handlebody consists of the loops that die outside the side. -/
theorem upper_pair (h : ∀ x, r.incl x ∈ n.side.carrierᶜ) :
    r.pair.upper = dyingLoops r.incl h :=
  (r.isDiagramPair.upper_eq r.incl_chart fun x => compl_side n ▸ h x).trans
    (dyingLoops_congr (compl_side n).symm _ _)

end VertexReading

section Composites

variable {C : Type*} [Category C] {A A' B B' Y Y' W Z : C} {m : A' ⟶ B} {p : A' ⟶ Y} {q : B ⟶ Z}

private theorem comp_eq_of_comp_eq {q' : B ⟶ W} {b : Y ⟶ Y'} {b' : Y' ⟶ W} {e : W ⟶ Z}
    (h : m ≫ q' = p ≫ b ≫ b') (h' : q' ≫ e = q) : m ≫ q = p ≫ b ≫ b' ≫ e := by
  rw [← h', reassoc_of% h]

private theorem comp_eq_of_readings {i : A ⟶ A'} {c : B ⟶ B'} {v : B' ⟶ Z} {u : A ⟶ Y} {b : Y ⟶ Z}
    (h₁ : c ≫ v = q) (h₂ : m ≫ q = p ≫ b) (h₃ : i ≫ p = u) : ((i ≫ m) ≫ c) ≫ v = u ≫ b := by
  rw [Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, h₃]

end Composites

/-- **A diagram over the image of a side** is read on the based surface of the image. -/
theorem VertexReading.exists_isDiagramPair {k n : FloerVertex X f s} (v : VertexReading k)
    {δ : BasedDiffeomorphism X X} (hδ : δ.PushesForward s s) (hn : n.side.image δ = k.side)
    (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty) :
    ∃ d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ v.surface,
      IsDiagramPair s n.diagram d v.pair ∧ δ ∘ n.diagram.inclusion ∘ d.symm = v.incl := by
  have hl : (n.push δ hδ).diagram.lowerBody = k.diagram.lowerBody :=
    lowerBody_eq_of_side_eq ((side_push _ _ _).trans hn)
  obtain ⟨d, hd⟩ : ∃ d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ v.surface, δ ∘
    n.diagram.inclusion ∘ d.symm = v.incl := v.isDiagramPair.exists_reading hl
  have hv : IsDiagramPair s (n.push δ hδ).diagram d v.pair :=
    v.isDiagramPair.of_lowerBody_eq (hne _) hl
      ((n.push δ hδ).inclusion_basepoint.trans k.inclusion_basepoint.symm) hd
  obtain ⟨P, hP⟩ := FloerNaturality.exists_isDiagramPair (D := n.diagram) (d := d) (s := s)
    hv.genus_pos hv.isReadOn (hne n)
  exact ⟨d, (hP.carried hδ).unique hv (hne (n.push δ hδ)) ▸ hP, hd⟩

/-- **The circles of a stabilisation** in the ball of a bend, on the boundaries of two sides: the
new side is that of the stabilised diagram up to a diffeomorphism at rest off the ball. -/
theorem exists_placedHandle
    (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
    {k k' n n' : FloerVertex X f s} (u : VertexReading k) (v : VertexReading k')
    {ψ : OpenPartialHomeomorph X.carrier E3} (hψ : IsBendIn ψ k.side.carrier k'.side.carrier)
    {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
    {J' : n'.diagram.StructurePath} {h : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
    (hp : K.IsPlacedBy ε n'.diagram J' h) {c : OpenPartialHomeomorph X.carrier E3}
    (hc : IsPlacementBall K ε h c) (hcB : c.symm '' closedBall 0 1 ⊆ ψ.symm '' closedBall 0 128)
    {δ : BasedDiffeomorphism X X} (hδ : δ.PushesForward s s)
    (hr : ∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, δ y = y) (hnU : n.side = k.side)
    (hnV : n'.side.image δ = k'.side) :
    ∃ (L : Cut v.surface) (e : L.Dual) (β : Diffeo u.surface L.base)
      (d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ u.surface)
      (d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ v.surface),
      BodyPair.bend L e (BodyPair.move β u.pair) = v.pair ∧
      IsDiagramPair s n.diagram d u.pair ∧ IsDiagramPair s n'.diagram d' v.pair ∧
      BoundsIn v.incl L.curve (closure k'.side.carrier ∩ ψ.symm '' closedBall 0 128) ∧
      BoundsIn v.incl e.curve (k'.side.carrierᶜ ∩ ψ.symm '' closedBall 0 128) ∧
      (∀ x y, u.incl x = v.incl y → u.incl x ∉ ψ.symm '' closedBall 0 128 →
        β x = L.cap.toFun y) ∧
      n.diagram.inclusion ∘ d.symm = u.incl ∧ δ ∘ n'.diagram.inclusion ∘ d'.symm = v.incl ∧
      L.curve.range = d' '' (h '' (K.newPart ε '' range K.lowerCircle)) ∧
      e.curve.range = d' '' (h '' (K.newPart ε '' range K.upperCircle)) ∧
      ∀ x ∉ K.chart.symm '' closedBall 0 1,
        β (d x) = L.cap.toFun (d' (h (K.oldPart ε x))) := by
  -- the old diagram on the based surface of the old side
  have hlU : n.diagram.lowerBody = k.diagram.lowerBody := lowerBody_eq_of_side_eq hnU
  obtain ⟨d, hd⟩ := u.isDiagramPair.exists_reading hlU
  have hdP := u.isDiagramPair.of_lowerBody_eq (hne _) hlU
    (n.inclusion_basepoint.trans k.inclusion_basepoint.symm) hd
  -- the new diagram on the based surface of the new side
  obtain ⟨d', hdP', hd'⟩ := v.exists_isDiagramPair hδ hnV hne
  have hlV : (n'.push δ hδ).diagram.lowerBody = k'.diagram.lowerBody :=
    lowerBody_eq_of_side_eq ((side_push _ _ _).trans hnV)
  -- the cut
  obtain ⟨L, e, β, hL, he, hβ⟩ := exists_placedCut hp hdP.isReadOn hdP'.isReadOn
  have hr' : ∀ c : Circle → K.Torus, (fun t => d' (h (K.newPart ε (c t)))) '' univ =
      d' '' (h '' (K.newPart ε '' range c)) := fun c => by
    rw [← range_comp, ← range_comp, ← range_comp, image_univ]
    rfl
  rw [hr'] at hL he
  -- the circles bound discs in the ball
  have hi' : ∀ x, v.incl (d' x) = (n'.push δ hδ).diagram.inclusion x := fun x => by
    rw [← hd']
    exact congrArg (δ ∘ n'.diagram.inclusion) (d'.symm_apply_apply x)
  have hδB : ∀ x ∈ ψ.symm '' closedBall 0 128, δ x ∈ ψ.symm '' closedBall 0 128 := fun x hx => by
    by_contra h1
    exact h1 (by rwa [δ.toDiffeomorph.injective (hr _ h1).self_of_nhds])
  have hball : ∀ y ∈ range K.lowerCircle ∪ range K.upperCircle,
      v.incl (d' (h (K.newPart ε y))) ∈ ψ.symm '' closedBall 0 128 := fun y hy => by
    rw [hi']
    refine hδB _ (hcB (hc.mem_ball _ ?_))
    rintro ⟨x, hx, hxy⟩
    exact oldPart_ne_newPart hx hy hxy
  obtain ⟨-, -, -, hlow, hupp, -, -, -, -, -, hold, -⟩ := id hp
  refine ⟨L, e, β, d, d', (hdP.bend hp hdP'.isReadOn hL he hβ).unique hdP' (hne n'), hdP, hdP',
    (BoundsIn.inter_ball hψ fun t => ?_).1 ?_, (BoundsIn.inter_ball hψ fun t => ?_).2 ?_,
    fun x y hxy hx => ?_, hd, hd', hL, he, hβ⟩
  · obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ht⟩ := hL.le (mem_range_self t)
    exact ht ▸ hball y (.inl hy)
  · obtain ⟨i, hi⟩ : h ∘ K.newPart ε '' range K.lowerCircle ∈
      range (range ∘ n'.diagram.lower) := hlow ▸ mem_insert _ _
    have h1 := boundsIn_lower (D := (n'.push δ hδ).diagram) hi' (γ := L.curve) (k := i) (by
      rw [hL, ← image_comp h, ← hi]
      rfl)
    rwa [hlV, ← closure_side] at h1
  · obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ht⟩ := he.le (mem_range_self t)
    exact ht ▸ hball y (.inr hy)
  · obtain ⟨i, hi⟩ : h ∘ K.newPart ε '' range K.upperCircle ∈
      range (range ∘ n'.diagram.upper) := hupp ▸ mem_insert _ _
    have h1 := boundsIn_upper (D := (n'.push δ hδ).diagram) hi' (γ := e.curve) (k := i) (by
      rw [he, ← image_comp h, ← hi]
      rfl)
    rwa [upperBody_eq_of_lowerBody_eq hlV, ← compl_side] at h1
  · have hux : n.diagram.inclusion (d.symm x) = u.incl x := congrFun hd x
    have hvy : δ (n'.diagram.inclusion (d'.symm y)) = v.incl y := congrFun hd' y
    have hx₀ : d.symm x ∉ K.chart.symm '' closedBall 0 1 := fun h1 =>
      hx (hcB (hc.inter_eq.symm.le ⟨_, h1, hux⟩).1)
    have h1 : n'.diagram.inclusion (d'.symm y) = u.incl x := δ.toDiffeomorph.injective
      (hvy.trans (hxy.symm.trans (hr _ hx).self_of_nhds.symm))
    have h2 : h (K.oldPart ε (d.symm x)) = d'.symm y :=
      n'.diagram.isDiagram.complexStructure.isEmbedding.injective
        ((hold _ hx₀).trans (hux.trans h1.symm))
    have h3 := hβ _ hx₀
    rwa [h2, d.apply_symm_apply, d'.apply_symm_apply] at h3

variable {M : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2))} (R : ComplexReading f s M)
  (hne : ∀ n : FloerVertex X f s, (n.diagram.spinGenerators s).Nonempty)
include hne

/-- **Placed stabilisations are bends** on the based surfaces of the two sides: of a vertex over the
old side, up to a diffeomorphism at rest off the ball. -/
theorem exists_placedBend {k k' n n' : FloerVertex X f s} (u : VertexReading k)
    (v : VertexReading k') {ψ : OpenPartialHomeomorph X.carrier E3}
    (hψ : IsBendIn ψ k.side.carrier k'.side.carrier) {m : vertexComplex n ≅ vertexComplex n'}
    (hm : IsPlacedIso (ψ.symm '' closedBall 0 128) n n' m) {δ : BasedDiffeomorphism X X}
    (hδ : δ.PushesForward s s) (hr : ∀ x ∉ ψ.symm '' closedBall 0 128, ∀ᶠ y in 𝓝 x, δ y = y)
    (hnU : n.side = k.side) (hnV : n'.side.image δ = k'.side) :
    ∃ (L : Cut v.surface) (e : L.Dual) (β : Diffeo u.surface L.base)
      (hP : BodyPair.bend L e (BodyPair.move β u.pair) = v.pair)
      (d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ u.surface)
      (d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ v.surface)
      (hd : IsDiagramPair s n.diagram d u.pair) (hd' : IsDiagramPair s n'.diagram d' v.pair),
      BoundsIn v.incl L.curve (closure k'.side.carrier ∩ ψ.symm '' closedBall 0 128) ∧
      BoundsIn v.incl e.curve (k'.side.carrierᶜ ∩ ψ.symm '' closedBall 0 128) ∧
      (∀ x y, u.incl x = v.incl y → u.incl x ∉ ψ.symm '' closedBall 0 128 →
        β x = L.cap.toFun y) ∧
      n.diagram.inclusion ∘ d.symm = u.incl ∧ δ ∘ n'.diagram.inclusion ∘ d'.symm = v.incl ∧
      m.hom ≫ R.homAll hd' = R.homAll hd ≫ (M.toBendTheory.map β rfl ≪≫
        M.toBendTheory.bendIso L e (M.toBendTheory.move β u.pair) ≪≫
          eqToIso (congrArg M.toBendTheory.obj hP)).hom := by
  obtain ⟨K, ε, J', φ₀, h₀, hsa, hgen, hlong, ⟨hg, hε, h, hp, c, hc, hcB⟩, hφ₀, hm⟩ := hm
  obtain ⟨L, e, β, d, d', hP, hd, hd', hl, hu, ho, hι, hι', hL, he, hβ⟩ :=
    exists_placedHandle hne u v hψ hp hc hcB hδ hr hnU hnV
  refine ⟨L, e, β, hP, d, d', hd, hd', hl, hu, ho, hι, hι', ?_⟩
  have hbend := hd.bend hp hd'.isReadOn hL he hβ
  have h2 := R.stabilisation_homAll hp hg hsa hgen hlong hφ₀ h₀ hd hbend hL he hβ
  have h4 : ∀ {P : BodyPair v.surface} (e : P = _) (k : IsDiagramPair s n'.diagram d' P),
      R.homAll k ≫ (eqToIso (congrArg M.toBendTheory.obj e)).hom = R.homAll hd' := by
    rintro _ rfl k
    exact Category.comp_id _
  exact comp_eq_of_comp_eq (hm ▸ h2) (h4 hP hbend)

/-- **Bends of the Floer complexes**, on the based surfaces of the sides. -/
theorem exists_bend (H : HasSurfaceSystem f s) {U V : BasedSide X}
    (u : VertexReading (vertexOver f s U)) (v : VertexReading (vertexOver f s V))
    {ψ : OpenPartialHomeomorph X.carrier E3} {φ : (complexSteps H).obj U ≅ (complexSteps H).obj V}
    (hψ : IsBendIn ψ U.carrier V.carrier) (hφ : (complexSteps H).IsBend ψ φ) :
    ∃ (L : Cut v.surface) (e : L.Dual) (β : Diffeo u.surface L.base)
      (hP : BodyPair.bend L e (BodyPair.move β u.pair) = v.pair),
      BoundsIn v.incl L.curve (closure V.carrier ∩ ψ.symm '' closedBall 0 128) ∧
      BoundsIn v.incl e.curve (V.carrierᶜ ∩ ψ.symm '' closedBall 0 128) ∧
      (∀ x y, u.incl x = v.incl y → u.incl x ∉ ψ.symm '' closedBall 0 128 →
        β x = L.cap.toFun y) ∧
      φ.hom ≫ R.homAll v.isDiagramPair = R.homAll u.isDiagramPair ≫ (M.toBendTheory.map β rfl ≪≫
        M.toBendTheory.bendIso L e (M.toBendTheory.move β u.pair) ≪≫
          eqToIso (congrArg M.toBendTheory.obj hP)).hom := by
  obtain ⟨n, n', m, δ, hδ, hnU, hnV, hm, -, hr, rfl⟩ := hφ
  have hU := side_vertexOver (f := f) (s := s) U
  have hV := side_vertexOver (f := f) (s := s) V
  obtain ⟨L, e, β, hP, d, d', hd, hd', hL, he, hβ, h₁, h₂, h₃⟩ := exists_placedBend R hne u v
    (by rwa [hU, hV]) hm hδ hr (hnU.trans hU.symm) (hnV.trans hV.symm)
  rw [hV] at hL he
  exact ⟨L, e, β, hP, hL, he, hβ, comp_eq_of_readings
    (R.carry_homAll H hδ (hnV.trans hV.symm) hd' v.isDiagramPair h₂.symm) h₃
    (R.iso_homAll H (hU.trans hnU.symm) u.isDiagramPair hd h₁)⟩

end FurtherProofs.FloerNaturality

end
