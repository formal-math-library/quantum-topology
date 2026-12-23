/-
An annulus glued to a sphere in the spaces of a modular functor.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.ThreeSpheres
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleTensor

/-!
# Annuli do nothing

An annulus glued to a sphere gives a diffeomorphic sphere.  In the spaces of a modular functor a
vector of the annulus, glued in, acts as the map of one diffeomorphism, which is the same for all
labels, up to a factor which depends on the label of the glued point alone.  For this the annulus is
glued in twice: two annuli in a line are one.

## Main results

* `LevelVacua.finrank_twoPoints`: the spaces of an annulus.
* `LevelVacua.exists_annulus_left`: an annulus glued before a sphere.
* `LevelVacua.exists_annulus_right`: an annulus glued after a sphere.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology Set
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace LevelVacua

section Points

variable {S T S' T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points} {c c₂ : _}

/-- The points of a glued surface are the other points of the surface which is glued. -/
theorem exists_equiv_points (G : S.Glueing p q c S') {I : Type*} {s : I → S.points}
    (hs : Function.Injective s) (hr : ∀ x, x ∈ range s ↔ x ≠ p ∧ x ≠ q) :
    ∃ e : I ≃ S'.points, ∀ i, G.collapse (e i) = s i := by
  choose e he _ using fun i => G.existsUnique_collapse_eq (s i) ((hr _).1 ⟨i, rfl⟩).1
    ((hr _).1 ⟨i, rfl⟩).2
  refine ⟨Equiv.ofBijective e ⟨fun i j h => hs (Subtype.ext ?_), fun y => ?_⟩, he⟩
  · rw [← he, ← he, h]
  · obtain ⟨hy, hyS⟩ := (G.mem_points_iff y).1 y.2
    have hm := G.bijOn_collapse.mapsTo hy
    obtain ⟨i, hi⟩ := (hr ⟨G.collapse y, hyS⟩).2 ⟨fun h => hm (Or.inl (congrArg Subtype.val h)),
      fun h => hm (Or.inr (congrArg Subtype.val h))⟩
    refine ⟨i, Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff _).1 (e i).2).1 hy ?_)⟩
    rw [he, hi]

/-- **Spheres are diffeomorphic** with any matching of their points. -/
theorem exists_markedDiffeo_of_equiv (hS : IsSphere S) (hT : IsSphere T) (e : S.points ≃ T.points) :
    ∃ φ : Morphism.MarkedDiffeo S T, ∀ x : S.points, φ.1 x = e x := by
  obtain ⟨f, hf⟩ := exists_hom_of_equiv (X := Labeled.mk S fun _ => ())
    (Y := Labeled.mk T fun _ => ()) hS hT e fun _ => rfl
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  exact ⟨φ, fun x => hf x φ hφ⟩

/-- A glued diffeomorphism lies over the one from which it is glued at the marked points. -/
theorem collapse_apply_of_isGluedMorphism {G : S.Glueing p q c S'} {G₂ : T.Glueing p₂ q₂ c₂ T'}
    {φ : Morphism.MarkedDiffeo S T} {χ : Morphism.MarkedDiffeo S' T'}
    (h : G.IsGluedMorphism G₂ ⟨Quot.mk _ φ, 0⟩ ⟨Quot.mk _ χ, 0⟩) (y : S'.points) :
    G₂.collapse (χ.1 y) = φ.1 (G.collapse y) := by
  obtain ⟨-, u, u', hu, hu', -, -, hoff⟩ := h
  obtain ⟨hy, hyS⟩ := (G.mem_points_iff y).1 y.2
  rw [← (Morphism.mk_eq_mk_iff.1 hu').apply_eq y.2, hoff y hy,
    (Morphism.mk_eq_mk_iff.1 hu).apply_eq hyS]

end Points

variable {Λ : Type} [LabelSet Λ]

section Morphisms

variable {A B Z A' B' Z' : Labeled Λ} {a : A.toMarkedSurface.points}
  {b : B.toMarkedSurface.points} {a' : A'.toMarkedSurface.points} {b' : B'.toMarkedSurface.points}
  {c c' : _}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}
  {G' : (A'.toMarkedSurface.union B'.toMarkedSurface).Glueing (sumInl _ _ a') (sumInr _ _ b') c'
    Z'.toMarkedSurface}
  {α : Morphism.MarkedDiffeo A.toMarkedSurface A'.toMarkedSurface}
  {β : Morphism.MarkedDiffeo B.toMarkedSurface B'.toMarkedSurface}
  {χ : Morphism.MarkedDiffeo Z.toMarkedSurface Z'.toMarkedSurface}

/-- A diffeomorphism glued from those of two morphisms is a morphism, and the embeddings are natural
in it. -/
theorem exists_hom_of_isGluedMorphism [Finite Λ] (V : BordismB.ModularFunctor Λ)
    (h : IsPairLabelling G) (h' : IsPairLabelling G')
    (hχ : G.IsGluedMorphism G' ⟨Quot.mk _ (α.sum β), 0⟩ ⟨Quot.mk _ χ, 0⟩) {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : f.toMorphism = ⟨Quot.mk _ α, 0⟩) (hg : g.toMorphism = ⟨Quot.mk _ β, 0⟩)
    (hA : A'.label a' = A.label a) :
    ∃ k : Z ⟶ Z', k.toMorphism = ⟨Quot.mk _ χ, 0⟩ ∧ ∀ y, V.map k (pairEmbedding V h y) =
      pairEmbedding V h' (TensorProduct.map (V.map f).hom.hom (V.map g).hom.hom y) := by
  have hs : Morphism.sum f.toMorphism g.toMorphism = ⟨Quot.mk _ (α.sum β), 0⟩ := by
    rw [hf, hg]
    rfl
  have hp := preservesLabels_sum f g
  rw [hs] at hp
  refine ⟨⟨⟨Quot.mk _ χ, 0⟩, Morphism.preservesLabels_of_mk χ rfl fun y => ?_⟩, rfl,
    pairEmbedding_natural h h' f g _ hA (hs ▸ hχ)⟩
  have hy := ((G.mem_points_iff y).1 y.2).2
  exact (h'.label_eq ⟨χ.1 y, (χ.2.apply_mem_points_iff y).2 y.2⟩
    ⟨(α.sum β).1 (G.collapse y), ((α.sum β).2.apply_mem_points_iff _).2 hy⟩
    (collapse_apply_of_isGluedMorphism hχ y)).trans
      ((hp (α.sum β) rfl ⟨_, hy⟩).trans (h.label_eq y ⟨_, hy⟩ rfl).symm)

omit [LabelSet Λ] in
/-- The composite of two morphisms given by diffeomorphisms. -/
theorem comp_toMorphism {S T U : MarkedSurface} (hU : IsSphere U) {l : S.points → Λ}
    {l' : T.points → Λ} {l'' : U.points → Λ} {f : Labeled.mk S l ⟶ Labeled.mk T l'}
    {g : Labeled.mk T l' ⟶ Labeled.mk U l''} {φ : Morphism.MarkedDiffeo S T}
    {ψ : Morphism.MarkedDiffeo T U} (hf : f.toMorphism = ⟨Quot.mk _ φ, 0⟩)
    (hg : g.toMorphism = ⟨Quot.mk _ ψ, 0⟩) :
    (f ≫ g).toMorphism = ⟨Quot.mk _ (φ.trans ψ), 0⟩ := by
  have : Subsingleton (singularCohomologyB ℤ
    (Labeled.mk U l'').toMarkedSurface.surface.carrier ℤ 1) := hU.subsingleton_cohomology
  change g.toMorphism.comp f.toMorphism = _
  rw [hf, hg]
  exact Morphism.ext rfl (Morphism.comp_weight_of_subsingleton _ _)

/-- A map which is glued twice as two diffeomorphisms `F` and `K` say is the map of `g`, followed by
`K` and the inverse of `F`. -/
theorem eq_smul_map_of_surjective [Finite Λ] {V : BordismB.ModularFunctor Λ} {X Y Z : Labeled Λ}
    {g g' : X ⟶ Y} {F K : Y ⟶ Z} {E : V.obj X → V.obj Y} {E' : V.obj Y → V.obj Z}
    (hE : Function.Surjective E) {κ : ℂ} (h1 : ∀ w, V.map F (E w) = E' (V.map g w))
    (h2 : ∀ u, E' (E u) = κ • V.map K (E u)) (hg : g' ≫ F = g ≫ K) (w : V.obj X) :
    E w = κ • V.map g' w := by
  obtain ⟨u, hu⟩ := hE (V.map g w)
  refine (bijective_map V F).injective ?_
  rw [h1, ← hu, h2, hu, ← map_comp_apply, ← hg, map_comp_apply]
  exact ((V.map F).hom.hom.map_smul κ _).symm

end Morphisms

section TwoPoints

variable [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- The space of a sphere with two points. -/
theorem finrank_twoPoints {N : MarkedSurface} (hN : IsSphere N) {o p : N.points} (hop : o ≠ p)
    (hN2 : ∀ z, z = o ∨ z = p) (l : N.points → Λ) :
    (l o = LabelSet.dual (l p) → Module.finrank ℂ (V.obj (Labeled.mk N l)) = 1) ∧
      (l o ≠ LabelSet.dual (l p) → Module.finrank ℂ (V.obj (Labeled.mk N l)) = 0) := by
  have := hN.1
  let e : Fin 2 ≃ N.points := Equiv.ofBijective ![o, p] ⟨fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [hop.symm], fun z => by
      rcases hN2 z with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  obtain ⟨f, hf⟩ := exists_markedDiffeo_standardSphere hN.2 2 e
  have hl : ∀ i, pushLabel f l (standardNumbering 2 i) = l (e i) := fun i =>
    (congrArg (pushLabel f l) (Subtype.ext (hf i).symm)).trans (pushLabel_apply f l (e i))
  have h := finrank_annulus (V := V) (pushLabel f l)
  rw [hl, hl] at h
  rw [(LinearEquiv.ofBijective (V.map (pushHom f l 0)).hom.hom (bijective_map V _)).finrank_eq]
  exact h

/-- A sphere with two points has no space when the labels are not dual. -/
theorem subsingleton_relabel {A : Labeled Λ} (hA : IsSphere A.toMarkedSurface)
    {o a : A.toMarkedSurface.points} (hoa : o ≠ a) (hA2 : ∀ z, z = o ∨ z = a)
    (hl : A.label o = LabelSet.dual (A.label a)) {μ : Λ} (hμ : μ ≠ A.label a) :
    Subsingleton (V.obj (relabel A a μ)) := by
  refine (Module.finrank_zero_iff (R := ℂ) (M := V.obj (Labeled.mk A.toMarkedSurface _))).1
    ((finrank_twoPoints V hA hoa hA2 (relabel A a μ).label).2 fun e => hμ ?_)
  rw [relabel_label_self, relabel_label_of_ne A a μ hoa, hl] at e
  exact (LabelSet.dual_dual μ).symm.trans ((congrArg LabelSet.dual e.symm).trans
    (LabelSet.dual_dual _))

variable {A B Z : Labeled Λ} {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points} {c : _}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}

/-- Embedded pairs of non-zero vectors are non-zero. -/
theorem pairEmbedding_tmul_ne_zero {V : BordismB.ModularFunctor Λ} (h : IsPairLabelling G)
    {x : V.obj A} {y : V.obj B} (hx : x ≠ 0) (hy : y ≠ 0) : pairEmbedding V h (x ⊗ₜ y) ≠ 0 :=
  fun h0 => SatakeTheory.tmul_ne_zero (k := ℂ) hx hy <| by
    rw [← pairComponent_pairEmbedding h (x ⊗ₜ y), h0, map_zero]

/-- The component of an annulus glued before another surface is injective. -/
theorem injective_pairComponent_left (h : IsPairLabelling G) (hA : IsSphere A.toMarkedSurface)
    {o : A.toMarkedSurface.points} (hoa : o ≠ a) (hA2 : ∀ z, z = o ∨ z = a)
    (hl : A.label o = LabelSet.dual (A.label a)) : Function.Injective (pairComponent V h) :=
  injective_pairComponent h fun μ hμ => by
    have := subsingleton_relabel V hA hoa hA2 hl hμ
    infer_instance

/-- The component of an annulus glued after another surface is injective. -/
theorem injective_pairComponent_right (h : IsPairLabelling G) (hB : IsSphere B.toMarkedSurface)
    {o : B.toMarkedSurface.points} (hob : o ≠ b) (hB2 : ∀ z, z = o ∨ z = b)
    (hl : B.label o = LabelSet.dual (B.label b)) : Function.Injective (pairComponent V h) :=
  injective_pairComponent h fun μ hμ => by
    have := subsingleton_relabel V hB hob hB2 hl (μ := LabelSet.dual μ) fun e => hμ <| by
      rw [h.label_right] at e
      exact (LabelSet.dual_dual μ).symm.trans ((congrArg LabelSet.dual e).trans
        (LabelSet.dual_dual _))
    infer_instance

/-- The component of a disc glued before another surface is injective. -/
theorem injective_pairComponent_disc {Z : Labeled Λ} {c : _}
    {G : ((standardSphere 1).union B.toMarkedSurface).Glueing
      (sumInl _ _ (standardNumbering 1 0)) (sumInr _ _ b) c Z.toMarkedSurface}
    (h : IsPairLabelling (A := Labeled.mk (standardSphere 1) fun _ => LabelSet.one) G) :
    Function.Injective (pairComponent V h) :=
  injective_pairComponent h fun μ hμ => by
    have hl := relabel_label_self (Labeled.mk (standardSphere 1) fun _ => (LabelSet.one : Λ))
      (standardNumbering 1 0) μ
    have : Subsingleton (V.obj (relabel (Labeled.mk (standardSphere 1) fun _ => LabelSet.one)
        (standardNumbering 1 0) μ)) := (Module.finrank_zero_iff (R := ℂ)
      (M := V.obj (Labeled.mk (standardSphere 1) _))).1
        ((finrank_disc (V := V) _).2 (hl.trans_ne hμ))
    infer_instance

end TwoPoints

section Annulus

variable {N Y Z S : MarkedSurface} {o p : N.points} {b : Y.points} {P Q : S.points} {c : _}

/-- An annulus glued to a sphere gives a sphere with the same points. -/
theorem exists_markedDiffeo_annulus (hY : IsSphere Y) (hZ : IsSphere Z) (hop : o ≠ p)
    (hN2 : ∀ z, z = o ∨ z = p) (G : S.Glueing P Q c Z) {i : N.points → S.points}
    {j : Y.points → S.points} (hij : Function.Bijective (Sum.elim i j))
    (hPQ : P = i p ∧ Q = j b ∨ P = j b ∧ Q = i p) :
    ∃ f : Morphism.MarkedDiffeo Y Z, G.collapse (f.1 b) = i o ∧
      ∀ y : Y.points, y ≠ b → G.collapse (f.1 y) = j y := by
  classical
  let s : Y.points → S.points := fun y => if y = b then i o else j y
  have hb : s b = i o := if_pos rfl
  have hy {y : Y.points} (h : y ≠ b) : s y = j y := if_neg h
  have hi {z z' : N.points} (h : i z = i z') : z = z' :=
    Sum.inl_injective (hij.injective (a₁ := .inl z) (a₂ := .inl z') h)
  have hj {z z' : Y.points} (h : j z = j z') : z = z' :=
    Sum.inr_injective (hij.injective (a₁ := .inr z) (a₂ := .inr z') h)
  have hne (z : N.points) (y : Y.points) : i z ≠ j y := fun h =>
    Sum.inl_ne_inr (hij.injective (a₁ := .inl z) (a₂ := .inr y) h)
  obtain ⟨e, he⟩ := exists_equiv_points G (s := s) (fun y y' h => by
      by_cases h1 : y = b <;> by_cases h2 : y' = b
      · rw [h1, h2]
      · rw [h1, hb, hy h2] at h
        exact absurd h (hne _ _)
      · rw [h2, hb, hy h1] at h
        exact absurd h.symm (hne _ _)
      · rw [hy h1, hy h2] at h
        exact hj h) fun x => by
    suffices h : x ∈ range s ↔ x ≠ i p ∧ x ≠ j b by
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, h.trans and_comm]
    constructor
    · rintro ⟨y, rfl⟩
      by_cases h1 : y = b
      · rw [h1, hb]
        exact ⟨fun h => hop (hi h), hne _ _⟩
      · rw [hy h1]
        exact ⟨(hne _ _).symm, fun h => h1 (hj h)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨z | y, rfl⟩ := hij.surjective x
      · rcases hN2 z with rfl | rfl
        exacts [⟨b, hb⟩, absurd rfl h1]
      · exact ⟨y, hy fun h => h2 (congrArg j h)⟩
  obtain ⟨f, hf⟩ := exists_markedDiffeo_of_equiv hY hZ e
  exact ⟨f, by rw [hf, he, hb], fun y h => by rw [hf, he, hy h]⟩

/-- The points of a disjoint union. -/
theorem bijective_sumElim (S T : MarkedSurface) :
    Function.Bijective (Sum.elim (sumInl S T) (sumInr S T)) := by
  refine ⟨?_, fun ⟨x, hx⟩ => ?_⟩
  · rintro (x | x) (y | y) h <;> replace h := congrArg Subtype.val h
    · exact congrArg _ (Subtype.ext (Sum.inl_injective h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg _ (Subtype.ext (Sum.inr_injective h))
  · rcases x with x | x
    exacts [⟨.inl ⟨x, Finset.inl_mem_disjSum.1 hx⟩, rfl⟩,
      ⟨.inr ⟨x, Finset.inr_mem_disjSum.1 hx⟩, rfl⟩]

/-- Points over one point are equal, beside another surface. -/
theorem eq_of_map_collapse_eq {T : MarkedSurface} (G : S.Glueing P Q c Z)
    {x y : T.surface.carrier ⊕ Z.surface.carrier} (hx : x ∈ (T.union Z).points)
    (hy : y ∈ (T.union Z).points)
    (h : (Sum.map id G.collapse x : T.surface.carrier ⊕ S.surface.carrier) =
      Sum.map id G.collapse y) : x = y := by
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg _ (Sum.inl_injective h)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg _ (G.bijOn_collapse.injOn
      ((G.mem_points_iff x).1 (Finset.inr_mem_disjSum.1 hx)).1
      ((G.mem_points_iff y).1 (Finset.inr_mem_disjSum.1 hy)).1 (Sum.inr_injective h))

/-- Every tensor with a line is a pure one. -/
theorem exists_eq_tmul {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (hM : Module.finrank ℂ M = 1) {n : M} (hn : n ≠ 0) (w : M ⊗[ℂ] N) : ∃ u, w = n ⊗ₜ u := by
  induction w with
  | zero => exact ⟨0, by simp⟩
  | tmul x y =>
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hM hn x
    exact ⟨c • y, TensorProduct.smul_tmul _ _ _⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, (TensorProduct.tmul_add _ _ _).symm⟩

/-- The labels of an annulus glued before a surface. -/
theorem isPairLabelling_left {lN : N.points → Λ} {l : Y.points → Λ} {m : Z.points → Λ}
    {G : (N.union Y).Glueing (sumInl N Y p) (sumInr N Y b) c Z} {f : Morphism.MarkedDiffeo Y Z}
    (hfb : G.collapse (f.1 b) = Sum.inl o.1)
    (hf : ∀ y : Y.points, y ≠ b → G.collapse (f.1 y) = Sum.inr y.1) (ho : lN o = l b)
    (hp : l b = LabelSet.dual (lN p))
    (hm : ∀ y : Y.points, m (markedEquiv f y) = l y) :
    IsPairLabelling (A := Labeled.mk N lN) (B := Labeled.mk Y l) (Z := Labeled.mk Z m) G := by
  refine label_eq_of_collapse G (L := ((Labeled.mk N lN).sum (Labeled.mk Y l)).label) rfl hp
    ((markedEquiv f).surjective.forall.2 fun y x e => (hm y).trans ?_)
  by_cases hy : y = b
  · subst hy
    obtain rfl : x = sumInl N Y o := Subtype.ext (e.symm.trans hfb)
    exact ho.symm
  · obtain rfl : x = sumInr N Y y := Subtype.ext (e.symm.trans (hf y hy))
    rfl

/-- A vector of a line which is glued to itself gives a multiple of itself. -/
theorem exists_pairEmbedding_tmul_self [Finite Λ] {V : BordismB.ModularFunctor Λ}
    {M : MarkedSurface} {q : N.points} {d : _}
    {G : (N.union N).Glueing (sumInl N N p) (sumInr N N q) d M}
    {l : N.points → Λ} {ν : Morphism.MarkedDiffeo N M} (h : IsPairLabelling (A := Labeled.mk N l)
      (B := Labeled.mk N l) (Z := Labeled.mk M (pushLabel ν l)) G)
    (hl : Module.finrank ℂ (V.obj (Labeled.mk N l)) = 1) {n : V.obj (Labeled.mk N l)} (hn : n ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ pairEmbedding V h (n ⊗ₜ n) = κ • V.map (pushHom ν l 0) n := by
  have hb := bijective_map V (pushHom ν l 0)
  obtain ⟨κ, hκ⟩ := exists_smul_eq_of_finrank_eq_one
    ((LinearEquiv.ofBijective (V.map (pushHom ν l 0)).hom.hom hb).finrank_eq.symm.trans hl)
    (fun h => hn (hb.injective (h.trans (map_zero _).symm))) (pairEmbedding V h (n ⊗ₜ n))
  refine ⟨κ, ?_, hκ.symm⟩
  rintro rfl
  exact pairEmbedding_tmul_ne_zero h hn hn (hκ.symm.trans (zero_smul ℂ _))

/-- **An annulus glued before a sphere does nothing**, up to a factor of the label and a
diffeomorphism which is the same for all labels. -/
theorem exists_annulus_left [Finite Λ] (V : BordismB.ModularFunctor Λ) (hN : IsSphere N)
    (hY : IsSphere Y) (hop : o ≠ p) (hN2 : ∀ z, z = o ∨ z = p)
    (G : (N.union Y).Glueing (sumInl N Y p) (sumInr N Y b) c Z) {lN : Λ → N.points → Λ}
    (ho : ∀ v, lN v o = v) (hp : ∀ v, lN v p = LabelSet.dual v)
    {n : ∀ v, V.obj (Labeled.mk N (lN v))} (hn : ∀ v, n v ≠ 0) :
    ∃ (φ : Morphism.MarkedDiffeo Y Z) (κ : Λ → ℂ), (∀ v, κ v ≠ 0) ∧
      G.collapse (φ.1 b) = Sum.inl o.1 ∧
      (∀ y : Y.points, y ≠ b → G.collapse (φ.1 y) = Sum.inr y.1) ∧
      ∀ (l : Y.points → Λ) (m : Z.points → Λ) (v : Λ) (h : IsPairLabelling
        (A := Labeled.mk N (lN v)) (B := Labeled.mk Y l) (Z := Labeled.mk Z m) G),
        ∃ g : Labeled.mk Y l ⟶ Labeled.mk Z m, g.toMorphism = ⟨Quot.mk _ φ, 0⟩ ∧
          ∀ u, pairEmbedding V h (n v ⊗ₜ u) = κ v • V.map g u := by
  have hZ := isSphere_of_glueing hN hY G
  obtain ⟨f, hfb, hf⟩ := exists_markedDiffeo_annulus hY hZ hop hN2 G (bijective_sumElim N Y)
    (.inl ⟨rfl, rfl⟩)
  obtain ⟨M, c₁, G₁, hM⟩ := exists_glueing_union_isSphere hN hN p o
  obtain ⟨ν, hνo, hν⟩ := exists_markedDiffeo_annulus hN hM hop hN2 G₁ (bijective_sumElim N N)
    (.inl ⟨rfl, rfl⟩)
  let a' : M.points := markedEquiv ν p
  let j' : Z.points := markedEquiv f b
  obtain ⟨Z₂, c₂, d₁, G', H', hZ₂, hpts, hlab⟩ := exists_line (Λ := Λ) (a' := a') (j' := j')
    hN hN hY hop G₁ G (hν p hop.symm) hfb
  obtain ⟨F, hF⟩ := exists_isGluedMorphism G G' ((idDiffeo N).sum f) rfl rfl
  obtain ⟨K, hK⟩ := exists_isGluedMorphism G H' (ν.sum (idDiffeo Y)) rfl rfl
  -- the two glued diffeomorphisms agree at the points
  have hFK (y : Y.points) : K.1 (f.1 y) = F.1 (f.1 y) := by
    have hz := (f.2.apply_mem_points_iff y).2 y.2
    have hKz := (K.2.apply_mem_points_iff _).2 hz
    have hFz := (F.2.apply_mem_points_iff _).2 hz
    have h1 := collapse_apply_of_isGluedMorphism hF ⟨f.1 y, hz⟩
    have h2 := collapse_apply_of_isGluedMorphism hK ⟨f.1 y, hz⟩
    have h3 := hpts ⟨K.1 (f.1 y), hKz⟩
    refine G'.bijOn_collapse.injOn ((G'.mem_points_iff _).1 hKz).1 ((G'.mem_points_iff _).1 hFz).1
      (eq_of_map_collapse_eq G ((G'.mem_points_iff _).1 hKz).2 ((G'.mem_points_iff _).1 hFz).2 ?_)
    refine h3.symm.trans ((congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.map G₁.collapse id) h2).trans
      (Eq.trans ?_ (congrArg (Sum.map id G.collapse) h1).symm))
    by_cases hy : y = b
    · subst hy
      refine (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.map G₁.collapse id ∘ (ν.sum (idDiffeo Y)).1)
        hfb).trans (Eq.trans ?_ (congrArg (Sum.map id G.collapse ∘ ((idDiffeo N).sum f).1)
          hfb).symm)
      exact congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.inl) hνo
    · refine (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.map G₁.collapse id ∘ (ν.sum (idDiffeo Y)).1)
        (hf y hy)).trans (Eq.trans ?_ (congrArg (Sum.map id G.collapse ∘ ((idDiffeo N).sum f).1)
          (hf y hy)).symm)
      exact congrArg Sum.inr (hf y hy).symm
  let φ : Morphism.MarkedDiffeo Y Z := (f.trans K).trans (symmDiffeo F)
  have hφ (y : Y.points) : φ.1 y = f.1 y :=
    (congrArg F.1.symm (hFK y)).trans (F.1.symm_apply_apply _)
  -- the factors
  have hov (v : Λ) : lN v o = LabelSet.dual (lN v p) := by rw [ho, hp, LabelSet.dual_dual]
  have h₁ (v : Λ) : IsPairLabelling (A := Labeled.mk N (lN v)) (B := Labeled.mk N (lN v))
      (Z := Labeled.mk M (pushLabel ν (lN v))) G₁ :=
    isPairLabelling_left hνo hν rfl (hov v) fun y => pushLabel_apply ν _ y
  choose κ hκ0 hκ using fun v => exists_pairEmbedding_tmul_self (V := V) (h₁ v)
    ((finrank_twoPoints V hN hop hN2 (lN v)).1 (hov v)) (hn v)
  refine ⟨φ, κ, hκ0, (congrArg G.collapse (hφ b)).trans hfb,
    fun y hy => (congrArg G.collapse (hφ y)).trans (hf y hy), fun l m v h => ?_⟩
  obtain rfl : l b = v :=
    (h.label_right.trans (congrArg LabelSet.dual (hp v))).trans (LabelSet.dual_dual v)
  obtain ⟨m₂, h', k', hz⟩ := hlab (lN (l b)) (lN (l b)) l (pushLabel ν (lN (l b))) m (h₁ (l b)) h
  have hmf (y : Y.points) : m (markedEquiv f y) = l y := by
    by_cases hy : y = b
    · subst hy
      exact (h.label_eq _ (sumInl N Y o) hfb).trans (ho _)
    · exact h.label_eq _ (sumInr N Y y) (hf y hy)
  let g₀ : Labeled.mk Y l ⟶ Labeled.mk Z m :=
    ⟨⟨Quot.mk _ f, 0⟩, Morphism.preservesLabels_of_mk f rfl hmf⟩
  let g : Labeled.mk Y l ⟶ Labeled.mk Z m :=
    ⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl fun y =>
      (congrArg m (Subtype.ext (hφ y))).trans (hmf y)⟩
  obtain ⟨F', hF', hFn⟩ := exists_hom_of_isGluedMorphism V h h' hF (f := 𝟙 _) (g := g₀) rfl rfl rfl
  obtain ⟨K', hK', hKn⟩ := exists_hom_of_isGluedMorphism V h k' hK (f := pushHom ν _ 0) (g := 𝟙 _)
    rfl rfl (pushLabel_apply ν _ p)
  refine ⟨g, rfl, fun u => eq_smul_map_of_surjective (F := F') (K := K') (g := g₀)
    (E := fun u => pairEmbedding V h (n (l b) ⊗ₜ u))
    (E' := fun x => pairEmbedding V h' (n (l b) ⊗ₜ x)) ?_ (fun w => ?_) (fun u => ?_) ?_ u⟩
  · refine fun x => ?_
    obtain ⟨u, hu⟩ := exists_eq_tmul ((finrank_twoPoints V hN hop hN2 (lN (l b))).1 (hov _))
      (hn (l b)) (pairComponent V h x)
    exact ⟨u, (congrArg _ hu.symm).trans (pairEmbedding_pairComponent
      (injective_pairComponent_left V h hN hop hN2 (hov _)) x)⟩
  · refine (hFn _).trans (congrArg _ ((TensorProduct.map_tmul _ _ _ _).trans ?_))
    rw [V.map_id]
    rfl
  · have hM2 : ∀ z, z = markedEquiv ν o ∨ z = markedEquiv ν p :=
      (markedEquiv ν).surjective.forall.2 fun z => (hN2 z).imp (congrArg _) (congrArg _)
    refine (pairEmbedding_line (hz V) (.inl
      ⟨injective_pairComponent_left V (h₁ (l b)) hN hop hN2 (hov _),
        injective_pairComponent_left V k' hM
          ((markedEquiv ν).injective.ne hop) hM2
          ((pushLabel_apply ν _ o).trans ((hov _).trans
            (congrArg LabelSet.dual (pushLabel_apply ν _ p).symm)))⟩) _ _ _).trans ?_
    rw [hκ, hKn, TensorProduct.map_tmul, V.map_id]
    exact (congrArg (pairEmbedding V k') (TensorProduct.smul_tmul' (κ (l b)) _ u).symm).trans
      ((pairEmbedding V k').map_smul _ _)
  · refine Labeled.Hom.ext ((comp_toMorphism hZ₂ rfl hF').trans
      (Eq.trans ?_ (comp_toMorphism hZ₂ rfl hK').symm))
    refine Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun y => ?_))) rfl
    exact F.1.apply_symm_apply _

/-- The labels of an annulus glued after a surface. -/
theorem isPairLabelling_right {lN : N.points → Λ} {l : Y.points → Λ} {m : Z.points → Λ}
    {G : (Y.union N).Glueing (sumInl Y N b) (sumInr Y N p) c Z} {f : Morphism.MarkedDiffeo Y Z}
    (hfb : G.collapse (f.1 b) = Sum.inr o.1)
    (hf : ∀ y : Y.points, y ≠ b → G.collapse (f.1 y) = Sum.inl y.1) (ho : lN o = l b)
    (hp : lN p = LabelSet.dual (l b))
    (hm : ∀ y : Y.points, m (markedEquiv f y) = l y) :
    IsPairLabelling (A := Labeled.mk Y l) (B := Labeled.mk N lN) (Z := Labeled.mk Z m) G := by
  refine label_eq_of_collapse G (L := ((Labeled.mk Y l).sum (Labeled.mk N lN)).label) rfl hp
    ((markedEquiv f).surjective.forall.2 fun y x e => (hm y).trans ?_)
  by_cases hy : y = b
  · subst hy
    obtain rfl : x = sumInr Y N o := Subtype.ext (e.symm.trans hfb)
    exact ho.symm
  · obtain rfl : x = sumInl Y N y := Subtype.ext (e.symm.trans (hf y hy))
    rfl

/-- **An annulus glued after a sphere does nothing**, up to a factor of the label and a
diffeomorphism which is the same for all labels. -/
theorem exists_annulus_right [Finite Λ] (V : BordismB.ModularFunctor Λ) (hN : IsSphere N)
    (hY : IsSphere Y) (hop : o ≠ p) (hN2 : ∀ z, z = o ∨ z = p)
    (G : (Y.union N).Glueing (sumInl Y N b) (sumInr Y N p) c Z) {lN : Λ → N.points → Λ}
    (ho : ∀ v, lN v o = v) (hp : ∀ v, lN v p = LabelSet.dual v)
    {n : ∀ v, V.obj (Labeled.mk N (lN v))} (hn : ∀ v, n v ≠ 0) :
    ∃ (φ : Morphism.MarkedDiffeo Y Z) (κ : Λ → ℂ), (∀ v, κ v ≠ 0) ∧
      G.collapse (φ.1 b) = Sum.inr o.1 ∧
      (∀ y : Y.points, y ≠ b → G.collapse (φ.1 y) = Sum.inl y.1) ∧
      ∀ (l : Y.points → Λ) (m : Z.points → Λ) (v : Λ) (h : IsPairLabelling
        (A := Labeled.mk Y l) (B := Labeled.mk N (lN v)) (Z := Labeled.mk Z m) G),
        ∃ g : Labeled.mk Y l ⟶ Labeled.mk Z m, g.toMorphism = ⟨Quot.mk _ φ, 0⟩ ∧
          ∀ u, pairEmbedding V h (u ⊗ₜ n v) = κ v • V.map g u := by
  have hZ := isSphere_of_glueing hY hN G
  have hbij (S T : MarkedSurface) : Function.Bijective (Sum.elim (sumInr S T) (sumInl S T)) :=
    Sum.elim_swap ▸ (bijective_sumElim S T).comp (Equiv.sumComm _ _).bijective
  obtain ⟨f, hfb, hf⟩ := exists_markedDiffeo_annulus hY hZ hop hN2 G (hbij Y N)
    (.inr ⟨rfl, rfl⟩)
  obtain ⟨M, c₁, G₁, hM⟩ := exists_glueing_union_isSphere hN hN o p
  obtain ⟨ν, hνo, hν⟩ := exists_markedDiffeo_annulus hN hM hop hN2 G₁ (hbij N N)
    (.inr ⟨rfl, rfl⟩)
  let j' : M.points := markedEquiv ν p
  let a' : Z.points := markedEquiv f b
  obtain ⟨Z₂, c₂, d₁, G', H', hZ₂, hpts, hlab⟩ := exists_line (Λ := Λ) (a' := a') (j' := j')
    hY hN hN hop.symm G G₁ hfb (hν p hop.symm)
  obtain ⟨F, hF⟩ := exists_isGluedMorphism G H' (f.sum (idDiffeo N)) rfl rfl
  obtain ⟨K, hK⟩ := exists_isGluedMorphism G G' ((idDiffeo Y).sum ν) rfl rfl
  have hFK (y : Y.points) : K.1 (f.1 y) = F.1 (f.1 y) := by
    have hz := (f.2.apply_mem_points_iff y).2 y.2
    have hKz := (K.2.apply_mem_points_iff _).2 hz
    have hFz := (F.2.apply_mem_points_iff _).2 hz
    have h1 := collapse_apply_of_isGluedMorphism hF ⟨f.1 y, hz⟩
    have h2 := collapse_apply_of_isGluedMorphism hK ⟨f.1 y, hz⟩
    refine G'.bijOn_collapse.injOn ((G'.mem_points_iff _).1 hKz).1 ((G'.mem_points_iff _).1 hFz).1
      (eq_of_map_collapse_eq G₁ ((G'.mem_points_iff _).1 hKz).2 ((G'.mem_points_iff _).1 hFz).2 ?_)
    refine (congrArg (Sum.map id G₁.collapse) h2).trans (Eq.trans ?_
      ((congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.map G.collapse id) h1).symm.trans
        (hpts ⟨F.1 (f.1 y), hFz⟩)))
    by_cases hy : y = b
    · subst hy
      refine (congrArg (Sum.map id G₁.collapse ∘ ((idDiffeo Y).sum ν).1) hfb).trans (Eq.trans ?_
        (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.map G.collapse id ∘ (f.sum (idDiffeo N)).1)
          hfb).symm)
      exact congrArg Sum.inr hνo
    · refine (congrArg (Sum.map id G₁.collapse ∘ ((idDiffeo Y).sum ν).1) (hf y hy)).trans
        (Eq.trans ?_ (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.map G.collapse id ∘
          (f.sum (idDiffeo N)).1) (hf y hy)).symm)
      exact (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.inl) (hf y hy)).symm
  let φ : Morphism.MarkedDiffeo Y Z := (f.trans K).trans (symmDiffeo F)
  have hφ (y : Y.points) : φ.1 y = f.1 y :=
    (congrArg F.1.symm (hFK y)).trans (F.1.symm_apply_apply _)
  -- the factors
  have hov (v : Λ) : lN v o = LabelSet.dual (lN v p) := by rw [ho, hp, LabelSet.dual_dual]
  have hpv (v : Λ) : lN v p = LabelSet.dual (lN v o) := by rw [ho, hp]
  have h₁ (v : Λ) : IsPairLabelling (A := Labeled.mk N (lN v)) (B := Labeled.mk N (lN v))
      (Z := Labeled.mk M (pushLabel ν (lN v))) G₁ :=
    isPairLabelling_right hνo hν rfl (hpv v) fun y => pushLabel_apply ν _ y
  choose κ hκ0 hκ using fun v => exists_pairEmbedding_tmul_self (V := V) (h₁ v)
    ((finrank_twoPoints V hN hop hN2 (lN v)).1 (hov v)) (hn v)
  refine ⟨φ, κ, hκ0, (congrArg G.collapse (hφ b)).trans hfb,
    fun y hy => (congrArg G.collapse (hφ y)).trans (hf y hy), fun l m v h => ?_⟩
  obtain rfl : l b = v := (LabelSet.dual_dual (l b)).symm.trans
    ((congrArg LabelSet.dual (h.label_right.symm.trans (hp v))).trans (LabelSet.dual_dual v))
  obtain ⟨m₂, h', k', hz⟩ := hlab l (lN (l b)) (lN (l b)) m (pushLabel ν (lN (l b))) h (h₁ (l b))
  have hmf (y : Y.points) : m (markedEquiv f y) = l y := by
    by_cases hy : y = b
    · subst hy
      exact (h.label_eq _ (sumInr Y N o) hfb).trans (ho _)
    · exact h.label_eq _ (sumInl Y N y) (hf y hy)
  let g₀ : Labeled.mk Y l ⟶ Labeled.mk Z m :=
    ⟨⟨Quot.mk _ f, 0⟩, Morphism.preservesLabels_of_mk f rfl hmf⟩
  let g : Labeled.mk Y l ⟶ Labeled.mk Z m :=
    ⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl fun y =>
      (congrArg m (Subtype.ext (hφ y))).trans (hmf y)⟩
  obtain ⟨F', hF', hFn⟩ := exists_hom_of_isGluedMorphism V h k' hF (f := g₀) (g := 𝟙 _) rfl rfl
    (hmf b)
  obtain ⟨K', hK', hKn⟩ := exists_hom_of_isGluedMorphism V h h' hK (f := 𝟙 _) (g := pushHom ν _ 0)
    rfl rfl rfl
  refine ⟨g, rfl, fun u => eq_smul_map_of_surjective (F := F') (K := K') (g := g₀)
    (E := fun u => pairEmbedding V h (u ⊗ₜ n (l b)))
    (E' := fun x => pairEmbedding V k' (x ⊗ₜ n (l b))) ?_ (fun w => ?_) (fun u => ?_) ?_ u⟩
  · refine fun x => ?_
    obtain ⟨u, hu⟩ := exists_eq_tmul ((finrank_twoPoints V hN hop hN2 (lN (l b))).1 (hov _))
      (hn (l b)) (TensorProduct.comm ℂ _ _ (pairComponent V h x))
    refine ⟨u, (congrArg _ ?_).trans (pairEmbedding_pairComponent
      (injective_pairComponent_right V h hN hop hN2 (hov _)) x)⟩
    exact (TensorProduct.comm ℂ _ _).injective hu.symm
  · refine (hFn _).trans (congrArg _ ((TensorProduct.map_tmul _ _ _ _).trans ?_))
    rw [V.map_id]
    rfl
  · have hM2 : ∀ z, z = markedEquiv ν o ∨ z = markedEquiv ν p :=
      (markedEquiv ν).surjective.forall.2 fun z => (hN2 z).imp (congrArg _) (congrArg _)
    refine (pairEmbedding_line (hz V) (.inr
      ⟨injective_pairComponent_right V (h₁ (l b)) hN hop hN2 (hov _),
        injective_pairComponent_right V h' hM
          ((markedEquiv ν).injective.ne hop) hM2
          ((pushLabel_apply ν _ o).trans ((hov _).trans
            (congrArg LabelSet.dual (pushLabel_apply ν _ p).symm)))⟩) _ _ _).symm.trans ?_
    rw [hκ, hKn, TensorProduct.map_tmul, V.map_id]
    exact (congrArg (pairEmbedding V h') (TensorProduct.tmul_smul (κ (l b)) u _)).trans
      ((pairEmbedding V h').map_smul _ _)
  · refine Labeled.Hom.ext ((comp_toMorphism hZ₂ rfl hF').trans
      (Eq.trans ?_ (comp_toMorphism hZ₂ rfl hK').symm))
    refine Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun y => ?_))) rfl
    exact F.1.apply_symm_apply _

end Annulus

end LevelVacua
