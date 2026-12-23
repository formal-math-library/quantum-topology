import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Tensor products from transports in a family

Let `q` be a coCartesian fibration over the nerve of `B × Fin_*`, for a category `B`, and suppose
that over each object `b` the fibre over `n` points is the `n`-th power of the fibre over one point
for `n = 0, 2, 3`.  Transport along the fold maps gives a tensor product and a unit on the fibres
over one point, and transport along the morphisms of `B` gives pullbacks.  As associated functors
turn equal composite edges into natural equivalences, the tensor product is associative,
commutative and unital and pullbacks respect it, all up to natural equivalence.

## Main definitions

* `InfinityCat.IsTransportTensor`, `InfinityCat.IsTransportUnit`: tensor products and units.

## Main results

* `InfinityCat.IsTransportTensor.assoc`, `comm`, `pullback`, `unit_left`.
* `InfinityCat.IsTransportUnit.pullback`: pullbacks preserve units.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Maps with naturally equivalent composites after an equivalence are naturally equivalent. -/
theorem IsEquivalence.cancel_left {W X Y : SSet.{u}} [Quasicategory Y] {e : W ⟶ X}
    (he : IsEquivalence e) {f g : X ⟶ Y} (h : AreNaturallyEquivalent (e ≫ f) (e ≫ g)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨-, -, r, -, h₂⟩ := he
  have hf : AreNaturallyEquivalent (r ≫ e ≫ f) f := by
    simpa only [Category.assoc, Category.id_comp] using h₂.comp_right f
  have hg : AreNaturallyEquivalent (r ≫ e ≫ g) g := by
    simpa only [Category.assoc, Category.id_comp] using h₂.comp_right g
  exact hf.symm.trans ((h.comp_left r).trans hg)

section Category

variable {C : Type max u v} [Category.{v} C] {E : SSet.{max u v}} {p : E ⟶ nerve C}

/-- Transport along an identity is equivalent to the identity. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_edgeMk_id (hp : IsCoCartesianFibration p) {x : C}
    {F : (fibre p (nerveEquiv.symm x) : SSet.{max u v}) ⟶ fibre p (nerveEquiv.symm x)}
    (hF : IsAssociatedFunctor p (nerve.edgeMk (𝟙 x)) F) :
    AreNaturallyEquivalent F (𝟙 (fibre p (nerveEquiv.symm x) : SSet.{max u v})) :=
  hF.areNaturallyEquivalent hp (congrArg Edge.edge (nerve.edgeMk_id x)) (isAssociatedFunctor_id hp
    _)

end Category

variable {B : Type max u v} [Category.{v} B] {E : SSet.{max u v}}

/-- The vertex of the base over an object and a number of points. -/
abbrev transportPt (b : B) (n : ℕ) : (nerve (B × FinPtd.{max u v})) _⦋0⦌ :=
  nerveEquiv.symm ((b, FinPtd.of n) : B × FinPtd.{max u v})

/-- The edge of the base over a morphism of `B` and a map of pointed finite sets. -/
abbrev transportEdge {a b : B} (g : a ⟶ b) {m n : ℕ} (α : FinPtd.of.{max u v} m ⟶ FinPtd.of n) :
    SSet.Edge (transportPt a m) (transportPt b n) :=
  nerve.edgeMk (C := B × FinPtd.{max u v}) (x := (a, FinPtd.of m)) (y := (b, FinPtd.of n)) (g, α)

/-- The fibre over an object and a number of points. -/
abbrev transportFibre (q : E ⟶ nerve (B × FinPtd.{max u v})) (b : B) (n : ℕ) : SSet.{max u v} :=
  fibre q (transportPt b n)

/-- A functor of two variables is a *tensor product by transport* if after the components over
the two inert maps it is transport along the fold map. -/
def IsTransportTensor (q : E ⟶ nerve (B × FinPtd.{max u v})) (b : B)
    (T : transportFibre q b 1 ⊗ transportFibre q b 1 ⟶ transportFibre q b 1) : Prop :=
  ∃ (F : transportFibre q b 2 ⟶ transportFibre q b 1)
    (G : Fin 2 → (transportFibre q b 2 ⟶ transportFibre q b 1)),
    IsAssociatedFunctor q (transportEdge (𝟙 b) (FinPtd.fold 2)) F ∧
      (∀ i, IsAssociatedFunctor q (transportEdge (𝟙 b) (FinPtd.rho 2 i)) (G i)) ∧
        AreNaturallyEquivalent F (lift (G 0) (G 1) ≫ T)

/-- A vertex is a *unit by transport* if it is a value of transport from no points. -/
def IsTransportUnit (q : E ⟶ nerve (B × FinPtd.{max u v})) (b : B)
    (e : transportFibre q b 1 _⦋0⦌) : Prop :=
  ∃ (U : transportFibre q b 0 ⟶ transportFibre q b 1)
    (z : transportFibre q b 0 _⦋0⦌),
    IsAssociatedFunctor q (transportEdge (𝟙 b) (FinPtd.fold 0)) U ∧ U.app _ z = e

variable {q : E ⟶ nerve (B × FinPtd.{max u v})}

variable (hq : IsCoCartesianFibration q)
include hq

/-- A composite of transports along composable edges of the base. -/
theorem areNaturallyEquivalent_transport_comp {a b c : B} {g : a ⟶ b} {h : b ⟶ c} {k : a ⟶ c}
    {l m n : ℕ} {α : FinPtd.of.{max u v} l ⟶ FinPtd.of m} {β : FinPtd.of.{max u v} m ⟶ FinPtd.of n}
    {γ : FinPtd.of.{max u v} l ⟶ FinPtd.of n} (hg : g ≫ h = k) (hα : α ≫ β = γ)
    {F : transportFibre q a l ⟶ transportFibre q b m}
    {G : transportFibre q b m ⟶ transportFibre q c n}
    {H : transportFibre q a l ⟶ transportFibre q c n}
    (hF : IsAssociatedFunctor q (transportEdge g α) F)
    (hG : IsAssociatedFunctor q (transportEdge h β) G)
    (hH : IsAssociatedFunctor q (transportEdge k γ) H) : AreNaturallyEquivalent (F ≫ G) H :=
  hF.areNaturallyEquivalent_comp hq (Prod.hom_ext hg hα) hG hH

/-- Two pairs of composable transports with equal composites give equivalent composites. -/
theorem areNaturallyEquivalent_transport_square {a b b' c : B} {g : a ⟶ b} {h : b ⟶ c}
    {g' : a ⟶ b'} {h' : b' ⟶ c} {l m m' n : ℕ} {α : FinPtd.of.{max u v} l ⟶ FinPtd.of m}
    {β : FinPtd.of.{max u v} m ⟶ FinPtd.of n} {α' : FinPtd.of.{max u v} l ⟶ FinPtd.of m'}
    {β' : FinPtd.of.{max u v} m' ⟶ FinPtd.of n} (hg : g ≫ h = g' ≫ h') (hα : α ≫ β = α' ≫ β')
    {F : transportFibre q a l ⟶ transportFibre q b m}
    {G : transportFibre q b m ⟶ transportFibre q c n}
    {F' : transportFibre q a l ⟶ transportFibre q b' m'}
    {G' : transportFibre q b' m' ⟶ transportFibre q c n}
    (hF : IsAssociatedFunctor q (transportEdge g α) F)
    (hG : IsAssociatedFunctor q (transportEdge h β) G)
    (hF' : IsAssociatedFunctor q (transportEdge g' α') F')
    (hG' : IsAssociatedFunctor q (transportEdge h' β') G') :
    AreNaturallyEquivalent (F ≫ G) (F' ≫ G') := by
  have := hq.1
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (transportEdge (g ≫ h) (α ≫ β))
  exact (areNaturallyEquivalent_transport_comp hq rfl rfl hF hG hH).trans
    (areNaturallyEquivalent_transport_comp hq hg.symm hα.symm hF' hG' hH).symm

/-- Transports along one edge are naturally equivalent. -/
theorem areNaturallyEquivalent_transport {a b : B} {g : a ⟶ b} {m n : ℕ}
    {α : FinPtd.of.{max u v} m ⟶ FinPtd.of n} {F G : transportFibre q a m ⟶ transportFibre q b n}
    (hF : IsAssociatedFunctor q (transportEdge g α) F)
    (hG : IsAssociatedFunctor q (transportEdge g α) G) : AreNaturallyEquivalent F G :=
  hF.areNaturallyEquivalent hq rfl hG

/-- Every edge of the base has a transport. -/
theorem exists_transport {a b : B} (g : a ⟶ b) {m n : ℕ} (α : FinPtd.of.{max u v} m ⟶ FinPtd.of n) :
    ∃ F : transportFibre q a m ⟶ transportFibre q b n,
      IsAssociatedFunctor q (transportEdge g α) F :=
  IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _

namespace IsTransportTensor

variable {b : B}
  (h₂ : ∀ G : Fin 2 → (transportFibre q b 2 ⟶ transportFibre q b 1),
    (∀ i, IsAssociatedFunctor q (transportEdge (𝟙 b) (FinPtd.rho 2 i)) (G i)) →
      IsEquivalence (lift (G 0) (G 1)))

include h₂ in
/-- Tensor products by transport exist. -/
theorem exists_isTransportTensor :
    ∃ T : transportFibre q b 1 ⊗ transportFibre q b 1 ⟶ transportFibre q b 1,
      IsTransportTensor q b T := by
  have := hq.1
  obtain ⟨F, hF⟩ := exists_transport hq (𝟙 b) (FinPtd.fold 2)
  choose G hG using fun i => exists_transport hq (𝟙 b) (FinPtd.rho 2 i)
  obtain ⟨-, -, r, h, -⟩ := h₂ G hG
  refine ⟨r ≫ F, F, G, hF, hG, ?_⟩
  simpa only [Category.assoc, Category.id_comp] using h.comp_right F

/-- The defining equivalence holds for any choice of the transports. -/
theorem fold_equiv {T : transportFibre q b 1 ⊗ transportFibre q b 1 ⟶ transportFibre q b 1}
    (hT : IsTransportTensor q b T)
    {F : transportFibre q b 2 ⟶ transportFibre q b 1}
    (hF : IsAssociatedFunctor q (transportEdge (𝟙 b) (FinPtd.fold 2)) F)
    {G : Fin 2 → (transportFibre q b 2 ⟶ transportFibre q b 1)}
    (hG : ∀ i, IsAssociatedFunctor q (transportEdge (𝟙 b) (FinPtd.rho 2 i)) (G i)) :
    AreNaturallyEquivalent F (lift (G 0) (G 1) ≫ T) := by
  have := hq.1
  obtain ⟨F', G', hF', hG', e⟩ := hT
  exact (areNaturallyEquivalent_transport hq hF hF').trans <| e.trans <|
    ((areNaturallyEquivalent_transport hq (hG' 0) (hG 0)).prod_lift
      (areNaturallyEquivalent_transport hq (hG' 1) (hG 1))).comp_right T

include h₂ in
/-- Tensor products by transport are unique up to natural equivalence. -/
theorem areNaturallyEquivalent
    {T T' : transportFibre q b 1 ⊗ transportFibre q b 1 ⟶ transportFibre q b 1}
    (hT : IsTransportTensor q b T) (hT' : IsTransportTensor q b T') :
    AreNaturallyEquivalent T T' := by
  have := hq.1
  obtain ⟨F, G, hF, hG, e⟩ := id hT
  exact (h₂ G hG).cancel_left (e.symm.trans (fold_equiv hq hT' hF hG))

include h₂ in
/-- The tensor product is commutative. -/
theorem comm {T : transportFibre q b 1 ⊗ transportFibre q b 1 ⟶ transportFibre q b 1}
    (hT : IsTransportTensor q b T) :
    AreNaturallyEquivalent T ((β_ (transportFibre q b 1) (transportFibre q b 1)).hom ≫ T) := by
  have := hq.1
  obtain ⟨F, G, hF, hG, e⟩ := id hT
  let s : FinPtd.of.{max u v} 2 ⟶ FinPtd.of 2 := fun i => some i.rev
  obtain ⟨S, hS⟩ := exists_transport hq (𝟙 b) s
  have hfold : AreNaturallyEquivalent (S ≫ F) F :=
    areNaturallyEquivalent_transport_comp hq (Category.id_comp _) (by funext i; rfl) hS hF hF
  have h₀ : AreNaturallyEquivalent (S ≫ G 0) (G 1) :=
    areNaturallyEquivalent_transport_comp hq (Category.id_comp _)
      (by funext i; fin_cases i <;> rfl) hS (hG 0) (hG 1)
  have h₁ : AreNaturallyEquivalent (S ≫ G 1) (G 0) :=
    areNaturallyEquivalent_transport_comp hq (Category.id_comp _)
      (by funext i; fin_cases i <;> rfl) hS (hG 1) (hG 0)
  refine (h₂ G hG).cancel_left (e.symm.trans (hfold.symm.trans ((e.comp_left S).trans ?_)))
  simpa only [comp_lift_assoc, lift_braiding_hom_assoc] using (h₀.prod_lift h₁).comp_right T

/-- The tensor product is associative. -/
theorem assoc
    (h₃ : ∀ P : Fin 3 → (transportFibre q b 3 ⟶ transportFibre q b 1),
      (∀ i, IsAssociatedFunctor q (transportEdge (𝟙 b) (FinPtd.rho 3 i)) (P i)) →
        IsEquivalence (lift (lift (P 0) (P 1)) (P 2)))
    {T : transportFibre q b 1 ⊗ transportFibre q b 1 ⟶ transportFibre q b 1}
    (hT : IsTransportTensor q b T) :
    AreNaturallyEquivalent (T ▷ (transportFibre q b 1) ≫ T)
      ((α_ (transportFibre q b 1) (transportFibre q b 1) (transportFibre q b 1)).hom ≫
        (transportFibre q b 1) ◁ T ≫ T) := by
  have := hq.1
  obtain ⟨F, G, hF, hG, e⟩ := id hT
  choose P hP using fun i => exists_transport hq (𝟙 b) (FinPtd.rho 3 i)
  let m₀ : FinPtd.of.{max u v} 3 ⟶ FinPtd.of 2 := ![some 0, some 0, some 1]
  let m₁ : FinPtd.of.{max u v} 3 ⟶ FinPtd.of 2 := ![some 0, some 1, some 1]
  let p₀ : FinPtd.of.{max u v} 3 ⟶ FinPtd.of 2 := ![some 0, some 1, none]
  let p₁ : FinPtd.of.{max u v} 3 ⟶ FinPtd.of 2 := ![none, some 0, some 1]
  obtain ⟨A₀, hA₀⟩ := exists_transport hq (𝟙 b) m₀
  obtain ⟨A₁, hA₁⟩ := exists_transport hq (𝟙 b) m₁
  obtain ⟨Q₀, hQ₀⟩ := exists_transport hq (𝟙 b) p₀
  obtain ⟨Q₁, hQ₁⟩ := exists_transport hq (𝟙 b) p₁
  have key {A : transportFibre q b 3 ⟶ transportFibre q b 2}
      {m : FinPtd.of.{max u v} 3 ⟶ FinPtd.of 2}
      (hA : IsAssociatedFunctor q (transportEdge (𝟙 b) m) A) (i : Fin 2) (j : Fin 3)
      (hm : m ≫ FinPtd.rho 2 i = FinPtd.rho 3 j) : AreNaturallyEquivalent (A ≫ G i) (P j) :=
    areNaturallyEquivalent_transport_comp hq (Category.id_comp _) hm hA (hG i) (hP j)
  have keyFold {A Q : transportFibre q b 3 ⟶ transportFibre q b 2}
      {m p : FinPtd.of.{max u v} 3 ⟶ FinPtd.of 2}
      (hA : IsAssociatedFunctor q (transportEdge (𝟙 b) m) A)
      (hQ : IsAssociatedFunctor q (transportEdge (𝟙 b) p) Q) (i : Fin 2) {j k : Fin 3}
      (hm : m ≫ FinPtd.rho 2 i = p ≫ FinPtd.fold 2) (hj : p ≫ FinPtd.rho 2 0 = FinPtd.rho 3 j)
      (hk : p ≫ FinPtd.rho 2 1 = FinPtd.rho 3 k) :
      AreNaturallyEquivalent (A ≫ G i) (lift (P j) (P k) ≫ T) := by
    refine (areNaturallyEquivalent_transport_square hq rfl hm hA (hG i) hQ hF).trans
      ((e.comp_left Q).trans ?_)
    simpa only [comp_lift_assoc] using ((key hQ 0 j hj).prod_lift (key hQ 1 k hk)).comp_right T
  have h₀ : AreNaturallyEquivalent (A₀ ≫ F) (lift (lift (P 0) (P 1) ≫ T) (P 2) ≫ T) := by
    refine (e.comp_left A₀).trans ?_
    simpa only [comp_lift_assoc] using
      ((keyFold hA₀ hQ₀ 0 (j := 0) (k := 1) (by funext i; fin_cases i <;> rfl)
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)).prod_lift
      (key hA₀ 1 2 (by funext i; fin_cases i <;> rfl))).comp_right T
  have h₁ : AreNaturallyEquivalent (A₁ ≫ F) (lift (P 0) (lift (P 1) (P 2) ≫ T) ≫ T) := by
    refine (e.comp_left A₁).trans ?_
    simpa only [comp_lift_assoc] using
      ((key hA₁ 0 0 (by funext i; fin_cases i <;> rfl)).prod_lift
      (keyFold hA₁ hQ₁ 1 (j := 1) (k := 2) (by funext i; fin_cases i <;> rfl)
        (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl))).comp_right T
  have h := h₀.symm.trans ((areNaturallyEquivalent_transport_square hq rfl
    (by funext i; fin_cases i <;> rfl) hA₀ hF hA₁ hF).trans h₁)
  refine (h₃ P hP).cancel_left ?_
  simpa only [lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc]
    using h

include h₂ in
/-- Pullbacks respect tensor products. -/
theorem pullback {c : B} (g : b ⟶ c)
    {T : transportFibre q b 1 ⊗ transportFibre q b 1 ⟶ transportFibre q b 1}
    (hT : IsTransportTensor q b T)
    {T' : transportFibre q c 1 ⊗ transportFibre q c 1 ⟶ transportFibre q c 1}
    (hT' : IsTransportTensor q c T') {F : transportFibre q b 1 ⟶ transportFibre q c 1}
    (hF : IsAssociatedFunctor q (transportEdge g (𝟙 (FinPtd.of 1))) F) :
    AreNaturallyEquivalent (T ≫ F) ((F ⊗ₘ F) ≫ T') := by
  have := hq.1
  obtain ⟨M, G, hM, hG, e⟩ := id hT
  obtain ⟨M', G', hM', hG', e'⟩ := id hT'
  obtain ⟨F₂, hF₂⟩ := exists_transport hq g (𝟙 (FinPtd.of 2))
  have hf := areNaturallyEquivalent_transport_square hq (by simp)
    ((Category.comp_id _).trans (Category.id_comp _).symm) hM hF hF₂ hM'
  have hr (i : Fin 2) : AreNaturallyEquivalent (F₂ ≫ G' i) (G i ≫ F) :=
    areNaturallyEquivalent_transport_square hq (by simp)
      ((Category.id_comp _).trans (Category.comp_id _).symm) hF₂ (hG' i) (hG i) hF
  refine (h₂ G hG).cancel_left ?_
  have h := (e.comp_right F).symm.trans (hf.trans (e'.comp_left F₂))
  rw [Category.assoc] at h
  refine h.trans ?_
  simpa only [comp_lift_assoc, lift_map_assoc] using ((hr 0).prod_lift (hr 1)).comp_right T'

end IsTransportTensor

section Unit

variable {b : B} (h₀ : IsEquivalence (toUnit (transportFibre q b 0)))

omit hq in
include h₀ in
/-- Every map to the fibre over no points is constant up to natural equivalence, at any vertex. -/
theorem areNaturallyEquivalent_const_of_isEquivalence_toUnit {A : SSet.{max u v}}
    (Z : A ⟶ transportFibre q b 0) (z : (transportFibre q b 0) _⦋0⦌) :
    AreNaturallyEquivalent Z (SSet.const z) := by
  obtain ⟨hX, -, r, h, -⟩ := h₀
  have e : ∀ Z' : A ⟶ transportFibre q b 0,
      AreNaturallyEquivalent Z' (toUnit A ≫ r) := fun Z' => by
    have := h.comp_left Z'
    rwa [Category.comp_id, ← Category.assoc Z', comp_toUnit] at this
  exact (e Z).trans (e _).symm

include h₀ in
/-- Units by transport exist. -/
theorem exists_isTransportUnit :
    ∃ e : (transportFibre q b 1) _⦋0⦌, IsTransportUnit q b e := by
  obtain ⟨-, -, r, -, -⟩ := h₀
  obtain ⟨U, hU⟩ := exists_transport hq (𝟙 b) (FinPtd.fold 0)
  exact ⟨_, U, r.app _ ((toUnit (Δ[0] : SSet.{max u v})).app _
    (SSet.stdSimplex.obj₀Equiv.symm 0)), hU, rfl⟩

include h₀ in
/-- A unit is neutral on the left. -/
theorem IsTransportTensor.unit_left
    {T : transportFibre q b 1 ⊗ transportFibre q b 1 ⟶ transportFibre q b 1}
    (hT : IsTransportTensor q b T) {x : (transportFibre q b 1) _⦋0⦌}
    (hx : IsTransportUnit q b x) :
    AreNaturallyEquivalent (lift (SSet.const x) (𝟙 (transportFibre q b 1)) ≫ T)
      (𝟙 (transportFibre q b 1)) := by
  have := hq.1
  obtain ⟨U, z, hU, rfl⟩ := hx
  obtain ⟨F, G, hF, hG, e⟩ := id hT
  let i : FinPtd.of.{max u v} 1 ⟶ FinPtd.of 2 := fun _ => some 1
  let n : FinPtd.of.{max u v} 1 ⟶ FinPtd.of 0 := fun _ => none
  obtain ⟨J, hJ⟩ := exists_transport hq (𝟙 b) i
  obtain ⟨Z, hZ⟩ := exists_transport hq (𝟙 b) n
  obtain ⟨I, hI⟩ := exists_transport hq (𝟙 b) (𝟙 (FinPtd.of 1))
  have hId : AreNaturallyEquivalent I (𝟙 (transportFibre q b 1)) :=
    IsAssociatedFunctor.areNaturallyEquivalent_edgeMk_id hq hI
  have h₁ : AreNaturallyEquivalent (J ≫ G 1) (𝟙 (transportFibre q b 1)) :=
    (areNaturallyEquivalent_transport_comp hq (Category.id_comp _)
      (by funext j; fin_cases j; rfl) hJ (hG 1) hI).trans hId
  have h₀' : AreNaturallyEquivalent (J ≫ G 0) (SSet.const (U.app _ z)) := by
    refine (areNaturallyEquivalent_transport_square hq rfl
      (by funext j; fin_cases j; rfl) hJ (hG 0) hZ hU).trans ?_
    simpa only [SSet.const_comp] using
      (areNaturallyEquivalent_const_of_isEquivalence_toUnit h₀ Z z).comp_right U
  refine AreNaturallyEquivalent.trans ?_ ((areNaturallyEquivalent_transport_comp hq
    (Category.id_comp _) (by funext j; fin_cases j; rfl) hJ hF hI).trans hId)
  exact ((h₀'.prod_lift h₁).comp_right T).symm.trans
    (by simpa only [comp_lift_assoc] using (e.comp_left J).symm)

/-- Pullbacks preserve units. -/
theorem IsTransportUnit.pullback {c : B}
    (hc : IsEquivalence (toUnit (transportFibre q c 0))) (g : b ⟶ c)
    {x : (transportFibre q b 1) _⦋0⦌} (hx : IsTransportUnit q b x)
    {y : (transportFibre q c 1) _⦋0⦌} (hy : IsTransportUnit q c y)
    {F : transportFibre q b 1 ⟶ transportFibre q c 1}
    (hF : IsAssociatedFunctor q (transportEdge g (𝟙 (FinPtd.of 1))) F) :
    ∃ e : SSet.Edge (F.app _ x) y, IsInvertibleEdge e := by
  have := hq.1
  obtain ⟨U, z, hU, rfl⟩ := hx
  obtain ⟨U', z', hU', rfl⟩ := hy
  obtain ⟨F₀, hF₀⟩ := exists_transport hq g (𝟙 (FinPtd.of 0))
  have h : AreNaturallyEquivalent (U ≫ F) (SSet.const (U'.app _ z')) := by
    refine (areNaturallyEquivalent_transport_square hq (by simp)
      ((Category.comp_id _).trans (Category.id_comp _).symm) hU hF hF₀ hU').trans ?_
    simpa only [SSet.const_comp] using
      (areNaturallyEquivalent_const_of_isEquivalence_toUnit hc F₀ z').comp_right U'
  have key := h.exists_edge z
  rw [show (SSet.const (U'.app _ z')).app _ z = U'.app _ z' from const_app_zero ..] at key
  exact key

end Unit

end InfinityCat
