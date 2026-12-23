/-
Products of 1-morphisms out of the unit of a bicategory of 2-vector spaces.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.FoldLinear
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellySemisimple

/-!
# Products of 1-morphisms out of the unit are Kelly products

The product of the members of a family of 1-morphisms out of the unit is linear in each member, and
the products of simple 1-morphisms are the simple ones: composition with the product of the dual
1-morphisms is faithful on their morphisms, and turns them into the unit or zero.

## Main results

* `FurtherProofs.CatC.IsSimpleBasis.of_exists_ne_zero`: a criterion for bases of simple objects.
* `FurtherProofs.CatC.IsFold.exists_isKelly`: the product is a Kelly product.
-/

open CategoryTheory CategoryTheory.Limits Bicategory

namespace FurtherProofs.CatC

/-- A family of simple objects to which every simple object of a semisimple category has a morphism
is a basis. -/
theorem IsSimpleBasis.of_exists_ne_zero {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {σ τ : Type*} {s : σ → C} (hs : IsSimpleBasis s) {t : τ → C} (h₀ : ∀ r, 𝟙 (t r) ≠ 0)
    (h₁ : ∀ r (f : t r ⟶ t r), ∃ z : ℂ, f = z • 𝟙 (t r))
    (h₂ : ∀ r r', r ≠ r' → ∀ f : t r ⟶ t r', f = 0) (h₃ : ∀ m, ∃ r, ∃ f : s m ⟶ t r, f ≠ 0) :
    IsSimpleBasis t := by
  have key (m : σ) : ∃ r, Nonempty (s m ≅ t r) := by
    obtain ⟨r, f, hf⟩ := h₃ m
    obtain ⟨g, hg⟩ := hs.exists_comp_comp_eq f
    obtain ⟨z, hz⟩ := hs.exists_smul m (f ≫ g)
    obtain ⟨w, hw⟩ := h₁ r (g ≫ f)
    have hz' : z • f = f := by
      rw [← Category.assoc, hz] at hg
      simpa using hg
    have hw' : w • f = f := by
      rw [hw] at hg
      simpa using hg
    have h {z : ℂ} (hz : z • f = f) : z = 1 := by
      by_contra hz'
      have h : (z - 1) • f = 0 := by rw [sub_smul, hz, one_smul, sub_self]
      exact hf ((smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hz'))
    exact ⟨r, ⟨⟨f, g, by rw [hz, h hz', one_smul], by rw [hw, h hw', one_smul]⟩⟩⟩
  choose r e using key
  refine ⟨h₀, h₁, h₂, fun x => ?_⟩
  obtain ⟨n, k, i, p, hip, hip', h⟩ := hs.exists_sum x
  exact ⟨n, fun l => r (k l), fun l => (e (k l)).some.inv ≫ i l, fun l => p l ≫ (e (k l)).some.hom,
    fun l => by simp [reassoc_of% hip l], fun l l' hl => by simp [reassoc_of% hip' l l' hl],
    by simpa using h⟩

variable {B C : Type} [Bicategory.{0, 0} B] [Bicategory.{0, 0} C] {e : B} {e' : C}
  [Preadditive (e' ⟶ e')] [Linear ℂ (e' ⟶ e')] {ι : Type} {S : Set ι} {R : ι → B → C → Prop}
  {P : ∀ j, HomFunctor B C (R j)} {T : B → C → Prop} {G : HomFunctor B C T}

/-- The product is a functor of the members. -/
theorem IsFold.exists_functor (h : IsFold e e' S P G) (hC : IsTwoVect e') {y : B} {y₁ : ι → C}
    {y' : C} (hy : ∀ j, R j y (y₁ j)) (hy' : T y y') [∀ j, Preadditive (e' ⟶ y₁ j)]
    [∀ j, Linear ℂ (e' ⟶ y₁ j)] [Preadditive (e' ⟶ y')] [Linear ℂ (e' ⟶ y')]
    (hs : ∀ j (u : e' ⟶ y₁ j) (z : ℂ), z • 𝟙 u = scalar u z)
    (hs' : ∀ (u : e' ⟶ y') (z : ℂ), z • 𝟙 u = scalar u z) :
    ∃ q : (∀ j, e' ⟶ y₁ j) ⥤ (e' ⟶ y'), Nonempty (Functor.pi' (fun j =>
      (P j).functor (h.unit j) (hy j)) ⋙ q ≅ G.functor h.fold_unit hy') ∧
        (∀ i ∈ S, ∀ φ, IsSlot (A := fun j => e' ⟶ y₁ j) i φ →
          ∃ _ : (φ ⋙ q).Additive, (φ ⋙ q).Linear ℂ) ∧
            ∀ {a b : ∀ j, e' ⟶ y₁ j} (f : a ⟶ b), (∀ i ∈ S, IsIso (f i)) → IsIso (q.map f) := by
  have := h.isEquivalence h.unit hy
  let Φ := Functor.pi' fun j => (P j).functor (h.unit j) (hy j)
  let ε : Φ.inv ⋙ Φ ≅ 𝟭 _ := Φ.asEquivalence.counitIso
  refine ⟨Φ.inv ⋙ G.functor h.fold_unit hy', ⟨Functor.isoWhiskerRight
    Φ.asEquivalence.unitIso.symm (G.functor h.fold_unit hy')⟩, fun i hi φ hφ => ?_,
      fun {a b} f hf => ?_⟩
  · have e (j : ι) : (φ ⋙ Φ.inv) ⋙ (P j).functor (h.unit j) (hy j) ≅ φ ⋙ Pi.eval _ j :=
      Functor.isoWhiskerLeft φ (Functor.isoWhiskerRight ε (Pi.eval _ j))
    refine h.exists_linear hC hy hy' hs hs' hi (φ ⋙ Φ.inv) ?_ fun j hj => ?_
    · have e' := e i ≪≫ hφ.eval.some
      have := Functor.additive_of_iso e'.symm
      exact ⟨this, Functor.linear_of_iso ℂ e'.symm⟩
    · obtain ⟨c, ⟨e'⟩⟩ := hφ.const j hj
      exact ⟨c, ⟨e j ≪≫ e'⟩⟩
  · refine h.isIso_map h.unit hy _ _ _ fun j hj => ?_
    have := hf j hj
    exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight ε (Pi.eval _ j)) f).2 this

/-- Functors on the 1-morphisms preserve and reflect whiskerings that are invertible. -/
theorem HomFunctor.isIso_map_whiskerLeft_iff {R : B → C → Prop} (F : HomFunctor B C R) {a b c : B}
    {a' b' c' : C} (ha : R a a') (hb : R b b') (hc : R c c') (f : a ⟶ b) {g g' : b ⟶ c}
    (ψ : g ⟶ g') : IsIso ((F.functor ha hc).map (f ◁ ψ)) ↔
      IsIso ((F.functor ha hb).obj f ◁ (F.functor hb hc).map ψ) := by
  have h := F.compIso_right ha hb hc f ψ
  have h₁ := (isIso_comp_right_iff ((F.functor ha hb).obj f ◁ (F.functor hb hc).map ψ)
    (F.compIso ha hb hc f g').hom)
  have h₂ := (isIso_comp_left_iff (F.compIso ha hb hc f g).hom ((F.functor ha hc).map (f ◁ ψ)))
  rw [← h₁, ← h₂, h]

/-- Whiskering with the image of `p` is faithful on the morphisms out of the image of `u`, if `u` is
a summand of itself through `p`. -/
theorem HomFunctor.whiskerRight_injective {R : B → C → Prop} (F : HomFunctor B C R) {a b : B}
    {a' b' : C} (ha : R a a') (hb : R b b') {u : a ⟶ b} {p : b ⟶ a} (d : p ≫ u ⟶ 𝟙 b)
    (hd : IsIso ((F.functor ha hb).map (u ◁ d))) {w : a' ⟶ b'} :
    Function.Injective fun g : (F.functor ha hb).obj u ⟶ w => g ▷ (F.functor hb ha).obj p := by
  intro g g' h
  have := (F.isIso_map_whiskerLeft_iff ha hb hb u d).1 hd
  have h₁ {x x' : b' ⟶ b'} (e : x ≅ x') (hx : g ▷ x = g' ▷ x) : g ▷ x' = g' ▷ x' := by
    rw [← cancel_epi ((F.functor ha hb).obj u ◁ e.hom), whisker_exchange, whisker_exchange, hx]
  have h₂ : g ▷ ((F.functor hb ha).obj p ≫ (F.functor ha hb).obj u) =
      g' ▷ ((F.functor hb ha).obj p ≫ (F.functor ha hb).obj u) := by
    rw [whiskerRight_comp, whiskerRight_comp]
    exact congrArg (fun k => (α_ _ _ _).inv ≫ k ▷ _ ≫ (α_ _ _ _).hom) h
  have h₃ : g ▷ (F.functor hb hb).obj (𝟙 b) = g' ▷ (F.functor hb hb).obj (𝟙 b) := by
    rw [← cancel_epi ((F.functor ha hb).obj u ◁ (F.functor hb hb).map d), whisker_exchange,
      whisker_exchange, h₁ (F.compIso hb ha hb p u) h₂]
  have h₄ := h₁ (F.idIso hb) h₃
  simpa using h₄

/-- In a sum of objects, the inclusion of a summand splits on this summand. -/
theorem IsTwoVect.isIso_whiskerLeft (hC : IsTwoVect e') {a : C} {n : ℕ} {i : Fin n → (e' ⟶ a)}
    {p : Fin n → (a ⟶ e')} (h : ∀ s t, s ≠ t → Nonempty (IsInitial (i s ≫ p t)))
    {c : ∀ s, p s ≫ i s ⟶ 𝟙 a} (hc : IsColimit (Cofan.mk (𝟙 a) c)) (t : Fin n) :
    IsIso (i t ◁ c t) := by
  have hl := @hC.isLeftAdjoint
  have hr := @hC.isRightAdjoint
  have := isIso_of_isInitial (isColimitLeft hc (i t)) (t := t) fun s hs =>
    ⟨((h t s hs.symm).some.isInitialObj (postcomp e' (i s)) _).ofIso (α_ _ _ _)⟩
  exact IsIso.of_isIso_comp_right _ (ρ_ (i t)).hom

/-- If the members of `u` in `S` are summands of themselves through `p`, then there is a 1-morphism
with members `p` such that composition with it is faithful on the morphisms out of the product of
`u`. -/
theorem IsFold.exists_dual (h : IsFold e e' S P G) (hC : IsTwoVect e') {y : B} {y₁ : ι → C}
    {y' : C} (hy : ∀ j, R j y (y₁ j)) (hy' : T y y') {u : e ⟶ y} {i : ∀ j : S, e' ⟶ y₁ j}
    (hu : ∀ j : S, Nonempty (((P j).functor (h.unit j) (hy j)).obj u ≅ i j))
    {p : ∀ j : S, y₁ j ⟶ e'} (c : ∀ j : S, p j ≫ i j ⟶ 𝟙 (y₁ j)) (hc : ∀ j, IsIso (i j ◁ c j)) :
    ∃ v : y ⟶ e, (∀ j : S, Nonempty (((P j).functor (hy j) (h.unit j)).obj v ≅ p j)) ∧
      ∀ w, Function.Injective fun g : (G.functor h.fold_unit hy').obj u ⟶ w =>
        g ▷ (G.functor hy' h.fold_unit).obj v := by
  have key (j : ι) : ∃ (q : y₁ j ⟶ e') (d : q ≫ ((P j).functor (h.unit j) (hy j)).obj u ⟶ 𝟙 _),
      ∀ hj : j ∈ S, q = p ⟨j, hj⟩ ∧ IsIso (((P j).functor (h.unit j) (hy j)).obj u ◁ d) := by
    by_cases hj : j ∈ S
    · obtain ⟨k⟩ := hu ⟨j, hj⟩
      have := hc ⟨j, hj⟩
      refine ⟨p ⟨j, hj⟩, p ⟨j, hj⟩ ◁ k.hom ≫ c ⟨j, hj⟩, fun _ => ⟨rfl, ?_⟩⟩
      have : IsIso (((P j).functor (h.unit j) (hy j)).obj u ◁ c ⟨j, hj⟩) := by
        rw [← isIso_comp_right_iff _ (k.hom ▷ 𝟙 (y₁ j)), whisker_exchange]
        infer_instance
      rw [whiskerLeft_comp]
      infer_instance
    · have := hC.isLeftAdjoint (((P j).functor (h.unit j) (hy j)).obj u)
      exact ⟨_, (Bicategory.Adjunction.ofIsLeftAdjoint _).counit, fun h => absurd h hj⟩
  choose q d hq using key
  obtain ⟨v, hv⟩ := h.exists_iso hy h.unit q
  have := h.isEquivalence hy hy
  obtain ⟨d', hd⟩ := (Functor.pi' fun j => (P j).functor (hy j) (hy j)).map_surjective
    (X := v ≫ u) (Y := 𝟙 y) fun j => ((P j).compIso (hy j) (h.unit j) (hy j) v u).inv ≫
      (hv j).some.hom ▷ _ ≫ d j ≫ ((P j).idIso (hy j)).inv
  refine ⟨v, fun j => (hq j j.2).1 ▸ hv j, fun w => G.whiskerRight_injective _ _ d'
    (h.isIso_map h.unit hy _ _ _ fun j hj => ?_)⟩
  have := (hq j hj).2
  have h₁ : ((P j).functor (hy j) (hy j)).map d' =
      ((P j).compIso (hy j) (h.unit j) (hy j) v u).inv ≫ (hv j).some.hom ▷ _ ≫ d j ≫
        ((P j).idIso (hy j)).inv := congrFun hd j
  rw [HomFunctor.isIso_map_whiskerLeft_iff _ _ (hy j), h₁, whiskerLeft_comp, whiskerLeft_comp,
    whiskerLeft_comp]
  infer_instance

omit [Linear ℂ (e' ⟶ e')] in
/-- The product of endomorphisms of the unit is trivial if those in `S` are. -/
theorem IsFold.nonempty_iso_id (h : IsFold e e' S P G) {x : e ⟶ e}
    (hx : ∀ j ∈ S, Nonempty (((P j).functor (h.unit j) (h.unit j)).obj x ≅ 𝟙 e')) :
    Nonempty ((G.functor h.fold_unit h.fold_unit).obj x ≅ 𝟙 e') := by
  classical
  have := h.isEquivalence h.unit h.unit
  obtain ⟨f, hf⟩ := (Functor.pi' fun j => (P j).functor (h.unit j) (h.unit j)).map_surjective
    (X := x) (Y := 𝟙 e) fun j =>
      if hj : j ∈ S then (hx j hj).some.hom ≫ ((P j).idIso (h.unit j)).inv else
        (0 : _ ⟶ 𝟙 e') ≫ ((P j).idIso (h.unit j)).inv
  have := h.isIso_map h.unit h.unit h.fold_unit h.fold_unit f fun j hj => by
    have h' := congrFun hf j
    rw [dif_pos hj] at h'
    rw [show ((P j).functor (h.unit j) (h.unit j)).map f = _ from h']
    exact inferInstanceAs (IsIso ((hx j hj).some ≪≫ ((P j).idIso (h.unit j)).symm).hom)
  exact ⟨asIso ((G.functor h.fold_unit h.fold_unit).map f) ≪≫ G.idIso h.fold_unit⟩

/-- The product of endomorphisms of the unit is zero if one of those in `S` is. -/
theorem IsFold.id_eq_zero (h : IsFold e e' S P G) (hC : IsTwoVect e') {x : e ⟶ e} {j : ι}
    (hj : j ∈ S) (hx : 𝟙 (((P j).functor (h.unit j) (h.unit j)).obj x) = 0) :
    𝟙 ((G.functor h.fold_unit h.fold_unit).obj x) = 0 := by
  obtain ⟨q, ⟨ε⟩, hq, hq'⟩ := h.exists_functor hC h.unit h.fold_unit (fun _ => hC.smul_id)
    hC.smul_id
  let a := (Functor.pi' fun j => (P j).functor (h.unit j) (h.unit j)).obj x
  obtain ⟨L, hL⟩ := exists_multilinearMap hq hq' a a
  have h₁ : 𝟙 (q.obj a) = 0 := by
    rw [← q.map_id, ← hL]
    exact L.map_coord_zero ⟨j, hj⟩ hx
  rw [← cancel_epi (ε.hom.app x), comp_zero, Category.comp_id, ← Category.id_comp (ε.hom.app x)]
  exact (congrArg (· ≫ ε.hom.app x) h₁).trans zero_comp

/-- There are morphisms from every 1-morphism out of the unit to products of simple ones. -/
theorem IsFold.id_eq_zero_of_forall [Finite ι] (h : IsFold e e' S P G) (hC : IsTwoVect e') {y : B}
    {y₁ : ι → C} {y' : C} (hy : ∀ j, R j y (y₁ j)) (hy' : T y y') [∀ j, Preadditive (e' ⟶ y₁ j)]
    [∀ j, Linear ℂ (e' ⟶ y₁ j)] [Preadditive (e' ⟶ y')] [Linear ℂ (e' ⟶ y')]
    (hs : ∀ j (u : e' ⟶ y₁ j) (z : ℂ), z • 𝟙 u = scalar u z)
    (hs' : ∀ (u : e' ⟶ y') (z : ℂ), z • 𝟙 u = scalar u z) {σ : S → Type}
    {i : ∀ j : S, σ j → (e' ⟶ y₁ j)} (hi : ∀ j, IsSimpleBasis (i j)) {u : (∀ j, σ j) → (e ⟶ y)}
    (hu : ∀ r (j : S), Nonempty (((P j).functor (h.unit j) (hy j)).obj (u r) ≅ i j (r j)))
    {w : e' ⟶ y'} (hw : ∀ r (f : w ⟶ (G.functor h.fold_unit hy').obj (u r)), f = 0) :
    𝟙 w = 0 := by
  obtain ⟨q, ⟨ε⟩, hq, hq'⟩ := h.exists_functor hC hy hy' hs hs'
  obtain ⟨x, p, ⟨r⟩⟩ := h.exists_retract hC hy
  let K := (G.functor h.fold_unit hy').obj x
  have h₁ (f : w ⟶ K) : f = 0 := by
    let Φ := Functor.pi' fun j => (P j).functor (h.unit j) (hy j)
    obtain ⟨κ, _, r, a, b, hab⟩ := exists_sum_map (E := e' ⟶ y') hi (c := fun r => Φ.obj (u r)) hu
      (Φ.obj x)
    have h₂ k : f ≫ ε.inv.app x ≫ q.map (b k) = 0 := by
      rw [← cancel_mono (ε.hom.app (u (r k))), zero_comp]
      exact hw _ _
    rw [← cancel_mono (ε.inv.app x), zero_comp, ← Category.comp_id (f ≫ ε.inv.app x)]
    refine (congrArg ((f ≫ ε.inv.app x) ≫ ·)
      (hab q (exists_multilinearMap hq hq' _ _)).symm).trans ?_
    simp [Preadditive.comp_sum, reassoc_of% h₂]
  have h₂ (f : w ⟶ (w ≫ (G.functor hy' h.fold_unit).obj p) ≫ K) : f = 0 := by
    obtain ⟨n, -, a, b, -, -, hab⟩ := hC.isSimpleBasis.exists_sum
      (w ≫ (G.functor hy' h.fold_unit).obj p)
    obtain ⟨_, _⟩ := hC.exists_linear_postcomp hC.smul_id hs' K
    have h₃ k : f ≫ b k ▷ K = 0 := by
      rw [← cancel_mono (λ_ K).hom, zero_comp]
      exact h₁ _
    have h₄ : ∑ k, b k ▷ K ≫ a k ▷ K = 𝟙 _ := by
      simp only [← comp_whiskerRight]
      exact ((postcomp e' K).map_sum (fun k => b k ≫ a k) Finset.univ).symm.trans
        ((congrArg (· ▷ K) hab).trans (id_whiskerRight _ _))
    rw [← Category.comp_id f, ← h₄, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [reassoc_of% h₃ k, zero_comp]
  let r' : Retract (𝟙 y') ((G.functor hy' h.fold_unit).obj p ≫ K) :=
    ((Retract.ofIso (G.idIso hy').symm).trans (r.map (G.functor hy' hy'))).trans
      (.ofIso (G.compIso hy' h.fold_unit hy' p x).symm)
  have h₃ : (retractPostcomp e' r').i.app w = 0 :=
    (cancel_mono (α_ w ((G.functor hy' h.fold_unit).obj p) K).inv).1 ((h₂ _).trans zero_comp.symm)
  exact (NatTrans.congr_app (retractPostcomp e' r').retract w).symm.trans
    ((congrArg (· ≫ (retractPostcomp e' r').r.app w) h₃).trans zero_comp)

/-- The product of 1-morphisms out of the unit is a Kelly product. -/
theorem IsFold.exists_isKelly [Finite ι] (h : IsFold e e' S P G) (hC : IsTwoVect e') {y : B}
    {y₁ : ι → C} {y' : C} (hy : ∀ j, R j y (y₁ j)) (hy' : T y y') [∀ j, Preadditive (e' ⟶ y₁ j)]
    [∀ j, Linear ℂ (e' ⟶ y₁ j)] [Preadditive (e' ⟶ y')] [Linear ℂ (e' ⟶ y')]
    (hs : ∀ j (u : e' ⟶ y₁ j) (z : ℂ), z • 𝟙 u = scalar u z)
    (hs' : ∀ (u : e' ⟶ y') (z : ℂ), z • 𝟙 u = scalar u z) :
    ∃ q : (∀ j, e' ⟶ y₁ j) ⥤ (e' ⟶ y'), Nonempty (Functor.pi' (fun j =>
      (P j).functor (h.unit j) (hy j)) ⋙ q ≅ G.functor h.fold_unit hy') ∧ IsKelly S q := by
  classical
  obtain ⟨q, ⟨ε⟩, hq, hq'⟩ := h.exists_functor hC hy hy' hs hs'
  refine ⟨q, ⟨ε⟩, ?_⟩
  have hfc (a : C) : HasFiniteColimits (e' ⟶ a) := by
    obtain ⟨-, -, -, h, -⟩ := hC.exists_linear a
    exact h
  choose n i p ψ h0 c hc using fun j => hC.exists_sum (y₁ j)
  have hi j := hC.isSimpleBasis_of_isColimit (hs j) (ψ j) (h0 j) (hc j).some
  have hU (r : ∀ j : S, Fin (n j)) : ∃ u : e ⟶ y, ∀ j : S,
      Nonempty (((P j).functor (h.unit j) (hy j)).obj u ≅ i j (r j)) := by
    obtain ⟨u, hu⟩ := h.exists_iso h.unit hy fun j => if hj : j ∈ S then i j (r ⟨j, hj⟩) else ⊥_ _
    exact ⟨u, fun j => ⟨(hu j).some ≪≫ eqToIso (dif_pos j.2)⟩⟩
  choose U hU using hU
  refine isKelly_of_isSimpleBasis (t := fun r => (G.functor h.fold_unit hy').obj (U r))
    (s := fun j => i j) (fun j => hi j) hq hq' ?_ fun r a ha => ?_
  · choose V hV hV' using fun r => h.exists_dual hC hy hy' (hU r) (fun j => c j (r j))
      fun j => hC.isIso_whiskerLeft (h0 j) (hc j).some (r j)
    obtain ⟨m, i', p', ψ', h0', c', ⟨hc'⟩⟩ := hC.exists_sum y'
    have hi' := hC.isSimpleBasis_of_isColimit hs' ψ' h0' hc'
    have θ r r' := G.compIso h.fold_unit hy' h.fold_unit (U r) (V r')
    have hθ r : Nonempty ((G.functor h.fold_unit hy').obj (U r) ≫
        (G.functor hy' h.fold_unit).obj (V r) ≅ 𝟙 e') := by
      obtain ⟨k⟩ := h.nonempty_iso_id (x := U r ≫ V r) fun j hj =>
        ⟨((P j).compIso (h.unit j) (hy j) (h.unit j) _ _).symm ≪≫
          whiskerRightIso (hU r ⟨j, hj⟩).some _ ≪≫ whiskerLeftIso _ (hV r ⟨j, hj⟩).some ≪≫
            (ψ j _).some⟩
      exact ⟨θ r r ≪≫ k⟩
    have hp r := hC.exists_linear_postcomp hs' hC.smul_id ((G.functor hy' h.fold_unit).obj (V r))
    refine hi'.of_exists_ne_zero (fun r hr => ?_) (fun r f => ?_) (fun r r' hr f => ?_) fun m => ?_
    · obtain ⟨k⟩ := hθ r
      obtain ⟨_, -⟩ := hp r
      have h₁ : 𝟙 ((G.functor h.fold_unit hy').obj (U r) ≫
          (G.functor hy' h.fold_unit).obj (V r)) = 0 := by
        rw [← id_whiskerRight, hr]
        exact (postcomp e' _).map_zero _ _
      refine hC.isSimpleBasis.id_ne_zero () ?_
      rw [← k.inv_hom_id, ← Category.id_comp k.hom, h₁, zero_comp, comp_zero]
    · obtain ⟨k⟩ := hθ r
      obtain ⟨_, _⟩ := hp r
      obtain ⟨z, hz⟩ := hC.isSimpleBasis.exists_smul () (k.inv ≫ f ▷ _ ≫ k.hom)
      refine ⟨z, hV' r _ ?_⟩
      rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at hz
      have h₁ : (z • 𝟙 ((G.functor h.fold_unit hy').obj (U r))) ▷
          (G.functor hy' h.fold_unit).obj (V r) = z • 𝟙 _ :=
        ((postcomp e' _).map_smul z (𝟙 _)).trans (congrArg (z • ·) (id_whiskerRight _ _))
      exact hz.trans (Eq.trans (by simp) h₁.symm)
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hr
      have h₁ := h.id_eq_zero hC (x := U r' ≫ V r) j.2 (((h0 j _ _ (Ne.symm hj)).some.ofIso
        ((whiskerRightIso (hU r' j).some _ ≪≫ whiskerLeftIso _ (hV r j).some).symm ≪≫
          (P j).compIso (h.unit j) (hy j) (h.unit j) _ _)).hom_ext _ _)
      have h₂ : 𝟙 ((G.functor h.fold_unit hy').obj (U r') ≫
          (G.functor hy' h.fold_unit).obj (V r)) = 0 := by
        rw [← (θ r' r).hom_inv_id, ← Category.id_comp (θ r' r).inv, h₁, zero_comp, comp_zero]
      refine hV' r _ ?_
      refine ((Category.comp_id _).symm.trans ?_).trans (Category.comp_id _)
      rw [h₂, comp_zero, comp_zero]
    · by_contra! hm
      exact hi'.id_ne_zero m (h.id_eq_zero_of_forall hC hy hy' hs hs' (i := fun j => i j)
        (fun j => hi j) hU hm)
  · let f : a ⟶ (Functor.pi' fun j => (P j).functor (h.unit j) (hy j)).obj (U r) := fun j =>
      if hj : j ∈ S then (ha ⟨j, hj⟩).some.hom ≫ (hU r ⟨j, hj⟩).some.inv else 0
    have := hq' f fun j hj => by
      simp only [f, hj, dif_pos]
      exact inferInstanceAs (IsIso ((ha ⟨j, hj⟩).some ≪≫ (hU r ⟨j, hj⟩).some.symm).hom)
    exact ⟨asIso (q.map f) ≪≫ ε.app (U r)⟩

end FurtherProofs.CatC
