/-
The value at halves of the Kirby colour as a colimit over all cables under crossings and dotted
cups.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.StageMoves
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Value

/-!
# Halves of the Kirby colour as colimits over cables

In a bidegree the value of an extended multilinear functor at a tuple of halves `ω_(m l)` of the
Kirby colour receives a map from the value at each tuple of tensor powers with `m l + 2 r l`
strands.  These maps are unchanged by crossings and dotted cups, and they are universal among
such maps: the value is the cabled colimit of Manolescu and Neithalath.

## Main definitions

* `FoamCat.KirbyColour.cableStage`: the map from a tuple of tensor powers.
* `FoamCat.KirbyColour.IsCableCocone`: maps unchanged by crossings and dotted cups.

## Main results

* `FoamCat.KirbyColour.isCableCocone_cableStage`: the stages are such maps.
* `FoamCat.KirbyColour.existsUnique_cableStage_desc`: they are universal.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k]

/-- The tuple of tensor powers with `m l + 2 r l` strands, shifted down by their numbers. -/
abbrev cablePowers (k : Type) [CommRing k] (m r : Fin n → ℕ) : Fin n → ShiftedDottedTL k :=
  powers k (fun l => -((m l + 2 * r l : ℕ) : ℤ)) fun l => m l + 2 * r l

/-- A crossing of two neighbouring strands of one component. -/
def crossingAt (m r : Fin n → ℕ) (l : Fin n) (a b : ℕ) (h : a + 2 + b = m l + 2 * r l) :
    cablePowers k m r ⟶ cablePowers k m r :=
  Function.update (𝟙 (cablePowers k m r) : ∀ i, cablePowers k m r i ⟶ cablePowers k m r i) l
    (strandCrossing _ a b h)

/-- A dotted cup on the right of the strands of one component. -/
def raiseAt (m r r' : Fin n → ℕ) (l : Fin n) (h : r' = Function.update r l (r l + 1)) :
    cablePowers k m r ⟶ cablePowers k m r' :=
  fun i => if hi : i = l then
      eqToHom (by subst hi; rfl) ≫
        ShiftedDottedTL.dottedCup (t := -((m l + 2 * r l : ℕ) : ℤ))
          (s := -((m l + 2 * (r l + 1) : ℕ) : ℤ)) (m l + 2 * r l) (by push_cast; ring) ≫
        eqToHom (by subst hi; subst h; simp [cablePowers, powers, mul_add]; ring_nf)
    else eqToHom (by subst h; simp [cablePowers, powers, hi])

section Casts

variable [CharZero k] {M j j' : ℕ}

/-- A dotted cup between renamed stages is absorbed. -/
theorem cast_dottedCup_comp_colourStage (hj : j + 1 = j')
    (e₁ : ShiftedDottedTL.obj k (-((M + 2 * j : ℕ) : ℤ)) (M + 2 * j) =
      ShiftedDottedTL.obj k (-((M + 2 * j : ℕ) : ℤ)) (M + 2 * j))
    (e₂ : ShiftedDottedTL.obj k (-((M + 2 * (j + 1) : ℕ) : ℤ)) (M + 2 * (j + 1)) =
      ShiftedDottedTL.obj k (-((M + 2 * j' : ℕ) : ℤ)) (M + 2 * j')) :
    (colourEmbedding k).map (eqToHom e₁ ≫ ShiftedDottedTL.dottedCup
        (t := -((M + 2 * j : ℕ) : ℤ)) (s := -((M + 2 * (j + 1) : ℕ) : ℤ)) (M + 2 * j)
        (by push_cast; ring) ≫ eqToHom e₂) ≫ colourStage k M j' = colourStage k M j := by
  subst hj
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact dottedCup_comp_colourStage _ _

/-- A renamed stage is the stage. -/
theorem cast_comp_colourStage (hj : j = j')
    (e : ShiftedDottedTL.obj k (-((M + 2 * j : ℕ) : ℤ)) (M + 2 * j) =
      ShiftedDottedTL.obj k (-((M + 2 * j' : ℕ) : ℤ)) (M + 2 * j')) :
    (colourEmbedding k).map (eqToHom e) ≫ colourStage k M j' = colourStage k M j := by
  subst hj
  exact (congrArg (CategoryStruct.comp · _) ((colourEmbedding k).map_id _)).trans
    (Category.id_comp _)

end Casts

variable [CharZero k] (Φ : MultilinearFunctor k n)

/-- Maps from all cables that crossings and dotted cups do not change. -/
structure IsCableCocone (p : ℤ × ℤ) (m : Fin n → ℕ) {Z : ModuleCat.{0} k}
    (g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z) : Prop where
  /-- Crossings change nothing. -/
  crossing : ∀ r l a b h, Φ.toFunctor.map (crossingAt m r l a b h) p ≫ g r = g r
  /-- Dotted cups change nothing. -/
  raise : ∀ r r' l h, Φ.toFunctor.map (raiseAt m r r' l h) p ≫ g r' = g r

variable {Φ} {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
  (hΨ : IsColourExtension Φ.toFunctor Ψ) (p : ℤ × ℤ) (m : Fin n → ℕ)

/-- The stages of all variables together, as colours. -/
def colourStages (r : Fin n → ℕ) :
    (Functor.pi fun _ : Fin n => colourEmbedding k).obj (cablePowers k m r) ⟶
      fun l => kirbyColourPart k (m l) :=
  fun l => colourStage k (m l) (r l)

/-- The map from the value at the tensor powers to the value at the halves. -/
def cableStage (r : Fin n → ℕ) :
    Φ.toFunctor.obj (cablePowers k m r) p ⟶
      (Ψ ⋙ GradedObject.eval p).obj fun l => kirbyColourPart k (m l) :=
  (powersValueIso hΨ p).inv.app (cablePowers k m r) ≫ (Ψ ⋙ GradedObject.eval p).map (colourStages m r)

/-- A morphism of tensor powers that the stages absorb is absorbed by the values. -/
theorem map_comp_cableStage {r r' : Fin n → ℕ} (f : cablePowers k m r ⟶ cablePowers k m r')
    (h : ∀ l, (colourEmbedding k).map (f l) ≫ colourStage k (m l) (r' l) =
      colourStage k (m l) (r l)) :
    Φ.toFunctor.map f p ≫ cableStage hΨ p m r' = cableStage hΨ p m r := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (CategoryStruct.comp · _)
    ((powersValueIso hΨ p).inv.naturality f)).trans ((Category.assoc _ _ _).trans ?_))
  refine congrArg (CategoryStruct.comp _) ?_
  exact ((Ψ ⋙ GradedObject.eval p).map_comp _ _).symm.trans
    (congrArg (Ψ ⋙ GradedObject.eval p).map (funext h))

include hΨ in
/-- The stages absorb crossings and dotted cups. -/
theorem isCableCocone_cableStage : IsCableCocone Φ p m (cableStage hΨ p m) where
  crossing r l a b h := by
    refine map_comp_cableStage hΨ p m _ fun i => ?_
    rcases eq_or_ne i l with rfl | hi
    · rw [crossingAt, Function.update_self]
      exact crossing_comp_colourStage _ _ h
    · rw [crossingAt, Function.update_of_ne hi]
      exact (congrArg (CategoryStruct.comp · _) ((colourEmbedding k).map_id _)).trans
        (Category.id_comp _)
  raise r r' l h := by
    refine map_comp_cableStage hΨ p m _ fun i => ?_
    subst h
    rcases eq_or_ne i l with rfl | hi
    · rw [raiseAt, dif_pos rfl]
      exact cast_dottedCup_comp_colourStage (M := m i) (j := r i)
        (j' := Function.update r i (r i + 1) i) (Function.update_self i (r i + 1) r).symm _ _
    · rw [raiseAt, dif_neg hi]
      exact cast_comp_colourStage (M := m i) (j := r i) (j' := Function.update r l (r l + 1) i)
        (Function.update_of_ne hi (r l + 1) r).symm _

section Absorption

/-- An additive function on the endomorphisms of parallel strands that is constant on products of
crossings has that value at the symmetriser. -/
theorem eq_at_dottedSymmetrizer {V : Type*} [AddCommGroup V] [Module k V] (t : ℤ) :
    ∀ (N : ℕ) (F : (ShiftedDottedTL.obj k t N ⟶ ShiftedDottedTL.obj k t N) →+ V) (c : V),
      F (𝟙 _) = c → (∀ u v, F v = c → F u = c → F (u ≫ v) = c) →
      (∀ a b h, F (strandCrossing t a b h) = c) → F (dottedSymmetrizer k t N) = c
  | 0, F, c, h1, _, _ => h1
  | N + 1, F, c, h1, hmul, hcross => by
    have he := ShiftedDottedTL.tlTwo_turnback (k := k) t (n := N)
    let G : End (ShiftedDottedTL.obj k t (N + 1)) →+ V := F
    have fix : ∀ w, G (he.permHom w) = c := fun w => by
      have hw : w ∈ Submonoid.closure
          (Set.range fun i : Fin N => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top w
      induction hw using Submonoid.closure_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        have hi := i.isLt
        rw [he.permHom_swap]
        let x : ShiftedDottedTL.obj k t (N + 1) ⟶ ShiftedDottedTL.obj k t (N + 1) :=
          ShiftedDottedTL.turnback t i
        change F (𝟙 _ - x) = c
        have hx : x = ShiftedDottedTL.gen (t := t) (s := t) (m := (i : ℕ) + (N - 1 - i)) .cap
              i (N - 1 - i) (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod])
              (sub_self t).symm ≫
            ShiftedDottedTL.gen .cup i (N - 1 - i) (by simp [DottedTLGen.dom])
              (by simp [DottedTLGen.cod]; omega) (sub_self t).symm := by
          refine Subtype.ext ?_
          exact DottedTL.turnback_eq i rfl (by omega) (by simp [DottedTLGen.dom]; omega)
            (by simp [DottedTLGen.cod]) (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod]; omega)
        rw [hx]
        exact hcross i (N - 1 - i) (by omega)
      | one => rw [map_one]; exact h1
      | mul u v _ _ hu hv =>
        rw [map_mul]
        exact hmul _ _ hu hv
    have hne : (Nat.factorial (N + 1) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hsum : (Nat.factorial (N + 1)) • he.symmetrizer k = ∑ w, he.permHom w := by
      rw [← Nat.cast_smul_eq_nsmul k]
      exact smul_inv_smul₀ hne _
    have h := congrArg G hsum
    rw [map_nsmul, map_sum, Finset.sum_congr rfl fun w _ => fix w] at h
    refine smul_right_injective V hne ?_
    change (Nat.factorial (N + 1) : k) • G (he.symmetrizer k) = (Nat.factorial (N + 1) : k) • c
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]

omit [CharZero k] in
/-- Putting morphisms at one place respects composition. -/
theorem update_comp {P : Fin n → ShiftedDottedTL k} (l : Fin n) (u v : P l ⟶ P l) :
    @Eq (P ⟶ P) (@CategoryStruct.comp (Fin n → ShiftedDottedTL k) _ P P P
        (Function.update (𝟙 P : ∀ i, P i ⟶ P i) l u)
        (Function.update (𝟙 P : ∀ i, P i ⟶ P i) l v))
      (Function.update (𝟙 P : ∀ i, P i ⟶ P i) l (u ≫ v)) := by
  funext i
  change Function.update (𝟙 P : ∀ i, P i ⟶ P i) l u i ≫
    Function.update (𝟙 P : ∀ i, P i ⟶ P i) l v i = _
  rcases eq_or_ne i l with rfl | hi
  · simp
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]
    exact Category.id_comp _

omit [CharZero k] in
/-- Putting the identity at one place gives the identity. -/
theorem update_id {P : Fin n → ShiftedDottedTL k} (l : Fin n) :
    (Function.update (𝟙 P : ∀ i, P i ⟶ P i) l (𝟙 (P l)) : P ⟶ P) = 𝟙 P :=
  Function.update_eq_self _ _

omit [CharZero k] in
/-- The map of an endomorphism in one variable, followed by `g`, is additive in it. -/
def variableHom {p : ℤ × ℤ} {P : Fin n → ShiftedDottedTL k} {Z : ModuleCat.{0} k}
    (g : Φ.toFunctor.obj P p ⟶ Z) (l : Fin n) :
    (P l ⟶ P l) →+ (Φ.toFunctor.obj P p ⟶ Z) :=
  AddMonoidHom.mk' (fun x => (Φ.toFunctor ⋙ GradedObject.eval p).map
    (Function.update (𝟙 P : ∀ i, P i ⟶ P i) l x : P ⟶ P) ≫ g) fun u v =>
    (congrArg (CategoryStruct.comp · g)
      ((show AdditiveInEach (Φ.toFunctor ⋙ GradedObject.eval p) from fun _ _ f i u v =>
        congrArg (fun x => x p) (additiveInEach_of_lines Φ.additive_line f i u v)) _ l u v)).trans
      (Preadditive.add_comp _ _ _ _ _ _)

variable {p m} {Z : ModuleCat.{0} k}
  {g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z}

/-- A cocone absorbs the symmetriser of one component. -/
theorem IsCableCocone.symmetrizerAt_comp (hg : IsCableCocone Φ p m g) (r : Fin n → ℕ)
    (l : Fin n) :
    Φ.toFunctor.map (Function.update
        (𝟙 (cablePowers k m r) : ∀ i, cablePowers k m r i ⟶ cablePowers k m r i) l
        (dottedSymmetrizer k _ _) : cablePowers k m r ⟶ cablePowers k m r) p ≫ g r = g r := by
  let F := variableHom (g r) l
  refine eq_at_dottedSymmetrizer _ _ F (g r) ?_ (fun u v hv hu => ?_) fun a b h =>
    hg.crossing r l a b h
  · refine (congrArg (fun f => (Φ.toFunctor ⋙ GradedObject.eval p).map f ≫ g r)
      (update_id l)).trans ((congrArg (CategoryStruct.comp · (g r))
        ((Φ.toFunctor ⋙ GradedObject.eval p).map_id _)).trans (Category.id_comp _))
  · have hm := (congrArg (Φ.toFunctor ⋙ GradedObject.eval p).map
      (update_comp (P := cablePowers k m r) l u v).symm).trans
        ((Φ.toFunctor ⋙ GradedObject.eval p).map_comp _ _)
    refine (congrArg (CategoryStruct.comp · (g r)) hm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _) hv).trans hu)

/-- A cocone absorbs the symmetrisers. -/
theorem IsCableCocone.symmetrizers_comp (hg : IsCableCocone Φ p m g) (r : Fin n → ℕ) :
    Φ.toFunctor.map (symmetrizers (fun l => -((m l + 2 * r l : ℕ) : ℤ))
      fun l => m l + 2 * r l : cablePowers k m r ⟶ cablePowers k m r) p ≫ g r = g r := by
  classical
  suffices ∀ A : Finset (Fin n), Φ.toFunctor.map
      ((fun l => if l ∈ A then dottedSymmetrizer k _ _ else 𝟙 _) :
        cablePowers k m r ⟶ cablePowers k m r) p ≫ g r = g r by
    have h := this Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte] at h
    exact h
  intro A
  induction A using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte]
    exact (congrArg (CategoryStruct.comp · (g r))
      (congrFun (Φ.toFunctor.map_id (cablePowers k m r)) p)).trans (Category.id_comp _)
  | insert l A hl ih =>
    refine Eq.trans ?_ ih
    conv_rhs => rw [← hg.symmetrizerAt_comp r l]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (CategoryStruct.comp · (g r)) ?_
    refine Eq.trans ?_ (congrFun (Φ.toFunctor.map_comp _ _) p)
    refine congrArg (fun f => Φ.toFunctor.map f p) (funext fun i => ?_)
    show _ = _ ≫ Function.update
      (𝟙 (cablePowers k m r) : ∀ i, cablePowers k m r i ⟶ cablePowers k m r i) l _ i
    rcases eq_or_ne i l with rfl | hi
    · beta_reduce
      rw [if_pos (Finset.mem_insert_self _ _), if_neg hl, Function.update_self]
      exact (Category.id_comp _).symm
    · rw [Function.update_of_ne hi]
      refine Eq.trans ?_ (Category.comp_id _).symm
      exact if_congr (by simp [hi]) rfl rfl

end Absorption

section Raising

variable {M j j' : ℕ}

/-- The identity or a dotted cup, as `j'` is `j` or `j + 1`. -/
def strandRaise (h : j' = j ∨ j' = j + 1) :
    ShiftedDottedTL.obj k (-((M + 2 * j : ℕ) : ℤ)) (M + 2 * j) ⟶
      ShiftedDottedTL.obj k (-((M + 2 * j' : ℕ) : ℤ)) (M + 2 * j') :=
  if h₀ : j' = j then eqToHom (by rw [h₀])
  else ShiftedDottedTL.dottedCup (t := -((M + 2 * j : ℕ) : ℤ))
    (s := -((M + 2 * (j + 1) : ℕ) : ℤ)) (M + 2 * j) (by push_cast; ring) ≫
      eqToHom (by rw [h.resolve_left h₀]; rfl)

omit [CharZero k] in
/-- No raise is the identity. -/
theorem strandRaise_self (h : j = j ∨ j = j + 1) :
    strandRaise (k := k) (M := M) h = 𝟙 _ := by
  rw [strandRaise, dif_pos rfl, eqToHom_refl]

omit [CharZero k] in
/-- One raise is a dotted cup. -/
theorem strandRaise_succ (h : j + 1 = j ∨ j + 1 = j + 1) :
    strandRaise (k := k) (M := M) h = ShiftedDottedTL.dottedCup (t := -((M + 2 * j : ℕ) : ℤ))
      (s := -((M + 2 * (j + 1) : ℕ) : ℤ)) (M + 2 * j) (by push_cast; ring) := by
  rw [strandRaise, dif_neg (by omega), eqToHom_refl, Category.comp_id]

omit [CharZero k] in
/-- Raises compose. -/
theorem strandRaise_comp {j'' : ℕ} (h : j' = j ∨ j' = j + 1) (h' : j'' = j' ∨ j'' = j' + 1)
    (h'' : j'' = j ∨ j'' = j + 1) :
    strandRaise (k := k) (M := M) h ≫ strandRaise h' = strandRaise h'' := by
  rcases h with rfl | rfl
  · rw [strandRaise_self, Category.id_comp]
  · obtain rfl : j'' = j + 1 := by omega
    rw [strandRaise_self, Category.comp_id]

omit [CharZero k] in
/-- A renamed dotted cup is the raise. -/
theorem cast_dottedCup_eq_strandRaise (h : j' = j + 1)
    (e₁ : ShiftedDottedTL.obj k (-((M + 2 * j : ℕ) : ℤ)) (M + 2 * j) =
      ShiftedDottedTL.obj k (-((M + 2 * j : ℕ) : ℤ)) (M + 2 * j))
    (e₂ : ShiftedDottedTL.obj k (-((M + 2 * (j + 1) : ℕ) : ℤ)) (M + 2 * (j + 1)) =
      ShiftedDottedTL.obj k (-((M + 2 * j' : ℕ) : ℤ)) (M + 2 * j')) :
    eqToHom e₁ ≫ ShiftedDottedTL.dottedCup (t := -((M + 2 * j : ℕ) : ℤ))
        (s := -((M + 2 * (j + 1) : ℕ) : ℤ)) (M + 2 * j) (by push_cast; ring) ≫ eqToHom e₂ =
      strandRaise (Or.inr h) := by
  subst h
  rw [strandRaise_succ, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

omit [CharZero k] in
/-- A renaming is the raise by nothing. -/
theorem cast_eq_strandRaise (h : j' = j)
    (e : ShiftedDottedTL.obj k (-((M + 2 * j : ℕ) : ℤ)) (M + 2 * j) =
      ShiftedDottedTL.obj k (-((M + 2 * j' : ℕ) : ℤ)) (M + 2 * j')) :
    eqToHom e = strandRaise (Or.inl h) := by
  subst h
  rw [strandRaise_self, eqToHom_refl]

end Raising

/-- Dotted cups on some of the components. -/
def raiseBetween (r r' : Fin n → ℕ) (h : ∀ l, r' l = r l ∨ r' l = r l + 1) :
    cablePowers k m r ⟶ cablePowers k m r' :=
  fun l => strandRaise (h l)

omit [CharZero k] in
/-- A dotted cup at one place is a raise. -/
theorem raiseAt_eq_raiseBetween (r : Fin n → ℕ) (l : Fin n)
    (h : ∀ i, Function.update r l (r l + 1) i = r i ∨ Function.update r l (r l + 1) i = r i + 1) :
    raiseAt (k := k) m r (Function.update r l (r l + 1)) l rfl = raiseBetween m r _ h := by
  funext i
  rcases eq_or_ne i l with rfl | hi
  · rw [raiseAt, dif_pos rfl]
    exact cast_dottedCup_eq_strandRaise (M := m i) (j := r i)
      (j' := Function.update r i (r i + 1) i) (Function.update_self i (r i + 1) r) _ _
  · rw [raiseAt, dif_neg hi]
    exact cast_eq_strandRaise (M := m i) (j := r i) (j' := Function.update r l (r l + 1) i)
      (Function.update_of_ne hi (r l + 1) r) _

variable {p m}

omit [CharZero k] in
/-- A cocone absorbs dotted cups on some components. -/
theorem IsCableCocone.raiseBetween_comp {Z : ModuleCat.{0} k}
    {g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z}
    (hg : IsCableCocone Φ p m g) (r r' : Fin n → ℕ) (h : ∀ l, r' l = r l ∨ r' l = r l + 1) :
    Φ.toFunctor.map (raiseBetween m r r' h) p ≫ g r' = g r := by
  classical
  suffices ∀ A : Finset (Fin n), ∀ (s : Fin n → ℕ), (∀ l, s l = if l ∈ A then r' l else r l) →
      ∀ (hs : ∀ l, s l = r l ∨ s l = r l + 1),
      Φ.toFunctor.map (raiseBetween m r s hs) p ≫ g s = g r from
    this Finset.univ r' (fun l => (if_pos (Finset.mem_univ l)).symm) h
  intro A
  induction A using Finset.induction with
  | empty =>
    intro s hs hs'
    obtain rfl : s = r := funext fun l => by simpa using hs l
    rw [show raiseBetween (k := k) m s s hs' = 𝟙 _ from funext fun l => strandRaise_self (hs' l)]
    exact (congrArg (CategoryStruct.comp · (g s))
      (congrFun (Φ.toFunctor.map_id (cablePowers k m s)) p)).trans (Category.id_comp _)
  | insert l A hl ih =>
    intro s hs hs'
    let s₀ : Fin n → ℕ := fun i => if i ∈ A then r' i else r i
    have hs₀ : ∀ i, s₀ i = r i ∨ s₀ i = r i + 1 := fun i => by
      by_cases hi : i ∈ A <;> simp [s₀, hi, h i]
    have hl₀ : s₀ l = r l := if_neg hl
    have hsl : s l = r' l := (hs l).trans (if_pos (Finset.mem_insert_self _ _))
    have hne : ∀ i, i ≠ l → s i = s₀ i := fun i hi => by
      rw [hs i]
      exact if_congr (by simp [hi]) rfl rfl
    rcases h l with he | he
    · obtain rfl : s = s₀ := funext fun i => by
        rcases eq_or_ne i l with rfl | hi
        · rw [hsl, he, hl₀]
        · exact hne i hi
      exact ih s₀ (fun _ => rfl) hs'
    · obtain rfl : s = Function.update s₀ l (s₀ l + 1) := funext fun i => by
        rcases eq_or_ne i l with rfl | hi
        · rw [Function.update_self, hsl, he, hl₀]
        · rw [Function.update_of_ne hi, hne i hi]
      have h₁ : ∀ i, Function.update s₀ l (s₀ l + 1) i = s₀ i ∨
          Function.update s₀ l (s₀ l + 1) i = s₀ i + 1 := fun i => by
        rcases eq_or_ne i l with rfl | hi
        · exact Or.inr (Function.update_self _ _ _)
        · exact Or.inl (Function.update_of_ne hi _ _)
      refine Eq.trans ?_ (ih s₀ (fun _ => rfl) hs₀)
      conv_rhs => rw [← hg.raise s₀ _ l rfl, raiseAt_eq_raiseBetween m s₀ l h₁]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (CategoryStruct.comp · _) ?_
      refine Eq.trans ?_ (congrFun (Φ.toFunctor.map_comp _ _) p)
      exact congrArg (fun f => Φ.toFunctor.map f p)
        (funext fun i => (strandRaise_comp _ _ _).symm)

omit [CharZero k] in
/-- Every tuple of tensor powers is carried to every larger one compatibly with all cocones. -/
theorem exists_raise (r r' : Fin n → ℕ) (h : r ≤ r') :
    ∃ f : cablePowers k m r ⟶ cablePowers k m r', ∀ (Z : ModuleCat.{0} k)
      (g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z),
      IsCableCocone Φ p m g → Φ.toFunctor.map f p ≫ g r' = g r := by
  induction hd : ∑ l, (r' l - r l) generalizing r with
  | zero =>
    obtain rfl : r = r' := funext fun l => by
      have h0 : r' l - r l = 0 := (Finset.sum_eq_zero_iff.1 hd) l (Finset.mem_univ l)
      exact le_antisymm (h l) (Nat.le_of_sub_eq_zero h0)
    exact ⟨𝟙 _, fun Z g _ => (congrArg (CategoryStruct.comp · (g r))
      (congrFun (Φ.toFunctor.map_id (cablePowers k m r)) p)).trans (Category.id_comp _)⟩
  | succ d ih =>
    obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, r' l - r l ≠ 0 := by
      by_contra! hc
      rw [Finset.sum_eq_zero hc] at hd
      omega
    have hlt : r l < r' l := Nat.lt_of_sub_ne_zero hl
    have hle : Function.update r l (r l + 1) ≤ r' := fun i => by
      rcases eq_or_ne i l with rfl | hi
      · rw [Function.update_self]; exact hlt
      · rw [Function.update_of_ne hi]; exact h i
    obtain ⟨f, hf⟩ := ih _ hle (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hd ⊢
      rw [Function.update_self, Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
      omega)
    exact ⟨raiseAt m r _ l rfl ≫ f, fun Z g hg =>
      (congrArg (CategoryStruct.comp · (g r')) (congrFun (Φ.toFunctor.map_comp _ _) p)).trans
        ((Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _) (hf Z g hg)).trans
          (hg.raise r _ l rfl)))⟩

variable (p m)

/-- A cocone absorbs the steps of the diagonal. -/
theorem IsCableCocone.diagonalStep_comp {Z : ModuleCat.{0} k}
    {g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z}
    (hg : IsCableCocone Φ p m g) (i : ℕ) :
    (Φ.toFunctor ⋙ GradedObject.eval p).map (diagonalStep m i) ≫ g (fun _ => i + 1) =
      g (fun _ => i) := by
  have hr : ∀ _ : Fin n, i + 1 = i ∨ i + 1 = i + 1 := fun _ => Or.inr rfl
  have hd : diagonalStep (k := k) m i =
      (symmetrizers _ _ : cablePowers k m (fun _ => i) ⟶ cablePowers k m (fun _ => i)) ≫
        raiseBetween m (fun _ => i) (fun _ => i + 1) hr ≫
        (symmetrizers _ _ :
          cablePowers k m (fun _ => i + 1) ⟶ cablePowers k m (fun _ => i + 1)) := by
    funext l
    refine congrArg (CategoryStruct.comp (dottedSymmetrizer k _ _)) ?_
    exact congrArg (CategoryStruct.comp · _) (strandRaise_succ (hr l)).symm
  rw [hd]
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  exact (congrArg (fun x => _ ≫ _ ≫ x) (hg.symmetrizers_comp _)).trans
    ((congrArg (CategoryStruct.comp _) (hg.raiseBetween_comp _ _ hr)).trans
      (hg.symmetrizers_comp _))

include hΨ in
/-- **Universality**: maps from all cables that crossings and dotted cups do not change factor
uniquely through the value at the halves. -/
theorem existsUnique_cableStage_desc {Z : ModuleCat.{0} k}
    {g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z}
    (hg : IsCableCocone Φ p m g) :
    ∃! f : (Ψ ⋙ GradedObject.eval p).obj (fun l => kirbyColourPart k (m l)) ⟶ Z,
      ∀ r, cableStage hΨ p m r ≫ f = g r := by
  obtain ⟨hc⟩ := Indization.preservesColimit_of_isPointwiseLeftKanExtension
    (isPointwiseLeftKanExtensionOfPreserves (Ψ ⋙ GradedObject.eval p)
      (preservesFilteredColimits_value hΨ p))
    (diagonalSystem k m ⋙ Indization.piYoneda (Fin n) (Karoubi (AnnularBarNatan k)))
    (c := { pt := fun l => colimit (kirbySystem k (m l) ⋙ Ind.yoneda)
            ι := { app := fun i l => colimit.ι (kirbySystem k (m l) ⋙ Ind.yoneda) i
                   naturality := fun a b f => funext fun l =>
                     (colimit.w (kirbySystem k (m l) ⋙ Ind.yoneda) f).trans
                       (Category.comp_id _).symm } })
    fun l => colimit.isColimit (kirbySystem k (m l) ⋙ Ind.yoneda)
  have hstep : ∀ i, (Ψ ⋙ GradedObject.eval p).map ((Indization.piYoneda (Fin n) _).map
        ((diagonalSystem k m).map (homOfLE (Nat.le_succ i)))) ≫
      termIncl hΨ p m (i + 1) ≫ g (fun _ => i + 1) = termIncl hΨ p m i ≫ g (fun _ => i) := by
    intro i
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [termIncl_naturality]
    exact (Category.assoc _ _ _).trans
      (congrArg (CategoryStruct.comp _) (hg.diagonalStep_comp p m i))
  let s : Cocone ((diagonalSystem k m ⋙
      Indization.piYoneda (Fin n) (Karoubi (AnnularBarNatan k))) ⋙ (Ψ ⋙ GradedObject.eval p)) :=
    { pt := Z
      ι := NatTrans.ofSequence (fun i => termIncl hΨ p m i ≫ g (fun _ => i)) fun i =>
        (hstep i).trans (Category.comp_id _).symm }
  have hdiag : ∀ i, cableStage hΨ p m (fun _ => i) =
      termProj hΨ p m i ≫ (Ψ ⋙ GradedObject.eval p).map
        (fun l => colimit.ι (kirbySystem k (m l) ⋙ Ind.yoneda) i) := fun i =>
    (congrArg (CategoryStruct.comp _) ((Ψ ⋙ GradedObject.eval p).map_comp _ _)).trans
      (Category.assoc _ _ _).symm
  refine ⟨hc.desc s, fun r => ?_, fun f hf => hc.hom_ext fun i => ?_⟩
  · let i := Finset.univ.sup r
    obtain ⟨u, hu⟩ := exists_raise (Φ := Φ) (p := p) (m := m) r (fun _ => i)
      fun l => Finset.le_sup (Finset.mem_univ l)
    rw [← hu _ _ (isCableCocone_cableStage hΨ p m), ← hu _ _ hg]
    refine (Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) ?_)
    rw [hdiag]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (CategoryStruct.comp _) (hc.fac s i)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (CategoryStruct.comp · (g fun _ => i)) (termProj_termIncl hΨ p m i)).trans
      (hg.symmetrizers_comp _)
  · refine Eq.trans ?_ (hc.fac s i).symm
    change _ = termIncl hΨ p m i ≫ g (fun _ => i)
    rw [← hf, hdiag]
    refine Eq.symm ((congrArg (CategoryStruct.comp _) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (CategoryStruct.comp · _)
        (termIncl_termProj hΨ p m i)).trans (Category.id_comp _))))

end FoamCat.KirbyColour

end
