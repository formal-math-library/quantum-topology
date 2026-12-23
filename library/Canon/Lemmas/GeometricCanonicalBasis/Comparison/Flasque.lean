import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Amitsur
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Olivier
import Canon.Lemmas.StatementNotions.EtaleCohomology.LocalToGlobal
import Mathlib.RingTheory.Etale.Weakly

/-!
# Flasque functors satisfy weakly étale descent

A flasque functor on algebras has natural retractions for étale covers. Its Amitsur complex is also
exact for every faithfully flat algebra that has a section over each strictly Henselian local ring.
Weakly étale covers have this property.

## Main definitions

* `HasWeaklyEtaleDescent`: functors on algebras whose Amitsur complexes of weakly étale covers are
  exact.

## Main results

* `isAmitsurExact_of_isFlasque`: the Amitsur complex of a flasque functor is exact.
* `hasWeaklyEtaleDescent_of_isFlasque`: flasque functors satisfy weakly étale descent.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct StatementNotions StatementNotions.EtaleCohomology
  StatementNotions.EtaleCohomology.FunctorComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

section Complex

variable {D : Type*} [Category* D] {T : D ⥤ D}

/-- The map `T^q E ⟶ T^q E'` of a morphism. -/
def powerMap (T : D ⥤ D) {E E' : D} (f : E ⟶ E') : ∀ q, power T E q ⟶ power T E' q
  | 0 => f
  | q + 1 => T.map (powerMap T f q)

/-- The functor `T^q`. -/
def powerFunctor (T : D ⥤ D) (q : ℕ) : D ⥤ D where
  obj E := power T E q
  map f := powerMap T f q
  map_id E := by
    induction q with
    | zero => rfl
    | succ q ih => exact (congr_arg T.map ih).trans (T.map_id _)
  map_comp f g := by
    induction q with
    | zero => rfl
    | succ q ih => exact (congr_arg T.map ih).trans (T.map_comp _ _)

variable (η : 𝟭 D ⟶ T) (P : D ⥤ AddCommGrpCat.{v})

/-- The differential of the Amitsur complex is natural. -/
lemma amitsur_map {E E' : D} (f : E ⟶ E') (q : ℕ) (x : P.obj (power T E q)) :
    amitsur η q P E' (P.map (powerMap T f q) x) =
      P.map (powerMap T f (q + 1)) (amitsur η q P E x) := by
  induction q generalizing P with
  | zero =>
    change (P.map f ≫ P.map (toObj η E')) x = (P.map (toObj η E) ≫ P.map (T.map f)) x
    rw [← P.map_comp, ← P.map_comp, toObj_naturality]
  | succ q ih =>
    refine Eq.trans ?_ (map_sub (P.map (powerMap T f (q + 2))).hom _ _).symm
    refine congr_arg₂ (fun a b : P.obj (power T E' (q + 2)) ↦ a - b) ?_ (ih (T ⋙ P) x)
    change (P.map (powerMap T f (q + 1)) ≫ P.map (toObj η (power T E' (q + 1)))) x =
      (P.map (toObj η (power T E (q + 1))) ≫ P.map (T.map (powerMap T f (q + 1)))) x
    rw [← P.map_comp, ← P.map_comp, toObj_naturality]

/-- The functors in the Amitsur complex; zero in negative degrees. -/
def amitsurX : ℤ → D ⥤ AddCommGrpCat.{v}
  | .ofNat q => powerFunctor T q ⋙ P
  | .negSucc _ => (Functor.const _).obj (.of PUnit)

/-- The differential of the Amitsur complex as a map of functors. -/
def amitsurD (q : ℕ) : powerFunctor T q ⋙ P ⟶ powerFunctor T (q + 1) ⋙ P where
  app E := AddCommGrpCat.ofHom (amitsur η q P E)
  naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ amitsur_map η P f q x

/-- The Amitsur complex as a complex of functors. -/
def amitsurComplex : FunctorComplex.{v} D where
  X := amitsurX (T := T) P
  differential
    | .ofNat q => amitsurD η P q
    | .negSucc _ => 0
  differential_comp
    | .ofNat q => NatTrans.ext <| funext fun E ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
        amitsur_amitsur q E x
    | .negSucc _ => Limits.zero_comp

variable {η P}

/-- The Amitsur complex is exact if it is so as a complex of functors. -/
lemma IsAmitsurExact.iff_isExactAt {E : D} :
    IsAmitsurExact η P E ↔ ∀ n, (amitsurComplex η P).IsExactAt n E := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ⟨?_, fun q ↦ h (.ofNat q)⟩⟩
  · match n with
    | .ofNat q => exact h.exists_eq q
    | .negSucc 0 => exact fun x hx ↦ ⟨0, (h.injective (hx.trans (map_zero _).symm)).symm⟩
    | .negSucc (n + 1) => exact fun _ _ ↦ ⟨0, rfl⟩
  · refine (injective_iff_map_eq_zero (P.map (toObj η E)).hom).2 fun x hx ↦ ?_
    obtain ⟨y, hy⟩ := h (.negSucc 0) x hx
    exact hy.symm

/-- Exactness of the Amitsur complex at an object only depends on its isomorphism class. -/
lemma IsAmitsurExact.of_iso {E E' : D} (h : IsAmitsurExact η P E) (e : E ≅ E') :
    IsAmitsurExact η P E' :=
  IsAmitsurExact.iff_isExactAt.2 fun n ↦ (IsAmitsurExact.iff_isExactAt.1 h n).of_iso e

end Complex

variable {A : Type u} [CommRing A] {F : CommAlgCat.{u} A ⥤ AddCommGrpCat.{v}}

/-- The functors in the Amitsur complex of a flasque functor are flasque. -/
lemma isFlasque_powerFunctor (hF : IsFlasque F) (S : CommAlgCat.{u} A) (q : ℕ) :
    IsFlasque (powerFunctor (tensorRight S) q ⋙ F) := by
  induction q generalizing F with
  | zero => exact hF
  | succ q ih => exact ih (hF.tensorRight S)

/-- **Flasque functors satisfy descent** for every algebra `B` that has sections over strictly
Henselian local rings: the Amitsur complex is exact. -/
theorem isAmitsurExact_of_isFlasque (hF : IsFlasque F) (B : Type u) [CommRing B] [Algebra A B]
    (hB : ∀ (C : Type u) [CommRing C] [Algebra A C] [IsLocalRing C] [HasEtaleSections C],
      Nonempty (C ⊗[A] B →ₐ[C] C)) (E : CommAlgCat.{u} A) :
    IsAmitsurExact (toTensorRight (.of A B)) F E := by
  refine IsAmitsurExact.iff_isExactAt.2 fun n ↦ ?_
  refine isExactAt_of_isStrictLocalization (R := E) (n₀ := -1) (fun n ↦ ?_) (fun n hn E x ↦ ?_)
    fun D C _ _ _ _ _ _ _ _ _ hC _ _ _ j _ ↦ ?_
  · match n with
    | .ofNat q => exact isFlasque_powerFunctor hF _ q
    | .negSucc _ => exact isFlasque_zero
  · match n with
    | .ofNat q => exact absurd hn (by simp; omega)
    | .negSucc _ => rfl
  · have := hC.isLocalRing
    have := hC.hasEtaleSections
    obtain ⟨σ⟩ := hB C
    refine IsAmitsurExact.iff_isExactAt.1 (.of_section
      (σ := CommAlgCat.ofHom (σ.restrictScalars A)) ?_ F) j
    ext x
    exact σ.commutes x

variable {k : Type u} [CommRing k]

/-- A functor on algebras satisfies weakly étale descent: it takes products to products, and its
Amitsur complexes of weakly étale and faithfully flat algebras are exact. -/
structure HasWeaklyEtaleDescent (F : CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}) : Prop where
  bijective_prod (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] :
    Function.Bijective fun x : F.obj (.of k (R × S)) ↦
      (F.map (CommAlgCat.ofHom (AlgHom.fst k R S)) x, F.map (CommAlgCat.ofHom (AlgHom.snd k R S)) x)
  isAmitsurExact (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra A B]
    [Algebra.WeaklyEtale A B] [Module.FaithfullyFlat A B] :
    IsAmitsurExact (toTensorRight (.of A B)) (restrictScalars k A ⋙ F) (.of A A)

/-- Flasque functors satisfy weakly étale descent. -/
theorem hasWeaklyEtaleDescent_of_isFlasque {F : CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}}
    (hF : IsFlasque F) : HasWeaklyEtaleDescent F where
  bijective_prod := hF.bijective_prod
  isAmitsurExact A B _ _ _ _ _ _ := isAmitsurExact_of_isFlasque (hF.restrictScalars A) B
    (fun C _ _ _ _ ↦ WeaklyEtale.nonempty_algHom C (C ⊗[A] B)) _

end ComparisonTheorems.GeometricCanonicalBasis
