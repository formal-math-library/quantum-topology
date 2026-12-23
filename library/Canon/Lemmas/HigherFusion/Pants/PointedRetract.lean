import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# Retracts over a point

An injectively fibrant diagram `X` with a global point `b` that is contractible on a retract `z` of
its index category retracts onto the diagram of the simplices that lie over `b` there.

## Main result

* `HigherFusion.exists_retract_over_point`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open Published3 (IsInjectivelyFibrant)

namespace HigherFusion

/-- The pushout of a monomorphism that is a weak homotopy equivalence is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_of_isPushout {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D}
    {k : C ⟶ D} (sq : IsPushout f g h k) [Mono g] (hg : IsWeakEquivalence g) :
    IsWeakEquivalence h :=
  isWeakEquivalence_of_hasLiftingProperty_pre fun i _ W _ =>
    have := hg.hasLiftingProperty_pre i W
    sq.hasLiftingProperty _

variable {J : Type} [SmallCategory J] {X : J ⥤ SSet.{u}}

section Subdiagram

variable {S : ∀ j, (X.obj j).Subcomplex}
  (hS : ∀ ⦃j k⦄ (a : j ⟶ k), S j ≤ (S k).preimage (X.map a))

/-- The diagram cut out by subcomplexes that the maps of a diagram respect. -/
def subdiagram : J ⥤ SSet.{u} where
  obj j := S j
  map {j k} a := SSet.Subcomplex.homOfLE (hS a) ≫ (S k).fromPreimage (X.map a)
  map_id j := by
    rw [← cancel_mono (S j).ι]
    exact congrArg ((S j).ι ≫ ·) (X.map_id j)
  map_comp a b := by
    rw [← cancel_mono (S _).ι]
    exact congrArg ((S _).ι ≫ ·) (X.map_comp a b)

/-- The inclusion of the diagram cut out by subcomplexes. -/
def subdiagramι : subdiagram hS ⟶ X where
  app j := (S j).ι

end Subdiagram

/-- An injectively fibrant diagram of Kan complexes retracts, by weak equivalences, onto the
simplices that lie over a global point `b` under the maps `p` to a retract `z` of the index
category, where `b` is a weak equivalence. All these simplices are in the image. -/
theorem exists_retract_over_point (hX : IsInjectivelyFibrant X) [∀ j, SSet.KanComplex (X.obj j)]
    {z : J ⥤ J} {p : 𝟭 J ⟶ z} {i : z ⟶ 𝟭 J} (hip : i ≫ p = 𝟙 z) (hz : ∀ j, IsIso (p.app (z.obj j)))
    (hp : ∀ j, Fibration (X.map (p.app j))) {b : ∀ j, (Δ[0] : SSet.{u}) ⟶ X.obj j}
    (hb : ∀ ⦃j k⦄ (a : j ⟶ k), b j ≫ X.map a = b k)
    (hbz : ∀ j, IsWeakEquivalence (b (z.obj j))) :
    ∃ (P : J ⥤ SSet.{u}) (s : P ⟶ X) (r : X ⟶ P), s ≫ r = 𝟙 P ∧
      (∀ j, IsWeakEquivalence (r.app j)) ∧
      (∀ j l, Nonempty (Unique ((P.obj (z.obj j)).obj l))) ∧
      ∀ j, (SSet.Subcomplex.range (b (z.obj j))).preimage (X.map (p.app j)) ≤
        SSet.Subcomplex.range (s.app j) := by
  have hT : IsTerminal (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀
  have h0 (n : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj n) :=
    ⟨fun _ _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  have hc {j k l : J} (a : j ⟶ k) (c : k ⟶ l) {n : SimplexCategoryᵒᵖ} (x : (X.obj j).obj n) :
      (X.map c).app n ((X.map a).app n x) = (X.map (a ≫ c)).app n x := by
    rw [X.map_comp]
    rfl
  have hbe {j k : J} (a : j ⟶ k) {n : SimplexCategoryᵒᵖ} (e : (Δ[0] : SSet.{u}).obj n) :
      (X.map a).app n ((b j).app n e) = (b k).app n e := by
    rw [← hb a]
    rfl
  have hipj (j : J) : i.app j ≫ p.app j = 𝟙 _ := congrArg (fun t => t.app j) hip
  have hpi (j : J) {n : SimplexCategoryᵒᵖ} (y : (X.obj (z.obj j)).obj n) :
      (X.map (i.app (z.obj j))).app n ((X.map (p.app (z.obj j))).app n y) = y := by
    have := hz j
    have e : p.app (z.obj j) ≫ i.app (z.obj j) = 𝟙 _ := by
      rw [← cancel_mono (p.app (z.obj j)), Category.assoc, hipj, Category.comp_id, Category.id_comp]
    rw [hc, e, X.map_id]
    rfl
  let P (j : J) : (X.obj j).Subcomplex :=
    (SSet.Subcomplex.range (b (z.obj j))).preimage (X.map (p.app j))
  let I (j : J) : (X.obj j).Subcomplex := SSet.Subcomplex.range (X.map (i.app j))
  have hP ⦃j k : J⦄ (a : j ⟶ k) : P j ≤ (P k).preimage (X.map a) := by
    rintro n x ⟨e, he⟩
    refine ⟨e, ?_⟩
    change _ = (X.map (p.app k)).app n ((X.map a).app n x)
    rw [hc, ← hbe (z.map a), he, hc]
    exact congrArg (fun t => (X.map t).app n x) (p.naturality a).symm
  have hI ⦃j k : J⦄ (a : j ⟶ k) : I j ≤ (I k).preimage (X.map a) := by
    rintro n _ ⟨c, rfl⟩
    refine ⟨(X.map (z.map a)).app n c, ?_⟩
    refine (hc _ _ _).trans (Eq.trans ?_ (hc _ _ _).symm)
    exact congrArg (fun t => (X.map t).app n c) (i.naturality a)
  have hU ⦃j k : J⦄ (a : j ⟶ k) : P j ⊔ I j ≤ (P k ⊔ I k).preimage (X.map a) :=
    sup_le_sup (hP a) (hI a)
  have sq (j : J) : SSet.Subcomplex.BicartSq (SSet.Subcomplex.range (b j)) (P j) (I j)
      (P j ⊔ I j) := ⟨rfl, le_antisymm (by
    rintro n _ ⟨⟨e, he⟩, c, rfl⟩
    refine ⟨e, (hbe (i.app j) e).symm.trans (congrArg ((X.map (i.app j)).app n) ?_)⟩
    rw [he, hc, hipj, X.map_id]
    rfl) (by
    rintro n _ ⟨e, rfl⟩
    exact ⟨⟨e, (hbe _ _).symm⟩, _, hbe (i.app j) e⟩)⟩
  let κ (j : J) : X.obj j ⟶ X.obj j := hT.from _ ≫ b j
  have hκ {j k : J} (a : j ⟶ k) : X.map a ≫ κ k = κ j ≫ X.map a := by
    rw [Category.assoc, hb, ← Category.assoc, hT.comp_from]
  let w (j : J) : ((P j ⊔ I j : (X.obj j).Subcomplex) : SSet.{u}) ⟶ X.obj j :=
    (sq j).isPushout.desc (P j).ι ((I j).ι ≫ κ j) (by
      rw [← cancel_epi (SSet.Subcomplex.toRange (b j))]
      change b j = (b j ≫ hT.from _) ≫ b j
      rw [hT.hom_ext (b j ≫ hT.from _) (𝟙 _), Category.id_comp])
  have wP (j : J) : SSet.Subcomplex.homOfLE le_sup_left ≫ w j = (P j).ι :=
    (sq j).isPushout.inl_desc _ _ _
  have wI (j : J) : SSet.Subcomplex.homOfLE le_sup_right ≫ w j = (I j).ι ≫ κ j :=
    (sq j).isPushout.inr_desc _ _ _
  let W : subdiagram hU ⟶ X :=
    { app := w
      naturality j k a := (sq j).isPushout.hom_ext
        ((congrArg (SSet.Subcomplex.homOfLE (hP a) ≫ (P k).fromPreimage (X.map a) ≫ ·) (wP k)).trans
          (congrArg (· ≫ X.map a) (wP j)).symm)
        ((congrArg (SSet.Subcomplex.homOfLE (hI a) ≫ (I k).fromPreimage (X.map a) ≫ ·) (wI k)).trans
          ((congrArg ((I j).ι ≫ ·) (hκ a)).trans (congrArg (· ≫ X.map a) (wI j)).symm)) }
  have hPι (j : J) : IsWeakEquivalence (P j).ι := by
    have := hp j
    have := kanComplex_stdSimplex_zero.{u}
    obtain ⟨g, hg, hg'⟩ := (hbz j).exists_homotopyInverse
    refine isWeakEquivalence_of_isPullback_of_homotopyInverse (p := X.map (p.app j)) g hg hg'
      (q := hT.from _) ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => SSet.Subcomplex.lift s.fst ?_)
        (fun s => SSet.Subcomplex.lift_ι _ _) (fun s => hT.hom_ext _ _) fun s m hm _ => ?_⟩⟩
    · ext n ⟨x, e, he⟩
      exact he.symm.trans (congrArg ((b (z.obj j)).app n) ((h0 n).elim _ _))
    · rintro n _ ⟨x, rfl⟩
      exact ⟨s.snd.app n x, (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x).symm⟩
    · exact (cancel_mono (P j).ι).1 (hm.trans (SSet.Subcomplex.lift_ι _ _).symm)
  have hUι (j : J) : IsWeakEquivalence (P j ⊔ I j).ι := by
    have : Mono (b j) := hT.mono_from _
    have : Mono (X.map (i.app j)) := by
      have : Mono (X.map (i.app j) ≫ X.map (p.app j)) := by
        rw [← X.map_comp, hipj, X.map_id]
        infer_instance
      exact mono_of_mono _ (X.map (p.app j))
    have h : IsWeakEquivalence (SSet.Subcomplex.homOfLE (sq j).le₁₃) := by
      refine (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange (b j))).of_comp_left ?_
      have e : SSet.Subcomplex.toRange (b j) ≫ SSet.Subcomplex.homOfLE (sq j).le₁₃ =
          b (z.obj j) ≫ SSet.Subcomplex.toRange (X.map (i.app j)) := by
        rw [← cancel_mono (I j).ι]
        exact (hb (i.app j)).symm
      rw [e]
      exact (hbz j).comp (isWeakEquivalence_of_isIso _)
    exact (isWeakEquivalence_of_isPushout (sq j).isPushout h).of_comp_left (hPι j)
  have : Mono (subdiagramι hU) :=
    have (j : J) : Mono ((subdiagramι hU).app j) := inferInstanceAs (Mono (P j ⊔ I j).ι)
    NatTrans.mono_of_mono_app _
  obtain ⟨v, hv⟩ := hX (subdiagramι hU) hUι W
  have hvw (j : J) : (P j ⊔ I j).ι ≫ v.app j = w j := congrArg (fun t => t.app j) hv
  have hr (j : J) : SSet.Subcomplex.range (v.app j) ≤ P j := by
    rintro n _ ⟨x, rfl⟩
    let y := (X.map (p.app j)).app n x
    have hy : y ∈ (I (z.obj j)).obj n := ⟨_, hpi j y⟩
    refine ⟨(hT.from _).app n y, ?_⟩
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality (p.app j)) n) x)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (hvw (z.obj j)) n)
      ⟨y, Or.inr hy⟩).symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (wI (z.obj j)) n) ⟨y, hy⟩).symm
  have hs (j : J) : (P j).ι ≫ v.app j = (P j).ι :=
    (congrArg (SSet.Subcomplex.homOfLE le_sup_left ≫ ·) (hvw j)).trans (wP j)
  refine ⟨subdiagram hP, subdiagramι hP,
    { app j := SSet.Subcomplex.lift (v.app j) (hr j)
      naturality j k a := ?_ }, ?_, fun j => ?_, fun j n => ?_,
    fun j n x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  · exact (cancel_mono (P k).ι).1 (v.naturality a)
  · ext j : 2
    exact (cancel_mono (P j).ι).1 (hs j)
  · refine (hPι j).of_comp_left ?_
    have e : (P j).ι ≫ SSet.Subcomplex.lift (v.app j) (hr j) = 𝟙 _ :=
      (cancel_mono (P j).ι).1 (hs j)
    exact (congrArg IsWeakEquivalence e).mpr (isWeakEquivalence_id _)
  · let e : (Δ[0] : SSet.{u}).obj n := SSet.stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0)
    refine ⟨⟨⟨(b (z.obj j)).app n e, e, (hbe _ e).symm⟩⟩, fun ⟨y, d, hd⟩ => Subtype.ext ?_⟩
    rw [(h0 n).elim d e] at hd
    exact (hpi j y).symm.trans
      ((congrArg ((X.map (i.app (z.obj j))).app n) hd).symm.trans (hbe _ e))

end HigherFusion
