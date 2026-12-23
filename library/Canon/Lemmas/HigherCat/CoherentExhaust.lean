import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentPushout
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Homotopy coherent natural transformations out of a covered diagram of sets

A homotopy coherent natural transformation out of a diagram of sets is given by compatible
transformations out of the members of a cover. So restriction to a member of an exhaustion lifts
against monomorphisms when each step of the exhaustion does, and transformations out of a union
of two subdiagrams are the pairs that agree on the intersection.

## Main results

* `HigherCat.isWeakEquivalence_of_rlp_monomorphisms`: a map that lifts against monomorphisms is
  a weak homotopy equivalence.
* `HigherCat.coherentNat.existsUnique_of_cover`: gluing.
* `HigherCat.coherentNat.isPullback_res_sup`: unions of two subdiagrams.
* `HigherCat.coherentNat.rlp_monomorphisms_res`: a restriction that is a weak homotopy equivalence
  lifts against monomorphisms.
* `HigherCat.coherentNat.rlp_monomorphisms_res_of_exhaustion`: exhaustions.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  MorphismProperty

universe u

namespace HigherCat

/-- A map that lifts against all monomorphisms is a weak homotopy equivalence: it has a section,
which is an inverse up to homotopy. -/
theorem isWeakEquivalence_of_rlp_monomorphisms {E B : SSet.{u}} {p : E ⟶ B}
    (hp : (monomorphisms SSet.{u}).rlp p) : IsWeakEquivalence p := by
  have := hp (⊥ : B.Subcomplex).ι (monomorphisms.infer_property _)
  have sqs : CommSq (SSet.Subcomplex.isInitialBot.to E) (⊥ : B.Subcomplex).ι p (𝟙 B) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let j : (∂Δ[1] : SSet.{u}) ⊗ E ⟶ (Δ[1] : SSet.{u}) ⊗ E :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ E
  have : Mono j := (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2
    fun a b h => Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  have := hp j (monomorphisms.infer_property _)
  have hs : ∀ n (y : B.obj n), p.app n (sqs.lift.app n y) = y := fun n y =>
    congrArg (fun f : B ⟶ B => f.app n y) sqs.fac_right
  have sq : CommSq (boundaryOneTensorDesc (p ≫ sqs.lift) (𝟙 E)) j p (snd _ _ ≫ p) := ⟨by
    ext n ⟨v, x⟩
    change p.app n (if SSet.stdSimplex.asOrderHom v.1 0 = 0 then sqs.lift.app n (p.app n x)
      else x) = p.app n x
    split_ifs
    · exact hs n _
    · rfl⟩
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq sq.fac_left
  refine isWeakEquivalence_of_homotopyInverse p sqs.lift (HomotopyClass.mk_eq_of_homotopy ?_)
    (congrArg HomotopyClass.mk sqs.fac_right)
  exact
    { h := (β_ E Δ[1]).hom ≫ sq.lift
      h₀ := by
        refine Eq.trans ?_ e₀
        ext n x
        rfl
      h₁ := by
        refine Eq.trans ?_ e₁
        ext n x
        rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

variable {D : Type} [SmallCategory D] {G : D ⥤ SSet.{u}}

namespace coherentNat

/-- The restriction of transformations out of diagrams of sets along a map of these diagrams. -/
abbrev res {S T : D ⥤ Type u} (α : S ⟶ T) (G : D ⥤ SSet.{u}) :
    coherentNat (T ⋙ discrete) G ⟶ coherentNat (S ⋙ discrete) G :=
  coherentNat.precomp (Functor.whiskerRight α discrete) G

/-- Transformations out of the members of a jointly surjective family of maps of diagrams of sets
that have the same values at elements with the same image glue in exactly one way. -/
theorem existsUnique_of_cover {ι : Type} {T : ι → D ⥤ Type u} {P : D ⥤ Type u}
    (β : ∀ i, T i ⟶ P) (hβ : ∀ d (p : P.obj d), ∃ i x, (β i).app d x = p) {Δ : SimplexCategoryᵒᵖ}
    (φ : ∀ i, (coherentNat (T i ⋙ discrete) G).obj Δ)
    (hφ : ∀ i j m (σ : ComposableArrows D m) q (x : (T i).obj σ.left) (y : (T j).obj σ.left) r,
      (β i).app _ x = (β j).app _ y →
        ((φ i).1 m σ).app q (x, r) = ((φ j).1 m σ).app q (y, r)) :
    ∃! χ : (coherentNat (P ⋙ discrete) G).obj Δ, ∀ i, (res (β i) G).app Δ χ = φ i := by
  let χ : CoherentFamily (P ⋙ discrete) G (SSet.stdSimplex.obj Δ.unop) := fun m σ =>
    discreteDesc fun p =>
      CartesianMonoidalCategory.lift (SSet.const (Y := discrete.obj ((T (hβ _ p).choose).obj σ.left))
        (hβ _ p).choose_spec.choose) (𝟙 _) ≫ (φ (hβ _ p).choose).1 m σ
  have key : ∀ i m (σ : ComposableArrows D m) q (x : (T i).obj σ.left) r,
      (χ m σ).app q ((β i).app _ x, r) = ((φ i).1 m σ).app q (x, r) := fun i m σ q x r =>
    hφ _ i m σ q _ x r (hβ _ _).choose_spec.choose_spec
  have hχ : χ.IsCoherent := CoherentFamily.isCoherent_of_fibres fun k n θ σ p => by
    obtain ⟨i, x, rfl⟩ := hβ _ p
    ext q r
    have h := congrArg (fun f => f.app q (x, r)) ((φ i).2 k n θ σ)
    have e := NatTrans.naturality_apply (β i) (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x
    refine Eq.trans ?_ (h.trans (key i n σ q x _).symm)
    refine congrArg (fun v => (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app
      q v) ?_
    exact (congrArg (fun v => (χ k ((nerve D).map θ.op σ)).app q (v, r)) e.symm).trans
      (key i k _ q _ r)
  refine ⟨⟨χ, hχ⟩, fun i => Subtype.ext (funext fun m => funext fun σ => ?_), fun ψ hψ => ?_⟩
  · ext q ⟨x, r⟩
    exact key i m σ q x r
  · refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext q ⟨p, r⟩
    obtain ⟨i, x, rfl⟩ := hβ _ p
    exact (congrArg (fun f => (f.1 m σ).app q (x, r)) (hψ i)).trans (key i m σ q x r).symm

/-- Transformations out of the union of two subdiagrams are the pairs of transformations out of
the two that agree on the intersection. -/
theorem isPullback_res_sup {P : D ⥤ Type u} (U V : Subfunctor P) :
    IsPullback (res (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V)) G)
      (res (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V)) G)
      (res (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) G)
      (res (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) G) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rfl
  · rintro χ χ' ⟨h, h'⟩
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext q ⟨⟨p, hp⟩, r⟩
    rcases hp with hp | hp
    · exact congrArg (fun φ => (φ.1 m σ).app q (⟨p, hp⟩, r)) h
    · exact congrArg (fun φ => (φ.1 m σ).app q (⟨p, hp⟩, r)) h'
  · intro φ ψ h
    have hagree : ∀ m (σ : ComposableArrows D m) q (p : P.obj σ.left) (hu : p ∈ U.obj _)
        (hv : p ∈ V.obj _) r, (φ.1 m σ).app q (⟨p, hu⟩, r) = (ψ.1 m σ).app q (⟨p, hv⟩, r) :=
      fun m σ q p hu hv r => congrArg (fun f => (f.1 m σ).app q (⟨p, hu, hv⟩, r)) h
    let T : Bool → D ⥤ Type u := fun b => bif b then V.toFunctor else U.toFunctor
    let β : ∀ b, T b ⟶ (U ⊔ V).toFunctor := fun b => match b with
      | false => Subfunctor.homOfLe le_sup_left
      | true => Subfunctor.homOfLe le_sup_right
    let θ : ∀ b, (coherentNat (T b ⋙ discrete) G).obj Δ := fun b => match b with
      | false => φ
      | true => ψ
    obtain ⟨χ, hχ, -⟩ := existsUnique_of_cover β
      (fun d p => p.2.elim (fun hu => ⟨false, ⟨p.1, hu⟩, rfl⟩) fun hv => ⟨true, ⟨p.1, hv⟩, rfl⟩)
      θ (fun i j m σ q x y r e => by
        rcases i with _ | _ <;> rcases j with _ | _ <;>
          (obtain ⟨x, hx⟩ := x; obtain ⟨y, hy⟩ := y; obtain rfl : x = y := congrArg Subtype.val e)
        · rfl
        · exact hagree m σ q x hx hy r
        · exact (hagree m σ q x hy hx r).symm
        · rfl)
    exact ⟨χ, hχ false, hχ true⟩

/-- A map of diagrams of sets with injective components gives monomorphisms of discrete
simplicial sets. -/
theorem mono_whiskerRight_discrete {S T : D ⥤ Type u} (α : S ⟶ T)
    (hα : ∀ d, Function.Injective (α.app d)) (d : D) :
    Mono ((Functor.whiskerRight α discrete).app d) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 (hα d)

/-- Into a diagram of Kan complexes, a restriction along an injection that is a weak homotopy
equivalence lifts against monomorphisms. -/
theorem rlp_monomorphisms_res {S T : D ⥤ Type u} (α : S ⟶ T)
    (hα : ∀ d, Function.Injective (α.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hw : IsWeakEquivalence (res α G)) :
    (monomorphisms SSet.{u}).rlp (res α G) := fun _ _ i hi => by
  have := monomorphisms.iff i |>.1 hi
  have := mono_whiskerRight_discrete α hα
  have := coherentNat.fibration_precomp_of_mono (Functor.whiskerRight α discrete) hG
  have := coherentNat.kanComplex_of_kanComplex (F := S ⋙ discrete) hG
  have := coherentNat.kanComplex_of_kanComplex (F := T ⋙ discrete) hG
  exact hasLiftingProperty_of_fibration_of_isWeakEquivalence hw i

/-- If a diagram of sets is exhausted by subdiagrams and every step lifts against monomorphisms,
so does restriction to the first of them. -/
theorem rlp_monomorphisms_res_of_exhaustion {P : D ⥤ Type u} (U : ℕ → Subfunctor P)
    (hmono : Monotone U) (hU : ∀ d (x : P.obj d), ∃ p, x ∈ (U p).obj d)
    (h : ∀ p : ℕ, (monomorphisms SSet.{u}).rlp
      (res (Subfunctor.homOfLe (hmono p.le_succ)) G)) :
    (monomorphisms SSet.{u}).rlp (res (U 0).ι G) := fun A K i hi => ⟨fun {f g} sq => by
  have := fun p => h p i hi
  have w : ∀ {p : ℕ} (l : K ⟶ coherentNat ((U p).toFunctor ⋙ discrete) G),
      i ≫ l = f ≫ res (U p).ι G →
        CommSq (f ≫ res (U (p + 1)).ι G) i (res (Subfunctor.homOfLe (hmono p.le_succ)) G) l :=
    fun l hl => ⟨(Category.assoc _ _ _).trans (hl.trans rfl).symm⟩
  let L : ∀ p, {l : K ⟶ coherentNat ((U p).toFunctor ⋙ discrete) G // i ≫ l = f ≫ res (U p).ι G} :=
    Nat.rec ⟨g, sq.w.symm⟩ fun p l => ⟨(w l.1 l.2).lift, (w l.1 l.2).fac_left⟩
  have hL : ∀ p : ℕ, (L (p + 1)).1 ≫ res (Subfunctor.homOfLe (hmono p.le_succ)) G = (L p).1 :=
    fun p => (w (L p).1 (L p).2).fac_right
  have val : ∀ Δ (k : K.obj Δ) p p' m (σ : ComposableArrows D m) q (x : P.obj σ.left)
      (hx : x ∈ (U p).obj _) (hx' : x ∈ (U p').obj _) r,
      p ≤ p' → (((L p).1.app Δ k).1 m σ).app q (⟨x, hx⟩, r) =
        (((L p').1.app Δ k).1 m σ).app q (⟨x, hx'⟩, r) := by
    intro Δ k p p' m σ q x hx hx' r hle
    induction hle with
    | refl => rfl
    | @step n hn ih =>
      refine (ih (hmono hn _ hx)).trans ?_
      rw [← hL n]
      rfl
  have glue : ∀ Δ (k : K.obj Δ), ∃! χ : (coherentNat (P ⋙ discrete) G).obj Δ,
      ∀ p, (res (U p).ι G).app Δ χ = (L p).1.app Δ k := fun Δ k =>
    existsUnique_of_cover (fun p => (U p).ι) (fun d x => ⟨_, ⟨x, (hU d x).choose_spec⟩, rfl⟩) _
      fun p p' m σ q x y r e => by
        obtain ⟨x, hx⟩ := x; obtain ⟨y, hy⟩ := y
        obtain rfl : x = y := e
        rcases le_total p p' with hle | hle
        · exact val Δ k p p' m σ q x hx hy r hle
        · exact (val Δ k p' p m σ q x hy hx r hle).symm
  refine ⟨⟨⟨{ app := fun Δ => ↾fun k => (glue Δ k).exists.choose
              naturality := fun Δ Δ' θ => ?_ }, ?_, ?_⟩⟩⟩
  · ext k
    refine (glue Δ' (K.map θ k)).unique (glue Δ' (K.map θ k)).exists.choose_spec fun p => ?_
    refine (NatTrans.naturality_apply (res (U p).ι G) θ _).trans ?_
    refine (congrArg _ ((glue Δ k).exists.choose_spec p)).trans ?_
    exact (NatTrans.naturality_apply (L p).1 θ k).symm
  · ext Δ a
    refine (glue Δ (i.app Δ a)).unique (glue Δ (i.app Δ a)).exists.choose_spec fun p => ?_
    exact (congrArg (fun t => t.app Δ a) (L p).2).symm
  · ext Δ k
    exact (glue Δ k).exists.choose_spec 0⟩

end coherentNat

end HigherCat
