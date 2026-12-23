import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Monomorphisms that are weak homotopy equivalences

A Kan fibration between Kan complexes that is a weak homotopy equivalence lifts against every
monomorphism. So a monomorphism `f : X ⟶ Y` is a weak homotopy equivalence exactly when it lifts
against the restriction maps `W^B ⟶ W^A` for all Kan complexes `W` and all monomorphisms
`A ⟶ B`. Hence the pushout of such a map is one, and so is the inclusion of the union
`S ⊗ Y ∪ X ⊗ T` in `X ⊗ Y` when the inclusion of `S` in `X` is one.

## Main results

* `HigherCat.hasLiftingProperty_of_fibration_of_isWeakEquivalence`
* `HigherCat.IsWeakEquivalence.hasLiftingProperty_pre`
* `HigherCat.isWeakEquivalence_of_hasLiftingProperty_pre`
* `HigherCat.IsWeakEquivalence.unionProd_ι`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite Limits

open scoped SSet.modelCategoryQuillen

namespace HigherCat

variable {X Y E B W : SSet.{u}}

/-- Two maps into a Kan complex with the same homotopy class are related by a single
homotopy. -/
theorem nonempty_homotopy_of_mk_eq [SSet.KanComplex W] {f g : X ⟶ W}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) : Nonempty (SSet.Homotopy f g) := by
  have h' := HomotopyClass.mk_eq_mk_iff.1 h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl a =>
    exact ⟨{ h := fst _ _ ≫ a
             h₀ := by simp [SSet.ι₀]
             h₁ := by simp [SSet.ι₁]
             rel := by
               ext _ ⟨⟨_, hx⟩, _⟩
               simp at hx }⟩
  | symm _ _ _ ih => exact SSet.KanHomotopy.homotopy_symm ih
  | trans _ _ _ _ _ ih ih' => exact SSet.KanHomotopy.homotopy_trans ih ih'

/-- The covering homotopy extension property of a Kan fibration: a homotopy in the base with a
lift at one end and a compatible lift on a subobject lifts. -/
theorem exists_lift_cylinder_of_mono {A K : SSet.{u}} (j : A ⟶ K) [Mono j] {p : E ⟶ B} [Fibration p]
    (H : K ⊗ Δ[1] ⟶ B) (top : A ⊗ Δ[1] ⟶ E) (i : Fin 2) (l : K ⟶ E)
    (htop : top ≫ p = j ▷ Δ[1] ≫ H)
    (hl : l ≫ p = lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H)
    (he : j ≫ l = lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ top) :
    ∃ G : K ⊗ Δ[1] ⟶ E, G ≫ p = H ∧ j ▷ Δ[1] ≫ G = top ∧
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G = l := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j (Λ[1, i].ι)
  have w : j ▷ (Λ[1, i] : SSet.{u}) ≫ fst K _ ≫ l = A ◁ Λ[1, i].ι ≫ top := by
    rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, Category.assoc, ← he,
      whiskerRight_fst_assoc]
  let d : sq.pt ⟶ E := sq.isPushout.desc (fst K _ ≫ l) top w
  have hd : CommSq d sq.ι p H := by
    refine ⟨sq.isPushout.hom_ext ?_ ?_⟩
    · rw [sq.isPushout.inl_desc_assoc, Category.assoc, hl, Functor.PushoutObjObj.inl_ι_assoc]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ H) (fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι K i))
    · rw [sq.isPushout.inr_desc_assoc, htop, Functor.PushoutObjObj.inr_ι_assoc]
      rfl
  have : HasLiftingProperty sq.ι p :=
    SSet.anodyneExtensions_pushoutObjObjι sq (SSet.anodyneExtensions.horn_ι i) _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have hG : sq.ι ≫ hd.lift = d := hd.fac_left
  refine ⟨hd.lift, hd.fac_right, ?_, ?_⟩
  · have h := congrArg (sq.inr ≫ ·) hG
    simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
    exact h.trans (sq.isPushout.inr_desc _ _ _)
  · have h := congrArg (sq.inl ≫ ·) hG
    simp only [Functor.PushoutObjObj.inl_ι_assoc] at h
    have h' := h.trans (sq.isPushout.inl_desc _ _ _)
    obtain ⟨c, -⟩ := exists_comp_hornOne_ι_eq_const K i
    have e : lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 K) c ≫ K ◁ Λ[1, i].ι := by
      rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, lift_fst_assoc, Category.id_comp]
    rw [e, Category.assoc]
    exact (congrArg (lift (𝟙 K) c ≫ ·) h').trans (by rw [lift_fst_assoc, Category.id_comp])

/-- The end `i` of a cylinder, composed with a map that is the base change of a map to the
cylinder. -/
theorem lift_id_const_whiskerRight (f : X ⟶ Y) (i : Fin 2) :
    f ≫ lift (𝟙 Y) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
      lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ f ▷ Δ[1] := by
  ext : 1 <;> simp [SSet.comp_const]

/-- A Kan fibration between Kan complexes that is a weak homotopy equivalence lifts against
every monomorphism. -/
theorem hasLiftingProperty_of_fibration_of_isWeakEquivalence {p : E ⟶ B} [Fibration p]
    [SSet.KanComplex E] [SSet.KanComplex B] (hp : IsWeakEquivalence p) {A K : SSet.{u}}
    (i : A ⟶ K) [Mono i] : HasLiftingProperty i p := by
  obtain ⟨g, hg, hg'⟩ := hp.exists_homotopyInverse
  obtain ⟨H₀⟩ := nonempty_homotopy_of_mk_eq hg'
  -- a section
  let e : ((⊥ : B.Subcomplex) : SSet.{u}) ⟶ E := SSet.Subcomplex.isInitialBot.to E
  obtain ⟨G₀, hG₀, -, -⟩ := exists_lift_cylinder_of_mono (⊥ : B.Subcomplex).ι H₀.h
    (fst _ _ ≫ e) 0 g (by ext n ⟨⟨_, hx⟩, _⟩; simp at hx) H₀.h₀.symm
    (by ext n ⟨_, hx⟩; simp at hx)
  let s : B ⟶ E := SSet.ι₁ ≫ G₀
  have hs : s ≫ p = 𝟙 B := by
    rw [Category.assoc, hG₀]
    exact H₀.h₁
  -- the section is an inverse up to homotopy
  have hsp : HomotopyClass.mk (p ≫ s) = HomotopyClass.mk (𝟙 E) := by
    refine (HomotopyClass.mk_comp_congr_right p ?_).trans hg
    calc HomotopyClass.mk s = HomotopyClass.mk (s ≫ p ≫ g) := by
          simpa using (HomotopyClass.mk_comp_congr_right s hg).symm
      _ = HomotopyClass.mk g := by rw [reassoc_of% hs]
  obtain ⟨H₁⟩ := nonempty_homotopy_of_mk_eq hsp
  -- a vertical homotopy from `p ≫ s` to the identity
  let j : (∂Δ[1] : SSet.{u}) ⊗ E ⟶ (Δ[1] : SSet.{u}) ⊗ E :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ E
  have : Mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := inferInstance
  have : Mono j := ⟨fun a b h => by
    apply CartesianMonoidalCategory.hom_ext
    · have h' := congrArg (· ≫ fst _ _) h
      simp only [j, Category.assoc, whiskerRight_fst] at h'
      exact (cancel_mono _).1 (by simpa only [Category.assoc] using h')
    · simpa [j] using congrArg (· ≫ snd _ _) h⟩
  let top : ((∂Δ[1] : SSet.{u}) ⊗ E) ⊗ Δ[1] ⟶ E :=
    (α_ _ _ _).hom ≫ boundaryOneTensorDesc (H₁.h ≫ p ≫ s) H₁.h
  have htop : top ≫ p = j ▷ Δ[1] ≫ (α_ _ _ _).hom ≫ snd _ _ ≫ H₁.h ≫ p := by
    ext n ⟨⟨v, x⟩, t⟩
    change p.app n (if SSet.stdSimplex.asOrderHom v.1 0 = 0 then
      s.app n (p.app n (H₁.h.app n (x, t))) else H₁.h.app n (x, t)) = p.app n (H₁.h.app n (x, t))
    split_ifs
    · exact congrArg (fun f : B ⟶ B => f.app n (p.app n (H₁.h.app n (x, t)))) hs
    · rfl
  let l : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := snd _ _ ≫ p ≫ s
  have h₀ : lift (𝟙 E) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H₁.h = p ≫ s :=
    H₁.h₀
  obtain ⟨G, hG, hjG, -⟩ := exists_lift_cylinder_of_mono j
    ((α_ _ _ _).hom ≫ snd _ _ ≫ H₁.h ≫ p) top 0 l htop
    (by
      ext n ⟨v, x⟩
      have := congrArg (fun f : E ⟶ E => p.app n (f.app n x)) h₀
      exact this.symm)
    (by
      ext n ⟨v, x⟩
      have hx := congrArg (fun f : E ⟶ E => f.app n x) h₀
      change s.app n (p.app n x) = if SSet.stdSimplex.asOrderHom v.1 0 = 0 then
        s.app n (p.app n (H₁.h.app n (x, _))) else H₁.h.app n (x, _)
      split_ifs
      · exact ((congrArg (fun y => s.app n (p.app n y)) hx).trans
          (congrArg (fun f : B ⟶ B => s.app n (f.app n (p.app n x))) hs)).symm
      · exact hx.symm)
  let V' : (Δ[1] : SSet.{u}) ⊗ E ⟶ E := SSet.ι₁ ≫ G
  have hV' : V' ≫ p = snd _ _ ≫ p := by
    rw [Category.assoc, hG]
    ext n ⟨v, x⟩
    exact (congrArg (fun f : E ⟶ E => p.app n (f.app n x)) H₁.h₁ :)
  have hV : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ E ≫ V' =
      boundaryOneTensorDesc (p ≫ s) (𝟙 E) := by
    have h := congrArg (SSet.ι₁ ≫ ·) hjG
    rw [← Category.assoc, show (SSet.ι₁ : _ ⟶ ((∂Δ[1] : SSet.{u}) ⊗ E) ⊗ Δ[1]) ≫ j ▷ Δ[1] =
      j ≫ SSet.ι₁ from (SSet.ι₁_comp j).symm, Category.assoc] at h
    refine h.trans ?_
    ext n ⟨v, x⟩
    have hx := congrArg (fun f : E ⟶ E => f.app n x) H₁.h₁
    change (if SSet.stdSimplex.asOrderHom v.1 0 = 0 then
        s.app n (p.app n (H₁.h.app n (x, _))) else H₁.h.app n (x, _)) =
      if SSet.stdSimplex.asOrderHom v.1 0 = 0 then s.app n (p.app n x) else x
    split_ifs
    · exact congrArg (fun y => s.app n (p.app n y)) hx
    · exact hx
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hV
  let V : E ⊗ Δ[1] ⟶ E := (β_ E Δ[1]).hom ≫ V'
  have v₀ : lift (𝟙 E) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ V = p ≫ s := by
    refine Eq.trans ?_ e₀
    ext n x
    rfl
  have v₁ : lift (𝟙 E) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ V = 𝟙 E := by
    refine Eq.trans ?_ e₁
    ext n x
    rfl
  have hVp : V ≫ p = fst _ _ ≫ p := by
    rw [Category.assoc, hV', ← Category.assoc]
    congr 1
  -- lifting
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨L, hL, hiL, -⟩ := exists_lift_cylinder_of_mono i (fst K _ ≫ b) (a ▷ Δ[1] ≫ V) 0 (b ≫ s)
    (by rw [Category.assoc, hVp, whiskerRight_fst_assoc, whiskerRight_fst_assoc, sq.w])
    (by rw [Category.assoc, hs, Category.comp_id, lift_fst_assoc, Category.id_comp])
    (by rw [← reassoc_of% lift_id_const_whiskerRight a 0, v₀, ← reassoc_of% sq.w])
  refine CommSq.HasLift.mk'
    { l := lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ L
      fac_left := ?_
      fac_right := ?_ }
  · rw [reassoc_of% lift_id_const_whiskerRight i 1, hiL,
      ← reassoc_of% lift_id_const_whiskerRight a 1, v₁, Category.comp_id]
  · rw [Category.assoc, hL, lift_fst_assoc, Category.id_comp]

/-! ### Homotopy classes of maps out of a product -/

/-- Homotopy classes of maps `A ⊗ K ⟶ W` are homotopy classes of maps `K ⟶ W^A`. -/
noncomputable def homotopyClassCurry (A K W : SSet.{u}) :
    HomotopyClass (A ⊗ K) W ≃ HomotopyClass K ((ihom A).obj W) := by
  have i₀ : A ◁ (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (α_ A K Δ[1]).inv = SSet.ι₀ := by
    ext n x <;> rfl
  have i₁ : A ◁ (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ (α_ A K Δ[1]).inv = SSet.ι₁ := by
    ext n x <;> rfl
  refine
    { toFun := Quot.lift (fun φ => HomotopyClass.mk (curry φ)) fun φ ψ ⟨H⟩ =>
        HomotopyClass.mk_eq_of_homotopy
          { h := curry ((α_ A K Δ[1]).inv ≫ H.h)
            h₀ := by rw [← curry_natural_left, reassoc_of% i₀, H.h₀]; rfl
            h₁ := by rw [← curry_natural_left, reassoc_of% i₁, H.h₁]; rfl
            rel := by
              ext _ ⟨⟨_, hx⟩, _⟩
              simp at hx }
      invFun := Quot.lift (fun φ => HomotopyClass.mk (uncurry φ)) fun φ ψ ⟨H⟩ =>
        HomotopyClass.mk_eq_of_homotopy
          { h := (α_ A K Δ[1]).hom ≫ uncurry H.h
            h₀ := by
              rw [← i₀, Category.assoc, Iso.inv_hom_id_assoc, ← uncurry_natural_left, H.h₀]
              rfl
            h₁ := by
              rw [← i₁, Category.assoc, Iso.inv_hom_id_assoc, ← uncurry_natural_left, H.h₁]
              rfl
            rel := by
              ext _ ⟨⟨_, hx⟩, _⟩
              exact hx.elim }
      left_inv := fun c => by
        obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
        exact congrArg HomotopyClass.mk (uncurry_curry φ)
      right_inv := fun c => by
        obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
        exact congrArg HomotopyClass.mk (curry_uncurry φ) }

/-- The product with a fixed simplicial set preserves weak homotopy equivalences. -/
theorem IsWeakEquivalence.tensor_left (A : SSet.{u}) {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (A ◁ f) := by
  intro W _
  have h : homotopyClassCurry A X W ∘ HomotopyClass.precomp (A ◁ f) W =
      HomotopyClass.precomp f ((ihom A).obj W) ∘ homotopyClassCurry A Y W := by
    funext c
    obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg HomotopyClass.mk (curry_natural_left f φ)
  rw [← Function.Bijective.of_comp_iff' (homotopyClassCurry A X W).bijective, h]
  exact (hf _).comp (homotopyClassCurry A Y W).bijective

/-- The product with a fixed simplicial set on the right preserves weak homotopy equivalences. -/
theorem IsWeakEquivalence.tensor_right (A : SSet.{u}) {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (f ▷ A) := by
  rw [show f ▷ A = (β_ X A).hom ≫ A ◁ f ≫ (β_ A Y).hom from by ext n x <;> rfl]
  exact (isWeakEquivalence_of_isIso _).comp
    ((hf.tensor_left A).comp (isWeakEquivalence_of_isIso _))

/-- Restriction along a weak homotopy equivalence, between the function complexes into a Kan
complex, is a weak homotopy equivalence. -/
theorem IsWeakEquivalence.pre_app {f : X ⟶ Y} (hf : IsWeakEquivalence f) (W : SSet.{u})
    [SSet.KanComplex W] : IsWeakEquivalence ((MonoidalClosed.pre f).app W) := by
  have h : ∀ (K : SSet.{u}) (φ : Y ⊗ K ⟶ W),
      curry φ ≫ (MonoidalClosed.pre f).app W = curry (f ▷ K ≫ φ) := by
    intro K φ
    rw [eq_curry_iff, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
      ← uncurry_eq, uncurry_curry]
  obtain ⟨c, hc⟩ := (hf.tensor_right ((ihom X).obj W) W).2
    (HomotopyClass.mk (uncurry (𝟙 _)))
  obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
  have h₁ : HomotopyClass.mk (curry φ ≫ (MonoidalClosed.pre f).app W) =
      HomotopyClass.mk (𝟙 ((ihom X).obj W)) := by
    rw [h]
    exact (congrArg (homotopyClassCurry _ _ W) hc).trans
      (congrArg HomotopyClass.mk (curry_uncurry _))
  refine isWeakEquivalence_of_homotopyInverse _ (curry φ) ?_ h₁
  have key : Function.Injective fun c : HomotopyClass ((ihom Y).obj W) ((ihom Y).obj W) =>
      HomotopyClass.postcomp _ ((MonoidalClosed.pre f).app W) c := by
    intro c₁ c₂ e
    obtain ⟨a₁, rfl⟩ := HomotopyClass.mk_surjective c₁
    obtain ⟨a₂, rfl⟩ := HomotopyClass.mk_surjective c₂
    have e' : HomotopyClass.mk (a₁ ≫ (MonoidalClosed.pre f).app W) =
        HomotopyClass.mk (a₂ ≫ (MonoidalClosed.pre f).app W) := e
    rw [← curry_uncurry a₁, ← curry_uncurry a₂, h, h] at e'
    have e₂ := (hf.tensor_right ((ihom Y).obj W) W).1
      (a₁ := HomotopyClass.mk (uncurry a₁)) (a₂ := HomotopyClass.mk (uncurry a₂))
      ((congrArg HomotopyClass.mk (uncurry_curry _)).symm.trans
        ((congrArg (homotopyClassCurry X _ W).symm e').trans
          (congrArg HomotopyClass.mk (uncurry_curry _))))
    exact ((congrArg HomotopyClass.mk (curry_uncurry a₁)).symm.trans
      (congrArg (homotopyClassCurry _ _ W) e₂)).trans
      (congrArg HomotopyClass.mk (curry_uncurry a₂))
  refine key ?_
  change HomotopyClass.mk (_ ≫ _) = HomotopyClass.mk (_ ≫ _)
  rw [Category.assoc, Category.id_comp]
  simpa using HomotopyClass.mk_comp_congr_right ((MonoidalClosed.pre f).app W) h₁

/-! ### The lifting property of a monomorphism that is a weak homotopy equivalence -/

/-- Restriction along a monomorphism, between the function complexes into a Kan complex, is a
Kan fibration. -/
theorem fibration_pre_app (f : X ⟶ Y) [Mono f] (W : SSet.{u}) [SSet.KanComplex W] :
    Fibration ((MonoidalClosed.pre f).app W) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A K h hh
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f h
  let sq₁₃ := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom f (terminal.from W)
    terminalIsTerminal
  refine (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃).1 ?_
  refine SSet.anodyneExtensions_pushoutObjObjι sq₁₂ ?_ _
    ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  exact fun _ _ q hq => hq h hh

/-- The lifting problems of `f` against the restriction along `i` and of `i` against the
restriction along `f` are the same. -/
theorem hasLiftingProperty_pre_swap {A K : SSet.{u}} (i : A ⟶ K) (f : X ⟶ Y) (W : SSet.{u})
    (h : HasLiftingProperty i ((MonoidalClosed.pre f).app W)) :
    HasLiftingProperty f ((MonoidalClosed.pre i).app W) := by
  refine ⟨fun {a b} sq => ?_⟩
  have w : i ▷ X ≫ uncurry a = A ◁ f ≫ uncurry b := by
    have hw := congrArg uncurry sq.w
    rwa [uncurry_natural_left, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
      ← uncurry_eq] at hw
  have sq' : CommSq (curry ((β_ Y A).hom ≫ uncurry b)) i ((MonoidalClosed.pre f).app W)
      (curry ((β_ X K).hom ≫ uncurry a)) := by
    refine ⟨uncurry_injective ?_⟩
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre, uncurry_curry,
      whisker_exchange_assoc, ← uncurry_eq, uncurry_curry,
      BraidedCategory.braiding_naturality_left_assoc, ← w,
      BraidedCategory.braiding_naturality_right_assoc]
  have hl : i ≫ sq'.lift = curry ((β_ Y A).hom ≫ uncurry b) := sq'.fac_left
  have hr := congrArg uncurry sq'.fac_right
  have hl' := congrArg uncurry hl
  rw [uncurry_natural_left, uncurry_curry] at hl'
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
    uncurry_curry] at hr
  refine CommSq.HasLift.mk'
    { l := curry ((β_ K Y).hom ≫ uncurry sq'.lift)
      fac_left := uncurry_injective ?_
      fac_right := uncurry_injective ?_ }
  · rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_naturality_right_assoc, hr,
      SymmetricCategory.symmetry_assoc]
  · rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq, uncurry_curry,
      BraidedCategory.braiding_naturality_left_assoc, hl', SymmetricCategory.symmetry_assoc]

/-- A monomorphism that is a weak homotopy equivalence lifts against the restriction, between
the function complexes into a Kan complex, along every monomorphism. -/
theorem IsWeakEquivalence.hasLiftingProperty_pre {f : X ⟶ Y} [Mono f] (hf : IsWeakEquivalence f)
    {A K : SSet.{u}} (i : A ⟶ K) [Mono i] (W : SSet.{u}) [SSet.KanComplex W] :
    HasLiftingProperty f ((MonoidalClosed.pre i).app W) := by
  have := fibration_pre_app f W
  exact hasLiftingProperty_pre_swap i f W
    (hasLiftingProperty_of_fibration_of_isWeakEquivalence (hf.pre_app W) i)

/-- A map that lifts against the restrictions, between the function complexes into all Kan
complexes, along all monomorphisms is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_hasLiftingProperty_pre {f : X ⟶ Y}
    (hf : ∀ {A K : SSet.{u}} (i : A ⟶ K) [Mono i] (W : SSet.{u}) [SSet.KanComplex W],
      HasLiftingProperty f ((MonoidalClosed.pre i).app W)) : IsWeakEquivalence f := by
  intro W _
  constructor
  · intro c c' e
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨g', rfl⟩ := HomotopyClass.mk_surjective c'
    obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq (W := W) e
    have : Mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := inferInstance
    have := hf (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι W
    have i₀ : pathSpace.incl X 0 ≫ (β_ _ _).hom = (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := by ext n x <;> rfl
    have i₁ : pathSpace.incl X 1 ≫ (β_ _ _).hom = (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) := by ext n x <;> rfl
    have sq : CommSq (curry ((β_ _ X).hom ≫ H.h)) f
        ((MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app W)
        (curry (boundaryOneTensorDesc g g')) := by
      refine ⟨uncurry_injective ?_⟩
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre, uncurry_curry,
        whisker_exchange_assoc, ← uncurry_eq, uncurry_curry, boundary_ι_whiskerRight_comp,
        whiskerLeft_boundaryOneTensorDesc, reassoc_of% i₀, reassoc_of% i₁, H.h₀, H.h₁]
    have hr := congrArg uncurry sq.fac_right
    rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
      uncurry_curry] at hr
    obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hr
    refine HomotopyClass.mk_eq_of_homotopy
      { h := (β_ Y _).hom ≫ uncurry sq.lift
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
    · refine Eq.trans ?_ e₀
      ext n x
      rfl
    · refine Eq.trans ?_ e₁
      ext n x
      rfl
  · intro c
    obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
    have := hf (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι W
    have sq : CommSq (curry (snd (Δ[0] : SSet.{u}) X ≫ φ)) f
        ((MonoidalClosed.pre (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι).app W)
        (curry (fst _ Y ≫ SSet.Subcomplex.isInitialBot.to W)) := by
      refine ⟨uncurry_injective ?_⟩
      ext n ⟨⟨_, hx⟩, _⟩
      simp at hx
    refine ⟨HomotopyClass.mk (lift (SSet.stdSimplex.isTerminalObj₀.from Y) (𝟙 Y) ≫
      uncurry sq.lift), congrArg HomotopyClass.mk ?_⟩
    have hl := congrArg uncurry sq.fac_left
    rw [uncurry_natural_left, uncurry_curry] at hl
    rw [← Category.assoc, show f ≫ lift (SSet.stdSimplex.isTerminalObj₀.from Y) (𝟙 Y) =
        lift (SSet.stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫ _ ◁ f by
      ext : 1
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp, Category.assoc, hl, lift_snd_assoc, Category.id_comp]

/-- The union `S ⊗ Y ∪ X ⊗ T` includes into `X ⊗ Y` by a weak homotopy equivalence when `S`
does so into `X`. -/
theorem IsWeakEquivalence.unionProd_ι {S : X.Subcomplex} (hS : IsWeakEquivalence S.ι)
    (T : Y.Subcomplex) : IsWeakEquivalence (S.unionProd T).ι := by
  have h : IsWeakEquivalence (SSet.Subcomplex.unionProd.ι₂ S T) := by
    have : Mono (S.ι ▷ (T : SSet.{u})) := ⟨fun a b h => by
      apply CartesianMonoidalCategory.hom_ext
      · have h' := congrArg (· ≫ fst _ _) h
        simp only [Category.assoc, whiskerRight_fst] at h'
        exact (cancel_mono _).1 (by simpa only [Category.assoc] using h')
      · simpa using congrArg (· ≫ snd _ _) h⟩
    refine isWeakEquivalence_of_hasLiftingProperty_pre fun i _ W _ => ?_
    have := (hS.tensor_right (T : SSet.{u})).hasLiftingProperty_pre i W
    exact (SSet.Subcomplex.unionProd.isPushout S T).flip.hasLiftingProperty _
  exact h.of_comp_left (by
    rw [SSet.Subcomplex.unionProd.ι₂_ι]
    exact hS.tensor_right Y)

end HigherCat
